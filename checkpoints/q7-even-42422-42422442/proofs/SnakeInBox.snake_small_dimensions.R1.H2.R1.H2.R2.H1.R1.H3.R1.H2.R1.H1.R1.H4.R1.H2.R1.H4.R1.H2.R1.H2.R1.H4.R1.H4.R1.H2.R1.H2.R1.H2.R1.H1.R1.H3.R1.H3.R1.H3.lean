import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s41319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007157) (lf 6051171642093026263048) (lf 57349)) (node (lf 794689) (lf 95668450738200) (lf 7305793448880598712356) (lf 794689)) (node (lf 16980123837) (lf 109961632350236) (lf 16980123837) (lf 16980123837)) (node (lf 778267) (lf 1130481580922486792) (lf 778267) (lf 778267))) (node (node (lf 13355901063) (lf 70927023792239) (lf 972852292208951304) (lf 13355901063)) (node (lf 101716168319113) (lf 11275624488) (lf 9445777902016500924472) (lf 101716168319113)) (node (lf 12027736550504451858498) (lf 8264952085320225423400) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 140752589668568) (lf 1130511268139532302) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 663567) (lf 3326231) (lf 8707754992490189996044) (lf 663567)) (node (lf 105564794618024) (lf 1144052856904466556) (lf 8707908156658962727000) (lf 105564794618024)) (node (lf 59928820162573) (lf 98967723868206) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 90170356006948) (lf 16577798375) (lf 16577798375))) (node (node (lf 48929945346069) (lf 3277145) (lf 891794095449096212) (lf 48929945346069)) (node (lf 135802505322663) (lf 1080969471201902616) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 116561118134336) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104127590573) (lf 1044943975603830854) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1597575) (lf 1135041812513849524) (lf 7231799291609604079624) (lf 1597575)) (node (lf 99517413499013) (lf 138551552344088) (lf 8707908128071660404772) (lf 99517413499013)) (node (lf 12953575599) (lf 8264898036627138740254) (lf 12953575599) (lf 12953575599)) (node (lf 9224371956932425629850) (lf 137997836746760) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900812293645844612) (lf 70927023841393) (lf 8781713103371979554824) (lf 900812293645844612)) (node (lf 59926403915789) (lf 954862087988478004) (lf 1071964470836330564) (lf 59926403915789)) (node (lf 57729259987013) (lf 9371846801737359360040) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 698140415546802196) (lf 1925349) (lf 1925349))) (node (node (lf 1220629) (lf 3506473) (lf 675618014800035854) (lf 1220629)) (node (lf 31339638464533) (lf 783713199668314136) (lf 31339638464533) (lf 31339638464533)) (node (lf 1062970472097415308) (lf 131953073193006) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 108807456308923179341512744) (lf 1130511269750145062) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 48932092846089) (lf 3260777) (lf 9076843000750429503508) (lf 48932092846089)) (node (lf 35737953542185) (lf 1008922871206674456) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441748167) (lf 117661166649416) (lf 119311441748167) (lf 119311441748167)) (node (lf 13503584176538450182190) (lf 138005084799056) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 4630683653) (lf 140204310323415) (lf 9076536749378697986056) (lf 4630683653)) (node (lf 100616656707719) (lf 1080953531236483100) (lf 1153012772662542374) (lf 100616656707719)) (node (lf 17248559293) (lf 8855256897381701435422) (lf 17248559293) (lf 17248559293)) (node (lf 16980353237) (lf 1130481581190922252) (lf 16980353237) (lf 16980353237))) (node (node (lf 3020136461) (lf 141304224686305) (lf 9002677717688710758412) (lf 3020136461)) (node (lf 130304812884133) (lf 13423108168) (lf 1062958370958999622) (lf 130304812884133)) (node (lf 57729796874249) (lf 9371954888128416448552) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 1130534358286712852) (lf 7852597349) (lf 7852597349))) (node (node (lf 810733704834072708) (lf 3359035) (lf 9445480641351349747726) (lf 810733704834072708)) (node (lf 134702591025301) (lf 1008898681950502936) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 8855446060660679245876) (lf 6510223437) (lf 6510223437)) (node (lf 1925227) (lf 1130512370469748792) (lf 1925227) (lf 1925227))) (node (node (lf 990878240020267148) (lf 3228021) (lf 9445561710542689075222) (lf 990878240020267148)) (node (lf 516157) (lf 6641539521041959993372) (lf 516157) (lf 516157)) (node (lf 8191327264458147414166) (lf 9371954907919625748556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129856946257) (lf 1099005862830047336) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2617319431) (lf 2072701) (lf 9445561702846107680776) (lf 2617319431)) (node (lf 57727112241161) (lf 1008913529518686238) (lf 9002902921859335503928) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 123155906297886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587351) (lf 1044920335097200652) (lf 17114587351) (lf 17114587351))) (node (node (lf 1171471) (lf 3482023) (lf 7231952416195958210572) (lf 1171471)) (node (lf 12819226767) (lf 15033983072) (lf 9445840960107865620550) (lf 12819226767)) (node (lf 8560262138234951729288) (lf 8855337969871575646252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 1130531059885998102) (lf 16443547845) (lf 16443547845))) (node (node (lf 84023517546408279848181766) (lf 3260743) (lf 738671708118220820) (lf 84023517546408279848181766)) (node (lf 93694038668630720082395158) (lf 1080959575597105176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158341) (lf 8855392018564662329398) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727060930605) (lf 138001863278660) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 4362330141) (lf 3416479) (lf 1153003976569520150) (lf 4362330141)) (node (lf 2056371) (lf 7527055294175667142684) (lf 2056371) (lf 2056371)) (node (lf 12691760790363645214744) (lf 9298240000213807661152) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16175194345) (lf 1153059509289091182) (lf 16175194345) (lf 16175194345))))) (node (node (node (node (lf 155655) (lf 13724936101522781798484) (lf 9076437670186895654920) (lf 155655)) (node (lf 417827) (lf 107215269134360) (lf 8707745998485074772004) (lf 417827)) (node (lf 12684992669) (lf 112160655638556) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 1130485978969063432) (lf 1810635) (lf 1810635))) (node (node (lf 1677795335) (lf 115457138711704186634616894) (lf 1098953083654373384) (lf 1677795335)) (node (lf 15637749897) (lf 783720904101576748) (lf 9445804923614265196600) (lf 15637749897)) (node (lf 12027736550504384708614) (lf 7527091329569755938856) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 942181) (lf 972862741193359374) (lf 942181) (lf 942181))) (node (node (lf 663561) (lf 3178789) (lf 1071933684510752780) (lf 663561)) (node (lf 131954281644200) (lf 783712100156669976) (lf 8781713156148537688168) (lf 131954281644200)) (node (lf 100344827939109294114947084) (lf 105564793733166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 1044925283906158628) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759301641) (lf 3318163) (lf 9445624759837960749076) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 918844280247222296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 123158187999296) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8855504637150434525356) (lf 1130537660177088582) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1335443) (lf 2023543) (lf 8559964864919107715080) (lf 1335443)) (node (lf 8412490009117514285188) (lf 774708756574732316) (lf 8560118003799113007142) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 7527046288075924013086) (lf 12819292319) (lf 12819292319)) (node (lf 8389402717) (lf 1130531058946473992) (lf 8389402717) (lf 8389402717))) (node (node (lf 1138699) (lf 70927023743041) (lf 9076870015751124008968) (lf 1138699)) (node (lf 11068532865973856010252) (lf 1080963973643788342) (lf 8560262135479863541828) (lf 11068532865973856010252)) (node (lf 44535120453641) (lf 112161460944936) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 1130494775867523092) (lf 1925351) (lf 1925351))) (node (node (lf 46732801155093) (lf 3457325) (lf 6789140487533087719438) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 918821190502694936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040845511) (lf 7822239241346715402292) (lf 16040845511) (lf 16040845511)) (node (lf 132506789404873) (lf 1130522264866586662) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1286299) (lf 3244397) (lf 738672807629848598) (lf 1286299)) (node (lf 94298575369917379513745432) (lf 1135024762163740696) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 135804653084887) (lf 9298239987019668127816) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114734831) (lf 1044953871208480856) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 11074084997) (lf 1144050111280365750) (lf 747672310303211528) (lf 11074084997)) (node (lf 127005875298439) (lf 13087506460) (lf 9076861025044543668262) (lf 127005875298439)) (node (lf 581699) (lf 8265006123018195828766) (lf 581699) (lf 581699)) (node (lf 16980353181) (lf 1130493675819008012) (lf 16980353181) (lf 16980353181))) (node (node (lf 95118293049483) (lf 1157564759124345056) (lf 9445408582657800060940) (lf 95118293049483)) (node (lf 61026049810471) (lf 1144024269602144328) (lf 1153030364848586822) (lf 61026049810471)) (node (lf 128106595147973) (lf 138549740404776) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 1130538756333289492) (lf 7315693637) (lf 7315693637))) (node (node (lf 7822230220957683957892) (lf 3350935) (lf 1062927584633421838) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 900814488306286616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7584096337) (lf 131953475846196) (lf 7584096337) (lf 7584096337)) (node (lf 15906726091) (lf 1044936279022436408) (lf 15906726091) (lf 15906726091))) (node (node (lf 1302559) (lf 3162487) (lf 8707745990788493377558) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 6641584557038233780252) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798001593970114710) (lf 139651667968076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084186217) (lf 1153049058358591592) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 4764852231) (lf 114852675792889672121417788) (lf 8560172030501967134728) (lf 4764852231)) (node (lf 57728185999369) (lf 1144003926154002462) (lf 1044936275599687736) (lf 57728185999369)) (node (lf 125907840344261) (lf 138549069316126) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 1130534357749841932) (lf 17114587295) (lf 17114587295))) (node (node (lf 96217938911371) (lf 3293449) (lf 8560117989505461846028) (lf 96217938911371)) (node (lf 131403384971407) (lf 1144037463741677664) (lf 1108004263508508752) (lf 131403384971407)) (node (lf 1679563) (lf 112161729380396) (lf 1679563) (lf 1679563)) (node (lf 1892455) (lf 1130537656955863062) (lf 1892455) (lf 1892455))) (node (node (lf 118208171532423) (lf 3391821) (lf 8560036929110215540756) (lf 118208171532423)) (node (lf 101717107957911) (lf 819754091852234776) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 123157516910646) (lf 64327135043605) (lf 64327135043605)) (node (lf 110016824881924623630630956) (lf 1130531062973005892) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 6509813785) (lf 3539325) (lf 9076861016248450646038) (lf 6509813785)) (node (lf 9224227824150015983770) (lf 8264952078723155656732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311441764553) (lf 9372081019704308629600) (lf 119311441764553) (lf 119311441764553)) (node (lf 17248952557) (lf 5239505895649074839560) (lf 17248952557) (lf 17248952557))))) (node (node (node (node (lf 1106053) (lf 13724936101521842143284) (lf 7305577260705321746440) (lf 1106053)) (node (lf 1466531) (lf 123156241842200) (lf 972867685371740196) (lf 1466531)) (node (lf 1564735) (lf 123155772080156) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 1130494775062216712) (lf 1827019) (lf 1827019))) (node (node (lf 4899151881) (lf 141304358887647) (lf 8707836055084459556872) (lf 4899151881)) (node (lf 7181017131) (lf 1080958479508570156) (lf 8560181070686570725444) (lf 7181017131)) (node (lf 127008023060679) (lf 105564391079976) (lf 127008023060679) (lf 127008023060679)) (node (lf 843843) (lf 1062934733740933134) (lf 843843) (lf 843843))) (node (node (lf 5570224147) (lf 3309861) (lf 9002983962463372509196) (lf 5570224147)) (node (lf 16308936883) (lf 954848888546885656) (lf 9076870070726705397868) (lf 16308936883)) (node (lf 130306960629957) (lf 9371846805035894243374) (lf 130306960629957) (lf 130306960629957)) (node (lf 15503777959) (lf 1071946881670430756) (lf 15503777959) (lf 15503777959))) (node (node (lf 3825410069) (lf 3514795) (lf 1098959680724140052) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 13422362648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 138551351017536) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1957999) (lf 118757658394704) (lf 1957999) (lf 1957999)))) (node (node (node (lf 872488965) (lf 69826975031351) (lf 9445408580458776805384) (lf 872488965)) (node (lf 30239724216359) (lf 878307490923020316) (lf 8707745999584586399782) (lf 30239724216359)) (node (lf 17114325151) (lf 7527055295275178770462) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 1130534357481406472) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624254603) (lf 70926889394241) (lf 6051171644292049518604) (lf 13624254603)) (node (lf 130303739125925) (lf 1008913531800387648) (lf 9445705851019532632132) (lf 130303739125925)) (node (lf 48933703852101) (lf 8855392010868080934952) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990891) (lf 1130512368053829652) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840616371656237074) (lf 3391797) (lf 7969732108252646506510) (lf 83418980840616371656237074)) (node (lf 134702591025331) (lf 1134993975837704216) (lf 134702591025331) (lf 134702591025331)) (node (lf 130856783528134) (lf 100067638165556) (lf 130856783528134) (lf 130856783528134)) (node (lf 128108474212521) (lf 1130533259983028262) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1286173) (lf 3309935) (lf 7305658333195195957270) (lf 1286173)) (node (lf 106115288719541) (lf 16107044888) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 9372081006510169096264) (lf 135804250415255) (lf 135804250415255)) (node (lf 16040943791) (lf 1071975468972752984) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221601413) (lf 9372058511608756486326) (lf 9445480638052814864392) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 756694358199435294) (lf 7969876246530466807864) (lf 8486322021408760414342)) (node (lf 1663171) (lf 8265060166213724373022) (lf 1663171) (lf 1663171)) (node (lf 8523620447) (lf 1130504670935449612) (lf 8523620447) (lf 8523620447))) (node (node (lf 112711552835717) (lf 1157563658807279808) (lf 7969732107153134878732) (lf 112711552835717)) (node (lf 11142328842320922066958) (lf 1144026466477916236) (lf 9445705852119044259910) (lf 11142328842320922066958)) (node (lf 128106595147913) (lf 95669054717996) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 1130504671606538262) (lf 6778560549) (lf 6778560549))) (node (node (lf 47830836387863) (lf 3178821) (lf 9076861011850404134926) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 11543085080) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 7527136373262611120182) (lf 14430150867) (lf 14430150867)) (node (lf 15772246187) (lf 1071957876786708536) (lf 15772246187) (lf 15772246187))) (node (node (lf 122606218043535) (lf 3277175) (lf 8560181045397803286550) (lf 122606218043535)) (node (lf 1548443) (lf 92369446043676) (lf 1548443) (lf 1548443)) (node (lf 48934106603545) (lf 9371909876321398472788) (lf 48934106603545) (lf 48934106603545)) (node (lf 13577312605488510992464) (lf 1130537662727225452) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 9597689991) (lf 141304224653501) (lf 9445615746041636225032) (lf 9597689991)) (node (lf 11342766217) (lf 783718705078321192) (lf 1107986671322398776) (lf 11342766217)) (node (lf 117111747289221) (lf 7822194198753371848744) (lf 117111747289221) (lf 117111747289221)) (node (lf 8657838169) (lf 1130538755796418572) (lf 8657838169) (lf 8657838169))) (node (node (lf 11745222791) (lf 3178773) (lf 7305793435686459179020) (lf 11745222791)) (node (lf 16174669997) (lf 1135039060579942512) (lf 1108013059601662032) (lf 16174669997)) (node (lf 1663115) (lf 8855392013067104190508) (lf 1663115) (lf 1663115)) (node (lf 7047274535) (lf 747687708499165220) (lf 7047274535) (lf 7047274535))) (node (node (lf 963857191810515078) (lf 3211601) (lf 8707691946493453205524) (lf 963857191810515078)) (node (lf 135802505339063) (lf 864791188308672536) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530389) (lf 9372026953419035902006) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104127639757) (lf 1130534361507938372) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 237593) (lf 3441023) (lf 747687703466000420) (lf 237593)) (node (lf 4094074909) (lf 8855256896282189807644) (lf 4094074909) (lf 4094074909)) (node (lf 123159866687700) (lf 139654889193596) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986913395) (lf 7231754255613330292744) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1597573) (lf 139104664461525) (lf 8707529810309797806088) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1335320) (lf 1098968476817162276) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 138548935098396) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 1130511267736879112) (lf 2056403) (lf 2056403))) (node (node (lf 110512261111943) (lf 9445881521099733975230) (lf 8707908112678497615880) (lf 110512261111943)) (node (lf 15772000427) (lf 1144008874291871788) (lf 9445624786226239815748) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 8265042157312772997160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942147) (lf 1098963530759962638) (lf 942147) (lf 942147))) (node (node (lf 12013723795) (lf 3227943) (lf 9445795892225754628108) (lf 12013723795)) (node (lf 1482805) (lf 1134992876326060056) (lf 1482805) (lf 1482805)) (node (lf 990904631520952460) (lf 116559910174766) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 57731139051561) (lf 1153059504323035172) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 48932092846101) (lf 3342691) (lf 9002983966861419020308) (lf 48932092846101)) (node (lf 31339772813337) (lf 1008918473160097816) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254295) (lf 9298077857433082495048) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826438324271) (lf 129752774836304) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1409392645) (lf 13798700558169410289718) (lf 7969732104954111623176) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 954852741669879836) (lf 1044926379995037734) (lf 88859811120685952419553314)) (node (lf 12953575609) (lf 8264952079822667284510) (lf 12953575609) (lf 12953575609)) (node (lf 15101305037) (lf 1130538755527983112) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 141304359002305) (lf 7305577262904345001996) (lf 1155085)) (node (lf 15906218149) (lf 954873085252239432) (lf 9445777908613570691140) (lf 15906218149)) (node (lf 48933166948361) (lf 9371909852132142661672) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990819) (lf 1130531059751780372) (lf 1990819) (lf 1990819))) (node (node (lf 117108525670547) (lf 3178809) (lf 9002749776382260445198) (lf 117108525670547)) (node (lf 103916265447573) (lf 819747494782369816) (lf 103916265447573) (lf 103916265447573)) (node (lf 130856783495310) (lf 109963242962996) (lf 130856783495310) (lf 130856783495310)) (node (lf 8855486620552901755048) (lf 1130537658029604902) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 121506572181645) (lf 3457393) (lf 828744800177422358) (lf 121506572181645)) (node (lf 105565532897460) (lf 17046683672) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804653068487) (lf 8265105227498765598796) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372026984762366017710) (lf 1153059507812696152) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 7231862348606289805445) (lf 2072827) (lf 7969822176946659196936) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 819744752982736926) (lf 9076680890955053170744) (lf 22542605918217)) (node (lf 42336097181701) (lf 7896161313535881281566) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843423) (lf 1130512367516958732) (lf 1843423) (lf 1843423))) (node (node (lf 918828891447050372) (lf 3318163) (lf 7231871351402665394188) (lf 918828891447050372)) (node (lf 11745452175) (lf 1080987066810892384) (lf 9445777909713082318918) (lf 11745452175)) (node (lf 128107668906121) (lf 8264961094718503436332) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 137998776270870) (lf 15638241445) (lf 15638241445))) (node (node (lf 47832447049751) (lf 3293509) (lf 675621313334919188) (lf 47832447049751)) (node (lf 65424767508503) (lf 864786790262095896) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 109963377180726) (lf 14430134419) (lf 14430134419)) (node (lf 62129722712141) (lf 1153059505665212472) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 999903581552459918) (lf 3187075) (lf 1044917583902015510) (lf 999903581552459918)) (node (lf 1564827) (lf 7527046286976412385308) (lf 1564827) (lf 1564827)) (node (lf 53332287332425) (lf 138552693194836) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507192107241) (lf 1099009161364930670) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 10134610055) (lf 9445872513900345000124) (lf 8707754990291166740488) (lf 10134610055)) (node (lf 128104447402121) (lf 918826688060915747) (lf 9002983986652628320312) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 6715425583125804515368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564942040) (lf 1130494775464869902) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 122893) (lf 3162391) (lf 8707745985290935238668) (lf 122893)) (node (lf 12953428137) (lf 16913031292) (lf 1108015258624950352) (lf 12953428137)) (node (lf 51132727140421) (lf 9371954890327439704108) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986798663) (lf 882795697320525860) (lf 7986798663) (lf 7986798663))) (node (node (lf 7896026205551422750854) (lf 3424599) (lf 882786896194338836) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 900825483422728216) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510599237781) (lf 9371846814931498893376) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104396091597) (lf 1153029267149291588) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 794653) (lf 107212852920344) (lf 828752496758816804) (lf 794653)) (node (lf 8389107741) (lf 8265006121918684200988) (lf 8389107741) (lf 8389107741)) (node (lf 778333) (lf 140754333728795) (lf 778333) (lf 778333)) (node (lf 16443662515) (lf 8707493781512778776584) (lf 16443662515) (lf 16443662515)))))) (node (node (node (node (node (lf 155653) (lf 68727329415253) (lf 6789041405042750504968) (lf 155653)) (node (lf 303139) (lf 98966985670680) (lf 882795692287361060) (lf 303139)) (node (lf 12685058221) (lf 9298059818845317169180) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 698139315229851656) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13356032135) (lf 69826975227999) (lf 1044909887320621064) (lf 13356032135)) (node (lf 128105521160357) (lf 13087604776) (lf 9003074058645175894072) (lf 128105521160357)) (node (lf 12027664485213765386246) (lf 98967321215016) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 140752589652184) (lf 1130512367651176462) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 106505) (lf 3375389) (lf 972854491232206860) (lf 106505)) (node (lf 131953073684648) (lf 711654505045000216) (lf 9003056061838852423768) (lf 131953073684648)) (node (lf 59929625468997) (lf 8264961095818015064110) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257863) (lf 137999715794980) (lf 15638257863) (lf 15638257863))) (node (node (lf 1677910025) (lf 3293529) (lf 8560181044298291658772) (lf 1677910025)) (node (lf 135802505322647) (lf 12885426200) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330671253) (lf 117660629778496) (lf 121510330671253) (lf 121510330671253)) (node (lf 130307497500845) (lf 1130531063107223622) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1204363) (lf 1103514964915290292) (lf 7305586267904576503816) (lf 1204363)) (node (lf 125905692565637) (lf 139648916504600) (lf 9076861023945032040484) (lf 125905692565637)) (node (lf 12953575583) (lf 8855193846986918133790) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 972862740790706184) (lf 1810525) (lf 1810525))) (node (node (lf 900812293645844612) (lf 70927023841377) (lf 9003074032256896827400) (lf 900812293645844612)) (node (lf 11068316684945203691532) (lf 1080962877555081268) (lf 1098986069003206724) (lf 11068316684945203691532)) (node (lf 40136939708425) (lf 7822338313941447966760) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 1130485979774369812) (lf 1990885) (lf 1990885))) (node (node (lf 46730922074131) (lf 3375405) (lf 8559964868217642598414) (lf 46730922074131)) (node (lf 64325255864357) (lf 810734797835190296) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681671) (lf 138550143057966) (lf 16040681671) (lf 16040681671)) (node (lf 13282128667113555558440) (lf 1130512369261789222) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1269787) (lf 3309929) (lf 9445777882225291624468) (lf 1269787)) (node (lf 35737953542169) (lf 14227767320) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415315) (lf 123158724870216) (lf 135804250415315) (lf 135804250415315)) (node (lf 140203907735787) (lf 138005219033168) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 4630814725) (lf 140204310323383) (lf 9445471630853560107016) (lf 4630814725)) (node (lf 127005875314855) (lf 1080971123422527516) (lf 8560262118987189125158) (lf 127005875314855)) (node (lf 17248559289) (lf 100066161770526) (lf 17248559289) (lf 17248559289)) (node (lf 14832803997) (lf 698139315498287116) (lf 14832803997) (lf 14832803997))) (node (node (lf 5167620109) (lf 141304224686273) (lf 6789077436038792790028) (lf 5167620109)) (node (lf 130303739076749) (lf 13422362691) (lf 1071965570347958342) (lf 130303739076749)) (node (lf 57730333745161) (lf 131952670539816) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258181) (lf 1098963531162615828) (lf 7047258181) (lf 7047258181))) (node (node (lf 954848892909928580) (lf 3391803) (lf 828740402130911246) (lf 954848892909928580)) (node (lf 103915996881045) (lf 11274616856) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965261) (lf 123157382692916) (lf 7583965261) (lf 7583965261)) (node (lf 7449976939) (lf 101165472284728) (lf 7449976939) (lf 7449976939))) (node (node (lf 990895282651873428) (lf 3277173) (lf 7305793441184017317910) (lf 990895282651873428)) (node (lf 499755) (lf 7084261378811794538524) (lf 499755) (lf 499755)) (node (lf 9076798002144061571222) (lf 131955086458956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926084202601) (lf 1130537662458789992) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 4764803079) (lf 70926889558125) (lf 7305793433487435923464) (lf 4764803079)) (node (lf 31338833158153) (lf 10940039198) (lf 9076689898154307928120) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 9298167906335885885470) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038111) (lf 1130531059214909452) (lf 14967038111) (lf 14967038111))) (node (node (lf 3154370575) (lf 3178761) (lf 7305739392490930634764) (lf 3154370575)) (node (lf 16040583343) (lf 1135030262339436640) (lf 1044953867785797712) (lf 16040583343)) (node (lf 1044953874296258696) (lf 9371846803936382615596) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443547813) (lf 1130533258909286422) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615985488019) (lf 3293511) (lf 8560027921910960783380) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 11677319192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 8855401025763917086774) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722466349) (lf 972885282054144068) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6509813789) (lf 3441021) (lf 8707908120375079010326) (lf 6509813789)) (node (lf 1400987) (lf 95667980976156) (lf 1400987) (lf 1400987)) (node (lf 12691792317210438467608) (lf 9372026976508780085344) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248952559) (lf 1130538762775740532) (lf 17248952559) (lf 17248952559))))) (node (node (node (node (lf 548871) (lf 13724936101522781798452) (lf 9445372551661757775880) (lf 548871)) (node (lf 1351843) (lf 112163272884248) (lf 891802891542118436) (lf 1351843)) (node (lf 16980091053) (lf 9298077833243826683932) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 738675560167014408) (lf 2056413) (lf 2056413))) (node (node (lf 2751537159) (lf 115457138711704186097745982) (lf 1107960283043332104) (lf 2751537159)) (node (lf 128105521160329) (lf 918828892922937388) (lf 9445831945212029468728) (lf 128105521160329)) (node (lf 14430052551) (lf 7896026211044618059816) (lf 14430052551) (lf 14430052551)) (node (lf 827459) (lf 1130522263255973902) (lf 827459) (lf 827459))) (node (node (lf 1225023080049508360) (lf 3195173) (lf 1098955282677628940) (lf 1225023080049508360)) (node (lf 3691421747) (lf 864776894657298456) (lf 9003074085033454960744) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 7822320302841473335342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 1130531060825522212) (lf 16040911015) (lf 16040911015))) (node (node (lf 48929945346057) (lf 3375457) (lf 972858889278717972) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 954873077803057176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 9298167925027583557696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298240007368015970476) (lf 1130538759688732742) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 1597587) (lf 69826975260759) (lf 8707538817509052563464) (lf 1597587)) (node (lf 8412526037914533249156) (lf 878296495806578716) (lf 8707691956389057855526) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 8264916051025648255006) (lf 17114325175) (lf 17114325175)) (node (lf 6510321693) (lf 1062934733338279944) (lf 6510321693) (lf 6510321693))) (node (node (lf 1006739467) (lf 70927023611969) (lf 9445804897225986129928) (lf 1006739467)) (node (lf 11611234469) (lf 12214362166) (lf 8707836088069808390212) (lf 11611234469)) (node (lf 57730333745223) (lf 9298077839840896450600) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990887) (lf 1130504671472320532) (lf 1990887) (lf 1990887))) (node (node (lf 46732801187861) (lf 3359023) (lf 7231862345302922264590) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 1008893184392282136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14966907023) (lf 7896026217641687826484) (lf 14966907023) (lf 14966907023)) (node (lf 128108608430249) (lf 1044926383417786406) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1302683) (lf 3162479) (lf 7969732112650693017622) (lf 1302683)) (node (lf 11511025036863824265240) (lf 1080987063388209176) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110881943) (lf 9372026963314640552008) (lf 122610110881943) (lf 122610110881943)) (node (lf 140203907735727) (lf 1130531064315183192) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 13221568645) (lf 1144050111280234678) (lf 7969741112153366380552) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 1134996726765027356) (lf 9445804913718660546598) (lf 6715398561535624495238)) (node (lf 680003) (lf 105563719991326) (lf 680003) (lf 680003)) (node (lf 9298167940976408625308) (lf 747682759690207244) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 112710479093899) (lf 1157564759124345024) (lf 6789140486433576091660) (lf 112710479093899)) (node (lf 61026049777679) (lf 1080976073842098252) (lf 8560262136579375169606) (lf 61026049777679)) (node (lf 110514274869385) (lf 139649252048936) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1153059503249293332) (lf 7315693605) (lf 7315693605))) (node (node (lf 954862087519248516) (lf 3375425) (lf 1098956382189256718) (lf 954862087519248516)) (node (lf 9002857885867424759956) (lf 954857684640038936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078755400) (lf 138550545711156) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15906726059) (lf 1130531062167699512) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080563215) (lf 3211639) (lf 9076680872263355498518) (lf 2080563215)) (node (lf 1564861) (lf 7084306414808068325404) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 9372081008709192351820) (lf 1777753) (lf 1777753)) (node (lf 62129722695761) (lf 1153059508886437992) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 2617434119) (lf 114852565098911132447113276) (lf 8707745983091911983112) (lf 2617434119)) (node (lf 10920940896786378424328) (lf 774711497837576227) (lf 1062950674377605176) (lf 10920940896786378424328)) (node (lf 112713432342661) (lf 139648580960286) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 1098963530625744908) (lf 1843297) (lf 1843297))) (node (node (lf 10671480971) (lf 3326217) (lf 8707691942095406694412) (lf 10671480971)) (node (lf 131403384938639) (lf 16107462768) (lf 1153040260453302352) (lf 131403384938639)) (node (lf 15772262603) (lf 9298077842039919706156) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 1107970730551590934) (lf 7449944167) (lf 7449944167))) (node (node (lf 118209782210711) (lf 3457357) (lf 828743700665794580) (lf 118209782210711)) (node (lf 135802102669491) (lf 900818886352863256) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 9298167919530025418806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110016382146554406048989228) (lf 1062957274601717828) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 532511) (lf 3359103) (lf 9445795897723312766998) (lf 532511)) (node (lf 4362575925) (lf 8855247889082935050268) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509769) (lf 138554572243056) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248952553) (lf 6051162634893771505672) (lf 17248952553) (lf 17248952553))))) (node (node (node (node (lf 1138821) (lf 139104664576213) (lf 666607517010395144) (lf 1138821)) (node (lf 1351717) (lf 123158389325848) (lf 1044925280483409956) (lf 1351717)) (node (lf 4362592303) (lf 131951865233436) (lf 4362592303) (lf 4362592303)) (node (lf 2056415) (lf 828747552714588168) (lf 2056415) (lf 2056415))) (node (node (lf 4899282953) (lf 141304358887615) (lf 9002983960264349253640) (lf 4899282953)) (node (lf 7181033515) (lf 1080971124496269356) (lf 8707755023276515573828) (lf 7181033515)) (node (lf 15503909063) (lf 7527172394363048755240) (lf 15503909063) (lf 15503909063)) (node (lf 843811) (lf 1130533258372415502) (lf 843811) (lf 843811))) (node (node (lf 10134659219) (lf 3326245) (lf 8707908114877520871436) (lf 10134659219)) (node (lf 12282388627) (lf 1008892084880637976) (lf 9445804952201567518828) (lf 12282388627)) (node (lf 121509793800333) (lf 8265060175009817395246) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870068535266164902) (lf 1130534359360454692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5972893717) (lf 3162467) (lf 1107966880113098772) (lf 5972893717)) (node (lf 1515577) (lf 1135017065582231576) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 139650862661696) (lf 1761367) (lf 1761367)) (node (lf 69826572574827) (lf 138003205521488) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 1409359877) (lf 13798732086116386390102) (lf 6125057697579801018376) (lf 1409359877)) (node (lf 30239724199943) (lf 900827138327379996) (lf 891803991053746214) (lf 30239724199943)) (node (lf 1581121) (lf 8264925058224903012382) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 1098963530357309448) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476787339) (lf 70926084087873) (lf 6789041407241773760524) (lf 11476787339)) (node (lf 130303739125901) (lf 12886237248) (lf 8707908145663846449220) (lf 130303739125901)) (node (lf 57729796874309) (lf 116559507521576) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 137998642053140) (lf 1925315) (lf 1925315))) (node (node (lf 83418980840614172431630340) (lf 3424565) (lf 8560027918612425900046) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 1144001175226662936) (lf 99517816152213) (lf 99517816152213)) (node (lf 122059348295822) (lf 8265006135112823734324) (lf 122059348295822) (lf 122059348295822)) (node (lf 132506789159081) (lf 1071947981182058534) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1946329101) (lf 3342703) (lf 747680006884605974) (lf 1946329101)) (node (lf 101717107974313) (lf 1135039055815114776) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164807) (lf 8855392030659290234956) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114718439) (lf 1130534362850115672) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 11074183301) (lf 2056315) (lf 7231952413996934955016) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 774708756708950046) (lf 8560172056890246201400) (lf 8486322024707295297670)) (node (lf 1728707) (lf 8855355976573503766558) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 882790748511567884) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552966797) (lf 3162371) (lf 8707601870102859120652) (lf 112711552966797)) (node (lf 11142328850567594852366) (lf 963886874261880867) (lf 8707908146763358076998) (lf 11142328850567594852366)) (node (lf 128107668906181) (lf 7527082324569524437036) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 882790749182656534) (lf 15906709733) (lf 15906709733))) (node (node (lf 47832447000599) (lf 3195205) (lf 9445795893325266255886) (lf 47832447000599)) (node (lf 1499191) (lf 1135001672419213336) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 7822284278442500816950) (lf 16309199059) (lf 16309199059)) (node (lf 9224444023324234301610) (lf 1130534360702631992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 855771350710796430) (lf 3309943) (lf 9076689879462610255894) (lf 855771350710796430)) (node (lf 2056381) (lf 6420241642551826022428) (lf 2056381) (lf 2056381)) (node (lf 53332287348809) (lf 123159530176596) (lf 53332287348809) (lf 53332287348809)) (node (lf 13577380161132323242064) (lf 1108015261108060268) (lf 13577380161132323242064) (lf 13577380161132323242064)))) (node (node (node (lf 10134560903) (lf 139104664527037) (lf 891787498379329544) (lf 10134560903)) (node (lf 15637749927) (lf 810740302842593320) (lf 1153022668267192376) (lf 15637749927)) (node (lf 8412670172896167502018) (lf 8264916056523206393896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106390194929471084095537232) (lf 1153059502712422412) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11745353871) (lf 3195157) (lf 882782498147827724) (lf 11745353871)) (node (lf 12953444521) (lf 1144046259834699888) (lf 1153049056546455632) (lf 12953444521)) (node (lf 1679437) (lf 8855446056262632734764) (lf 1679437) (lf 1679437)) (node (lf 7986864231) (lf 1130494776941264932) (lf 7986864231) (lf 7986864231))) (node (node (lf 963870386419851410) (lf 3244369) (lf 9002839851673342902292) (lf 963870386419851410)) (node (lf 101717107859607) (lf 900819985864507416) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 138550679928886) (lf 134704470319301) (lf 134704470319301)) (node (lf 130307900154029) (lf 1130537660042870852) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 4362313753) (lf 3473791) (lf 7969741127546529169444) (lf 4362313753)) (node (lf 8389107765) (lf 100066027552796) (lf 8389107765) (lf 8389107765)) (node (lf 119311374647496) (lf 137997836312584) (lf 119311374647496) (lf 119311374647496)) (node (lf 7986896947) (lf 630578719991365640) (lf 7986896947) (lf 7986896947))))) (node (node (node (node (lf 1138823) (lf 139104664461493) (lf 9445399573259522048008) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 548888) (lf 1107975676206120996) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 139648446742556) (lf 8523341871) (lf 8523341871)) (node (lf 1728667) (lf 891797947497889800) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111941) (lf 9445881521099197104318) (lf 9003056017858387312648) (lf 110512261111941)) (node (lf 15772016811) (lf 918829992434565166) (lf 972885277557784644) (lf 15772016811)) (node (lf 1646665) (lf 8855337967672552390696) (lf 1646665) (lf 1646665)) (node (lf 942115) (lf 1130538755930636302) (lf 942115) (lf 942115))) (node (node (lf 14161207443) (lf 3260711) (lf 6051198666989325418510) (lf 14161207443)) (node (lf 31339638579237) (lf 1144000075715018776) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062962225558880396) (lf 123156980039726) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129453998121) (lf 828753601303609382) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3825410057) (lf 3178857) (lf 9076770943156391444500) (lf 3825410057)) (node (lf 35737953558569) (lf 1080976068271767576) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426781003799) (lf 9371864833728054919240) (lf 65426781003799) (lf 65426781003799)) (node (lf 13503584177088541573222) (lf 138004547862608) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 2483134469) (lf 13798732086115580952630) (lf 8560027915313891016712) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 963856087935901724) (lf 1062940778772955174) (lf 88859811084653856798556166)) (node (lf 17248559295) (lf 98966650126366) (lf 17248559295) (lf 17248559295)) (node (lf 16980386013) (lf 1153006725885853704) (lf 16980386013) (lf 16980386013))) (node (node (lf 1946263563) (lf 141304358904033) (lf 666609716033650700) (lf 1946263563)) (node (lf 12684992653) (lf 963880282359513160) (lf 9076861041537218084932) (lf 12684992653)) (node (lf 57729259970569) (lf 8855446054063609479208) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 1062934734143586324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339626117) (lf 3211577) (lf 9076536752677232869390) (lf 99516339626117)) (node (lf 134702859493557) (lf 864783491727163416) (lf 134702859493557) (lf 134702859493557)) (node (lf 1071978770662473870) (lf 9371846808334429126708) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1049465172316979368) (lf 1130538757541249062) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 121508719730837) (lf 3482023) (lf 8707691947592964833302) (lf 121508719730837)) (node (lf 101717040857256) (lf 1144052852273938456) (lf 101717040857256) (lf 101717040857256)) (node (lf 122609976533143) (lf 8855446073854818779212) (lf 122609976533143) (lf 122609976533143)) (node (lf 1974385) (lf 1062977065811017832) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1105927) (lf 2089211) (lf 8560117987306438590472) (lf 1105927)) (node (lf 57727112241189) (lf 878307491057238046) (lf 9445615772429915291704) (lf 57727112241189)) (node (lf 55531042086981) (lf 116558836432926) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114603743) (lf 85221547048972) (lf 17114603743) (lf 17114603743))) (node (node (lf 918828892453707914) (lf 3326211) (lf 747674509326467084) (lf 918828892453707914)) (node (lf 12819226791) (lf 1080987068958376032) (lf 9076861042636729712710) (lf 12819226791)) (node (lf 1044953874296258756) (lf 7527136367765052981292) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443613413) (lf 972862741730230294) (lf 16443613413) (lf 16443613413))) (node (node (lf 84022336846697872777953286) (lf 3342661) (lf 8559964871516177481748) (lf 84022336846697872777953286)) (node (lf 65424633258023) (lf 900815587817930776) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309182611) (lf 9371846809433940754486) (lf 16309182611) (lf 16309182611)) (node (lf 68726792478797) (lf 891820488761327684) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 8191210140077751713934) (lf 3219847) (lf 1062931982679932950) (lf 8191210140077751713934)) (node (lf 2056383) (lf 8855211860285916020764) (lf 2056383) (lf 2056383)) (node (lf 53332287332377) (lf 123159664394326) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303419363565) (lf 1130537662861443182) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 11208351879) (lf 9445872513899808129212) (lf 9002902895471056437256) (lf 11208351879)) (node (lf 12416524453) (lf 918841537642201128) (lf 8707908139066776682552) (lf 12416524453)) (node (lf 8412670172895966150788) (lf 7379508369780556333096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958095064) (lf 828747553117241358) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 5435940877) (lf 3211543) (lf 891789697402585100) (lf 5435940877)) (node (lf 16174653609) (lf 17046986878) (lf 1153051255569743952) (lf 16174653609)) (node (lf 59928820162629) (lf 9372026947921477763116) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 1130511269615927332) (lf 7986798631) (lf 7986798631))) (node (node (lf 1677910037) (lf 3490135) (lf 8560172037099036901396) (lf 1677910037)) (node (lf 135801968418983) (lf 918839882200645656) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771141) (lf 8265060184905422045248) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104396091565) (lf 1153059506470518852) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6510092317) (lf 89620801110040) (lf 7969822192339821985828) (lf 6510092317)) (node (lf 12953559221) (lf 105563585773596) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 698134917183275016) (lf 761931) (lf 761931)) (node (lf 16577880275) (lf 9076428662987640897544) (lf 16577880275) (lf 16577880275)))))) (node (node (node (node (node (lf 286725) (lf 68727329415221) (lf 8559928836122088685576) (lf 286725)) (node (lf 319523) (lf 100066497314840) (lf 7969876235535350530084) (lf 319523)) (node (lf 12685058205) (lf 8265060165114212745244) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 1130484879457419272) (lf 1827037) (lf 1827037))) (node (node (lf 7305658333200028598407) (lf 69826975227967) (lf 1062924286098538504) (lf 7305658333200028598407)) (node (lf 12416524425) (lf 1135014319756378152) (lf 9076861034940148318264) (lf 12416524425)) (node (lf 12027736542807803314182) (lf 9371756729744811786280) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843877) (lf 85221681266702) (lf 843877) (lf 843877))) (node (node (lf 5435924489) (lf 3473693) (lf 1044912086343876620) (lf 5435924489)) (node (lf 131954281660588) (lf 756690501989793816) (lf 9445777919608686968920) (lf 131954281660588)) (node (lf 59928551661581) (lf 100067235512366) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 972867689868099620) (lf 15638257831) (lf 15638257831))) (node (node (lf 3825410071) (lf 3342681) (lf 8707754996888236507156) (lf 3825410071)) (node (lf 135801968320663) (lf 1135012667535654936) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 9371909865326282195008) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298240007368016167116) (lf 1130533262130511942) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 1335435) (lf 9298262528114529304756) (lf 675614716265152520) (lf 1335435)) (node (lf 6641602578041397330052) (lf 878288799225069596) (lf 828753596270444582) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 92369580261406) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 1130522262853320712) (lf 6510321749) (lf 6510321749))) (node (node (lf 109962438189190) (lf 70927023841345) (lf 9076861008551869251592) (lf 109962438189190)) (node (lf 11068532865973856059428) (lf 12080930868) (lf 1107993268392165444) (lf 11068532865973856059428)) (node (lf 48933703852103) (lf 8265060171711282511912) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876163) (lf 1130493676355878932) (lf 1876163) (lf 1876163))) (node (node (lf 29139004497941) (lf 3391789) (lf 9076473702282449567758) (lf 29139004497941)) (node (lf 64325255864341) (lf 819741997224149016) (lf 64325255864341) (lf 64325255864341)) (node (lf 13624729743) (lf 139649654702126) (lf 13624729743) (lf 13624729743)) (node (lf 13282160193960348811304) (lf 137999850012710) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 237595) (lf 3342697) (lf 9076861015148939018260) (lf 237595)) (node (lf 31339638497305) (lf 1135023662652096536) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441748119) (lf 9371954905720602493000) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175194347) (lf 140747891277904) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 9463472261) (lf 140204310192311) (lf 6789149491433807593480) (lf 9463472261)) (node (lf 127004935774343) (lf 10940022812) (lf 8707908129171172032550) (lf 127004935774343)) (node (lf 1153027620231151800) (lf 9297978755151535980574) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980353229) (lf 1130484879725854732) (lf 16980353229) (lf 16980353229))) (node (node (lf 5167751181) (lf 141304224555201) (lf 675616915288408076) (lf 5167751181)) (node (lf 8707709974640019669132) (lf 13423370312) (lf 1098987168514834502) (lf 8707709974640019669132)) (node (lf 99135754527527676485877768) (lf 9298239969427482083368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 1130537656821645332) (lf 7047258149) (lf 7047258149))) (node (node (lf 954862087519248530) (lf 3473723) (lf 891790796914212878) (lf 954862087519248530)) (node (lf 134702322458773) (lf 783720896249823256) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 9298167918430513791028) (lf 6510223433) (lf 6510223433)) (node (lf 7449960491) (lf 138001057972280) (lf 7449960491) (lf 7449960491))) (node (node (lf 990895282651873420) (lf 3309941) (lf 882787995705966614) (lf 990895282651873420)) (node (lf 516139) (lf 8264852999531353325596) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 9372026965513663807564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 62129856913489) (lf 1108013062084804712) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1543626759) (lf 68727329366077) (lf 882780299124572168) (lf 1543626759)) (node (lf 57728185999397) (lf 10603749406) (lf 9445624779629170049080) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 131951999451166) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 1062934733606715404) (lf 2089183) (lf 2089183))) (node (node (lf 25840603750411) (lf 3211529) (lf 828739302619283468) (lf 25840603750411)) (node (lf 16040452239) (lf 1135030264486920288) (lf 1062968266563715152) (lf 16040452239)) (node (lf 1044953874296242312) (lf 7822338316140471222316) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15369543845) (lf 1130534358420930582) (lf 15369543845) (lf 15369543845))) (node (node (lf 118208171532435) (lf 3342663) (lf 747678907372978196) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 1135002771930857496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 117659958689846) (lf 48933972254741) (lf 48933972254741)) (node (lf 68726792233005) (lf 1130522266879852612) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 253977) (lf 3473789) (lf 9076843001849941131286) (lf 253977)) (node (lf 2056363) (lf 7379508363183486566428) (lf 2056363) (lf 2056363)) (node (lf 12691792317210304249880) (lf 138553498501216) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141303419347177) (lf 1153059509691744372) (lf 141303419347177) (lf 141303419347177))))) (node (node (node (node (lf 286739) (lf 13724936101522781667380) (lf 6124985639985762959368) (lf 286739)) (node (lf 1368227) (lf 116559171977240) (lf 7969885242734605287460) (lf 1368227)) (node (lf 16980091037) (lf 116558702215196) (lf 16980091037) (lf 16980091037)) (node (lf 1810587) (lf 1130493675550572552) (lf 1810587) (lf 1810587))) (node (node (lf 2751537157) (lf 115457101795695841518534718) (lf 1152996279988125704) (lf 2751537157)) (node (lf 8560118005452542083208) (lf 918841537910636588) (lf 891820483728162884) (lf 8560118005452542083208)) (node (lf 15503794375) (lf 100066832859176) (lf 15503794375) (lf 15503794375)) (node (lf 827427) (lf 1044920335231418382) (lf 827427) (lf 827427))) (node (node (lf 1204243) (lf 3227941) (lf 1152998479011381260) (lf 1204243)) (node (lf 12282405043) (lf 900805692213133336) (lf 9076861061328427384936) (lf 12282405043)) (node (lf 130305886871749) (lf 7896107279136445759534) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781959) (lf 1062939682415673380) (lf 16577781959) (lf 16577781959))) (node (node (lf 48932092846103) (lf 3408225) (lf 1044916484390387732) (lf 48932092846103)) (node (lf 9076626847213796245654) (lf 963880277192015896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 9371954901322555981888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298226494919463764140) (lf 1153030366660919366) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 7158066364012550996100) (lf 69826975260727) (lf 8781325793804024987656) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 783715955829489692) (lf 9445561719338782097446) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 8855211861385427648542) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 1130533257969762312) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 70926889525345) (lf 9445831918823750402056) (lf 9597722763)) (node (lf 11611234445) (lf 1144014371850010678) (lf 9002983993249698086980) (lf 11611234445)) (node (lf 48933166964745) (lf 9371864816135868874792) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892547) (lf 882790749048438804) (lf 1892547) (lf 1892547))) (node (node (lf 83417800140907063963435012) (lf 3457327) (lf 7305649321597894688782) (lf 83417800140907063963435012)) (node (lf 101716973740197) (lf 1080950779503951896) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040648847) (lf 8264961099116549947444) (lf 16040648847) (lf 16040648847)) (node (lf 132506789388489) (lf 1130531060959739942) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1269907) (lf 3244399) (lf 8560027923010472411158) (lf 1269907)) (node (lf 11511056563710617518104) (lf 15033171992) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 135804250415303) (lf 138551887888456) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194287) (lf 1062968269717995608) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 10000375941) (lf 1112522164304265398) (lf 8560036922513145774088) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 1135014318951071772) (lf 7305793459875714990136) (lf 8486322024707362447522)) (node (lf 1614019) (lf 109961766567966) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 1130494775330652172) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049477) (lf 1157564759124213952) (lf 7231862344203410636812) (lf 95118293049477)) (node (lf 11142112669538808283150) (lf 13691805772) (lf 8707836089169320017990) (lf 11142112669538808283150)) (node (lf 128107668906183) (lf 9372080988917983051816) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564549) (lf 1130493676490096662) (lf 7852564549) (lf 7852564549))) (node (node (lf 1237015) (lf 3408193) (lf 1107963581578215438) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1008900880973791256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 139650057355316) (lf 5839167571) (lf 5839167571)) (node (lf 16040943819) (lf 1062950677531951160) (lf 16040943819) (lf 16040943819))) (node (node (lf 34636696838159) (lf 3228023) (lf 9445615753738217619478) (lf 34636696838159)) (node (lf 1548467) (lf 7527028272577902870556) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 117661971955796) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926084186193) (lf 1071986464089030764) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 4764917767) (lf 141304224719085) (lf 9002893888271801679880) (lf 4764917767)) (node (lf 11342766245) (lf 774711505823563816) (lf 1071957873766563896) (lf 11342766245)) (node (lf 125907571875973) (lf 7379472340983537303592) (lf 125907571875973) (lf 125907571875973)) (node (lf 70925010280529) (lf 1130537656284774412) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 11745222795) (lf 3244303) (lf 9002839847275296391180) (lf 11745222795)) (node (lf 11745468585) (lf 16107044931) (lf 1062977062656868432) (lf 11745468585)) (node (lf 13758980235) (lf 9371864818334892130348) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 1130538756467507222) (lf 7986815079) (lf 7986815079))) (node (node (lf 118209782145159) (lf 3490125) (lf 7969822183543728963604) (lf 118209782145159)) (node (lf 105015777091751) (lf 1008905279020367896) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530437) (lf 9371954895824997842998) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104396091627) (lf 1130533261996294212) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 794655) (lf 3383707) (lf 9445804904922567524374) (lf 794655)) (node (lf 8389140541) (lf 98966515908636) (lf 8389140541) (lf 8389140541)) (node (lf 123709622493385) (lf 139654083887216) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153054011731837160) (lf 6124949611188743929864) (lf 1153054011731837160) (lf 1153054011731837160))))) (node (node (node (node (lf 1204357) (lf 139104664576181) (lf 7969660047360073564168) (lf 1204357)) (node (lf 29140078370853) (lf 131954482479128) (lf 1062939679261327396) (lf 29140078370853)) (node (lf 8523358271) (lf 9298239962830412316700) (lf 8523358271) (lf 8523358271)) (node (lf 1826971) (lf 1130504670667014152) (lf 1826971) (lf 1826971))) (node (node (lf 40134926082057) (lf 9445881521099734106334) (lf 9076770936559321677832) (lf 40134926082057)) (node (lf 11745468587) (lf 11544059948) (lf 9002902928456405270596) (lf 11745468587)) (node (lf 14430036103) (lf 7822320299542938452008) (lf 14430036103) (lf 14430036103)) (node (lf 942187) (lf 1071941932995690510) (lf 942187) (lf 942187))) (node (node (lf 12013707411) (lf 3162407) (lf 9003074034455920082956) (lf 12013707411)) (node (lf 16308953267) (lf 1080949679992307736) (lf 9445840980998586548332) (lf 16308953267)) (node (lf 130305886822541) (lf 112161863598126) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 1130537657895387172) (lf 1908841) (lf 1908841))) (node (node (lf 31337759285257) (lf 3195235) (lf 1153002877057892372) (lf 31337759285257)) (node (lf 35737953558581) (lf 1144024264971190296) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254343) (lf 7822338331533634011208) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856929839) (lf 127553751547984) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 2483101701) (lf 13798732086116386390070) (lf 6789140484234552836104) (lf 2483101701)) (node (lf 56628540203047) (lf 918823944650850332) (lf 9445624769733565399078) (lf 56628540203047)) (node (lf 8657575993) (lf 95668115193886) (lf 8657575993) (lf 8657575993)) (node (lf 8389369885) (lf 1130537656016338952) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624270987) (lf 141304359002353) (lf 6051198665889813790732) (lf 13624270987)) (node (lf 12684992677) (lf 12885450816) (lf 9003056050843736145988) (lf 12684992677)) (node (lf 44535120437257) (lf 9298113868637915480104) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 1130522263658627092) (lf 1925283) (lf 1925283))) (node (node (lf 83418980840616371656237060) (lf 3359031) (lf 8707601871202370748430) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 774711497837576216) (lf 134702322573461) (lf 134702322573461)) (node (lf 130855441318030) (lf 105565196386356) (lf 130855441318030) (lf 130855441318030)) (node (lf 1080992019110461640) (lf 1130534359494672422) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 85837127663780156267462668) (lf 3375473) (lf 9445480645749396258838) (lf 85837127663780156267462668)) (node (lf 106115288719529) (lf 1144046255204073496) (lf 106115288719529) (lf 106115288719529)) (node (lf 118211661586583) (lf 116561923440716) (lf 118211661586583) (lf 118211661586583)) (node (lf 16040911023) (lf 1130537661385048152) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13221666949) (lf 1024123) (lf 7305739390291907379208) (lf 13221666949)) (node (lf 1384489) (lf 878296495940796446) (lf 8707746009480191049784) (lf 1384489)) (node (lf 1613893) (lf 112160789856286) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 1130511268005314572) (lf 8523603999) (lf 8523603999))) (node (node (lf 774704907278172292) (lf 3187075) (lf 9445471633052583362572) (lf 774704907278172292)) (node (lf 11142328850567594819598) (lf 14228414548) (lf 9003056051943247773766) (lf 11142328850567594819598)) (node (lf 119310502109321) (lf 8264952087519248678956) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 1130511268676403222) (lf 16443580645) (lf 16443580645))) (node (node (lf 30238650327059) (lf 3227973) (lf 9445804900524521013262) (lf 30238650327059)) (node (lf 31339772698647) (lf 1144008871808172056) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 105565330604086) (lf 14295916691) (lf 14295916691)) (node (lf 1941613) (lf 1130537659237564472) (lf 1941613) (lf 1941613))) (node (node (lf 999886538786652302) (lf 3342711) (lf 9445624760937472376854) (lf 999886538786652302)) (node (lf 1564851) (lf 7084324429206577840156) (lf 1564851) (lf 1564851)) (node (lf 53332287348761) (lf 131955623329876) (lf 53332287348761) (lf 53332287348761)) (node (lf 13577380161132323209296) (lf 1130538762238869612) (lf 13577380161132323209296) (lf 13577380161132323209296)))) (node (node (node (lf 11208302727) (lf 9445872513900345131228) (lf 7969885227341442498568) (lf 11208302727)) (node (lf 101716168335497) (lf 900812295390167080) (lf 8560262128882793775160) (lf 101716168335497)) (node (lf 7822338331541218279556) (lf 7379481348182792060968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345490649) (lf 698139315632504846) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 783713206178758790) (lf 3277077) (lf 7969876222341210996748) (lf 783713206178758790)) (node (lf 16174669993) (lf 16912769148) (lf 1071986461069115472) (lf 16174669993)) (node (lf 44535388921925) (lf 123156845821996) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927751) (lf 828752501791981604) (lf 7449927751) (lf 7449927751))) (node (node (lf 963870385950048390) (lf 3162451) (lf 9445561709443177447444) (lf 963870385950048390)) (node (lf 135802102669479) (lf 1008906378532012056) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 139650191573046) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104396091621) (lf 1107993270875504708) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 6509797401) (lf 3506559) (lf 8560036937906308562980) (lf 6509797401)) (node (lf 4094009373) (lf 7379562406379015110684) (lf 4094009373) (lf 4094009373)) (node (lf 123159866687688) (lf 16844980251) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577896691) (lf 7969624018563054534664) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1204359) (lf 1135041812513980628) (lf 6124994647185017716744) (lf 1204359)) (node (lf 99517413531813) (lf 1597464) (lf 1153011673150914596) (lf 99517413531813)) (node (lf 8523341855) (lf 7084306415907579953182) (lf 8523341855) (lf 8523341855)) (node (lf 2056395) (lf 1130512367248523272) (lf 2056395) (lf 2056395))) (node (node (lf 92368171745412) (lf 9408965512754617893054) (lf 9076842994153359736840) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 11678277678) (lf 1044942872669454404) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 109962437656616) (lf 44535120453701) (lf 44535120453701)) (node (lf 106994141370981130044981282) (lf 1153006726288506894) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14161436819) (lf 3309863) (lf 6051207674188580175886) (lf 14161436819)) (node (lf 31339638579221) (lf 756691601501437976) (lf 31339638579221) (lf 31339638579221)) (node (lf 1062970472097464460) (lf 9298167915131978907694) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13282160193960349040712) (lf 1130504672680280102) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5972893705) (lf 3211625) (lf 8707908119275567382548) (lf 5972893705)) (node (lf 35737953558553) (lf 13690830872) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426780905495) (lf 8855392028460266979400) (lf 65426780905495) (lf 65426780905495)) (node (lf 110621361578709332567834670) (lf 138004682096720) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 4630618117) (lf 140204310421719) (lf 8707601867903835865096) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 1008895937198424092) (lf 1098969576328790054) (lf 88859811120682653817520134)) (node (lf 12953559225) (lf 7527091324072197799966) (lf 12953559225) (lf 12953559225)) (node (lf 15101304989) (lf 1153059502443986952) (lf 15101304989) (lf 15101304989))) (node (node (lf 5167489035) (lf 141304358904001) (lf 8559955859918876213260) (lf 5167489035)) (node (lf 15906349229) (lf 1080973874818842696) (lf 972886377069412422) (lf 15906349229)) (node (lf 57730333810761) (lf 123156577386536) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876069) (lf 1130533258775068692) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670533) (lf 3277113) (lf 9445471634152094990350) (lf 117108525670533)) (node (lf 101716973625493) (lf 900812289282998296) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 112162266251316) (lf 5436448841) (lf 5436448841)) (node (lf 1080992019110232232) (lf 1153059504457252902) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 121508719730829) (lf 3178869) (lf 8781478923887937257494) (lf 121508719730829)) (node (lf 105565532897448) (lf 6198817663272125448220) (lf 105565532897448) (lf 105565532897448)) (node (lf 135804116066455) (lf 123158993305676) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129856946281) (lf 1130533264412213352) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1006706695) (lf 2056435) (lf 8707691939896383438856) (lf 1006706695)) (node (lf 31338833174537) (lf 963857187447529502) (lf 891813886658396216) (lf 31338833174537)) (node (lf 97926681115943860034904130) (lf 117658348077086) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321375) (lf 137998105182220) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046286980775231620) (lf 3350935) (lf 7969741114352389636108) (lf 7527046286980775231620)) (node (lf 11745419407) (lf 15033720928) (lf 9445795924111591833670) (lf 11745419407)) (node (lf 972888033719779464) (lf 105564659515436) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676933) (lf 1130522263792844822) (lf 15906676933) (lf 15906676933))) (node (node (lf 84023517438318590189256710) (lf 3162439) (lf 8707538824106122330132) (lf 84023517438318590189256710)) (node (lf 65425170161703) (lf 954858784151683096) (lf 65425170161703) (lf 65425170161703)) (node (lf 8929188018558074372242) (lf 7896125297933001785398) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68726792478765) (lf 1130512371275055172) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2080612377) (lf 3375485) (lf 1098960780235767830) (lf 2080612377)) (node (lf 1466539) (lf 94568469331996) (lf 1466539) (lf 1466539)) (node (lf 48933972287513) (lf 131955757547606) (lf 48933972287513) (lf 48933972287513)) (node (lf 16175194349) (lf 1108016360619688046) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 13355835527) (lf 9335178535360133824700) (lf 9076689871766028861448) (lf 13355835527)) (node (lf 11342749833) (lf 954870334661230632) (lf 9003056044246666379320) (lf 11342749833)) (node (lf 1630279) (lf 7822230227550390878248) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942040) (lf 1130504671069667342) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 122889) (lf 3277079) (lf 7969885229540465754124) (lf 122889)) (node (lf 16174817453) (lf 17046683715) (lf 1108019656671526992) (lf 16174817453)) (node (lf 44535388872717) (lf 9372080991117006307372) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 891802896575283236) (lf 6912794663) (lf 6912794663))) (node (node (lf 13745439023113) (lf 3178841) (lf 9076680871163843870740) (lf 13745439023113)) (node (lf 135801968418967) (lf 963875879145439256) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307415701) (lf 112163071557696) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057627309) (lf 138001997496390) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 532505) (lf 107212987154456) (lf 8560118002699601379364) (lf 532505)) (node (lf 12953559213) (lf 7527172387765978988572) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 1130480481410842632) (lf 761883) (lf 761883)) (node (lf 16577880243) (lf 9445363544462503018504) (lf 16577880243) (lf 16577880243)))))) (node (node (node (node (node (lf 548869) (lf 68727329169461) (lf 8707502788712033533960) (lf 548869)) (node (lf 352291) (lf 105564055535640) (lf 8560172045895129923620) (lf 352291)) (node (lf 16980091061) (lf 8855355975473992138780) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 698140414741495816) (lf 1810643) (lf 1810643))) (node (node (lf 1122313) (lf 115457138711704186634747966) (lf 1071931485487497224) (lf 1122313)) (node (lf 15637881001) (lf 1144006675268616232) (lf 9003083065844430651448) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 7379517376979811090472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 137998239399950) (lf 876645) (lf 876645))) (node (node (lf 663565) (lf 3522845) (lf 1062926485121794060) (lf 663565)) (node (lf 131954281660584) (lf 774704900767711256) (lf 9076861052532334362712) (lf 131954281660584)) (node (lf 100344827885064449117683724) (lf 8265006131814288850990) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577847527) (lf 1130522264732368932) (lf 16577847527) (lf 16577847527))) (node (node (lf 5972893719) (lf 3490139) (lf 9076689878363098628116) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 1144019866924613656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 8855446067257749012544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298240007368016167084) (lf 1130534361642156102) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 1597579) (lf 1135041811574325428) (lf 7969669054559328321544) (lf 1597579)) (node (lf 8412526040113757855906) (lf 878294296783290396) (lf 7969822193439333613606) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 6715389548831227346974) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 1044920334828765192) (lf 6510321741) (lf 6510321741))) (node (node (lf 109962438189188) (lf 70927023743073) (lf 9445795890026731372552) (lf 109962438189188)) (node (lf 11068532865973856059404) (lf 900819991971561526) (lf 1153029265336959044) (lf 11068532865973856059404)) (node (lf 57729796874311) (lf 8855355982071061905448) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876131) (lf 747682760227078164) (lf 1876131) (lf 1876131))) (node (node (lf 46731190542357) (lf 3440941) (lf 6125057700878335901710) (lf 46731190542357)) (node (lf 64324987297813) (lf 864777994168942616) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040681615) (lf 7379517383576880857140) (lf 16040681615) (lf 16040681615)) (node (lf 13282160193960214593576) (lf 972868789379727398) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 253979) (lf 3195245) (lf 9445831925420820168724) (lf 253979)) (node (lf 35737953443865) (lf 14362001432) (lf 35737953443865) (lf 35737953443865)) (node (lf 122610110881991) (lf 131954818023496) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194343) (lf 140754333728848) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 10000343173) (lf 1144050111280365782) (lf 7305658325498614562824) (lf 10000343173)) (node (lf 100617059360903) (lf 10469531676) (lf 9445777892120896274470) (lf 100617059360903)) (node (lf 565315) (lf 9371765731446508404766) (lf 565315) (lf 565315)) (node (lf 14832738461) (lf 738675560435449868) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 141303419248833) (lf 7969669056758351577100) (lf 42334217805837)) (node (lf 1433647) (lf 1135017070347386952) (lf 1107994367903793222) (lf 1433647)) (node (lf 119310502125765) (lf 9372026945722454507560) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852630117) (lf 1107970730417373204) (lf 7852630117) (lf 7852630117))) (node (node (lf 954862087049461892) (lf 3506491) (lf 1044913185855504398) (lf 954862087049461892)) (node (lf 6936804533563976614036) (lf 810742494416699416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965257) (lf 9371954894725486215220) (lf 7583965257) (lf 7583965257)) (node (lf 16040960235) (lf 1130522266074546232) (lf 16040960235) (lf 16040960235))) (node (node (lf 8117414155484147122316) (lf 3342709) (lf 8560172038198548529174) (lf 8117414155484147122316)) (node (lf 417835) (lf 86871887822876) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 138552156323916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926084202577) (lf 1130538761970434152) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 2617368583) (lf 114852675792889672658288700) (lf 7969876220142187741192) (lf 2617368583)) (node (lf 57727112224777) (lf 1134996726899245086) (lf 972878680488017976) (lf 57727112224777)) (node (lf 117111747322053) (lf 9298239963929923944478) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 1130533258238197772) (lf 1826975) (lf 1826975))) (node (node (lf 9961448981879698046982) (lf 3260681) (lf 7969822179145682452492) (lf 9961448981879698046982)) (node (lf 96218744414351) (lf 1144037461594194016) (lf 1098997064119550032) (lf 96218744414351)) (node (lf 1663051) (lf 8265060173910305767468) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 1098963531296833558) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 100615985488007) (lf 3490121) (lf 7969741118750436147220) (lf 100615985488007)) (node (lf 101717107957927) (lf 1144009971319816216) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 9298122883533751631926) (lf 64327403610133) (lf 64327403610133)) (node (lf 110016824881924623630630988) (lf 1044942876092203076) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 4362330137) (lf 3506557) (lf 9445777883324803252246) (lf 4362330137)) (node (lf 2056347) (lf 7527082315773431414812) (lf 2056347) (lf 2056347)) (node (lf 123709622509781) (lf 139653010145376) (lf 123709622509781) (lf 123709622509781)) (node (lf 16175177961) (lf 1153059509825962102) (lf 16175177961) (lf 16175177961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13724904574675183108148) (lf 6789068426640514777096) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 117660831105048) (lf 8560181053094384680996) (lf 1400995)) (node (lf 9298023808193998979228) (lf 117658213859356) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1827027) (lf 747682759421771784) (lf 1827027) (lf 1827027))) (node (node (lf 2751668233) (lf 141304358953199) (lf 8560262102494514708488) (lf 2751668233)) (node (lf 3154485291) (lf 963864884028997667) (lf 7969885260326791331908) (lf 3154485291)) (node (lf 13490512007) (lf 8265006128515753967656) (lf 13490512007) (lf 13490512007)) (node (lf 942183) (lf 1130531059349127182) (lf 942183) (lf 942183))) (node (node (lf 1543675923) (lf 3260709) (lf 8560262104693537964044) (lf 1543675923)) (node (lf 12148170899) (lf 918820090991050776) (lf 9445840978799563292776) (lf 12148170899)) (node (lf 112713566560397) (lf 109962840309806) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781927) (lf 1130533259848810532) (lf 16577781927) (lf 16577781927))) (node (node (lf 1677893641) (lf 3490145) (lf 1062930883168305172) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 1080973869248479256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 131954281152576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298240007367613317292) (lf 1153059506604736582) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 1089541) (lf 65428660084791) (lf 9076473698983914684424) (lf 1089541)) (node (lf 1368103) (lf 810737553593761820) (lf 882796791798988838) (lf 1368103)) (node (lf 17114325167) (lf 9297933719155262193694) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 1071941932593037320) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476770955) (lf 70926889525313) (lf 9445840926023005159432) (lf 11476770955)) (node (lf 15906218155) (lf 1008911880586788928) (lf 9076770969544670511172) (lf 15906218155)) (node (lf 57729259986953) (lf 8265096200508301541416) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 1130511268542185492) (lf 1892515) (lf 1892515))) (node (node (lf 83418980732527781374738436) (lf 3375413) (lf 738668409583337486) (lf 83418980732527781374738436)) (node (lf 101716973740181) (lf 10603446296) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040845455) (lf 8855256909476329340980) (lf 16040845455) (lf 16040845455)) (node (lf 132506789388457) (lf 1062940781927301158) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1269899) (lf 3285391) (lf 9445471638550141501462) (lf 1269899)) (node (lf 11511056563710483300376) (lf 1135030259721961496) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 119311441649815) (lf 139651399532616) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718443) (lf 1130533263338471512) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 11074117765) (lf 1144050110474928310) (lf 8707610875103090622472) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 1144003926019784732) (lf 882806687403638840) (lf 8486285992611741450374)) (node (lf 1630403) (lf 7896125284738862252062) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 828747552983023628) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093893) (lf 1157564758318907584) (lf 738667310071709708) (lf 112710479093893)) (node (lf 11142328850567594852390) (lf 1135019269370642508) (lf 9076770970644182138950) (lf 11142328850567594852390)) (node (lf 119310502125705) (lf 8264925065921484406828) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564517) (lf 1130494776001740822) (lf 7852564517) (lf 7852564517))) (node (node (lf 30238650343447) (lf 3547567) (lf 8707908115977032499214) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 1080958476085461016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102158438002440724053245970) (lf 7379562420672666271798) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943787) (lf 1130533261190987832) (lf 16040943787) (lf 16040943787))) (node (node (lf 105014031999119) (lf 3252619) (lf 891795194960723990) (lf 105014031999119)) (node (lf 1548459) (lf 7822176177757792567324) (lf 1548459) (lf 1548459)) (node (lf 48934106603593) (lf 9298122900026426048596) (lf 48934106603593) (lf 48934106603593)) (node (lf 70926084153425) (lf 1130534364192292972) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 4765048839) (lf 141304224653533) (lf 9076680864566774104072) (lf 4765048839)) (node (lf 12416524455) (lf 878296496611885096) (lf 1098979471933440056) (lf 12416524455)) (node (lf 125908377247941) (lf 7527046293573482151976) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510288977) (lf 1107970729880502284) (lf 6510288977) (lf 6510288977))) (node (node (lf 10671480967) (lf 3457297) (lf 9445561705045130936332) (lf 10671480967)) (node (lf 12953444525) (lf 16107724912) (lf 1099005860212703312) (lf 12953444525)) (node (lf 1925323) (lf 8265096202707324796972) (lf 1925323) (lf 1925323)) (node (lf 7047274567) (lf 1153059503383511062) (lf 7047274567) (lf 7047274567))) (node (node (lf 819742003734659206) (lf 3178833) (lf 8560117993903508357140) (lf 819742003734659206)) (node (lf 105015777091735) (lf 12080021528) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704738771155) (lf 131953610063926) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507057873101) (lf 1071964473856475204) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6510092319) (lf 3408255) (lf 6789149506826970382372) (lf 6510092319)) (node (lf 4094074925) (lf 7379517370382741323804) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905638600) (lf 9372081028500401651824) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1990771) (lf 6789032397843495747592) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1335429) (lf 134706483601589) (lf 8559955857719852957704) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 286744) (lf 1071946878650286116) (lf 88255274414894044227608610)) (node (lf 4228309039) (lf 9372026939125384740892) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 882790748243132424) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 9445881521099734106302) (lf 9445705818034183798792) (lf 79791760605869319544422404)) (node (lf 11611234443) (lf 1135014320024813612) (lf 9076689904751377694788) (lf 11611234443)) (node (lf 15503777927) (lf 7896107275837910876200) (lf 15503777927) (lf 15503777927)) (node (lf 876611) (lf 1130534357884059662) (lf 876611) (lf 876611))) (node (node (lf 14161191059) (lf 3211559) (lf 9076861010750892507148) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 10469212184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062970472097464516) (lf 8265096203806836424750) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129454227529) (lf 1130538757407031332) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 48929945329673) (lf 3228003) (lf 8560262109091584475156) (lf 48929945329673)) (node (lf 31339772813353) (lf 954875276826345496) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106488855) (lf 8855355999663247949896) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826572574767) (lf 138004279394384) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 4630585349) (lf 13798732086116386258998) (lf 738665111048454152) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 918841536836894748) (lf 972868784883367974) (lf 88858040197222780681601030)) (node (lf 11806492703664705601592) (lf 6715425577628246376478) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101305045) (lf 1107970729612066824) (lf 15101305045) (lf 15101305045))) (node (node (lf 7453250302387237781643) (lf 141304359002337) (lf 7231790286609372577804) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 918844288233209928) (lf 9076843027138708570180) (lf 11611185293)) (node (lf 57730333745221) (lf 117659019165736) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990851) (lf 1044920335634071572) (lf 1990851) (lf 1990851))) (node (node (lf 99516339626131) (lf 3424567) (lf 8781388847497343172622) (lf 99516339626131)) (node (lf 103916265447589) (lf 810740295393411096) (lf 103916265447589) (lf 103916265447589)) (node (lf 130856783528078) (lf 7896107282434980642868) (lf 130856783528078) (lf 130856783528078)) (node (lf 1080992019110461608) (lf 1098969578946330662) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 103914386137229) (lf 3408241) (lf 7231952421693516349462) (lf 103914386137229)) (node (lf 106115288703145) (lf 16912449560) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116164759) (lf 9298113888429124780108) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114718383) (lf 1130538760896692312) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 13221798021) (lf 1040507) (lf 828737103596027912) (lf 13221798021)) (node (lf 31338833174565) (lf 783715955963707422) (lf 9002893914660080746552) (lf 31338833174565)) (node (lf 46734412161093) (lf 9298077834343338311710) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 891797947766325260) (lf 15101321431) (lf 15101321431))) (node (node (lf 918820095354028164) (lf 3195139) (lf 6789149493632830849036) (lf 918820095354028164)) (node (lf 11745452199) (lf 1144031961552699427) (lf 9076843028238220197958) (lf 11745452199)) (node (lf 128106595131529) (lf 98967589650476) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 1130512368188047382) (lf 15638241477) (lf 15638241477))) (node (node (lf 47830836371475) (lf 3260741) (lf 6789077440436839301140) (lf 47830836371475)) (node (lf 65424767508519) (lf 819750793317302296) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 7896107283534492270646) (lf 16309215443) (lf 16309215443)) (node (lf 68727060930667) (lf 1130538758749208632) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 999903581552459926) (lf 3449251) (lf 972859988790345750) (lf 999903581552459926)) (node (lf 1564843) (lf 7379472334386467536924) (lf 1564843) (lf 1564843)) (node (lf 48934106505241) (lf 9298239993616737894484) (lf 48934106505241) (lf 48934106505241)) (node (lf 13577380161132188991568) (lf 1153059509154873452) (lf 13577380161132188991568) (lf 13577380161132188991568)))) (node (node (node (lf 13355786375) (lf 9445872513900345131196) (lf 8560181037701221892104) (lf 13355786375)) (node (lf 128105521160359) (lf 900827139132686376) (lf 8781623057767711047736) (lf 128105521160359)) (node (lf 8412634141899923931268) (lf 8264925063722461151272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474265) (lf 738675560569667598) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1006739465) (lf 3326229) (lf 8560172032700990390284) (lf 1006739465)) (node (lf 16174817455) (lf 16912449603) (lf 1099008059235991632) (lf 16174817455)) (node (lf 59928551710789) (lf 9298167914032467279916) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927719) (lf 1130504672546062372) (lf 7449927719) (lf 7449927719))) (node (node (lf 963870386419851398) (lf 3424597) (lf 7305793440084505690132) (lf 963870386419851398)) (node (lf 135802102669463) (lf 12214255640) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007239381) (lf 109964048269376) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507057823949) (lf 1130538759554515012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 532509) (lf 89620666875928) (lf 8707610890496253411364) (lf 532509)) (node (lf 8389107757) (lf 7527136358968959959068) (lf 8389107757) (lf 8389107757)) (node (lf 123159866671304) (lf 138004682096667) (lf 123159866671304) (lf 123159866671304)) (node (lf 16443662547) (lf 8559919828922833928200) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1335431) (lf 1135041812513980596) (lf 6789077433839769534472) (lf 1335431)) (node (lf 99517145063557) (lf 138549404860440) (lf 8560262117887677497380) (lf 99517145063557)) (node (lf 12953575607) (lf 7379454321087469649950) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 85221278613512) (lf 1663131) (lf 1663131))) (node (node (lf 109960357789828) (lf 2105473) (lf 9445777875628221857800) (lf 109960357789828)) (node (lf 1417261) (lf 1144009973803499566) (lf 1062957271447371844) (lf 1417261)) (node (lf 48933166964805) (lf 9298059825442386935848) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 1153059502846640142) (lf 1892581) (lf 1892581))) (node (node (lf 7748434236364146507923) (lf 3326247) (lf 6124994650483552600078) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 774706000279355416) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854107422429315212) (lf 9371954891426951331886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960349040680) (lf 882796796832153638) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5973155865) (lf 3228009) (lf 9003056024455457079316) (lf 5973155865)) (node (lf 31339772715033) (lf 1135019264605519896) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038939215151126) (lf 116561655005256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13503521126143666995246) (lf 134150821412944) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 2483200005) (lf 140204310421687) (lf 9002749773083725561864) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1008913529384468508) (lf 1107976775717748774) (lf 88859811120685952352403462)) (node (lf 141300197728441) (lf 8264961087021922041886) (lf 141300197728441) (lf 141300197728441)) (node (lf 14832804045) (lf 698136016963354636) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932939) (lf 141304358772929) (lf 8707529812508821061644) (lf 42333143932939)) (node (lf 15906218125) (lf 13422362659) (lf 1044943972181082182) (lf 15906218125)) (node (lf 48933703852041) (lf 9298167911833444024360) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315726437) (lf 1071941933398343700) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136348821) (lf 3309881) (lf 747675608838094862) (lf 117110136348821)) (node (lf 134702591025317) (lf 963862685005709336) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192781) (lf 116560312827956) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080992018976014504) (lf 1130511270958104632) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 846763051944411276) (lf 3195253) (lf 9002839852772854530070) (lf 846763051944411276)) (node (lf 105565532881064) (lf 6420178592157042720796) (lf 105565532881064) (lf 105565532881064)) (node (lf 9076798002144061571270) (lf 9298167931624653324364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926084202605) (lf 1130534363923857512) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 1543577607) (lf 2056427) (lf 9076626821371245559816) (lf 1543577607)) (node (lf 57728185999399) (lf 1008895937332641822) (lf 8560181064089500958776) (lf 57728185999399)) (node (lf 97926090784102505085681668) (lf 8855446048566051340318) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827031) (lf 972862741059141644) (lf 1827031) (lf 1827031))) (node (node (lf 918828892453707908) (lf 3449251) (lf 8707610877302113878028) (lf 918828892453707908)) (node (lf 16040452263) (lf 15033172035) (lf 9445831952908610863174) (lf 16040452263)) (node (lf 1044945627757707400) (lf 7527172396562072010796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676901) (lf 1044920335768289302) (lf 15906676901) (lf 15906676901))) (node (node (lf 84023517546404981246148614) (lf 3211591) (lf 9445408587055846572052) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 1008901980485435416) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 112162400469046) (lf 1744981) (lf 1744981)) (node (lf 68727060930637) (lf 107762542051396) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 253981) (lf 3391869) (lf 1107967979624726550) (lf 253981)) (node (lf 1466523) (lf 7084333436405832597532) (lf 1466523) (lf 1466523)) (node (lf 53332287234073) (lf 131956428636256) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303419363561) (lf 1130538762373087342) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 11208417415) (lf 2089087) (lf 9445624753240890982408) (lf 11208417415)) (node (lf 15637749925) (lf 1080956280485314600) (lf 9076843020541638803512) (lf 15637749925)) (node (lf 56630687899719) (lf 7896017203845363302440) (lf 56630687899719) (lf 56630687899719)) (node (lf 140752589668572) (lf 882790748645785614) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5435940873) (lf 3293463) (lf 8560181039900245147660) (lf 5435940873)) (node (lf 16174817449) (lf 17047249022) (lf 1153056753127964752) (lf 16174817449)) (node (lf 59929625501773) (lf 8264952088618760306734) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040927463) (lf 1130512369127571492) (lf 16040927463) (lf 16040927463))) (node (node (lf 31337759301653) (lf 3211609) (lf 9445615752638705991700) (lf 31337759301653)) (node (lf 105015642742935) (lf 1008911876090232856) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 8265096213702441074752) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104127590605) (lf 1130522267014070342) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 794649) (lf 92369915805720) (lf 9002839860469435924516) (lf 794649)) (node (lf 12953559197) (lf 8855337961075482624028) (lf 12953559197) (lf 12953559197)) (node (lf 778315) (lf 698136016694919176) (lf 778315) (lf 778315)) (node (lf 9224480056519836713138) (lf 5534662808028219293704) (lf 9224480056519836713138) (lf 9224480056519836713138)))))))
set_option maxRecDepth 524288 in
private def p41319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70aa43d465290b07fca3ac1f9162d51b60f281f11789516ea3b81e518c1512e32181c285c751b426a844d0132026ca3a8b2703524c7420481c3038a0324a2582ed05f6520ca2d802d027211ec34f82e30f72216c1f454838d5e0b8c3dc885b2699512e593840903864c7422683e5052e04e423d86e110fa512aa40c66728f9512ea258891280e2332a25d44b0cf61ea4466547f885a4e026bfc849108e0e142e04d33a87a266a5bfcd3316fe08045d78b6d100e2e825bfcb7b0a822dfa699c1ff03fa35fc69988071b1551f6a3b947b83ca51e60fe8c4aa8ef2cbc0f68baca8eb0beca39863d0c922342a39d46f28e307c40fe8bfaa8df2c5c0fb8b82a8db135436e87db05f20afc15e946d10de14443c2546d964e51ae0d481c4a8d310843dc4b2796062c4c585c65d0cf52c0e58581fd03d607dc5814b0ba8d22c2c0ef8b26a8d307940f88bc296272c4c10081f917f5519e9f89465982207c45d65463815a035aa30c1af0352035aa2fc5530ffd51764af89bf93b626faa2dc0c9038604540164297841e0a5c016545986ae08f246ac8d528af25742425455803e1aea449c6fd090b112424242e385c6224c3dc5453889201bc2435451921e270e4d789c2a89f0c341f4544d869e0efa802c1012009512e46888cb112219eaa24c0550285511e106870b0d75236648e88d912c61222a22d33311c5510e08d85a50ab9510632c8532a87f09d43858075049d50f646a895d090950ee999899a92df507c4b7543992ba276447154378982129c70e54359eaa0c84762543393c625de4eb8976a64b215499254318f6e03d4299542f889a1354a16c04b08f150ae35d885d0ff61882a14c4d30e69509e02a8478a84b1bfc39b5423882610daa10c44708c1507e4ec895ca83b0d5c643541b84060862a0cc1f703e22e02a0bc073013d455e0c781830336455aa0ac07100ee14caa09d4131c0e05ec7015413831e060c75054118dfe1cd2a07d33b16f150360418532a80b2174a02540b888e1b0c2598460a8130abc1f454078cb219eaa02c7f70c41500e19086c5007e086aa00c6c3096e1c8a9ffc3ab122a276449c4295852a02cc07a53fd8226050a06fc6690862226a06dc0db0026037a422c63f08ce146240cc85b0cc2211444c48139032204c35d53f987ee1d9443445fb8356075a285c65b27f1141e28385fb0a154fee319875f26494fe642d88bf27ef109444d53f58c1a18140ec53f39bbe22846f353f183fe4fbe0fc81ed1605378e6f18d8d1b0e22846c54de3a7de378c4528de0a7df22a44578de896274fbc58981f716fd4fbe0f881fd17f121ee322887aa7db13bc42f86650f5e226c1eb87528297216443c887b0fea1b6c35d4145828a00540a5428184160124371833f050208aa59acb35160a10240df40a7814e004405253eb80e602929f4c05508e9262e990898aa733002c0009398a7cf10bc9df53e58dae11ca9f1c20d06e609dc12853e18d8a08629efc20d04de0dcc12853dd8b5a12622b9c5730b0218829edc70504a14f66106870504e6093a9ebc6eb0f861c929eac8390d121c8a9e9c7f506ee21329cdc00b00024e6a9e8c31507d14f3e31f851ca79b0c341c453cb80aa051a9e4c0550b0a051a9e3d3a312754f161929218a76b27644cd4009801200049da83aaa72b06a49ca53c391022ee29e0c11302e94efe42d889ca77b26bc49e53bb910235d29dcc44d0416015c01653b78aa218829dac133275a24ea9d9c6dd0a2211ea9d8c63f0c414ebe9d48722a6cb00240009364a75b276c47949ab93b226aa4e2c8d913894eae2da8620a7534e8c4ce53a78dca015c23b53a5931225629b2c13326ca17829d1c9db12154e863fa884ca73f0c641dc4913822a0fa246ec8dd12254e760d780b685af0b6c16b83e8a7371b0c391935f08c54e662f0936708c526064d78980a72f0c9469f53958c420f4c0e353938c724e462748518a71f1c3c128538d841a094a9c5c11902dd4e26089816ea63718f498d5387827a4e1609c802ca70718fc2c453818cce06ac07981d8a6db06a49b6537f90b619943db889aa6fb08343888252a6d706a49b5537b92ae4de64d788f49353273c4d453778fea20729b2d36511e54dd642c887aa6e7276c4a953718e2209429b7c9a9139e25524bdc9e1124925e64c8897a91bf237c4bc535d83524d729b6c64726d70ffc0e2536992b22624488536792a64d964ed897ea63b191c98e53638d3a4c7e98f8950a6bb19249ae53618016000436184610e464d7e4a989db13394d7620681c4a6b71d1c3c3535993721f4a9abc93313ae278a9aac7010e694d4e36a881f0d561cd239fc69f10911cf639e869f0e7d27ae3838848937327ac4f689b491c323844dc5351a64227729a7c0cf03894d36107821107d14d2e08c802ca69313b43105347a67e10da9a2c11b03ad24c64f08930a647114422986208faf4c8c3eb53438ec20a9a9a0c29508060fa299fc9df12994cf62ae8620a67707f40fb8b0ca67307140e08405028d4cde3708478a66b2424999c9d91229264e46a89930d394cc6445932f93e624b64dd892ca65b0b4c4da892b93da24aa995c11300594ca60d581d8a64f15442c553258fa621a4991c9b713bf27844ef532193da27aa98fc9d913254c760d480d3263710240e253198182030c67441c38352070a98bc4ef0a61) (q (ReplayFast.packedGroup 6 0x111c366856308c5544e4a48965090954461928132890711244b08482a85b113c265942c8b8f1bb4134883907561fbc18c88228b8b171430785c6aa1f1fd437086baaa1b159423154f7a9ea53dc0af550b8bee122c2f85509830a47e2a83c6e10af650ba99bc44d266d541602f815f0006025aa81c183012d54061af94e0a9ff25244d2871ea9fb126c26387230d86480aa7dc0350062433aa7cc449090e0574a7bd4c712c153d637c859d090d53cea40806329e3268ca77c09729db262447454eb80e6028a1c7c70d00ee12621c6c38d07aa0e3aa74c0452941539e36a873aa9cb0194055800ea807080ca0154e3903a0c443c554e1840a533aa6fc175002a027aa6ec20506ae097c11e943b0e49536e35b86ab29b316bc24c54d7802a00440b754d5802205c2a69d445012d534635c86ab05ba01ec12754cf8de201ac11e54cd840a043c0bf8355047a532e0af94c99236531e4d788fca97f0a2c1a8c4d9014d0d361a883cd069952ee32f848b0b7d4dfe31b93718cae19ea86bc08326e1431e32c867ea18b1a74419899513b6272a5bfc6650f5222525a3c42f26fd05de022809d003603620b9c177003a05ca1d0c3a11215281e37686c10fe21c744cd89d9139220d2494c20b009e0892485cb6f074e34d2413c4e90a65208631b878f8bda19ea3c5c8270d462082207c02301964ce2171c78f0d421e2a0e2c8550c6603149fc8765054e06f64f281bb937624a205ac5390a6202d407a40b78132026c26b84cb09aa0b8c0e2828504fa09c405b86810882103a05bd4bb07a20f2ca3e9493162610142068a0728fa0f441e783cb089a126c12a81bd1216044c01681bb016e18440ec41bb83a206ea485cb13089a07043218647276611ec35e86e11216041c5bf911121da431488a490ba97e431c86b890b168e52ac3914b47a42649a4976918d06420a845a354bfa2064b8c95e890b29031bbc39141bd9626281ca3e83d307a20f2c22681bd290252fc0ec54c593362764a61c95d11255306372822ca97f02b401680d90a1e4d120ddc44d022606ec05a802c837710141e983d10376051ca5ec5750c4152ee1ff9486a97302b406a54b78fea1b8440f440fa96e0f2c1e68b0b0cba18f431b863b155e17ec20786e10dca4ff41a654b7a91a2c0aa5ac3d1079619740ec54b381d600b2a58c34f077152be214842d04a5438e22686e5045a04dc09f802d019611ea0e2c4d5038a132c04c809b21c65234a3954ad8d7200b2a4fd47b29132cbc0f58b8283af044c0b840e9885a07640eb82d901d24d2e9a583e8a1c71a0417982ff117e10ec871949f161619743049488a93f03d427894070cb252262988aaf27eb1a7c35087b8a1c7438c9fa9406a9071b7428a878ea7eb18f4a4a50e3a7ea2c2a0e2c2e309aa132c26b809901360a1413e8271038a438c06a8b1328ce06bc0569488a1c7516c87182f30d05438e0d481c5089a52b405680d908d2143c28986670a62070c87182ff0f4a1e9c50386bb005a21742ad8620a1c706a41828423088a438c42f9483293d52b60d4844d295a144c06581c3295e0c1421181d303b2044c309934d005952be0d482ff140e00b4089866703a952b606c80b10cce14caa44c4230cce0762a25c1ed16414cc63098532a1c74d34871802ca1d30b4c42b9330a1c704541f4874f0539071624d825521c6519c0d481c4a1c7126c12a81ab038a521a86bc19f032645aa863d0cf220a439485d82030d8a52ac9d79402969725244d24925a89624920e2c44d037e071432186490c8e4ecca44847b0d7a2d2c08390e9218e43ac87190d70f961124377806f1a661c9a863c107218e437c88090fd8de201bc86ec72321a323544cd50c78f96431486890dd21fa080c378806f08921c9c4cd89d9122a257411e848706a60d542c993c1218d43a6874910f222643160cf866f169a2ebc3b28b9896974314977910525c6484c93492ed04324f1c5a550c5a9561c8c4cd89d9122a257448590cf21f6439486d8203089201bc11e848706a60d542c993c12189242e4d089af127a242c97292f7169649aaa55c6ef0de248ca485c99d1342276c4d7890b127a52ac10c91f91696486210cc20300760a8410c4b4b833e2d2c0628b99173e52b45cb4b4b969a2d2c5a994ad8402201c1d754aba5ce499c91b9211064608141508216a953044c0a354a78846516aa52c0ad01e9528e32f8620a94302b406c549f8352182c30981c303ae076408980ad00595276100949b83fe2e0aa4cc85b10b22332427c7f51045212e42586ab109d30ae5a681e518550b8e17c82e2a89727844f7534583564d1431041398272512a62fcc5f175607b45964c5f83ca07fc62f54778e1e094aa2dd45b03fe51daa4bc639280d5256a488b1703be2cbaa48c1e503e22f1a593c605164d0b8e26a868305c6132c9c2c6590cf62c9e304853085c71354226809901360b8c35a86a105f22c9c58981a9263a102423d8643038a070c0649384964f1134557867b164e185498e8409263603240e1938508f52abe22686370c7211ea171c2e32921281e557820103fe281a557caaf03fa2842a49c66703ad524626a868105f21a0e341948f83fe07f46c44683970608045d646818d06181434042e385f20b8aa46c63d280d0d8e1b1893793e2275c49b548b8e0e223c4245489889a1b8423d86430b0a) (ReplayFast.packedGroup 6 0x47c403087010dfa579cac592112ac603f4081819d225e433c04b8003006e547c90191a90dae165ca7c8c8f8e6e07240f581ed0fd6529434082f7191d562e1bd91f100c255b4ab180970336063c0c191f922c246a4ad2958aabd316c40ba55e786f647c4030828723f2558caf392110342025c00184838906547c8d44483834201841aa859702be23f44d78482abcf0dec8f880612ac60a1c8fc956d0336025aaf2c56924310dee3808f031e020834af2920b27ba4844139824f04a256d41ba837b070a480c8fc91a9088e00dc0d0805f012e23944ed8953109e545423192190abe1b543fa881d080e0b5a9eec44f0e0213349ee55e5841a1c04031827304a20d4c1ba838523f246a40c495e5012e000cab692110b2e057c47e89af12c25782af2c06311d6578e4a489652bc3530caefd2172bbb1bd424255db8cc2226aaecc6710bc5575e16c82af01660a72aeac63b280d574e22684d30af61cf441193e5103a1fac203887aab831cdc39d87eb0fc2134c90e921724222204aaf859512c6570441955d18d9a4862ae7c50d0c415736031955eab9721b446555c986f60e041f455c789921ce2ae2c94913a9570e340921d112e19c44408de6a813276c4ca869c90e71e143c48873281157064c489d2ab7f1b4c12a958cab7b1b4c12a87012b1956ee1068250938b27144ac55b993b22722adbc8810d0219c46f355b58e061324ad9c6d70e7556c60ce9210aaef486c90b92151e060eec1de843d088610e490e8897031e22048b08341243221dc4318df086771fc490c8f0309a615ec39e9577103a4f943f5833b10f556be2c28341104556b643f87bb0fc2485cad5c7430f3556a60c79160ab4f257c44955a586ee060c8d455658d461fbc39b869d0fc25592ad1d21b1e061fac3f0921d2b43225c9e19216ab3f19c490e559d8fce1c0c36982870e6d564e90d86d31e06083413b82510e6e0db43ec87e52b25566e102806128b31beca2c559989921cd2acbc37504a15656223803708c5564e44b9217243a220466555918e0a1b4cac7c2732b1b1f9c39b556b889a55aaa8bd5170f09562e2d893c0ab0f1fd4436881cab0723944ed89532b06561cac4c2871939561e2649203088e00dc23184612a2a1594ac2855f0a0a48648b0921b219e0d041af804d295246a2ac2c4472b09560e030820511ca23a44ed898912a6247411e86910df61bdc90d92172b0613249019585806e118ca8a8565109e48641a09160ab070a1cac0c7e10e7920ee1a98355107655fe2de91a890771c0c2278499109a13243fa92032afa486241bc83b0d1e20daabec0372a29213e01b84632a2a157c90c86d5109d55ee10286fb06be08f2abcc277193955de3f787f124321b5441155758b26211aab5c0552ad555ce10286fd04794f8e38293e2aae3224c8f8556f8abe15f42319202aadb00bc01b803322c2480c2be844d0dae55ae2698478aad3223c37e82050892522c42586b10b261ee424382c72acf258ca62823aaacb1d0c90b556391d655864a489651125557e22486f90b2a121aa61c2df27b152ae16f824e8eb31d64a55849b298640dc03b8075241647c425592112ab647e412f955daa0e486403a91f100e646a4008801d06aa0614aa894e122c224542be89d9028e24e4a9fc3190755530e07e84af225e01f490554ab8eb2485402d953f206e01dc0398075241646a48f894ab0892530c12a825f23f2029c26a92110b2e121c4b18989123a268c38e95558f925554221921ca987530c4ec899b0e45556e14280a6aa7f485402d80fd225e01ec03e807923e252ac90591a904c2515c4ec899b0e421eec3de87c9242e4874a89953eaab310c433485faa96310a4a5855578fe220e2aaac2050f760c1c1639553847e0d4c1de54ffa9fe247aaa8c355064a4ffca70554f80220084370954d8af611e2aa5c6f106aa5384a1d953491ab15f40a14759a42a016c90188d5206e00dc25d80fd225e01ec03e807923e252ac90591a904c21d640c194f0aa930aec15683e8a9934dcc4af549fa43215a48b048d5a406016c03b807300ea01c4a5591a923e244bc46a8003007a433c0e594c923f20a14a4f5513aa26247aaa3c011003a15fcaa2c341028d5326102818506aa097c0ad94c9047953164c4891c91ab016c90a920300ee482c03a94ab00e646a48f894c504aa097c8fc84a111aa527c867554392c65496a92871ca93f01cc8d48071225e072c90a801100363c04a4f8443087248740e987c928b63194a4a82fd0c7a036433f86110a2d527ea4f83bd0852074a46ac4470a0a118446a8950aa83258c4c4891d134608fc38e82c70f760c1aa62c4a1298a1d6610284a1088e1c843dd87bd0f92485c90e953f122e247c4ed8949132a254c4b28461090e53d43ac859324361a74383888f0fde211aa9fc205047a540411d835324360b1c383888f291654f635887b8aa770afc06c84f30a2a480c01b8460aa6f004400d86bf2a6d54e6a9a87232a6f485436182bf2406145406c55358d7e1c8aa99c0732a6340dca97c0792a5b03f4897552b8b5654a62d28620aa4f548c39155259312268aa91d41f133554861bb921aaa3f00cc8b08113006e480c22694fb005e3c0c78080fd225e02b40168211041e06dc1f481cf2a3b0b84a5241b7857606dca5c551b840a1bc434e55198f0e545e358881caa2b))) (q (ReplayFast.packedGroup 6 0x55ac0a392030682574241dc57d0afe5744901448386720efa15dd20b00c6022c0438f031e02120c12a883b23e209748fc80fd020644bc86780ad112e48444d8921b2abe1654ac8956312ba46a435686af13b225f4aec921d0fd6110c39e830706120aec26e49b1a422095490580630d7a1a2c3428687010e3c0c38095bd0e761cdc90a84dd0f761fac3f086c7242e48643fa95af22c226c48d483771092213433080df2a3a226a44bc25d23f2095490580631e063c04647921b2b2246a4ab186ff242e503c1de84430872225c90e540fabb6109c1b482d92a920fa421e83bf06121014394940eaac7095403186bd0d121a14adf95c10aeb15d490a4c8f84aa1af464749b18b2e043c24394f912c607244c494a513620b1c3cf4c8f8e0256f439d921509a615d636492028907482c031808b0d7a1a2434284832ac6000ca7d956d0aea48448f880fd2a3e44bc8d495910b2e486ca7c8701191d55d619c832f07d115d6ab69211006e480c03187050aea570490d556380c6025ca4f88eb2bc647c2241c273050e47c48fc949f000655b42419210aaa7557ca628abea93f018ca2cd563012d4f0e2748536957f0814a2c47bfa25e03dc86745758e02018c106825106a60e14af091a912ba25842cb89d9135e238c47e950486f715d4a7d433186ae0d54abf921a85c306240d091a92bda4842045c08b2aed02363a1876a81170dec04682551e0656248f8820504ba47e419887032b6a480c045921b0df61efc90880fd225e0b84a5293c30cce14b42218abe85c3484490d8f0305c20b9490b949f0e6e1facae1549f888e1b543699219242a1fc4a8a93638e864d8a9e1d21124363c0ca5283070cce14b43f58abf912a485cadb921c8f7f1c0c2668abf0e7a1f8490b408b86f6095419895b5240656248f8825d23f2022cade93dd242a4844ac28959131224744d887bf2a594d2e1b583712a911efe3818f031e024d2c21e8443087248749e182c705ca0b6490b83e90dee1d0c3df836b0ffa1e7443f8848a7875294a4986670a5a16f41bb889b10954d2e102934b058e0b9490b86f72aa54d2e9ee83070fd61a04341433186f656248f8825d23f20234047808b04aa021c7818f01241603f489780ad2aea486cac891a906624844aaf859512ba27644be95d9243a1fac221873d2b5a0c2418384dd0d5a1abc15dc2bb055a0b84028934a8663482c90d8f032b460ef41dd84430872487419882e52b41225e44b93c286631bf4224889312be258c4ed898912a626c419887bb0fce1f8490a9217110256aa198cf031e021cf418184d32a92480c198832f293e118aad1d20b243656448d48f031e020da41b795492bb60b641f4843d2b460c22aedc36f06d2552405694a506020c0c0e8843d0fc24d341f493170539564637e8449040a0d7c2ce94f512c625844c489af123a23f411f8161058e0724a525575815a482c12e91f904aa021c7818f010e0256f490a95db242255d41bb95ad0fd61f84ac8843d08720bdc17e934d294a074406f931710920a743fe83e8ab5b1cdc39e86d709b955d638086fd089208148d495750b2e121c4af896313b626244ca895313625594ac28849240656b436b8736abb71c0412e91f904aa576c1bb85b1109a4e841de817507761ff421e8113069d576eade92150e0209748fc82551e063c04aba9591087a110c21c949305ca0b641f487fd1092576c42655ef8b26212aabacf031e020d4c1b583712a9255d421e83e905b2524ea4994a4aaeb1c0437e8449040a55d2ac8c25504ba47e41de8353077e0c3437e8449040a3c0c78087012b7a0dc490a95492aeb0c0418482c7047e245c48f89db129226544b289b32aca121cad69574ab130dec12a820d0e0a43162dc824e957f56d49018447089e13349ee94e709321cec39e921b2432164c36987eb0de61fc490a921d0e86220455f90c486f70decac1c06100ba56448f8437b86f655de08190ceaa071bec102835f047a24544ec88e3012e062c0c4921123f21334ac4437baaee482c2ba837b243620ec8f886fb040a540c8d495ed2422067404b88e91312247411e835723f2560cace9214aa071bec102835f047a24544ec88e32a0557b6381844f2bd915d6381844f1e063c0401780370066480c8b086d7099211dc23c85130a1e12642ba94a2abdb1334a6c5591a25e4f6616e93d8aaef0dec90d80632b2247c4ac591a92a3e0dec90d80632b2247c4ac591a92aee1b4c3f380fd020644bc86780ad2ac6025c0cd818f23f24584143804d02261cdcaf5c6ad0d5e00b2ac8d5912aef018c1bd921b107647c4ac591a92a3e0dec90d8063107647c4ac591a908923c0c78080fd020644bc8679563012e06740cd818f242247e48b08287009a044c449895f12c6276c4c48953123a55bcab9814306a606e40ba95770a4e54aaaf3c36907d1562e224835f29ea55cca62d4c512c520ee9ec85b985ba54b21bdc70106f61b4cac787e723e21cdc14391f92b16482c2dc883aab4b145423b437ba42a0dec8f880612b16482c9ee92110b7220ec8fc819d2b06025a2dcc44f0e023c0c780802f006e53ec90186d70992126423b85b30b72213e289850f0c4120ee9ee921100c2068404b88e511d2276c4c48953123a24fc41d81a100c20814380823d07561a4437b8319242e213c3f092032b331b5cacc558b86f6) (q (ReplayFast.packedGroup 6 0x1fc44a489d5107102262af857d0af6458490c810f2a21021604495310109551e2d6884d108e19941b8889aaa6301dc81b944580fa54b29f6c7032b310216044805b24263c049058449288a0214039807500e20a2c8d491f1225e1bf4a5f92110b2e121c4b089af11fa072c0c3816106a60ef421c81d3165d4d2e08781810aca0104099531f907650bc90145a9832e159c2f04085a4260214044436b8d521cda042d531206e46a40c195212352482c8f886fd040a5114224805b010a55920dbc6590cf10216a9091a9241647c437e9037288a112402d956d2ae2021490d859d29ea0d7c1b5896322c22624aa389d32aae4862042d0370206433cab8956d2a4202148d4920b23e21bf4a22844900b6004400e8f031e0206dc2c985a90b46121c4af896313b626244a9891d06d64584ab78143028e06e41978621263e0ef421c954909d2528298fc20506a64d2c1d8823f058e0c021b5c449090e25844d788fd12be276c479810f29f20b660af81df06a604b418c83ba836f1c0481b956d241654848f886fd040a5114224801f0022006c7818f01263e06dc16c837106d64d2c1f480f106020c0c14e84430fce1ac49f6884685b3007c00d83bb077a213419784390d6255241f482d905394c7e7818f0122c24c7c9a594b92942191c0e1843d080a0efaab8d0372ada016c12a809711d625244b29570ab5b1fd4423557180b6482ca909570aacb48442cb848712c625744c489d9123a25f4143956524360d7caec823f243a0b1c22187eb060d559690887012b5a1facaec921ca63f1c049d0884d24321a8c39d873709a61f9c90192150ad21b34ab2931f08c556c636b86d52bca480aa90d521206d5116905944500ea47c437e820523f201cc8d4835500e244bc224805b2bc248440c695b0abc31364ae1c289014d56c62cb848712c625844c489af123a23f411f80e302c151168fc920b00b640dca2292112b6247c41bd953323510dee2cb837aab63482c81b9445242201fc8d4859700f61c148fc81a104e656b43f08ba70cbe14e2a22d1f900b6511403f91f12ada066c12e9458a88b55b48fc805b23525114a9091f0a88b0624a22556f907655baad2d52d206d0dee224837aa9ef16741ac94f6ab1f1b543fa8823103a21341868407068d0dee12e837aa88b097404b9445017d548603d952c86f71bf4ac780bf86aa55ca044d213011240dc05f84d106f60a2c05353dba6f656921bdc70309a20a2405080470e761b541bd4383808e027a05fc089206e484c905844907060a2ca5f80a5013a484426b8015005e011c022920322c2433c2b280bf27c654848f8806f0dfa121c4af896313b626244a989d32b86117c231921909e6141434486bd242a1f9c39b94250d521c0490b8785243621b490e8881106502fe044903724260e0c145809d008e458405284d7240652fc90891a9030202fa1c1d20b23f24f6c8d48289014a027426c84d7002a011c908920322c206642b295e123e201bc37e95f50b2616540ba921b272e0e0c38095f0a7b701b4afb80a5013a4f6c26c84d7008e48449019161031a165cad855f780da112412a827923e21bf41aa9573122e247c4ed894912a623cc4b284870b26165c90884d90be6027c2af802f0096011c022920322c2433c22f817f021e030c09755f58892121caf9c95d13b225f42f05397a422480c8b0856523f248641a6858d272d57c6908920322c2159478186d50fea1cdc42387e10fd6226c90e86810c1e181433885891ba5578e1a99560abc31124106870504a20d4c1c2921b0df216544c155db839631729edc35306aa4f6a1bdd16123f20dec90c556180de5584ab955d1841a435aae2cabf0fe220e4ae2891e86f70d341bd55c3805e012ca8a9202a7b747c410693da8b23011c04e458d8b1a181c2c849838aca01042f0897f1306276c4c4895313a6118c3448838aaa701bcaa955c180de2afcab0d561123d56de4e2880eab63043c2b2815f0bc224044a48984ab5745848fc9219069a0c945b555a783264582ad1c193242154862c985952a4205d205fd2112426022481b828b241611248d4806d0b2e568c10286fd090e257c4ed895311ae23cc04e802f008e01148b090cf021e1594007812f017e117aad2c03d021e15940d9812eab47482c90891a90b2e484c0449037051647c4106870504a20dd42e28ba6ab43113423c559d808e564e0c89160ab23067c908558fa98a121aac4d573157e0d4caf4921aab0b190c0e055838e021cdaabfc6170c2216faab1c95313b601bcad35503a94a44baa69c1d30d1b072c597437b864a34e215dc70504f2022e26b95b28113484c15d868d011246a4af695b08113022c15d868d05c247e404794d323e2558c90d808906f6540aab1c2e123f24f749088197031645848d481130b7a0ddc0ba468d8d1a0aec045959d242a1b24a8ed203050e56d2a69c703041a09dc86b95b506ea480c364959324291a368fc808b0576534c1bd80fd225e560c9ec809723e223a44c4891d281e2afc8d4868d2435534e12e857523e11a361bd8703089e1a3434285bd0932132490186cd24321fd44268353070a47c403094d3047915d638186bd04e6563cada8574a81f1a343428c8f86aa08f24d8c51508f5225e22680512b490aee15d95b101161af40cd91f90206060c0c790cf23524584089883b009a) (ReplayFast.packedGroup 6 0x43c0c0815e801b484c044800d132e40dc14595b5010a126c03b95570e06539c135858d24221cec8b095b10da6485490c873d1e061fac90e88631bb221d431d86711ba509ae2ba8085001a265c044839308fa172c2628967132224841354575a426021424d80890e0600344cb903705161cec03b955722c256c4a7395b50aea46a4af689ac8aeb484c042849b01121c0c0068997206e0a2c39d80772aae4584ad894e72b6a26b42ba806b2426021424d80890e0600344cb903705161cec36992152b6a480c22386a30d7a539c90c873d00ee272c9ee95e4935b163465949978aea0814006921301121c0c042849b1e0626b412a94e72b6a1cf439d921924061eec35e86a30da61f843f584470972485490b921d24221bdc3a1954724361fc44408996935b00349098089010a26b48d480812bda34a24d6c9ad0aea00349098089010a0d7c90d89cd1a53484425c951c939b26b41a9800d242602243818085093616b442686a3050e1cea4d6c57500c2484c0448703010a126c4d694e72b6a1cf439d921924061af435186d3088e12e490a9211139715d4102800d242602243818f030fc21fac90b95470dee1d0c90d823d0fe2247c34e8949133126b600682872425269e04095ec91b315c4310479b8a561882379c44f010216f424c4575a3e2003490980890e06021424d827729ce4864041820d04a20dd490d87f106a6093c163844f0932164c39e873b0f761eb43699217242a1bcc3a1879f135a273c4e68838867701aca66408b8512022a15dd21923f245841a6858d064a34a2006c00d0112484c042849b057601dc3cd833b2b6a15d219dd21305120aea198c2892b01003600691f12426022415d80772bda46a403593dd24361bec8fc8703010a126c22784990662164c3cd92190fe220e44e889af12362afc12a833a8f37484c04482bb0e06021424d828929cd16062c28478857740dc0449445001a47c48fc903704ba0184102921301121c0c2278085093612642c98331057648642c0921b27ba16f490891a90972480c36b93ed0f761f843f587e7242e487490a86f70e86218c363823d299a245c8b089db00aa269c23b84f30ecd160612e80610df6571215dc089010a126c9098703089e126432f91f9001a47c41988593206e097403082051e063c0436a87350f761f843f587e7242e487490a86f70e8608f448f894913661e7c3cd82cb110244bc90d852527ba16f42d992112352188425c94cd240645842c09426801b0224042849b24261c0c041800d057609e439d86d5067615d6aab93968677484c042849b01121c0c39d86d5243247e4af69557235245841a6832502fe2dba006d037001a48440449213010a12e490182732b690b862ec8ba2801b484c044808323f20b8438180850936113c24c859327ba57b490d91a906b2017c2ba8273298656d439e94e7242e480c3f39219088e48543f886f30e8620e44e589d513b625244ca89010d3a00340af408b8fc21ce2044c08900b6482c2249213067640dc039807500e246a48f8912f040a1bf404586ff0e02485c90d82cb0b3a0d7c46c408b810a484c19d90371a960a2c905808b2406127ca5f9210abcb0d7c90d4d4b81120cec81b807523e201cc8d491f906aa482c044833b206e01d48f886fd040a01c4897805b010a126c90982890e7a1eec3f087e7242e48541658743278a08fa19dc08900b6482c042849b242612b425192112406553c05d921922c2352c382870123e2486caf0833b23f157860ca83252b1d352e90580850946480c256921124261b5c24d87350676352aaecc9db134d352e04480210022484c90580850946480c36b849b08f211dc31f84ad242202ec8b0954f24323c0c8fc834d064a1f9c3f5921510ea48744318d4a91b3236411f453989d2188229ac5350c2214e2ae9c6cd0ad2203aac7c25d06ae4ffc55f4089a416021424d92130112563c90884ad093e40dc901828b0096028aac7c08509360cec90184a32ab640da19dd213010a126c143873d0fc2485c3f392150e861bd43f5921d0f761124781844d0dae1cec35587050e02574c8f8921b24320814440833b0d8e265e34e89970f3655b64e789acaad7018c0be810f29970d7c2ce94cb2ae5022690580850936484c0449211095a127c81b920300960a2405040a583662c5a044c0850936484c044903705120292aabc0470145022690580852426128c90180bb011254b2a88c57b0be54f163cf891f129226ca05dc6d72a210226905955723e2484c04284a324061b5c8fc825d2ada01bc24d9161032a0224357870124362afc48b89db11e602ecabb41d1a4320d341928b6e8177113402880ad08f200b42af857b021a4f140994089a416555c8f880892352484c04284a324061b5c24d873b0e6a0bd43f080bb2aed02d632f80b48177113402894a508ee074428785308113484c04284a324061b5c22691f904ba55b437e806f040a112424d80bf0312245c4ed88d711e6022423c956b00a2458486794cd021e164c2ce800f243602ec380958f278a04b2acccabf0fe2271e48f880f1292271aac4d21d0cee17daab8c06f2b1155be45d95658cb619faaabd2130e0a021424d827327b21cec89786d72406128c81b80a1008a54c607c90ceaa2315f4ab5494193da25041e448e791fa26bc47348f786b215ec044921911ee)))) (q (q (ReplayFast.packedGroup 6 0x248b0811300aa00b40569576801314a41bd87110102083481b883500ba44bc16e825306f20dfc1a9844f0a5a485c292852b001a343490d86ed0e2a039424c84e5242247e40d08f031e020024a6689a1135e24f41d583250206486486786e1297a0144289847aa99b00347818f010e4654d439293d70d8248543dd921d2432575c43694bd07d2144415e82e280133c0c780855f00120c942b99218906b03942949211206e47e40d08575001a343490d86ed0e2a03941bd85290102113c388849909ca40dc4758949134a275439195350e4a1a2436092150f76486441a921727ae487443694832aed20d610682df0e8e094c3dc835310fe20d2a5ed4050c42046c2ae5483857e520a686c00d0e2a03941bd85290102113c388849909ca0834908903723f20684ae295ed05ba485c89786eb00ba4f5499e452981ca484481b91f90342003438a91a900be14a490d8d0d23e20a34378835502ae552c48f8915242a25244ec89a511c624e43928097075a1eeca3bd4fb08660afc18445298b3214a2686c0e506f6020c38890372352017c90891f90342343404b94fb041a40dc78080fd225e0b74a5294af29253436006871501ca0dec041844f0e221264272820d242240dc8fc81a111d625244d293d50d0a1bac39392170f760b7ca3b8d0d13614f564748989127e23ac4a489a5001a1c8ca9a86bd0d82485490c87f52a1e1d1c90b93d7243a21b4426953f103d3436006883f111e1ebc90e94470f921b7490a49b1aa7a211a2c1c583297920ee02a800d0e4654d435e86c1242a48643fa85852a1e11ec3b8881c86f70394908903723f20684905806306f646a4acb8575812e54bca8f437ba06e482c03180e5001a1c54271921103420dec2cb91f12bf23434135c2dd2bc9039681b800d136203942c985ad0b5e486c8d4852923f21a4c135894911d624042ba469386a60d7c8f8826f2ba115d60c195048a530d640c4826b12925332135c6ed27a903964d8903701ca09ac03089cb04de47c2135c0e5136240dc0068693235209ac294921b0dda20ec2ba54fd840a0b2c11d483b810200349e0835306e647c4102823d123e25244d2872329fa20ec2f9452984d626c434991a90102039481b870d06ee56a4294426b93621a4c8d48081089e003447588e904d625244c491f1134a247410286f1047a0d4c0ba80150e4653f435e86c10d864864aa69202991f111c231469393620034a9b91f10de21a4c90d9501123e25244d2872329fa1b0436192192a22480a349d0370d2626c43868c8eaa6f40dc34989b10e22323e0c185288d2726c400688eb11d225244c489a5123a09ac8f886f12a02538490d83530e1a4e8490c86918d821c8a135c8eb1292269407289b1089e003410680830e2209bc24c90d706ea09aa072c9b1089e40dc00691f90d22486c37680e500b601848f887110932131ca7e920313424e6c4d7893d0336157c81b806123e2017c8d4805b1362017489782dd26fa0de41bf8353041a113c7818f0107560eb408183190866433ca5280ad2a92058c0168305009a10d48b0921d0ad248643c588c12a15039600691f90d22486c37689b10e2a039438891f1051a2afc48f8949134a53f464e4691a06e1a44030805f00ba47c48d4912f05ba5712348c9b10e1a03960729037033614a64d8844f206e003404b8037006653ec9019161098e15f49f484990a2a54dc3ac40e59362113c81b800d11d603944a4805b00c2017c02e89a523e246a4897871105ba1264ae2826a81cb26c4227800d11d623a44a48989134a247407280810a52486c3768abf29fa47c438884988a53003438686f329fa1bac37892172bda47c21c0c205047903964748989123a23ac4a489a51362113c00691a902ae47c4041871101ca1264135c26b2435055e10286f1191d03964d8870d235240dc0c488eb1292269447289db089e003478080830932131ca7e92030d221a4c3758037242e0b7c296852926fa44bc1c081db11ae2d8c5978ba702ae039400755fba42a575e3a595d6abf30b1c00686ef089240dc031848712ba2764471895f13b6254c04b802f000653eca7c9503ab5e072407195029363482c81b95f912c626244d189b12aed57e681b80632b0126c600689972902486436192030af601444d855f784961c2c16e8534abeb09bc1b983bcabe348643608d339a665202af6c2df2b8956a69e095a8aacf0814aee82cb2acd579616f8534abbf223c42355c580fe08341c29476ab630b7caef55afa06e003400d95372a761d624d8c44d001a1bbca4095350d7a26c490a553f86a654faacbc8eb12922594ac0c00d2a8f1bbc242551d8de2081411e891f12924f564d289d527a9530e00684c3041a435c4d68353298646a44a4818b299b23ac4809504a98727544d2800d06a60dd490d86ed27a9239e02f942711ce02129e4d4010e46480c360921906824f224d6c20d1359511610690d706ea486c2cc8cb6a84f00cc0cb8096a72f03b4016533daa3e025a909c597090d352e04084989a5318e424c801d09d2196499e4b4b8afa17ca4e6c00d0106553c8f895512431272e03089cb041a47c24e5c06100be47c48d489ad86e6435a4cbc6c12901259e3fa86e12b5d248638795968ce31d243104575a2c200cc0c78096898b4d7ca40426b8dda53f20c0cb4b11d502263db93e6810b) (q (ReplayFast.packedGroup 6 0x40dc8b0803301ca003400484bb240611342619211095e482c78091a9021e05f40ae85930b4e16b42d0921b0d26057c47e89af123653848f8820d04de020c38890d7049e0d9c16e82df023e44bc29b80f709e2433c028802c82bb003481b800909864844257920b0976480c24d815d001a40dc00484af2416039424d84bb2406130c908818124361a4c376844d09321a7c388870923e2485c1029501122e247c48d89db129226bc46b89a5136623f40ad81c904a61c7c343868b0f3e003c16382cb015203d48974253801a40dc25d920309361ef490a88972aed0606226800d0e1a12640aec07d2a9e44bc90c86c10eb203dc36e8897219d039681b800d001212ec901844d09864844257920b093603942be805508f21a7c0ae91a90b5e352a0aed037001a002425d9203089a130c90880e50afa126c02a84790dc248649f484af241647e47818f01031205742c985a70b5a168490d86ed06b21fc441c89c913aa27644a48939120213a41d5815f0c420c6408686470291057681b800d001212ec901844d09864844072857d0936015423c86dd0d3e1af4257920b0eb21262072c009093640dc00684bb240612bc90584c3242247e42268f031e0245840ca80e50b5e020424c94db0d3e1c34388921b23e2563caf08319243215ec23c8473104a01442748645219e52f407b852b225d03968fc903722c206540198009001a12ec90184af2416130c90891a9021e03942c985ad24361bb41ac88f702be240447f89491312275449f88390fe2486437085c681cb002424d800d206e12bc90591f922c2065425d9203098648448d489cd089a1c5424c870d0e22486c1c6828d06b22ce2004d0371a1a47c4030800d1a1a47c43788529089e00240729211206e16a48b0815d235216d42dd81812406094c4d1898911d206742ba4181801a0674289415d8b52458481b80e52422060468691f1001a1bc40c585132406057439187252a6a1af436087bb242a486449e94fb012e23a44c4891d2a02259c90d415d8b524584006903701ca48440048d0d23e21bc40c58513240601541028593133a266c4d189db13b226244a988f9122a23a411d8097058e001c00194fb2a0605722d4d03701ca484400481810a5234348f8800d0de2164c0cb942711d625244c289a513aa178c39187250cd61a243dd85a9235216f490d883310fe229c90e8443119d16a681b80e52422002468691f1001a065ca1388eb1292164c4c285a9243223a44c4891d0bc6540490d88e72b3d484e436881e9a1b14a40c080090b260394908903704de530a473c18b0fea0034019942711ce043c47288eb06a6276c4a4948b12a623cc4d292170dd616049018d0d242a1afc3de87209a1b1b84ac3886d0abe52dc18c81328b03111c361950c8a5300242c980e5242240dc00687152416138c22486ef00c6121c4b1895d131227644d188e3132e509c90c91612902500435e9203089a01542c0425380aa00347818f010e4654d435e86c1242a48642c2847b2766573a0c0c00901ca48448fc8181206e06842458b908303039490890370342003400485930e2a482c27184490dde018c243851312c62574901898913b2268c47187232a6a025c35e9215112e53ea004c0e5242240dc006800904a6060490d86ed0a52044c68680810fde4f048f88353040a018411e891f129226949e44d0d801a060490d80e524221c5490584e30b2a3682294c1812436094c00480e5242240dc8b0852924161fbc8f88061001a40dc072921122c2065c0c0921b0dda144c901942711d625244d287230d7a54d490a87250f761b0490c893d219e040c81b493d801a0afc28a94830f1221b43a38835a43a4f5c90b47ef84de26b2294c0632abe50e4a13418184a600241bb818122c254cc9e041818012094c1bb80e5242240dc006852924161c3404093a127be48648f886c10de201843918181284d14a60319597284d094e0729211206e00348d4805f0a5247c4129921b0b320d7ca8e4253a35220d481b80e52422062c004805f0a5247c4129809729f600bc003942722c20034378851324061c3449e899d13b6254cad7800d235220d438680090a5247c4378903701ca484402f818b0a26480c129942722c2025c01794fb127a266c4ec891529c20d4c9d092190d82081411d82c7133a276c4a98995000e1c3481b800d1e0203f4897852d292652940569217086254ec42892150fde1d0ca8d493d889a0034a9c8025107520d60729211001a1c5490584e30b2e3682129c00d0de223ac47489491312269448e87232a021b0490d8253243114a607292110012003438a826f288a482c2718597192d094e006825323e21bc447588e9129226244b2891d29c20d4c9d0870d24160dee224921284a71c3c1ba93a0801303949089037001a1c548fc81a106f6113c2948081001247c414686f100c2094c49e921b0e1a20d249ed03700c2003437880e52422068455f835729ba247c48a87bb129227644d288e3127254d404b83ad28ee485241ac00d2422144c901883513462624474933c906b2a0441d4513806e53c4a004253a06e00248f88061001a1bc438a828d06f6113c072921123f206848b0942711d623a44a48989134a2474a008abf2406486c38689ff27a900261bd85290102113c0729037001a1c5410687110932139441a805d225e) (ReplayFast.packedGroup 6 0x257c32c89db12a6118427985ef219e141490a86db10e61e4e3a393168d0f003437795128b7301cc34340e9801a00248b084792a0e480c02086c300e61bbc2248f031e0226744cd89db13b2254c4ae846108c6121c279855f0b2617c4074836f06d217bc86781b3162e18f40e040e9943228745a183bb077a2ddc0b9817507f608c432e801501d22d8a23cc255001a1bbc22495f10012095400686ef0892541c90186c31a6509460729161001a482c377800900ea09d4052921b08f2484425585952abe258c4ae8961131227644d789a313a625f447e85e10abe159c2b2921924061b84128835306e602148d44251801209d403a80a52436083400682510d561c2c90b8793243a20741de88c310da16e45d847938f86220438e8689106511e600480e504ea01d4905800d08f2126c25080a30096480a23cc0e522c2482c004827500ea029490d820d001a1bbc22488e72352043c2ce94f512be258c4b089db131226bc4ca89a313a623f40af83530496094438592170f26485c90d889d08f22e9a473c00904ea01d4052921b041a0034377844906e6092c128870b242e1efc2c985ab090e4f9c4af896313b626244ca89a313a622743c9d2190d821fc438e88330f26285c34e489d8012003437784492a0e285c5bb8bb9240620b4361869d0f261c723dfc0090d0f05d400a809c88f319849f341d18dde4342072d20b01ca003490891f90d0e47c412f8b43001a1bbc8b084ab23f21a1c8f8825f0d16480c78087bf13b2266c39189970e4a54d435e92190f76485449e90cf03660744ac28b1683a30024025844d03a211e23dfc00d0eb31bbca2b46938e8e1aea343c00d0956458437784490012083403a868724361c3c34991a90b2e121c4b089af11fa02141a9827104a11a4e8b086872436002403a82710b691a2e020940126be1602343c00d095600242ca955f12ba27644be85e10abe159c2b2921924061b84226804b08f200240258075013a074605b800881cb074407245c784be5542294c271001107468b091f90012003490584a12406541c0e840e5a3f2003490586ef0a52480c36180e523e2097c86e45a984be2afc2bad43b0e4503968b0800901ca46a4294920300820034361807324161bbc2248f031e0215d4345912f0b52171c4af89630b56276c4c4895313461184231871d09e615a490c86870f7608340048073001a3c0c780825104961a7c354870b05b6485c0ec87bd271621cc90a468b801201cc2da820d22c2003490586ef1e063c0416e809d049e092c00980450e160dfc07a90cf242e2c9c33381b30382121444e8b0912c62c6c3cb95248b8f010400686c3001201cc37784491e063c042d4895f12c6276c4c4895313461184231871d09e615a490c85c70d0f0dfc1bc95310bdf55240bb45c78f7608340048073001a3c0c7808251049605d434f86a90e160b6c08c921710e616e63de92148b6b08341c2938e8b530834ad895dd049e1c2c90b4575801a1b0c377844904aa34ca294c0092a0e1354ad540e5a3f245849058009021e16a490d80e523e201d4294857481cb003412f80e48aeb482c38785748b531124a7b4575841a0944127835305ba56c48978961039626bc47e815a8a5345848fc920b00120954072827123e1144e10694af03a5103ea91872081cb003400481572aa2247c90c89492a0e269490186c3290102d630b85c88013003481b800904aa09a48fc80b500c6272c90540b5a06e0034004825504c247c405a820d01061c4486240b5801a40dc004826123e2083413491f904aa144c81b8183001a482c3778449206e12bc0728593090e257c4ed8953081e40dc006800924161bbc22484af01ca164c2438961135e23f413091f104aa54b42c9820d05ba093c125870b06a605840e480b4881f003481b800904c2103c8f84513a3520dcc03f824b05ba5692207c01100f656bc3df40e581ca003481b800904c247c412a807f041a09a48fc83730b72092a135c20d06ea1c3c12640e5a06e0034004826123e254848d4800d206e482c257800904c247c413491f904aa1c54052921b0b3a03942718da081cb40dc0c180e484a7199c0aec4e90a61039681b800d001209a48fc80e522c2482c22484af04aa09848f880a5243653d44b089af11fa167410687151e02283c5c684df0afa01540ae824f04961a7c1a9847b02be043401681430303191c207415d801a40dc004826104d647c2072c00d206e002413091f12a4240dc0be810f001a482c2578449001209848f8820d04d247e412a80a5243653d42ce8961135e23f40af83532bee0942052c20d1241002681b800d0012126c25d84af0986480c9059211089a029402d806100be47c48d4871129b1029681b800d001212ec901844d09864844257920b09363c0c78080e5014a15f402a93e908f21af435186a70d3e1b743709215243205742c985ad0b5e486c8d486ed0d261fc441c89d1135e246c4d094e10e3e47c43de826f010652ac90b415d9a5217ba052c0e5206e003400484bb240611342619211095e482c24d8f0122c205742d780810fde12648f886e90d3e1c2490b8181123e25244d2951124321b0438f87bd242a225c86785f32b0a063c0524181889a020424c8709242e081434f86e91e0608f411d8353059605d40b9912f002a199c0e7852508ee11e431f934482bb))) (q (ReplayFast.packedGroup 6 0x2400691f9031a0b6c8f882050de2097c1aa94cf123e25244c289a528021c8c90186bd099650b42af85e110e7164c2cc838f24350af600687bb0f7a1f0c90a921d057a110418442db841a02f4388800900ee09c412782dd05b6120c90891f9225e46a40c68f0129a520d602085808d27008c06a4483a352120c00480bd047e486c2678479001a1a4c3ac87c984aa029a3acc6ed0aea5402349c009017a133c8f88275014d120e0068009017a08fc90d86ed099e11e48d48077089e47e42d4835923e2083438884990b26169c138955721ae093c8b082df05b60b740bf810f0a6e0e2c897815f09e20c4c47d8901005a276c4a4802f0096011446b89d52406433c41c84470d36539211fc4cf089e16b41c740e587aa0f2ca5840bd81ca02f490895a7001208fc8d4800d1e02011c08984830d7a1b0435f86c3243248549018585089a050c23d93b30a2a4ce2241c23f2352044c004804700e6003490580bd242212ac24188f90871118630286090a6510e637788ff276a520211fc0bd2422061c07240bd801202f424d955b1069048e36e8896817b08fc8b08009087246a441a82850b56480c020807308f2120c10280e5001a482c3778449013a011486781230e3a109c2c98487017a257a213c7bb00120a14039809d008a005c00a800d1e063c040ba836f06d211842138443087a48741f487c92bf5109e21383be88c3433c07c912e82470104224899d017b276c4a988d708c6118409180bd001d10e611f916102f60392213c30726820c2211fc009008e20d411f8693235108fe004887300e2482c41a828508f2003437780a70eb227644cd871d0f7608fc4738439077a109c18348e7a25e072c0a68f0103a6516c2f58c5c847f003423c920b0dde20d4241800910e601c43ac89d913361c743dd912f050a0814072815311ce258c4c4891d2aaa08fc90a82c706060afca9848e7801a551c9054759801a1d649054873906a00241428590906b03948fc88730936564c00491f9106620d2439c48323f2039490588732b25120e006920b001247c403a8483093612849018009113b012c04f46879322251a241d1f10d0e227221fc43f0905227600488e922c120ee03a889c906b06148d447bf8632051a343d1f101ca003490586ef0d0e1efc4b189891346568c8f8800d08f21c7441a921d088657d40bd91a8906b0834004800d0f86485c16f943e8f7f00241b8921b04ea01d4006920b0dde112424394f50b2646a41b987be8d0f03940c891f888f3002400686c10d864864a83920286e301d413a80a4865f252448f415784be055a072c00d241611e490884ab0012039402386ef08921c547818f0111ce2e4450e8a1909b61a1c41d91a90b2e121c5d3896312ba17144c489d912ce268c4be9219106a178436082550abe1c7404e87bb003a01c40a388f5065e0ef4184830706e24d0241dc6870012011c34946879432287400684ab23f2097caa9921b0d0e20d600684ab0dde52044cb953510761af490c92150e0e1614ac388349243181c2df48ff840a112448a895d047a121c1a9859302e923e612a809c91cf00248f8807511ce039223cc00901ca482c23c849b11f2029c142800891f300240728047241611e424d800d0942480c2be942f0bee23e48f885f30cae164c22693e90c721a9c41991a91e063c048fc825f06aa055c5bb891b071a26bc2d188fd2aba18840af84ed021a00b247cc00911ef01d4479c271014520ce023941688f320cc0048047001a1bbc50b88f323e221cc8fc8479050a027403888f5077a0d4caa0958091eb44bc8d48f010872534a23cc009008e01cc23c809c91e70024474c07511cf011c44ec271013921ce4198009001a1bbc12f87231336276448a8157235201cc08995709067002400686bd0d864c7a074c7e905890396006920b01d212ac2e580e522c21bbc22480090e2a2e4426d88332352165c243895d12c227644d7897d11fa178c042828506a60ef4221959e90670024025869380e60b66142809c84a313a428e40e9801203a424d80a700120a14072415b8e0e577a096d43b0e4103a600480e5242209448f8916124161124006847901d246a40878b9109aa480c361804105b204b490c856908c62e8c4a889570bda27644d78bad11f223d4097813306320eec1a981e302b50b66006810f0dde112424394f912be25844ed89af11e623f416c412d801248445c884d5240600343618a19143a1bbc2ce921b0fea04b490e86870e3a1f0c3e49217242a1c1c36d86928d0f0744006412d8b3a486c7818009242211e4006883306a62e4426a920300821b0c10286ef08862e0c1df8319025a1c743dd8687047e0b1c183412d821e26744cd89db13b223cc47c812d03c2056a419c593077a2ddc9d0884b0886056438380df165d03a6905916108f2002400686ef089203a490c86c10b56480c020856910e516ae02584d529d503a690580e504a247c423c8009001a1bbc22495071722480c36180e90e3a1eec4198487174e258c2d585b10bd6262490d8bad13a622741de8b8306a622cc41b921d10fe233a44ecf03088610e490e8899114e2ee2419c00d0012541c90186c324161bbc072825123e203a438e916108f2010422485930b720dbc1b488330be2157c439c463287a2542419c7bb001a1b0c90586ef089200247818f01090a) (q (ReplayFast.packedGroup 6 0x11ce226847288c701fc2da40898cca0222213c70d0de50de603f93e2857b083caeb40e780f64f6206fc42b103102f642d80de816f020c9be40a9889a4e9a006c06900de449a004c0b701ce482c05e806f23e200240548073001a0954034912f013a004c16e81d9841a092c0b580f4816f039c90580bd00de47c400480a900e6003412a8069225e3c0404e8015008e01140ba9161219e0dcc8fc819103660b6c3858b2703822c5a006c009015201cc15e809d001a076424d80e7241602dc2c980090096480c3618274816f0af400481d9016e484426a92030936039c90580bd00de47c400686ef001202a40398f01013a0054023804502ea45848678373036647e40c89361018a2cd215ec0e7241602f4037852923e102de0ec80e7001202a4039800d0e2a172c26d804b013a039c004800d0e2a172c05b84da84eb1bbc22495270901076605480e7241602f403791f10012058613893ea81cf039c00480a902c209d48fc81d9099e56420ecc009015209d48fc871101ce113c03984990b5e56420b0c16100120764267921101ce569c0048047084d0586006800903b2132c90186c3099e484424d91f10de21a2ca009161133a276c4a982bd23f2118c000816104790af600484cf2422067c07341d983b247e4aad800883b3039c00480a900e6567404f40e78012039c38882db015207640048073089e039c38884990b5e48442dd820d1e020034781848304aa0af486b853706f20dfc30484e908f2028c2f79203008e433c0e084b722c206cc5864483801a076405480e70e220024039844f093216bc9088479240612dc1388b3c88f3076424140e783b202a407385af242211e48fc85e1001202a40398f01001a09540519557009601148b09203219e159425b81b31716561458645e1801200340ec85e1240612dc1428b3c8bc30024054851380e6012c2c04479815216bc908800d23e21bc4004807304be027c025804724064584173c4b70d15039e0ec800901ce556c8fc40e7801202a4173921103b201cc22784990e12485c34f86ab071e486c00691f10de20814780839304be0d5c073912f29be11e411c82c70706027c8b08013008a03d4867842903660e241e681bf162d11e623c8009015201cc006891f122a25244ec89a512721c7c1d587c30f7a0c6490e92150706458419292132431039e006825f001202a4039806705962afc48c89cf11da027c00a804502e2433c0e480ab01cd0b9e0ec800d05ce12dc9018483801202a41d6c07311390b9e0ec8b9085770a149f541d9889e002405480731e020eb48f8820d0e220aec0238113005a122c0eb94af0cce03ac0ec427584ea26b215ec20d001202a4039825529550aee00484cf24220eb48f8871105ce00342659203093645842b2883512a6276c4bf85e10b260af4908920322c215940548009001a1bb4375921b242e0dc4ae283850f6e0aec3fa8850857b003441a89591312268c388820d0d86002405480731e023c0c345871d04aa435c127837905be0b5c15e921688c702a40898009008e0034361844708c50eb624d80090996480c00686f105ce1b0c22780a900e63c04781848b075a011c08981d702ea10a4213823d00ce4e6c897855f01d64ff40a3802d080a4d32213c009015201cc47c423d8de208142ba823c875b122c24d800d0012132c90186c30de2133c9089161106a25644c489a30e3a1a2c12f91f9084e02a2173c16123e202a4004835300e64df4388820d091605cca57938082c300242659203099e484424d848b001a1bc41a98009015201cc0ba80150226458447c868a815346a417391f9030a00240b091a9015201b4032920b225e1c4416dc075041a09c416e824e81530b9c004816100ea0b6c24d848305ce00240b0807505b6126c054815f84e2555a054c447001a0b9c8fc8009017a0eb4908823f243646a41ac86ed02c21c4403a844f05b6126c24c85a10cbe164c1068f0122c2043c020815f11f624044ed894911ae275441c88370d361fc400792190152239c89794e5219e01140168513023e072c1898b2491cf002411f921b1e023c0c292852d0c42485c2bb88812b11225e30485368907480c02588f2875b002417382db001a12dc901804b02c2126c47b436780ea0282173c00902c209d4173921106ce0ce405e436780120b9c908816104ea46a4036920b0673133c05342e7a352061c00691a9075a01948978161001209d4106807500da482c388824f1e063c0486b836706da0b9c1f4835300160dc490d8599014e126c26584832406458436193990672157c0a283ff077d120e00686ed0012126c265898324050eb68d48187235200240b08275041a02f403a8711049e0eb48978f010396144c59743ad85ba05868d491f102c20eb49088187001246a48f8816109064584023806b017a01dc16c446388c654542af95452431120e03580bd00120eb4908807700120a14241809c90e71ef438e46878c060f2434389868b030a1405044838012012c022848324064f6c867448380120034017804b240612dc2c043ad80d6002405e84cf2ab505868d491f100d602f400691f905b6097c1aa849b29c2245448d89d9135e24e447e8483242206341d6887303d60582439c44f10e60022241d1a923e201ac05e8009047e0e34a8491f123f20d545bb42db890648448d480bd089e) (ReplayFast.packedGroup 6 0x47c68f880090202449a8f8c0a3099601dc2678985001248548999131225647ec8f8912886d30da40ba51fb8de2097ca00899d26e6259c89c90b082af01ac0ab51f98682161a8f8c2d913b544e6022809c8eb31b0c3ac498585122612871c7fb02b5261e8d58684930b00244c38985050a0954051849b242a449c894806b0de2055c1aa891d122a08f424d86c10d8644e48959507099644c41bd912c881f12143e2840e93930afc06d4985850a028c12a849b0012485488e9127226644a437889c9225a00344c290e3225526161429129139244b412a849b09aa44c4af189852357266c89bd41f10e92616aa9913b0d0a1eec3e287cf226e261489e49c98de2026404d82550936133c265913122560b9ca00911b1342044c9de817506a627249cd855f028e0c640cf83aaa25f1bbc871c4850d86549a6a5c6c30e4534ce35f87cb0e412e2e31c851693a353244b349c98d8608f2051c0a300ea274413880a292cf00f45c543318fea056a0e5c6cd191d028e05192030661028e90a913321c6072c00480a7223a449c051912d050a44a412a921c84f315f4ad040a380d601dc1c78d7f227644dc3e2897522520a1416c9557014642c488d804b225605ec0d984fd161a484c5c441cb801248540e5912700ea263c8978d4b009609e405141cb814e438c90a911d0012072c6999203225e02ec88d810f225a0954145912902fe259c89d87010a6a272449e4d339a9644cc6998077071e35fc378804b2a0e44ec89b80a322720d7c3e282550d8253fca704d298096343636b8476934b184433f49918de21bf490741cb801226440e58d292262480c252912c932326940258075131e028c13c8990964b1c0439d41cb839600245928991134a1b5c00491f113212c964d28581809601dc2c041cb8012269487191f900ee0e3c4c4838d235634348fd8355235a06140e58b2486630cc429a533d87fe070a99cc42303a54c7e24389611302178a98dc42903a548761aa9560a4370c3c08f52198fbe1cd21b3c27906cd485e38095aca3f747f425e91faa3f300248fc8990a42b040400452138c8e0702902c6170a3136562b28d94a19f184433d49cb84e201d44e749a5939601dc4c490cf240a12cc90f472788ee11d4370858a8e4b236c4d246858e4e1a1439252118cba0752906c6dd04a1482e2c29336a40f1fac39e520380ee2622900c66903b547e636b91f1811614d277ecefd1dfe18828d6c66703a946ae8d584bd235946a627e9420a2c3276c004512fa25a127489550e38012505c02289daa1af4d7c78050cf897a12c490350c59e021b0c020899d26e6323a81bc6590be93c0e27885369e031b0c3904d7f8e12120a6a5d133094e44b2699d133096644aa694d131097a44ca686d1f3097a47d25c6d4c511312e2e27e940a93b3276443a4b7f8dba11da59ec11313312cd630786170a65285e08981d702ea283e21489ed8cba4ca24f0c63d0381276e0808107216126464c8920d094e487a4ecc965065e08ea4ebc7df0e79274ea038659112d27464c78535139f0b7c4e6c70b049d272e4e5920d093a48124e5c4b1094a48024e4c7df137717cc2fa89b38c6e431a4d8c659104d26be3338431265126660b881750852265e3339328932b1b4c39a4991897a1294907498f8e22120a4c4c7030905261e0809132930b1c1cab44983a64652f24bfc70f1afd076603f81d892fb01e4a6f49758de253724b9c4af29e525b610590e290ab21549fd45a98de216a24b5c70713611bd637a956692d30184ac7496780de532a0e2c3f70389258e1fb934285b3011416c495d80e20b624acc4ab132d022e37f808a92a70184af0494f80d6503a4a4c06f2b15251e22494f4817f01bc05f43a188660e824a2c20327c1250e0ff946c927f21549fc493d8dae50a249ac647269d21ae42a886a842f080c10b421b8406086a0dac1a503691176223845c88bf111c22f4465888e119211bc205046d121e22484868477081411d4239840a08e2443c857110d223642b888c9113215c444486790aa219a244c449091121a642a88689117215c4454835896e20d2483c94f120d180e4c88602926726444c7491f932225b246dc94911b523ae4a488ea922b26244b14901937625aa477c9bb11dd23fe4eb893291a7278446948fd93c225a247dc9ed126923d64d789d091e7273c4b9454f93b2153a007c9d9001d1a764cc869c8c07261c301454f92ea153a1e4c9450791234e4a183c8801f234c00748db91b6003a476c86d0db65462474c6b10f0d239e0d4958491af01a4aee489d8c7a2c2a44dc5e726fd22660379572871f113c1c74895895a5732449c20d295d21f610594c090f72174a2f42198d96086243cc453288521de42d8b7e90eb01bc449483790b221ea40cc26528051ffe22693e88f87216c9fb4753889a4f92379c07f27bd1a6e0d4931a823f06b408f468b90ba1ffa14ec20f053917be42d88948bc3216c44c45bb90b6226a127c20d049d0936106824c837f06a40df41c1835207020e3c1a9038d08b6105822c8457082c11542278416089a114c20b0451092e106824a88eb113423a447b889a11ea2dac85f0ea5157642c88788a53216443b449990b221d2241c44f09310c5e10883168903114c2ae4225841608920eac1ab03a9076e0d581da83a706ac0e9447990b221f223bc44d08ed))))) (q (q (q (ReplayFast.packedGroup 6 0x46c4823806b204546c602f806100c646c2a1cc061095a1bf404b9439090d480e2689202a9931b5cae35367a76a0c8c9b354c380864ed49b49514837301340a481a903721882a60c079265552f637e823a8d0f153434342eb80f60baaa5bc6630bf552c63788061225a0e04185841707930b4c49683c8a87b150ca1e54af8cb617820e5c569039544ae03d912aa9571b648995483a9da268ca3bc6f10e4551b63789400a8bf1ac4411545783120d541d454459282248c153544386320512a1fc033097247a2a1ed56328414f9637293e4a7af014c9eb47bf8da21efaa1dc663265150a624d87348ff31fe418b540fa77a0eaaa01c0530dc60d1411553fb80a211d213cc4c704f14fe6372805708f54fde14e83e88e9f1d3c14e53eb806e025a9f4c7bb0d094f9e13d833f04554f9602b95a0a7c74d7ca1053e18b4e168431041338266086a9efc2cb225925b64b680d4a7b705f404b53d98afa1ffa207c6eb081d482e02a920a8f3714943cd53d785061b649eac33d04554ed619193b4a7931b5439a53c78da250829dac6cf043546a636891a8a7671c0c39c53af861a0e2a9b3d3c7075504ce9b38132a74f044c2fd52f98dae134c39d50a586aa321a15ad2f9056a042485253998e061324a73538f8e064e2e266873aa7031c44127537f85560fa29b0c4fd19254c7ea10935f0e414c46020832104354c36035835507014c1e036912ea50b010c2509285043527464e8899ca5b71b6411452bba74626743905285a7462674a4052498aa2528a911c60f0cf5486602186d123d20c848f8c95b11ba086a8f4c565191d469637f9218a2a31b94115513b8dca08a289ac2b7045144c61bd85972be5445e36293ae9fab197c9e14fd38cbe16fa4e8d3a304350ad615a92f891f301dc1b6c4d101410ad615a810122a10ad6038913104aa0ad495d936126224c3215ad13104aa01c404e82b5249247c424d9131005e01240239223234a1b4412d930d09b2134498392db0aca558c64742b5856a4a14898825500e20b74125837306da027400980f506ff199c2fd42b5a3e2126c898825500e23f547e9913b2446012489a930d11f24c7c12f911724920b6c16e869f0e22092c114822b25b60c3415a82ab07d20dfc8f4806d090a274497c5135a262095402486d925f208a415b9134a6fb4df44ab51f18f9244c289dc26504ae4c340739248a26344c4144930d23e24aec89d84b325f144ee8f892bb227644c28f8d13105124c3498f827124924d0c24d84cb25b646ac8f8534380964856038809ea26301c49a191312576012c26a80a0a2634d0c90a80a70936133c26c92db261a4be43779130a6cf4de4487534380e24c1c9a191a526224c34073924926c24aec0208565242a012491186d126ce029a9bed379036604d29b3c49b09a2323cab192daa42b01c4050849b24294d8602584d701414d0e0388590a63f1ba437882db24914c4647c913525f14856038809d22770a24138930d249223e4378911723e226749b9896725f123e602292f9242a23e489d827104fa492491186f1263e4aec2599310a63f01c498f849b013d4c7e36286f100e21c844cd913725b6132c04f513b91f24be490a80ad008a01c4050849b263e488c362913b2576113426a84cb260e4b6c37787211336507c89b837b249247a410682dd21ae092a89dd31f244601c402280a1093623e497c921522764c4492486e905b54c7e03880450142126c47c92f9015a0adc06c82290d3e11a416d92bb2276492298ac647038523e6038804511f14c4602186c50e4226749b993a32842506c279829f29d148563e287cf26224c5417289cb2492485412a825f269e4a1290ac0710f8a4c444e592490a5a4b6c2538875122a268c3788045013a47c613e92230d8a1c8a89dc6f12262027289ac107222d44c60248047008a488c8d2911712ce23644ad87c50f9e2374988931510320b949428285269d1efe0218c8f0436157c3df512d8de2098411d452180c20984a13451b8a36182429044c58d8613144b342eb85d61c2c9c6512b85d6273286bc02d02c603d246cd0d712cd15e62bc88d8801b0024006807504e24d821bdc06d06f544a63f89515107223d44ab42b385661d2e3a585e4a24f06ec1e4511d861a0d1a88dc70f049d42c630786170a6d36e69af8684942f267438e49978c2a187c29949918b0a11ea4c2c6a90f0919be3a785e5815e0a7222fc423132d0dbe37f86d30fb21cda0c3c6472679028e27d940a801b2614051899109a24854893912d001a1bf405184d1225a1364898849b00120dbc88e8597030e4d0c243436f8012028c26c91310cde135c89584d1225a126c0399139216200f427e845f033e064c894911b27820dbc0eb8a1706ee4ca489d86050c22165428c8db888bf01cc73b845f0abe159488d8047142e044c0a18a1114262e640c0802c88bf17949b3845ea2671f84a1241878cde061c2f149db8c7219e24c8c985014600248f8931f242a449c8999131225a264426a912b0d86126c4ed91ab226944f621583e8a26b47ec38e9481226a1eec3e7825f057e44f49a09128a6c344e44ed534f88861f8c183534188860c2298fd1f1130a028c2e584db242a449c8968991001a028c24d80090cde4d0488e81870b2e4c7a9a1c98112c14d06025921380e60272907c63b093147ee35f87cb0e39) (q (ReplayFast.packedGroup 6 0xb8c3c486db0ab93e660d681af0d661ad40164f6b8572241a04dc09b1f313cbe0d48e6583565252715c19d012d04ce3678327026529fe0c4835526cd026e30f861514fe14cc715809b1cca01447d684cb1e1b01dc04f4e91835a06bc1068083005938ae306861f0a2e29fc748809b1cca518402280ff1c5536564e7853694ff3654786809b1cca187c30681af03563aec14f8fbb00fa29fc07a8f6b0a2e0b1c17282dd00861b44a308fcd1e5e011437b8e2b04b20184b10941a9f773d340388fad821238aa7a6c61f0c2a06bc0d580f505ca14c253fc09b1cca01442268ebb1b2a3c340d681af035601f407a802d2bd60b9416e82f105da3f3479794c91f76096c3e28a7e9d77187c0d4860d035e036c06a80510a2d365604d8e65009e06a40d782b701a92f36070853287c71c0c39b409b81360414715436d85ba01ec4e7964c813703ec748861f0c1a02e428e83e307a206a430a80712ca60b9416e8fcd1e5e14c422796551ed613f4b1782c51e1a581c7dd8289179a095c7a694bf1f5a12c41b68fad2caa3dac306861b008e3aec04d85891b29581e37b87c50966096c46c409b808e3aecb2a8f6b0c1a186c26884cf01363eec7d6858904b6581ab17c1ad035e58bab2ac077009658cc26586a708ed4f9e03f8373049508ae9f3822b067a162a5e6cc6f01822f32b29c1af035601c407a56518e1a120ab27c6bf04c21c82b26c61f0c2a592e72d8530ac931c749af8966ac8f1fa430686152c8b19fcb21c1a90356519ab20c1a903562c0a7b1ce1f020e37ea742c4bb09863d8a72dc083270138fe71f8e5b01ee03ec70f4e5b9bf603fc72d4e3f9bfe38fc0828e8491ab06b40d488d4ac5b58b4ab0563f9c36129c70f563dac3e389a39cc6d30e7150e60c58597287158ee37e833a9caf394c73084a11cad58e635286a700594aee36292ba9eb7129c2598f5aac6f113c29856358fca1cda2b5c1290ad558ce0d681af089a012c0165631893a3d9ab17c20b009200b2b16c49b28231b4c3ec9410ac570dbc29856298e0a1cdab13cf6f1d7e3d440e595e51fb13afe7888f5127ae3afab12c19506422daab11c6d30f121aa439a5621a66a08eaad3c0532b4d13862709590ac3f386c2508e169ebf587c25d8f5eac3f387c2598e16ac3b1ac43c6561b8c3e1854298561980c6121ab0bc747288d47e60d681a90c1a186c0a191f9028158562e184e5131d584e0d681ab0b5e05c2b08c6ed0e4552b60d681af0d6e52b2b06c06304c65832b07c25d2c1b068404b560b8cda2b72af5c1ad035e57aa6cdc8811b355826354878cac0f1594651545f89e6157c18c945eac0b226448e89150911580e1ab8c78ac0306b40d58170abff1654a1c55fd8f7a1c7aafdc1ab2b2157e628284bb284157de08280089df33be402b804b1c153be670b80491df13d7e2608f5eabeb16b41c555f3a746267438f55f18b2a57ccaaf4bc384022f0aaf2c33f044d1dbe3b787770d75578e36e86db0b0d57869ae804d2b3d577e23584e4abbb05940b4802cab4f0d14ad355d7889a114428b55cf8eea1db435d4815902a206c35d55cd8852198c0b585faab8f1aac34f8822ab6313a428b95af8dc2482cad095ad819e071a05ac65f016a14ea5e1c1f903da2f0aa19d29d2106128c95f5055893a12d482a456b8c5e201c43594330ad556ae9f08532ab5310342ae456b8a9a17442b5555d8c925572acfc6492b3d538ea718346a3ef40f4910826123ed569e371822c927f189ca89893eab4b501424047ab91761eac217c42f0b75568e31d865b116e19faacfc40d0385551631d9544ab1f18ecac742cd924624ac166424d8e1e09320e2c28f0389047e2ac811eab3b1084181559788024dd24f1c07b049525de4bb89e2883b107432a888aab271d8c6cc49e9884a22e422249078dbe08a2316c3f50c5a201c48389e92acd517ea2f8788ab2331340f28b90ab1f23149ba553d8d5654f2ac5c63310d156263fd8480ab0f18f4ab255858c762314863558187f61112ab2c8bf2ac90a964a08923054955de33287c2aae71b7c113557184620b32ab7c63d218d553631c956ea9bf18dca6f432b87fe1112154c2a92a9a0caaab4c28f054d559e3b2863310d555762069374aaab18cc49f555189d2145aaa6c8ff124d552e32b867eaa8b2304863497792ee15aa2cfc14d0b3d25e61f9880710cd23f64bc859e8bff4d643e985ff11fa26daa8cc40b2a31550631c867aaa7f1e5c445553b8c221472a9cc6810cf6196c46555378dba56829a3d34710cd24de49b8888aa6722ec340553187e64d5c43355198c765462a97c70b049954664609518aa5b4d7432482bf26e9543e2a1950eaa4f08741a455258aa21702a91c4930d75548631d90c6aa3f1e5c9ac54d38d46534aa8ec54310a9546e31e950caa331dec9ba551393ce24cc339550f8ebe4d669ac888a91fb23f4284550d918e431aa84d4051045540e4188ddca6af4d5c19454fb827e070aa7ccda70bba375260ac765182953de2b78620a9eb18f499e54f390622222a78c60f0b0d537e32b94de8c5b0fbc31680c729cb04ac0da54e18c6e19f2a6fc5e70cf925e64bc89f4923f247c4f354dd8dc6089aa6dc58b0b0e536602a8b7ea9a71ac43c254cf8afe1e2a112c0530449533636c8226a99718f49b551b18c7a51aa823d1b1208e01bc036901ca08f) (ReplayFast.packedGroup 6 0x22e3699634801f026c045800e842721b40e6c4431195022eade86152b7e1c0c04587910c3e14c2052c6d32b19022e12a836f014a022c369836b04aa3ccc7c08fb11fba096412e8f6b057205547a88ebf005e089c7b795e5063212e47ec87ef2c4d029612a86d30fce58a2045c7e70da60954b14808b014a381c707836b1c461f9c36982550c2a0f641ef861b2b06170c1c88e3702830d7c2cc8d64814b022c7078255014a050477881a380a63daa0a0c36b0fce1b4c12a81ad0c2a186c0d59583039a05048fc801102e20f8c2df414186a6022c12a86d32b0638dc37d93d71c16388c0d681a900aa068c0a181411c66157c18c86cf0fe2203c4de95b910724fb42ca8e1a839b185430d81ab271205cc04085be814b022c1b58e2304aa0f4430683df0c36380c05281551c16068c1a78e330b16159c1938d3e8347095430f8615273258aa0aac0571ed502960458e0306d6388c3f3860d0c36162470b8565014a022c71186d304aa18541ec861b2b0638dc39b836f0d561c0c71793bf103a386c2df886d0b2a38ec4408dd0814b0294045836b1c46380c2b28041088e383c10287e70da6095471986cd2a2a25444ab89c32b0638dc37d87f12ba620244c9832710c21d0478d8e0a814b022c1b58e2304aa126c24f93b31c35003e04d836b011609540d681ab0612138410986df1ed60ae4029804f2bca00440178057044e0c6400780a51df2389c7118e031c661b0c25b91e912ae4de44e1934b2ba6381c3f88e3706ee05ba052c0a502aa3adc7308fc11ece065c2b286cd26fa50fa0aac2611d0a392c7538f371e3e55f40cb8ef4814b3ea41308f26801f026c27086df04aa0ae41138319061257941b58f6b00ae014c2c6802f0022013c109808b0c2a0f6430d846306da02944e793bf0b86003c0e681551d1a3a2473a8e991cfe3a140d1957c839b3b7c7698ea11db63bac77386c3287e15943f895b682ab055407b8e5e82ab05542cc8fc51eea3b1c361943f03474dec9a54155834606a40d58155040e08245478a3b14ba2b5c1fa81cd10ae0a920aac15501ee39ba0aac05d0b1a06ac4788eb71d863ab47218e850dda55f42b19129088e02ac4ad8c5902aa236a478c0f71cc239ac7298e852afa1fbe3f889c4801f185430d85c3005e3be47118e031bf6381c6ff8e37088e4d2c2b2810f015601942cc88f115a6003a270c30906d6022c12a8f0909c20db46ff87ef1c46118c70380a51c6e166430a861b0b8606acaed47ef81163c2412a836d0106265a270c08b1e1213843f7801100f639dc07b8fcd1cc11fbe0458f0909c2134473b80ff1f29118e0d686150c3606ac03f846306e626b42df817889c30dac133808b061213843f780512bee391a3f7c36b04ce022c784830909c2113410681ad035e00b403d8e7701ee3f3472344e184ce3c142618f0904aa185430d84e101061fbc052961489c306ac27043098116365472783091e55393e7098e4f1c4d365604582551b2a3daa77ac56526f9365677a825500223d221b5c08b04aa187c3068f5b27021b7c7b582b9009e015c28c836b1dea0db46ca4ef59dea389c707825f1c25365630f938104aa3dac00886151b294e067ad808b04aa187c30a8ef106da50347098e4f2702389aa06c25501163d6c778836d0c3e1854a0693811e55503612a808b1eb63bc41b6861f0c2a0c249c0ce7b099a14ca778cef11c16383c12b8e129eb7022c12a861f0c2a50349c086d31eb5503612a861f07a2183436f8f6b0572013caf280570a324d042ae964705c54d063f49340a703095430f86151e120db46ca86150c3e50347844fcd835206bcb2a4f819e660964788436b8fce0daca5f4f5ba71e58aa7a4c9cf0c2a187c1b6853691ab015446a4f099e123e0471349c5938a574a73bce8d04ce39da5f5c1b317d53c6e15c87869deb3d6c7e64ef19dea098c12e8ef09deb3c6c12c8ef49e573d241338ef4861309a41844f09a7023cac12c8f08a70309841338ef09f9b3d241308f1a9f03383c12d8e0a9eb709a412e8f2a9c9f09941348e0a8613389c1318f08811709540d5960701160c24ac88e4f041a01d4b198e7b1f021c447ad4f8184aa393c4e5861f0c2a0b6c7e6853a9eb73e041328f5b00113e067c08f949f9b01d49c04e7b8fce1c1439c4e4f8612022c12a96071f9a5914a30964c8613022c12a96071f9a0c24b22964d09b2183430a8e4e861318543068309099e393e33d964289a306bc0d582dd01e90c264e5961a81173f3430f86150116272c298844f1d223d0c02281071c9d039e073853681170954b038fcd0c3e0f4430a83d9035e06acb228f490fce022c73d807101ea0b94b2b8309088a481c2688530acaf01c40d581af01ea06a41778b0281173f3412a96072c8a3d24070861f0c2a14dc369861f0c2a022ab2ac2bf01a9022e04584d10a65594e36f82c30451298653081e103de28fa530ca3103c62ac20fdca5b144a07ec530564d9e12095c7955645ac8a099412f8ef0ac8b3bd412d8f1aac7358e452d81f7144958e60ef81eb1461297e0d481ab147b28f40ef8a5eac632b74b17ca4503c6298a7a6cf4d132d58861b7853a9f0358c47c053819396187c30a938105ba14dab03c0491ed552fe3f386d30f1151863f3873ca7671f9c36993b29f9b18543069641088659127ddc1ad035e58e27d6c3d10c1a))) (q (ReplayFast.packedGroup 6 0x1c844ce93a3014a385c22686dd0586382c3e382eb005a3e645208a910e821e223f7c23b058e0b2c07a8dfe8f8f1f14375872113364ccc008805b081e386c748807d1c1e0cc6a7e8dfe8587022c713800f0f8a1bac390899b2666026c0d681af02aa4ee413d826d00b6384c707840f261a386c0408e06814b022c713800f0f8a1bac3608721133a4dcc04d80a511b2382c6fd833105851c960458e271c5e1bac70f87c510ea003c3928e1711b23c046fd899d26e64e8c3f787c71c151fbe0d481af2b4e013c70180dd008213cca0547c78116389c361809b0db6003c021940b191e517c10d47258e4a022c7138e2f1c3e1f143e387ee90eb022c713800f01360ae405592bb1c151fbe2bd81a924162ffc6ce8e03024e2e3a3e3c61f0c2a131c29847259c5e022c7138e1f0f8a18543068e230e4a38ec33c866d1bbd1d0628a80c11bf51c9604d8e2f0116389c70f87c5001e1a144ce93a3015621b41718da711da119c2724331805e014c19842eb805e015410d82a5864e380a052c04314ba380c0d493732746323c10d855f2885019615280a50116389c0328e370dda026c3a3800f05d61b6c4368787057202ac88b8e0a85d70a940458e2700ca38dc376809b0e8e003c0d681a907be186c0d78e330d161b043f88723133a4e8c4df80ab05d6138422686dd11b61aec3c487872772005c23388611c16202c18c83270292380a270ce271c6e1bb4360872313364ccc4ce93731c3e385c26f84e512ce113c6fd84e11d22383ca808e070aeb0204b0944e1805e0134198c1cb1c050baeafd82a58136022c713849b2c7e14b43e340a58116389c0328e370dda026c3a3800f0c2a0f6471d85e10f720b1c16f82e51c1e37fc033823b2666266c052849b0f8d02960458e27001e0baa032c09b0e8e022c713800f07a2185430680650936029422784e10dba131c7118e1f054a38ec33c87cf0cda1a1456c899d02964e8c0558786854b0194052849b0116389c007809b054a0b1c16f82e50916383c6ff83310de2019c719823b0d8215d2270c0a500ca126c04d87470116389c0078e170d8613942d6852d091e37fc27082a5111e056c16f884b0d4652b47078353005e1bc40338381122e4dcc9d19421015628ea270c0a500ca123c0458e271c2e13942d68e1f089e126c04d8747001e06ac71d87cf09c21bc4707820d1d220b7caf689cf271a00bc3dc8e0704da09bc1a9883f1c16384c35d86db1bba3194719815126cd13860458e271c761f3c361800f013623643908dfb133a0afc9b98fad09e60c240178fcc825b04b411d40ab8116389c007809b053e0afc05540a59c361384032849b014a383c43a8e3b0116389c24d800f122a268c175ce1f0f9e1a12055c2b91bf6382c01d8944814b026c3a380650936386c05587b909c20294106874707a21854306844d0dba511c0a5883f0f0a0bac41340ab801e02aa270c0650936003c04d82a501570b1c16f8a8f1c1d01960458e271c3e1fbc71d84e11c3e022c71387ef1c761f3c3a0809b001e3d7cb1f84bd0246109c2968e231bf6381c6ff85ad015601946bf80110106553c13c8e0f1c66380c10286f10d8200e4087871f15da1c923f7c08b1c4e026c15282e52bf61f1e7af81231c7d1d0670f808b1c4e026c30f86150c1a186c35186dd0db6385c7af8e3309c238ec152815b05ca14cc2d68e232bc61ce62b18d9e89c31f3c6d3417986aa08f2052ce1b0116389c0078e172c3e1b0ca40899b226e383caf693071c0d022e04d86d30fce316437f942901361b4c3f3808b0e82384c62c8d651c161bfc3a380a51c361f1c707806f001e4874ab084e110ea381c1a982c712be1ee41528ad71c2e1cd42268e3b0c3e06b430a860d0356134c70f85330cf2388c336807902f22b7441e86ba811738dc62c80a51c361f1c707800f0136022c70983572c59022e37f809b0e8e01bc3f3800f0c2a0f64143808b0e72178424d87ef0f713166052961a932b38dc70786fd00de06b41ec83df0356384c1c48abf123a245424485930b3a381c03c81788f8f029404d861f0c2a09cc1b69620814b026c30f8615014a09cc1b6836f0a6d1d061439582814b383c381809b0fce1b4c4ca852d1c5e1bdc39a852d1c5e01f438181af0356126c26684c91c4603d470b8e1f01361f9c007861f0c1a0b1c052827f050e0bb47058e1300864864a618e031c6631646fd851923520b8ca5f895110da1d044d58e3b0f8e1e7a62cc09b009a3f32052c0a5013526567078dff00ce026c30a861f0a6e1d1c4ca82c70f6e35947059411001e026c24d84c90916385c62c8ad7122d359613f836e98b308ec11b86fb06a6212c71b499581360dbc4ca84c91c2e1334711849b01361d1c70f8703089e1b4c00786150c1a09fc1438e0b1c26530c7198ad7122e2afc71b82a50fea19e471d960b0d752b5e021937327464f1c4ec84f3053e52fa4cac70301361f9c4ca48098da22022569c38b016d0b0e0d481af05860352547c06f09c1202602188088deb01bc37a4a5d83960c9c8f84a3b89e61e224ecc0430da2506a4d6c5c90cfe17d2478c1a9035e03543be80d691b70084a2a4809a8424da4a0d47ef858e13822c6c463032a53bc48844e18dfa2762068c78501a21e1a231c6d126210f8e13b938e86d713cc184c6c328410a963a3888f0fb61ee2113c04f2ca5) (q (ReplayFast.packedGroup 6 0x119c28b4ec381660a7275fc32d07d13ade4578dde9d5b19a421893be827f04fc0e34ea7907e1aea56bc64315ad39fe3b28e7e9d4310a41f44e99809e44d26b2c4051ac91f5e3af85430fae3a32748c6170a2d3a363af958a9d130f741624e859006502273fc0c5054d39ee3d287a70d7539de20281c29ceb197c29b4e6f89161712735c41b2a3d39862a3943c9cbf12740e8496d80ae25b2478c65911e11f3e25087ce854b1bf415240a5894e0292109c7e90425394e378964e9c9f0184b074e4b895a5832723c25d28ad103e253840e9c871b4494244c5894e131246cc4b311b138fe250912e8303004c0c04a5d8dc22972719c41b2a7d2656274899486db1bac1b64e2f8d825842032c6cf00c915ae1f9856a9c47102ca964e1784be51b2709c4032a4d148626185208a9f01849ef436982320da2225c44b0a9d171e0bf85c6954710645514e0f8cb24f0a705c65913b5381e31c82509c07010c9e34dff84e639ea6fdc06f2979377637195e492f318bc4bc49e9880227a26e8c7032991369625c957c839701040e54d9d80e6075a6cac3f72acd359632194fa84f3015413c494780da251a49ac42313d91c960d48934866b0cd439244858dc212126b0c057227534a6200958e98b31924ad44bf189ae34a24c7c083131d21f602b887c95db51acaf080d895af070ca3580ad270d2a8e32994f29523196c21585e094bb11cc32395ae932f1c342d98482932b483428c49918c16071a443c16b26351806990888b110e18041ad894091e314dc304867891af1974463867e912719a421885e091031ea405e4875a6525642439c8730a6d160e02a85832a6d21cea52807d0a611fe621892008a23012413e8f6a8a1b143428886208fdf020c26385ad131d1f3e01b86c312e61bbc3619481006e26744cd9373283e323c2e896188f8f224c2fd47bf806a1b144b94725822a1fe2270c061225913469b993a30f7d121602a899086db1afc43942eb8c7e13a492442c380e64f02152c37b298a4c32055c15102a6310a045c6db2a2d0196193821a807306b40d7808b1c4e387c161849b1ebe12f471180390d8a1b047058e332a9e4ee201cc08b1c4e026c03282c309363d7c70f84a71c3612f471181231bf61b7425987dd1c5e1bac3dd800f07a20f7c38f899d274602ac01c8e33054a382c77c815510fa09e419842a585d600ec10d8279054900e603287bb001e022c713809b0fba38bc37582c309363d7c70f84bd1c461c7c4ce93a3024637ec36e81ad035e482caa7857b1c064ee423980391c161de410d836b86321e2a161c08b1c4e026c03282c306da23c47b142c3801e022c71380650f761a144cd93330136387c3ee8e2f07b218543f485bb1c7606b430681af058638dc440836b1c1e54040528e071c360204b09844f1c4619e43368ae71b4a00b427280511ec50dae04d80650fba003c0458e270f761a144cd941f0c2a187c242836b1c35121604d80651c3e1f74717808b1c4e003c26842c3801e022c71380650f761a144cd941f0136387c3ee8e2f0586383c2428e1b09a3103c46b805b09a237fa242c09b00ca1f7430f861506d7020c26885368587003c0458e2700ca1eec342899b2666026c3ee8e2f0dd6387c0d781ab014a386c22787c70fde06b40d5806b1c0e16f40b840a580de103a032c08b1c4e003c03286e9014a386c1b5805b2c7e4374052808b1c4e026c1b5963f00b60194354869f0d861b143608e171c1638cc15c815505861e1c1368e1310da383c70f87251c761c1c3e789751c6d0db636186c51df10dae0528e1b06d60db403295eb0dd2022c713800f1c3e129c242436d80de01a4707836d1bfd1216242912f122a3be44d186c529010dae052836b132d0c269b9830886d7029470d80650116389c007836b1c3e1f14717870b0e0e26521b5c0652bd600bc05286a90d3e1ba40458e27001e026c52e8e172c7a138443a899d0f124dcc1b54a5d9c260194af581ad07a206a41ef81af08aa4ee402880551df237ec701834706422faa270ce271c2e58f478040a580ca125c03280a52c26388c3848e2f0dd2022c7138e1f0f8a12f443a80651c3e022c71380a52c26388c25e95eb0d521a7c04d878900ca1c24386808b001e06ac39295911c6611ac27040a580ca57ac01787091c5e0f643868e370e22383c354869f0116389c007809b03520f7c703839106be540448b9373274602ac3c484f31c3e1f14a058bf11c2e3be402a84710d8a086c701812b1ac101960458e27014a01947af4a3b8ad21d061938c7c858709ecaf24065814a126c0458e27035a06bc03286c50d82382c71993b92a9e387c25e8e2280cb1154052849b0116389c0328e2f0dd6003c04d861f0c2a0b0c719920b1c06387c25384bd0f8a386c711857b2a9e54dc2418ef90b5a16bc29b8e371c0e1c7c0458e27001e26744cd93a326662064a808e131c1e0db6137836c858711540328e2f0116389c00782c31df20bac9d1899d1c3e1bac3e2871e85872004052849b0136048c6fd844d0116389c0328e2f0dd6003c1e883df2c7e54dc70f84bd0f8a388c2be8e0300720b0c15c815510fa0cc613d834a8587380c7488e0f100206b41e883df035e382c1a783271546086c016890900b601f49998330814b022c71380651c5e1bac007809b035a06a40d78e1f0f8a21d43928e330d82) (ReplayFast.packedGroup 6 0x543a16ac8a105aa54bc91641bb8376516a5b6cc3903ca2db25a0cb4103ca3082167cc3303ca2d7a151cc3f03ca2dd20ddd6590846377c15189b519aa35146a082cf07ee0ffca5f82f3076a33fc0dd8d2c936b0edcac042cf96da07c45f442a39bbe51941ff94bf05e60ed49f98de51a360fcc6b48cf503771e5c42b8761051e0b3c49189b52ad2041c3e941b5834a06ec15181b49d4f10247535659a8fe0c0ab2bc42306fd595612d90828f6b10643da559dab3a1112ab9d4dd2ae614a2b29d47f18c1449e8938d4287d70fac194564f87da5472b26c6cf28354d5e02894a090d74d5c435558d8aae1882a15c64324914d6eb0a93de9ecf1c34a1548d3851e0fbc469486b87e621aa3a5c39906510cd6aae8c59081a21640d48423297e4d74acf83b5066a0bcc17c874a9bc3107c1da84448bfb17f44344dbfa6b61d1cac64dbb9b7636fc67b87631bc136ee6dd875f1ecd36ee6dd8cf2ac8f199c0d4934d0c8e1c94274934523e1591620583e890471b84411563f80de38fab1bc6df0f0958d6012801f01e9225e3028896ac67201c31781292a614fce9f98de48f6b194c3da55c78916138a746c3f31d19563634f87b886c7054c1b1431386260e2aa9dc77909314a2627482df0a6d449e6c483a31759363638186ba863b19143bc84e92b190a8e190831d224e0a8a0ddc3ef0375104e209841b1b191d3e3fa95c710910f1ea9d8d030832347a18dc2e506090ba6174874e8377240c482894103760f1c18d82a286c7106441883631545351e45e88809a8335044508d4685ab22843cb928885a30b541e282d0a2a3015c8a8562d8daa207ab15c33507d1589e00a801d0139204620394f308892036408868910195886872905701ee450a198c331069d3b6e3688edaa6df58549b780d8ac3f1b1410d561b8e9214eab0cc0110285585600d801101b1584e013801901a9583e02288f6ac1b26bc17280bcabf757ec0248346a6234c445d64fa99f52362248fc507123e5552b05c7ad278536ee3b28dbaa7071ac4354884c88cf119c9c156078db61e1aafdc3472b7608a2446c6df0f0d1ed6418888c8f631ec43da86baabef1aa43c355ed82ce058c0164f0590ba3c12af5c04d009e0d3275bceb71b114ede31f93b6abcb18242788f48a9e753cc62c474f81661d3aaf1d5e31bc944b632481a92aba44b43a380bca1bb191c20290dcabc7379c4528d88abb71fd439f881caba7156431051f18cce4c8c8f84f5b9aca10140d486470e4a06047ad55bf869656eca02881c9eb73d6c73b55bd8ec21e5c7e755238a6e14d42779522ab770d1c371834aa3f3199c8fc55b7809e06faad7c8271e9156b60408174aa4f13c406c47a589d214dc3d295269d430c34750474b8e960fa2ad4c6450ef211e2167c41b12560b3a0b7c07902dd545e2129516ab1f01c404e558d84a2145cac5c0512971560e27d8e0285a7106c3cb82d2aafb108c99455678c7e145a6cac3f71b2a06f473f553f8e1a2122a9dc417083635b2a96c70f109140ce822903304ca4132a93c5370f4e1aec3b786e10a2d547e30c860b0b11545e45e8836a007041480154fb8cd24c8aa08c6ff282153ce1a0959e8bff150c20d87970bfd53be324959f068211e2a64c9a9133d44b642c8893017a19a4383912ca98b00640158142a97f108c2225389a71235a2a5ec70b0f7152ce33285bb0bc21ebc42154ad8036092a9cec0c9273951b689791aca8c313a4a06545f8c1639daa2bc4a120e514262a18508a8ab199ca21c5fb00f24ca2a1fc403027603340df543d813a44e402381bea85320741a454118e024efaa06c48b27db197c29853df808a027a9ebc74313521daa4c8c403065a0adc19e8990a78f3d647e582651e314ee6038939701394e663808848a72f004c07a520189021882326c7970ebe150c9ac88550fa619341e189b5265224ac900433386660fa29c4c39f17594e06201822102760d1a9bfcd6b225d4df60398174a6f71094222536f802a05d29b4c0752b754d2e24d8722a637194c71953119b4617746e9413f8c8604fa942d52f250902d603f80b4a60f004412552bb81a6191c1285285816e278c29a4eb79d6e379290ecd6b02e94836a28880e9ad70c3c0898346826304c46b5520181c20b4a8fcc3d5061e47c68979328a3d322a46ef429b88f2205414d8f62a353122c26e512da646052a41bc7a9225904d63bc8836826332fc1188d1c800704d40018130a27708447af46018c0a54ea167c601059d3a9e0698ea6a26b1a9440e512f81de52ca896c6650b7544a60789396a22f16c42f850dd827656b27eed4a5002252827ecc07f049d3f360d7861f0a6214dc24780f49f8b17446e94fc1903a0d2a7d8d36f0ed53eb609b813b00593ea66b4839d17593b1e31f8ec69f3315a48624f8187ba0f3c1a44f7586221a2a4e2c9c503953dbe1a4834b00a608a256ccad915b61aea7b3c76119cd3d8e27785b49ebf0c3c0164ea78c8e071a421c8431d4d3d6e09b802c89db13ac276829c9d77183430f8ebb0a393d260e18f2728d53cde02792da9e5701ecadd4f27809a036278fd46b03860134a504f1ba7820d3a782c31107d13be6351869f10993a26744834e921b26a44864ef588a258da778c09d09bd3bae3d487ec865b100c196937e9dcf014423d4edf804605d276dd33504353b4e3fd86ba9d8f)))) (q (q (ReplayFast.packedGroup 6 0x516a074c221080603a414c8b27117a19ac466877b08f2206c3f584df08f613a495d85310cce2f0a110c7e90cd622f414c8b2701d20884a5c87eb09be0a5446683fb1ac21134128844308f630cc34f86e106920c348fc8f2b1b0e07e40f68bbc852b101c893847904a2206c23d422181d20a64593866b080a1fac271946b294251842f840e9853219ac008829b080608843f584df09c6014402a80e907ba0a541a385f1088657341de429b85323d8c3f584df08da015402b829b07f6230c22190329ec72c9c09d8e7685330a643f587e90cd6527422182f705fa0fec461843b186643bc7b18fc09f9b07e45e34f638916123403e852b0a4a35848fa80f51f9a02cc7b18f05082611a4370864b061e0d228fac52b089e4dfc2fd50ef91860fec245852b0a4a19ac77381ab2a1643ba89ac30f2b7d43be87784e49f83542c272429ba26a0c0214cc4050fd2122c246852b0a4a113c45e866b23ea230c3248fc108f200a440a829b0b6a0a6418051f5880a1fac45e866b119a110c17b82fd186647d28fec357191947d672d848b00fa113c335950b1a0e13946c48d7b227a47cc7ad94a0a3e710140df8137225e47be0ff81ed163944f6202813b00a206fa89ac0f31785439e3228516861f0c3c873512d8d465872893c7750ef211ea877c0152bbe015402b864b068e439e1f08311240140e6202913b06960d241058faca06b191c28b5033a9c60d327e0c1a9119a3f0432495a508f13f060d488cd293219243104fa98416083414647c78e1e57143e34f5f81520d3278dc4e92ace56d4298487b8d3e582240bc81710f53b9e009801101e915de2bb94f69dbf19947568431084e17ea588c5d91621308693a9059244e09846104ed3a57a4b8c2579080890b12141a44ebf8dba11ca744c6dd1dcd384e1ea83cb069d379e2828cde9bc701dc6e6c04901410cde19b8ebe9b3f216c186913c9b13358432a84e49b0f361c6c58d8904b6099c8194d8b9b0e09a412f90329b1340d413091ee9b0f361c6c4825704c640ca6c4d22904b2416a6c3d1fd23ea097481d4d7b9af6361c12d82672095361e81c826123e535ee90f908f04b2490a6a0cb430bbe3272696c40300a201547444d0796da2e9c2e68ba299eb120c355848098c7176c2ef8d9e97ab030c5ea4c51880a06a49a68f5f07d13126355869f103930ce1058211186530fe3be92ba98732cbc2ed8c5a98671ae43539428985710140d486b11d863c12610d22724ee439c933927524a21bdc46c4bf98a82324a5f4c6290c4e18946db4bc58cd651f22e9cb6d0ba52eae30b853a8ba72e9c2e98b9097330d2c3fa8b75ab763f025b6c5d50bb637325afc5d51b052d0600d8ede917b22f4a4e4b2b83fe2822492d569124a38ca56dd35110d12ac64948225037d264621289b4924f1b8c40f47d787da1f5a2c6c0370b1920fe321946a826304c4a2d4317876a0edc18b4413ac6a104c35d43f18d76006411643c980e24e5c04f437d85520fa2167c28f0791069e21881a910b610349a6912c826304c40d383f1034e04c444980bd0f2210c433494650352216c1678409269a44b44d785fb263a249c75b837d1f5220fca1f8b99225e2b9456d964f156120fe15483b92a9243bc083927286fb19a421885fb10b6249c4d781a908124d348968893107e0ddc1be83e92a9202cca3581bf0c8626449c08e13226a57b24c8d127028e011c3a54927881206a408c81132a9206fa167c1a7059e04c2154c37d0551069e0988893017a1c1c218866928ca06a442d83ff269a52fc4d794430bf61ff41db81a7132250fc0758ae111ff0ddcaee91f927423c6a3fec89307fe52fc21886690bf60ddc4d780bd0352216c15483e905d20be41dd474b8e96041c0848fee8e97439408190568cab012404e464d8046007407a4631a6463b4c310441391b6009c07a43f1ac1a0c1a167d60d06090aa608c87fd062d069eb0683028263379c09882cf1c460aa40f581a72ca60c12167c2a903ee3042151c3f105450aa60d38d88854718c4a7241a78262069c7119464834f04c4209839328ca3164aae959f26ba53cc4008755024202e40d382f328fe30ac5b68b41042a0aa20d3d35d0172567c090955d0eaa3164400841329e6215c32682cf18562db420d81a705460ed4181464d866a0c0a209c401294e11120d3c28f06160fbca229569034e249c59588ff0e950aa61f782a888231b6c41243c7878e07dc0f58bc4878f2fe40ef8c48826304c41e38d8b03fa2eba1e3c411082604c45898655263a2e64a3e8de328fe1d7c31985430c9a0f1c3cb8b74882710440988b130caa4c745cc947d1bc610a4a3f947d0826193668381fd16bd104e209864c973335ec0fe8b988cab04c4a3e947f02620c12208c1311b0e07f45d542d587da0e544bc933f284506eea3f83048263379409881bb05de377c16a8655078e519c98e88a1059e10443cb85430c661d7c5bac5ff2a3a1f4c07c83c32659195645083b1059e519c3cb841b263a10442a1875f2a3a4d641f986551871104662881e517310b566ef81bb05de108ca32931d1a36228420d864d1b7904c60dd82ef07fa377c22282f90846107c16a8c631a3a04c43cb93f316e90b561fe8445083e108c20882f905de0b525bac0e3083a4cbc16842d591420b3c5a0946705461e5c118931d05aa0e7c5958b990caa) (q (ReplayFast.packedGroup 6 0x238ca0f95ef090d577e0c484af0206025c7268033056e3aa4ad38f390d82103e2078f2486771ba413e904704fe095419d87071f8e38e47768f8b095e055c0c4891d266653b44cd94ef8206025c3488e7100663f8c15b95a71d910cee13e904704fe0f841ed838704aa216c389833b06aa382477094ef10953a8e0d081951dba15f475154ef9dae12bc34f86e910ba184c42c86190b261704243895f122a4dcc4d186911dd220742bd855f1daa1b0caca433b8dd209fc13e82550c2618641c0891b123a531ca76891529de164c2e095fd1f063b5c70e833b03123ac4a82849b0976577c7ae55fd84fa0954243849b2bca12bc770946306764f942be8eb8abcb126c13e82551c523824250833b1c323814aefc57d27c9571635f95fcab7f3dec2518e3c9ae7216442d8d551ae622946ba55bb9c723e2c2518f76ab6f0d5c1af8ed0ab63384479184a31e4156ae78e8ed11e8225247ab55a986aa3bb2ad2d5811c4a3dfc2518f64ab03560470c84ad1eb9560624f84b91c394e6642e885b273155a67a384ab1e81359e2bf881c938f3b242e38fe2900b51944028ecf1e463aa479c83590b3a0c94695480586ae20147748ea31dae1b0419287f1138e2262402c157123623d4402859d1f12171c758480586ae216419d8d671a5620e44028ec4aa1f51ac1e34bc38dca09e21e3cbc3078d542ea8584b7097a3d82a85cf6509663e4aa7bd4f7094e12cc7ae54f79efa12847b054f3894e3e4aa77c85b109553963608fa0a9c71b8c40e54d190923ceaa5fc70d0b7a2142a58cf2500de3df2a53c67b293125f626785af12f951f642f885d0416113437286ba8d8f1b1c2b184fb08b9519637786f11e45518e7c18f69094638a2a30c6c30d823dca921c4012485517e3709228a8a71b0c2509480a8a30ffc0df54298ac61b34407448980da167424453ff8f821d0c150876aa40b18fc902858e825b1bc409653f38c72431a9d8c5fb2b214d4632e84230bf5253e27493b0854b095c152493b80e6555a49cc355075624e449d9333129d24ee49d8939137e4ccc9a853aba7fe22629cbc3210646469a9c0c2b71ac13cde15b8f36a6ff1bf4a295351901e1a3c986533fa8a2086a997c32722d54c9e31f851ea6330f2c1e68427131e0e1a41fc3ff107d4aee30b86090b0d33c667887651b6549de97292f70ac64a7a93ac01d2c3149462008528a48723142ae52298c6e179c993436386160d8a913c401118604d24bbc979100e25da86ed0dd0a6947a645591e88f7f099c3df4e4b806a392a90fc3ff297d019601f8064a40300d400451f984c252c221cc06f087147d632f95aaa1af01e486b433783520cf4a2f83369ec71a9439d4c218b5e449a2e9d0670966423a295c6d70ba503a607487e30a6a14ac7b1866b184147ce2bd834aa01304240809008a3df422c07e914ca07301fc0eb4c219842542a295c52b05fa40e289ac6130c3a14da5d5c65f0b81183e3078baaa24f020424150ef8036004406a48cd8e221aea295c52b1ec6308245ec6492b3e0d147e0452b8fc622f47b180e90a6a1fac81c852b0fd20fec29a82f705fe396c9f888971cee51ac02691ef1b0e3584114869f119a225ca3585352bca585486ece75090514ae17b82ff1cb614aa744c5151d1140e67b18bc4919b13a481a48bd9ec622f433587e9088623326c4c26704b248e2295c48b091e3624683852a8443088423a4f5f9ebe163a819c69f09053fd6a3f83009f83101c23c4f638cce03a4abe949c9d43008c00a80d881d31f8c0744d8b822e050a595c201165535ee3248478919b233420394ef178535062ca82749a5b57aca314c398c2618742984c219aca4fc2074c0e91aca521209fc405027d205ea5c851c86230c4440b4bf989764a6a588c1ab1d4103a607482fd29391aae7d681c28ba70144ad043b78dbe1e3214cc0510a39093eaf594a08303018c71f40e985321fa4074824f0302101c322831d2b6256a20c0c24f09d21fac3f483b701d222f433588cd07f60bdc21d8b11030235046c386ab27ca40d20c0c1810ba52c46a688f628ba719ac2fb85d32972013c6c545d38a364f946c541819d7613a433585f721ba060432395b1185640d4aeb90391ec64f94077852b9af647ba127c24f118634b2127c7eb076e03a445e87bb0cd623341fd82f70876093c2e98d410a561aae0ff81f916222c32295c65f1dea30ccaf28c2b0a623d8c03e8d8703da30e407585fb1f5a56dcaee424f8cd614ac5938f1f28ce14ac5938f1f01b63f0433585f701de093c6108ba90d56420413492e28d57036c33585f70212041c7fa452b98663f0433585f70a4a14ac72d86ab28ce19ac32585f7035617ec5fc93fd00a6362e6bd8ba897f356fc89a83e127551aae72d807d089e06a435594a51dce03d4610946b037e47cc0598d8b0c160cca355c07d0a56113c18c80eb0bf63eb421381bf2942013c6bd86ab24ce420491b92e9033625a2355c54517f1093e12786ab1ec53f0605484730ffe1b841a64f6380f6093c4f1869f061a20747b74f2b8c924d740568aec9b9f1b5436c8348876f373c1db949c9b9f110c696c30101e62f125d4c1ff03f22c1249bc6d72b41206e4188d8286cb24dc1b2446da632306a14dc29b174a17546e7429b8bb617345d440e981d20a6617f949c8443015c69640e984420bf407442958cd6) (ReplayFast.packedGroup 6 0x35ce30986e504161134305885f0c3a0f9c7b383d307c22f0c26393e50af60cc443e82b91e6235cc15a452184aa2e6434486e5089a05e442f861d07ce0f4c30983db0c160f841058e831ece0e242908bc3098e4f942bd833110fa0bec17c8d491b1e0e546b74521a8fa1c2430986e504161134305885f0c3a0f9c7b380810d7e1ba4290895312db042479245218d7e51f43748f3b1fbe3edc03084c32a6a04b44d182cb29da3a6c29081031d9225b47384e838d7e09545cc868928fa1ba40bc8f2300c2254c7c587071f0e3ecc4cd89a3266653b41c0854f06a63a0c03c91f31efe14840818eb11cb225b615b80ad12d947ce42d85b110953ecea3e86e90d7e254c7c587072b8a3e1a4a9d4ff2b351a26a3e84550f7622347d98f231f0a018435f87bd1f0e1c1c7c585a90936130c9f286890afa15ec75889531f113ecea3e86e5089a217c30e83e70c26182c1058f670e123ecc7ef87bd05693ecea3e870908aa3ecc7e78f350d7e01842d4849b09864f943448bc30af63b044a98fda9f671ef4751c7c51f3535ce75e89531fa134ce42f885b0f720b1c5474b9984fa38544f5c1091e8923d62de88058e1a211a0bcc27d04aa21741ed885b07c20e1c13f81791c2a3c747a58ed100c21bc447a8f571a662e6479f8805134635cca768f4127d61c340c588510b5a3d1a402c85d10b63c043dd888d13d620147a74d738de201844cd89a32666507ca768899090e054c9f54b99a8fa1c1c7a9861304161134305885f0c3a0f9c3728f671e8209f470a827f1e96095442e88591ae63d545cc821d124d35ce36080a51e892e6643e861304161134305885f0c3a0f9c3728f671e820f4c42c83e12b4e3aac01994391e8e15ec5cc4d33897612bc79f8f410e1a51f247ac27d02f2385478e80611da209fc7a5825507a60f84a80891d266653b44cd88f51a66126c26184bb095e3d1c79f8f41178621f48f993e49a6738bc7aa95a71d5600cc9ed48f584fe05e47a58f1d04aa3b44a80933313361bc413e8e15057223d47a784c11a6523d613f81791e963c7412a8ed12a024ccc4cd891726e61bc413e8e1505720adc7a78e51067635cc2578f4111ea57147a94d738d7e3c7476895012666266c41486f12b561c8447a88058f7a3d4a19dc0310d7e57e2116c505284105e613f825502f20cec1168f2d1dc20184acd8189123a53b44028f69006e025c4a4c4b51f2d201613f8f2d0312201443e831912d1246e2bd881c900b09fc15b8e6307e304147cb422d82f20f841ed8387045a0fc444688051d9e3cc41ac87bd1add20161f8888d0dda0cec12a80612b36247499994ed13365714771818912d20c6440293eb1ed92016446887d056e040c73343f1867609543dd82fb07e21a1424d84c109763c947b093e510fa0c644b481891d450fc64cd89a113464ccc9de94ed2b363b3c02f835903120eac9f5831910fa3c82116c17906760f841ed838704aa08b417d82ff07e23b3c79a83590fc635cc79e43f192361bb4030959b12ea4ccc24d84c1098612ec257899b0d121c7c35e83f1063225a40c48ed887e3217c42e820b100a21f41f887091ee108b648d888d12921afc771822d1e612526376871f13364ccc4a484c12b363ecc79a4949929201842d449499d9e0d646b7491b8dda1eec446891b1e623b3c79a86bf0f96017c0c48fb30e46266c4d1941f29da251c9f589489f6712ec257894991ea3c8a48dc7bb111a1bb40308abf2666266c1168ee51dc654d43e584bb095e23d476b488d90be2164446422d80c22afc999899b123a53b4376818912d20c6448d85a9012e040ca9a86bd005e08b415c82b71ccd246e0c489690632018455f891d29da4fac24d84c1098612bc344880511ea3dc49f28bc30af63b042e38fda91eb1c24a3e8f60900b20a430986190b923d749f2855f0afa15ec40246899efe3d947d9870928f90cee13f827d04aa38a47088e090de20cec34489c71c621c2470e89490b3a57942558e248d130954a8093331336246c47a806b06ae1bc413e89750e3e126c34486c30d8220e470c8e350b324f942bd8e24938f217c42c87bb0f7a38b4446c2b911190cee12a827d28fa38643ac84b31c4105e613f83e107b60e1c13e825510ba216c19d81792a7e38e20bcc44f10be187442e83e70c26182c42d820b02f23cb47678f3b00be06243868f6728fa21443718f210b5a3ce49f58f2929a223920bcc06102f21ba43868fc71dda055c0c4891d266653b44cd93eb1eee53bc24d84c327ca3edc2be857b138d4fae25d93ea82f30184227885f10ba216c105947d0d761af437194652b6205e442885ad2b7505e60bc8eecab772174309885b0c3221242e155b1a8ca217442d8ee11f8e3da47e1818910a200dc04b85ad11ca3eaca68d3731b49519642e885b28ca3f1c7b48851097216b47d5546590ba216c26184bb1eee3d94471c5ad10a10cee13f83e107b60e1c13e825510ba216c19d947d11c656ecad894632b4a2144a32859329a2541625784bb1eb9534613e95e51c39238e823885d10b6238c4248e3891c75414a6888e2aa0b217442d88491dd953461aa818929a202fc0ab8f82a9a3217442d891b123a531ca769505012e164c01b88511eed238e42e885b29a10cee13e904704fe0f841ed838704aa216c374833b1e5a38447678f231e7612bc3838f352bbe))) (q (ReplayFast.packedGroup 6 0x15ec1c48f4723fa3eda34bc949124e126c0188e291c32358405486970e321afc38b8e2d0efa330a34bc9491c3251f43848e3109364f942af80a909e600c48a883191ac20a7c4938e29130e1a5c34c8e21097a1f14712857b1c6a203c4e089a90ed625d24c3c20b1292386437287391c2251f43848e310c26113c305885f0c3a0f9c7b38e39124e38a4710820509364f942af947d0dd200c48a88319097a38942bd8e350fe2203c4de89930e8625d60aa8e2c9293252425984bb093638844acc0311bc525260188927129238a424d8de2924f082c36c803291c7217442d870d11c523d6ae895f5131d233602f818927d522369af81ca90fb3d2c79f8f551d561f2c7cc480597262e243b28b488ecf00dc051473990be217422788cc8d135764742876684db161c39c403184da00c2336c5b104f50e1642e885b0e1e0e14428427b90ba216c3878846806309ec018451590ba216c28a45a982264ec22c2c85d10b654fa290ce21097a389228ac70d08f716b4423440f8d8612ecaca434589763d82198c85d10b20cc219dd35f28ed0cc619f8926843b25247b4417982f23e0a0e8c85d10b6211c424859306a607420bcc4a91f2d00c6018827f02f204247cb41d1971a4dfa0bcc03104fa09fc71440f78b62211a019c85f10ba113c6c64031973205e413e8255006200cc7088e190de21b0c07b8e1d03a200040338e01043a1c7c4e3852d1c610876378899d26e609f410e87091c62271c710827d04aa2364a058dfd09e6087e02782b729410876227885f10ba082c35d86df1c5a028c71041d184fa03dc70e86f104aa217442d81d113364ccc55f83811c720d4ca5f41d184fa03dc70e80810d861bc412a8e171c4a16bc0e88e390b521c7c24d89c71afe38c20e8c85d10b6201207bc2552c7d00ce01882550066018c71f84af0dde017407b868480bb12bc03181d0806700c45cc817904aa082c02e8f2100c200ccacd9333133608742608f60843b1bc44ba80f7aa6a1eec4468f6c80673d7442e885b1eee00cc2de870d084e1af4428849b06a608f202ec25502f22e6402e80f709761b0c10f94ed134651dc10e421f84aa05e45cc805d01ee0874030819b27d5087642e885b1e4623d479d40f789761b0c1ed83e110521bb41c48723133a266c9b993332b363c8c79c80811b4a072c7948ea90b5e4f0202ec4bb0d8600dc12a885f10ba216437180f70dda1c8c4ce899b13464dcc99994ed2b2a5084acd855f09e6209410f821d068a1e347548f31032a0cec04b8e4d00ba528473c40f78dc612ec361885f0c3a21741f386130c1621641058331089e1aec7b386e90e4626744d1937329da565407b855f068a2092198c4bb0d86217442c8f2328ee26749b995950abe207207bcf3b1d9201840ca93ea8067217c30e83e70c26182c7bb8f5d089e3d9a018cb990a4219b4198851502f200cc08984af04aa103c23d803101ee1afc3608fb51fa2261c72740f7806212bc4b981a1087203dc03c8e8a8a2b00cc2c2887c88f711eca3e88590d7e1b047368fd1056e145443d447b84aa2e64290866d066200cc20784af21f9103e031947d1e5211ec0188e4d056e569c79c86c112b2266ca0f88951e761c1c2078f3488f73ca40d0847b12e60ae436095a71e7100ce257806304aa1a247948ea90066509c23d8987a9da22344d193e88d131a24257806308fa51f438a827d04aa138ca2c84af0066261c75a8eb30246554c75e8ec90d7e1c1c0528ec090fb1b9437ac85d10b22072344c1a1032a3ad223dcf291e62068435f89728663148433684af00c61b9412a885d10b20cc423d891b1e7111eea3e86e921a21a42198c66d0a4251f43728b9902f2217442c86890e0e246ca3e86e904aa0f4c1f0847b066221f415b89871552065437a81051c892aa6257949e930f00c40198e448deb12bc4c38fa088f712bca3e86e90dca015c089857d08f62aa47ce8fa10dea1b04743807908712aa6257913713361a447ed87c5020a394c73685151fa11a26290866d095e51f43748b9904aa1a244158fe3130f46ac348482b8dca217442c891a8d1312bc12a95c08cdb1484372827d1732217442c8e110cda246c037947d0dca015c13e825507a60f8471a86c10d124f9423b855f0afa3814198832510fa0bec15b8ea71bfa20acacc8e3890571c1c71889c717d51a26037849b0b52388471c80a50e0e38c2336c27d28fa095471284ab2aa638e43838e31138e261a290d47d0dd21b94226827d1732095442f861d07ce184c1ed860b10b60f8410585211c2238741028f670e120e2471c8e3106ae271c33686891c4a2aac5e1888d1ae22aa471686bf0e8657144ce94091056124c6b14bc3a8fa1ba413e825505f61fa443e95a71c5a0c6470295c50332503c4d04aab9c72095442d8e350d821fc46b78aab1aea1c7c17a899d1a0a1e64a04468984fa0f4c1f08bc3098e38149f2857b1c6a0cc4192887d05f634ba336d47d0e1238c430986e504161134305885f0c3a0f9c7b38e3910b64eec71e4521a8fa2164290866d1f0a0ae443d85151efa041472c466d8a422e64344947d0dca113442f861d07ce184c305885910b6082c7b38d731ce20ae4446887d10f60bfc3f483190a2a19e474d8e831f6e3f9c7d1866d2bc53a6e79281051c993a0e0308969012225d2738cf31056a3ebc03084c312e9) (q (ReplayFast.packedGroup 6 0xdc67b98f690d7e1f2c39089a1277a04841b8866d26d221f476a8353064a05fc1d547a7834608b47b486bf0dde1a5c7b087cb0e42266c5c4847d00621874309885910b6112474d8f210deb44ac29944c5845a068c7b486bf0dde1a5c7b087cb0e42266c5c4803110be217442c885b098a3ddc74d84491e422a0ca234449a83e4ccc224820511324dfc4178831132633343ad8cac898b068c1168f690d7e3d8442f885d0416131435d870f0e0e3c840528f70898b00c4541422d8d2e00c410586d9045a11f442f885d14ee1aec22dc6ff187108b636c81a31ec21a5c018885f10ba082c3be822d0f823dc437f8b991a663c82116cea91985068e5c48031098a116c11686d9098a1b240d1804102422e2434b803104161e9c37a855f2a3e323c198895112b63d14a0f88eb192a388402484d929d62c9476c89471f4532560318d748f4f048442f885d0c16216430c858f1f4232742b48ca9196a29f43af86bb0e5232c2116c4c5034601040908b890d2e00c430588590c3208b4371858f0f4e1bbc4468fa10ad232d4651875f21892236051935f1c7d1e9e7cb8fc309f615a4651422d898a1b240d180411712112434b803110be217442c885b04161e9c1168f9709f632ac53d8a79195a508465387570d7625443e086e926663efc4c994470e0e3cb47e3882d113108b63d384c5171200c411684fb0f96329a116c4c50d921a5c0188e991cba08b401e47a7898a1b240d180410d2e217442c87bb111a1bbc39090c5133a157c2b4937301461e9a446c7bb098a1b240d18041171211f434b803110ba082c7cb84fb192629eca1084df12aa01244d48229053e023473d8fbe898b068c5c486970062217c42e8859041613147cd86df0f0a1eec3be8f970dde43142af85690f4f20747d0477d90be21747548c9c898b13143be81a302421314a8f847d0d2e00c43d3871509b632542b285691f691e9e0d18121098a547c5c4847d0d2e00c44468d8d0ad2325453e84db19363c6a262c1a317121a5c01887a7193213144468d8d0ad2325453e8c9b1e363ef264dc03110be217442c820b044e1b7c73186bb0e521e12446c03109fa328c2b48fd11d360dbc7e144c583461e9c64c8697098a514c4468d8c9933217442c94e28f4f068c0908b890d2e182c30c858f1a96184c30e847d0a62082c309885d0c3a217c018869708fa1b8c3d383310a6644ac01883db10b60f847388cb7199620a4418838919191e9e2f485e714ee324c64c86bb0a7e326c3d385309ce31b8c42f88591ce23a1615c878c9ce3216c7de92170569352e2af80410d86323c116d373133a514a0d1c1a3020e068c0188e85045a2e2422d8d4a9c7f1bbc3e58f009a9700c46a5855f0d2e39c41138e630dde4e6c71f4e719ce23ef26c6c0311fa2089c7364d4b80a6352c018845b89f632a20d1c0311d0a500c30c860b045a161c0298b890d2e082c7d081a31f2e1b648688f9b08b6141474c8e5c88b7217c42e885910b6324c6558a7b0bda218c35d8fa70e5223220d1c0311d0a500c7d08b890d2e1bbc0d18f9b08b63974348cea71d81116e366803d26e62674348422d9d0a2e2422d822d1f663974018805321a236347cd50d180623daa7d9c031044e3b047cd4ea98e523aa2760cb8908fa1a5c01888591d320adc36c84df193e324c3b28c6c845b116c5c48031045a3a9c72e422d88b63a140d18f9b0a0a3a2a01ec03d0459068e01881a288b73a1474584fb09fa3b0422d4f998f0a1f6461c4f1b8db200c474c8e669d83014c6a5c0310db23a646a54ea995061aea6a5c0311ed6399a22dc4fd09f600c434b8d4b1d52325422d8ec11e36398c6fe80631cbe514a78dc031044e3d3c7de89731c593b0601886970c260f6c49d93b09d532e2423e84df09fa00c4029809d00b638fc753c2b702ed38fe71f8e629a9700c4a01847d0d2e21645c6833d0dbe3f446b18d4b09bd3a6e23e8c389d0b3acc7428e8b971200c46544e85806213ec27e8ebd044e3912741c70103a139c6377939b1c7d393e0cc859526ca57c270bc18d2261373603195469b1b14146544d75832a025a6b9c85d10b61c3c1ba88489ae3518437795429ac7327c64a880718f5352e024833d1a5f589c0a34d058c260f6c9d84beb933a0db23bec6e30ef92f0e41694089733217c42d82df29792e3602993d495574f8c6a5497384d200dc0cd897292930974acd477d8062217442c94032a3e207234bc49b12921df40548697155612a42518f609557388424e8e188d2f252424d877d01521a5c70e8f5d096a3df23becaab093600c43098b891ac251f49f286ff0e7a1df478d4b89806218743058519044e145a555caab12921a5c0bcc1791c512aae4a48697138d2aa6a828e1d094238624e3d4371c4212bc7be4949929201c430986970c3a14ca4e0c6130c3a14ea4c3cf831ed212747cb4949893600c46e646999efe53cc7d54697893600c434c8de30d2d1a664a4892709361a647b4897581521c66018861d0c1605549c0851c8d33252424d84c109861a6438c82611ec2082c37287391e491c667b0947d0e123e74a3e86e900621c64ae287168e3302a427980311ac20a7c4ce95d90e321dae3a187bd0ed51c66018871782aa3e6a34cc949089e126c42f861d07ce184c305820b0d7a1c6439c8f671e4a3d8401883db07c245449f294e5067e) (ReplayFast.packedGroup 6 0x88c375804f0f821d0c5c4869700622564103836d133626ac19d8e81043e041c72a433b8f3e0b1c1658e5b1e41081e34b804f06ea1b8c11186eb099e0cec34b804f076e081c5c4803126e6259c7538e6c840f081c36343b7809e13ec37586bf0d2e3ed41db845d08f74dcc19d43b789f6111c37586bf0f821d0c34b836d133a4dcc344800501450dd61118049006208a415b8049006208a414f86bf009e1a5c1ba8e550a020db4a64876a86eb01240188229053e1bac35f804f0d2e13ec3b595d9067726748fd42238092013c3e087430d2e00c47b486c909f6088c1148e99053e256c731422380621b8c11184cf1bc5088e7e1804f1ed213ec5c4860b0c323eac2c385631b69082637486ff0e021c147c38f8b1e461d0c3f882051325081e9b98bea83a3145415a41a3aa2a4d7ca00404f9712013c1b88f9a809f013c7b080691efa249c7cb86c30d2e1d6c0d18f4500d23df44938f97009e3d84361869710be216c38483b703a21eec3dc82b705be3974792833b0079074602780691efa249c7cb81a31e8a0edc7b086c30d2e1a3c34241a380d23df44938f9703463e84027829f1ec237d434b803110a6074479295d101060d4c1ba8fa3040e273c7ce42078dda1fc436184470e861ef41b68a07133a266c44288832bb24dcca0495b90ed61da41038005041220e427b850310ca1a1c64741d180d23df40d18fa1009e3d840e8822308f51d6e7ce868f06d911ee4938f970d861a5c018847b0d1f26749b9803d128d11eea3b82611c4201dc04e41d1924e3e5c37882050d86111c22786970062217c30e885d07ce184c305820b1ece2e3435d8fa31d661c243f881cb26c63e720d1c0691efa249c7cb844f1ec21a5c018885f0c3a21741f386130c16082c37194030e723d9c35d8eb30dd21c247ce87bd06623e8c79286c307b60f847a2838904be0d5c4a98c8705ce38842678f92809f3d840348f7d124e3e5c3618b890d2e00c41e9885907c2082c0278e5d03a23e6c282803d26e626740d18fa10dc6500c43e8ddd29ba1ce46558c6f2bf63c943b08e531c410ede134825f1c42272c79241d190be21641db41a39ec221642828dc71ec21b0c01e9373133a0db47ce850510c63e9c67487610fc6370a027c0691efa249c7cb8f6117121a5c0188227009e24a47cd822906321b8c7d081d1067a3acc2b481cb0346255c4e1880d045b1d7c3b08ce883a301a47be89271f2e00c402782290dc63e8434f82271f363d84361844717121a5c42c81d1045a332442e885b0d1e11ec7d1468f9c5e1fc4376899b098b13146378a6b0eb6264a262c75d0eca29e44c9422d9f423d8430588590c323e4c2c38563194631c43b28cb483471b0c0e589c526e61a3c50b4069971201a40d18e5d08fa187430988ea83a300c47a282691d4e38820d1cb89034608b403484c51f2e11f43d3837103a23e6c36186ef0d2e00c430e8613007a4dcc4ce895d044a0cf47a2825f1e4a0db437a8f9c92bb1b0c01e9373133a14147d0860b10b21864759858f0ad233946db87610e39074614f822d00d213147cb86c30d2e3e6c0e88f9d0e861ef415b8e5d0a0a256e7d8803c83a301a40e88947856e39720e8c069098a3e5c0d1847d0062187430986f51e4a098412f8e211e8a074407c8e868f4f1b0c34b80310c3a184c37183711d323e6c72e8505007a25544d4887d053e1dac7ce86f51e4a098412f87a690fb1b8c01882291bba01247a282691c411e9e71082811e89131623e8c390db200c4899406980623a6ca558068866f217c42c87d90f0901a6116833709f613f426287bb17121a5c01883711f7a399c74c821f0dc63a4c6b88068898b2e2423e861d0c261a444758e66866f3a6c1168b89066e1e9c3488fbd0d921a5c5cc8f2d098a087c43e8e628f4f0cdc5c4847d0d2e00c43d38d9709be0124ac784c48f4f3a6c19b8b9917121a440d1847d0c3a184c3e58f3104c2097c7168f4f03a214ca19bc7a71d36068c5c4847d0062187430986f5128e256c19b821f1c9a098412f8dfd03a2394219bc03107ca0f6c73c8e4104be0adc73e8929066e036a4adc47d0c3a184c5e6494788fa18743098e6311d7013c15b94a10a651e9e3dd8e9b045a11f434b80310c3a184c41786f50f4e3ef479686c910fb558c01e47a7845a1a5c3d3482f97120dc23d3c6ef0d865922348c85f10b258da116cb8908fa217c42c822d1ed21b643488f991ed91a461168f691ec211f442f861d0c26216c34887bb0f823dc437f87b90efb0b9429946919d3608b47b486d91ec22e2442f885d04161bfc35d86911caa14043f08aca8d2300c41168f371ed1131623e861d266108b67b08b890d2e1bbc1168e8100d224544d1837123f63db21b8c85f10b20dc2116c1a308fa00c42628f3f04be08b2262c1a308fa00c40e88e1904c208b6790912b18710746024895c80d301a4aa341a3834600c40e88e55044e3db45c4869083a3068c1168f690062074475794031ee6014c7b08b8908fa21647b58f6d0a021f2c6558ca710c63dec3f18c38845b068c5c486970062217c42c820b0db208b47b6877d0f0907460d18b8910be21640e88f6d06e31b7c74241d183463d845c48697006221640e88c9f19261d942808c6d056e39520e8c1a3045a3da437786971ec211f401884db09be131434f86e30f4e3ddc1b881d11e41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1192161c69f0d521e22140c6cf00864cfca14423d825204945e7409798fa2f240938b3680bf017c04b422b8d8a1c8204bc0350312098c04b420987ee1d843148868840f0ffc56b41fb83320eaa0e5c1e103e62c7209fc71b18c901a631b867a80af29840fd40318086323a002c63b2485000e002813f00ae081c7a280691f260014a3e86e90062454418c86970c260f6c1f0861900063e5c49387010e0a3df47d185bf071252c470b95f11c9e3b640d08eb305863882001c057040e3d140348f93000a51f434b80310396500c759819900063e74384870b0e0e3df4a5895f11f45000e03480571f26081c7a280310396500c7598199000a454418c86972702055472e8f9b06da26749d681b30005072e02b80691f260014a3e803122a20c6434b8fa10d82072c7ce820900ae1a5c002947d0062454418c80691f263e8436083d3040e0f841a587151e8a1ba44ce899b137e507c40787f11f461c343878f7d1e4a52c470b825f047a4dfc76c83530b260b0c2718974840f01a4018800522a21b943058619067e2e342c5820683971c2438587071efa52c40e58fa283a30dec768408d8c2618642df8e111c72387471283570b2a355a034c057011a01a47d0408d90560012034c069000a00c48a883d307c220041a5857d040d01a602b800500621b94226869710be21740349447011a3e740e8820986da1c5a0e8c057006200148a8833f1f420234a3e80690e1e3e8c36087f1063226744df880f027f157c103408d800a51f40348705011901a60348031000a454419f813f011a00c4002815500ae51f4374915106321a5c42c885b1f423c944ba87191f363e8c36087f109aa131c9fc8e211efa157c130880f089226f209fc00509a625d2046c0571f2d01a6002805728fa1c047cb800528fa1c1c018800502aa4e0402b91511ac2216442d8f251f3a25d438c8f9b0f7a13549fc8e210bda098403488c91976331c66288a31f4d015e002808d00ae13544ba4057800a51f402b870d0661015e002947d00621a5c30986190412015c65b8c9d092216fa02bc005011a015c4ba84cb1871015e0e8813f00ae0014a3e80310e160554798825f1e9d082602b800528fa00c410482810e12055411542818676015c002803102aa3f3a104c031000a015c0aa8fae83a3082404680050dca00c430586190502074219dc33706ea023219bc791187108ae7c285950569082600282078e324fe20e5c7f12abe5174407413f811a015c0028031040e135c0aa8fbc811b015c00280312702055471681051ccd015e002947d0412001438c93f912ea184c305878f000a1c6402b885910b623240468ddf0a82370a02bc031000a45449c0871927f204fc4ba8d6105fa015c2f68b1280af00c40028d6105fa015c3aa861d0c26182c0e586f50455072e002805728fa072c198c7071871072e002805728fa1b94226885d041639ec3894057800a1c649fc8031270225d408486e504161ce426384cb1c22015c6fe8e291c2a14040e5422ba94e1fb2104c92708b5081e4ba800480af001437280570062182c30c822a83a32e342c5408d8f961f347e54069827e0bf4589404f8f961f047df4005806201a40028e5b01060cea002c08d00d2249c002804f171203fc0828e8f043e398a046c08d000a013c5c481d11e42098474585011caa087c07f8e8083a3013c04687cb00d200145c4869709f61d9c9b9899d1ca607441348f1d066247ec37686eb1e763cd428a820683a31a5c002808d009e1f2c6dc8766811b20bc027808d1eda13f47338005171203fc10f8e92811b2e2422e8069124e2e241db8005006e021c0348927009e0234272940b26e6267441786c304121a5c0e894771e610746361820900d21a5c10587390dc63f4471781d0841301a4002804f17121a5c018826106e23cc428a8083139e0ad47e786ed0f8a1c72046c069124e00145c486970062187464983711f7a09847988e5b0e22020c4e782dd21b901a65c48069011a0dc47c2408d80d23d740468f83009e001404384df17121a5c018861d0c2613ec3b38c9326e609844ce8f230dea0db47c3408d800a01a47ae8037009e2e2434b820b0db20cdc7c286c909f650844aa89a904120a7c046847b1f0d02363e0808c841301a47ae804f066e3e1427d8005006e1a5c364942112a24ccc36c84470062217c42e820b299a4b6c00c86bb0e021c141048f8b1e463e244a4833f1e8100160278b8900d2082c00286d9124e3d7419b8f8509f630e423dc85f10ba1bfc56686ba866f01a44938f5d0db2013c5c486970062217c42e885b0416089c34883371cb21f947c384fd1f1e2b3435d87010e52366c7c54005809e01a40028e1d08f6041c72c4005971200141ba83711c5911ee5c480311d4d11761b88f6c876f0dc47de4005800a0dd603b80310ca90cee4e7822385ba44d2103cf390c16216430c85871e52158c6d98db70fc6218c79e41cb84be32a2002c207089e013c5c486970062217c42e820b1c5238c470c86bf0f961c2422384fb0d761b8c71a83751bfa0cec8fd899d13364dcc4df80a3039611740028e050d121a541118e11056e24a418c833d1016385412f84c486770cec71443758f961afc4b39373133a1c7419dc6f11c22088e04189ce840f013c34b82071c52386437582231bfa11ec4b342238f222e2410f9134840f) (q (ReplayFast.packedGroup 6 0x34c34895a302860edc0d9833b03e2285219dc1f10a86282a0d9c697146d050e35986a50f0a18e436340d380ae0a9c19d80d3028620ac42d81ab0cd21e3c21885fb08a621bc34a414395c2114422690e70a89034e1538ae100ae216c06988910e261f342a240d395c21acc35281b302861e1c069878483670a9c19d8ae10892140a0a1c057054e21fc228844d206a0d2a02bc2a70286015c22386912c71015e153878f00ae0cfc0a185770676006401384490d2218dc343863901ae531427b9107231e06cc1e24449886219a42fd878f0d2a190c3894057867e050c2bb82a70676224402b867715c221f410081f91461015e42d878f264606a404d95d709ee22dc02b433f82860a9c2bb86b30d4a1e1c19f878f0892111e2238ae08893568c153433f8d661a943cf878882870cfc2248577054e1acc35281430c5634a42fa87888c570cec15384490c5615dc19f814315c2109428189e90cd2224c3b385fa8287584c35b8ae11056006401581430d661a943c3878f0c7213dc883918f03662922315c577054e22e442d8449067e224445f88690d661a943c3864b09ee1a3a19fc449054e0cfc44f88bf117215dc35986a50f0e2b843c896130e3213dc577862b03f228aa315c62b0d120fdc992468983f2293227bc4f715e22a5c3b18ace867f112419f87130c82431a2fac44d2c264e4a19fc5f5089215dc153833b0d661ab4352844f0042006422687872c261c6435b8ae10c6e17b4344833f013e1cd472b81032c791c66228844d264d1ade0fc8a488beb19941534449854e15dc42d833b0d661a94228844d0d22112481a87cd0f0e19844488c590eb617c2224c2a70d220cec22485f70d2206a442d8643264619842fa4449854e009c359857710b606a421283ff08920fa43db829c88930a9c22486430f1e20aa224c2a70892126c33287190aee1acc3528789054e1a44570842506761ab4227802b00421adc12a82f3062e20ac2fd921f105e223c9c6892709ee4b0415a923b2b8249aa493c1ff144115de15385770d2223ae57081ff143920be0b585f08efb31643adc57f2b3d1a5688b88928aef0a9c19d871308ba22fc21283fd088a22fc33284250bc21d9c9a8882a88bb29240fb81f11411112635686a5089e008400c844d0d290f1651881fd13f10a9e57786ad0d661ee4227845108ba112435686b30f7220bc3c88ae115fe152445386510a0607b422684510c8e146405c90350eaa034c2bb8a55136e25ec9ac83c507820a9a2bbc451089a40d43aa87d288931ab435987b9089e1144224845d8cb21df2224cae10a8a15dc22e86b30d4a1e1446492fb08922be234ac7371de115de35686b30f7215dc302865915c220bc0138695081a3d2417784468aef1ab435987b9089e11443be445388a2113422985790aee1d6a2b1caa928c513162b184c490fb224438c88d081a71144226864701a61462417c44f08a2199c0798532888f0804417433b8d661ab419d87b928fe111c4328ae090d31acc3528451089a584c28c851b0f3f19143c346958d661ab43dc947f0a0515162a485411595140e0fc81ed14490cee34a844715c20cecac886690f1e21f42a2886906762adc55e86b30d4a113438c86430f3e2b1c3c28503157121f619d95910cd2111c570885b0f9a21a60fc8a3290cb07b40ff89fc905f07b452d482b8cca113c0108451004e50c429845458a92151455e480f895e41923c7c1ab0f1d202e3bc955c8f9b06a432393228f4f0ec4222462b8c56189c51b479f8d4a1adc40f8d6510391e3e42d94fa8ef71924206955d026a1dec576476b91861da63bd9596838f10340e34767805600841bb95e88eb719042c7472987da4d1a38cc859035219249914717861a0ec420f83868e271c5c38989f88e2f07e40f88a128e2707fc51f46e59ef612747d346e384ce390a363c6b30d4a114422685170a320afc3c34565931619ca262c565234d111e36384c5088e1a02363c4c50d5a1a9434a87348d2f150c52146958d4a113c22684dd098a1ab414487368d132adc55e86b30d4a11442298ac70f0a1d7c04d833f0c421a2456446878c76216422884530d0d1a460d4863d067d1a3e04d93228d1322847eb468783561a1a281c75f24ed11262248aee89ef13dc5658765152513de3af87611519131619d844f089a136c5624491884650ea19dc4c5089e0cec27b849f096e12c495f433b86760a2424844f7889e113427b9291097a4a3227bc4ab094a4a72262c33b089a13dc281828909891a1e32e86208a07113c226928f09ee0cec1448503259513de24d86ad0d4a113c27b86870e764b2a343c44f09ee1134947850389664af227bc49b0d5a1a9439d844d098b131494d84a125c51316253849d2551124624d86ad1ec5122604883ae88f71b3c191890f1386202a22dc6f909110cee19d845a88bb1acc35686a50d6e117456c8ae511422ba222ec45d114e228c578445d95e622b4580445b889e113422d906720ea1274840445b889e113422d84a9096a4a3a22dc44f089a4a6c25192bc88931d7c56644478fbe0dd21dbc6392bad0dd632c8ef486db1964310433b8676113c226836c86e312eca2b436d86da418c252906486db12c424f9072867712e419d434b95fe113c2288acd0a7e199457787a90a610cfe42d865b26450cee227844d097e12b494643318ad2) (ReplayFast.packedGroup 6 0x16e0738e3d00b63f2c0b6820d048e3e3c39c80031e323d6401a826306a609249b38fe50dc23dec25d8b90849305b41238f8f0e22039c71e8f59031206847778c211f71016e0b6820d048e3e3c39c871100b63d640018f1901ce38f4131803507b60f8436a86d71fca3dec9da8911274a36947dc93dd18420e2a123c01902da083442f885d048e3f2c38286bb04e6103a123c0031e32039c71e8f59048b066c3df416d86a63d640018f1901ce38f4131803507b6216c1f08f3d07120e1c2138f8f1132245c48e93a329da4ed47258fe51f721a1c2d8821b242e1b147e5405b9eb2000c78c80e71c7a098c01a83db10b60f8402d8353048a091c79e838702da02047c78899122e24749d194ed276a392c7f28fb9242e1a1cb0f8fca848f016c7ac80031e32039c71e826310be217430983db00f60904041807f0492091c74f81db1f1e236c2078fcb095e31d40718c1e881f3d640018f1901ce38f413183d307c21b5436b8dcf1fca56fc1918c7a848b0f6c1f0838900fe0e2a02dcf5900063c640738e3d04c6217c42e86130c32016c041807f1f1e3bbc2078fe70b920d642ce8c8b1aae0914adf84af11b61b5c7e5440f90ba216ca96405b80b63f9c20786918b0a3e3a207cf3d1eb2000c78c80e71c7a098c30e861308fa1bf4207891d261a3bbc03c8532881f3cf437e805b1fce3d640018f1901ce38f4131803510ba216ca7693a51c963ee42078fe5276a24249998dfb261a3bbc03c85b11d3e214416587071fc1103e42c885b2bb6553c9cc855f1ef6103c7e5405b9e7a016c7ac80031e32039c71e8263006a0d5c55f8917123a4e8c48a93b51fca1a440408f8f0d2a5582348cf5900063c640738e3d04c600d479e805b157e245c9d193b51fca247448a94ed1dde017c34a86911f1d1a5671e88952b7e553c7dc469180fa3a7c07f8fa681ef21741ed885b07c20e241c3870101ed06ce001885d07a621641f081b28d1f000c78c885d10b20c64191962d1fc906ce36a81b32c591a261ab8d308d0f000c78c885906320c8c1908fe5299e3b2a325c711184118ae7e58545897a3e9a28fc4a51f4d10e64ce947682af1a7c42340e79eb2000c78c83db07c2039c28f93c71f961b140ab8fe70dda1c8c4ce93a310323b2c0af8f3d07120d5c6ac415f80ea057a0abc0191f4e217c42e81571e7a0834b0789cb0e1e1aec73985451fc21b7437587c511b23dea0abc0031e321b143788723133a266c9d193331032055c7658eef022601cc21384391f1d147e00c80e71eb2000c78c885f10ba0f4c305885907c21864144862b1e7a095c53a86430a3e3f9c38086bb0daa373c36b8fe50b0e358a28fcf3d1eb2147c7c786431d063f9a321c3db07c220a41c4941c8c57583c6ff85448a3f3d641ed83e1134e08fc777838b1fce0d6464340e79f4e3d640018f190c3a0f6c30583e101ce3cf412b851f051218ac7bd84b1093a3ee47c789a7047e4ecc777838b1fce3f5c28b835909f63222315cfa701ce147c1448f5900063c6479e8257009618ac7dc84a511f23e3a315c6d71eb2000c78c83d307b60f8405d95070b562c941a393971dde0e2c7f3835918f1147e79e8f5900063c641e983db07c23f2c25384bd09663e3c7dc8f7b047e541c7f383891fca0d241ab83231a61039e7d383db07c2272c13880e71f96129c25e84b31f1e3ee47bd85ab11e9039e30e861301cd0d9e0018f190a3e3d649e3826304ae38f479e804706cd17d67bd858389623e9a28fc01904aa000c78c885f10ba147c71e826704b23f2c79e820d06f21c1435d86d70aef3dec30983db1f4e12d49d8451f8c3a184ca0a955687cb3dec7eb80031e320f9430e83d30c1639cc162851f0542379a2a2cfd71f4e000c78c83e50c3a0f4c305851d1ce60b1428082a119bd140e08b93450796070a27bc1ab0c7a2274a9485fa88bb15442f3858688a714742c1939088a30b8c36e8518889f216442d88ca889b455c807817b203d08f65a18c830746324204bc23d012d078658e8b3b03c22c12224ce89104611e2223c01529a90f16777859d1fcd0ede32d85ee86eb232c86343658c16184c33f434b885616ea19fc66901b90cee1858364818f107c06342a787624f32114c6511c65006600c88ea81bb22e43e140d391465552063c3b1275d015e1b483e880571d8c7354027894e1304831401986ea00ac57080190c7a431c3f18056804318bc2a6812912ed00660158ae1003218e402b83b70fb6431a00ccacd00ae117417e802b15c229241e286370696015c22e86a500420064226802701ba1f8417f89cf0452030c06382a709f60cfc06940c780321a9411486b30f1a009c06e844d220e0cec06343c580ae00ac570950d08b90d2e02b802b15c211744639520867f43dc86c825b21990cee19d833f04b6482427e90d2867f4acc27e9112867748c427e90de818f006401380dd0d4a08a4227844d14f6289c53e8a8514de18b4063911321f2434c7219100854f006435282290012113406982a705422a34282922f04b64a72153d0db04b64412069ca7b150a1d94537402b9656034c02b8019004e00ac17e80d880571adc3598057054e219421181ab00560064013945126d6182c32181470fc60bf490f829d2ae90a9e3d680568367359c1a340d388a2113406990350d6d050e56d841c81a71f7402bc057054e))) (q (ReplayFast.packedGroup 6 0xd7c04242459f72044428f8f8e8283050402e8fcb02223e3c02d885b048a091c7dc84ad1c7a0a2c665424780b604447c7805d1f960504140805d1f9604447c781410dca1b5c309885b0c322c947f382471dde17242ce8cb8848b050402e8fcb02223e3c02d86130c320914380939904da0ddc2e082d925f21b92122c14102223e3c3098619048a16fc2e482d90dca091e2d5824685b304447c7814100ba0b647e54245848a050465b805d1f9604447c782d980b60a0614582479c7a12a47d34245828201747e581111f1e016c0018f190b26091479e826d1fce165441882471f72226414589172b7e4e8ca888b4b1fca0194765426d90ba216c3808846848f01747e581111f1e05042ca8fb91f4e30e424e86ff25f23dea122c59306f209ec1e2414180ba3f2c02d81412af23cf20a0c05b00ba3f2c143801900ba3f2c1238fe10dfe05042c981111f1e000c78c885f10ba216442d8a75193e3284a7386bb1fca1af436b8f7b048a245c44c8353106221447f3424782220cda0a0c111028230e2036d37f090e3cf403683791ddd050600c814100ba3f2c0888f8f00b6000c78c885f10ba184c42c86190dfe0a1c53a8c9f29ce1aec7f286bd0dae3dec122895f26fe3cf41bc8d730b9109160219373274600c4403821a828301747e5805b050e325a02ec1111f1e05b471e84af00063c640a086c500ba52020b6d55b00b5050602d80031e32099caad8e3c8223000c78c861d022205047e5825b04ce3cf471e89cb131e1c4416d8e74828304441b38ecb04aa000c78c83d30c160f8430c870329ce3f941a7832702823dec2c785691a7d050600c8ecb00063c647f2832707c20f4c1a7885f10ba182c30c86d725f21aec7dc858b0ace2a82088c01902da3f9c02d885f10ba0f6c1f081411f7204441228fcb0e06269c36b80bb25f23bbc1f186bb1d960a2c79e83911c7a0d7c0be8a04848b044402d82451f4e13042c08e3c848b184c1ed93b102823ee4088816d1fce000c78c8c210b5e1a7ca8882791fca3b2c71793a900c904467d382471c7a09147bd81411f7205b47f38df910be214c42c885b04da39cc1408c9f19420b6464984f909f613d47eb82bf10f61e3417193b318da308436d87dd1f9655547778fe51fc2279c3f88e2f1106180c4cd81110ac2166c22542d99f4e09141238e3d04da39cc14080031e323dec368804302da3f9c42f861d0c16216427985171c060afc9d993731f962674376931f1c5e1eecb038fe48503091c71e824500063c647bd86d1008605b47f3805b04de0a1c79e8fcb0df60a0427980ff263e3a7c3e2852d1fc10a060b68fe700b609bc79e86fb050e3f2c1228f7b02823ee442c828109f63f5c15f887b18421d64777428180063c64368804310b220246cc931f053e1eec3b082e31fad09b60828fa6848f09147bd805b0c3a182c03b8fa7050a0b64739851926c109167bd82451f9612cc7d342459ef6091471e84b51f4d09163818f7b00b6000c78c83d30c160f8430c80770516555ca738ecb069e3f942c78a3a828305b47f3861307b60f8430c85cb02823dec1228eef0b8616644c78f3d07220d7c6ab84b709723f2c9018e3c848b05047bd8583003205b47f38141048a3f2c381885f10ba091c56086ba848f3dec2e5860b0c321b541368fe4848b000c78c8f7b0da2010c02d885d10b21bb425b81a305ce50047f28ecb133a0d04089937309a200c4026855f08220f920a0c2450e063f2c2a2816d048a1c4438181411e7a103c1408e3c82833f9c79e85cb0c260f6c1f086191dde170c1c88140848b172c0b68fe700063c643098619048a3f2c36282472c22266c99984c51dde170ca80898f1e7913160b68245048e016c1408e3d081e1bcc79e440f80063c647f38fcb0d8a584401a89a329da018471542818a26016a124c28529d5091e31582458032016c42f885d0dae1aec56095b50516091a0b6c61307b6109c9d8816d1f9614547dc870d0492091412a95b50be9092642f885d00ee236c71e86d709723dea122c5151f720914123ce3d097e3e9a122c05b02da3f2c28a8fb90e1a000c78c83d30c160f8430c828b2b6a539caab8f7b0b0e3f94765834f098a1d020b6c5151f721514073c4271a09016e7ac80e71c7a016c0b68fcb048e1a4400182451e31091e7f3816d1f96016c0738e3d1eb2000c78c824705023e3c207820d04921ce4ae880b71f721b6c16f82f509863f5c7f087bd1b4d103e7ac80031e3238f41318f3d051a47f2140c6c504c600d425787bf290235641cc89d084930834123816d1f96016c0738e3d1eb21c4439c8c210dc23bbc7bd835909763562123c16d1f96016c7ac80031e32039c71e826307a60f847f28349064634e46988c83095e130c1ac828d1f1e3ee43258eee82db3d640018f1901ce38f413183d307c205b47dc81a1048e3f9c1248fe506920c8c3f88d39154a25a414084ad1e7a3dec7c786d70e71092600c82471fce039c71e8f5902da3ee40d080031e32098c01a885f10ba1b5412486bb00661c147c795ff1e7909261238fe701ce38f47ac816d1f72068402d80031e32083479e835712d22a9c19084b91d96482c7bd424780b64e620b6c05b02da4e647f3416d80323d64347805b01ce000c42f885d07a60f840d983491a7234c4552835706b23cf4777870518421aec7c786d72b7d) (q (ReplayFast.packedGroup 6 0x4e8c9da8fc31f2e12fc25a8fab063e3da210ec85d07b6216c1f084270e1a0e1c4244213800e07341028f2d00060a347a58f0b1c52098c1ed83e10c863f1c10984271dc20e1c8524213800e3d2c0e682051e5a000c7858e2904c6018401a8f8303365162102c61307b608149d88e29040a05e410e83db07c23e5c25f80ff1f563a3c3f782dd15a508161068e2900fe084c4c787390b5e3eac10284bf1f2d08167a58fab00063c2c1e983e1040a3da437083491f8608e61918d38840b00640018f0b04c6184c1ed92190409084e03f820d042508ce90586e1068e207a109cf4b02f238a410980031e163d2c1e983e1047208cc90583491f860c8c5b58055028e06842be8faa8467000c7858f4b07a60f841a382328473000c7858f4b07a635ac0898233ac4a3ae2109c0191c523e0c03180031e16098c30983db1ed2158c2c682059d72044c1f88e63009a07ee01680ad10e9073600381cd02c2000c7858f4b1e5a095ca0b8015008e012c75c8f690642118c484890f2666507c9de820526fa084c7e38abf06ae01bc03381fb1f063a3c4be8faa8427164c21385b11f063eac24f937e840b3d2c0018f0b1e5a095c1ed83e106a60e2444c84271f0507360018f0b000e3d2c1e983db07c23b840e6831906920d1c90580471ed223dc3688043070e3cb412b806b043624249998abf017e3f1c2c28f82839b3b840018f0b000e3d2c0e6832306423f0c75c920b008e3da447b8f2d013e011c0018f0b003a01dc0a38f830afe3eac24f82a4839b001c0e6827113960b6a0e6cee11e960f6c1f083871e5a04b61aa818516d1029613889cb044501b662087611889002e2df8da0800f016c001885b00da001c36286bf06d6084c78740078016016c19b800700da0734096896d06a6000c10280a5133a266c9d1941f088608e41198f168473000c42d85851096164c9bf8eff046700d49cf821a814b1bc442c885b014a1c82102c06d066e001c00581cd12da10e4136823300da0cdc005896d0de208149d18239281109b60038ac284670cdc003806d00160734119812c8473016c19b8379000e01b400581cd025a25b41ad835d0726214c42c885b047236c465084431af20fb421b894b129a277c1368ce305da0bec6888dab05261e546fb894084db0a443ae85fd128108e6378800310a61c8c4cd933309c21e641498f9d1e2637dc01a821b128a03fc1f791f88467216c4168dae839b000c13082671de504b6005806d000e016c19b83790006216442d812d1e263cd422186f100c20e0499988cb13361eec115412d801601b4003805b0006216442d86eb039a01841c0812d266600244cd84430f8a394c46587e91e1d073619b8f250212002a096c6eb07024ccc4cd885910b608ac052c7bb0399002e00c826d00da001c02d833706f20e4c00188531c4238447188e0d1be6110c10286f10f8a1b1412d822b014a26744cd8e1d26e64e8c99989ab025a380403e82bb017202b41a2800b000201ac10d89451c120fbc14f84271c7208cc11c82c907220b1ca52830502d61fa42418e2d0d5e560c86b80511c310e46429885b1ab6353c4428799086e50244a587f3128108ce1f7800b040a08cc1ae830b07222f0c3ce43918e8a1d0ca2243458006383412d86f1045626749d182bb015a267c479899b266638841c083530b0a38e4a808e090886184c305885910b6232ca4c866b0cf6152c2d784f3077a0bec9b742bb8006383442f861d0c1621646fe803b04322514716829f0fd211443c3426d800e09b2096c2cb00ce04b2136c61307b60aec9d8406d80da09b2003c06d000e09b67cb955b021238a2088c111098212cc70c4111868a3882003c33700da016c22180071e4a0b6413684c1096614547088f21063e0442003c05b0886000c42c885b0de2001c00486c504b6232c3dd871f133a266c9d193332ab6388403080350702086c1a9939e800f016c036844329320f1400385152ab605e2003c05b088652641e284b30982129c0038f771c723e2c18f8390878b184c305867a800f016c42d844310b2232c3f484b309820e4c001861d0c16001c400831f0a2e3db470c8efb050a096c6488ccb199232a420a84ff0e510c7e42e88590dc2246a003c05b00da0cdc42d844310b2232c3f4837907260dac08880071c6904461ed83e1050a0e441de8111069d001e3f886f1040a000c429885910b638c47068df31c5a096c3a195c5133a266c9d194092666001c0058afd156a2bdc4a2821b047622141f68437063e234c4a6439180060f4c1f0828500ee555ca26437988861f8c227436b80061b143608f1486cf148426084c31f250cde02d83370fc62e621a7d4f7130d0cde13782db844630e20bcc9c702f1088e1118e5a85b33cb479184a71e490a0630586190e4d09b679284bd1e51091e3ed8dbe848b157c3c5416d8062086c2af836a82830f6c309887480db01b402d41118b560e42042c67b119101b6143920680bb1bf4037960480b701b40a0805d1f96016c0018f1902da38f412c8f3d06f215da036c14104aa01747e5811100063c64309860b0c321b5c592806d25f21c1479e82591c7a16ac4d6406d803204447c7805d1f96050412a805b0dae2c947f386f906ce3b2c0018f1910be217430986191f7216fc2ca824500da2aec4b086bb298e1c1479e825900de38f402594eb1dde) (ReplayFast.packedGroup 6 0xc309860b1dfa017c04682a5041a217c42e8f170e1e1aec35e827480bf000c2c985950b2e3c5c1c28ecc807b0064003808d010a00c4152820d0006217c42e83d30c26216c1f086190d8a00f4370920b0d760d1c374870f0e4616fc4ce93a300be31ec69d8d370436090c01f8d2710623b2202fc019011a1b140038085054a217442f820d006200f437086bb24161c3c01a805f1a823d041908eb080bf07347ab403d803202343628007010a00d401882a5041a08bc001885f10ba0f4c309885b07c218641a4803d0dba1aec374870f0e4616fc4cd8da1193a36bc69c941f0ca6090c10e837b1ab2165420c833a807b000c1f083d3000e0d24152803d1e9e08e47e8403d8032001c04686c5010a00d401882a5041a184c1ed803d043a0814377948100aa26744cd89a32746507ca76821906f6017c7288ed100fe044c0fd405f8646392c7748e3500fe027a01ec00307c20f4c0038349054a34e201ac031054a0214046800700060f4c1f08f071e8e1b14132803d1efe52044ce93a310323ad490583491f6a098c9da8c7b006a09c4712403d80063c1c0038031054a021410683d307c21ce4370834904c634e2018c2a5010a08340468007000600f47838f471eca00c439c80a311ca26740b684271dba017c0528e2482db000c7838f4704ca1b14b088fb68147000c78380431e8e099436293732746086c05182628063000c78380431e8e0994362885d10b23dfc72194810632098c4ce93730062157c41280a38db60a4a01ec2a5010a0234003816d03461b1401e8f3f1eba09943779481133a266c4d193a3283e53b440c837b1c963abc76a8e1904e224ea01ec6c5007a3d0437780a304aa099c70a89cb1ea6074438e87c51e890746377899d13364dcca0f883506f63aac49d8ed081471bbc36287cf29020b9c70a899d13363aac111941f03a100f6362885d0c26216c30c8265298600f412287cf1f120aec02186c510ba21649b993a30062086c2af8319104a1b6c7c280a31ef9091636288591c3a38d47219481063226749b98245006100f613286c510ba184c42d8619007a0a0415dc99d2c2225fc7c54281a4320a04758403d84ca4864a6186c51c86520418c899d26e600c42af82812c1e00f2140c61307b6088c9d8403d90ba21647628e45104a00f436d8ebc8447044c02384d08347000c30e86130c16186477d8efd0d86000c77b861307b64ec44b981611c1905b61528085011a001c001816d1df6000c77b898f0b26083439c86bd014a383413481a1006e068c342899d13424dcc4c094210bc6150400441a380061eec5cc8f130dd61ef40d18f0f0db63c520b6c085041a1ce4152808d000e016c05282bb02da1eec5cc82231ee21f147b0422384ca1af402194c30446276448893a329da2674a0096110dd638c47ef88cd084e3b92111c7bb0d7a216414f82230db60b8c7ed84f30dd62aaa111c61d0c16216428b82231d463f3a111c7612b2505b61068739014a0aec13287150d0a26749b993a31b4e029410687390d7a000c30e860b10b21fa43f186e70a2e088c17d816d1c320a040d0880482db2164021816c85771af479f8e150086099c15d82c90fd21f8c7a78f451ea613ec375931e8593010c15d86bd10b236a45cc8f530dd6068c780931f1eaa267436d93a31e9e1d944ec42bb8f762e647a986eb0f7a068c7a786db1ea90a96046808505760a9438a8698857712ac25e8f7d054b02941b342818dc21b6c7b64179a7522062042c08d010a0d9c0468715000e000c042828d028309b464e40858c16187402d8085014e0bec0a08007011a05e414082a50c32184c9ca82ff0cf62c4a152c3d30c1601140e194b8850320cc682414180b6001c0468085014e05040bcc2ff05f60bd43f483d30c260f6c305950b009619ec1409329078e070c419920b02f2027a140c60b0c2619ec02583e707a60f6c0388281106617eca49950e850318741e9860b0386205c140426d80060a941368ef6854b000c132825f1de505e600186130c3201dc03885c102f20032149cfaf01463e4a042c08500b50a467d08f451db2171c759426d84ca096c78e41798c2618642e083db07c20e1c00183d3069255a4132817904da3ca47bf8edd030a0d549d5426d8956067c7c48f231dae24e41aa85cf1a5505e613184ab0439023602d81790fd60234144873c84c73d1c1918fb4843b3e241918f408367000c7aa8f1504ae3ce2046c17900b61fac003821d011a1cf207bce390006383470a83db07c238441c482572c05023607b8e251c2a1fac001885d07a60f6c42c83e104e606cc71a962d27920d1c380870324160e24ac0808c8367006470880031c1a385442f885d07a60f6c1f0880106460d240d98e390e02098c69c8aa50d761b5cad241b390520d5c1c48d3081ef000c7068e1507a60f8490381b304e60d2471a8e1101ee0c8c9cc86891c7108760bc805b0fd6001c9038255043a113c0d9843304da04247d0426d84da000c1f083d303660d244f5803506464ed44878d39277a1222136c00302120022131c3db07c2109c1c39398843b05e402d87eb010b184c305885910b60212109cf3f06463dca102c003040a3bdc78a83251d490816a1a8323064e3aaa0e6c0031e2e0c84764417980063c2c0038f4b039a38a41318035040a3cb4030821302f208747e38abf122e)))) (q (q (ReplayFast.packedGroup 6 0xf5e2f58680878f01a431b94f086cf0c2cb19412b8356216c218934c824b04940958a0c824b0d9c0928aa0838f19240e343c58ada213a1c8c75f15150dae0fc836a87172bd4552880715a90e1646393f2833f108c0cf435b841a082c7d4835a833f10049a6412b940604ac4fb419d870a064c0ce819f201d0e161c29059032240521c2c19b031e45b2092c12514710dee1b581df14ce0de63b08a5286d7292c3b08a288293005c01486370c7a05221b3c127025228ba1aecd8713fd0d6e6c38a72826b005c0129519026a03621a7ca29018a28d21a2c1a910b210349a6433b802e009406a931501b10cde3b683370b7618143089375079e16d219bc3cb07ae4dd430485b4832b0cdc81291b9032a456219bc337202606248b5433782fe05f482b40d78036004406b43258cbe122c413431f88461974a219351126a06ac42c84011a52231422282f5857a015a173c42d05610b7e03185e085b70ffc31e91b10592070a16cc66702834ca4a218140859f210441e805a85934d4413c89348583122c5d542bb8cb622fc21285e0856319744f680190bf50a963d987af00b50a5e15882c107d10a4e9da87f1121256e441c4291894e152c4b7954685031b0c030826129064faa13cc0ad009a006213ac0710705098e31d865d081a070c8d895e113da17ec056801880c71c1c9ba874700c509163a3870900b5090e80491ee847311ac0678518846718e433f422f909a367c423401980325302103c019040d08ae00c86aa8447006489d421d803223fa109c01918a107ee00c8fac83a30064af641cd803251b20d2c0190f61068e00c87a4830300647ad41798032548a0b6c0191cf5058600c94b282bf0064894415b803244ba0a5c0191085050600c8ad6825b0064b0b41118032577207bc0192b9d039e00c876e814b006440a40a380324e1a046c019052d020e00c881280c700640a5405b80321aea016c019005900f615f94a080632324098400b8dfa01bc7308e5f0455001e02d8007011a002c018803d04da1c54001861d07a6184c1ed885b07c2018c0418427184216bc1c4869f0e1214dc4be828d022209e41a3831f040a31e407b8c8518fe13044188fa28107018c1ed83e1070e238c041831f01463e8c2598f7681470c7c05183db07c20e1cadb80e709663d140528ed881cf56dc18f83db07c20e1c79f8ed5014b06145bb40a39e4a12cc790408380c60f6c1f0838711c6020c78e8f3b1e4a3b3c26083591c2201dc051408380c60f6c1f0838711c609b438a8083022201dc05195b72b523d5a051c00307c20f4c1a4861307b617ec1c380a307060812041c00307c20f4c1a483db070e238c30985fb010656dc051820500aa15f40a3801d07060a3464640a396d2079461b408380060f841e983491eae3bb409680031eae3c5c1918fe280c70f844e38715069e012c16c861307b61864a0b838700c6172400183e107a6271c38a834f2a0e0d242f9857d052208142538b6f1e82061476b406390ba216c0418063014d020e424884b0d3e226ca17406390b2216c46482ff293100f6018800b011a1c54003805b0006187442e83d30c260f6c30583e12b2221d49d88063051a00f4419946b0106021417f82f305f2028c1c495cd02b614c2051c00307c20f4c1a3861307b621d4070885310b2216c0518b9517262d6c5b58b0d16e62e3c5a483f908360c2c0d28797059d028e00183e107a60d1c42f885903e2300c5f28bef17fe2f5c10283990ec2581c7a74085a6762de40f88bf48107109c1c4897c80c7001c0468031028100f602292148063020c00383db07c200c403a827102c200f2018c00701460214041805b011a002c01880630c3a184c682866d00fe029412a89cf0a61029600180a51e823bfc7c48f8b1d6205e471740a586d6000ca40899d13364e8ca0f8dcd1c1a385440c8e0480c7000c1f083d3068e00c442e861307b6216440f831f0d7a1a7c03182551fb24ec2031c0030c3a184c305861901ce02947a28e211efa3d8475980630b19029605281091c3902960848e151c0a38641908e428147021404180070016000c1e9861307b621641f0815f01460d242bf8c49014a01ec43a40a5a71a5644ae685f28147016c003808d001602140518859299e00c41b580030c3a184c3058619014a039e77b8efb1dfa25cc70640a5814a087410980e71c2a099c0c040e786d60c8c4b98e34814b2dac0528f411c2a1b8c79f40a584ca066c70e8e431c31028e30983db0afa16a49e540858106016c003808d001600c438a89c707b60f8403a8271007a16ac1a7408380b6001c005803105be0b744e0405f8c5e25da01ac04b08e900c61f0898f0b5a0f6c3888c21071602dc47a885910b60bcc17a88ca801700c4003800310ba0f4c42c83e1046600640188007054a000c1f083d3069234e41028055010a0834005803500fe4caa01ac3db054a184c9d8400b8062001c152800307c20f4c1a48d39040a01540058035010900f688d838b049500d600d8255041a187430983db139e592c00c8023225221d2005c01900620a94042820d000e000c1e9861307b60f8430c800b0e72263c04186e1069200d42e18d39040a0154089802d2b2203ac43a403580160a94073400b810a00d401e86190c3a000c309860b1dfa017c15280a31052002a051c019010a00d401e86190c3a) (q (ReplayFast.packedGroup 6 0x16e00b805a805b005c016406b80d655ea107c0170e8e1c1c2978630841b18142fd420b8c8a54ea087c03f021d06d620d90e8836715e42f941498c6e17ca09ad1f7026a491412c9098826b099c12d904e825713643404125851e0b4a012c3d90c2a16ea00fc6370bda19e200bc1350d4e083435c8025003e084417f82fd024a227c221844108761fa400b81a9269a182c30e80071e923b1c6198825071606cc5404017803e04943f4821108761104463844305fa0bfc1068017004a0354b1881ab269a182c30e851d069e394472684f904ae2a02092c12514c6079450c41258422007c17f81351a8e04940fc81ff13ee108c1ff8a1f13fe288c4518576824b007c10882fd152a0494ab78adc824b084400f8d47024a293c0f88a22824b007c10882fd002e009406a813505ee04ac0928a9c8257108c0d5934d0c16431c56e412585fe10f41fd8a4503e203040928a03051e106c42b820b036a432c10a8a80824b188c31a90c715c5013e314951312f1007e575801f026a2bd2014c8790c41007e2088ab3026a1ad43538017004a007c22083fb07fe0ff406a87870052013c0928131115a15241b592fa824b1a9c35c93f3103e55941a78637029204941c590c0809f0ff400b802507fe035422886a70d6a1e1c095804f026104ae9f9834f06b64462027c6b50d5e1ee4353878706d64c4c0fc840e805351fc00f83ff0afd007e09a86b50d5e1a9c095844b00520d741bc820f269a1ee4003804f0f0e0c0c00f8a5714d256f4529401f8c3a184c3058017265217ec00f94a11e3e0d3c73387610721007e1068017003e082c012825101aa0ceca068531206a132c264828d076a4f02027c12b08960de49a680070d6a1abc1ae820f0f720a7c17c826d150e29c43cb804f1f9e0afc73481071f39013e289849b0c3a184c3af88091ee214c47ce8dd1009d09b61ae844b06f24d34309812b0052083c17c837b000e187430586b50d5e1ee409a820d089e09b42b184ff08261d7c3e0851515a21e5c54d45158c3a184c30585310a2e37447cb44ff8d6a1a9c106820b0f0a0afc28c85311ba2132c6c3444f888615da1bdca5714d229442b3844309fd0de601481ab14c50d7601481350d6a1a9c177878706ba06ac1bc809a86bb04d435386b505de1e1c014844b025608349a6835d06f6104c3b0947f14a5104e28a8f3104ae3d3a1bdc2f328fe29421aec1350d4e1ad4177878705e6110c27f8fd70ec229b2014c02903da079450840298826112c095802886b71d8454a4029826a1a9c35a82ef0f0e0bcc0e4820d041607941bd934d0c16001c01482e5280e30e41b284cd099e110c1ae40298c3a184c30586a7002e00a435c940706ca208429984cd088630cc40e84cf06b6051c102437b83520dec04d44138392112c09586b50d5e1a9c35c8413089e038c0f685810b0622fc74e820e8b071ad435787b901c6077c0f28583269a06a42078e948b073a5c3cb8a228b03038c35c86a70d6a0724357841314be083c9a687b915ce1e5c74b444f83ca2802225c12b0876113c20f8425084610842c0813103da15245348a57089610e417c83788b031ae435386b508461abc2108413084a113c21d812b026a160417c87870b0629a452b8a530f2e1d849894583802e00942c18a890ec2454c07c93f301b244622c1c0e322aa454c3cb87611531160635c86a70d6a108c35784210826109420f844f087616042c1844b841a2964528844b14ad160e54e80e30f2e45522c0c20d155a29a454f8a8701c608c48a0412b91422bec107812b035215fe53181df148913fe35786a7041a3cf427f825b0e6e3f2a2bbc20d002e06ac9a686131e7a13fc2fd8259242638f22b3c6b50d5e0834105887f0f721e5c2b1934d1ea23ccc12b8f108ac7144c7a982571e69158632284788a8b54bc12685ee811721b404541338d3e11da087c10f026514862a9894e8a3f1d9448f41e7881a35ea0f0c015002205d20eec5010d96086448693fe839707840ee8bbd039630720eec1dd03ce2f2a14bc003052d08e6323823886630104198437189660dc21b1c39906c508a64538228866f22d419b4345808e484a131c34504c50a9e20f82a688bb18dc22e451580063c3a289c0031e2513fe0018f1889f3000c7244209915a08220dac3f5036913d60d591f089c32d049b741798cbe05e2110cebf044108ae202822a861f0f7c18744d185ba4a22262c3f71cfd0cb6001832c82c310ac0b044898cc20b7e200842505bd0c5618a868a890f15442f482c085bf22e416f80dc84231044559420f841e084442d842507d1118e42c964488a3228457d444f8d6a1abc212946888971e5c118924a833f1d54467955c826b067c559813504022b721f5c39506160faa0cfc135004a067c22596311186489c20086490ed23d22225c135033e112c1a2844f03da07fc4fd444f887604c2225c19f026a28f40cf962e8873194473544378bd639ba09ac135082307f450c43ef8bd6501a09ac135118a2aca09ac13515650d061a083b8826b104420683450c761ad435780252996067c21084251c4604d4b1a87b91c1e2bb21a7c3ef069d10b62b68878882b194c7354411948a07dc0ef8ab314c6067e0d58859033d04d64608134881f28b45208797149d0fc62d0848087df03040618a8a87cf22ec44043e58cb61eaa1f1c8292975) (ReplayFast.packedGroup 6 0x13d2203c07122710cc63668330866f195c27b40f7893a2232052c8b5066e101c2ae80a50c0e14a43ba80f705923dd22aec407014a1572170c2e117211e7608885fa8277101409d81be8e8b33ec3af8cfc838f3c3402281c68c83197c3209508848b4fd4122428189760a022dfc7030b7d0dce4f1874484d7107c3d340b5816a197c72d826b06e617223a2c887295a1d123c7c8970b1d1e1e5dc88a717611e0e5db88a317711dce84691e102fa46523b7c46b09bd1dae63288a718d51da60fc8b088ecf108c3a0475d976222b45db468b883e1a2a3adc323265d190642c864124911d660c491d68e8f155c286473f8d461cfa3a2c887260e076a2c4c5510b121d1404f45898096011c2c4474580e601dca9247418cbe17ec0b2815a8b8b17142ab948a8e73002439c826504ae48e239cd26904b64892394c69f13091c9e0d689128e47035c9ef424b8c52189c5cf40b5816e278ca97824b049a02d2390cb6711462d922eccb5d0bb22d6a38fc64d1dce051a38ec61d281a001a38cc4c3096e4192389c713116622c46f547139b1e22b46c8470f9b26229c6c746f99aa6354422b8d4e8de71b440af46f18c0e3a42375c6eb11251bbe0b6849302b9088623986e10441047e088811e8873152421c46ab8d5631a22e0c5ad0b811bae2d895588dcb012c5bf46e38a464f82368c1ad2ba50a962748531132a0a92365c60704a11b1e20481c28d8b0a3418343a3a5e24bbc8c6929d0ad21b343f882da87230e8c1c88d548d571aac62d43a387222ddc1d18d308d7f34d46c888071b011aee3c1877300b50cce00183328d7350cc1b8880f25191ade06480cd0221071e02381c68d6b1e6c2e446a581921a92359cdc70d5f36b422b8dd88d5b027ca0b807103a90d8611883608d57201c61d458798d222b46324367852a5274a42858d03fe161c44f82fd06ce1ff4353c6a7176a22b45dd46a79146229c5d9458783fe5214a4e858d176e5214a4e931d0cc615fc2c68be9084617ec0b284912b9a161c0ff857f02b60334a28812116de18445bb830b2a620be41cb4611900e2e8a1cbc39716850d9e2c3849082d30e641b3408d8b0a50fc0e6815b02d2044404686108b0f16142c34645808e34ba2b9c023022a4fda224cd071bb5084633393a70421094eac595508017010c368800a83cf007424141a389d250140d140e98ef2079c405840d0352191442c825109d2199caa894050ae61b840b6844901d2094a352c0cd00591a763fd811b09011a6635188e888df216c334852108dd06f60de89628d2f032c9b64695914615043af84388d27181478f4691814e361a301c603174d1a3e23495508d1721749e842b18c7a0ac2301c1fd0c05106e20d869c8d13106c4c9464b88120d72301cba70c06192a343c69302e11a162b6894e8cdb381ca9b93928a131d7c284464b83e2303a321c0910a7a404a1e1c79707831d7c2a188550fa60f0c1e0932c898b0a3c26246038c06079462e4635885618c645d88368c571b4c2b14623a7f61ffc4f046038c0609646c140e9a85a03a2308c4f12739180e3018dda845f3c14117460383fe2e9a2fed455030117d64038d948bdf278c125807f2671031e0639039054d0d7631e91b103860134214835d015a27b22f1d59f04f24d722e7c6490ed5170675685a98a5a1fe224cc6410106126219bc7a3066d11be2378471054a160c9e1458b816200b2233c4230cc6162c24841db8cc604440ed43258aa20c94274846704f221122cdc40d0b5229742cd81c68197032c067802c80c7223c03145b58daa1b4c0f3444b9112222c4148791089506d614781b487c70f8c444435b81d60d6a2d4c055241654dc0f340a389e2028a2cdce8903cd1636331849108464d74acf858b84f217ea169c64905a5161ea1f815a8b0b15640b2813724350b4e33282d28837106c50d4583929e15540ad45818146239a2bfc3ff08460502106c423041a4cf220dc1ff08362b7a2bbc6372ac9159e31d88c50cf9158ea0887348a5f26bc2968ede8a3304449084515aa56525a289c89f000e1882158c4090d3603240e180cd0561140e31d88c10cf913fe23a8473002240ca27cc6e1093113d60258f0c899318ec46544898c7a102434d82790385106e20d81fd1435106e55a841b03e2286a20dc41b14ca096452344518cba113e31e867e8897122cabf940c883b18f41f7441b83ca286a209c3fb289d0e861d0823c8823105cab8440f8ee2016a1cac7d5137210721c8c39107320e7469a439196de0e545c1438b80fa26221bdc63b08f10de66a18dd3100e37921b5c257157d0d7632e81d10bf50d6e33384e90c8e056c1a783db07a617ec00c81c2869f06a428186208677103479542e78cb2057216fc7472c350b6e19382d9a41a086a00bc01705b10b4e00b82de859f005c2444279802e09e2122c01704890a9600b82a48593005c1674063802e018a158c01705cd09b600b82b084cf005c1644141802e050212cc01705b5006600b8018840f005c1034033802e00ca115c0170455087600b821c83f7005c0fd41d1802e07420e6c0170399069600b81a48347005c0d14181802e06020bcc01702f105b600b816c8423005c27a4161802e05820afc01702bd056e00b815a8297005c0a54111802e044207bc01701ed039e00b80e6814b005c05240a3802e028a041c0170105))) (q (ReplayFast.packedGroup 6 0x1fc5ce813904b2050417e80a5126a038421188c729be551409e8bb682832e740528139028251fc0e68281176105069a881411771073632b83ea82830aec45f85b10d0104e6a4a951b292a2e74052889b0e2618f405283ef0272195c2274139ab2214f4a6580b9113e23145db8bb117460fe422b851f05de2d42085c7970729029608588c713662e7408580a52a36050409c413d85ee04f20a0d47f05fa24d40708423118e04f65b18b510282131414783fb136a248c2228b4312560ec42088b768273042ca8d9494814b0294085cb9d1762042cac281cd02722edc450949501f21ef209cd585021607345db8259165e532c6b294f5027a0ffc09c8b6f0cb222843af863301720fcc746814313ca1e44480850907f2139c0af8536839b15dc5dc410b9762561418784790216073414082ef05c6036c38785df22310a060e683f8821756141878479218e1834a4a8423126a51fc0708bb70ebe2ee45d18b1716c6150c061850b05761e443d9810b05462dbc1fd8991045e0c0c15782ad220d042e2a18903120a24ac477890111c20b44085850705021f4223ccbb1113e1764a4a947f07f10c3e31e90c71762561431e94cb29ea096432c830f2b0e227c5dc82ef07f32edc07c8b62861f01341ff81a905c63c7c7a496151d422cf405780b1028e0c3c1fc85df17610fe621d83e91dc61a3474943ed918a55ba1f5c63b118a19fa1a0c48b164e0fba16ac3f907ee2c1a0e6c8a1176d05065a88b17174618b45b7407f970601fc5d68b9d08f20b541f68861039a1e7432e83e71aca0d045dc83eb16a20504158842916c62ddc1c8942312964c8444d878085ab07343ce82d52a8a1f0216ac65d176e23043be8502839b11e405288610f3a0f9c1a08bb91746073430195cd16ee0fac5a882b116c60b540468b6e87d707143de41cd974618f4329854d07d61a6c20480cd05620d740e18b6316ee0b544188aa316de27c4a03813711be172c2cf81cc87d71ee43de43418eda2eda052d545176d01fe5ce8b83175a02943e68bb129121c845dc854303ee2c5c31e82b10d3610240e18b6301720324066835d024203e43cb85f916ee2edc3aa852706f6180c40083410f6a27bc4f9893111c20fac3ea8b6f0e2a08ac09b88bd039a4df403f86c48a4f573432e863d0d36023435b80cd07220ee490885fb039a0f6c1a785270a8649b23e6cbad014a52244d79559091251ba3e0c1f71631029605294888f7f51fc5ac40a5814a1ef6a3f8b628f5f51fc5b245f98a8617e23cec1eb165d0296163830480af029402b45ff8cc61e7207cc6330ebe0f0c07c85fe8f3f0e2c29b47819546180a1cdc39b16ed1dee3808ef90e751dd60a58a908edb22945dc45f99cd617e42ff47698bd646a223cc1f7162d0b169fc82c48817102c3c086d508f11d7694e92e30972420a1d0c3a117051c865c188a917711c4eac38bb88e1f03140618b068bb322fc5dc41418812050214ec5d905390b6e36782da8c93054c0a88c3c8b9f108c29f44199546054c20c43359186173c19a444b8896306a1b0c30b06c10cd6206864903522164211921f066a204419d8f4926ba0eec99c80af2bcd1a9e1d8911c8bb30ba42ec464199e2375a02bc6690862510caac89af0356216c200833f13d20ba402b4361882e0d822ecd3831d591576383822e862752a418981468a7f216432495e10422567a1b0c39f06c1106641888fc87c7206c6aa402b80560e96a3f8294862f07b459742cf8e261e7a11ecc2d0eca319a114c89f168e19ac38791e9116637b20f4c23d074a242a015c1e9005603760ff8b628057527401594852a2e0b3c1b381ff0eba1ef2052c4250cc217ec0b284910356216c20088b913d203742f082e9107a21041f482a9062e0294181402b805607a60ff8b9c81a707b40ff8b28805700ac06981ff16cd034e01581e9293a19441b38541024a198cae6849103fe2d845ab8b45114e10640fc8b0907fe16342bf8f1f16ca181c069893f13ba172c2ec932107c504960f681ff164100ae0f4949d0a7e07fc015858d09221a9c070812517760d9c3d741258b1a0d9c2ae822913e624b409283c316a515765d981c5169d00ae0ff8bb903fe07a43c3865103fe07a41b38641005619ac62f453f83fe14fc0f481ff0f0e19441b3860f005607e458a453f83f22c6a015c53f0055112e4538c1283d352742ae844b16c61da42c681e91869112e2ae949d06ce1da40ff8b650e422d9c5a295550ca207b42a089dd164224fc99086632b9a15fc2e585d916ae1064225476983fe1da2320c1ed163d1576a4e87bf0aba1634a42460f83f22c1a2aed49d0f7e230c33593f106ce590c19d877b0c92557462c935d01621dd43b688590cbe1904a0286210aba05b4249860e8f7f0d9c0ff87830f7b2edc3dcc1c516a11ec60f68b308f5f07145aa47ab83f22c623d3c76318291e963b28dee8f3f37b44568df08e27229c4518dea8d9b03140618bdc8bd30ba498b8ec2859f192416745df8ebe1d8c5a945db8ebe1d8c61745d98bb2177c2ed8d0a8ba34fd48d245c1818603145e942e198c60b82192c5e906490f0e45083c28a1318cc2844245aa7a0912294c5af0b810d0e0d4942a86670d0c199446f835611ba1cbc399072d0e8621983a08827107c209452190ba1482010c5d1004110e6453843889ef1c4c75b44f58996) (q (ReplayFast.packedGroup 6 0x7b617e8031802e00c20dec1bd03da22bc4528dec83db363c4508d92837b37ac6f888a91b21067e00b8cbc8263005c6b4412591a2009207ac01718c103a617f88c880af005c68d404f8fee1202015c8c1101500960988017840207e4a4283a5293600940ff801703ea0c5a00bc057062e1124211802b0c060ffc02780171745015e0f686b4804b03d402b8025183203d402b802503da07fc092866b1626489c17b840111862c3c0f786b505fa036c307870f05fe2ea4ab98694804b00940ff8bb6804b07b40ff821303fe03a4015802516f503a60748bc4804b180c5e281ff0ca2009409286270a8214fc21482eb13ea24cc273867280af07fc07a819f0f5607fc02b87b117661ebc0ff87b107a2108c1ff81f50c0607fc3d881250496142400b829a833f52140cf85cf0529067e07a8bfb03fe2f143df81ff17020094335819f087103d607a81ed03fe00940de421f89d2528a104c1a90f5a08220dec1bd1665082632f8fd501e208220f1d5510bbe11c40f1420982ba191c274871d0da2124c31080cb0aae08220f1c00705b506f601281bd084614fc5dd41bd804a2e1a07ac0251835034e0d780f4809f193c092804e80af07fc5c24025a93a0e940de805701a622e421280250802545c42d862d0d1a388c62c955d2b3e4d7418182b31bc258aa0dec0d31172109401284010632087c06982d303c60c6406988b9084a009420081bd043f0cfc449870713d255644d7826106ee0aa41b393a108c60af492841bd836206f2069c1ff01a5078e0f68bc681a70c5c02b866901a6545c09283670c06193ca3a931d0afe11e41258d070d8a19cc4c689df17623a345db41bd83c63f32069d517024a034c334805728ea0f442bf86030bfa341c3278bb707e6184443389e7126619cc0fa847881a7545c9f7944b024a1ec40f68b1f165a06f40e280b926da034a092c2cf03da087c09283350452015a167c71903fe159410fc1ed0b0e0b3c10f831d113e1dac27c844a8b0f0b3c10f85f90c590b3e18e82cf063a07b42c385f9824a227c2fc421f863a049410f889f03da049461d85f9ac1a015a18ec31d05ee07ba18ec1ed024a30ec17b8056824b0c7409281ff0f0d112e0fc844a863b049418e9485024a07b40ff87830427084c59744f797aa336a18ec1ff0ac9068e18e81a2834f173460741258e32227c33585f909ee04940d381f90e41049638c85f902491c8660988b317f517e638c885b0632227c212872103561ff444980bd0e0e55644d782a90bf210044f4826107d20af41b393d324a117e60fc85f88e431c8433582d328cd1c8638c81ed0b0d1c66a8b889f11022f120e0c929044a07022b2c5651705121e2438d928de71814a3546c583fe2e5c0278b9e8d6b07bc02b8b228b87223c2e142a3a7f60a8a0edc3fb03b51066329841881f3228407c44878b260f8a16dc66705b511e623c807e87a30ffc243428196da0a02170c2e126210c961ff8324804b0f44012424b849601fa06ec0dd19fd07be18c81ee8b07197c35a42a58cca0a922b9c1ad0ae50b6e0d5858285b31b3c16c403f807e0b6a34ac21521a910462e58410827f04fc626468d83da07e45e046338ec2372a2cbd1df25d2165c96345cd8c66306a027c5cd009d139e5af84e716f918ce4188bf28c5b109445c881127e118a63a28cec8c4b4ddc7b746159b9e1cea2fec6290c4a2e922fccc13115a30622efc4e91d8d176632f84e90de5175697591e10b2e4b222e9c4a92595074e9fe81d30bf652e4300459fa61e4b642ce91e68aef199c41342eb85d62e1a2b2c8ab177115268eb859d257914e68f0927302fe4652293c72b0e62016a28fc1fb037d142632785490aca4c6a1fac3f5124905660ac8b3884d70fec135450790b6199429c45038f5214d219acc651166312a104c0e704a107be02b8294837b0a3c0de8208815b02b40164125824a31940f78d8e824b22cc0f68c4a81bb049402bc05701b9088e06180c119a5087e6a688a71a91084e913833480af015c0ff8b6e83eb199c1ff872506b655f202bc1f5293a015c0ff9475135e03ac21886692886216ca1f81fb04260ab4a28405783ea527402b9485135e03ac218866928860fec42d84872c8e07ec10f83b10445139e2ea8b8283eb07d410084e7113e52740ff8783162e13e6211881089cf07fca4e84e70b9e2c5a273c4e72935087e21183fb0cce55f42fd944301d607eca28821f223a4872273c1ff17722c5c2738bb7173a1a540e28bb105fa2d42273c4230bf9121e01583258c8e4cf4233946a85d72a8c5b8429d85d6001c192848683eb06c40fa9474844719a421894432ab2078411189af080a3594615829d16e911e62a48541173511262a08b9c853b216c0d58369053a0fa2130c1ab10b610c405e8893135e0984aac439588220e521bec07b0a6909a682e818f22e10986174837c84bb098412e825f04d2413a12ed24504ba4262208c4110e321d72208c4b1097a12fc8344261a4f64174130922a87f3420c76984ab20e50e562e99080861f015423b42d1810205c2162d0b10f1d05060a08dda80c7412c0c79166804b183430a806300490a8e75f82c485033f1422441db87620c346e787372c521c04153414b9a3e35b41188cc08283175c6d1413d89f2554209cc7710efe052a052c4f103b5018e03185e08147028c2bc407f975a) (ReplayFast.packedGroup 6 0x1d8443082f903b21e446df951d013634540f1c6591042525c27493cf2ace001c1e241d985e60bfc44f844102d2218417c81ed03f64d4449a801903b2196431b882105ce449c0cf81e283f718dc100864d03f6081e78f869700fa0b9a100c6590c6e383c0fd94cb1e9202c429b41fb986a07d60ef8be283db226c0b441c19862077c5f0416982d20bcc17c8163113e11040f6807f07ee070406d8fdd0c7a3d240588d150cb254743c885368383532c0e041ed8032076603f81f117c5074635885e50d1507060f881e5177d067e34f95f682d322fc21d889f10c2058c17c82f302d2067c75d824705ce383c03e80d2833f218431c84e9292e196422088bf088610ec17c82ff05e604741f0885d10be000c293819f05ce131c28b939311da21cc1a48267040a34020cfc0031b7e4fd45cc9551285e0a3208ec63907de13a432c8621033e36fca9e8251090219bc08e83e8833f13a4a4b863905ce383c03e84c70a2e4e4c34c8879292505a627494970cb218e41fb8761000e343c68c85470c5e4c943c882e71c1e01f4069862127c233d49a2864c81a706ac06941678c7255420b1c2ff05e634820a6c0c117c5052e8ec926902fe463209dcc6518d21d7c62a41318c5204c43b1863282631e946e2411997b21d8460540e98bb630a43b08c5681bb08f462940b597b61e9c603408d82a2054c620406387c2000c1a3403187320c2c403886a8033108c00c866328860ffc018806305f250f2031c01904b200c403184230cc617ec35b95cd05f2110c3a58587033d018e17e8024806300c400c849101c2163419295cd04b2018c012951705ee0bfc16d8509057a0b4c167814b082e0a3c16684c480c7006419280310b1a096444f806301d2545c2e182e300320c9403f86630afe108ca2184910b1a09640758741016a023423381fb01b903a616d82bd038a0b4a06ec3790f160802046c44303a1018e00c849104b203cc02b40318032124401880b50ecd00c60188019064a01fc3318423288612442c695cd04b20ffc03180e9088a227c04681190b860b8c0e880eb03f603cc2a5853f02d2037208cc2f70fd61fa417f83170a9615942f783670eca0972074c443004a0bdc02b408d8032198c2bf825928fe139a031c03100320c9403f86630afe1634ae6825905de0bf429f854b09ce009444f8169011a0372018c87f0032163412c81ed0032108c2488741016a018c12c858d0822038419283d107860e9407484670cc615fc1ca95cd087203ac163807f0bf60bfc01881d906b611e4047823102524032074c2590032198c2bf83950b1a1044ae68439084617ec0a6832500fe0ffc0df813b024211e41cc830b07e6201c194892f11f60bfc1b0835a816b011c022945080c7006443f8259006202d414783ff064a124421180eb058e198c2fd857f0b1a110c08c80e900c5041e7fc81072109046612a81d906062ac4082c7eb1b0d02d600c95cd04b2009490f82ff0775018e18f834f066a17d41be403187fe006419284911e3e182430384230e8203ac163887f00fe198c2bf94432b9a09640fd813b227a53a40188025243e26d405a81050bee0b84031819f046204c2082c48b09be1f84a0640318032124407584230cc6510c0fd832500fe17ec2c68259088606742d780310fc62c9a059c33d0381006605996571682046408283ff03ea199c2708019037d0466059842307fe04640f080cd0de617ea08cc0b32cae2d041ff8119022600641b586f282330464a2841058166108c1ff81e10e4a4ce434985fa8167108c1bf816302ce26640b181670d2e01fc12c85e3040e02cca2886a529d204120e8c2690336064480c41058be20a040ce83b106f21e2c849818f233102ce0b382070bc6058c34b807f04b20ffc13c946b0c1604140e880b303f504161d883b50be20a041bc878b0b22424c888810525cd074614085f129520de43c5804703a10836851819b25050746849819b24f10066211957d003217ea08cc0c9084603342ff933d041a18140e8944302ea0ab421183ff0352135cabe85fb023200641f4860b2679135e21183ff0c0a184c393933c86d7108ca2a86a4816702cc58843579892539a149c4d7009656820a0c3570fe20a4c41c800113aa0cbc1b54017802e05020a5c017029501fe00b807e86f3005c1bc4291802e0a422e1c0171b75161e00b93888aef005c5a64565802e333a2a5c0171a39150600b8dbc8a7f005c6814509802e35b227cc0171741139e00b8d1688f3005c66a4471802e3512225c017175d112600b8bac8873005c66c4411802e33da1e8c01719cd0e9600b8cf2872b005c677437d802e32021b3c01718ed0d6e00b8c72869f005c65f433f802e301219ac017195d0c7e00b8ca4863b005c2a54317802e344a175c0171bbd0b6e00b8dc085a7005c6f442cf802e347a15ec01719f107360e6831e856717b49fc41498cb61a040a4867e83ff17ac0ff42a9a4ae415493740cf88a2227c44e865d0c7a06a427482a9000e17cc34285792722070c06782db29690aa6274863d04720d6c90894b50aee020459e81c285370d3c8fa83cb0e4a056a14ac4892ab1098642e885f00b5092e00b8c10845314949f042138c7a39da100d1150206428a0ffc6572a8101b60368c2683f30e5420881f90eba12d495441f989822fe205bc0b706fa4e320f7c6610b85))))) (q (q (q (ReplayFast.packedGroup 6 0x42ca1a7c33703d20efc053834e863b01cc9be8a0f02e106760ce807e83430c740d0875887e31c44382802683f307e42728336809f1e6c114856f009d049e6ea812718250f8e2d78026873715542c7431da102063481243098c760532148c6dd285d000618e829112e2000418440978f16025c19f917284d31ddc07382612b1909663a380e681ff03fc134839b170503fe12c8b4281f703fc07d8fee869f0d3c82a90530952493204ac095066d0b3e27182cf066d0f463f8803e802f005c224426784ce438427d90e4804f137c0138336879f115c19b429b8ada1bc2044c4e90cb21edc04482e70a6e03c44cb420b88a2227c003829a834754643bc8ebb1182082c31d865903450cde1e883cf1aed0a6e44e86590c7a06a419b84e90536033a1e8d591003230040f88b90866f13a419b80ce879f07f45c843cd8d9a2f9a1e2c47728be11d21d3c023080a0604750851e874b0fec35343998c7a27840e193df00e252d21cac1f118310dfe69c853d1a790df61be837f0d5607945b7437d86fa2dba1bfcb6f003207c45f643799a9237ac4038dd48617523c03f42dbaab201e44d7414d88920534a4742d380ce4ccc05240c58d9a03141e842cf859e0b6c169830b20e90dce6f695031add0cfe19f8cc8829f053c3248d5c86db31ac4508c6886cf060c80c4341828a15e4a7041578d46055a155c2ab08f108566a48c23042a30b219fccb3100e320a19ec07f27e61122155c4710ec23522154c63909d20db20e7c2e30b8649aa062c0c501820cfa041c08304c506f642c81bc814b1bdca7e40558a6a029421183cb00ae01541738b2703860d8208fc18f0306457a042d01b02f640c202ac057014a0f2c08f804d236201540238341039e10a421884230cc614c430b85c90e7e02120b5c7972211047e05283d5055205ac08f42a980ae198c29d84f10a3105ae05284290862108c02b82e700fe198c07781cf02b60d042ac809f175617242f393d90e7e05ac2c2874f07720e44155802705524d54aa2837c855707f46bb416b8cc602940e7815b0ab21724218842900ae2eac39f80ef06820b9c9ec809f084602160b5954526aa009c042416b86e2232c04287eb004d02960b5874102d6198c052853a823f03ac08f815a85471b3427b80c117ed05ae151802f02d6015c173807f0cc651fcae689ed0bf60d041bc8b27218e0aac19e88c706c2101424486230f160ee41c8835b06fa498418092570fd61fa412a927d01ee4a0a1adc78b06fa49ba19ec44111950aaea3f83cf079a06ac0e684632a8a0c12151c89b00ad098e22e80552451088631b924882d752dc0b5826300ae0b9c03f86630a6a2c9c298931701d603cc1198ec306fe0d041cc889b05460d6c053837306ce0aac01393d927ca088419e80970c860e72155c2ab067a32721b3c44307790d6e02b8263296e198c98b853501e63b0c17380eb06fe01fc17c947085470b9c29a80eb06fe03cc761807f055a481c144828705f20d6c3a5426380ae0b9c33189ed0bf60d04075837f06ce098c44d8b27218e0a8c03f82f9240e029c01381f11801098e593805705ce27b433185fb01d60dfc1b38263072a110c1ccd0c700ad0e5602b82e713da198c2fd80eb06fe111444f88c728fe0c0c002805706820b9c03f839507320e760f88c0887330b8c06d807f068e0e721cac2e301b60e541cc8543073b1b340f891070f4e2f721ccc1f117f90e566e18da9038a33821bfc63d09123d221bec1fd0d7d050637d814086f3015c75685b127090d9e1b3805686e32c9c863436b924219f2131c05704c607341b3c2e706c351c403f435b86b60e740fb8bf286b707c45fd434fa49e49742519056868f14f42a38dc2867b095434842c990b6185c27782c90b050cd63bb86ef01cd015e34181c900ae07c422443298efe103a192c8af1b8d0c7e8f3909f02fa468a0c5d1b920ae062c93343178e9a1472185c2db094e423a170c34b0a890b7e0048d892caa412216dc2cf05a612f4252907685a7130425f85d2837b216c0de8006859f0fe476984c3095a4afa166c60724450b1e1df81e908990af644d83ef2b410ace269873c84a718ec205402784a61ae41b88026851f125424785f2850316b4263965084b309646484269874e0e7c6aa4267a4aa49ac27e90ea84bb0acc054414f8c92053c6274259874e0e7464642538d72094c25a849d20ed094e83484a9252108f630489a484671824867423183be304a100c4052362084c4d782792ab107ee1f184871b0907d634084c90cf507b6221905a83b3195c4638232838311240a6c1f103ca015e07a801904950016179805705e600140a681cd186905360a682f31a4500160a682f31a4623149f9800482d313a432c8168800b34a400286db05f20bfc179878903ea19642b384ef0d6218ec69488c5080221640d494cb1e3e1df43108ea107e20b7a0b4c9b1048a14da0b1c63904a6381a0a6c2f305f233440b182f3038222840a695871a49053617982ff05f2058c0b481c11142525432c876110c2095449a80190846510c9f982e301b6349428594af0a5a1f1c0a690df2202441c2a38a8e838305a40b1876110c20be417f82f3038200649f982e301b644642e080c117c107060b4956f02d2058c17c82ff05e64fcc3b0886105c6036c88c85c1038105a617982ff02c6227c45f816907ee) (q (ReplayFast.packedGroup 6 0x10f465b40b5816a2f743b18118862b0c540c7817b20550c561b3915c861f12ac2f042d5898e4f641e28482854f4b949608c2123b5099e98283a725d5099613292b125d6124484b426584ca4a9c245907084cb062c19b908c848f0ec41fd830d1b9e027439e935504e60a9a102ccc919962294648419f861e35f20b4d269249e105c92e41618ad6180a09ed08d085e4b2202bc43100ae2ec4318844880af01fc3dd80570172049403f87bb00ae13a4334843110b606ac31c82a9062a510c4d7934502b604f42f9852f0536148423782a50c564f7c013405780ae18e4274885b03561454aac40b9889201fc05c93f281a701f41e640b9918e02e49a88b2f03be017c58b40b98892017c03f86390cb2501c1f580d3017251fc1328e072726265434c819f085a0984797850c8173034c03f86392aca2ee49f9889f0cb20faca03805f1762180c3298161126a058c3aa8247033e0b9c89384c7272602e40b48b1916a60fd45b241698ca60b545b1892516a1058631c82651c0e099c0b482e70c9a0b42069c65900fe0fac17786392aca501c0b080d30be608142ba8f4d00f2209a102d3f3113e18e4a0386590d0a078c15f939281a718e4a0384c900f2034c154811b027a056c0b841618cb201fc1f582ef07fa18e4ab293f3113e501c02f885d10be001c41084c900f20be422181610d761a3c02d416180060f6c1f0807f0d3e123462482e7069225ac4e69133028a0e2410285b91b0e2cda09ec6590c72208423584812726554435186b101a104e645b8639152204e409e81608993196431c882702d2131caa844c5a8a220fc0a34097828a025a261c5970a9216642ca91ce89830c848c844bf82be0aa4173855b034912ee8818ff3080a441225cc077136112de87991050942440a25ad2a5258e10bc84544b3a0f6103c84444b18eea1e8c1a5443d991a20c466541a783f607dc0d343e99c1e12bc70542cb8e86019c37b82cb27890e1632b93b6862b525c03f42ff830601fa17ec5ad277d0bd60ab862485d3426c977845725a9099e6df825084cb111c87786868383002400681090202400204ec1c1070a02720e9c4eb0ae504ae0e9946681ef01fc0f8824a813b027402b812a813b12cc17f809d00fe07c45e8409d8256231c1b284b105fa12cc06d86cd013a108c32e944326a224d40d582f705fe12dc7f9849f07ae03dc7f58d611fe212fc27d8fef020e10f417a40f7918e04ac25882fd0966036c366809d096e3fcc24f83d70d020d9446b84230cba510c9a8893505ee0bfc07b84bb0e96134c25f40f7884606ac21e93e706d23fb41f4825b05d23b0c7fb8b270d424e3a04ed35105fe0d14211865d2886073446388d70d02181c31b85ab00fe029c32a809d07ae1364267802f03c20dc413587dd0f161b9c0b6831506ee099c0c890b5217642f485b90bf2172099407b412b89720bf425884b30d9a036c17b82ff096e04ac6b084b51fe23fcc08084fb1fd2041c7738906897f3fc47f984fb1ff21f9c7fb802704be396c7f644b5825612d426082ff118e195403b84c2825712dc09582fd096212cc36680db1fd612fc260c2f705fe4ee225fc12b05fa12cc06d9160825704ac25cc4b305fe01fc0f881e5177904ae17e84b109661b3406d82ff096e12e425882ff05ee0bf425980db0d9a12d446384b7025612fc26093b9098a133c34044c5918e130e11e9440898319647fb825b1fda08f472d86f4897f231c17b82ff097a3fdc12d8fed1cb60dc225ed3b90a6a133c478412b896e231c17e84b109661b3406d82ff0fce12e40958ff31ff213ec7f884d30d0112ee7f782651fed12e6053849f1fe512de047807e896b12cc4a1807e896701fca8d801903ca03d2258c541096207c403f44b1aa3630221d9cd9f07663e02257c6d7234912b60a18d80846304fc118813f094a077c5e8413f827e3092255c55d0b7512a635f81eb0d55129e95a818b2605126e24d9420866f12e419b44a58e360cda251c4bb066d128625b83368127024c19b449f8a7a0cda24ec547066d124625a8336891f12cc19b445988b20cda245c4bf066d11fe2eb833688f312bc19b4471895a0cda233c4ab066d115e2548336889b129c19b4439894a0cda217c4a3066d105e25083368823127c19b440f893a0cda205c47f066d10162618336874f130419b4257897a0cda000c4a70001047e00e83a6810b047c042414184ae05020d1c7df0ba1002e253800a805700ac0d143358cbe0cd2170c4050a3d029621782e080cf019c05243d38b6e1a72031c3d300c50a4e36b829287ef0c247e043b780ce029448c956d05961bdc3a187a08017096c005436b81a6524a1a3c8bb076d0c3e6e488a51b8d0af60bd81912371068636b830e831712c419b41818342062a0a1c5dd066d0486090914701fa420a090c109200903a632b836a8123024419b405f81d21eec389807f29ea048400c863d0cb20fac02f93f3113e19641f584e9292e4c74a6594f5009a18f41ff95870352001c1548579022e17cc34b91f5040e03c46df93f5057a554202fc3ef1042180c03f93f3113e525c2e5931d176e2d445978ba30c5e0fdc3b0854d0286017c3c88b6f1c1e0b9c03e818081d3546c5d840dd81d20372062c337018a036c17185c3068e441a1fccaaf05790f3638182298452120a111c223079903eeb1080fb2006) (ReplayFast.packedGroup 6 0x1a639886d30dae142c44f8007002e02fc33b816700d20314069807f0336064483982752301034e33280d3071614b41ec82fc818b1b4c36b850b002e02fc0b380dd228a269c062912081bb005c05f86d30dae142c0b3828901ba03f44d380c52049037607e9072818b061403f40bf80d2005c36a86d3050e142c36c86d70e5e1cc435e81670a1a02fc062929b078e03746e183cf1ba903760048255053e276448893a51212499c973832300864b947c8820301ba11946e3837d0eae200c20183b30d1209cc1768d5f246e08d468a40dd8ebe1aca062c167117e143444f8715018a0f1c03f8143095a37643eb8db4818b059c06e845d0c0611fc03f40bf82ce14341e380bf018a0376a7c807e818b370c972929b079e190205fc00900fe024405f810b0512421205fd2e52536420405f935b2205005e03486650e62227c00382870a161b6436b86d30daa1cbc34f82eb01ba002407b8683117203d495d9567018a170c1a1801725c903d621288b9051209cc002853b0a5e03d40718103030213e42bb844b0ec249da081c427224e4efc2c9852d028103de03480f711721a0a07bc72f05f2049206ec72f01ba23442da8b1281bb0a2403488b90a160a1c36b86d30e5e1cc406e854105f214bc0e780f52aa2077c323824a81bb1b6428586d7071203740348425117210cc004872f0cca1cc444f80070da61b5435086bd04aa03dc7cf908906ce269c8ee810306320c848c882f905e611042e185730de2146c274894f0371040e0c4821b121e4ef472383a9247a0d644c785ad25f903de06e8069084a22e436c850b00121cbc14386d70da61b5419182f90b860aac28d9551069a57ac31f86470255037621986d90a16002414386d70da61b54398869f04aa49ac94f92f700860c8c07b40698da6142c034869f0e620374219828724d61b5c94f86d900121b5497b832304aa010c07bd3b5121e4ef41448273210a48ec21783371c8e0a9a06ec069050e142c36c86d70da61b5439788cf11960fdc2da8253001249ac97b81670646036c111910680d30a1c28586d90dae1b4c36a872f00d20024123816701ba232c1fb85b504a6036c07b8103064608b2081d24f017e439207bd2a3017e442a06ec4410da61b5c398872f0daa03dc285824702ce19dc034889f000e1c541bd88cb05f204c408181a302d653d402680dc83471cbc36986d50e62142c123837b0dae059c03481310206036c0b541038da61b54398872f0a16091c1bd86d702ce04c446580690512001417987970346040c843416b91960bcc00281a302d5091e46485b5290d08b666b87631a790846182947f1605037644f82f9000a10ec098821101b903de07b86d70daa0f1c28586d50e621b5c03480f70da6059c123872f00fe042c94d88cb0d660be4116410b88fe050c301845d1bb21d7c6da40dd82160372123d5d501ef1b4c36a872f1192233c2da84010ac203da05fc505054233a2034c2870a161b6436b86d30daa1cbc3988255017e01a46a483f711960fec1a4830d0e7e0bac004816724de493c9388dc3079e116416c40698e5e1cc4143850b0dae01a414490570a82269c8dc8183176101a639782870a161b5418c82eb0cb2501c034926f0c760de2121d24f24ce0cdc82b40bf8e5e142c36c86d70daa1cc414480bf05d6151c44f80070cee00241918f9f06ce422406980fd229502fe397827305120bac398889f000e0a1c28586d90dae1b4c36a86bd04aa35241fb88cb05f20fec17982470692068c39f83df0a9219dc0048389017e086c06989a71212090c2a2933300d6252481245499a920baca4b8dc30cb2501c03489d30c7a190469686cd079e43ca2a3c2eb06321964004940700d20c8c190863d028a4642237c46f210d14fe927925d051214fa2a2d225247a41248d9923f03120d649b34141a28644fc8a58141229902fe36c850b050e1b5c36a873104aa02fc48b93a30512150a05fc2870a161b5c39882550512149c05f85408a4f149c82440bf8a7601bc83992c300c2252437b8381096a4c341a98545239d01be29d806f017e226455f8353096a3be42d89025085e47122a2c5b11df104f609e92a68a8700241c48367276a1506927925d0a7f10bc82b41eb83d607f4597453d888e505a29dc53b25364194238928c8a7714ec19b842f257914ee83984112101145e28b929e8a4f48bc217923288df11bc95045218b4e40da0d9c5230dc606ca087c56902fa043a28fd089066e4b9a28cd1dd224e0d9a28bd2c1085e421228ad1db03064212286c8b7241d0b663f882d88a171cbc398850d0a121b5c397850d0a160baa286c7310939142e36981668a13127c6e144f789ee103c22b906a89ef4a4c248907889d71e6c01340a38352028a273d1e103064232272c3a7079a1d4c98044e3a02e113480844e189c61384248848f20b5138e9279057094649a2270d053074e494a26bc18f030646348ad84570b5e460a259c087004e16bc0c184aba3b212448e344a5894a420a237c42f09224b0a230d09108ae4b32224c42f239d10b6216840f08ae41c2216d07f09224a621b3c367258a422421792a287fb4bb4248909887eb123c251908487d7124497843e190da536a1edc35f0df10f36248848b25550f1632c84610a6a1f8c33f438980124804021906486cf0d9c94a845720d90d9e24884b28233))) (q (ReplayFast.packedGroup 6 0x134ac3809d011e00640d480b105f202cc0038005076a023408a80c700da044c13c81d705a226c4b0a408d893a3192036d0270be615c481282a900c1001600282f90c0602740b981010232054c0468c4700da047624e84148233212c8178373093a4092080c2f9009a0452059c09d027a0094ac38019020102c602f80250c0611fc31e958729ea023c00c81a9014e040439e813f000e423c2f9857d0ae213ac0904099801604f402f9587013a023c0128019016202cc053873d013204fc0809029213e06140f640b3827a017c0f282f9027a002ca7a94cb009a02cc08ad35b242a12e404f40b38032009404e813d2b0e040417982f90cae002c31e94f529960ffc0d4954b016610ec2218137294a193403d807d040e17a407183330519034e818818520c102ce17982f90162002c09e805f0c7a0274047954b113e10ec221800701664094063c18520ad02ce32b863d29ea0ffc03081310d2e12544d840b1827a195c00594f5299618f404e827901660be49b885af0162209c03040b1a9ea20cca6582790cae18f40478e210b5e0ffc0d4952b016256ba059c00b027a53d441994cb04f2017c00c81e5013a1cf409f8120801704f431e83ef001655bc09e400b813a04f400582f929960adc0a385ed016602bc15682ef263a017ca7a804d0c7a561c04783ff003206a421d84430cea034c063811481a7180c055884b250a061cac784d90382060408c8739087a477a063c0c701a61c5c117883b07e102ce98e94f52996013400c848902260c740b994a905a2076c06984de815f04f404cc1e500bd002e09e805f03ca04f431e9407035200641ff8025011e04f4a6594f52b0e18f40a0800b013202742f680af0762110c059878b0c8a1aac81f90ad06da0852057c41f013a567433a8115018e0c3417a4099883e0bcc6f083b503a2501c2f68675022a031c1868157108e207435483490bca0cca005c13d00be079409e863d280e050400c8603027a017c0558019027a0504ac3884b015e05cc012860329ea532c026809d011e0264005810186da3192005d031107609f426c84d5099e46d48d7859f239a478400591d48133006409e85ed0282561c05782f302e60094a7a94cb009a027404783ff035219d421d81010132133c1b584c92a4e14ca080d0251c1204047ff811d1fb902be0a0801902e6180c09e805f29ea532c0269587011e051c42580af0cea110c05581e502ee061e80f902f030e10f20bbc1772b1e133c4134187873e310a057c13d013a0c0c210863d015e0caa08cc84b030e096c08c81012249061e0809122830346cc080911e828f523409e4141883a04f2047c08f027904de00c8ee70c9a06a42628fdd030e0a7438f408f80be18f404883ef0c7a023c057c443218d023e047801902e604240c1819b2371023e048808f299653d431e9587004a0ffc00c81a9083e52342f685eb0282111433a8115061a04dc06381572b124ddc1a4800306660adc74c8621015e0bcc2764115809a051c18994a9022e04541c3827b2b92188416b95490ea217920a0c3b503ca3092012c141013a0fb4012416b918a05320a0c8c5027b0064a2d413183a61b42067c63904160fbc067412b852a26ba092c1ad0059044697792a309424b9a087c48b0872062c831410b8e7a005c9aa4103885a04f207ed26500fe03de0cd8191030a41fc8c4883323a903d62b180170e79038e4eb80172349037645f937a81a70c341d883fb090a0e92057c1a907f6107c18684132a9202bc7a440cd80fe02fca3d40c989ee145a062c3bf09c102fe05f80191fe902fe05f931d00320c2a05fc0c5263a01fc0fe808f0d36032406684090c7a070c13684310032197405f82b106ba4c741de80ff056e2274069905f03f604442f585e72422407c9ec89e320a60f6c82240d39096093439f85eb164a361a062c019263a01fc0fe8c90817f101c1a281d480df07c40fe8bf680d301a403792d3081e4bb2037c48f082e4b02034d2b32526113494f4061893a142200bc6d90a16002400b82870dae1b4c36a872f0e621a7c0348061004901a612a926b253e4bdc021828904e6145c842923b08fa0cdc53f82a680c31b4c36b81670cb2005c36a920f0db2142c00482870e621af412a80691e8a3d0c937924f0a7e010c14482730486415c91289a700c246e4087916b00de2424999806b24e24f742d6807d02ae3be43fc914306a60d2c2159319070e08dc29183dd0af20c3c07186aa80df3d0c7a282192836439414f804d01b65854a5080d90c7a262427891f480d31b4c36b81670cb2005c36a86d90a16002435e8255051209cc1c4806904324ed4a0d910b053e113c06d40698a161b5c3698167002e1cc4034908d04ca04f44d3806f23c101a648793bd0dae1b5436c850b00121cc412a8069254641941918091086a0eba034c90f0da61b5c0b386d90a16002436a873100d20c8c1b390890a3e269c8ee806f831201fa034c9c3277a1b4c36b8167002e1b54907850b0e621a7c12a806910c60d9c844851f247a269c8ee835503120eaa034c6b30abe537c406807f2112062428c40178db2142c39882870dae1b5412a801708fa01a4144854312124ccc03782730a4d01a600b847d0e621b5c28582870a7d005e39886d30dae142c1438017017e059c034925d134e46e403f8183057a415c8b580770705) (q (ReplayFast.packedGroup 6 0x506460b41958b5e2cf42f985710f35016644f8007005e070411780a30fd2060403f9641033a06cc0d38059032906ce1618c21004e3afc36e856d0ce21e220d3d59f0d8e0b8a02cd64100222c0c4e481a700b23afc36e856d045a18840f083690e9210a43c48785055e118a0d3c011002a09740138c210b5e56b4161836908520a5a0cec7e9030201fcb11873d050e06563f48061057e02443a5819120250606022804704960d82091c5cd03e6121a051c7e901450126024918c822311348e340e5a04a40842479028815f46b4249813e814700bc11780a30f2602bc9ec825d1d7e1b7409186e5049615ec3c2806100fe05ac0ca8b0301ca17ea057c0af05c605ac088833b0421044605782e310e205ac01780a3045e07041ae81d509e20af2057c02f022208bc0ea819d030202ba0cec0a30a6a038c0ce41118146044439e819d814e009a088c2b9053e09540ce80710706018405182892ab6044403f419d805e01840048203014608bc3c980270da64d5407180b30e0a1e1425a853108de1ba48238527052a21b430b83670b921fc40a186cf1212237420d933304760e043ca835306e5050e1c4964d001102be17c8b02814700bc11781c1113e001c05787290e1a125c249887100c2050c0d591ad0bf61e6c21485f302d60a5411781c1014615c403f81a723be05ec8c94143815e124c394887102d600bc24b822f0382227c00381431606028e05181c2828717cc01740af805e08bc0e0889f000e02bc171816b10e20b8c0a181a903860cec7a481b31e0502be0578181857e031a057c0af005e070444f800702872c0cb2091ad027f01f411440af85f2029c17c80612cae02cc0178143045a3afc03f8181027e02bc11841818966420a0a1c2f900c205aca6981db016600bc1178603131e120c423801100fa2dfc1778181048a14dc3a487850dbe0b7c21e8443071900be0a1802f03be05ac1718729016607e4045c2f9014d00be0a187e900c200bc369935501661c0c39482cd021e0c241c382430c06130c5818d9d2b3d00be0a1814d0fd200bc0dc814303f2071c126402f8fd2050c0ce83ab011607bc03e806103f200bc1c7823503ea14bc58141ef8fd20eac045819d00c2050c166823303f201dc017838f0b7a08d473a81ef03e906760a68143833a110c37281431d7e085412682cd07c1050e3f28142833b5364372819c857b3d24581414b83e207f45ef414383f20eac75f411182960af4024d181082e45e201fd0f5091e443a017c0a7013e0954088802f0092011c004807f02864ba48c5929b0fe215a401f414382860e8c25092a507a245e21d7c3cf02864a6a1ccc235042a16220a6c39902990ea62cc8602821f14ec087853b0752419c20790748757085409043a98a76115c248928e874b17145d543a18eb613021cfc04b00ee132c050425f84be58ea1ccc39904ae0e7a1ccc3990872062c948439987424a72092c2350732049410f43a188224afa1cfc14d08ce12849464399834606bc9a44387846a02cc08585be870b1b6c9bb41118222129c12b848f255905360a6929b251e1134954414d829a4af420b92e2829b103c24792ca819f033c0a6412b825605320b3c16702990b5616a814c81bb03740a6437d878a05321bdc4b102990de61f4814c86eb0e140a64371897a05321b6c4bf029904e609c814c86d7192c0a64089811205320ffc1ff0299017e02f814c83b307640a6402b805605321b2cb8b029903a6074814c868f0d1c0a6408381060532131c26302990d061a0814c86bb51040a6422184420532154c2a902990d661cc814c869b0dc40a641cd839a05320b1c1630299097612e814c868b552c0a6434387f20532199c3d7029908f611e814c859b0b340a64233846605320fac1f50299078e0f1814c840308040a6421384260532195c635029905260a4814c86430dd40a6431d8ed2053218bc62302990c4e318814c861f0d740a6430d8cda0532185c45102990b9e173814c85fb26c40a642f587ce0532179c3ef02990bae4d9814c803f007c0a642e5aa8a053216cc43702990b5e1f2814c85770aec0a642b7a7e60532158d4f502990ab64ed814c8557382c0a6429d91ae053214ad5a302990a36ab2814c84f754640a64279a3620532139d4cb029909b6aa6814c84d3537c0a641b7836e0532129d53302990936a9c814c849727840a6424791360532121cb0b029908de9c9814c846b195c0a6422f8cea0532116c5e70299088e2f6814c843717ac0a642198cb2053210ac6370299082e460814c840f22ec0a641fb8cb605320f6c8b70299077e463814c83b722fc0a641d78d0205320e9c67f0299074633d814c839f19e40a641c18cee05320dcc63d0299068e31c814c825b05343858639025a0c5c02d419b89164c020c4d4970299061e0a6934309ea26c20c0c181030e422c247909c830f128c1f54181a56e41bc1d392a482ef113423c908a828f053432c882705ca0b9a0a0ce07029902d60f880b4827b07c46094137829a001c44f8364826307a41d04121a80e053208cd0c702990456ab7814c822747148e7841723b10406a46814c818f1a6c0a640b38e7a005c39a40b189d2197c134409993120044686408da14e4bec22b92dc80db103c8114013802600440228580800b04f402f81e5001604f402f80250132180c23f94f52996) (ReplayFast.packedGroup 6 0x8da089d1e1091e479a088c11302ee04448e14191832201220cec04b0d59065e30f860d126e0a643a9406d80da4714224902480db01b422b84912385021e04391d482ef123c20791d0822304440894029837204dc18b80290495052e0bb814b2306115c8c6402980a2143cad08fbb0d4600a20c0c2190a61052e0bb814b074e4602024c1810091065604985f2831f0c1c15f87ec81cb039425584a3074e4712036c06d204105e6814909d20b60ddc4254093845a04cc1118093014e08540bc9495030607c4a38829d0e7a304c24e84a4830702e4a374179817e05e405c948882f302fc0b4c1e503fa00146254133968607940f88c25017e2f42049c09101262d0a064c1690266032422b909e82d34bcc9648479211903262268132813705a404d840f091e497a04dd253089a4932033c18f231900ce0338033019202543a9893700a2050204ac0950306115c23892e501223e6c01980c90ada026c0bc4183812a019c01980c901364b047c2848b08c202ec2b69185031e05e6154807e826b014468689370536213a04ac0330192019c04a8135214e12bc1734135812a00cc83c90850872118471680670192026c09a889f012a068c30081d2826b014449b829b0551025601980c900ce3434028810680cf00cc0339079210a113484c406780ce0e9c22b92d280cf4bb423c92c08067019c01983f507f9019e019845502ce019c0dc8095210a127c030809d00de01fa04ac03308aa059c19b849125ca269c28a807e8107127c0cf406782321c0c3f580b28067026c04a81950066019c0d1821909d205040b3805101060aac0bc89372492038c3cf408382ce13a410c81a30d0a4f840cb4067812a019c019cfbd1eda1b5c019406780ce065494f83cd012a4acc4d3818300fd019e10c8195012a026c033808304421ffc3a992ed0916139426b807e8107026c27f8099042a4bb4310848b0ada4c02033c0a9032a025429285230106263c27f809925da04d424593010af64f64910914f26124914985919d00ce066e99a8064810713bc29185250c12065404a84930106308411693d900fe1d4c8ce817d23c5020e041817983364bb2041c219039e1b5c686875302f2020c13187f506221fac9a94195812a41ac84c86d7032a11cc23b8215002226241168120832b1b5c716809b09d2050415480512b4215b41ba838b06f1025604a906b032a424412b9084832b06542d7819d27b20c5403f419d832a1684716809b055106567168715013606744c7904f1c5a026c05493d909fe40f409a9019042a15ec2b682190f36428c310900700ca148c48482d3214102561d38195034e02540e081c3131e068405493d909fe08542bd856d231e05f41d3840508fa026c7cd923b00124bdc153879b00ca1c248a4890925ea4ccc2a741a1813606820e1c1a7074e16bc28a41c1874e101497241a7874e101497283a7013601fc7cd81a70367168415441a7813601fc0d0cf9b033b065c0ccc56d0551065e0a082a900a25684351869f03ce12020cac3a7253d060e8e4818320d5014e03b804b00a500ee23e80a704aa0a24138827d050a458c8c6916922de10e40c086fd232e541c0259417233e48548ad86cf06464c3448b93a3276a085c01d829f217a0bf49ad419384aa119c20b844d22f2462c8ac91652a0e556c13e916b00120d541d08185275506060c0844d091e45da0c0d183081e45ea0bbc4e3202505ae0c0816b02ee4b3c22692e882ef05dc0c981870069064e0c0857d032605dc0bd8191032a11348e99263050a16aa0cac04b24e209248ef4193a30e11348c9418d842a06a436388e7109e03620bbc18102ee41f41d392c683034b5c0c0909d08ae4bc20c0d2d7030247940538185050a49fa0c0d2f1081e0eb495b416b82d606040c692d708724bc20c6c46704ae4b1a0c0c16b030205ac03b84f50706064c8d084a122f906060c092f1080a422a0c0c257091642720b5c5cb031205ac0c680a717e20a2c03b81810706062c9388199232506360489095031a4254837818b211506360b58d0d0ea60684054801100a226240c681970916464a0c6c551042a1b5c01987031c6e41047fd92490a460e1c39d908b21521f9c12a81dd056905ae0b5818d032a11c421c908a832b41f40cb8337230e068494b418d814e2fc414581810822498c0c6819923a620cc8c34181a4b206340cc91cb106645f20b5d2cf02d642545f892af081e4ba20b5d2cf085e4abc0d0818f2335052e23c844d2025050e9f286d9004d04ce96c83a720fd031e063813320fe10e48464133891611c496440c7a5d6425c22b92d0818b1c0c05940a38dfe02ca045c61b0c3215bc4c14087a39a103c8f04081810e1dcc1d3831e80b304c4062405382660b52017c05316fe1fa4051802f0382227c0038059184216bc0408d7f0e5258040b5886d032a17cc0d3839b058a2c0c075802c80b3014c05194170fd201845bf80270da64d54b1180b30e7a12d414f872910c221b41b387f104aa009c13f82870a7e002423d814280a71fa4051802f045e014c0b582e30e5202cc610808b004e1b743c9878480a7060403f80110fd2028c01781c1113e001c030964100b25364029804d0012080c0ca80270da64d54071962301661cf425a846f053e031c374872904aa0a54436836705da1b3c3f881430296242434487950f32)))) (q (q (ReplayFast.packedGroup 6 0x13f48f590c9008a0afc01e80d909e20d72034d1d50f961f148f591ed0a22272c8d791b504b658fa02ac4d523c2011e084903080530c2c00c81bd035206e40348047045a00a4465859b004e038c02a40698b5e02ba014c22d046a10c407a852905b655641008027005205949e54067846a086c15640658ea614ac05882508037009c00d807302220304013801b00e2015e17e807e8037006c0a680670be6009c9ef838300ae0124032807f0172556428d95cb2409015e0a685f3004e4f7c0338383013e006c223806900fe02e428d920510da015cae54069804e064404d4065829a17cc473804901722c0a00dc02700ca019c0ef8013004e01fc017806901ae011c391806f00361414280928c81af01fc013853d022203060c2809baab6026a033c9bb0299019611b81a127bd006e87d90ff091e43c2009c60300ca11f400d80130be6570c0a6401380ce01fc00982eb03be51c2009c06508fa004c90a837c80370194033804b0182027c23e8035242a0d7430e801b166a085410c81210afa0632060c47d00ca019c5f8807f006a012c90a850308ee055c0b5859d0dc21a8434f809f00e601d459a82150dca086405380d705f604842be80c103be067458140c1842a1264142809d1ebe0e341c891c10182430a033c06508fa08644138071242a012c0bb406580ca11f40ea406588fa0b3c2f980270afa052c2bd81f3032a09542b687bb0c06102c072806708f21b047108e1f055202a400495f300c9019e072847d059e17cc013857d0ada420c7cb8f950552019c03f40e588fa0b3c2f980270afa052c2bd81f3042a15b40e0844d08ae389c15480a920760c9c0728f5f06fd039623e82cf0be6009c2be814b032a09542bd81f3089a115c0e0809d0c0615b471382a9015240ec0328909266601fc1c9826f209a22641a981530772384c1898d65024605e205bc19b1131028629586ca801f049c5d8400384aa0864001800f2b6a068c05084c703a1028615b889f000e000c00780b709d208640d181d104aa0e7c04985f327ca3c249f0400f800608640d182552722003c03b80450142133c0e8400f84aa003c05b81bf1b0e059c0d19391056e0afc9a0400f84aa068c0b3800304321c0c369938b03a1000e12a82e70006059c1b780e480070b9c17e82b7016e09540c4810f001e000c0a38155269e361a001c255056e0b9c0c48003001f1f7c159400384aa0bf40c4810f05ce0adc05b800f0006361c0a3934e801f068c128825505fa062408780b7001e4e046c3400f85ce0adc00781a304a201440a182fd06da09549a7414384aa0bf40c4810f01260b9c15b80b7034611a40a185f31b0e17649a7410f8126068c203829104a1003e17e81ad035e003c3aa816703460944028802d00e201e40af82e7056e048446a94132c82076c05c81d927ea0d0a072c2fd03464e44203802681bf08dc263830c816f095405b40bd84c211a400340b7816e396c10c84d0816f0bf489582e6812b1374087400580fe07c400f8005181101f693a838280db227c175401f83de067c44f888100fa067c0f780bd0a06007c03f82d707923b9c32696411a1a0c4c3d4832b03ce05bc03683d5079606045938701029e0b2400b83bd0c2a0d3a03ec0bd03de067c44f81d7012a01f49ee81e6812b02f44d3889f03de067c4408703003e01fc04882d710fe1ea419581e7016e08fc2d6877b0be6053c12a901d1ffe40b43f383b7012902f60cf81ef113e037c0a480e50b5202f2072c89f03de067c03f80df029207d40eb801f0656079c11f85ad029e03920fac01f0f52079c3f681d716fe004414041498292556444f82d7003e140c3d48ee716fe1fb20a4c2d7003e009c28182f50791037e00f888103ae052413480df29ae11d4a0b83e28183030423688a5054507be6e183251af906fe0b38227046d063e87182b68317265c00e958882e72f8c6048c190786306a0b8c75f18310566184834482631134982404d822e362ca24804d046d011e1ac8047106648548d640c182621b340608c0a82631b3467540ff8aae154c2f940cd8b4a05c2055c0cd1605029601a822d0731025e37f80b3284a1b5c18e40378446048200fc0ff2a2e081c199801f06560ee200fc0370fba0d1c0fd82070696007c17d938302b1007e3d480ff2a2e04c417a8037040e07ec00f82d70b760d2c05283cb0fce0c0415c818f04f607d41b88d8701f6025c38f81be812f05cc3c58097067e02ac8df40ff85ea03fa0accef902b103fe19582530436079c9c181ef006e03fc17d815984da0a543c640ff84a6086c0f381ef040e20dc1e583d506561ea4a8b803703f6007c16b83bd047a0a5429b93771dce3dac1a440ab967e056458e403785ea081c0fd818b0e5a0dec39980372a2e03fa01bc20703f6062c396837b03ea05cc39982d70f7602ac04e83bd237646e458181b9039e134c26c91b7203e1b2401b84fb09361f841808955237a0a7c9eb41f5840e0cca055c2070666180c0c5820703f61cb41bd80ab04da01fa0c5c2071dd500fe25b803f04ae062c87b41f385d207cc23c844d211107ce83d83a7258907be0ab832b1df1079e103887683ab1fac3f0834c838f08f429b41c3a5c24bfc22b90ae809304440bd80488383070422b83a71f050706714844d1c39069e83883a7257103de07b9264834301c417e4177a7be) (q (ReplayFast.packedGroup 6 0x1f7c1b282372a7a04e40684007a04a007c00e908b000e41cc2ce8602800f0adc812801f003a422c01485f3098e419411b84e906ca12341478e211c3e0aa40d18219000e12040659405009a4224809856902f62e8a003ce211c3e0aa40118015000e045c07383290d7623b406a811f2112033c15884a880530ea4840401d8312388470f82a9003e00a4386818b2b12045c809810d003a005401187fb204a13a42798281099a037c426884706ca4194841860302721aec1c280410d860354844849b0362033c2b4895718b64de40a8812e8053063c173401f9c42387c15484e90006068c10c85930da2007c2d985a327da14cc83982cf012a0aac3ef86d7074a025c10783530282017400682412091007e7108e1f09d2068c00f93e10311007e16c908b1c42387c1548557043213a40d186d1204a000c9f6853320e6116c4b2832f00d6412403d870b002600344ca812c802713a41b28027066a02ca000c02905ae08643d6803b0002582c001815d005613a401e80ed01e20bdc102801f035208240ca8239098e1234016801302cd007e0b187e9056d004e00380e6800300a41788029013a004c0798b030052004c07880ed0f5a027403f803b0126007c00082e103d2092c2c88225022a082c3c5835b0fd20b74082833f250e47fc87681dd0419000600f81b9035200a400980ed01e6000404e807f0076101ca5093571e4e009c0178ea100c6013c127401f837200a400980f101da027411583be802700a43d6803b0432225c29a833903a600a401d947f01261eb429a828f043214dc2788001013a01fc00f8f2701b603640098213005f016402182c6803f00a401d947f01261eb429a828f043214dc278809d00fe2c0c13c824b05c210fc0f480fa803700bc019400180760d4403f809300521eb416b809d05ca1fac1a68115099a269c38195b501b60d5c04880010036007c08340438436111a01dc09d020200ec581403d85e200a201dd47f0053027401d8029017e51c45c1403b83ee00a405f81fd162d00a601d8003005230fc15b81df0395007e00f80830122422483288630d5d00ee04e80aa80530274180401b843244b4369805b27161e4a00bc513039d004e30e861f0c2e213c75080510b15003602880ac8013086c014400790ba156c1544001867a001c0538009000205ec0c280130516005c03b83830019005e024801b04d20d140dc807c802745d492d92730706103c03b80f6801b45fc8ca848f2345002600380a7050a001c025809f00ea13d405387c90002004c004859304d20a4c99b800d002e00ec923963b2501005e0038001089a064c939825f248100368c49265246a4b7c2e392d88013004c003804b013e01d490a84f500121f24000800d03ae541c30180170a72054c01e9189089a00ea01ec17f24ca4a2c05b922c802f485402b4013800e012c27a8013014a01fc68693d901fa180c23f81310ba9004e0c380068013001c0c380a8800f00f400487150192001c846848f20e2004c03f93d90109004e846848f20e238ec38a80170191001e38a800709460e9c9538fa50026014a00bc0070027004c0d985f2802714843424009807a0004004908d213e004c38287030e02011c828842d20fe070c3a9859d06be024c12a805c8027002471d909f211a00f400380b30f7601a4009907f0a42010c0ca838b131e09548059051002e148c85582cb0fce00ca00bc195002e17cc10a879f010e1882021c009213e01a4846803d0166004c83f804520e2148402a8e3b000e00042d690af00de1b4c39d825500e204fc29281b901a6021413b828306824144821831900d6010c76d40718012427c01e80b300de1f64034908d002641fc29081c680df002484f80b30fc200f4004909f00d24234059801320fe0114838803309f6148402a8e3b013a071c003813f037201ba009c47d002610b4134875280d3002484f803d1c7642340038069085a1b5c04c406980e600f202ac009007a01fc0d1805500e241fa02ac009213e000403f8047016638ec846800708fa004c216823504d20964ad993e50a56023417d904301023ff2023c7050e061c04001905120fe070c1af859d00b9002601e80070002011c7d292f300aa02ec8ca877300fe01a4964800925fe026c38280032ad6490204dc069127a004c11a826904b202842e44009800e3e9403f806925921b5c59287010216004c11a826904b2168c42793e525f6443417d800901030a845a8406983461c0c0348521027e4f0a02ac03d020603142908fa50102139c03f4047807a000402380550206148406284911ef20bfc040c7030346059c27487d901621e7a02ac457007a001c00080bb0dae01540408f8d01330b9c15480a3010f03fc0b6408188ae02ec02a8073834601c629081d280d3148406281a30fb204d412840559a1a1d4c03f801104d205f44c49188808f124401e81a7008e014e03f93d90101011e24881a71f9200f40038047033217ca023cfc90192001c0d9403d818e099401e804700a64bcc245909e80a7101412b908c808f031c132803d04ce425a01ec03d046a09a40e781a30ea500f615580988003478415b81d7000200f481883a70922115c8f391cd23aa01163a98269013100f6000803d00a64734ae18112807b4754043844d17e2479a000c055239a011c26c84cf23ce4754034800109f6) (ReplayFast.packedGroup 5 0x5cc3c881db0f85002600394728007000400481ff0c06000c0039495030651cc099947f03e20a3422f8c1318362f8c07086530f2e06d417c8bdc8013062400380090be652540d580212cae51ca004c007001239940f140098002091c30180070eaa5254a3f818328e207c41468c13183604745f14007843200040d48007006e04dc004894f263a13a40c482b70af20ac4acf88cb01120c12004c007001205a403f400980fe091c3018d6528fe000400c81fd060a34d4095836b1b260d8c6aa400784320744005800905e6001c03f8119001e09cca3d400f801201fca3d800100fe0094007801b03ca04ea007c0a705f24d6a003c2f3026e06a427480cf031200749f091f5002203fc007808f056209d4003400b801600540678c5b03ca2e8a00ac00b00fe079462d801903fa3602005c219001617cc0e8400b802a007c0678b2f001651e200fc119002a01fc005801f004e07b40fe8d92804f00044658027000204ac0dd401f8c0604842e5801500fe002c2a6887f0832007c2068027061e07f46aa402783d6312a00ac1c903ca017ca44400980020022008c5f309d2068c00a93e123ea155c04482a507920044a52400f843200042f981a303a6232c2cd95e1242a003a011c89f056d00860ff8137034613a4a958188803f0004190401d8346087a00bc4db029900560d185068003027400a8b8328e2005410c81b903a6227c5c182e51b2200040f28c4b002e35f4a3f8d09038a0bec66e4017970607940678c4a802b07ac0fe807f019e51ba009c39503e2303400981f1002a0014a488c132b9a1d7c0b040158026008430195cd2929004e317880702520fcc18c878b028a07c40098bf300620be405a401386320eec8b9839717e50036a4881cd28e1001e003800d0026005401c8e1b0eaa11340b381971c4d005600982e709d2068c10c82a9002e21740e0800f0dfe0194051401389d2086429981a30436019cae3831d08d60b047e9889f0e0201e405e8124801b001c0068189002313a410c853301de03c4008855705ce086c00795a1056e004c581931d0fc60c6a009c1df03b64fd2007c21b001e0b9a006c5570ab20b9c00a821b001a003e01386ff002500362ac8557002a086c30c81a309d2186c17382190a66003428e8995061a114c19a8099034a052c77380cf093a003a00ac2e709d2086429981a3059e025437f86d7001a016c3c9851c800f06247108e1f0552001c1e9908b023613a400181a309e60864a958879011617cc844801505a2269c26380cf2106419402686c30dda404c9a5935f0661005635886a3023613a410c853305ce01e415b80cd02ea51fc0ad876f08d6))) (q (ReplayFast.packedGroup 3 0x3a2006c003113e0aac0068011036e0c240dc8005002607e475f93fb006612ec0618171000d004e001889f055606dc18480050372004c24a800d002200d49ef803f00fe030c1d78c0c8027000c44f82ab00220b3c01a8016802301b400140018002004a007c00101890036000806080170004085400980020c0a003c0011825000e00181b9000e51fca4a40078006068c03f81b9073a086400480030346001c03f81b9061252540f8845f00163062004c001000606e40d1813d00fd001e00181b928e5000e001807f000e0e74001807f03e2000410c8003001201fc0038c13001a3064a4a947f08be002e5f180e10782) (q (ReplayFast.packedGroup 2 0xc240dc860d030651cca4a81f108be595c211800128fe001c07080ef01d62fb40b983fb136a09ac15d95770f6603740f08009065a0872002c0030046000c44f800503720d12002c003113e05640018005001601fc44f949503e251fc375800718322f8c07c8c1a8017000c44f83330006227c006800f0016) (ReplayFast.packedGroup 0 0x50022000c44f82b70232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41319 : (runProg 6 (evenMask 217) (s41319,get4 s41319 0) p41319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h76 h80 h88 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2946,Z6734,(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z797 8) 16),(R Z4066 u76 76),Z7522,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1530 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2305 45),Z5960,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3216,(R Z6856 u104 104),(R u65 Z129 65)⟩,⟨Z1029,(R (R Z4302 u60 60) u124 124),Z7722,Z1029⟩,⟨(R Z1786 u39 39),Z5347,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6132,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3430,Z7004,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4732,Z7818,(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1940,(R (R Z5518 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2603 113),(R Z6370 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z569,Z3729,(R Z7257 u104 104),Z569⟩,⟨Z1404,(R Z5008 u76 76),Z1404,Z1404⟩,⟨Z2179,(R (R Z5735 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2778,Z6578,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2995 u124 124),Z6769,(R u65 Z27 65)⟩,⟨Z926,(R Z4116 u76 76),Z7552,Z926⟩,⟨(R u93 Z1581 93),Z5203,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2328 109),(R Z6000 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3266,Z6874,(R Z190 u72 72)⟩,⟨Z1114,Z4442,(R Z7744 u104 104),Z1114⟩,⟨Z1821,Z5381,Z1821,Z1821⟩,⟨(R u113 Z2507 113),Z6170,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z459,Z3514,(R Z7060 u104 104),Z459⟩,⟨Z1321,(R Z4923 u76 76),Z1321,Z1321⟩,⟨(R Z1976 u104 104),(R (R Z5581 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2651,Z6412,Z2651,Z2651⟩⟩,⟨⟨Z585,Z3797,Z7281,Z585⟩,⟨Z1424,(R Z5037 u76 76),Z1424,Z1424⟩,⟨Z2217,(R (R Z5776 u60 60) u124 124),Z2217,Z2217⟩,⟨(R Z2813 u39 39),(R Z6620 u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3042,Z6804,(R u1 Z44 1)⟩,⟨Z970,Z4174,(R Z7611 u104 104),Z970⟩,⟨(R u88 Z1647 88),Z5254,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2361 109),Z6032,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3304,Z6914,(R u8 Z261 8)⟩,⟨Z1139,(R (R Z4578 u60 60) u124 124),(R Z7771 u104 104),Z1139⟩,⟨Z1837,Z5411,Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6220,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3589,Z7106,(R Z506 u76 76)⟩,⟨Z1349,(R Z4947 u76 76),Z1349,Z1349⟩,⟨(R u8 Z2045 8),Z5643,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2681,Z6500,Z2681,Z2681⟩⟩,⟨⟨(R Z719 u80 80),Z3845,Z7352,(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),Z5060,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2237,Z5810,Z2237,Z2237⟩,⟨Z2843,Z6662,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3158,Z6838,(R u1 Z91 1)⟩,⟨Z999,Z4236,Z7702,Z999⟩,⟨Z1735,(R (R Z5304 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u109 Z2420 109),Z6078,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z300,Z3335,Z6982,Z300⟩,⟨(R u88 Z1182 88),(R (R Z4700 u60 60) u124 124),Z7796,(R u88 Z1182 88)⟩,⟨Z1868,Z5469,Z1868,Z1868⟩,⟨(R u113 Z2556 113),Z6272,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z537,Z3647,(R Z7207 u104 104),Z537⟩,⟨Z1381,(R Z4975 u76 76),Z1381,Z1381⟩,⟨Z2144,Z5689,Z2144,Z2144⟩,⟨Z2749,(R Z6540 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u16 Z780 16),Z3875,(R Z7376 u104 104),(R u16 Z780 16)⟩,⟨(R u93 Z1495 93),Z5106,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2266 u60 60),Z5864,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u88 Z2873 88),Z6700,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z2967 u60 60),Z6746,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4080 u76 76),Z7526,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),Z5968,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z146 8),Z3234,(R Z6860 u104 104),(R u8 Z146 8)⟩,⟨(R u88 Z1034 88),Z4314,Z7729,(R u88 Z1034 88)⟩,⟨(R Z1791 u39 39),Z5354,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2492 49),Z6142,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3488,(R Z7012 u104 104),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R Z4907 u76 76),Z7833,(R u88 (R Z1253 u72 72) 88)⟩,⟨Z1948,(R (R Z5539 u60 60) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2613 113),Z6378,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z573,Z3756,Z7264,Z573⟩,⟨Z1408,(R Z5012 u76 76),Z1408,Z1408⟩,⟨Z2184,(R (R Z5744 u60 60) u124 124),Z2184,Z2184⟩,⟨Z2783,Z6592,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2999,Z6773,(R u65 Z31 65)⟩,⟨Z932,Z4130,Z7582,Z932⟩,⟨(R u93 Z1591 93),Z5213,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2332 45),Z6008,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z194,Z3273,Z6879,Z194⟩,⟨(R Z1121 u24 24),Z4499,Z7748,(R Z1121 u24 24)⟩,⟨Z1825,(R (R Z5387 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2511 113),Z6184,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z475,Z3531,Z7084,Z475⟩,⟨Z1330,(R Z4928 u76 76),Z1330,Z1330⟩,⟨(R u103 Z2020 103),Z5591,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2660,Z6424,Z2660,Z2660⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3813,(R Z7312 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1434,(R Z5045 u76 76),Z1434,Z1434⟩,⟨Z2221,Z5784,Z2221,Z2221⟩,⟨(R u103 Z2821 103),Z6630,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3047 u124 124),(R Z6810 u104 104),(R u65 Z64 65)⟩,⟨Z982,(R (R Z4180 u60 60) u124 124),Z7625,Z982⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5263,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2365 109),Z6048,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z281,(R Z3311 u124 124),Z6931,Z281⟩,⟨Z1161,Z4588,(R Z7775 u104 104),Z1161⟩,⟨Z1847,(R (R Z5415 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z6228,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z510,Z3613,(R Z7147 u104 104),Z510⟩,⟨Z1355,(R Z4956 u76 76),Z1355,Z1355⟩,⟨(R u8 Z2050 8),(R (R Z5647 u60 60) u124 124),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u113 Z2713 113),Z6510,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z724,Z3850,Z7357,Z724⟩,⟨(R u29 Z1483 29),Z5075,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2241,(R (R Z5815 u60 60) u124 124),Z2241,Z2241⟩,⟨Z2851,Z6670,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3182,Z6842,(R u1 Z101 1)⟩,⟨Z1009,Z4250,(R Z7706 u104 104),Z1009⟩,⟨Z1750,(R (R Z5310 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u109 Z2424 109),Z6088,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z340,Z3357,Z6986,Z340⟩,⟨Z1190,Z4708,(R Z7801 u104 104),Z1190⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5478 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2575,Z6284,Z2575,Z2575⟩⟩,⟨⟨Z556,Z3672,Z7221,Z556⟩,⟨Z1389,(R Z4979 u76 76),Z1389,Z1389⟩,⟨Z2156,(R (R Z5699 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2756,Z6548,Z2756,Z2756⟩⟩,⟨⟨(R u16 Z784 16),Z3879,Z7390,(R u16 Z784 16)⟩,⟨(R u93 Z1499 93),Z5122,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2270,Z5868,Z2270,Z2270⟩,⟨(R u88 Z2881 88),Z6713,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2972 u60 60),Z6755,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4102 u76 76),(R Z7539 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R (R Z5184 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2319 109),Z5980,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3245,Z6864,(R u8 Z159 8)⟩,⟨(R u29 Z1051 29),Z4354,Z7735,(R u29 Z1051 29)⟩,⟨Z1799,(R (R Z5370 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2497 49),Z6150,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3495,Z7019,(R u1 Z421 1)⟩,⟨(R u93 Z1287 93),(R Z4914 u76 76),Z7844,(R u93 Z1287 93)⟩,⟨Z1967,Z5550,Z1967,Z1967⟩,⟨(R u113 Z2617 113),Z6386,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3763,(R Z7269 u104 104),(R u16 Z577 16)⟩,⟨Z1412,(R (R (R Z5018 u60 60) u76 76) u124 124),Z1412,Z1412⟩,⟨Z2188,(R (R Z5750 u60 60) u124 124),Z2188,Z2188⟩,⟨Z2787,(R Z6602 u104 104),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3018,Z6778,(R u1 Z36 1)⟩,⟨Z941,Z4148,Z7592,Z941⟩,⟨(R u93 Z1595 93),Z5226,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2336 45),Z6016,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3280,Z6887,(R u65 Z227 65)⟩,⟨Z1128,Z4536,Z7753,Z1128⟩,⟨Z1829,Z5399,Z1829,Z1829⟩,⟨(R u113 Z2515 113),Z6200,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z482,Z3564,Z7088,Z482⟩,⟨Z1337,(R Z4935 u76 76),Z1337,Z1337⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5595 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2670,Z6432,Z2670,Z2670⟩⟩,⟨⟨Z671,Z3824,Z7323,Z671⟩,⟨Z1440,(R (R (R Z5051 u60 60) u76 76) u124 124),Z1440,Z1440⟩,⟨Z2225,Z5788,Z2225,Z2225⟩,⟨(R u103 Z2829 103),Z6638,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3051,Z6817,(R u65 Z68 65)⟩,⟨Z986,Z4190,Z7690,Z986⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5280,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2385 45),Z6060,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z292,(R Z3316 u124 124),Z6952,Z292⟩,⟨(R Z1171 u24 24),Z4618,Z7781,(R Z1171 u24 24)⟩,⟨Z1854,(R (R Z5428 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2532 49),Z6252,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z519,Z3632,Z7165,Z519⟩,⟨Z1359,(R (R (R Z4963 u60 60) u76 76) u124 124),Z1359,Z1359⟩,⟨(R u109 Z2110 109),Z5654,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2726 113),Z6518,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z768,Z3855,Z7364,Z768⟩,⟨(R u93 Z1487 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2246,Z5842,Z2246,Z2246⟩,⟨(R Z2863 u24 24),Z6680,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3199,Z6847,(R u65 Z115 65)⟩,⟨(R u88 Z1021 88),Z4258,(R Z7710 u104 104),(R u88 Z1021 88)⟩,⟨Z1756,Z5320,Z1756,Z1756⟩,⟨(R u16 Z2454 16),Z6096,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u103 Z345 103),Z3412,Z6992,(R u103 Z345 103)⟩,⟨(R u88 Z1231 88),Z4716,(R Z7806 u104 104),(R u88 Z1231 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5490,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2579 49),Z6350,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z560 u76 76),Z3690,Z7243,(R Z560 u76 76)⟩,⟨Z1393,(R Z4991 u76 76),Z1393,Z1393⟩,⟨Z2166,Z5704,Z2166,Z2166⟩,⟨Z2768,Z6556,Z2768,Z2768⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z3883,(R Z7493 u104 104),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1506 29),Z5134,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5872 u60 60) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u49 Z2895 49),Z6721,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2989,Z6759,(R u65 Z23 65)⟩,⟨Z906,(R (R (R Z4110 u60 60) u76 76) u124 124),(R Z7543 u104 104),Z906⟩,⟨(R u29 Z1566 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2323 109),Z5992,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z177,Z3260,Z6869,Z177⟩,⟨(R u93 Z1077 93),Z4366,Z7740,(R u93 Z1077 93)⟩,⟨Z1815,Z5377,Z1815,Z1815⟩,⟨(R u49 Z2502 49),Z6158,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3501,Z7030,(R u65 Z446 65)⟩,⟨Z1307,(R Z4919 u76 76),Z1307,Z1307⟩,⟨(R Z1972 u104 104),(R (R Z5569 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2644,Z6400,Z2644,Z2644⟩⟩,⟨⟨Z581,Z3774,Z7275,Z581⟩,⟨Z1416,(R Z5024 u76 76),Z1416,Z1416⟩,⟨Z2199,Z5759,Z2199,Z2199⟩,⟨Z2802,(R Z6610 u104 104),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3023 u60 60),Z6799,(R u1 Z40 1)⟩,⟨Z958,Z4162,(R Z7606 u104 104),Z958⟩,⟨(R u88 Z1637 88),Z5242,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2357 109),Z6024,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z247,Z3294,Z6908,Z247⟩,⟨(R u88 Z1134 88),Z4564,Z7758,(R u88 Z1134 88)⟩,⟨Z1833,Z5407,Z1833,Z1833⟩,⟨(R u113 Z2519 113),Z6212,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z492,Z3581,Z7092,Z492⟩,⟨Z1345,(R Z4940 u76 76),Z1345,Z1345⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5614 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2677,Z6440,Z2677,Z2677⟩⟩,⟨⟨Z715,Z3829,(R Z7345 u104 104),Z715⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5055 u60 60) u76 76) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2232,Z5802,Z2232,Z2232⟩,⟨Z2835,Z6652,Z2835,Z2835⟩⟩⟩,⟨⟨⟨Z87,(R u109 (R u93 Z3141 93) 109),Z6832,Z87⟩,⟨Z992,Z4206,Z7695,Z992⟩,⟨Z1725,Z5292,Z1725,Z1725⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6068,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3326,Z6961,(R Z296 u72 72)⟩,⟨(R u88 Z1177 88),Z4694,Z7786,(R u88 Z1177 88)⟩,⟨Z1864,Z5449,Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R Z6264 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z531,Z3639,(R Z7180 u104 104),Z531⟩,⟨Z1370,(R Z4968 u76 76),Z1370,Z1370⟩,⟨(R u109 Z2122 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2737,Z6532,Z2737,Z2737⟩⟩,⟨⟨(R Z774 u80 80),Z3866,(R Z7371 u104 104),(R Z774 u80 80)⟩,⟨(R u93 Z1491 93),Z5093,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2253,(R (R Z5850 u60 60) u124 124),Z2253,Z2253⟩,⟨Z2867,Z6690,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3207,Z6851,(R u65 Z125 65)⟩,⟨Z1025,Z4277,Z7715,Z1025⟩,⟨Z1762,Z5340,Z1762,Z1762⟩,⟨(R Z2482 u104 104),Z6120,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3422,Z6996,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u88 Z1238 88),(R (R Z4724 u60 60) u124 124),(R Z7810 u104 104),(R u88 Z1238 88)⟩,⟨Z1935,Z5502,Z1935,Z1935⟩,⟨(R u49 Z2589 49),Z6362,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z564,Z3719,(R Z7249 u104 104),Z564⟩,⟨Z1400,(R Z5002 u76 76),Z1400,Z1400⟩,⟨Z2175,Z5716,Z2175,Z2175⟩,⟨Z2774,Z6566,Z2774,Z2774⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4052 u76 76),(R Z7514 u104 104),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1510 29),Z5143,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2297 45),Z5950,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2928 113),Z6726,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2952,Z6737,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4070 u76 76),(R Z7523 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z5155,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2312 45),Z5962,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3228,(R Z6857 u104 104),(R u65 Z130 65)⟩,⟨Z1030,(R (R Z4304 u60 60) u124 124),Z7724,Z1030⟩,⟨(R Z1787 u39 39),(R (R Z5349 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6136,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3451,(R Z7009 u104 104),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R Z4904 u76 76),Z7820,(R u88 (R Z1250 u72 72) 88)⟩,⟨Z1941,Z5527,Z1941,Z1941⟩,⟨(R u113 Z2604 113),(R Z6372 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3730,Z7259,(R u16 Z570 16)⟩,⟨Z1405,(R (R (R Z5009 u60 60) u76 76) u124 124),Z1405,Z1405⟩,⟨Z2180,(R (R Z5740 u60 60) u124 124),Z2180,Z2180⟩,⟨Z2779,Z6580,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2996 u124 124),Z6770,(R u65 Z28 65)⟩,⟨Z928,(R Z4118 u76 76),Z7559,Z928⟩,⟨(R u93 Z1582 93),Z5204,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2329,Z6002,Z2329,Z2329⟩⟩,⟨⟨(R Z191 u76 76),Z3267,Z6875,(R Z191 u76 76)⟩,⟨(R Z1116 u24 24),Z4454,(R Z7745 u104 104),(R Z1116 u24 24)⟩,⟨Z1822,Z5383,Z1822,Z1822⟩,⟨(R u113 Z2508 113),Z6172,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z463,Z3527,Z7062,Z463⟩,⟨Z1322,(R Z4924 u76 76),Z1322,Z1322⟩,⟨(R u103 Z2015 103),(R (R Z5584 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2652 u60 60),Z6416,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z618,Z3799,Z7282,Z618⟩,⟨Z1425,(R (R (R Z5039 u60 60) u76 76) u124 124),Z1425,Z1425⟩,⟨Z2218,(R (R Z5780 u60 60) u124 124),Z2218,Z2218⟩,⟨Z2815,(R Z6624 u104 104),Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3043,Z6805,(R u1 Z45 1)⟩,⟨Z971,Z4176,Z7612,Z971⟩,⟨(R u88 Z1650 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2362 109),Z6034,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3305,Z6921,(R u8 Z262 8)⟩,⟨Z1140,(R (R Z4579 u60 60) u124 124),(R Z7772 u104 104),Z1140⟩,⟨Z1838,(R (R Z5412 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2525 49),Z6222,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3591,(R Z7120 u104 104),(R Z507 u76 76)⟩,⟨Z1350,(R (R (R Z4949 u60 60) u76 76) u124 124),Z1350,Z1350⟩,⟨(R u8 Z2046 8),(R (R Z5644 u60 60) u124 124),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u49 Z2682 49),(R Z6502 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z720 u80 80),Z3847,Z7353,(R Z720 u80 80)⟩,⟨(R u29 Z1470 29),Z5062,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2238,(R (R Z5811 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2845,Z6664,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3169,Z6839,(R u1 Z92 1)⟩,⟨Z1003,(R (R Z4242 u60 60) u124 124),Z7703,Z1003⟩,⟨Z1736,Z5305,Z1736,Z1736⟩,⟨(R u109 Z2421 109),Z6080,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3351,Z6983,(R u8 Z308 8)⟩,⟨(R u88 Z1183 88),Z4702,(R Z7797 u104 104),(R u88 Z1183 88)⟩,⟨(R Z1869 u104 104),Z5472,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2557 113),Z6276,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z550,Z3649,Z7209,Z550⟩,⟨Z1383,(R (R (R Z4976 u60 60) u76 76) u124 124),Z1383,Z1383⟩,⟨Z2150,Z5694,Z2150,Z2150⟩,⟨Z2750,Z6542,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z781 16),Z3876,Z7383,(R u16 Z781 16)⟩,⟨(R u93 Z1496 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2267 u60 60),Z5865,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u88 Z2875 88),Z6704,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2968 u60 60),Z6747,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4088 u76 76),(R Z7531 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z5163,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),Z5974,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u8 Z147 8),Z3235,(R Z6861 u104 104),(R u8 Z147 8)⟩,⟨Z1035,Z4334,Z7731,Z1035⟩,⟨(R u103 Z1796 103),Z5357,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2493 49),Z6144,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3489,(R Z7013 u104 104),(R (R u8 Z376 8) u24 24)⟩,⟨(R u29 Z1255 29),(R Z4910 u76 76),Z7834,(R u29 Z1255 29)⟩,⟨Z1950,Z5544,Z1950,Z1950⟩,⟨(R u113 Z2614 113),Z6380,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z574,Z3758,(R Z7265 u104 104),Z574⟩,⟨Z1409,(R Z5014 u76 76),Z1409,Z1409⟩,⟨Z2185,Z5745,Z2185,Z2185⟩,⟨Z2784,Z6596,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3011,Z6774,(R u65 Z32 65)⟩,⟨Z933,Z4132,Z7583,Z933⟩,⟨(R u93 Z1592 93),Z5217,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2333 45),Z6010,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3274,Z6880,(R u1 Z195 1)⟩,⟨(R u88 Z1122 88),(R (R Z4503 u60 60) u124 124),Z7749,(R u88 Z1122 88)⟩,⟨Z1826,Z5388,Z1826,Z1826⟩,⟨(R u113 Z2512 113),Z6192,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z478,Z3536,Z7085,Z478⟩,⟨Z1333,(R Z4932 u76 76),Z1333,Z1333⟩,⟨(R u103 Z2021 103),Z5592,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2664,Z6426,Z2664,Z2664⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3818,Z7313,(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1437 u60 60),(R Z5047 u76 76),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2222,Z5785,Z2222,Z2222⟩,⟨Z2822,Z6632,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3048 u124 124),Z6811,(R u65 Z65 65)⟩,⟨Z983,Z4182,Z7629,Z983⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5265 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2381,Z6050,Z2381,Z2381⟩⟩,⟨⟨Z282,(R Z3312 u124 124),Z6948,Z282⟩,⟨Z1167,Z4608,Z7776,Z1167⟩,⟨Z1848,(R (R Z5416 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2529 49),Z6232,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3614,(R Z7149 u104 104),(R Z511 u76 76)⟩,⟨Z1356,(R Z4959 u76 76),Z1356,Z1356⟩,⟨(R Z2051 u39 39),(R (R Z5650 u60 60) u124 124),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2714 113),Z6512,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z729 16),Z3852,Z7360,(R u16 Z729 16)⟩,⟨(R u93 Z1484 93),Z5077,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,Z5816,Z2242,Z2242⟩,⟨Z2852,Z6672,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3183,Z6843,(R u1 Z102 1)⟩,⟨(R Z1015 u24 24),Z4253,(R Z7707 u104 104),(R Z1015 u24 24)⟩,⟨Z1751,(R (R Z5311 u60 60) u124 124),Z1751,Z1751⟩,⟨Z2435,Z6090,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z341 103),Z3359,Z6987,(R u103 Z341 103)⟩,⟨Z1193,(R (R Z4710 u60 60) u124 124),(R Z7802 u104 104),Z1193⟩,⟨(R u109 Z1905 109),Z5479,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),Z6286,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z557,Z3675,(R Z7240 u104 104),Z557⟩,⟨Z1390,(R Z4981 u76 76),Z1390,Z1390⟩,⟨Z2159,Z5700,Z2159,Z2159⟩,⟨Z2757,Z6550,Z2757,Z2757⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3880,Z7391,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1501 29),Z5123,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2273,(R (R Z5869 u60 60) u124 124),Z2273,Z2273⟩,⟨(R u88 Z2884 88),Z6717,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2978,(R Z6756 u104 104),(R u65 Z20 65)⟩,⟨Z883,(R Z4104 u76 76),(R Z7540 u104 104),Z883⟩,⟨(R u29 Z1555 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2320 109),Z5986,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3246,Z6866,(R u8 Z160 8)⟩,⟨(R u29 Z1057 29),Z4356,Z7736,(R u29 Z1057 29)⟩,⟨(R u103 Z1808 103),Z5373,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2498 49),Z6152,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3496,Z7022,(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),(R Z4916 u76 76),Z7845,(R u93 Z1292 93)⟩,⟨Z1968,Z5554,Z1968,Z1968⟩,⟨Z2626,Z6388,Z2626,Z2626⟩⟩,⟨⟨(R u16 Z578 16),Z3765,(R Z7270 u104 104),(R u16 Z578 16)⟩,⟨Z1413,(R Z5019 u76 76),Z1413,Z1413⟩,⟨Z2189,(R (R Z5751 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2789,(R Z6604 u104 104),Z2789,Z2789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3020 u60 60),Z6793,(R u1 Z37 1)⟩,⟨Z953,Z4152,(R Z7597 u104 104),Z953⟩,⟨Z1606,Z5230,Z1606,Z1606⟩,⟨(R u45 Z2337 45),Z6018,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3284,Z6890,(R u65 Z232 65)⟩,⟨Z1131,(R (R Z4542 u60 60) u124 124),Z7754,Z1131⟩,⟨Z1830,(R (R Z5400 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2516 113),(R Z6204 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z483,Z3566,Z7089,Z483⟩,⟨Z1341,(R Z4936 u76 76),Z1341,Z1341⟩,⟨(R (R u103 Z2025 103) u104 104),Z5603,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2673,Z6434,Z2673,Z2673⟩⟩,⟨⟨(R u16 Z682 16),Z3825,(R Z7324 u104 104),(R u16 Z682 16)⟩,⟨Z1441,(R Z5052 u76 76),Z1441,Z1441⟩,⟨Z2229,Z5798,Z2229,Z2229⟩,⟨(R u103 Z2830 103),Z6640,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3105,Z6829,(R u65 Z69 65)⟩,⟨Z988,Z4194,Z7691,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5281,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2394 45),Z6062,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z293,Z3317,Z6954,Z293⟩,⟨(R Z1172 u24 24),Z4649,Z7782,(R Z1172 u24 24)⟩,⟨Z1858,Z5434,Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6254,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z522,Z3633,Z7166,Z522⟩,⟨Z1360,(R Z4964 u76 76),Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z5656,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2731,Z6520,Z2731,Z2731⟩⟩,⟨⟨(R Z771 u80 80),Z3856,Z7368,(R Z771 u80 80)⟩,⟨(R u93 Z1488 93),Z5088,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2247,(R (R Z5844 u60 60) u124 124),Z2247,Z2247⟩,⟨(R Z2864 u24 24),Z6682,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3202,(R Z6848 u104 104),(R u65 Z116 65)⟩,⟨(R u88 Z1022 88),Z4262,(R Z7711 u104 104),(R u88 Z1022 88)⟩,⟨Z1759,Z5322,Z1759,Z1759⟩,⟨Z2456,Z6100,Z2456,Z2456⟩⟩,⟨⟨(R u103 Z346 103),Z3413,(R Z6993 u104 104),(R u103 Z346 103)⟩,⟨(R u88 Z1232 88),Z4720,(R Z7807 u104 104),(R u88 Z1232 88)⟩,⟨Z1924,Z5499,Z1924,Z1924⟩,⟨(R u49 Z2586 49),Z6352,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z561 u76 76),Z3691,Z7245,(R Z561 u76 76)⟩,⟨Z1394,(R Z4992 u76 76),Z1394,Z1394⟩,⟨Z2170,(R (R Z5705 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2770,Z6560,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z789 16),Z3884,Z7494,(R u16 Z789 16)⟩,⟨(R u29 Z1507 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5874,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u49 Z2908 49),(R Z6723 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2990,Z6763,(R u65 Z24 65)⟩,⟨Z907,(R (R (R Z4111 u60 60) u76 76) u124 124),(R Z7544 u104 104),Z907⟩,⟨(R u29 Z1568 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2324 109),Z5994,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z183,Z3261,Z6871,Z183⟩,⟨(R u93 Z1083 93),Z4386,(R Z7741 u104 104),(R u93 Z1083 93)⟩,⟨Z1818,Z5378,Z1818,Z1818⟩,⟨(R u49 Z2503 49),Z6164,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3503,Z7039,(R u65 Z447 65)⟩,⟨Z1309,(R Z4920 u76 76),Z1309,Z1309⟩,⟨(R Z1973 u104 104),(R (R Z5578 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2647,Z6406,Z2647,Z2647⟩⟩,⟨⟨(R u16 Z582 16),Z3793,Z7276,(R u16 Z582 16)⟩,⟨Z1418,(R Z5025 u76 76),Z1418,Z1418⟩,⟨Z2205,Z5760,Z2205,Z2205⟩,⟨(R Z2808 u39 39),(R Z6612 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3024 u60 60),Z6800,(R u1 Z41 1)⟩,⟨Z959,Z4165,(R Z7607 u104 104),Z959⟩,⟨(R u88 Z1641 88),(R (R Z5244 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2358 109),Z6026,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u8 Z249 8),Z3298,(R Z6909 u104 104),(R u8 Z249 8)⟩,⟨(R u88 Z1135 88),Z4566,Z7761,(R u88 Z1135 88)⟩,⟨Z1834,Z5408,Z1834,Z1834⟩,⟨(R u113 Z2521 113),Z6214,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z502,Z3582,Z7093,Z502⟩,⟨Z1346,(R Z4941 u76 76),Z1346,Z1346⟩,⟨(R u103 Z2029 103),Z5616,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2678 u124 124),Z6444,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z716,Z3830,Z7348,Z716⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5056 u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2233,Z5807,Z2233,Z2233⟩,⟨Z2840,Z6654,Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z88,(R u109 (R u93 Z3147 93) 109),Z6833,Z88⟩,⟨Z993,Z4212,Z7696,Z993⟩,⟨Z1729,(R (R Z5295 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u109 Z2411 109),(R Z6070 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3327,(R Z6963 u104 104),(R Z297 u72 72)⟩,⟨(R u88 Z1179 88),Z4696,Z7789,(R u88 Z1179 88)⟩,⟨(R Z1865 u104 104),Z5455,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2553 113),Z6266,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z533,Z3641,Z7182,Z533⟩,⟨Z1375,(R Z4969 u76 76),Z1375,Z1375⟩,⟨(R u109 Z2128 109),Z5671,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2742,Z6534,Z2742,Z2742⟩⟩,⟨⟨Z776,Z3868,(R Z7372 u104 104),Z776⟩,⟨(R u93 Z1492 93),Z5098,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2255,(R (R Z5854 u60 60) u124 124),Z2255,Z2255⟩,⟨Z2868,Z6692,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3208,Z6853,(R u65 Z126 65)⟩,⟨(R u88 Z1026 88),Z4280,Z7718,(R u88 Z1026 88)⟩,⟨Z1763,Z5342,Z1763,Z1763⟩,⟨(R (R Z2483 u80 80) u104 104),Z6126,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u8 Z357 8),Z3424,(R Z7001 u104 104),(R u8 Z357 8)⟩,⟨(R u88 Z1240 88),(R (R Z4726 u60 60) u124 124),(R Z7811 u104 104),(R u88 Z1240 88)⟩,⟨Z1936,Z5505,Z1936,Z1936⟩,⟨(R u49 Z2590 49),Z6364,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z566 16),Z3722,Z7251,(R u16 Z566 16)⟩,⟨Z1401,(R Z5003 u76 76),Z1401,Z1401⟩,⟨Z2176,Z5720,Z2176,Z2176⟩,⟨Z2775,Z6568,Z2775,Z2775⟩⟩,⟨⟨(R u16 Z793 16),(R Z4054 u76 76),Z7515,(R u16 Z793 16)⟩,⟨(R u93 Z1527 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),Z5954,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2933 113),Z6729,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2953,Z6742,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4074 u76 76),Z7524,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),Z5160,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2313 109),Z5964,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z139,Z3229,(R Z6858 u104 104),Z139⟩,⟨(R u88 Z1032 88),Z4308,Z7725,(R u88 Z1032 88)⟩,⟨(R Z1788 u39 39),Z5351,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2490 49),(R Z6138 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3455,(R Z7010 u104 104),(R u8 Z366 8)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4905 u76 76),Z7822,(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1943,(R (R Z5529 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6374,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3732,Z7260,(R u16 Z571 16)⟩,⟨Z1406,(R Z5010 u76 76),Z1406,Z1406⟩,⟨Z2182,Z5742,Z2182,Z2182⟩,⟨Z2781,Z6584,Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2997,(R Z6771 u104 104),(R u65 Z29 65)⟩,⟨Z930,Z4124,(R Z7580 u104 104),Z930⟩,⟨(R u93 Z1583 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2330 45),Z6004,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3268,Z6876,(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1117 u24 24),(R (R Z4458 u60 60) u124 124),(R Z7746 u104 104),(R Z1117 u24 24)⟩,⟨Z1823,Z5385,Z1823,Z1823⟩,⟨(R u113 Z2509 113),Z6180,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z471,Z3528,Z7066,Z471⟩,⟨Z1323,(R Z4925 u76 76),Z1323,Z1323⟩,⟨(R u103 Z2016 103),(R (R Z5585 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2653 u60 60),(R Z6420 u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3800,Z7285,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1427,(R Z5040 u76 76),Z1427,Z1427⟩,⟨Z2219,Z5782,Z2219,Z2219⟩,⟨(R u103 Z2816 103),(R Z6626 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3044,Z6807,(R u65 Z62 65)⟩,⟨Z972,(R (R Z4178 u60 60) u124 124),Z7618,Z972⟩,⟨(R Z1655 u80 80),Z5256,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2363 109),Z6036,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3306,(R Z6924 u104 104),(R u8 Z263 8)⟩,⟨Z1146,(R (R Z4580 u60 60) u124 124),(R Z7773 u104 104),Z1146⟩,⟨Z1843,Z5413,Z1843,Z1843⟩,⟨(R u49 Z2526 49),Z6224,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3594,(R Z7137 u104 104),(R Z508 u76 76)⟩,⟨Z1353,(R Z4952 u76 76),Z1353,Z1353⟩,⟨(R u8 Z2048 8),Z5645,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u49 Z2694 49),(R Z6504 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z721 u80 80),Z3848,(R Z7354 u104 104),(R Z721 u80 80)⟩,⟨(R u29 Z1474 29),Z5068,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,Z5813,Z2239,Z2239⟩,⟨Z2846,Z6666,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3176,(R Z6840 u104 104),(R u1 Z99 1)⟩,⟨Z1004,(R (R Z4243 u60 60) u124 124),Z7704,Z1004⟩,⟨Z1737,(R (R Z5307 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6082,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z314,Z3352,(R Z6984 u104 104),Z314⟩,⟨(R u88 Z1184 88),Z4704,(R Z7798 u104 104),(R u88 Z1184 88)⟩,⟨(R Z1870 u104 104),Z5474,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2558 113),Z6280,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z551,Z3651,(R Z7219 u104 104),Z551⟩,⟨Z1386,(R Z4977 u76 76),Z1386,Z1386⟩,⟨Z2151,(R (R Z5695 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2754,Z6544,Z2754,Z2754⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3877,Z7386,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1497 93),Z5117,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2268 u60 60),(R (R Z5866 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2877,Z6708,Z2877,Z2877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2969 u60 60),Z6751,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4094 u76 76),Z7532,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2317 109),Z5976,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u8 Z153 8),Z3237,(R Z6862 u104 104),(R u8 Z153 8)⟩,⟨Z1039,Z4336,(R Z7733 u104 104),Z1039⟩,⟨(R u103 Z1797 103),(R (R Z5360 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2494 49),Z6146,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z406,Z3491,(R Z7015 u104 104),Z406⟩,⟨(R u93 Z1281 93),(R Z4911 u76 76),Z7835,(R u93 Z1281 93)⟩,⟨Z1956,Z5545,Z1956,Z1956⟩,⟨(R u113 Z2615 113),Z6382,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z575,Z3759,(R Z7266 u104 104),Z575⟩,⟨Z1410,(R Z5015 u76 76),Z1410,Z1410⟩,⟨Z2186,Z5746,Z2186,Z2186⟩,⟨Z2785,Z6598,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3012,Z6775,(R u65 Z34 65)⟩,⟨Z934,Z4134,Z7587,Z934⟩,⟨(R u93 Z1593 93),Z5218,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2334 45),Z6012,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3278,Z6882,(R u65 Z221 65)⟩,⟨(R u88 Z1124 88),Z4510,Z7751,(R u88 Z1124 88)⟩,⟨Z1827,Z5389,Z1827,Z1827⟩,⟨(R u113 Z2513 113),Z6194,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z480,Z3540,Z7086,Z480⟩,⟨Z1335,(R Z4933 u76 76),Z1335,Z1335⟩,⟨(R u103 Z2022 103),Z5593,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2666,Z6428,Z2666,Z2666⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3821,Z7314,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1438 u60 60),(R (R (R Z5048 u60 60) u76 76) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2223,(R (R Z5786 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u103 Z2823 103),Z6634,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3049 u124 124),Z6812,(R u65 Z66 65)⟩,⟨Z984,Z4184,Z7688,Z984⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5274 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,Z6052,Z2382,Z2382⟩⟩,⟨⟨Z290,(R Z3313 u124 124),Z6949,Z290⟩,⟨(R Z1169 u24 24),(R (R Z4612 u60 60) u124 124),Z7777,(R Z1169 u24 24)⟩,⟨Z1852,Z5417,Z1852,Z1852⟩,⟨(R u49 Z2530 49),Z6240,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z512,Z3615,(R Z7150 u104 104),Z512⟩,⟨Z1357,(R Z4961 u76 76),Z1357,Z1357⟩,⟨(R u45 Z2084 45),(R (R Z5651 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2719 113),Z6514,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z741,Z3853,Z7361,Z741⟩,⟨(R u93 Z1485 93),Z5079,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,(R (R Z5840 u60 60) u124 124),Z2243,Z2243⟩,⟨Z2854,Z6674,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3195,Z6845,(R u1 Z103 1)⟩,⟨(R u88 Z1016 88),Z4254,(R Z7708 u104 104),(R u88 Z1016 88)⟩,⟨Z1754,Z5317,Z1754,Z1754⟩,⟨Z2452,Z6092,Z2452,Z2452⟩⟩,⟨⟨(R u103 Z342 103),Z3385,Z6989,(R u103 Z342 103)⟩,⟨(R u88 Z1228 88),(R (R Z4711 u60 60) u124 124),(R Z7803 u104 104),(R u88 Z1228 88)⟩,⟨(R u109 Z1906 109),Z5480,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),Z6288,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z558,Z3677,Z7241,Z558⟩,⟨Z1391,(R Z4986 u76 76),Z1391,Z1391⟩,⟨Z2164,Z5701,Z2164,Z2164⟩,⟨Z2762,Z6552,Z2762,Z2762⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3881,Z7394,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1504 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2279,(R (R Z5870 u60 60) u124 124),Z2279,Z2279⟩,⟨(R Z2887 u104 104),Z6718,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2979,Z6757,(R u65 Z21 65)⟩,⟨Z894,(R Z4108 u76 76),(R Z7541 u104 104),Z894⟩,⟨(R u29 Z1557 29),Z5188,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2321 109),Z5988,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z161,Z3258,Z6867,Z161⟩,⟨(R u93 Z1070 93),(R (R Z4358 u60 60) u124 124),Z7738,(R u93 Z1070 93)⟩,⟨(R u103 Z1809 103),Z5375,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2499 49),Z6154,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3498,Z7028,(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),(R Z4917 u76 76),Z7848,(R u93 Z1293 93)⟩,⟨Z1969,(R (R Z5556 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2628,Z6392,Z2628,Z2628⟩⟩,⟨⟨Z579,Z3767,(R Z7271 u104 104),Z579⟩,⟨Z1414,(R Z5020 u76 76),Z1414,Z1414⟩,⟨Z2197,Z5754,Z2197,Z2197⟩,⟨Z2791,(R Z6606 u104 104),Z2791,Z2791⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3021 u60 60),Z6795,(R u1 Z38 1)⟩,⟨Z954,Z4154,Z7604,Z954⟩,⟨(R u16 Z1625 16),(R (R Z5232 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2339 45),Z6020,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3292,Z6903,(R u65 Z233 65)⟩,⟨(R u88 Z1132 88),(R (R Z4543 u60 60) u124 124),Z7756,(R u88 Z1132 88)⟩,⟨Z1831,Z5401,Z1831,Z1831⟩,⟨(R u113 Z2517 113),Z6208,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z485,Z3572,Z7090,Z485⟩,⟨Z1343,(R Z4937 u76 76),Z1343,Z1343⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5605 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2675 u124 124),Z6436,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z696,Z3826,Z7331,Z696⟩,⟨Z1444,(R Z5053 u76 76),Z1444,Z1444⟩,⟨Z2230,(R (R Z5799 u60 60) u124 124),Z2230,Z2230⟩,⟨(R u103 Z2832 103),Z6644,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u45 (R u29 Z3115 29) 45),Z6830,(R u65 Z70 65)⟩,⟨Z989,Z4196,Z7692,Z989⟩,⟨Z1712,(R (R Z5282 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u45 Z2398 45),Z6064,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3318,Z6958,(R Z294 u72 72)⟩,⟨(R Z1173 u24 24),(R (R Z4662 u60 60) u124 124),Z7784,(R Z1173 u24 24)⟩,⟨Z1859,Z5438,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6256,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z524,Z3635,Z7169,Z524⟩,⟨Z1368,(R Z4965 u76 76),Z1368,Z1368⟩,⟨(R u109 Z2116 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2734,Z6524,Z2734,Z2734⟩⟩,⟨⟨(R Z772 u80 80),Z3857,Z7369,(R Z772 u80 80)⟩,⟨(R u93 Z1489 93),Z5091,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2249,(R (R Z5847 u60 60) u124 124),Z2249,Z2249⟩,⟨(R Z2865 u24 24),Z6684,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3205,Z6849,(R u65 Z117 65)⟩,⟨Z1023,Z4274,Z7712,Z1023⟩,⟨Z1760,Z5330,Z1760,Z1760⟩,⟨Z2467,Z6102,Z2467,Z2467⟩⟩,⟨⟨(R Z347 u72 72),Z3417,Z6994,(R Z347 u72 72)⟩,⟨(R u88 Z1234 88),(R (R Z4722 u60 60) u124 124),(R Z7808 u104 104),(R u88 Z1234 88)⟩,⟨Z1925,(R (R Z5500 u60 60) u124 124),Z1925,Z1925⟩,⟨(R u49 Z2587 49),Z6358,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z562 u76 76),Z3697,Z7247,(R Z562 u76 76)⟩,⟨Z1395,(R Z4997 u76 76),Z1395,Z1395⟩,⟨Z2171,(R (R Z5706 u60 60) u124 124),Z2171,Z2171⟩,⟨Z2771,Z6562,Z2771,Z2771⟩⟩,⟨⟨(R u16 Z790 16),Z3885,Z7495,(R u16 Z790 16)⟩,⟨(R u29 Z1508 29),Z5138,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5922 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u113 Z2921 113),Z6724,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2993 u124 124),Z6766,(R u65 Z25 65)⟩,⟨Z920,(R (R (R Z4112 u60 60) u76 76) u124 124),(R Z7545 u104 104),Z920⟩,⟨(R u29 Z1569 29),Z5197,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2325 109),Z5996,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3263,Z6872,(R (R Z188 u72 72) u76 76)⟩,⟨Z1091,(R (R Z4410 u60 60) u124 124),(R Z7742 u104 104),Z1091⟩,⟨Z1819,(R (R Z5379 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2505 49),Z6166,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3505,Z7054,(R u65 Z452 65)⟩,⟨Z1310,(R Z4921 u76 76),Z1310,Z1310⟩,⟨(R Z1974 u104 104),Z5579,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2649 u60 60),Z6408,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u16 Z583 16),Z3794,Z7278,(R u16 Z583 16)⟩,⟨Z1419,(R (R (R Z5026 u60 60) u76 76) u124 124),Z1419,Z1419⟩,⟨Z2209,Z5770,Z2209,Z2209⟩,⟨Z2809,(R Z6616 u104 104),Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3037,Z6801,(R u1 Z42 1)⟩,⟨Z960,Z4170,(R Z7609 u104 104),Z960⟩,⟨(R u88 Z1643 88),Z5249,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2359 109),Z6028,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z251 8),Z3299,Z6911,(R u8 Z251 8)⟩,⟨(R u88 Z1136 88),Z4576,(R Z7769 u104 104),(R u88 Z1136 88)⟩,⟨Z1835,(R (R Z5409 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2522,Z6216,Z2522,Z2522⟩⟩,⟨⟨Z503,Z3585,Z7094,Z503⟩,⟨Z1347,(R Z4942 u76 76),Z1347,Z1347⟩,⟨(R u8 Z2043 8),(R (R Z5622 u60 60) u124 124),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2679 u124 124),Z6448,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z717,Z3842,Z7349,Z717⟩,⟨(R (R Z1464 u76 76) u124 124),Z5057,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2235,(R (R Z5808 u60 60) u124 124),Z2235,Z2235⟩,⟨Z2841,Z6656,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 (R u93 Z3150 93) 109),Z6834,(R u1 Z89 1)⟩,⟨Z997,Z4229,(R Z7697 u104 104),Z997⟩,⟨Z1733,(R (R Z5300 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u109 Z2412 109),(R Z6072 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z298,Z3328,Z6964,Z298⟩,⟨(R u88 Z1180 88),(R (R Z4698 u60 60) u124 124),Z7790,(R u88 Z1180 88)⟩,⟨(R Z1866 u104 104),(R (R Z5461 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2554 113),Z6268,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z534,Z3642,Z7183,Z534⟩,⟨Z1378,(R Z4972 u76 76),Z1378,Z1378⟩,⟨Z2133,Z5674,Z2133,Z2133⟩,⟨Z2743,Z6536,Z2743,Z2743⟩⟩,⟨⟨(R u16 Z778 16),Z3873,(R Z7374 u104 104),(R u16 Z778 16)⟩,⟨(R u93 Z1493 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2257,(R (R Z5857 u60 60) u124 124),Z2257,Z2257⟩,⟨(R u88 Z2870 88),Z6694,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3209,Z6854,(R u65 Z127 65)⟩,⟨(R u88 Z1027 88),Z4288,Z7720,(R u88 Z1027 88)⟩,⟨Z1765,Z5345,Z1765,Z1765⟩,⟨(R Z2484 u80 80),Z6128,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3427,Z7002,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u88 Z1242 88),(R (R Z4727 u60 60) u124 124),(R Z7815 u104 104),(R u88 Z1242 88)⟩,⟨Z1937,Z5508,Z1937,Z1937⟩,⟨(R u49 Z2591 49),Z6366,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z567,Z3725,Z7255,Z567⟩,⟨Z1402,(R Z5006 u76 76),Z1402,Z1402⟩,⟨Z2177,(R (R Z5722 u60 60) u124 124),Z2177,Z2177⟩,⟨Z2776,(R Z6572 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4056 u76 76),Z7516,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1528 93),Z5148,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2301 45),Z5956,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u113 Z2934 113),Z6730,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2965,Z6743,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4078 u76 76),Z7525,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),Z5161,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z5966,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z141,Z3233,(R Z6859 u104 104),Z141⟩,⟨(R u88 Z1033 88),Z4310,Z7727,(R u88 Z1033 88)⟩,⟨Z1789,Z5353,Z1789,Z1789⟩,⟨(R u49 Z2491 49),(R Z6140 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3458,(R Z7011 u104 104),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u88 (R Z1252 u72 72) 88),(R Z4906 u76 76),Z7825,(R u88 (R Z1252 u72 72) 88)⟩,⟨Z1947,Z5537,Z1947,Z1947⟩,⟨(R u113 Z2612 113),Z6376,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3739,Z7263,(R u16 Z572 16)⟩,⟨Z1407,(R Z5011 u76 76),Z1407,Z1407⟩,⟨Z2183,Z5743,Z2183,Z2183⟩,⟨Z2782,Z6588,Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2998 u124 124),Z6772,(R u65 Z30 65)⟩,⟨Z931,Z4128,Z7581,Z931⟩,⟨(R u93 Z1590 93),Z5210,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),Z6006,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3272,Z6877,(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1119 u24 24),Z4474,(R Z7747 u104 104),(R Z1119 u24 24)⟩,⟨Z1824,Z5386,Z1824,Z1824⟩,⟨(R u113 Z2510 113),Z6182,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z472,Z3530,Z7082,Z472⟩,⟨Z1327,(R Z4926 u76 76),Z1327,Z1327⟩,⟨(R u103 Z2019 103),Z5588,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2654 u60 60),Z6422,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3811,Z7291,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1430,(R (R (R Z5044 u60 60) u76 76) u124 124),Z1430,Z1430⟩,⟨Z2220,(R (R Z5783 u60 60) u124 124),Z2220,Z2220⟩,⟨(R u103 Z2819 103),(R Z6628 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3046 u124 124),Z6809,(R u65 Z63 65)⟩,⟨Z979,(R (R Z4179 u60 60) u124 124),Z7622,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5257,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2364 109),Z6046,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z267,Z3310,Z6925,Z267⟩,⟨Z1148,Z4584,(R Z7774 u104 104),Z1148⟩,⟨Z1846,Z5414,Z1846,Z1846⟩,⟨(R u49 Z2527 49),Z6226,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3595,(R Z7146 u104 104),(R Z509 u76 76)⟩,⟨Z1354,(R Z4953 u76 76),Z1354,Z1354⟩,⟨(R u8 Z2049 8),Z5646,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u113 Z2708 113),Z6508,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z722,Z3849,Z7356,Z722⟩,⟨(R u29 Z1477 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,(R (R Z5814 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2848,Z6668,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3181,Z6841,(R u1 Z100 1)⟩,⟨Z1005,Z4246,(R Z7705 u104 104),Z1005⟩,⟨Z1749,Z5308,Z1749,Z1749⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6084,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3355,Z6985,(R Z326 u39 39)⟩,⟨Z1186,Z4706,(R Z7800 u104 104),Z1186⟩,⟨Z1871,Z5476,Z1871,Z1871⟩,⟨Z2574,Z6282,Z2574,Z2574⟩⟩,⟨⟨Z555,Z3658,Z7220,Z555⟩,⟨Z1388,(R Z4978 u76 76),Z1388,Z1388⟩,⟨Z2152,Z5696,Z2152,Z2152⟩,⟨Z2755,Z6546,Z2755,Z2755⟩⟩,⟨⟨(R u16 Z783 16),Z3878,Z7387,(R u16 Z783 16)⟩,⟨(R u93 Z1498 93),Z5118,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2269,(R (R Z5867 u60 60) u124 124),Z2269,Z2269⟩,⟨(R u88 Z2879 88),Z6712,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2970 u60 60),Z6753,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4100 u76 76),Z7533,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1552,(R (R Z5180 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u109 Z2318 109),Z5978,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u8 Z158 8),Z3242,Z6863,(R u8 Z158 8)⟩,⟨(R u29 Z1044 29),Z4345,Z7734,(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),Z5368,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2496 49),Z6148,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3493,Z7016,(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),(R Z4912 u76 76),Z7842,(R u93 Z1286 93)⟩,⟨Z1957,(R (R Z5548 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u113 Z2616 113),Z6384,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3762,(R Z7267 u104 104),(R u16 Z576 16)⟩,⟨Z1411,(R Z5017 u76 76),Z1411,Z1411⟩,⟨Z2187,(R (R Z5747 u60 60) u124 124),Z2187,Z2187⟩,⟨Z2786,Z6600,Z2786,Z2786⟩⟩⟩,⟨⟨⟨Z35,Z3015,Z6777,Z35⟩,⟨Z936,Z4138,(R Z7589 u104 104),Z936⟩,⟨(R u93 Z1594 93),Z5220,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2335 45),Z6014,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3279,Z6883,(R u65 Z226 65)⟩,⟨(R u88 Z1125 88),Z4534,Z7752,(R u88 Z1125 88)⟩,⟨Z1828,Z5398,Z1828,Z1828⟩,⟨(R u113 Z2514 113),Z6196,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z481,Z3563,(R Z7087 u104 104),Z481⟩,⟨Z1336,(R (R (R Z4934 u60 60) u76 76) u124 124),Z1336,Z1336⟩,⟨(R u103 Z2023 103),Z5594,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2667,Z6430,Z2667,Z2667⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3823,Z7319,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1439 u60 60),(R Z5049 u76 76),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2224,(R (R Z5787 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u103 Z2827 103),Z6636,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3050 u124 124),Z6813,(R u65 Z67 65)⟩,⟨Z985,Z4186,(R Z7689 u104 104),Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5279,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),Z6058,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z291,(R Z3315 u124 124),(R Z6951 u104 104),Z291⟩,⟨(R Z1170 u24 24),Z4616,Z7780,(R Z1170 u24 24)⟩,⟨Z1853,Z5426,Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z6244,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z518,Z3620,Z7158,Z518⟩,⟨Z1358,(R Z4962 u76 76),Z1358,Z1358⟩,⟨Z2107,Z5653,Z2107,Z2107⟩,⟨(R u113 Z2720 113),Z6516,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z767,Z3854,(R Z7362 u104 104),Z767⟩,⟨(R u93 Z1486 93),Z5081,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2244,Z5841,Z2244,Z2244⟩,⟨Z2857,Z6676,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3198,Z6846,(R u1 Z104 1)⟩,⟨(R u88 Z1020 88),Z4256,(R Z7709 u104 104),(R u88 Z1020 88)⟩,⟨Z1755,Z5318,Z1755,Z1755⟩,⟨(R u16 Z2453 16),Z6094,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u103 Z344 103),Z3395,Z6991,(R u103 Z344 103)⟩,⟨(R u88 Z1229 88),(R (R Z4712 u60 60) u124 124),(R Z7805 u104 104),(R u88 Z1229 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5489,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2578 49),Z6292,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z559 u76 76),Z3689,Z7242,(R Z559 u76 76)⟩,⟨Z1392,(R (R (R Z4988 u60 60) u76 76) u124 124),Z1392,Z1392⟩,⟨Z2165,(R (R Z5702 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2763,Z6554,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z787 16),Z3882,Z7490,(R u16 Z787 16)⟩,⟨(R u29 Z1505 29),Z5128,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2290 u76 76),Z5871,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2893,Z6720,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2982,Z6758,(R u65 Z22 65)⟩,⟨Z905,(R (R (R Z4109 u60 60) u76 76) u124 124),(R Z7542 u104 104),Z905⟩,⟨(R u29 Z1564 29),Z5189,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),Z5990,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3259,Z6868,Z165⟩,⟨(R u93 Z1076 93),Z4364,Z7739,(R u93 Z1076 93)⟩,⟨(R u103 Z1810 103),Z5376,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2500 49),Z6156,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3500,Z7029,(R u65 Z441 65)⟩,⟨Z1304,(R (R (R Z4918 u60 60) u76 76) u124 124),Z1304,Z1304⟩,⟨(R Z1971 u104 104),Z5567,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2640,Z6396,Z2640,Z2640⟩⟩,⟨⟨Z580,Z3769,Z7272,Z580⟩,⟨Z1415,(R Z5022 u76 76),Z1415,Z1415⟩,⟨Z2198,Z5757,Z2198,Z2198⟩,⟨Z2796,(R Z6608 u104 104),Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3022 u60 60),(R Z6798 u104 104),(R u1 Z39 1)⟩,⟨Z957,Z4156,(R Z7605 u104 104),Z957⟩,⟨(R Z1628 u24 24),Z5235,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2356 109),Z6022,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z244,Z3293,Z6907,Z244⟩,⟨(R u88 Z1133 88),Z4556,Z7757,(R u88 Z1133 88)⟩,⟨Z1832,(R (R Z5405 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2518 113),Z6210,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z491,Z3575,Z7091,Z491⟩,⟨Z1344,(R Z4939 u76 76),Z1344,Z1344⟩,⟨(R (R u103 Z2027 103) u104 104),Z5611,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2676 u124 124),Z6438,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z714,Z3827,Z7343,Z714⟩,⟨Z1450,(R (R (R Z5054 u60 60) u76 76) u124 124),Z1450,Z1450⟩,⟨Z2231,Z5800,Z2231,Z2231⟩,⟨(R u103 Z2833 103),Z6648,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u45 (R u29 Z3121 29) 45),(R Z6831 u104 104),(R u65 Z71 65)⟩,⟨Z991,Z4198,Z7694,Z991⟩,⟨Z1723,Z5283,Z1723,Z1723⟩,⟨(R u109 Z2409 109),Z6066,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3319,Z6960,(R Z295 u72 72)⟩,⟨(R u88 Z1175 88),Z4689,Z7785,(R u88 Z1175 88)⟩,⟨Z1860,(R (R Z5440 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2551 113),Z6260,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z525,Z3637,Z7177,Z525⟩,⟨Z1369,(R Z4967 u76 76),Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z5666,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2736,Z6528,Z2736,Z2736⟩⟩,⟨⟨(R Z773 u80 80),Z3861,(R Z7370 u104 104),(R Z773 u80 80)⟩,⟨(R u93 Z1490 93),Z5092,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2251,Z5848,Z2251,Z2251⟩,⟨(R Z2866 u24 24),Z6688,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3206,Z6850,(R u65 Z118 65)⟩,⟨Z1024,Z4276,Z7714,Z1024⟩,⟨Z1761,Z5335,Z1761,Z1761⟩,⟨Z2473,Z6114,Z2473,Z2473⟩⟩,⟨⟨(R u8 Z354 8),Z3420,Z6995,(R u8 Z354 8)⟩,⟨(R u88 Z1236 88),(R (R Z4723 u60 60) u124 124),(R Z7809 u104 104),(R u88 Z1236 88)⟩,⟨Z1930,Z5501,Z1930,Z1930⟩,⟨(R u49 Z2588 49),Z6360,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z563 u76 76),Z3710,Z7248,(R Z563 u76 76)⟩,⟨Z1396,(R (R (R Z4999 u60 60) u76 76) u124 124),Z1396,Z1396⟩,⟨Z2174,(R (R Z5714 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2772,Z6564,Z2772,Z2772⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4050 u76 76),Z7496,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1509 29),Z5139,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5938,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u113 Z2927 113),Z6725,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2994 u124 124),Z6768,(R u65 Z26 65)⟩,⟨Z923,(R Z4114 u76 76),Z7546,Z923⟩,⟨(R u93 Z1580 93),Z5198,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2326 109),(R Z5998 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3264,Z6873,(R (R Z189 u72 72) u76 76)⟩,⟨Z1095,Z4418,(R Z7743 u104 104),Z1095⟩,⟨Z1820,Z5380,Z1820,Z1820⟩,⟨(R u113 Z2506 113),Z6168,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z455,Z3506,Z7055,Z455⟩,⟨Z1316,(R Z4922 u76 76),Z1316,Z1316⟩,⟨Z1975,Z5580,Z1975,Z1975⟩,⟨(R Z2650 u60 60),Z6410,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u16 Z584 16),Z3795,Z7280,(R u16 Z584 16)⟩,⟨Z1421,(R Z5027 u76 76),Z1421,Z1421⟩,⟨Z2212,(R (R Z5771 u60 60) u124 124),Z2212,Z2212⟩,⟨(R Z2810 u39 39),(R Z6618 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3038,Z6803,(R u1 Z43 1)⟩,⟨Z962,Z4172,(R Z7610 u104 104),Z962⟩,⟨Z1645,Z5253,Z1645,Z1645⟩,⟨(R u109 Z2360 109),Z6030,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z256,Z3300,Z6912,Z256⟩,⟨(R u88 Z1137 88),(R (R Z4577 u60 60) u124 124),(R Z7770 u104 104),(R u88 Z1137 88)⟩,⟨Z1836,Z5410,Z1836,Z1836⟩,⟨(R u49 Z2523 49),Z6218,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z504,Z3586,(R Z7099 u104 104),Z504⟩,⟨Z1348,(R Z4946 u76 76),Z1348,Z1348⟩,⟨Z2044,(R (R Z5635 u60 60) u124 124),Z2044,Z2044⟩,⟨(R Z2680 u124 124),Z6496,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),Z3843,Z7350,(R Z718 u80 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5059,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2236,Z5809,Z2236,Z2236⟩,⟨Z2842,Z6660,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u109 (R u93 Z3151 93) 109),Z6837,(R u1 Z90 1)⟩,⟨Z998,Z4234,Z7699,Z998⟩,⟨Z1734,Z5303,Z1734,Z1734⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6074,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3333,Z6966,(R Z299 u72 72)⟩,⟨(R u88 Z1181 88),(R (R Z4699 u60 60) u124 124),Z7795,(R u88 Z1181 88)⟩,⟨(R Z1867 u104 104),Z5464,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2555 113),Z6270,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z536,Z3644,Z7187,Z536⟩,⟨Z1380,(R Z4974 u76 76),Z1380,Z1380⟩,⟨Z2136,(R (R Z5677 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2748,(R Z6538 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z3874,(R Z7375 u104 104),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1494 93),Z5104,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2260,(R (R Z5863 u60 60) u124 124),Z2260,Z2260⟩,⟨Z2871,Z6696,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3211,Z6855,(R u65 Z128 65)⟩,⟨(R u88 Z1028 88),Z4298,Z7721,(R u88 Z1028 88)⟩,⟨Z1773,Z5346,Z1773,Z1773⟩,⟨(R (R Z2485 u80 80) u104 104),Z6130,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u8 Z360 8),Z3428,Z7003,(R u8 Z360 8)⟩,⟨(R u88 Z1245 88),(R (R Z4728 u60 60) u124 124),(R Z7817 u104 104),(R u88 Z1245 88)⟩,⟨Z1938,Z5516,Z1938,Z1938⟩,⟨(R u113 Z2602 113),Z6368,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z568,Z3726,Z7256,Z568⟩,⟨Z1403,(R Z5007 u76 76),Z1403,Z1403⟩,⟨Z2178,Z5733,Z2178,Z2178⟩,⟨Z2777,Z6576,Z2777,Z2777⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4058 u76 76),Z7519,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1529 93),Z5153,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2303 45),Z5958,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2942,Z6732,Z2942,Z2942⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41319 ok41319)
