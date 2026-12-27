import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577667257) (lf 1071971070926241872) (lf 57349)) (node (lf 10330573028832560988180) (lf 13087506460) (lf 134151559610406) (lf 10330573028832560988180)) (node (lf 31339772813337) (lf 7526983236581629083676) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549287205854937112) (lf 828747552714588168) (lf 1549287205854937112) (lf 1549287205854937112))) (node (node (lf 13355901063) (lf 3375385) (lf 8707529812508821061644) (lf 13355901063)) (node (lf 56628540203047) (lf 1008913530995081268) (lf 8781442902787499622436) (lf 56628540203047)) (node (lf 12684992669) (lf 105563719991326) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 1130512367651176462) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582788) (lf 3342661) (lf 108861181181966) (lf 7527046286980976582788)) (node (lf 6936768500368374268044) (lf 1144037459110920259) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564335815) (lf 7527091332868290822190) (lf 14564335815) (lf 14564335815)) (node (lf 7449927719) (lf 11812429872) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321931657363) (lf 3506557) (lf 7969822183543728963604) (lf 86321931657363)) (node (lf 132504104607889) (lf 116557896908816) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 8855392018564662329398) (lf 1728595) (lf 1728595)) (node (lf 62129856946225) (lf 1130512369932877872) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1597575) (lf 140204310388927) (lf 138005084799080) (lf 1597575)) (node (lf 1269907) (lf 10940039198) (lf 12348883000) (lf 1269907)) (node (lf 12953526453) (lf 8855220867485170778140) (lf 12953526453) (lf 12953526453)) (node (lf 14564368537) (lf 1107970729612066824) (lf 14564368537) (lf 14564368537))) (node (node (lf 9731907717) (lf 3195173) (lf 9396092940) (lf 9731907717)) (node (lf 12416589991) (lf 12885426211) (lf 972867686445547556) (lf 12416589991)) (node (lf 17114341567) (lf 8855392005370522796062) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764496) (lf 738675560972320788) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 783705509597364358) (lf 3375445) (lf 9076536752677232869390) (lf 783705509597364358)) (node (lf 91276186993368266130636814) (lf 6420169578360718196752) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 131953073193006) (lf 13758980235) (lf 13758980235)) (node (lf 197919610052708) (lf 2056296) (lf 197919610052708) (lf 197919610052708))) (node (node (lf 6641530511650192507012) (lf 783715955024183312) (lf 118757322850326) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 9371648634557661675544) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 8265096213702441074752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 1130511270958104632) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4630683653) (lf 7584096321) (lf 6789068426640514777096) (lf 4630683653)) (node (lf 10551816850382935736334) (lf 918841537910636588) (lf 135253218738246) (lf 10551816850382935736334)) (node (lf 1564861) (lf 8265060165114212745244) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 882790748511567884) (lf 1827027) (lf 1827027))) (node (node (lf 1155085) (lf 3457327) (lf 6789194529629104635916) (lf 1155085)) (node (lf 7181033515) (lf 1144019866924638272) (lf 7181033515) (lf 7181033515)) (node (lf 106115624304816) (lf 8855247897879028072492) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 1130533258775068692) (lf 1892547) (lf 1892547))) (node (node (lf 10035389073414974177288) (lf 3318163) (lf 82473304375316) (lf 10035389073414974177288)) (node (lf 8781505959233624260750) (lf 6641602564839673528336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 8265006135112823734324) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 972867689868099620) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 87421443301511) (lf 1143993478645571600) (lf 7305658333195195957270) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 98966247473176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 8855446073854818779212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 1130512371275055172) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 135249057988616) (lf 2617319431)) (node (lf 1351717) (lf 13087653934) (lf 135255768875116) (lf 1351717)) (node (lf 1548349) (lf 8264916051025648255006) (lf 1548349) (lf 1548349)) (node (lf 761941) (lf 1107970729880502284) (lf 761941) (lf 761941))) (node (node (lf 112711552835723) (lf 3211577) (lf 6051207674188580175886) (lf 112711552835723)) (node (lf 90671650296583557193433100) (lf 16107462768) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14295867589) (lf 131952938975276) (lf 14295867589) (lf 14295867589)) (node (lf 7852564549) (lf 891797948437413910) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3309933) (lf 129752305074196) (lf 1204243)) (node (lf 132503030849709) (lf 98965710602256) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395921) (lf 105565330604086) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995246) (lf 972868789379727398) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7896026202252887867526) (lf 1080953530968047640) (lf 114360215797796) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 8855355973274968883224) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 9371954913417183887446) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798700558169410289718) (lf 972886381565771846) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 155655) (lf 135256306548920) (lf 138003205652568) (lf 155655)) (node (lf 119307280507029) (lf 1144003926019784732) (lf 108863462883376) (lf 119307280507029)) (node (lf 1405158271937331224) (lf 6641602571436743295004) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14564384981) (lf 891797947497889800) (lf 14564384981) (lf 14564384981))) (node (node (lf 13745036271623) (lf 3391773) (lf 7969669056758351577100) (lf 13745036271623)) (node (lf 10847144912192639614982) (lf 864791194952532022) (lf 7305739405685070168100) (lf 10847144912192639614982)) (node (lf 4362592303) (lf 8855301933377975222302) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 1130522263255973902) (lf 15101321375) (lf 15101321375))) (node (node (lf 9961376916589078724614) (lf 3260743) (lf 129751902421006) (lf 9961376916589078724614)) (node (lf 8707709974640019669132) (lf 5829855753602429288464) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027366537) (lf 8855256906177794457646) (lf 14027366537) (lf 14027366537)) (node (lf 16577847527) (lf 16845832248) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 3506559) (lf 882786897804951572) (lf 117108525670547)) (node (lf 3691405331) (lf 139647641436176) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 8855446061760190873654) (lf 14295916691) (lf 14295916691)) (node (lf 7584211025) (lf 1130522265537675312) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1335443) (lf 1148555360443547838) (lf 1099008061853302892) (lf 1335443)) (node (lf 10478164980977407000588) (lf 963859941058854942) (lf 135252279214136) (lf 10478164980977407000588)) (node (lf 1515701) (lf 8264952078723155656732) (lf 1515701) (lf 1515701)) (node (lf 778333) (lf 698139315498287116) (lf 778333) (lf 778333))) (node (node (lf 1122437) (lf 3162407) (lf 135249326424076) (lf 1122437)) (node (lf 11879620745) (lf 954868679756480547) (lf 1098968476817358884) (lf 11879620745)) (node (lf 12819226783) (lf 8855446048566051340318) (lf 12819226783) (lf 12819226783)) (node (lf 123709823844560) (lf 1130500273425743892) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1187857) (lf 3490133) (lf 7969822180245194080270) (lf 1187857)) (node (lf 97318524477583) (lf 8855139796094808195088) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162629) (lf 9371900848231422787630) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 16375832692) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957683957892) (lf 878307490117713936) (lf 134150485868566) (lf 7822230220957683957892)) (node (lf 93089501971846011145191444) (lf 8264852997332330070040) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 8855401031261475225664) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124990160) (lf 972878684984377400) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 6789077433839769534472) (lf 11074084997)) (node (lf 122606218043535) (lf 1008900885470511148) (lf 134154378182736) (lf 122606218043535)) (node (lf 2056381) (lf 123155772080156) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 936833944040112140) (lf 1728715) (lf 1728715))) (node (node (lf 24740152582149) (lf 3244337) (lf 972854492306014220) (lf 24740152582149)) (node (lf 11745452171) (lf 954875282128011340) (lf 11745452171) (lf 11745452171)) (node (lf 581699) (lf 7822284272944942678060) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 10403102742) (lf 1925283) (lf 1925283))) (node (node (lf 97316511015053) (lf 3514795) (lf 6789077440436839301140) (lf 97316511015053)) (node (lf 62125695688749) (lf 8264916043329066860560) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629957) (lf 8265060178308352278580) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 1098968479434702884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118207768879239) (lf 783715955561054232) (lf 8781442895090918227990) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 100065759117336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 131955623329876) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852433461) (lf 107762542248004) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 5534662810227242549260) (lf 4764852231)) (node (lf 11611185285) (lf 1144009973803499566) (lf 6789149506826970382372) (lf 11611185285)) (node (lf 532541) (lf 8264925058224903012382) (lf 532541) (lf 532541)) (node (lf 761885) (lf 698140415144149006) (lf 761885) (lf 761885))) (node (node (lf 95118293082253) (lf 3473723) (lf 7305586271203111387150) (lf 95118293082253)) (node (lf 90673421238057828838834188) (lf 17046683715) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 125908377247941) (lf 8855392013067104190508) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1130522263792844822) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 3506547) (lf 6125057704176870785044) (lf 12013723795)) (node (lf 106114751783057) (lf 100065222246416) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513271053890756624) (lf 8855301946572114755638) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507192058031) (lf 1062940781927301158) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13745439023113) (lf 774708756574732316) (lf 130852890460196) (lf 13745439023113)) (node (lf 135802102669479) (lf 131951596797976) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1130480481410842632) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 1062958374113345606) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1106053) (lf 2089211) (lf 1098997066737025112) (lf 1106053)) (node (lf 7969822186296669536392) (lf 783715955963707422) (lf 129754184122416) (lf 7969822186296669536392)) (node (lf 101717107974297) (lf 8855211860285916020764) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509721) (lf 1130522262853320712) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1188963496369373188) (lf 3522845) (lf 90169349013516) (lf 1188963496369373188)) (node (lf 15503646887) (lf 963870381587324982) (lf 9076626836764408348708) (lf 15503646887)) (node (lf 4228309023) (lf 8855355976573503766558) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1130534357884059662) (lf 1843297) (lf 1843297))) (node (node (lf 96216999387275) (lf 3391821) (lf 6125057700878335901710) (lf 96216999387275)) (node (lf 26941189349391) (lf 7526956208386795044880) (lf 26941189349391) (lf 26941189349391)) (node (lf 114362498449544) (lf 8265006131814288850990) (lf 114362498449544) (lf 114362498449544)) (node (lf 16577781927) (lf 13288128539) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525703317) (lf 684626312694005776) (lf 9003074038853966594068) (lf 117108525703317)) (node (lf 12282388627) (lf 9372026932528314974224) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 1130533260654116912) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 872488965) (lf 1040481) (lf 1130538762373087342) (lf 872488965)) (node (lf 103914386137229) (lf 1080953531370700830) (lf 129755526299716) (lf 103914386137229)) (node (lf 12953526425) (lf 105563585773596) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 10403020812) (lf 679963) (lf 679963))) (node (node (lf 1253513) (lf 3309863) (lf 7231862344203410636812) (lf 1253513)) (node (lf 101166882275492) (lf 963875879145463872) (lf 8707755012281399296048) (lf 101166882275492)) (node (lf 4362592305) (lf 95669054717996) (lf 4362592305) (lf 4362592305)) (node (lf 106994141370981130044981282) (lf 1130511268542185492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854089) (lf 3424599) (lf 7674737325460087685134) (lf 26939175854089)) (node (lf 131403384971407) (lf 6641539514444890226704) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 8855446057362144362542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 16846340214) (lf 7315742797) (lf 7315742797))) (node (node (lf 47830836387863) (lf 13087408144) (lf 6789140491931134230550) (lf 47830836387863)) (node (lf 99517816152213) (lf 94568200896536) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 9372026958916594040896) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124760752) (lf 1130533261190987832) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 90169080578056) (lf 13221601413)) (node (lf 999903581552459918) (lf 1080971124496269356) (lf 130856380121176) (lf 999903581552459918)) (node (lf 2056383) (lf 8265096193911231774748) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 85221547245580) (lf 1663131) (lf 1663131))) (node (node (lf 42334217805837) (lf 3424565) (lf 81373390077966) (lf 42334217805837)) (node (lf 26941055131685) (lf 1144026466477916236) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630403) (lf 9371810775139363586092) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 747682760361295894) (lf 1876069) (lf 1876069))) (node (node (lf 114910844559503) (lf 3211625) (lf 90169885884436) (lf 114910844559503)) (node (lf 62126769446957) (lf 6715398548333900709904) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132676) (lf 139650057355316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152620) (lf 828753601303609382) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118209782145171) (lf 864774695835664408) (lf 972859989864153110) (lf 118209782145171)) (node (lf 65424767508531) (lf 105563317338136) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151174) (lf 139652339056726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547861) (lf 1071964473856475204) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 7674485122781442850828) (lf 9597689991)) (node (lf 15369281669) (lf 864790088998453300) (lf 747687705076613156) (lf 15369281669)) (node (lf 4094009373) (lf 8855247890182446678046) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 738675560569667598) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479093893) (lf 3408193) (lf 8707538820807587446798) (lf 112710479093893)) (node (lf 103915728511141) (lf 1080980469741125716) (lf 103915728511141) (lf 103915728511141)) (node (lf 1468229558381068294) (lf 9371909854331165917228) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15369543845) (lf 1130534358420930582) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944596496403) (lf 3449251) (lf 8707601874500905631764) (lf 15944596496403)) (node (lf 11879686289) (lf 105562780467216) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353741) (lf 7896125297933001785398) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788374758) (lf 1098969578946330662) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 48929945346057) (lf 819744752848519196) (lf 101166210285606) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 8265105198911463276568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1130484879457419272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 1098987171132375110) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1597573) (lf 958557) (lf 138004547862632) (lf 1597573)) (node (lf 237595) (lf 864780749256523806) (lf 107764488110136) (lf 237595)) (node (lf 12953526455) (lf 7527055294175667142684) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 1071941932593037320) (lf 15101272277) (lf 15101272277))) (node (node (lf 10268778631) (lf 3473695) (lf 107761535320076) (lf 10268778631)) (node (lf 8486322024707295297670) (lf 1144014369366499382) (lf 9002893903664964468772) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 131951999451166) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 698140415546802196) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938911371) (lf 3539277) (lf 7305649321597894688782) (lf 96217938911371)) (node (lf 25841409253391) (lf 8855121781696298680336) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 8265060175009817395246) (lf 1663051) (lf 1663051)) (node (lf 1621357445551800420) (lf 14496235547) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516339626117) (lf 734173610343907344) (lf 96767089967126) (lf 99516339626117)) (node (lf 1482805) (lf 7526974227183351070744) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 123158187999296) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584161873) (lf 1130537658700693552) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1409392645) (lf 8523620417) (lf 7969633025762309292040) (lf 1409392645)) (node (lf 990895282651873428) (lf 810742501865848876) (lf 118760544075846) (lf 990895282651873428)) (node (lf 516147) (lf 8855301932278463594524) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 1130494775330652172) (lf 1810643) (lf 1810643))) (node (node (lf 13624254603) (lf 3457325) (lf 8707601870102859120652) (lf 13624254603)) (node (lf 101166882259080) (lf 1008913531800387648) (lf 1071965570348154950) (lf 101166882259080)) (node (lf 106115557171377) (lf 7527082324569524437036) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 972862741596012564) (lf 1876163) (lf 1876163))) (node (node (lf 44531361882121) (lf 3359067) (lf 972855591817641998) (lf 44531361882121)) (node (lf 8781505959783715651750) (lf 86871082516496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082829) (lf 8855256909476329340980) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 828752501791981604) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84023517546404981246148614) (lf 1008885487811190800) (lf 738672809240461334) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 8264925054926368129048) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 139651667968076) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 1130537659237564472) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 118756383326216) (lf 7231862348606289805445)) (node (lf 1351843) (lf 864786796906020910) (lf 16375513192) (lf 1351843)) (node (lf 1400987) (lf 6715389548831227346974) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 1071941932861472780) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743115) (lf 3408183) (lf 8707529813608332689422) (lf 95117487743115)) (node (lf 59926672416805) (lf 14362001475) (lf 59926672416805) (lf 59926672416805)) (node (lf 11953940565911115702338) (lf 8855355984270085161004) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047258149) (lf 828747553654112278) (lf 7047258149) (lf 7047258149))) (node (node (lf 7674638247921714299016) (lf 3342697) (lf 107762072190996) (lf 7674638247921714299016)) (node (lf 11216124835161333678096) (lf 7895990169053459496976) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8707854107422429315212) (lf 8265105214304626065460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994217999302828) (lf 891803996086911014) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 118209782145159) (lf 954846689523949592) (lf 96768029491236) (lf 118209782145159)) (node (lf 30239992635415) (lf 8855301930079440338968) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 9371909876321398472788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 1107993270875504708) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 3490065) (lf 81373255860236) (lf 10134610055)) (node (lf 125906229436549) (lf 954862087988478004) (lf 7305703376888051138596) (lf 125906229436549)) (node (lf 12953559213) (lf 8264961087021922041886) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1130504671069667342) (lf 1826911) (lf 1826911))) (node (node (lf 7526974222789667537028) (lf 3178821) (lf 91268994875406) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 1144031961552699459) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575395639430) (lf 98967723868206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 11007123492) (lf 7986815079) (lf 7986815079))) (node (node (lf 46731190542357) (lf 3391869) (lf 7969741118750436147220) (lf 46731190542357)) (node (lf 132503030833297) (lf 9371810759746200797200) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101206673) (lf 123157516910646) (lf 15101206673) (lf 15101206673)) (node (lf 1144046262788341934) (lf 1130504673351368752) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 48932092846101) (lf 918820090991370268) (lf 118758396592166) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 9372026936926361485336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 738675560167014408) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310192311) (lf 972891879123910736) (lf 140204310192311) (lf 140204310192311)))))) (node (node (node (node (node (lf 90117) (lf 16443449529) (lf 1130534362313244752) (lf 90117)) (node (lf 10330573028832560988168) (lf 954852741669879836) (lf 135251071254566) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 8264852999531353325596) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054346977304) (lf 1130504670667014152) (lf 1549291054346977304) (lf 1549291054346977304))) (node (node (lf 13356032135) (lf 3408153) (lf 82472767504396) (lf 13356032135)) (node (lf 10846928735012479320070) (lf 1080962877555081268) (lf 9002803831672416895012) (lf 10846928735012479320070)) (node (lf 864795044384964764) (lf 7822284265248361283614) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8523603999) (lf 936833944174329870) (lf 8523603999) (lf 8523603999))) (node (node (lf 1171471) (lf 3162439) (lf 114358739402766) (lf 1171471)) (node (lf 8707709976289488486564) (lf 1144046257687216240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027382921) (lf 100067235512366) (lf 14027382921) (lf 14027382921)) (node (lf 7986798663) (lf 16845766704) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516071190675) (lf 3539325) (lf 8707691946493453205524) (lf 99516071190675)) (node (lf 8855301943827497320592) (lf 117657408552976) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839167571) (lf 8265105215404137693238) (lf 5839167571) (lf 5839167571)) (node (lf 7584211049) (lf 936845489918836784) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1204363) (lf 140203773386943) (lf 135250333057128) (lf 1204363)) (node (lf 1269899) (lf 10603749406) (lf 129754720993336) (lf 1269899)) (node (lf 106115288703129) (lf 9371729701549977747484) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843417) (lf 1130538755527983112) (lf 1843417) (lf 1843417))) (node (node (lf 9731907717) (lf 3227941) (lf 129751768203276) (lf 9731907717)) (node (lf 11879637129) (lf 12886237248) (lf 9076770951952484466724) (lf 11879637129)) (node (lf 12819292335) (lf 8265105202209998159902) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095064) (lf 747682760227078164) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 783713206245908618) (lf 3391829) (lf 6789149494732342476814) (lf 783713206245908618)) (node (lf 91277957943850287122169894) (lf 6641530507245635469328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1053954476615417994) (lf 139649654702126) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 15838961772) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 810737552788455440) (lf 10067181590) (lf 7822122132367603810436)) (node (lf 64325255864357) (lf 7084261376612771282968) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 8855392024062220468288) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107185) (lf 891813891691561016) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4630814725) (lf 1729451533659799616) (lf 7969660047360073564168) (lf 4630814725)) (node (lf 10551960965571011592206) (lf 11544059948) (lf 13959495760) (lf 10551960965571011592206)) (node (lf 1548467) (lf 8855355975473992138780) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1130511268005314572) (lf 1827019) (lf 1827019))) (node (node (lf 24740152582155) (lf 3506479) (lf 8707691942095406694412) (lf 24740152582155)) (node (lf 11745468587) (lf 13691543628) (lf 11745468587) (lf 11745468587)) (node (lf 106115624272048) (lf 8264961094718503436332) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 1071941933398343700) (lf 1892515) (lf 1892515))) (node (node (lf 10035389090457605750796) (lf 3375457) (lf 6051207677487115059220) (lf 10035389090457605750796)) (node (lf 1450033) (lf 7527046280379342618640) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 8855301945472603127860) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 90170356203556) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985504407) (lf 734172511369134104) (lf 6789194535126662774806) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 8264952076524132401176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 9371954907919625748556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 936856485035114564) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 7305658325498614562824) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 1008901984982138926) (lf 135255903092846) (lf 10773348923200854310916)) (node (lf 4362575925) (lf 8855211861385427648542) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 1130538755796418572) (lf 6241820701) (lf 6241820701))) (node (node (lf 86321394720901) (lf 3277113) (lf 6124994650483552600078) (lf 86321394720901)) (node (lf 90673421238059478307651620) (lf 16107044931) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15369609413) (lf 139649520484396) (lf 15369609413) (lf 15369609413)) (node (lf 7852564517) (lf 1130512368188047382) (lf 7852564517) (lf 7852564517))) (node (node (lf 10134659219) (lf 3285391) (lf 130851816718356) (lf 10134659219)) (node (lf 12953460911) (lf 7822230214356251344912) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418129) (lf 7822284278442500816950) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735787) (lf 1130522264866586662) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7896026205551489900678) (lf 1144003925751349272) (lf 118758262374436) (lf 7896026205551489900678)) (node (lf 93696104730988573316399126) (lf 9371864807339775852568) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 9372026971011221946454) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783987) (lf 1130522267014070342) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 286727) (lf 135256306548920) (lf 1130533263338471512) (lf 286727)) (node (lf 828746454143238280) (lf 1144021518205829148) (lf 114361021104176) (lf 828746454143238280)) (node (lf 1405158271937314840) (lf 7527046286976412385308) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14564384981) (lf 1130512367248523272) (lf 14564384981) (lf 14564384981))) (node (node (lf 13745036271621) (lf 3440925) (lf 675616916899020812) (lf 13745036271621)) (node (lf 12282355879) (lf 12214362166) (lf 7969822192339821985828) (lf 12282355879)) (node (lf 4362592287) (lf 9371810767442782191646) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 85221681463310) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961448974183116652550) (lf 3293511) (lf 130851414065166) (lf 9961448974183116652550)) (node (lf 8707709976289488437388) (lf 6346364587667236257808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564237449) (lf 105564793733166) (lf 14564237449) (lf 14564237449)) (node (lf 16040911047) (lf 13153894427) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 3277185) (lf 972858890352525332) (lf 117110136283283)) (node (lf 12282405043) (lf 9371900831738748370960) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 9371954895824997842998) (lf 16309215443) (lf 16309215443)) (node (lf 7584210993) (lf 96767425970224) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1597587) (lf 1148555359906676926) (lf 1130537662727225452) (lf 1597587)) (node (lf 10478164998020038606868) (lf 963857187447791646) (lf 108864805060676) (lf 10478164998020038606868)) (node (lf 12416622745) (lf 8855247889082935050268) (lf 12416622745) (lf 12416622745)) (node (lf 761939) (lf 1130484879725854732) (lf 761939) (lf 761939))) (node (node (lf 10268844169) (lf 3211559) (lf 6125057699778824273932) (lf 10268844169)) (node (lf 12416491657) (lf 954868685058244672) (lf 1107975676206317604) (lf 12416491657)) (node (lf 17114325167) (lf 9371954882630858309662) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 828747553519894548) (lf 843877) (lf 843877))) (node (node (lf 9346855575561) (lf 3539285) (lf 8707691943194918322190) (lf 9346855575561)) (node (lf 131403519221927) (lf 9371648630159615164432) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388872717) (lf 8265105211006091182126) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 16846323828) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309060) (lf 918841536031588368) (lf 135249997512726) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 8855148807692109463576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 9371909865326282195008) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507124990128) (lf 1130522266074546232) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 7305586267904576503816) (lf 13221568645)) (node (lf 855771350710796430) (lf 1008900880973979692) (lf 135253889826896) (lf 855771350710796430)) (node (lf 1564851) (lf 131951865233436) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1130517865075179532) (lf 2056403) (lf 2056403))) (node (node (lf 24740957921293) (lf 3309873) (lf 8707836057283482812428) (lf 24740957921293)) (node (lf 15772016811) (lf 954875276826345539) (lf 15772016811) (lf 15772016811)) (node (lf 614467) (lf 7896071249239915102252) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 16845553686) (lf 1990851) (lf 1990851))) (node (node (lf 114908697059469) (lf 3195235) (lf 7969669061156398088212) (lf 114908697059469)) (node (lf 35737416622097) (lf 8855211853688846254096) (lf 35737416622097) (lf 35737416622097)) (node (lf 121509793800333) (lf 8855355988668131672116) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 1107975678689460260) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782161559) (lf 810737553325326360) (lf 7674674279463350894614) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 8264961083723387158552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 139652204838996) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724904574675183108148) (lf 138001863475268) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 78074720927756) (lf 2617434119)) (node (lf 15369347237) (lf 819754099167117364) (lf 7231871364596804927524) (lf 15369347237)) (node (lf 4094074925) (lf 8855220868584682405918) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1130485979371716622) (lf 15101305045) (lf 15101305045))) (node (node (lf 112710479126669) (lf 3506491) (lf 7674521152677973508110) (lf 112710479126669)) (node (lf 90673421238059478307602444) (lf 17047249022) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117111747289221) (lf 9371900847131911159852) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 85222218334230) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 3309941) (lf 6493992585651732906004) (lf 14161207443)) (node (lf 132504104607919) (lf 7822239221555506102288) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206733) (lf 9371810780636921724982) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735727) (lf 1130533259983028262) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 31337759301653) (lf 878296495806578716) (lf 134151425392676) (lf 31337759301653)) (node (lf 135802102669463) (lf 139648178307096) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 698136016694919176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 1130533262130511942) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1138821) (lf 2056435) (lf 1130537661385048152) (lf 1138821)) (node (lf 972878684850667656) (lf 810737553727979550) (lf 130853695766576) (lf 972878684850667656)) (node (lf 12416639157) (lf 9371720694350722990108) (lf 12416639157) (lf 12416639157)) (node (lf 1777879) (lf 137997836943368) (lf 1777879) (lf 1777879))) (node (node (lf 1188963496839159814) (lf 3359007) (lf 91268860657676) (lf 1188963496839159814)) (node (lf 15503515783) (lf 1008906378532118582) (lf 7305793448880598712356) (lf 15503515783)) (node (lf 8523341879) (lf 116558836432926) (lf 8523341879) (lf 8523341879)) (node (lf 6510338137) (lf 1098963530759962638) (lf 6510338137) (lf 6510338137))) (node (node (lf 87420906365063) (lf 3440973) (lf 6493992582353198022670) (lf 87420906365063)) (node (lf 26941189316623) (lf 83572547584016) (lf 26941189316623) (lf 26941189316623)) (node (lf 118760544960648) (lf 8855301942174068244526) (lf 118760544960648) (lf 118760544960648)) (node (lf 15503777959) (lf 13288824902) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190661) (lf 878285499884830736) (lf 9076897043945958047764) (lf 99516071190661)) (node (lf 16308953267) (lf 6346382606463792283672) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 9371864829330008408128) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695729) (lf 1071953478740197424) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1409359877) (lf 1040449) (lf 1130538762775740532) (lf 1409359877)) (node (lf 121506572181645) (lf 1144003926154002462) (lf 134153572876356) (lf 121506572181645)) (node (lf 1515673) (lf 7822284264148849655836) (lf 1515673) (lf 1515673)) (node (lf 614427) (lf 16845471756) (lf 614427) (lf 614427))) (node (node (lf 1006739467) (lf 3326247) (lf 7305649320498383061004) (lf 1006739467)) (node (lf 96768164659336) (lf 1008911876090232867) (lf 8781541988576371720240) (lf 96768164659336)) (node (lf 4362543153) (lf 7895990184446622285868) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 891797948303196180) (lf 1892581) (lf 1892581))) (node (node (lf 44531361898505) (lf 3490135) (lf 7969885230639977381902) (lf 44531361898505)) (node (lf 131404458746023) (lf 6715326490739862650896) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 9371954891426951331886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194661) (lf 747687708499165220) (lf 7584194661) (lf 7584194661))) (node (node (lf 47832447000599) (lf 954852740864573456) (lf 7231862349700968775702) (lf 47832447000599)) (node (lf 134702322573461) (lf 8264916047727113371672) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 117661435084876) (lf 134704738771093) (lf 134704738771093)) (node (lf 132506990543024) (lf 1071957876786708536) (lf 132506990543024) (lf 132506990543024)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 96766150443016) (lf 11074183301)) (node (lf 8191210140077751713934) (lf 1144008874291871788) (lf 135254426697816) (lf 8191210140077751713934)) (node (lf 1466539) (lf 8855392004271011168284) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 137998105378828) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 80999653353768227677749252) (lf 3506485) (lf 6051198666989325418510) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1144026463994478659) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 7822338316140471222316) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1130494776001740822) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697043081) (lf 3228009) (lf 91269397528596) (lf 114908697043081)) (node (lf 62125695672337) (lf 7084333429808762830864) (lf 62125695672337) (lf 62125695672337)) (node (lf 8117504253868195217548) (lf 7896161325630509187124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 1130504672680280102) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488007) (lf 918823944382414872) (lf 1062931982680129558) (lf 100615985488007)) (node (lf 31339772698647) (lf 7822284261949826400280) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 131956428636256) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547829) (lf 1130534361507938372) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 7969633027961332547596) (lf 10134560903)) (node (lf 99517413499013) (lf 918833290969448500) (lf 8707610890496253411364) (lf 99517413499013)) (node (lf 499757) (lf 7084369466302363254814) (lf 499757) (lf 499757)) (node (lf 14832803997) (lf 747682759824424974) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552835717) (lf 3440961) (lf 8781325797102559870990) (lf 112711552835717)) (node (lf 97318390243469) (lf 1144030864524427348) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736550504384708614) (lf 8855446056262632734764) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099008066820014244) (lf 1098963531296833558) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 46730922074131) (lf 3187075) (lf 9076536755975767752724) (lf 46730922074131)) (node (lf 16174686381) (lf 7822284257551779889168) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556881) (lf 8265060179407863906358) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017710) (lf 1130537658029604902) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48932092846103) (lf 864780749122306076) (lf 107763280150566) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 9371909843336049639448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1130485978969063432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 1130537660177088582) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1138823) (lf 1711431637323710524) (lf 130852286480488) (lf 1138823)) (node (lf 253979) (lf 864777994370547742) (lf 108863999754296) (lf 253979)) (node (lf 12416639129) (lf 95667980976156) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493337) (lf 1130534357481406472) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 10268778631) (lf 3490079) (lf 108861046964236) (lf 10268778631)) (node (lf 11879637157) (lf 918839888039215168) (lf 9076680879959936892964) (lf 11879637157)) (node (lf 12953575607) (lf 139648580960286) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179345) (lf 1130485979774369812) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 96217938911367) (lf 3178833) (lf 7969732108252646506510) (lf 96217938911367)) (node (lf 61026049810471) (lf 9371630615761105649680) (lf 61026049810471) (lf 61026049810471)) (node (lf 7181279307) (lf 116559910174766) (lf 7181279307) (lf 7181279307)) (node (lf 1621357445551800420) (lf 14496784472) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 117108525670533) (lf 774708755769425936) (lf 101165136543766) (lf 117108525670533)) (node (lf 31339638579237) (lf 85772107743256) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 131954281152576) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161841) (lf 1107982275759226928) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 2483134469) (lf 925793) (lf 5534689829625983565832) (lf 2483134469)) (node (lf 990895282651873420) (lf 864785697394393132) (lf 13288407110) (lf 990895282651873420)) (node (lf 516139) (lf 9371810766343270563868) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 792718755963994124) (lf 1810635) (lf 1810635))) (node (node (lf 11476787339) (lf 3506477) (lf 8781388846397831544844) (lf 11476787339)) (node (lf 1400875) (lf 1080969474624847936) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 7822230229749414133804) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 1130522263658627092) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398541) (lf 3391835) (lf 8707836058382994440206) (lf 44533509398541)) (node (lf 8781442908838841073806) (lf 8264852992934283558928) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871749) (lf 105565196386356) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693613) (lf 882795697320525860) (lf 7315693613) (lf 7315693613))) (node (node (lf 87421443301523) (lf 1080953530431176720) (lf 8707601875600417259542) (lf 87421443301523)) (node (lf 103915996881045) (lf 8855220865286147522584) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 8265096220299510841420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662547) (lf 1107986673805738040) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1105927) (lf 3547567) (lf 129751499767816) (lf 1105927)) (node (lf 1368227) (lf 918829992434565166) (lf 16509747304) (lf 1368227)) (node (lf 2056363) (lf 7084324430306089467934) (lf 2056363) (lf 2056363)) (node (lf 794717) (lf 1130534357749841932) (lf 794717) (lf 794717))) (node (node (lf 112709673787531) (lf 3424567) (lf 8781316789903305113614) (lf 112709673787531)) (node (lf 59926672416781) (lf 15033720928) (lf 59926672416781) (lf 59926672416781)) (node (lf 11953868503918561476612) (lf 9371864818334892130348) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852630117) (lf 1130504671606538262) (lf 7852630117) (lf 7852630117))) (node (node (lf 936845489248256140) (lf 3506539) (lf 114359142055956) (lf 936845489248256140)) (node (lf 11879702701) (lf 8264925050528321617936) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898083468) (lf 9371909858729212428340) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 1130512369261789222) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 963859940656201752) (lf 101166076067876) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 9371810764144247308312) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 8855446078252865290324) (lf 135804250415315) (lf 135804250415315)) (node (lf 65428660084791) (lf 1130538759554515012) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 6051198665889813790732) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 963869282075697204) (lf 7969786163542802956324) (lf 8412526040113556504708)) (node (lf 12953559197) (lf 8855256897381701435422) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 882790748645785614) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046280383705464964) (lf 3195205) (lf 96766553096206) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 1080987066810892384) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027382981) (lf 8264952088618760306734) (lf 14027382981) (lf 14027382981)) (node (lf 7047274567) (lf 16845668388) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801155093) (lf 3416479) (lf 9002758786880050085908) (lf 46732801155093)) (node (lf 12953460881) (lf 112159850332176) (lf 12953460881) (lf 12953460881)) (node (lf 16174948497) (lf 131953610063926) (lf 16174948497) (lf 16174948497)) (node (lf 1144045712696983726) (lf 882802294390292528) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 48932092846089) (lf 918841536836894748) (lf 11140923430) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 6346391615862070296604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 747682759421771784) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372058511608756486326) (lf 114359612014672) (lf 9372058511608756486326) (lf 9372058511608756486326)))))) (node (node (node (node (node (lf 155653) (lf 16510779608) (lf 1130537660848177232) (lf 155653)) (node (lf 84122774184073) (lf 963859940924637212) (lf 101166881374256) (lf 84122774184073)) (node (lf 35737953542169) (lf 8855148809891132719132) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549291054346960920) (lf 882790748243132424) (lf 1549291054346960920) (lf 1549291054346960920))) (node (node (lf 7305658333200028598407) (lf 3424537) (lf 6051207673089068548108) (lf 7305658333200028598407)) (node (lf 10847144912193109418018) (lf 1080962874132160564) (lf 9076590807967389319204) (lf 10847144912193109418018)) (node (lf 1564735) (lf 7896071241543333707806) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1130517865209397262) (lf 15101321431) (lf 15101321431))) (node (node (lf 25840603766799) (lf 3211591) (lf 118756785979406) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 1144046255204073539) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564253833) (lf 7896026214343152943150) (lf 14564253833) (lf 14564253833)) (node (lf 7986798631) (lf 12348489755) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108257235091) (lf 3383707) (lf 9002839851673342902292) (lf 117108257235091)) (node (lf 1466419) (lf 123154966773776) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 8855401025763917086774) (lf 7718232147) (lf 7718232147)) (node (lf 62129856913489) (lf 1130517867491098672) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1335435) (lf 1148555360443678942) (lf 138005219033192) (lf 1335435)) (node (lf 1286173) (lf 954852741804097566) (lf 130854232637496) (lf 1286173)) (node (lf 12953526453) (lf 7527082315773431414812) (lf 12953526453) (lf 12953526453)) (node (lf 15101272217) (lf 698136016963354636) (lf 15101272217) (lf 15101272217))) (node (node (lf 10268778629) (lf 3309861) (lf 130851279847436) (lf 10268778629)) (node (lf 12416508041) (lf 12885450816) (lf 1062939679261524004) (lf 12416508041)) (node (lf 12819292319) (lf 8855401012569777553438) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 1130494775867523092) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 783713206245908614) (lf 3424597) (lf 7969741115451901263886) (lf 783713206245908614)) (node (lf 91277957943850287122169870) (lf 85771570872336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 8265096203806836424750) (lf 1679437) (lf 1679437)) (node (lf 13355938164705535279146) (lf 16846258284) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 7822230220957885309074) (lf 819744752043212816) (lf 129752439291926) (lf 7822230220957885309074)) (node (lf 64325255864341) (lf 7526983234382605828120) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530389) (lf 9371900858127027437632) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507191877809) (lf 1130512370469748792) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 9463472261) (lf 3162371) (lf 82472499068936) (lf 9463472261)) (node (lf 10551960982613777399830) (lf 13087637548) (lf 129756331606096) (lf 10551960982613777399830)) (node (lf 1548459) (lf 9371864809538799108124) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 891797947766325260) (lf 2056415) (lf 2056415))) (node (node (lf 42333143932939) (lf 3178801) (lf 891789699013197836) (lf 42333143932939)) (node (lf 11611234443) (lf 13690830915) (lf 11611234443) (lf 11611234443)) (node (lf 106115490054320) (lf 8855256905078282829868) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 1130534358286712852) (lf 1990891) (lf 1990891))) (node (node (lf 10035389090457605750792) (lf 3408225) (lf 6124994653782087483412) (lf 10035389090457605750792)) (node (lf 35737416622125) (lf 94567664025616) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960662733) (lf 112162266251316) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 1062939682415673380) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171548823) (lf 734173610880778264) (lf 7969786155846221561878) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 8855247886883911794712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 9372026965513663807564) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 972885282054144068) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543626759) (lf 3293449) (lf 7969822176946659196936) (lf 1543626759)) (node (lf 10773348927598900822020) (lf 1008901980485607470) (lf 135256305746036) (lf 10773348927598900822020)) (node (lf 4362575917) (lf 7084333437505344225310) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 698139315632504846) (lf 761933) (lf 761933))) (node (node (lf 95117487743109) (lf 3359035) (lf 6789077437138304417806) (lf 95117487743109)) (node (lf 90673421184014633310388236) (lf 16107724912) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15369674949) (lf 7896161321232462676012) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 936833944711200790) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013707411) (lf 3342703) (lf 134150351650836) (lf 12013707411)) (node (lf 11879702673) (lf 8855247882485865283600) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192721) (lf 7896071254737473241142) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090799) (lf 91269867831334) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026205551422750854) (lf 1143997876692082712) (lf 11006705700) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 117657945423896) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 9372026976508780085344) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 108862053875782) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 548871) (lf 16510550200) (lf 1071975468972752984) (lf 548871)) (node (lf 972861642219094152) (lf 774708756708950046) (lf 118759067680816) (lf 972861642219094152)) (node (lf 106115288719541) (lf 94568469331996) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764505) (lf 936833943771676680) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9739988966106397196292) (lf 3473693) (lf 8707538819708075819020) (lf 9739988966106397196292)) (node (lf 11745419399) (lf 954863187500105782) (lf 828752498369429540) (lf 11745419399)) (node (lf 8523358271) (lf 7896125284738862252062) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 1062934733740933134) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961448981879765196806) (lf 3342663) (lf 134149948997646) (lf 9961448981879765196806)) (node (lf 1433647) (lf 6641512492847125954576) (lf 1433647) (lf 1433647)) (node (lf 14564335753) (lf 7822284274044454305838) (lf 14564335753) (lf 14564335753)) (node (lf 16040911015) (lf 13154607172) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657349) (lf 684626310546522128) (lf 8707836061681529323540) (lf 86321931657349)) (node (lf 12148170899) (lf 8855446040869469945872) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 112163071557696) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 138000521297968) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 7158066364012550996100) (lf 9408965512754617893054) (lf 1130537662861443182) (lf 7158066364012550996100)) (node (lf 10478164998020038606860) (lf 1008895937332641822) (lf 114362363281476) (lf 10478164998020038606860)) (node (lf 12953526425) (lf 7527091322972686172188) (lf 12953526425) (lf 12953526425)) (node (lf 761883) (lf 698140415009931276) (lf 761883) (lf 761883))) (node (node (lf 10268844169) (lf 3227943) (lf 6493992581253686394892) (lf 10268844169)) (node (lf 12416589961) (lf 954868679756505152) (lf 7969822198936891752496) (lf 12416589961)) (node (lf 17114325151) (lf 9372026940224896368670) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 1130504671472320532) (lf 942183) (lf 942183))) (node (node (lf 26939175854093) (lf 3359063) (lf 8781478919489890746382) (lf 26939175854093)) (node (lf 131403519221903) (lf 6346391609265000529936) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 8855401021365870575662) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 16509747227) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 10939924496) (lf 6125057705276382412822) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 9371657641756916432920) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510599237781) (lf 8855446067257749012544) (lf 121510599237781) (lf 121510599237781)) (node (lf 1085498367919390896) (lf 101165472481336) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 7969669054559328321544) (lf 10000375941)) (node (lf 999886538786652302) (lf 1008913530458210348) (lf 14496366680) (lf 999886538786652302)) (node (lf 1564843) (lf 139648446742556) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 972862741059141644) (lf 1728667) (lf 1728667))) (node (node (lf 42333143965709) (lf 3375413) (lf 8781623033578455236620) (lf 42333143965709)) (node (lf 8633859947400709554314) (lf 1008918473160097859) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 738675561106538518) (lf 1990819) (lf 1990819))) (node (node (lf 97316511015049) (lf 3309923) (lf 675621314945531924) (lf 97316511015049)) (node (lf 62125695688721) (lf 9371720687753653223440) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886822541) (lf 123157382692916) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 792724804284579878) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488019) (lf 819744752580083736) (lf 7969822184643240591382) (lf 100615985488019)) (node (lf 1499191) (lf 8855256894083166552088) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 123159664394326) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662549) (lf 1062957274601717828) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4764917767) (lf 3162383) (lf 7231763265011608305676) (lf 4764917767)) (node (lf 12148056197) (lf 819754092724666420) (lf 7305658340891777351716) (lf 12148056197)) (node (lf 4094074909) (lf 7896017198347805163550) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 9529679886) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552868493) (lf 3350935) (lf 7969669057857863204878) (lf 112711552868493)) (node (lf 97318390292621) (lf 963886874261880899) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 8265105209906579554348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 137998776467478) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 3162487) (lf 6789140490831622602772) (lf 7748434236364146507923)) (node (lf 132503030849681) (lf 8855256889685120040976) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948557) (lf 112162400469046) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485231) (lf 1071947981182058534) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48929945346069) (lf 783715955829489692) (lf 135250937036836) (lf 48929945346069)) (node (lf 135801968418967) (lf 8265096191712208519192) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 1130481580922486792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 1071965573368102982) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1204357) (lf 2056427) (lf 1130538760896692312) (lf 1204357)) (node (lf 972878684850651272) (lf 810734798842003486) (lf 134152230699056) (lf 972878684850651272)) (node (lf 12953526455) (lf 6641611578635998052380) (lf 12953526455) (lf 12953526455)) (node (lf 14564384921) (lf 1062934733338279944) (lf 14564384921) (lf 14564384921))) (node (node (lf 1188963496839159812) (lf 3408159) (lf 96766418878476) (lf 1188963496839159812)) (node (lf 100617059360903) (lf 1080963977066709046) (lf 7969876235535350530084) (lf 100617059360903)) (node (lf 4228243487) (lf 117658348077086) (lf 4228243487) (lf 4228243487)) (node (lf 6510321753) (lf 1107970730014720014) (lf 6510321753) (lf 6510321753))) (node (node (lf 96216999387271) (lf 3457357) (lf 6789140487533087719438) (lf 96216999387271)) (node (lf 61026184060967) (lf 7822104113566684741648) (lf 61026184060967) (lf 61026184060967)) (node (lf 118761216065672) (lf 112161863598126) (lf 118761216065672) (lf 118761216065672)) (node (lf 1108016365720617126) (lf 16845946950) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 117108257235077) (lf 734172510832263184) (lf 90170020102166) (lf 117108257235077)) (node (lf 16308920467) (lf 6420169582758764707864) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 116561118134336) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194609) (lf 1130534360165761072) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 2483101701) (lf 8523751521) (lf 76974940848136) (lf 2483101701)) (node (lf 846763051944411276) (lf 1144001175226966046) (lf 135253084520516) (lf 846763051944411276)) (node (lf 499763) (lf 7896071240443822080028) (lf 499763) (lf 499763)) (node (lf 12765570287955020955674) (lf 738675560435449868) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 9597722763) (lf 3375405) (lf 7969732107153134878732) (lf 9597722763)) (node (lf 101166211170440) (lf 1008911880586788928) (lf 1062950674377801784) (lf 101166211170440)) (node (lf 11806208975238779568176) (lf 8264925065921484406828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 1130512368053829652) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398543) (lf 3211609) (lf 9076689875064563744782) (lf 44533509398543)) (node (lf 131403384938639) (lf 7084261372214724771856) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 9372026949020989390894) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 1130494776941264932) (lf 7584194637) (lf 7584194637))) (node (node (lf 30238650327059) (lf 954842291477438480) (lf 7305649325995941199894) (lf 30238650327059)) (node (lf 101716973625493) (lf 8855211858086892765208) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 123158993305676) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 1130534360702631992) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 101164197019656) (lf 13221666949)) (node (lf 303139) (lf 810743601377476654) (lf 15838576744) (lf 303139)) (node (lf 1466523) (lf 8855446047466539712540) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 1062934733606715404) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017446539126980612) (lf 3522869) (lf 6789068429939049660430) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 1144026468625399884) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728707) (lf 7896125292435443646508) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 792718756635082774) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559501) (lf 3260777) (lf 96766955749396) (lf 114910844559501)) (node (lf 62126769446929) (lf 95667175669776) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707800064226900869260) (lf 8265096207105371308084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994218401956012) (lf 882796796832153638) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118208171532423) (lf 10201096216) (lf 1071939182069088278) (lf 118208171532423)) (node (lf 65424767508519) (lf 7896071238244798824472) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 139653010145376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443416757) (lf 1098986071620747332) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208302727) (lf 3440913) (lf 639588119879991308) (lf 11208302727)) (node (lf 125906229502117) (lf 12080930868) (lf 9076545771971115532324) (lf 125906229502117)) (node (lf 499741) (lf 7527091324072197799966) (lf 499741) (lf 499741)) (node (lf 14832738461) (lf 1130494775464869902) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552966797) (lf 3522881) (lf 9076473702282449567758) (lf 112711552966797)) (node (lf 130304007577765) (lf 1144030862041055299) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503909063) (lf 9371954890327439704108) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 1130537656955863062) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465171) (lf 3219847) (lf 6789149498030877360148) (lf 29139004465171)) (node (lf 106114751766673) (lf 8265006115321614434320) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579089) (lf 8855355989767643299894) (lf 132505178579089) (lf 132505178579089)) (node (lf 1080995317913796782) (lf 1107976778201088038) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 31337759285257) (lf 878307490923020316) (lf 108862791794726) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 8855446045267516456984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 10402988040) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 1107994370387132486) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 138004682096744) (lf 1204359)) (node (lf 1286299) (lf 918823944785068062) (lf 114361557975096) (lf 1286299)) (node (lf 1515703) (lf 7822203199355556839452) (lf 1515703) (lf 1515703)) (node (lf 1777877) (lf 1098963530357309448) (lf 1777877) (lf 1777877))) (node (node (lf 1122439) (lf 3522847) (lf 114358605185036) (lf 1122439)) (node (lf 12416508069) (lf 918839882200670272) (lf 7969885242734605287460) (lf 12416508069)) (node (lf 12953575599) (lf 7896161313535881281566) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961617) (lf 10403086356) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 6420178585566483398790) (lf 3244369) (lf 738668411193950222) (lf 6420178585566483398790)) (node (lf 34637770711055) (lf 5829873768000938803216) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996939) (lf 117659421818926) (lf 5167996939) (lf 5167996939)) (node (lf 197919140266084) (lf 16846094424) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 117110136348821) (lf 774698305241579536) (lf 108861718052886) (lf 117110136348821)) (node (lf 31339638579221) (lf 8264843990133075312664) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 139650862661696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 1130538758212337712) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 4630618117) (lf 925761) (lf 81372987424776) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 864785690951942188) (lf 129755660517446) (lf 8117414155484147122316)) (node (lf 417835) (lf 112160655638556) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 828747552983023628) (lf 2056413) (lf 2056413))) (node (node (lf 13624270987) (lf 3359023) (lf 9002749775282748817420) (lf 13624270987)) (node (lf 3154485291) (lf 1080969471201927232) (lf 3154485291) (lf 3154485291)) (node (lf 869299194305118384) (lf 7896017206044386557996) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 85222084116500) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398537) (lf 3440987) (lf 8781623034677966864398) (lf 44533509398537)) (node (lf 8781505959783715651726) (lf 9371657637358869921808) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 7822284277342989189172) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 891802896575283236) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615582834835) (lf 1080971122617221136) (lf 9076536757075279380502) (lf 100615582834835)) (node (lf 134702859460757) (lf 9371729699350954491928) (lf 134702859460757) (lf 134702859460757)) (node (lf 8117540287063797563540) (lf 8855401037858544992332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 1130538758749208632) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 130851011411976) (lf 1006706695)) (node (lf 1400995) (lf 918841538044854318) (lf 130857722298476) (lf 1400995)) (node (lf 2056347) (lf 7527046288075924013086) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 1098963530625744908) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049483) (lf 3473719) (lf 9002677718788222386190) (lf 95118293049483)) (node (lf 59927477723173) (lf 15033172035) (lf 59927477723173) (lf 59927477723173)) (node (lf 11953940561512599404548) (lf 117659287601196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693637) (lf 882790749182656534) (lf 7315693637) (lf 7315693637))) (node (node (lf 936845489248256136) (lf 3195245) (lf 118757188632596) (lf 936845489248256136)) (node (lf 106114751783085) (lf 9371729694952907980816) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 8855446060660679245876) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 936839992360697894) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7895918115861830975622) (lf 963853888912908312) (lf 107763145932836) (lf 7895918115861830975622)) (node (lf 93694038668630720082395158) (lf 112160387203096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 9371954912317672259668) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 936857584546742342) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355835527) (lf 3162391) (lf 6789068428839538032652) (lf 13355835527)) (node (lf 1368103) (lf 1008905283517022260) (lf 792723701350400036) (lf 1368103)) (node (lf 12685058221) (lf 9371765731446508404766) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 1130511268139532302) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046286980976582794) (lf 3227973) (lf 101164599672846) (lf 7527046286980976582794)) (node (lf 130304812884133) (lf 1080987068958376032) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564253893) (lf 9371756733043346669614) (lf 14564253893) (lf 14564253893)) (node (lf 7047274535) (lf 11141341222) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801187861) (lf 3441021) (lf 6789194534027151147028) (lf 46732801187861)) (node (lf 16174817457) (lf 8855355968876922372112) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353681) (lf 139650191573046) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 1130511270421233712) (lf 1974385) (lf 1974385))) (node (node (lf 10330428896601853558792) (lf 10940022812) (lf 129753513033766) (lf 10330428896601853558792)) (node (lf 1515577) (lf 6715326497336932417564) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 1130494775062216712) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577896665) (lf 1062963871671484496) (lf 16577896665) (lf 16577896665)))))) (node (node (node (node (node (lf 90119) (lf 16510779576) (lf 1130538760359821392) (lf 90119)) (node (lf 101715094462613) (lf 1080953531236483100) (lf 107763951239216) (lf 101715094462613)) (node (lf 1405154423445291032) (lf 6420241642551826022428) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622509781) (lf 1130511267736879112) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1122313) (lf 3375389) (lf 6789077436038792790028) (lf 1122313)) (node (lf 10847144907794593103878) (lf 1144013272338382900) (lf 7231952429390097743908) (lf 10847144907794593103878)) (node (lf 4362592311) (lf 8265006123018195828766) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 972862741193359374) (lf 17114603743) (lf 17114603743))) (node (node (lf 81604190059559036492267526) (lf 3227975) (lf 9530310670) (lf 81604190059559036492267526)) (node (lf 8707709976289488486540) (lf 5756068777307456864272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564335813) (lf 8264961095818015064110) (lf 14564335813) (lf 14564335813)) (node (lf 6912794663) (lf 12349300792) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626131) (lf 3441023) (lf 9076626827968315326484) (lf 99516339626131)) (node (lf 3691421747) (lf 131951059927056) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 9371909859828724056118) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 972874286937866288) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1597579) (lf 1148555360443678910) (lf 1130534364192292972) (lf 1597579)) (node (lf 10478020865789331144716) (lf 954849988058832926) (lf 134152767569976) (lf 10478020865789331144716)) (node (lf 12416622745) (lf 7896017197248293535772) (lf 12416622745) (lf 12416622745)) (node (lf 1777817) (lf 1130481581190922252) (lf 1777817) (lf 1777817))) (node (node (lf 10268778629) (lf 3326245) (lf 134149814779916) (lf 10268778629)) (node (lf 12416589989) (lf 13087801408) (lf 1071946878650482724) (lf 12416589989)) (node (lf 17114325175) (lf 9371909846634584522782) (lf 17114325175) (lf 17114325175)) (node (lf 123709958062288) (lf 792718756500865044) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 783713206178758790) (lf 3473749) (lf 8707610878401625505806) (lf 783713206178758790)) (node (lf 131403519221931) (lf 7822122127965194256400) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388921925) (lf 8855392014166615818286) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 15973179502) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 864780748316999696) (lf 130851950936086) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 86871619387416) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 8265105220901695832128) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057660081) (lf 936849887965347896) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 6124994647185017716744) (lf 10000343173)) (node (lf 10551960982613777399822) (lf 954857689941966892) (lf 130855843250256) (lf 10551960982613777399822)) (node (lf 1548443) (lf 117658213859356) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1130512367516958732) (lf 1826971) (lf 1826971))) (node (node (lf 15944059559941) (lf 3211569) (lf 8781541968785162420236) (lf 15944059559941)) (node (lf 15772000427) (lf 13691805772) (lf 15772000427) (lf 15772000427)) (node (lf 565315) (lf 105564659515436) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1130538756333289492) (lf 1925315) (lf 1925315))) (node (node (lf 79724190736521) (lf 3440993) (lf 6493929535256949604372) (lf 79724190736521)) (node (lf 26941189365777) (lf 7822194185559232315408) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323533) (lf 7896125296833490157620) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823949) (lf 1071946881670430756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615582834823) (lf 774708756306296856) (lf 792716004769005590) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 7527091320773662916632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 123159530176596) (lf 1761367) (lf 1761367)) (node (lf 7852679253) (lf 1130522266879852612) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 5460875833932270125068) (lf 2617368583)) (node (lf 12148121765) (lf 1080959579020197934) (lf 6494001601647080685604) (lf 12148121765)) (node (lf 4362575901) (lf 95668115193886) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 1130484879860072462) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787525) (lf 3391803) (lf 7231799294908138962958) (lf 112709673787525)) (node (lf 90673421238059478307651596) (lf 17046986878) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295801989) (lf 8265096202707324796972) (lf 14295801989) (lf 14295801989)) (node (lf 16443613413) (lf 1130517865746268182) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 3482023) (lf 135249863294996) (lf 14161191059)) (node (lf 16174686383) (lf 9371756716550672252944) (lf 16174686383) (lf 16174686383)) (node (lf 1513271052884082704) (lf 8265006136212335362102) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 140203907735783) (lf 137999850209318) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1253401) (lf 734173611149213724) (lf 129753378816036) (lf 1253401)) (node (lf 101717107859607) (lf 123155503644696) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 698134917183275016) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880247) (lf 138001997692998) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16376332472) (lf 1130534362850115672) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 774706001822973982) (lf 11812012080) (lf 972878684850667668)) (node (lf 12416639157) (lf 7895981168451274506268) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 1130517864806744072) (lf 15101272279) (lf 15101272279))) (node (node (lf 1188959098322862084) (lf 3490077) (lf 8781325796003048243212) (lf 1188959098322862084)) (node (lf 15503581351) (lf 954863182198366262) (lf 8707691955289546227748) (lf 15503581351)) (node (lf 4228309039) (lf 8265060166213724373022) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 1071941932995690510) (lf 17114587295) (lf 17114587295))) (node (node (lf 87420906365067) (lf 3375437) (lf 135249460641806) (lf 87420906365067)) (node (lf 26941189349415) (lf 6715299469142098378768) (lf 26941189349415) (lf 26941189349415)) (node (lf 118761216065732) (lf 7896071250339426730030) (lf 118761216065732) (lf 118761216065732)) (node (lf 16577781959) (lf 16845930564) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339658901) (lf 734170311808974864) (lf 1062930883168501780) (lf 99516339658901)) (node (lf 16308936883) (lf 9371954874934276915216) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 7822338327135587500096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 1062946279485440048) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1089541) (lf 1040497) (lf 1108016360619688046) (lf 1089541)) (node (lf 85837127663780156267462668) (lf 1008893184392585246) (lf 13154189380) (lf 85837127663780156267462668)) (node (lf 1581241) (lf 8264961085922410414108) (lf 1581241) (lf 1581241)) (node (lf 778315) (lf 1130485979237498892) (lf 778315) (lf 778315))) (node (node (lf 1187977) (lf 3260711) (lf 6789140486433576091660) (lf 1187977)) (node (lf 828759099600830600) (lf 963875884313002048) (lf 891809490222497840) (lf 828759099600830600)) (node (lf 1581121) (lf 7084333445201925619756) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 882790749048438804) (lf 843843) (lf 843843))) (node (node (lf 44531361898509) (lf 3408215) (lf 7969876223440722624526) (lf 44531361898509)) (node (lf 96218744414351) (lf 6420178585559972954128) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 9371909855430677545006) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 16510050422) (lf 1941613) (lf 1941613))) (node (node (lf 30238650343447) (lf 9664225296) (lf 6493992586751244533782) (lf 30238650343447)) (node (lf 101716973740181) (lf 7527046284777389129752) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 9371954901322555981888) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919390896) (lf 138001058168888) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 675614717875765256) (lf 11074117765)) (node (lf 999903581552459926) (lf 1080958479508570156) (lf 129756868477016) (lf 999903581552459926)) (node (lf 1564827) (lf 7896161312436369653788) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1130522263121756172) (lf 2056395) (lf 2056395))) (node (node (lf 42334217707533) (lf 3391797) (lf 5534689832924518449166) (lf 42334217707533)) (node (lf 1417261) (lf 1080976073842098252) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 8855301941074556616748) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1130493676490096662) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697059465) (lf 3178857) (lf 9002686729286012026900) (lf 114908697059465)) (node (lf 35737416605713) (lf 6641611572038928285712) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629901) (lf 131953475846196) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218402152652) (lf 1130500274633703462) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 118208171532435) (lf 864780748853870616) (lf 882787997316579350) (lf 118208171532435)) (node (lf 31339772796967) (lf 9371765728147973521432) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 131955757547606) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 1130533261996294212) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 7305550241306580729868) (lf 4765048839)) (node (lf 15369412773) (lf 864790095440904244) (lf 7969741127546529169444) (lf 15369412773)) (node (lf 499765) (lf 8264952079822667284510) (lf 499765) (lf 499765)) (node (lf 15101304989) (lf 10403037198) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049477) (lf 3375425) (lf 675618016410648590) (lf 95118293049477)) (node (lf 130303739125925) (lf 1008922871206674499) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 8855401020266358947884) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1130533258909286422) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3252619) (lf 738671709728833556) (lf 1220629)) (node (lf 12953460909) (lf 9371765723749927010320) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 7822338321638029361206) (lf 14027432081) (lf 14027432081)) (node (lf 140203773452463) (lf 1130534359494672422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31337759301641) (lf 810737553593761820) (lf 96768163708966) (lf 31337759301641)) (node (lf 135801968320663) (lf 8855392002071987912728) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 698139315229851656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 1130534361642156102) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1335429) (lf 958573) (lf 129752774836328) (lf 1335429)) (node (lf 1269787) (lf 819744752982736926) (lf 135251742343216) (lf 1269787)) (node (lf 106115288719513) (lf 7084333436405832597532) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 1130533257969762312) (lf 15101272277) (lf 15101272277))) (node (node (lf 9731907719) (lf 3440927) (lf 101164465455116) (lf 9731907719)) (node (lf 127005875364007) (lf 1144014371850010678) (lf 882795693897973796) (lf 127005875364007)) (node (lf 8523341871) (lf 123155906297886) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 1130538755930636302) (lf 6510288977) (lf 6510288977))) (node (node (lf 96217938927759) (lf 3490125) (lf 7231862345302922264590) (lf 96217938927759)) (node (lf 61026184060943) (lf 7895891089861657165840) (lf 61026184060943) (lf 61026184060943)) (node (lf 118761216049288) (lf 7896125293534955274286) (lf 118761216049288) (lf 118761216049288)) (node (lf 1621357445551800420) (lf 13959913552) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 117110136316053) (lf 878287698908119056) (lf 91269531746326) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 7084252369413516525592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 117660629778496) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722499121) (lf 1098975076504469552) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4630585349) (lf 8523751489) (lf 78074452492296) (lf 4630585349)) (node (lf 990878240020267148) (lf 783720904101576748) (lf 114362497499206) (lf 990878240020267148)) (node (lf 499755) (lf 8265006121918684200988) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 747682759690207244) (lf 1827037) (lf 1827037))) (node (node (lf 11476770955) (lf 3391789) (lf 738667311682322444) (lf 11476770955)) (node (lf 101166882275464) (lf 1008911876090257472) (lf 972885278631592004) (lf 101166882275464)) (node (lf 106115691389105) (lf 8855220876281263800364) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990885) (lf 936833944576983060) (lf 1990885) (lf 1990885))) (node (node (lf 26939175837705) (lf 3277145) (lf 7969930266636251168782) (lf 26939175837705)) (node (lf 7010555477762724118670) (lf 7526983229984559317008) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 8264961099116549947444) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 792723704772952100) (lf 7584194605) (lf 7584194605))) (node (node (lf 47832447049751) (lf 1008895936393117712) (lf 7969732112650693017622) (lf 47832447049751)) (node (lf 134702591025317) (lf 95667712540696) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 131955086458956) (lf 121510330671253) (lf 121510330671253)) (node (lf 13651122103080490516530) (lf 1098979474550980664) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 114358336749576) (lf 13221798021)) (node (lf 319523) (lf 819750800632234030) (lf 15972810856) (lf 319523)) (node (lf 2056371) (lf 9371954881531346681884) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 1130533258238197772) (lf 6510321749) (lf 6510321749))) (node (node (lf 86321394720907) (lf 3359031) (lf 7969660050658608447502) (lf 86321394720907)) (node (lf 26941055082509) (lf 14227767363) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 8265060173910305767468) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1130500273559961622) (lf 7047258181) (lf 7047258181))) (node (node (lf 792713258540826760) (lf 3309929) (lf 101165002326036) (lf 792713258540826760)) (node (lf 11216124826914795126800) (lf 7822203192758487072784) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854109071898132620) (lf 8855392017465150701620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 1130511269750145062) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782210711) (lf 954852741401444376) (lf 91270471270436) (lf 118209782210711)) (node (lf 65424767508503) (lf 8265006119719660945432) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 139654083887216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1103514964915290292) (lf 1130537660042870852) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 5534689831825006821388) (lf 13355786375)) (node (lf 125905692565637) (lf 12080144436) (lf 7231916400593078714404) (lf 125905692565637)) (node (lf 12953559221) (lf 100066161770526) (lf 12953559221) (lf 12953559221)) (node (lf 1008927826794610844) (lf 792718756098211854) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 6346382602072256233604) (lf 3547567) (lf 90169483231246) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 1080981569252753494) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430036103) (lf 9372026947921477763116) (lf 14430036103) (lf 14430036103)) (node (lf 7449944167) (lf 1130538756467507222) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004497941) (lf 3375485) (lf 7305658332095684329492) (lf 29139004497941)) (node (lf 132504104607917) (lf 8855301925681393827856) (lf 132504104607917) (lf 132504104607917)) (node (lf 16175079633) (lf 117659958689846) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262788374702) (lf 1130538757541249062) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 48929945329673) (lf 918823944650850332) (lf 114360350015526) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 9371954879332323426328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 16845438984) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323415) (lf 1130538759688732742) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 1335431) (lf 14093884494345342271550) (lf 134150821412968) (lf 1335431)) (node (lf 1302683) (lf 918821190502998046) (lf 118759604551736) (lf 1302683)) (node (lf 12416639129) (lf 8264925057125391384604) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 1130537656016338952) (lf 14564368537) (lf 14564368537))) (node (node (lf 84122371432581) (lf 3178789) (lf 118756651761676) (lf 84122371432581)) (node (lf 11208532105) (lf 918841539252813888) (lf 891802893152731172) (lf 11208532105)) (node (lf 12953575583) (lf 8265096195010743402526) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 16845537300) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 711647915559436422) (lf 3293521) (lf 9002749776382260445198) (lf 711647915559436422)) (node (lf 61026049777679) (lf 6346382602065745772560) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 123156980039726) (lf 15772262603) (lf 15772262603)) (node (lf 197919610052710) (lf 1269864) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 117110136283269) (lf 878296495001272336) (lf 114359276273686) (lf 117110136283269)) (node (lf 64324987412517) (lf 8855139800492854706200) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 7896161332227578953792) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7583965233) (lf 882806692436803640) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 2483200005) (lf 794689) (lf 6124985639985762959368) (lf 2483200005)) (node (lf 1302559) (lf 918828892922937388) (lf 130855172161606) (lf 1302559)) (node (lf 11584834534455200006170) (lf 7896125283639350624284) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810587) (lf 1130504670935449612) (lf 1810587) (lf 1810587))) (node (node (lf 7453250302387237781643) (lf 3408175) (lf 9076536751577721241612) (lf 7453250302387237781643)) (node (lf 3154468875) (lf 1144019869408149568) (lf 3154468875) (lf 3154468875)) (node (lf 106115624304824) (lf 8264952087519248678956) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1062934734143586324) (lf 1990887) (lf 1990887))) (node (node (lf 10035244958226898321416) (lf 3539291) (lf 9076770939857856561166) (lf 10035244958226898321416)) (node (lf 8781505959783715618958) (lf 6420241635954756255760) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301381) (lf 7896071253637961613364) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 1130512369127571492) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118207768879251) (lf 1144003925214478352) (lf 6789149499130388987926) (lf 118207768879251)) (node (lf 134702322458773) (lf 7084360455804573614104) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 9371909871923351961676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 891820488761327684) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 134149546344456) (lf 1543577607)) (node (lf 1466531) (lf 11678277678) (lf 134156257230956) (lf 1466531)) (node (lf 9224227824150015983770) (lf 7895981169550786134046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 1130537656284774412) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093899) (lf 3178809) (lf 82472901722126) (lf 112710479093899)) (node (lf 59926403915789) (lf 15033983072) (lf 59926403915789) (lf 59926403915789)) (node (lf 11953940565910645915652) (lf 123156845821996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 1130511268676403222) (lf 7315693605) (lf 7315693605))) (node (node (lf 936845489248239752) (lf 3244397) (lf 9932963860) (lf 936845489248239752)) (node (lf 97318524526737) (lf 7527082309176361648144) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192781) (lf 9371954894725486215220) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834670) (lf 1130517866820010022) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7896026205551489900690) (lf 1008895936929988632) (lf 108862657576996) (lf 7896026205551489900690)) (node (lf 93696104730989123407855654) (lf 7896125281440327368728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 65427854778423) (lf 1130517868967493702) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 11208417415) (lf 3277079) (lf 7969660049559096819724) (lf 11208417415)) (node (lf 30239724199943) (lf 1008905279020490804) (lf 8707655926492527198244) (lf 30239724199943)) (node (lf 12685058205) (lf 7527136360068471586846) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 891797947900542990) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046286980775231620) (lf 3293509) (lf 107761669537806) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 1144037461594194016) (lf 130303739076749) (lf 130303739076749)) (node (lf 13356277897) (lf 7084369475098456277038) (lf 13356277897) (lf 13356277897)) (node (lf 7449927751) (lf 16845684774) (lf 7449927751) (lf 7449927751))) (node (node (lf 83418980732527781374738436) (lf 3473789) (lf 7969786154746709934100) (lf 83418980732527781374738436)) (node (lf 16174686353) (lf 9371864802941729341456) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898653840) (lf 8265096208204882935862) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856946281) (lf 891809493645049904) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573011789929414664) (lf 10469531676) (lf 130853024677926) (lf 10330573011789929414664)) (node (lf 35737953558581) (lf 7084261378811794538524) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346977364) (lf 792718755695558664) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577896633) (lf 1130533262801600592) (lf 16577896633) (lf 16577896633)))))))
set_option maxRecDepth 524288 in
private def p35459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d1e25088110fc620a2127c21f049d4ce63438811094220aa983c681043606c412185d58baa215444b521b995620bc654515b97ea20bc5fb4849898a36bc4178dac898b20f44198de483572fd441e8bd6834b069400a81aa8987131422084c2908f217c0078849108d238e3948522914f02e429c80fa89f3020427c488590221f8c41486410f85212e1ae93068c0725c444244f989a217a438784f8811312ac416400b8f0e1bdc38f400980be0184031805d0252022409c8137268e002491b9101233a48248fa83290c061bd400541258db2098a005d23b0016000414d82a123be486c36c81248c07016c91d825b00160004150829924360a6c1f791df24821b6437c81258e3a25444aa884910962284471826308120b3c16f84af247a1e9c1c14009826e04a402f806100ba016c26880091d92437c8cb919906521c4c09284f926621a34252824e8013134409b81390252018402e805b0012180c905910323ee229c389934b2661180e0048137011204a4030805d00b6180c453934d00b61c4c998936307de441c885910f0f4a1be43ba84fb0e4e43fc9a89108914f229c87c832d23fd229e19583292215180e87d91ef24260cd49b14009826e04e4030805d00b6002c00080092416440c8fb83292662490c1f383ef05361bdc90e91e10db2229c38e922d12a22124450826507320e841d1915b2492058c02a85b9034e082440640098252018402e805b0012180c8fd933926c6441a99cc329220d180e004808900c20174301934d0252016c99c9363a6621c4c268934b824a075c27c4603801204dc044806100ba4d8c301934aa6c70ca499cc4fb21fe229c14d90f68013134409b808900c2018c02d91ef0e26140427c920f241a171c27d86f7240e229c006800923b216442c99155242a058c02983bf034e4d8c0e59338a6e3107c406536f894e209a2dac7a50eed169e2d385b50ca521ee37b87830e3d0036006800110f54db61c9845ea6d719c42ab536987160fca470d35711c14d9e01181dc926f25cc4a74601909624dc300536582c60782416c81110594d7e4b188e2a68f04dc02f806100ba016c1e6934726ca437c8cb919906524cc29a3c3cd026e04e4030806300ba016c0058001246e440490491f50652096c14c86b30d7a1bd4386829b247e48ec8ef86d9114e1c749a389511092228413182cf05be4d7c91e5365826e04e4044806126ca47dc8f7934d8c0613ec8f9460380b614048fc91fb09a204a49a691ff0e1613e42f486030df2480a9a6c05b23f61bdc26881290c0613e435986bd0e1e480c9a685250a5e229c8fe91d70f4e0bd43a94603a3f61b5c2e385e924064d34292852f0e3a180c8fe5365879a04dc09c805d00b64cc49b2920b0652440a9b2c05b079a4cc409b806100ba4d949a5c4fb26954d961e6805b266201749b1832b06520a6c8859107114e43da9b1c71309a204dc02e805b21f60cd427c9213241e14042f488a723b20a744065361899e096402b802ca6bf15043d38752a6bb1644300496ba6b21c72427c84f12d54d6e7488e8f0ca54d669ab895082ff250447f40098b2a0024000817ea6af25d4450460392aa1e9c425857f126e1a44301535582ca117a9a9c1632653014c1df81a6914f1bdc36b800b00024ca438e80cf12b2098c429c853114d4c7e01680bf844602fa43dc6d70e3a4c5426f417f8c024c7c49a8975019a21ec0bf53518a5e4c5a9a7c963126d4cfe9898e7691274cfc449534d8df24c5a9a5d0ff240e0ca48f9534990220a64386871110594d1e915933123e54d1612d8298a687058c0ed46a18ad61a82963c66f258d4d062408238a67f26144a1533d83360624016533b85860cf299cd209266247ba11cc67304714cde387933589a213e2999c4d10e2613e2992c21d26494cc612d871305314cbe23d84c0a65b161c2e1532b91fa21ae4b7886aa6531bdc98b53238c4e4aea46ac21d2645216e42d88d4a64f25d447d495f801a000436e873f09ba257c4b788fc925b2614496493390f2251245bc97b116d24c64a4893290ab215449853258cea4c8e23d823aa64323fc4a088a4a63f003400084db0c0223ec4ba8934a59319d4964531d91a225c4445531b85864be298cc42f1019209e4088826a62f003400086d709ba1c7498ac8fb12ea2542989c21f0446047a988c7270ea14c161b19304a61f23444b8897ca61b0b0c19c530b84d60c0a984c6b30d6a1dc24c0d2c513014c1e23c84baa60b10b425d530388464b32980c0f104754bfe12e825f08bd4bf61618306a5f7121c971485790ae21dc0a1488991e221e64bd888890b3216443c52f984ce11f418042518236094297bc16b049d4bd61d588f1119f25ec46752f389a6135432952f18b061752977c73705cd4bb61c592eb858611f422f52e9843219a411552e788fe063c95e52e5847608dc23f81a6a5c70e1c1f052e18836084a96fc21f0386093a3bcc97311511dde3bb86bd0ef1048e091801b024923d642d88f4a5bb071c10948c192ce230245ec98511794b6e0b1802ca5b3087c12852d78b0e16fa4bcc97b12f14b5647792d3930a224a44dc94911354b4622183f2a59f1084966c47709754b2e23e8302a593087407a92c7890208ea962c859111d4b0e10c80cb045a4b060a192bf911225ec4394239843a064411c52bd843a08e295dc0b10429) (ReplayFast.packedGroup 6 0x2044080533181064cc2a5ac06900de4442a59c453089a0fcaa58c1bb005952be087802ca95b1ee43fd541b8dae0a2637e825729320a221d9c3b308bd0c2e0b1941a860b0c14222830aa95701dc99a54a98166042aa53c041037152960d0802301ed528e37c9499280d24dea0e93a891531bec454893727c54bb625192ec911f223c21f894911d5240e1cc81a6916723b445948a984ae13244548903051213cc1e685c703c1137601e80cf09b94e5612b800b062a4e529cbc257062a1e1c9cb54a183c2527e011812081131a2c044440b895e102aa4ec04126f24c540dc549b926a52669c9871ca79b1b5c37d93cc8eb319d43ac492392f6248a0dcc4c70dae06e2a4bc25b05695256030871d27a6521a444c8890969520e2649482a927020499953d585f24f522dbc083266516a62db85a8a9231b9c3a744df898e137aa47c257051150f612b86fd2879523637d93a8a853095ca24831f2851522e37d9412a91304ac04753bf80fe096c1f793bea90f00cc0fb8090a90b15343a754838b9613caa40c79b0e3d503612b940ca8ff1bf4a16547d8172194aa3dc07d266951e636b86f728ef1e1c38d5475826e023aa39c6d527c551c6393874e92b3256443353d3a7a6219aa37c7930e3516962d28652a8db19c42df495d92ea25723e5c6e10b361f2a46fc3d511be24d2436c97310d91cfe16d86dd0a5e1cfaa35c023024d1d863b08965916623b44b254698d0e1a92a33c2db0a5e0352472c98511ca10faa32c4a109810c9e193845ea85b095ca16545b8b96516aa31c6c50ee9516e264870728b651861e9942ea8bf128496745c58fe60fda2e0c5c10c721712a12c06f284951763f985f0a8b7152c2795459a752515e085886f120d51563398236a8a71ad43ba48c5918a22a2a28c445066d21f64b9887ca87b0f4c1445425a84a152c49a53b180c650f4048493584ae4ec247dc8fb0b2a25d449a86048e7f1c8c39f544f87720692a26c6c10d8600b2a25c30d02414d9e9b3811ea83313241ed9405285e152ea0c890a8a7b152c29e8652a8931bfc9d4544792ea23ec2f954458fc61b3a4a5c063284923fe4ba894b0d61213e42788fe92db25cc4b65443816a0524090544184ae01849d8c7052761025639387528127024c0008094a87f131c01b84dea87b219c476890d275550ee3938774a873081c9b25437859e1d4aa1ac879112950ce165845ea7334e6447d5431806e17caa17c2570e0e0a229cfc25703de0f4c9cf8092a85b0c4c143542b861a049aa14c90b28320a1aa13c04d26e9509626487030b9213caa11c4ad28431a3c127541f92ae1c729fbc95911650bde37e83d327ee4e4ca0a42ed85ee0bb422f541da64e2412a0dc3b9034d50664a088b0a82f0be42a680faa82b1b4c38e541390ce23b448693a8a8231c243fd86c50ef5503e9c1894ea81b0c5414345f3898e1b842c984de8be317c432085f2a817161c2f754098f721bb436741b98b2a137a002c05f03720014048540787b64fda4acc8ed12b21c62a02c7030b9e13ca1d7c04d004602dc1d7845ea8074f8c031886592ae02441fcc94110c90fde1fb844b07f15006022814727854dee12a937aa7ef095c9fb53ff84ae0f5414493930e3d22b6456886f92de21ba9fec0150022076a9fdc01103b94fe612b8287273a02429fbc6fd00d60a2243fc96310fd0f2e3f587ed03bd0f1e1e58443078d4fd60c886730b7d4fce31e8637094e20a20f1c1e322ae07dc90f41e383ea07ec8ae41df83c600740ef53f18fda4dba9f7d3ef22ba487c0f591a0a7df4fbc8ab81f322814fbe0fc81ed23354fb60b181a0a7d715dc9f4c6230d4d1d6601180df25c91d563ac86b50ea94f9e351850d0d494f964bf88b992ce22e29f1c6fb0e394f8615e8324a7bf1bc413d45a98b52194a9eec0b501ed0a6625284a905314f6e26786f104f6061c0ce802d01be13b29ecc4a307e14f5e0b181dca7ab1ba42a6875889e3132427853d391da25629e8c6e9262113c62788720a79f1bf403793cd8e3a4f2e4a7897312064ea2131c25500760b7c13153c982c6069a9e3c0b502414f1605a811ca78702d407d52f7843e4bdc32953c184b64efe3888298a77b133c335866d09d94eee1b793b9885e130a354c36f09811a9e35486370d4d261e1f0898711b725c446d44f1929e4e0c278423b843a08ea9dbc0b501f14ed6111821d01f14ece05a811e875f0ebc0d042c584ba0b14016539180c64e429d8c3d505114ebe24e84baa75b007c36753ab8e0e4ea626484f0a74f132403784f2a74b0e2c22f53a380aa068a9d0c25b0e1a1b3a9cfc289273b1de442e539b811e2286450939992ea217a4a9c953119325bc46453978e364e5614393938ef2253a48fc941123d23164b988c4a7231324278808f271f240c4b9885ca71b0074011811ea71725f4492c97112494e2636788130f7e194a9c3c4c709b94e1644f938392e6240a9c0c63f0ca2154a58bc25504c52c3e19b877496132c5c58781b716114df6409937ca6ff131c36b84dca6fb1eec329537b87421b6401f8264a6f31b5c38e48df880e22a44b988dea6ef4ddc09d812d22054dde835813521394dd60b181a2a6e7093c25684a90eed040634784ad105503f607e801302014d8e2b08142a5bf129496f53518ce213842a9534d90221a2c3fc8828a697086c24881af0489)) (q (ReplayFast.packedGroup 6 0x4a1c36b86fd013a1c74a51894f25224e0c47193372511247e15684ff123a42bc944491d80ca50f43bc891c8213042487b4721929e136e9c188e282c31de43904109a3c204248dc91ad0dfa05848da88e32706253c26d891f26f246ca48fc71f282a1df49ea91ba89b746e48de90850a1604bc48f91b682c30ab404e84ff266e46c2084c2ad013a02c405780a923c204240b090b10a1e42cc94f9271251a4a5c03488e312de152c48292a7079a0f5499381e12556058c8b7804109b6166c3fe92a8a16742cc936926b00d24f32859d1e129a642cc944928711c61b5c2a5890527060f34993894f03c2516c01181630f2245b4947804105f245ca859c067216624d485a91dea2e74e1c29280faa17f12b485bc68f25b142d64719383129e1c7436a86d725321ff494d50b391621de4485894f11c64de494950b182c204248f290b124da01a437d93a92706253c38f94150efa4f5493950b1a3c2477c857c8e321574e0c48ec94f10dd0586156809d0162141427f816124d24a3494380670dae24740b181e1131b0f34144491da51a1bf4945416182c2479226dc4db09be149429486d1254a0be43d1809482c3475c0338161252a1b5c4b884f92545058637e806723ba1b5ca0d949d12e20f340f0816309f245ca084c2ad013a02c48f0898d216e42bc85a90ab021249b448e926a8213095c0848161098e4a4a855d0b3215642c485ec8e321771b5c9c190b9929e4f8a0b0c0b300ce534c0849293007a058285ac0b1216e027428590b9216942be9449269021242ba85ad29d24de042485a50b7a53e49c408490b6a173478c85990ab00d2509437d88e312de152c85f938321760f34384894f03c251cca0a8029217a42e498fc7271291478e097891e920f255c437c7990e3d042603380b3025e238c2a58907079a21bc0ef823f02112636156809d016202bc05491e10a0a13fc4c65169a64e25449bc4161a89223e43bc800f291e058483dc3cd03c1247e3cc86970ad2247c38f498d89a2263483d816327ae0784252933509f24b6436194b30c864c7a83dd15123b626460fc91e2931b5204268898f131a07740f0802d094a13e496c94b30c8602fa4c6c98d132205840b1816b23ba526c8b4907b22de019c059803d296d526e8ee898d13220104a4d926f216a4a8403394d6a93747742ca8b150b7a19c4a4d8b10a9c7062c0b654e18daa1c72a24c03d2891537e3ce871e8dc31b8426f54dd836613caa6cc5cb29b1536e4a78779291d5366400911aa9af02cca5b54d58dae25eaa69c6fd0e0e4a7a456c1351159534623d92bca99f127c12548b3a35a019c8da88b3235d53361e9854aa5174a1c8b6928d293a4a2aa65c5952159532668e81b71a05531e33a8236a96f52dca24541da83a13caa62c671298716f4a60c6490aa546f684291b9236a46cc48ec6fb00d200f449b944891fb247447e51b1a37246c48d991bd235a1b5c0338970a97f227431a4721929e1c7e39086ab0e3d52f63478252a97700b4a5cc521017d3cfe79e8f3f0ca552de00788f8a93714ac8485481a1ee04bc848547fa62a516a9fcd39328b542b6a2d86d70082254499384de8073499c01c854b27f20f34a1c4039a96a13248899267215a095c471854b016600e448683cd10a205840f0546f80ce51faa30c6fd050d247e48f8956a8b71b5c38d48ad80ce0c4c14388ad0219152e471854b2755515696884bca89314ac9bf5429901e1ee4406541980d222caa04c06925f71bec3ce92faa80b1beca4e53ff81ae00b29fcd4b522d6434c4599168a7b71a2496c53978cde08da9a4c6870cda1a92980c6410b7d22ce4718707062624344598286a5f74ea49c1894f0e3d0ebe11183aea5df1bf49ff52e580c24fe2961c25927b5262e10e92e4930b11c4961497b8dfa4e5a4bac6d328dd137626384dc92e71bf4a4049718dfa526a4b7c6ff2851237e03088de92d301bca2d496784b64d224b1c47325dd256e02e947e8e7f1e0439f494d80c250b24a4c4cf281125060379418927f1324a02493d80de5182092c255024908ae10c822a8483086c12042478436091a494c6752601099612a8264845b0864116422f843208ba113c219044d08a610c822889b3131c26c44db898e136a47bc3ff25f5091610d82448487086c121428384ae0a0a279c4c909e50a1e12b8286850b095c14242518952094244ec8f71139224647b8890922f252449448ed9292245a428c8ed10a1219e4768866909b2504426490b9282242a48ac967122921de4b3887691a325c446848e992f623a2422c97b108924464bd891091d7261447548d7930a235a49dc963131524764b7891c90d325d4434400f92e6003a3dbc9690f6d1c964ad87248d6325343584635927e18d249cc93d0c6923ae49c863491d324ec31a443f91d610fa473c8e9087d2116473843e801f2114007484d909a003a428c851001d50be10e9454a7bf01a4a2453ab80de50ba14cc25b05314b1e12c93de84c71b7c13148e380de4eaa269c4d311c5212e24e884a90570874963416d844205b23e1c8130f850b3612e82cc904b20444124829902220a2396c8111055148e2698522846b087411a4237843a08da11ec21d047909ee12c827a89db133c276458f902a1cb21cbc25f072d135626a858e849b087c1264253843e094a125c21f04954d36253934c8203) (q (ReplayFast.packedGroup 6 0x161c2f6554d8af21a9a962c6692589552e218954986de130aaa3c6850c221a8aaa2c07b0059550e04c82b8aa8310c426148dd91822372a9fc74b01da0c1aa9ec49b083212eaa9dc68925bd54e624d8419097d546e254951aa58b0e1c23787c902fa0eac46988d1258a25f4117881b01821cbc183553782ee08aa987d30f075554d62c385baaa6718bc29a55318d0e5472a97c19d257954b621284c2aa5724942ce55298d0a183c351552786d2549624e84c0aa4719bca685521873e0ba2a8ac6852a29197e235865f01a2547e0be822eaa3b1864a8c551b822e4f6aa8cc66b0d45545e216837b0985545630386a2aa270dec9dc52cd822e0cf20fed2cd03f924c64988988aa23148c329550f81d208ea966c8791105103624d840d2599543620c84c2aa170a2c19b53638cde23528e0c66f0475105e24d8417097d418e0678105068e091c9b1904b90ee2262823d1c1209601bc0369046a0974704831806b2095470602f806100c64702a84c0610e0e02449c784f2aa0f1b9493e5505a51a0e8c470550380ba04c4046527b83ea49ec4508092a35f058c104804d235d4b6e03c92daaa0304f404954ff82c64d82a7ec707050d53ee93e8137273503d613d80f5034953e603d911ca9ef16cc994546b80f251ac0f254f58db200d442f885d26ae1de4092826528c211ac15e94eea9e700d409b939b28fd53c60488009012553be37e806128c2523c1c394ed891e239e19288c111cd53ae37e86d9250153a634388288dc300cca4393990371166e2cd86e0a9cf00dca0154e587f253664ab94d78dfa1c72a69c6fd26f10c7636c80350dfa017442f885d26ae1de4092826512b65184a47838708d60c6418e88b591ca22d417354638d7e518aa5bc033237552ce2ef9334a95f1b8c1d3808d11420992481c6e51205528e0ae80fca9371ef41cb5489809a133c2dc802d09da037c0d4548582624e42a41c6d5006607d4a0145e78bce4cd2a40c031281951fe36c927ca8af1bc402b84eca87b02e4269541fa4ce024aa06c08f24cf0fe493354098df600d49fcc6d925414f5e0189390a7ab0b3422f53338e560b32995c03701214bee3be871ea587059c26a52ab8db21bdc3c392a98e2e49f2953c03100ba5222952c163076a069a951c0310dee04e43c292a192b2023a194c32928854a7e1fc941ea53b0fe44ab800aa5370c7ca30529983f6024a94bd2c301ed4a560f4809089e31bdc3c284f0a5271c04a0652918e022532946c3a325194a3e3729386a50b1c04018812b25094a363718264a5171bfc01881392721163e28f858e91c32384203528980f2447a8dcc59523714a1e380806102664a1618f9283811e4e7414352818f3a1c6a857d0af270d49fe0388147016a447a93ec03b05ae2c5a93dc0410742099293cc06b07a6523a93bc925127149ce8d88950a4e30e2c25183f4a4df0d5c4a9871ea4db18dc2f7526b88fa4bf2934c1bf02d91c5e9ab8716a4cf255c38f51e380861b948dd83a1237b24044298264a377165426f51b98dca2c5c99084dea36f11341834601a22a172c3008908a36b1bf48d9d37b0db225aa8d8d35704c946be2d981a6a35b0f4ca0d5173831e45be23f916d8cea4af28b5c0430db21c6c4a8932726ae4e1c58b8525059e5002890c32d0241240e02184df04ca1644481491f8dfa247a2adc061290d15562aa863b0ab541ee3bc911f2756008c83d511f8e0e01bc3bc944b050d447619a911b8e1a4d1288cc163295e4f5a88bd47f289116b637d93ca8b4b16b42d2511580da520a01cc03921ed444e20b84baa223126c25e50d391d2251285ac06927be0c5ca2b50b385961b3a858d3150e3d1c5e4a88716a15716e42764039a3ca478401c80690df642ac9d440b78e5602dc16640398072477a857d3150e2d00e601c80752665421624f84c096131f542dd48fd91fa512206ac6dd016600f416d80d526564e1a48ec5bb034d246e294937e91f73254456c1af1aed1e7e222823a8c0b1b5438b45ff80d650f22b4c49d097d042647d94a680cb1c2c99a4039a3c2042401c8064821b19ac2de4065a23a49c493e9419253e14149508313026a019c05880af00ca46e43cf86970ad2246c4368779021a0a0c11f83cd035e2c22032c09d0162247488e927124fa0ac4456823f083a077a01cc1090562478401c85ff00ca4444889911900d61bf43ce89410e3e44844a7938329b213ca032c0650c0a499c97d926c8c0b058485792788bff141427f86052222446c88b806b0dfa1b5c9bc94a305122554890934f0ffe17fc88f4605a3ae019437e816124f649dc36b937929460a244aa9285269e1ffc94185ff8b261a5c30281b30bfd00e6084803923c1247ea37879d27f100e6158809d0162247c01c9111222644643ce88b38e421c7a01cc8b30072499ca04926c8073019c37e816124f2238c4b7803927064a044a7871f0e3a50543be86d10dae49fc93b87272909247e04e80b10152141427f891f21c2444488d91170dfa1b5ca4e90d302c650e41e6840f0512069c2c8800c923f475c0b0927b123e49da0b0d46f0f3a058248fc6fd00ce1b5c9bc949d0512253c1e6877928de46bca1c916a821304248f2491d8dea4cd2084c109055a2474888911500d61bf4a1e83d31162242c14486d7222e142c27f911b2906446248ec10923c2475c48f891d055a) (ReplayFast.packedGroup 6 0x519c7e84e5580c61e041ab82db1c8238a472286dd296e4e1c72685011ed1257e02f8063044608849b0821f03ce39544af81dd03b63a341f38eb303ea3e8a746c05f12be0a7474685df03ea07ec75c495f8f021c8c716895f1db93a363c087231c7a3e7c4afc2db0a5e257a72acec303ea0a747d948cb805e37fc71a8f47026e1e041ab88c7119625741fc873f1e76015475094f11c2b088410f81e703ea07a479c8ecd118b0f9c0ed47618ec2231477c4961a7a6023a462c9610ec23c9c6ff878104c6228c46488c50446087c0938e6e92c327ac3b08f271bfe1e0471a86df005e2c5c9ab89511ca21bdc38d48c5862e04b41ab47619e4e27ac3c080530092088c1109361005e1d8416d89611c0a3abc09b8e151eaa0c54380806106ae23141434e15844608849b0829d1f3e3f240fa86f712ea4f4ca7849618a5e1b7439f896102fe4e1a3b0c7810e460124111822126c239046f386dd0ec238dc72886f72bd51d8618a870100c21d841434dff9bfe57c472a4dff85ae0b6c7a24ac7958e0c5c1898f6c958f1944323863f0c9a39cc18a935a93f7088c10f812693d7111c22c83070ca2088431f822313d63e3c71d89fb1e6e0b7c5638e8d0ab12b1e79b82df0442088c7e6852d0a5e3e0c7bd84cf005a096c28482b293f738ec7c7844708b20c1c3288221043a18fc111825926c200b42ac8f7b09a214bc36e803d1efe29044fd80cb13564e1c05789011bfe219cafc4a5d9eaa0c4c73d49eb9c2a111c22c830713d61944110863f04463afc16c82db1c6a09649b0802d0ab229747b48ac694bb0b6c2688e450446088416c8e3526c2390431f86510ab238dc22c844f202e0cdc71283130e7a297280bc06f0e0e053c6f380371ffb088c10f812726260c3409492829fd34e740474ebf888e11641838ebe9f9b08841118a3f148200b27b4cf690a5a14a47204f699c9214bc7e14ebf8442088c5218a45948a00b2746c4cf148600b20a7c14f262538562238459060e08841118e551c2a00b412c8f4505ae290a70ac44708b20c1c4f58f691caa088c10f84cf09a23f347f4803d0e0e01bc70a8f4505ae1b9458b8e8d113d385635c827b1c2a405a746c779285a0a1ca158e8c9c2b3da42688fe900de1c1c2678fcd0dae385475f890b27513afe03787070446087c458895728de0a1c9408e8d061a3ff40a7811c9c2b133c7e684d11fd23da4037803d1c2a0adc09b83b5076e023c75f902910be4c9c2cd49eb8ca2088431f822304b600b426784d10ab257d472a8fcd1fd200f44f58f45053e385480b813700c61bec36b929f011d27ae2678fcd007a087416b8a4113d6033480b899f09a23fa409288a5015e0fe470a95f980c6023aafac63f0ca2133c2ac84d12bea0b6436f8a412bf6390472280432bf23942afdc4cf007614bc7e482d909a2133c7df86df2bf31e4c37d95f78e2e0492afac4d1099e0874afa82db148227ac297852d019a3f0c4cf8fc90f2615ec52855f5844208747208e451c6a1b7414e829f1c7a379c728803700c61e4c37d871b12a2255c99383f909be02442c881e703ea068c71455f380de25eaaf8c2d91c6957be111822126c2390437b825b2bd600b42688e4527be0a7c38d8e251bce255c01b806307f2023caf6c129262557ae017804900a6379c714871b12ae0fe4af481f5053a38f2af4c223043e024ca818129023e3892af3c1b104855796146828f2669578e068822cabc30a2c20d82b6abbf1d043a386ce91e7236c47955dd902a1ca432955db84ba096c19b55d98ce602f405a8653089208eaaebc65d2a6d07560e781d5005957561df95c0aba70b2419e55d1894a1a340eb824eab9f1974ae555cd894a070c12541c58d1a07141274437894a074c12542eb81e208f2172c2eb086e0b92ae4c3672b91572e23880cb045902563d08094875b0b641d655c985160ceaae3c6610f92206c9c595c48bb7176c32955c58b0617e42d0557581560dfcaba55bd88ca0d14ade55c381560dfc0af55c18dde09eaadfc4ab067f1fac345882886770cfc226833aa85f0644a17559d88fe5672adec2bd05cd56ee3b595b2ab7306442de55b78392084aadac6872b6712ac39655b18cde4b9aad7c0eb046d56b63129556ab571284acf55a98f920eaaad3c42d2b054c1624e9304ab4b1274ad1c4312b0956861a19540922f127448b559f88ee108c25f4369893a0da425d559d831e08d232fc4710cbe1f2444889832afd566e15e88b4ab33059c3df84d4ab2f0b441d4559587ce01fc9a1559388ee12faac8c425097d563e3f6882891b3211446c83dcab1b226c461558b88f654e2ac4d57f130208ba9a4c571269154563359514ab0f0a2c19c558588f612faac1c37d098556060759324922f0d8c26048d3893a0dac26046318756233446988e5122e18c42d0557f8e7a199440d557d8d0e1a8aabdc6ef101555e63b593f0aaef10e41d5557588660ae2ab9c6250d4d55c634286a4aadf1d243a186ceaadb1c9ca4851138936444aa88c5732a2155ae1bb946481b3039406c556984ce0f0206cc0d90059559e3218556aacb03b40af5563832e16faab0c66f10564af402680dd030200b2aafc8db112d55763b584ab067201ec19e555589025552aadc58902d95566448892aaaaf15f435355558cde543aaa9c431097d55460c783c4aa4b11e41ae9524aa9f)))) (q (q (ReplayFast.packedGroup 6 0x3b727a2c03129e24a9c04781e700c2017c4af8ed10e7e39a2451c03105ae51fca7988a3114a017402f88c907f20d5ca78830d03ce257c4fd8e689e3738343be8e4d1c3a388471a80351d7a0fe4779c95725f53af6af4808f03ce017c75e4e219c3a1344110822304b21bac9b0802d1c8200bc0298e291c4257a404681e71d7b257c7164e2190be0fe499389570b3651e4a2d8e5d1cb21be437e87271cc238dc3dc93a09c3b08841118e451c3a1bec03193611c8200dc4b0c96128b5383609e81371c9138066fa8f011c02383409b8e309c1b001c3d0877d1e021944323863f0c9a383470e8e211e7e4aac7f64e2180621df40318e19011e4a747a34e1d9c6a391470cc0632811383600387a11e02088411193611c1a390472c8e45006e51e403189609c1b088c11093610efa38347e88fed0df63822706c22304424d843be86f71e1a3826018945b12ae0fe4702c08f00c63c4a700c0591bf7140478d4df9826204dc7124de7816604b485a48c58bba4cd202ccf010442088c02c88c51bce38149b08df928fe4d5c4a8822304424d846fc86d90e3e4f8c3ce8e0909f63832462cf0d1e02001c22c8221088e087411193610602231471a86d9006a37ec4a8895726ae0fe413295e90732079c0f881f71c5a38a46ffc05527d937ee111822126c238d436c871f27c61e7472284fb1c912316462947f26ae3d12462c137044608849b086e9118a0fe44ab871f00161e747a391e10a820252462c0310442087ca78808f03ce07ec0f880611e723b344628f329bdf39847a594f32556018402e902f1eea1cfc74a405980b23c0266cc06309e5016602c83e987f2255c75f405987d2336402c93271e89016601b86d709ae529c26f85f30b223c1c6fd813729e2023c0f3805900c208747b8944f1d4501666fd8137011e018ca7881f103ce0884111825b053a37bc75980591bfd37be10e821f1bdd37ee10e8e291cba0ee40d281e7040e024402f8e2c9bdf56540d283b91de537ae110821d00a6068a1f4ccd91bce38046f786f50dee1be437e8e191c4237ec1f4934529f20a741868deb1bf204b416b879b24dd37be01e86d70442087438e949d12a237bc993935709be17cca8385911c3a37e41dc80530351336636b8221043a3af438e949d12a2255c993935707f233646f38def007a541c26f85f31bf2164470e80531ed30efc0d44ebd9d7a3d164a88ebf8f361c7a75ec6fd0df60884111932726ae529c3cd871f12ae0fe466c8de71c1237ec6f7950704b637e40298dff89a200b266cc03703f653c4af44cd38e4e4e824f5c25904b60ac24afc221043e177c0ee495d8dae1b647bd80571e6d256637c871c919709cc18048c783f60242435c221044651322abc6bd0ead0956134875283731dfc38c417192ba098a003c0071e01031609d852b1685001e0038f22811b017c0f4808c800f27ac2238459060e194431f864d000e031416d81710372012c02385590b7a028c2ab895f04aa3f0c7b4813b168509562818fc904aa3efa2abc2db0a5e334c5a18557025a04ec732814f1d6d155e2ca8f1a84ab1b7c3c986fb0e2e098a0dcc0071be905c62238459060e27ac0038df5018a012c786863f0ca2012c2ac82db0a5e1434069c0a1168604ec78b40c5805e379c0258049008e39046ff8e351c52394409288a502fe246c0dc8e490a1a3932003ce31000e27ac017844708b20c1c09b80c50aae018c06980d51d1627ec19a8f650e0e3ff206ac0630f261b4c37d92a081a7018c264813705b600bc05988c701aa3f2402b80551e863af412a8263113e228c452800f10d60fe406981710119035609b80d4918f1e4c36986fb12b24a9a2abc02f0aae04dc16d8fe50f26336442f88ab118e0d5c18688cb00aa3acc4fd8e7f28de540c7ac81e903ea1c349a28ee11d1b0f9c7d148cb8ca218fc2ac8fbf0a5e232a66cc6d30ca20884323863f0c9a088c993935704c63cfc9b08fbf163f14bc9c34557826e0b6c328863f0446087c27d85590aae3a340939313066a15ec58f852f19b21e4c78f4b1f9f922c7c7aa4e8d85b639ec745852f0f26232e5a1857b19b1155e09b80d51f921e4c93392a6818b04dc16d808713d600bc2238459060e194431f8557119614b47b48ffb00ae1e4c8f0825528fe227c45188a511920fe41ab830d13f60564741805d018a540a465c6510c7e155c09b82db010e111c22c830711952c7e03086fd1ff9257645283f929e1232e0af8b42818b00bc10e8b43163e26742968f69018a015400781711d6d21a639a8cc08ec34e1c9cc808e8e7f088c10f8335024d035629780d4800f11642278761067a0c344f58447060e088c10f800710d200bc46587810e7e379c02580491c8237fc71a86dd06ae2c5c9ab88c68e7f1e0416d8357118e25749ab873f04c6257e4af8057009637e24afce0500923cea465c6510c7e396470c82db009615647e8852f01422d0a003c459089e1d8419c830d13d600bc0038dff11961b7c58b88a31192257c3ca835692bf116422795ed0679001e22c844f0ec20ce419e89eb0446087c00388698252047a003c053061a00bc003895f10d139561f393fc92bf1e04111822126c2023c42e8861270623241ab82db1c821b74af78e5090d30c3472c82db20361e4c9374007844608849b0800712be024c42f8861264e21a44648e551cb2) (ReplayFast.packedGroup 6 0x26ae372804327362c5a4cfc32d02451abe0f78092836b018404741078e021e1488b400f84ae21b43bc82870506041c35781b5001d265e37e93f893271a0c123496180fa27ea38bc6d30e35159e4b08fc28aa7057c09144558af6048a152c6d92545053e5638b5481a74f4c4ba40a383e2172ca844059800e3c04718812d026e39bc0388df4800f034c02c80071e0238c409680a281a7016405780a91e02116411084470446034c0168259060226ac4cd40d3800e01642818509016202bc7808459088e08744c989971c623c3478f8f130dae053c18080d301a2267a0a7c447089e0a7c1558efd09763c1c03789a908060a22069cef914c23c32051c14f1cdd001e38b8ffb00b2028c12d8ac30e2e3f0c36b8e49000e159c39386510c7e154c78084590442111c11182a5053e0c0470091e124fa4d5c4a880d3005a134435c8fdd0ea61bec3be945a81a747847d38447043a115402380a11d6e0f0406983a1181203345a0471780b2028c12d8ac31e0208841118e31053e1c5c26880a900591c5e38b8fc91e8638262958a61807a0b5c522c6e511fb2c5c99093868e2f1944323863f0c9a1e7438b9449222e240437d885328fe3cfa38bcfbf1e761bec1ab456780b2028c12d8ac31e02088410e82a5053e159c71a8e511cb2390471e80430db251e44a8932726ae137c132937b0b220e6471480470351159e78080590146096c561829f0e2e23f42b38a6091fb3c0402c80a304b62b0c2238459053e0c0438b813b11fa02845a247179c923f0c8008ffb23c2541c37b87870dae1c5a47ec221044629122b3c13b05ae14ac7a18f4711fa159a700ce4905ae4782530ce011c8129760bd95c69357383471840a39c12028a0bfc6510c8e18fc3268e4505ae3cfa051c44708b226ac1808f1700b23c0453080a3018a0b5c70e947f114a05fc710944914b9388609d8ac3015e266a70ece8b06263d92062cf33062639c2051cf0114c2113c22c83370146111c4d5830100b208740628a3713da0b5c0688f3d14b613fc9c04dfb9e6651bc7a140c59e2e3c04530813b089e116419b80a300b208841118dfb01892b0e1108223099e012c0164a61889e116419b80a31e2e01647808e451c6e389409a831309a208841118ac281473c5c02c8f0108b20884227822314c2382419b80a31c6e389409a83131587297c062cb55014200b2051c44f08b2382419b865114c2111c4d583011e2e0164780863f1c42154c70e852b1586393416b80a30189393609d8f33296a39c438380b306265162561c22104462b0c0164e2182760884111804b005a02bc4d64e1d9e7639ec7aa82d7062632c2706c2d71df129865308e0980b2088c10f80af023d380616b8f3a94c31b1c223845913560c0400386b90ca218fc26785530ea61df478b8f01089e0cdc7008a611c123d947aa86fb222d382638383131cf6445c7454e019c6e38941898a6093573c5c111822126c2194431f855300b23c04718822304420964024802d26c23c3409d852b015e26aa6fdc4d11e25159e3c685669bd73ae40fd8eaa967f023c9ce929280b3016478f46ff8dfe4e42462c035006238d2451c0532ba90fa62e38cd886af1b64954425581a22cfa02ccf0100b237d412a88c5114600c409b83571bd640a41f44deb80b237ec12a48c9a01a51e47e2486180ba140474343e9826e00c4111822126c2087c7f68fbf28f21b5c4a88957264e0fe426f94f1011e16440f3806100be37ac7ac8ee11d66076c0fa8e8c86af016412a88c507d237d478088a3000e3804111822126c237e439386eb04b2191c22783571fc2134438586cf266a1dc43fa882886af1b5c393813700621bac280879b1c121bd437e87751eb20c3419a8e7f254e217c430932711924e1c1ab8525286d37e67e285011f7d0fa66fa8f0100b2095446288a3026e00c403183e9011d37be1fc895726f1228e111822126c23c047268e41006e228a462c2551e0237d402c88c51c9a38d401a88a38a0239144519028918b3c0412a8df500b2231488e806329e63be2462cf010a02405c7a048a382524c4c6fc42559e0237d402c80071c1a09547268e490f3a38747108e350db200d475e83f912ae1c6c37a86f9118a37ba12ac8a3205e194431f82230442228c9b08553000e1bac12c8e0109a200b47a2872704a93d16111822111464d8428b8f0100b237d470688a31e8a1e747c74f45844608849b08ff920023f0c3c38fb291473c046fa8e0d00b23c6c88e8ef928fe4aac80b88a511460fe43ce8f4520013c6e01890289c033c046fa8059000e38047068f1b00623f348179029223b1944323863f0c9a3cfca7992ab00c2017402f8fed1eb239fc770911d25f70f9c15c529d9f7e386479d502f8442088c9b08510a0531bec9c84fcd9bea001c78080591c023c6c11082231f9a405c7a093610a2d405ea7992ab00c201748068f610e7e3a1a7e6c0071e0201646fa8e011e3638343be88a31df238040038f011bea016478d8fcd0efa38347c7c8a309a20884111825926c200b40298fb31fa23abc005803112a2255c99383f929e202340f3895f1f1d3ece2688031202e25444ab932707f23ecca2494f1011a079c4af8ee4a02f51e4a2d86f50df223148174fcd8efa38349338f449f670884111825926c200b40298eb728923aba7c7c22104463b3477293612892)) (q (ReplayFast.packedGroup 6 0x9943a983a70dce3f524aed3270dae40a47598f3d24f6166ca538fa31fe2200c7f040859e4608741118f7f00c60214149808f10be0fe4993935712ae214c49b80ff12ba4f8a49bc5250a9a4dfc7bd48539e460b3c17f81251e6d0a4e10e8223052502160318f23043a088c0948085005e00dc07c854d1ef502160948f23043a088c04280f901ee14942a682cf05fe3dec9bf8f37120218164298124810b04a437d821d009e3cdc30280511ef6257437d8525126e4e1a001c00f010e3c8c0018129010a3dfc7c980631c1a00bc6044e0d843a088c07c8eb90215302637d8f23043a013c4ae8f3709e23e0c2a3860581fa0b3c604408582523c8c32886470c7e1934098813d010a18149ad90011d7200449894c09824a4e149d446058df63c8c10e87870c0a23149da80fd005e014402782cf1e761b64afb46058df6018c9e59478810b3c8c10e8fed1fba151c75c8c0901fa00bc0278fbf059e3cf4a3c93590249000e0078221043a087c042825b0c0a000c8148fed0dee1e1c70694790dae25444ab932707f2137c04780930b22016c02f81e71dc2076c1f38fa303ea509c7594e0d9e4608841118fbf099e0144016855300b64fe259fc8c5043a088c43680f901fe052c4a6c2ff23c123162a3854d1f85000e12d8f23044208741118001005e000c01b8035006623143c38553216a21b403d802d099e4a7475782ff2baa03fc7ea85470daa13c47e145538ca20874323863f0c9a088c79f85531f7d231610e82231fa2154c7a3486d843a088c73d85531ce118160078f23043a088c7248293805e1812059c14b262502160078f23043a088c04280610dfa02cc7bf8f9312de39dc14993910c0b00dc01a8f7b1e6e154e2a682ff01fd0a4e0308011005e3ff2059c08501663c9a085c54d0a2102ce37e80612729021600780871e4608741118f4d1eb23db403187871c323ccc37582ff009e0adc13d80ff076e151c7b88f5d0daa13c2007c00700b2016c007808500f601e4059810b05263d3471b8f591da23db401886fb2516023c7ae885d07f24e0c4ab91151c3a141c7b04293800e021403d80b3001e042c03c805b00b21bf42a980311c76391471682931cb257cc9cf86d51c7a1ffc72e45538dfa001c02d8059011e21743bc94610aa60c549c88f7e8aa71bf402c93911fd9042e003805b00b23e2c7288f65203600c459f40b3810a02cc7918727000e01e403d800f00b6016408585531c8a3d647708031011e21743bc9461280e0c347208ff48aa70164003805b001e021403d80791e461c9c059810b1e3638c2085cfe51ca23d9477580310e0e2504047902310ba383472040b39e461c9c003808500f201ec007805b00b2154c436810b061a0164003805b001e021403d80790efa02cc4628e511c6e0a4c37d94610f721de472e894f0c092316003805b00b200c4047885d0ef2001c042807b00b63c7ca308efc90db001c042807b003e00840438f230d9e1bac15945538efa1c242a98fe51c8a3d647708ff500623fa4a034553852600c4a068f651dd6250481142939c5a38dc4a08e608217021479187a1010e087c2a940b39fca52047224085801e001c02d80591e4602147f28f7f1cfe391405992a710ba0fe43bc886d12ae51bc7ac810b061a0c5c7f6870d28761e847bf94df1fb90216003805b00b2021437d93d70df63894a098f06810b001c02d80591f1639447458031011e21743bc80851dd601fc7b2817f8e0e2532042cf231f163a2c72880071bce406c393805900b600c4047885d270605fc375800f0042021c0d6893f010a408c38693a105260c343f1877a8527016c018808f10ba21b4a54417f801e001c02d8059118a023c42f935705263f947bf817f024a3cf2149c059118a40a4003808705660a4c03f805900b62314791808f10ba4e0c42f9357003e3e2c7a18e511d163baca8394fb1bce24fc7e486e32036408c98f901e9c933dfc7c58f930dee4e42007c007010e020c159844f000e01f422c8083066e016c791800f1c0213ec7248f931e9a39dc9428e3a9c9339247478e8b1ce6535473d4e499e0e21741fc877912ae38744ad9291203538767b28f6d28f23d52700c7270e16053e3d08774801f021c0038083089e01f422c833700b2056476a807d0102020c02d800f1ca23bac7458f651c3a3802007c05b0106020403e800f1d26053a007ce831dca39247ae8f07006202cc189800e9d27007c79187270dd6008438586cf00fa0204041805b0f3a3c5c7398e691c4a1bf4018808f10ba0fe43bc8957280e1c6c74a86d50f723a4a78bc0831e0e21743bc946f1df93c1e9538e309dab001c03e80830102007c7918f4d1cee3e2c71d8ed51f061bf40189287254e3e4c42f885d07f21c9c38593270ef2255ca2494071ef63e6c4a48f970daa1e6438d49098f463c1a427c6e9099e3d0412d86510442191c31f864d044601544fd802d1e7e01fc37d8ecd03e2172c88a8909269e4d7427685410a291f2e42787ca9e0f1c34195943a9d7b072c1074eb98a8e4ed2746c31f2992319a726c1a30791390638487749c6b240443380929c1b0c347064e298b723da2710c1f7280538363bc82869c0300c495380b3001f003c42e4b5f968203445af4c0980a2150c9da4ac388b2111c10e822301f203f4027830294c3013407b49fb8442088c12d80830059) (q (ReplayFast.packedGroup 6 0x1344072805b005e00dc01a803313f6231404280ff09f6253202dc0e50006003c79180c500b60234059805b1e46231426884ef13f61cfc028804d009e39ec7e18f7b1d5e3cec02e81311bf2023c0fb885f295e4d5c04a8fd4811b003c00180e5018a016c26880e713f60144026804f1ef63f443c3808d025204c49898e7a81cf003c00180e5018a016c110822301ce4d8427d91e120023e0c7ae86d90aa5039e7bd8f55052601847bd8e7b0262023c7bd8ac70acd016e79188c50182085c10e82230022016c041807d01fe4ed432882ff025213ec79d808f1eaa0c7473d40c581ca000c0078f2308b20874227822309ae0584073801100b601f419b86510a8e380475c80ff02520b3c17f808f13563cdc06285668ca33e0c3dc8f5c81cf05840728003001e3c8c07380b381663d740308650816711642278e0101660cda328c7530dfa19447fe87b99d0604c47f4895a8ca33c8c22c844f0ca11d4e7918459089e3d347c180610dfa19467008ffd066d039e0b086d709ae039400184d1001e021c0738f4d1f060184328804f056519467918547044208741118eb9005a03fc0948259059e26ac79b40e785262b1c073805d0ace1816098808e8acf21741fc877912ae518470e40e79ce6039c2a9c06112f50a4e081931301ce04a40a586f70f0e3d74030856682c3039400184d1001e020c4fd804d0aa604a4780813102c24c4c73241618ca204a426889fb009e020c36b813101ce0a4c37b878712a2255c856935707f21654302809126260582328c4d113f6013c02680830e7e19443a98f8302623a0a3a9c1291e4608742a3850101fa0b3c3a9805d02621b847c347539ce246e474346519d4e04c47324553801e000c26889fb009e013404186d701ca3c8c3a985531d4e3a8475b94790a8e3b0c39f87a11cca01744d582cf0ea9154e00184d113f6003c026804f0dae1d4c04180e5010e3c8c10e855310be4c9c9ab88a10b36529c328873f0f72478409282cf29451ee679185011e82404404ac1250dce0b3c04a46518ca23e0c2808f868ca3135ca3c88c90a0240022a9c4d113f6013402786d70ea6020c047809300ba07dc0b0873f0527039ca3c8f0082c301744308e8281cf1944323863f0c9a4d6c059900081cb000c00780e501ce0044028804d009e05841498f010f3a154c39f808d0dae1c7c3a9c011043e25444ab932726ae0fe426f808f0126017c0f386051d3239544af8dea8c0b1d4c70a408d843e3cec75786d91fa21bdc38d895112ae4d5c1fc937b012602347cf81e71caa3b722a9c79d00220144149804f009a134479186051e763abc73d86d900ba023c42f83f926ae255c132871b074e1be437b8fd51fb2154c7e846058f3a0044149804f009a157426880871e4608743dc937f0a4a057407e82cf109e217c1fc935712ae0494a3c945b1d421be42cd8604909f023c02e8e6e8f73087c480932710ce2544047809328b6017402f81e70df239a474a83ef27f91d4e0bd82648c0b3d1c7a58f490aa71c9c3dc86e727410a4e10f8129027a04cc9d98e7682c3039c0088161025204f4099933e82c3003c073804d002203940018161011e024c030805f03ce3a8c768895f03ee3d820b0c00f01ce013c0268051002e039400180c107f2255c0b0855300c20a4a2a9c3f912ae217c99384d11e463d347aa8e1d1d461e74393870b0b36516c7b886f90dce3dd43dc86ce85271b6442f935704ca049423583f912ae21743bc821729d6265ca308785057a0c74a7741619e763cdc79986d70f3a1bf438d40e781ca000c268800f1e46088411189fb01ce14942a681610526154c047885f10ba4c9c3bc893726fe3cec7aa825912b600b403e886c8aa70884111805b00c200b412c8f328527000c26889fb010e098415941619e4608741118129027a03dc4299321126d039e00184d113f6003c0438f23043a088c07f82ff0565039600184d1001e021c791821d044600bc01b803500660a4c4fd813d0f3a02142a680ff059e0bfc799816124de21b41868960810b3cec75786eb05fe09ec1da82b68007003c0438f2300060214072802f006e00d4019855301ce1574302854d1e19181610e822301fe0bfc79d8ea10dd213b42d8851481cf021c791821d0446231459f80ff05fe478479d8ea10dd213b428385b9109e3d246fd939328e50396791821d044603940738753025203e475c80f711420b3c17f89010c0a47823a9c0e701ca40a43a948a18a4a4dfc46247539e4608741118fdd0a8e3ae40a580ff1cfe0b3c17f805d1e7a023c450812481cf039409e80e710be3812073c13d1e46194410e86470c7e1934111932726ae039c786937f0a4a03fc16782ff024a40a479f40e7827a15740438f230ca20874323863f0c9a088c374854d09da03fc28a85af059e0bfc0928f3f1e92018c37d86d5011e4f4c94040e59e461c9c0088051009a013c07287530a4a039c4ae932726fe3efc4628f3b181304f43ce8e1881cb013c0268011059e03944ae9357024a3be24aec95d0442087c42f8905011e024409881e71e261bec27985c72626077473281e91cd12576111821f00c6018402e8f591cfe0cd408e4753809e0134028821d043e03f4094875310be023c049806300c2017c0f38fbf1d663cf47ac8ee10dae49ec72a8fa28ea73c8c9ab895d1d5e4a7479d877d0db2) (ReplayFast.packedGroup 6 0x4f0a07fc77d1eba048c87e910709663d8438f894f0ef203fc86f85ff21f24cc414d82a3220243dc81b81ef0ea503fe0ef83cb01fd40066ea8d4d1f1e3c9c5f88ced1e913ff696c80b51eb13fee34792de9ff324fc44a4fc381763d626ddc187033200b2676c4a707163f349f887ed1f8620349a687630ece25741f983f50c4e00849d0802b03b92fc67938dd51f1e35341b388610ed656cc33c899727e23e5c04484ab0f621eac2b6872f1ff236ec4bb92d319da0d3c5f8862712b6203c3e9875705960ce405895e50a26515c15c4dbb88d2337c1a78bf10c4e256c40787c5103638ec6dd4bf197e20f2c3fe850d0a02141c9029215241e414c8cc9209240e1b5401b81ef28053fe63b5899705863decaae93b325f13fd6244848b18d13fc60828ca89fdb14847ac496792ce01ec85b4fe986960d546984fe58d66514a7f0c95d0fda3d227d1c83d1fa933b66618ced1f463182271c4e31e853e6e229844508b23e6a5f8c7ed07964814906919903e62f2c5f881b717513f7608c802c9b07093c97b81e0949b2f2c6c181b118f11f0e1c787c28f971f2c2cd4a49949229343674fd985160fca7eacafb15fa1b3a7e8c73719ad3f361c787cf110931063328669188102263f580889f930d6c1814fc5871a00b27e1c7d3100d3efe23e92eb25fe0e3c3674dbb8cc236ea7d9c61d101d0f6619083d9048124fe43c8ed084a319d423f893f12524af412887591f4f061c0164fa3836e09127c5d2bd1f1608ea7cdd2ff2166117a7cbc48b090e31e27c9c34b069e32d2416c68f049e0fac4164f8389123e0a7c7c4291a993e2e02680fa9f0f4ddc84a920b025e43ea7c1c4871a0d3dfe09c90949ef712ac99d4f75871e117a7b8c105048d3db60db82409ecb117c97f82c70d9d3d8609190fb1ebb347c0828c969eb3093c96c8f5580f204827a6d2d509693d2e02884ec9e931a3c256895d049e4b643f5807929413d1e01181e09e8b17e48d04f438a2e52ac2874f41835a0f8279fc355069e33ca79ec95d1c82040279dc68f095a20b279bc76f0d9d3c9e41e8dd29bf319cc6fc4f1f8c4e02c428b4eb98e7a3ae278dc2c70b1d3c5e30f95b89e271a041234f0d8916091a783c1051e0306bc1204efd8eda163a775c76b06c21eaa772c47f127d3b860db868104893b760cb85c09dab09bc15c4ed18cd2572a761c3671d2a1eaa47fc6cf0fe20a5c1f947c78f8e23fa3f8c7e70fe21b3a75cc0cf05cd3ade47688ba9d5f0dcc7574eb388fe4af2757c0b11d4f099c15c4ea188fa0d8413a82c306053a563b287690d9d3a4e24a906281eb013407a4e8f8dda5222745c057252d1c5e37e87169d0f0874aec48c780c2231a0b8c03b02e13a0e37d92808eb3004c3ac4ac78ce62b1a4d5c3611355258633d89608f73020c3dc49598daa2562149c6e3052539fe03193a894bb11bc52e4e778d02579a739c47f2aa139c623695369cdf00c4a784e6586f254fa730c15122413976030929a808301048dd4e5980a2505a72ac067285938161ad8e049bf711c46fd495b8c42256a47ec47511f90ca603d83289ca305444cf4e4980864a3a722c06f29f9166e020859a8bcf1c2c2f34e3d840e565271dc4732afd38de240950e927f19cca97406d80da24fa716c49f27b524a610e892884a3087c1284e1d88f608e22a4c6eb0a91159e37685669c2b015c9634e0d893e0712702c4ab0ede0a3c9864dfb8cce578a30dc6890c361a8a6fcd2bd047602d499e4df58cc205e423a822a9bd70a2c9ec4b3f8fce1fc4aef4b0f8d0e129c414469f8cda15c434f4b0d88ca0d3c25a486b8cce21aa563c19d148b1f542df49fb890255824dec0e92b3926ae14787692619025e1bc8096932f1dac08045d58baa09120a2c247209605124b7c681036209124b0c5f725e1257e251950a92bb1a3c256882892b718dc32087d52ac525360e184a507e124de19c833d016a551247ec66904592326226844106e61d2c18348c58b9243b2450c7eb101121b633a823a90d70334116486189561dac41348538fd25112050c4ad0d1e040441487672889025e074848104ce10a497c82b908a6025c05083c1030e0b12427c4ad29791d7e1e783208a93013c17f827a8a7714ec2a486528e471c8c3af47b98e264cd43468299049d1d4e01a86d928051cfe03094608ca34c9c9ab89028acf0154855455380e6058c10281e0801f0884111800e863b1c2c3b84293874e099207fc6131019039e03784f081cb0a9c1e240b3a7ee0a1a046c3d3051102162a0874e8007000c6fa80af01fe3c8c04e800701ca4ed42a693b51e46088c10e80f70e8a0b3c29280e7016602140468f431f92085e372821682a71b94021815281ff0044022800681cf087411182ff01ed023610e822301f2149407b82cf044221ac046802d01fe1b5c10b91e10f3a26f498980e681ff3f0c3ce89bd262603fa046d3130119085e02188fc810b3cdc7bd80430109023612d844f043e576c0468a5f135a288456381051ced0586037896e82a7166c1d391bc81ff3f0c09a8e7a81cf478409a8e7081cb054c75c40c580861b9458b40b3843a088c07b80958e9603e2046c459089e2c3a010c02127590216791821d044603e407b8525059e0bfc5228f3680b7016c58681791645016e0be817b160d003e12c804f0059000e78f800f010e3c8c10e82230006))))) (q (q (q (ReplayFast.packedGroup 6 0x32fc6af94a1258d582606693b4ac0f4c741d5560581fe580e6af882f1ab958063e886cea76b19a423a93b511f957fe28185ecabfb009400b80f8abf733340658c36abf3321c5eb81af1acd039607283c89e6f1db479b55f58022068aaf9c33d067201ec9d955f18036004407d55ef804e006407b55ed8d06126412249938932264a806c2c9201a047a981d0bf09524c0c26055eb9e4e3662981c32d020146e6313851681ff46e498180ff06c61032981c429260551666b3883d1b11502624895b30d16579a981d1b901fe4c0c2559592a60757ac4248d7928124c0caf594fd01fe0d9c96a94bd1b5e0d3ca2c55eb81fe4e5623b8568a60746e4af580ff26060dac9ca55eb81fe12748dc4327843e204419381009b831cf46e055e98592037ca5c5395a72a3752af3cee11b993cfe79f8ccd06a636b2af1c1b3035e328a9f2c73727c909e60cc8279078d2bfe55a883315fd576e12e825b0671576608f95daabab1bac3a855c7851e0ceaadcc6270a2956563ee881eab1f0e2c3e987cf11fd50ce40a9432aaff161c304867109c216ea0e9c1d3039a00b27bac8131ee955a6026804f078d4cce008812081ff10a407f40bb81764cca175c67508fe0baa7d3c8971d67180c10049299dca11fc10e867522e624a43ac8fa71d654bb625292ecaacf04a47b0553f894e563a3afc3c10dde0f1207fd53f01fe1d7aab1c4a507e51d7e3af8d98aa8b02040f0553f9baa1d7ca5ec8331b314f9623982e727ca206a21fc43f1ee13e4e7c9953f1a214fe64198caaa78b53246e152d5a5aa2f5a9a7c6810bf24fe23afd4bd08fe4d3c3af515b8cca1cd440d475fab0652f423f94372436456ca0494bd08fe560ca549385097e50dca50849b2a8a041415e83470436079c0948473270206bc3af90fd233601e49e293430469456eac184c322b604a4a0494bd08fe50dc0c7841722e65674acf844b078209b415480fb0036008ca30443f913610faab0c0c1264939ce739844b2b3d5546314881a80eb0ac415c8075268955167b88f071b1523b6825813e9177011c0d1463385ce22d445d86330a6b23b429a553f86960d1c666553781fa428a80bd01705cd54be03c81daa5af182c96b5359820a4d62a87c83d18a9542e666883d19e552f6a5e91b8aa1344846cc5209a4123442a7ecccd29e320cc67a54eb893e4b62a6ac9631ba553262398e3b27ca3ae2a5ed4bd093e564aa5ec477269e347ca049583295552de24784971b154d6624a92d3117a091c192867926b152d61e788e4a9630af40658ed1110e223496988b917e2258c6ef4847908e0242a55d4a92942529c90d94ab295f315c4178c54a9570af40658ed1110e223496988b91ee2258c6f254a999ea20bc67954a7869a0d1c679475f912a226442288c10ebd528e30a880ca05f307c65a8d31205e19a423a8737276b22449da539981964e62963d2c71da1528624a84971955522610c888ea8cf1d9c41352a98ec64aa2172c88d11720b92a30c215041618540f2545988064812a29c5830bab1a042ea4fc985863f22a26c6632899513e2488144a37346e46cc544d82f208aaa22c6c10d8e1dc2a1bc49f097d08a60668228a85b190c06e80bea85711d443554278246437aa04d1b928123662a0bc47525d1502621295488f87162c3f287cf0f854fe62c185d4a7eb0e2c1f853d78ac614d29dac9831035025604a8300a75b093c03c92d8a73f11f40cc80ef04694e76320824ea73747bc87d831f24254e6647e92bf027d4e564178dd2a70b34c44178d32a70336244178d8a83fb11d40fe92e887630ec422f537791ae221a9aec07b00fe437a9adc38b0fda0fca9acc75b0e594d3e25084be9107248c441533f893a0dbc967533b85720ac4990c07527814c7e15c82b1223701d488d4fbf89563efa989c7ed12b93a863a48ea0a5ef03bc18052f18bf24bc2976c7f303ae0fd2975c1af07c14aae341934aa3770e2c8dd92ed10264aaa207c267081e0a2c15852d590662fda4b3c68f095a259a85bc101216e1d6c0818324911321acae58cd6844f222411352c7a86a3dc2955c38b25da128c40a88fea5531d042c752a38faa065c1e3529d8e121fea94dc7d90eb6207a94bc627101d3efe3b7876d1f7d4a463e9826f078d0286080876301414a3e8318d1e9e0b3c1442243d9857a04141ec501182524042943c46710d54a1631c85eca50301c403c820ca4fb1f3c73945f1839213dc2f8527baaf23752937c25f1f89483e31b9566a41b063cab45209906634ca8dec815058e117a8ddc47d04ea1f4c1e151b981fe44821ecc21b25a622f41ec88e49ee31a0c7b851219066375288ec1c1296142d6654896318c10b8e39b82bd05c53fc67f88d30a16720f469850ab8fb225727aec12902463d7487e8373096643ea42bc857113121660a188591175418e5f88dcca05f32d47688c1ea003400466150298376556a07fc1290732207407f5023824643ea80fc37304ce0ac27eec37321f51836306858727e93e3e24a82469e2708841c692ea86430c8421e83e29d5f046c7ee427384e6064c1e342eb83320baa5f8c105092a3c4a07fcf8f1a9a3c9c5f88eaf01fd406e0658ed12b7a405e45c888c9d5f3abc313880f101a02c495d821311464efc15a501182463d7487e50019da230ba07fcbf11baa35347c78f2719da400407f500d8022) (ReplayFast.packedGroup 6 0x3e267dc02301f12fd60b4824e91932324a9280b6957319fcaca48c99baa20cc6ea8bf5016e03fc55c8c291a8231bc67d847508f20dbc24a8f712c0a2254260887910d623f46a480c111912ae65fa80b71a3e04a4a508ab9277630dc6438d67043211b433481051ee220bc1c388951b5a21e4422837310d608ac47e92e91ce236446d080c102de2f5c3a5862108660854182829f024643e418790fa95735284094841d20c630dc55c8ab5190e11b4334882f1ee236b444a837310f221ac47e92e9045639c46c880c102de36845eb8621042a40bc1078099037a048c16294baa0c7107423c836f222131460bd8c50a05f09a405282b897eb2fd4a84500184d61f5a759c6150f6f1fcc406443d8f6e3572191c43d070a0c8a6c4c17d2c0d34c602280f897eb02dc1b7849f14c12c36305940a94c311e42604a49890e12346c5496583620802444c2b120020ada3edc6811bc11ede6d6840517e91cce080832d217d1c8e1be94648d630d4ca538d308b0b110c1fa43d9896a4b8c6b3432789321a0c1b1849d05161054193889b131212f4221844507e64a6c19c40b7816e3122193c41506c612643418993048a040c0d682e794c2257a170c81b0e661ac43ed85850f6d02de66f80b701fe3b44443887925a623c41938f2705c20b9c7cb8b0d0e460f643b594091af10f661a78ed1110e11d407f888919f60f6469b48899da221e44788b0d069e223445c80cb08ea2922391cc6f07fe31e2173c0b7064e0b84793877d08ea3b441a78833111a22e406583cd094e222418683670ed60a2c909833923de0aec38082e70e4625941424889894e0d3c768887911e2223445c888725a6032c23a8ff5161a4d34963928f1e8231a415e962a85c33c9c23a8ed110f223c41a78833095e223445c80cb01fe357c655848b161a0ff41ff8f411b1658ac17082bd24110c9e05b8327111236642508ed1110e4b4c19f8c971af21244af348899112339e6cc8c2f86fa4ee2444d4ab109258a49c243df8922235c96983dd048209f40818336864f3b4444392d3016e0c9c1ef83ad1112321a530c4531bd5222625387ed067e21848318d1087bf366420a84a70fda0cfc1ef8d1f05160d8ca2a43df9da2223445c80cb068e0af4a5890b4864f366405b8327075b0df4a864327a9564e1442484152c4d0b46759888a816f30bc05b8c4901fe353423a832705a222240658ed1111a22e41ef89971f260eb47c18a499e820ffcb1582bd1a0d0f7e19383df05a1222666183ff19990f7e6cc883306630ffc6c542d1864e11d4334821901fe120c10f82d1102212b44cb810112ba3e4c3b387630fc60cc41ef8cc3199a29241c38487096a23bc47888e510f20aec115888908be339c33883970c421f4427485890b750f7e768887911e20eb47c18b0c875b359cb068d1085a30c9c168843308ea03fca7e8ed1110e222c43c88d711a223c41d68daf1ace0e1ca4495a907be48246d0827d06ce18841d7c2b1056e203c05295c0875b20cc6c48d8a85a3586444588d1111a22e4a7e92d5019605dc1d7834f075a36bc6b3962509265854168962a875f04a407f94fd01964b540bb902f2c3221e447884832166482425483671e06455484a83af14c142ce23a94b7057a12d4b1583871acd40be84b9157009a529279fc3911bd50c9e989950885c30d9c17040b7985e312407f8483205e02dc219931e816f02dc07f82e59a8220f46ae40b7a05e4e6407f8483043e04a442484ad02020c9c05b8f3f28b20ffc66695fb1b5a0b94b0740b790224bfc79f80b712c65164a85838708ea04a40658ed12182222c43c95ef11a223c4ad48d891b421884b0f880e9b13121c5864963a1663442193c327070502de79f8129061a0e0ca85830d01963b4415e90c1111a02dc45c845f12c60e14a448d88a73303fc241931f90920cc610f8811095a1a3c85f8101067e093c9d681e102d2117c05dc331017540be98988489e0b0ce422284ba85c30a2c768888d1172032c23982b1056e098404382e127320aec081895e985f30bc989842f2c4e3c14ac194aea0030124ae0432387e609f41914f05885e560c7824f41887a0e6c1704f05985e337c768888d1172032c9899385068e0af4a6a4c2f99be582c2399629085e127c617838709860d0c1be8f41183e3154a5782bd091e1cdc08090bf0eb6040c19288bf116e25e44228f0505c618b41d1881a9e830e1c0658ed12912221c4468d31205e4e1446b88b90d1e25744b182e5049e1f6421d8f40985f11cc6838c2f20020d1c15e80cb111a22e44b182e705c23624397826106fa4c7c3d5562b88e608644478ed0ac530d8c9dc562786c6130a172c3a305c90eb623983ad2769589621e8473102e5482b11c7c5100d58860bb81fca6b31f6440652c781fe33ec65f92c718de4d6476848f391e623daad4c17d2b51587e3e887cd1e6d0f7e24983df0fb21f74b0ed4a31b4d5866334961891e723cc25a561b8fa2203a9acc2bd26b2221a115c46d0cc605f411556199ce23b445d95617808e0682770c4911dc10c9e25483270202257419687c1109e06ec1cb561588de585476842e581963b4440b82e4ac2b05dcb09c88b11a20ea2aafc1b70d020f84aaf8244a75f0dac9d7561191a2225ab07c737276958361c39489857a11cc768848f2911582e07f8d4ca58f03fc6148cfb18de)) (q (ReplayFast.packedGroup 6 0x224c122520ba20641ac09c90369803033c0658c00a0a701ac046413b8276427409b9056827704ec09e90349eff482c7bf9052a4130d1c6874fc588fe087497f8fc508bd42de075886ca10b00c409b80d48ba319ec2e84f4780363d1a811c22b286a3b82808c01d002206a218cc49504360c627f8c7cd2c01235e246848b19551ac6220882884a7087c7e8825287bb06c47d3896e85db0bb43584319a5a6235c472824106320f72526c19104790a4614882b6818f031c5264633892218ca6f5c2e11bd61b3a7f6c07903b902de05b95ea9fa30fb422f4175823a54ba05bc0b702ea3e0e23d84a104fd3dee21492909ee309a497b4f618046376a7aec0ef031a08d26edc4ad26260cfc0f048f385820e5a1f6c3ed1bb50fae24388f285db257423d9437095a1a3c12783eb275a42fc080821d1022376c22f80bb05da08d419f94389e934254829812b21f53cfe009933294c31284530411d8046007408e4deb8042009c08e4ddf804a047a6edc169072f1f041cb4dc18e6655026c4c3871abb1244aaf4ca988da32a2673c433042532a6331951e98ab086410d8c0281e319d40c680f098a306f479f44218842564a1efc1af07bd307e24f95529573124c55c4bb9820a0512586c4971ee12bf60bb8c5095f71fcc0ee4a81870e0f621d5c463075523263e285f5119103c60788236898b111411e432587220c920bac4c502e9239e98784b291931f6440247ef8f8a20123f2c7e50fde55ba461c30f07b922fe3879388916b190c7f6481982f657120bacce702e918ce44b88db0c651e2615e846b10891ac623d90848c670e1c20092ea896711bc40d439f8d661bac03a4325883a37aa171c401075505d605b84b31b3210bcaa480b708f6245ca5486b1243603fc9c2960308e60af4a508105064a05d4464882f05c6562c9e28dc30f124e0440c80cf070e18ca192c0b708f6245c9c294a129520af423980ff2c061ac490d821b11921cdcac59381070e558445a42e38e6e0af4239821b11ce0c9445f88c3116e25e444d82e3048e0e7caa848c9a43602dc23d8917270a5284a5482bd08e603fcb01821b1bca3dc444a8845070e54e49c044b39b3210f623d849f04ff10bc25f417582ea1cd47e841759b8233ca063d5e317cd02de06380b711924c740ba827e85cb0ffc7a64281804a007caec427f9b3220f413f88611ba509fe2558e0506b60b0c09487e31e4e1dacaae8f7b023e3bac01395db2add07f613583008357187c95d417581fe02dc464931d018e265c080895d263e20f46ae8c5515f62bf43b6868f06b612ac429826b217e093c19a81ad05620acc1fe8433010e58840d540c7a63a02dc0ba8c37018e307c1a5883d03fa31520bac0ff02ea35320fec3732acd05d605b88c9263a031c0ba931f03fa0dccab384b304fd07f60ba828108363d741724175825205d421e828106e63d841a58c691a0e07f45dc443d82ea04a421e83731ec212cc20e9010887b05d4172cfe9087a2c320bacd1117ae321c3348e71020a05d4443934d25a62fc46d340c791921a3c05b80c708824c7407f812910521cb438482e519522a0453e8d41262620f46ae8d891e9132a617280c708822324347872d10521c2405b931d025232a47ac8025004e4c4c6c48dda99531a3c2208829049e06b43ec8461262636647f48ca89bb704a47a44dad84d60c126c4c0a1086609ac03a42e5816e4c7407f837305ca031c05b846108824c744648d990d1e093c0d688290fb20dcc1a1931319533e0c479945897eb147c72048f387fe23ca559c26b0561031e98f8ab3018e347c1a59566961b04a441e8ff120452ace06388c902524c4c7a48967086648224b1c433056d213618087270dd61d3a1ecc46d1b1208aa190d43517e10b86012801f02390b06011801d0241031e05b8373263a031c85b42bf8fd62c32063d31d016e0dcc07f82e512c64c745fa80b706e623240638281907a516465483ff03fa06ac13fc4332021031e0638d1082eb321c6b384912bf205d45eb40c7990e04146d686690686031c13f84330502225443c822b1b421884406428188662fc4b0e427f990e359c24895f9035605d612094351ce1031e0828d6709220e1c55b8ab30cd211d410c87d90fd6369c5f881b7112a226444b92d3113621e44bc88451182236c47788fd25d20afc160832107b2031c0ba83a5050209fc42682e092c702dc1b9931d01fe0b94464931d17ea02dc1b9931f087b11d407f8129107a258c9a6841d19523fc46ef8bf1112a048c8088879087a08ac9748ddb02de0e8431090f70552085298fd31d1b312fd605b8373263a2fd485bd50f186d2fd605b8373263a03fc17280b711924c7498f837308da0864256834301fe258ca2c848f070e2fd415d8845117e42da5fac95d0fc612b4408821f0d1e117c5fa8396a63f4c4c46446a988f21aa21f0c40107c14c7646480b725c711e41b79464a5ab4c7473852c7891e0e1c447529b88da05dcb098e70a51f01340d048c9919237520fec3ff091619a42368177035e39c40fe888710f24b4c4788241026212d290ec46d04564c74ad448c9919252f2909c39307e5482605882b6a40b0d6c14584a32619261e2498ab90fba06cc4c351efa12e487409d9204a2232034a56880ea18312a436186c90ee2576a85ac813072a117a859c6c30d921dc26a4c023002a) (q (ReplayFast.packedGroup 6 0xaa415581351f1a13fc26895f50ef23ebc7b384d91dda205422d864f08ba1914228863d04b213d419c901d0a061c0418a82850f020f5445f90248f0340747e590091f1a18f432586eb0dde406481085bb0b261e043d68d2689eb13e45a844d9902a2044035927907a64a4c37a82832bd6407209ad5f527061de415582a9053e2054228881108ae252475f8951264e04d41f884f50dfa51bcabd891d10261914408864b1db639ac77480712c023bdc26c8ee30bda01bc3fd92930e123bc226cc8150c9e1174322863d04b2134438788bf0db61bac3778edf1dde3bd426c85031dcd580677486450c961f641ea94250bde0a14771831500ca3bc2abdd57b1db6580477b83d527561414771560190221414771806f1c8a4e9c949830d0b8e5044778557b8dfa2054408891d80d649e4a03828725263ed47de830d2bdd13d614f8efe826b0a7c15482ab2bea252475f8951264e04d437a86fd123a578a09ac29f05520aacafa89490ef2204c408813509ea523c1e68ed72af657ee38785e90ff555ee9c187792526523c1e68287061a204c408957b0ff61c244718feeaaf7205440885c709e655ea76bc2ab1e1257d43bc89351e6113d609a829f2bea4e0c27a93a91eb513d614f82ab055257d44a48ebf12a24c9c22884571dae0fcc48e84f51d4a57ec27f8f56abf752742828f6289eb13d42a9491d88ae114414f82ab1dae0fcc2688049102a204c31e864b04b21b6c3678f570dde09bc7b9859b1d4a154c10281630bbe247276bc4d1102a193c22e86450c7a09643878505117e1b6c7b185030dd61bbc7ab8f5f1ed613647b94135826a13e476b557babde3fba76bc29f062d04d614f8135062f3c540378efe826b0a7c1558135062e3bfa5a8c2ab0a0a134440a881304b21c2cabd86ce862f3c241ea8f30826b115c228829f05560fcc15495f512921de440a845b10223b5c19b8135062e51bc18a8f4f1d210c5e40a88111cea0c5c7a78f6e826b0a1473a8503015e3d7c09a8b509daf0a7cafa87791dae0a1477f4ed7853e0aa415595f512922054408830d1dae3ddc18a90311e9f1c2c3bd4ed7853e3bfc14f82a9055657d44a48315061a115c22883f300e625b405880af09a22054409881104b204847a385c709ea1f84367877b0f6a1bbc81649498ef23d3c7bc86fd0bfe3b5c4a48951264e57ec7ce83d5126a4eac7c085051f12580427f8f7cac030004024949d001a17cc75485911f320efc10293c8abf73de44a48951264e4e0c40a864f08ba191431e82592bf63e244718f8109a21c3c45f86db0a061bac3778f7d1f0a3e4426c8f98abf74e0c28288e31f01252612c8948abeb0aac154829f04b2253cafa8f8d1e9e3de44a4d5fb1f3a1bf4a708f99102a534c7be871f12921c242848f950f0a3e12afdc6fd0e3e1c7436b8f7d0db6142c2848f891f0a5094afcc7851f021c2c7ca55f5929e3afc79055ef8e121dea36dc8151026096426786f10d9d136636d85930a521362af5c30d0ef5579e4ba94e12055578e37d86fd1eb5576638f877d0eed575e36b86d51fad565602482b0ab270b6458b558580ce0c4c059406980d25232ab4c41d29f1559e7a38f58aac3068cacf81a8a75f10949d74b7d8e6e1cf45be555f8dae4f8aaaec47b0469554638682b28f970e943e554c18ce253042e140b38dfa02ca18cc48b08c60e1c25a831911dd54be0bc82d12899547e1be84c0aa1f11e41bb84c0a5d702ac97547af8e961eba7dfc8111f7d542e256959eaa13128441454fd8d12127c12754e3835e4d2c2008fa6a9ab03ac2aa5475806251d2a5ec035011d52ee02f8090a74f1c1c9d354b7907a52c64178d9ca95f0b7c82d54ad895a093aa55d51b0ee952a64198dd6a94f1274ac246498c9218ec2dd54a5897e54e425087faa9430074afa435d88f2128499c84bd06ba1dd2a4bc477270212faa44c431252d5166a0b943504895156738943512dd444e1b7847922254d6e25588269ce7104c9ad42298cce08a2211c4231ce5504e219929699db104c676501f8852407a78bc6731e2d1d6610e87589edb12447b64c5188363142a05c47b286d40a60c290289dfb0b2c77e4c418cb6310230dc66b0c350a4e01f82928bcf11b4aeb44598102179a223c45900061cbc2238306a81301bca0948a980de22a283dc07920f524deaed8936a23301e488c53c5a9f20aca9ddca290bf6271285ac22121694a8e38787fa8b1b10ac9514183830616329ccc6ed09d92d66245896e965f2d645974f8f820a3e3a81ac7130d9d3d267a49035206e04dc8354f4b8a9a3d2a9c4c7d304ea1bca9c2c52f240d4e06225844107854cce011801501f5059e0b381a2a63b096498e438d8b120e3298fcdbb25794c7612e8302a4d355a49e1458d8b1a49a2842cfe31c9e3844805908520112f565ea8bd30bf6367a5eac5fd0bee2f527bfd457078504ee09d8f7ea61f11fc93783c5078609646dd52f78cea1542975c37f02b906ae12c9496832f109c0cb81aaa41709649054bfb819a2fea974c9a1134e29641a38a3a93434aec4d0834513354aee1a7834b146d4a461c584a707e10e361c694e28317062c2e15269871a49a22abc6b30aad2d665a88ee116b13d9623e8f64a417096c157509da3b60b7c9114f4b8dd23d2a81ac131025a40d282bd20b252242740959056a52304bc0999034a437) (ReplayFast.packedGroup 6 0x4d415b8f09000a0c7438485e10ffa1b6c37a844908ae13640728e1505e60dc427a85dd2762079c0fa84f3251638aa2eec031006638aa27ad02d29063b12279c16109e653844a7895720f60fe47338e2703ea39ba279c5072009136636d86f50de2015c0b182090b6213b428384d9200640140b086d51d0a01e445444d989b6253ca70902d0f0a4a2c38b8e5f0a9a40aa18ec08d0372018c27786db0dea04d415b8f090e2a0c7426c90330e42538226cc6f1102616bc3eb8507077e401c76384078f3200cc0fa88650e3d0c76031881112e24bbc36986d50efa1c043bb902b06b6385445183991d8207d446f41b9811a04d415b8f091bfa01bc0dc831d0a0e1ff47078e230f324bba18ec6db026a387c36a806f0a0e25c47078e2301ce1c2470d41b9826a1b6c70894251c461c2470d887b1165028e02b8e28811b04d404681b91c15023636d8135056e3c2404680a303723d6c7f5806105ea1c042ab87a70a9a3f7c7238139290106e637884cf102a193c22e86450c7a096445f84fd1019028e7848135056e023400281b909fa1b6c38586450de20964267863d102a193c22e88bf01021b4c37a831d01463bfa18ec6d30db61bd47bb9031202a01840fd94150166255c18f83f91d2e156c73780931d8e101c73141b98da63c2409a82b7011a1b6c37a80051eb6028c7fb87091fde06e44a789570ef20fe472e8e8100f20c747f181fb0ab639bc0498eb51c8e101e09482f3016a3a2a18ec7fd123906e636d86f50da6028c7fb870903723fba051d3f72881023636d877d0e0202347ad8feb00c21b4c3bf8fef0e1225c47fb408d8db61bc426788150c9e1174322863d04b222fc385808d20621dfc930408d8db61c2c04690271ede1b4c43e408d8efe1e1427d8ffe80d700c409c808e800b04d440984511022115c1f884f5000a380c7a98faf1db6018437e806b1f7a02347d0937912ae028c1fc8fa526561c3c0f887fb0bba3eaa051c6fd00c2253c4ab877927060fe49d584f303664caa046c1351c063ebc03088150c9e1174322863d04b2133c37888bf1f4a16b43228259099e18f440a864f08ba1bc445f8fa5026a380c7d786fd28e63ee404682f5282a3ec2046c64504b2133c31e88150c9e117437888bf1f4a228c756803301461ff47d5406b826a00147018f5300c23b6c7d7940711621de41fc894f00d625647dc88a31d5a00cc94a406b89ea00147d7837305ea3ec43698f531db6501c3bc894f0fb21bf426c871b063a1dfc7da402f80621b4c58f400589ea023403580051ece3bb4030944103de22c41fc802f26563f2a017cf67288222c41fc81ef005e38541cc88de805f0bcc7378e52800b13d4046806b08ae11441f8802f080e1c043c08f6b0da61dfc0024781880e1be403594410ef2253c0dc87011e49101e035877d06e61c7c4a7895512ae1de49af83f928823b4c02f83d703de101c99583991c2a3d5a017c08d0df213d403587d908ae11441f88781005e0dcc43f8ed31ede017c0f787a31ed61b4c38d880712ae228c1fc8ea50066024243fc78100c24bba017c7810e0200143698eef005e3daa002c6f90e32001443ec06112e100164ab83f9129e21f476983d703de00145e685cd0c4e3d8a3c0c6f90efa1c043c08f6b1da63dbc369871d129e4e0c036831d1eb51e063be87010df2018449a8779129e00bca0a8eee8e0320543c0402f80c224d43bc894f11620fe437c81ef11be0e644b880911cde5054368802f04f60bd41798e56863b2054408831c80d704d47098dfd1be61c04035887b1c361c2c4a08e0a80d701ac977487b902a1df43bf8e170f030bd4aea4701a80e1de44a786fd026a2054409881104b21b6c70386d72abe1c64705877d09a21b3c3758e170efe1dc470d408d89ea115c22883f1026a1c040468e131bfa37cc71186fd0bfe1c3c3bc86db129e4de4703408d89a22054327881308ba191431e881104b202347698f7700be07bc38788bf0db61fec3778f570bba3dcc9958f6310f6217a046c061011a1bd438787812049023603084d1102a204c40882590db61b3c36886ef10fe02343fd85dd115d02360468ef6915f1bf4030808d0e3a3b7c77a8ee910f6254243fc81310223bb48128fcb204207bc3fd80370122177442f900910f74c9ca18470188ae11441f881350e021b6c82388af10f6384c6fe91ad1c0d21ee457887f10f522be40988111dda3bdc7718edf2bc61fec2e390bb09e521fe1e981ef10fe24f42ff8fe690ff204c40888af116221fc1fc80050122171c01b87fb1fb521ee7b38ed31eb63d5c0f786d729cd1c0609a904709ea1bd43808f671bfa3b4c7ad8f770e123dbc43d885d07f24e0c4ab911529c23d8c3fe8f7290f707bc73780911c7200dc01982f31eae3a944518f730daa5384278894f1ebe4e0c28391151ec51c0637a8135208e13d43808709204a388c3c0cef70bfe07bc458877907f2253c737809129c2398c019903305e6228c7634701826a411c3c083d31dda3b8c2d687008f031bd4a478779129e1e0443d41b98da606e243dcfe710f63fba48ec8171fe51e0637a948f0ef2253ca6687019dda21ec77844f5826a0ada26ccf531db63e944a08fbc826b04d427a8fe70a0a136227ac1352bea1de414f8f6705523e349c1881100de39149d593a725260c341e68ed70b8e504480e44d9853e)))) (q (q (ReplayFast.packedGroup 6 0x13d60308005054e3c840468f0312ae0fe4a3a894f27064a4ca3786fd291e0f3439f830d1fa639f472180b509ea501c76f80790a363f049d3911f0b8e04a4a1c808f00663ac228dc81510223d3a27acfd3102a2044af78fda84af3c84046845712a24c9caeb86fd04ae131ca1f87c7000a0a9c790808d1e06115c4ab83f9006e06d409e8951264e0184aeb943f0b324dfca3a873f061e4a4c398851b0a6a1c9222bd5d729ad101e36b8813076e1bbc3eb859109be4c54a6b408d800a0a9c0468f0282771bc440983b70fae16e42d78ea90ab63e22046c0611e421bf40029293011a04ec801879d027a101c1db83b5205a3b1436a803308171c6c9e981b4880f0184949946f1d221bc426786fd291e2054327845d0c8a18f412c840b206222fc7f7926728ea024c72d8549204e1c5c4a79383274e06cc7788079080d102e030929328de3a4436d87d9280e1c54778807d080e396c9339474880f01842a480b5204e4d8438b816312ae3b141fc8033011d04ee0468f2128de1b6c39f830d0dfa0184a4780050e12101c205947508ae04ec072895909e613d42a494df1c9513d6a6f8ffe89e71bc440a83b704ce40ac72f854d0ead04ee79080050dfa0184a47946f011a1b6c38484070e7e0c342058457280e51d41e68811129e4e0c9d385c70eee10a400282a709ea04ec2798e2689eb13cc717413b854e04d4322845100f251aca1c84f502523ff409d44f5811e1774279c5490f65115e0309475079a3a5c8038e630f3a04f404780930066079c76383b50a92498438b894f27064e9c2e381b31dee01e49b2440b90220fe44ab95d8880f1b6c384870b28de3a047fb8fdf280e1e7409e8ee324ce01e40309475011e391c01980b529fe3ad2046c06125263c84a3786db0e7e0c3437e808d129e255c1fc9475080e1c2c384840b1d023fdc7239407029602d47aa8ee288171b6c79086fd28de0184949808d129e255c1fc9475080e1c243859383291e0f3439f830d000a04d440887770f42102c283946f202a42147449407029602d49448ee888174e9c2e386fd222a156c4a58ef71d8e3a5c03c9438880f4e0c7488e5b0a0e13ec0a580b5201e3fbc88f911500f23bc2046c06125261b6c37884cf1e42001440a864f08ba191431e8259011a1c2445f8fef28e61ffc816408d8db6101c385808c880f1b6c27d871481cb1e4c38b408d8db61cfc18688112bb21c52002c0051e4100be0f393c8800b3c24002813508a2115c15b808d005e37f470386d7217a382c072800100ce37b427c83f31c460f54a6b81351c461b5c37e881312a2253c993877912da0a14186840b0b8e177c3f08e110f6a527470f84df1be21bbc203440b81021b5c09a84490c7a4cd43858e1b10f6102c70781510a02510c11d81211016004c0118f4709be08542c88f68881704d488b937f1bd214940dcc04f05e605860a493c281cb04d485e8e0b0dfa204c40894d3129e1de449a948f1c460f34afd402f811a00bc03193cd1e1d00be0468135056e3c240028259005e3d5c03080e528821de44a786fd25de50543be87011f9d03967e0881310223f6c07285e90e1e1b444c687fa805f3c2400286d7005e06e40b0932712a21c74a6b95e309f23dda0b0c0051e1200bc0dc86d7287e16440b083f912ae1c74a6b86ad1ee6102c3e58ea482c30014784802f037213cc0b084f51ee6166c75244f58dae204c408806105124cac1e681f509b23ad42f092a289e71b5c01b943f0b220014784802f03720964029816308160184463828926560f340f381a704de3c5440a864f08ba191431e84d12a8a22fc2ef90148817058c02988150c9e1174322863d04b23d6c7b98f7709a250c445f8f630c4e09bc0d341b98dae114422b87d90df20fcc38e8951129e4c9c3bc94411eb63dcc04094310b363d8c75285df02c608240f0402f8dae00dc40a88130dde06e437c871d12a2253c4ab93270ef20fe4a1f93872882164429287d704da099c1df87571d4a3dac0fa802f0122024c71c805d02524f0c73a41b98dde1b5c40a864f10261174322863d04b206e426886cf117e1bd438e895112ae4c9c1fc943f02c2101e2c883bf0fad06e636b80371eb63fdca6b895707f2231c3fe8fe282c33ddc763806103ea4caa072c8150c9e1174322863d1fb63f0426888be811b3c2409a82b7011a06e4072840b000a05840b1840709ea00c439086d30daa404c81584f3118d1c8601894d72806255c0f381fb07f222a495380791d11102e0b085b9081513d609a82b709ea1b6c36986d51cbe40ac179854d0aad13d67848135056e02340dc80e502c24f3c203c0630db63d8c0fd8407006238e41798e1511463dcc36a9473129e255c9c183f91296024c7bb81290e123dbc9ef84f11cea3d7c2a19268880f3d8c0fd840728060bd436a88a31ee5058603181611ec63a940199487080e13ce1fc8ef30e01058627781350a2a136436d8057276200cc2ee8ebb02aa0bcc2a1942527863b1c733870902c23b12205c06309de1b6c37a86f100ae04d440984ed0fae14542b6839904ce0efc2a185410ade1774203840b09b307ec0fa8eba881702449728863061a4d7c2058382880f3d8c7b581fb0da6500a072c08d0372018c3788f091026039426c8f730b5e1f5c28383bf1ebe101c75244d98db61bd418ed3cb29c103960dc808d0db6) (q (ReplayFast.packedGroup 6 0x1a243bfc66f0d451d8616c80c48e630cd4090472589520712390c63725791c5623c956a8e1320ec572470195ca2bac41b8aa68df350749bf46db89524b62368c52f1e451ab61b0926a8d5711dc9d7464f8952093a325c16f282d18062568381259d1776408868725e5008601081208b931be4a6545b380ba04cc047459780be165a2cdc77927065374a4745998db21c6a2cbc03503de02422cac47b11a5164e34486a28aa311ec6fc408d8dba023228dd1050d2e440a27ac4f5233a173492044f58b9617248d544f389e645642c9916489e7165c2ca923289b31b7cac9440b8db23a0a203c6fd027a1e74205431d80c202ca138c30d0e7d09b609b8061250504d68b485f2811b00f458f408583e61802036c3cd0b8e154a017c063006607d40484005880e0214036802f011a001414d82590e260c7437586ef04d609c4136813488bb017c0f7932a84db3c8422e84d904da3e4226cc77d102a2044279445d825200dc327863d08ba04dc09884d90aa2392c9e18e8489b3140479580370e3e2544993937f2862149472793c31d1111767cc8f850a021c7c7c4944712a104d612c8005063a09bc13886ef0dd61c4c042806d005e023414e829b0c7a192c09a8f8d1ef23e447c2826d08ba14042dd84d884db2054408877d0efe1dc47ca413584b2001418e826f04e209ac37786eb01061c4c042806d011a0a7409a8815102209b4790851b08ba3b6c02f84f50e3d117638f895707f21abc765426d88ba205431e88110c9614042dd826d09b2146e3be84f38f261e1c3b8902684db00dc7d79021201209b471a85f289b300dc26c8fb91f5642c42f944d9a83e09b60f393c909b10216787806d80da001412c826c805f02340368005053a0a6c12c802f0dde0c747d28fe71f0204f43ce84f31f82021438f44f384b2001401786ef063a01b42798feb1fce0a6c7c0879d011a205428d85250a561d5c17f8e468a371b5c01b90b1270d13ce0028259005e1bbc18e855d026a14440468005053601b412c802f0dde0c747c0813d1fce0a747d286db0dea25d4042c95707f21abc0498ee303ce07ec0fa8fe31d6a16bc9a9402f811a001414e829b026a0964042802f080e1c4c18e86db0da213cc28d87910e3625444ab932707f20edc7d08f7d1dbe04f4357451b9f1a3f2c776813d006e14a402f876089e7020c38994b30aba145a22ed4b30a2d101e0368f14876f00dc48d402f80da001412c802f04db1bc418e8f14805f09b4042808d000a0a7414d83b70dd609c41378fb11f9e3e4481595e7027a25444ab932707f214d42cd86af01261644760802f1ddd0ede1368085011a01b4002829b102a096418e8f811fe63f043ce94e1006e445c4a88e47264e4dfc29284071fd50c7640a881309a240d2136c06d000a205440982591fce4064268871306390216046806d000a0a7414d88151026096437a86db04da02147f3901909a20c7637586ce810b001414d829d00da023437a86db026a096413683b7063a157440a88130df2117409e80850dd61b3c2688510810b3ec4930902b0e3e25444ab932707f250c4357900b010a3bba22ec06d000a0a6c40a864f08ba191431e825909e50ede036800505362054327845d0c8a18f412c83b70f3a1be4279cf811f3a3e4426886eb117d0ede03680050536204c7c68fe720321e3426886eb19a64072136c26d0f2e1e447c6426d84da0c767d08fcb1efa3f0437c813d1fb61c7c4ab83f90d5e3b7c2f483b684db1bd435580370a524e1c480932710ce254438f8faf1f1a3f9c09e8083012607ec0f7900929663bb2042c5e1076d01b609a8df71e42001414d881510261bec03684cf0de24e841368815282a1c7c3be831d09e6002c8018085204d13ce40a8f91010a3e1218ec79d0f0a3e52136c6fb00c64f2a036c063000a0a7414d831d00da3de47d08fb909e609b4133955f09eb00dc4a88957264e0fe49bf808f0a4a04a409b81311c7e4f0c73c406d80c64f3403644f38dde204c3eb85912abe4c5429a406d863a3f5c03681e703f607d40f78fc71d623b7c2d9935280db0c747eb800505363df437d806309e601b466c44f3921a242c4338957012239bc4ba80331c863f3c7588457877e1522036c5c7063a3f5c377800505363df437d806300da3b7c1db8fdb12963f1c2798e4308ae255c1fc809100663ac41df91ae88af20544ba871f1f9e1df422b44f39026204401881371cde03541fc8fcf12ae1c7c005877d1fa6511466943b79026204438883ef0ff501b62e5806d1f8e1ff47ed431d8df6018c18e425780a64a9209dc9510e3d001677f8005011b04d46fb40059e420014153808d11561de4993894f02760edc790813b2bae3c840468779129e4f8c12b445785fe575209dcf2104ae02343bc894f11620fe400282a70276115ca398f9888af00141538f21011a22c41fc8779129e095c09d806128ea0394a398e5f09e615248154257811a1de44a788b107f222ac9938f210dfa0014153851b08ae04ec36d84f50daa095ca6f8f988a37146c22bc457076f204c1db86ef0fae164429a89731ef914d636b943e8a371574a6b825702773afc09d44f589ea1c6c3ce95f889eb3e147ef870b28ee400a203c2ff0ead095e36a900509f63fca046cf21000a0a9c781808d04ae13d44b94257806e101a046cf21011a115c27a82571e55) (ReplayFast.packedGroup 6 0xaf4422839d21a13d3e23589e707fa04a412d825f04b20fc49ec84a705c227b45048105057a43dc1cd843e9bbf007c6ef4f3784b2096c1fe82b49deb0ff477a80c1285e56741fe825b04be25340f380c9019e04a400f8259004a0f34a828f151e064144095811f21ed3c5653987c915913c0e12d825f0cea531c11d820508820fc277ac0c12b3a1aec366942f0fae1b2412d825f04b247ac16f82d724be48543ab87510cea531c3d3823b2492110409c83f1040a417a779c49b1de311ec97f4eef9386032c4e343e1870e0f82609c3ff1b112a061ff8a8096fb390c85f4b4b819e03346094b4396fa2d0c39a8b4a9ddb2fa42b28b129dd30cf466983369dcf0cf4aed8e428037006c00880f89d8f0b44a0b44118036004476343c5871610441e24ee3aa3a1f5a76fc66111d115ce34485729dbb12a49ed4edb8952045c12545dd8d1e177276bc7e90ede4d6a75fc4a91d7d3b2e3128eae9d8f1a24727811304993b1608780189d2f11ec33791c11d2e4af26fcd2d9275a37e225dc42f09751fde011801d1cbd1fd63fb87f50d9d3a5ea7e8e8b1c5937feae28e9712dd003e161833725fa003c18045bf8d0e54222ddc5bf1bfe16ea761c68b10493b064a8894f26ae1de458b8001291d3afe34493db0032093a75dc48b1d6b3e9c1224eb181560852757c66f2af91ed6331817d0f693aa60d8934e9d2f249444b4e9585de0bf422f49718d0e1dda053c0b7136d026e053809b005917a636b84ff23b90bde36982f712e20a248ca91ed079a01cc0b18553115217a48ef4e918dae0184a72932a8e6301ec3984e8b816a013400c4e89a5b223fe220823a86d311dc1b446bd8d7a104c1c586bf0d6623fa587c7ed161d3a1639387569d0300fc38d90ad12a205ec8d8460580ba18126fec1e91bf9169e9be85a70fad04ce925910f0266418273ec623100939e63f693709ceb160c33d85d28ae719b42b986a49ce7547430c93009cd719f490d86989ccf052c9e1401980324b6a2a8c0190aa1398e00c931e9cbf00649874e5d80323d9272dc01924dd395e00c8fc49b7700646dd4e5380323fc20e9c01903a5393e00c911c8fcb00643f24e4b8032563a723c0191e6d391600c961e92530064494425180320942721c0191d5d38e600c8fbe9c6b00647cd40a180320282717c019237537e600c8df8926f006449b48538032214a59fc019167d334e00c8cd2812f006404b49fb803227ea715c0192add23fe00c88fe9c53006474a4e2780323b0a3f8c0190fe1075600c81d49c470064aef4e1f80324cf206cc01901b1386e00c9118858b00641624e1780324e82367c0190d9d00b600c802c85f31bf403086d9006a0be4a478e170122100493994d69c2f1b6494f42f98dfa1b64a4c416185f20582709c06129ea37c2708c6fd0b31383e34587eb1049382e09993909c0f104c9b44e038f3a04f4a0f4dfd806a52ea6fbc163040a011c3284df38da60c7a434cdf310d232e26f9c73d0e6e352a6f8c061297937b636c82889bd31b6418fc31f00ce02ca6f3c78911e1376e37d85988dbb1e4c36e804305b257da6d3cdd11a3a1d746e74d27a81e51ca66cc47501a256225e6c453088a0f025dcc01901c64ffa5acd19b20aa07a48ab4b51a70a4252575cbd515d51bae92e9109214648446f3923c801f00643758cd2800f00640078006963f00549fd4aeb9b42369c2fc8bd695cb0b0c25492cc8db71a3436d4adf810e0ae256ac68710492b3e2bd87b0954f11c4a2644bb86c612ea54fc4252729294624c896e94830df421782b8941742948f482df24b9280684d91df05be48f221fc21b093210fa216c42d2c4d27d6250882692eb116c4ba49b18156258a4d4cf4d16b126363d293b88e130b6410b46db822e1b6a00cc7090c4600624bac005060525cea6b93930509091e42b8246897711ec25d401980321c263848ade92db07d48a54959822e42fa2f3c65d0bcd252e233952e929318ac2ea48af835e041486f4709915e1c224a0c4a12b4524f68698698923b1a3c46fcddb295922be41f88ae917f12b419f48b3a5a63b82457c8af06fa2a9a457d3b9154d224e0bd94e28bcf1a6449985e690ff224c34c487d88ee1c8a43dc4a708321fb42c2953c90cb1254a2a486388ee12841c0842509790fde3fe861303ba0fda40ac49517711f2e3ea86211db91ed611595590b411e5e3e491648e030e04a9646cba86a08aa363c1af228113ce279915c8d8312b40e246b98cea56ba2eec4ad1eb1151624d83f089a3127cac844cf87fa201a1aec4a71ce500ae2ae92f6804f191c3514019805604241ae8ae5003220f44d44019805604241ae84d1099e143c2b58ae50032087433785dd0e01006636386b90e9e006401380f9107a2a7c3cb89f486bb134426785790a1d04262bb86a6805710bcac18ae50f8e1b2c33786a70a8a1f2c00c8027025203e44178a0100561e5c56a402b8d4e1b2c2a2866b0cde1f1c21786910d8e1b040158019099e12841ae95610f6a4584911923124aa493c0fc81088fc31f5c40747cb8d4e15e44d846cb8d4e15e44d886a3085e1f1c34386850f961b04365880f101a1f14a52847b15ca20bc56a960914151f2e36086cb0f6a11e4a52880c8f8f15ac35347b58f6a2b3c39e8a508f6b1cd439b8a408f2f033439a90a28a8b1b1c35c85450e9d1e361c084c28f03))) (q (ReplayFast.packedGroup 6 0x17a428787a70dbe0bda09dc25b002e00a412c91d723f647cc328813a8bd3096437e948f0ef2253c38d85990bd11b7e0338dec85ef096c12c91db23ae479487b91e700ce0bda18bc3a105bd0036083841d004204a412d801704ba097c01283cd07e60fc400680f71c6638c422f909704b2424400b87fd213e06ac85082d720f20ef410293ec85af0e849bd81f911c1003612d841d04be0fcc01081290d76005c12e801f0d9a00941e6821d0ffa06ac16b8e5708be1f5c3398317046e03ec12d825909c20e6c00691f123ae454c8fc91e323e50e6e910924d23ca48bc8f1915e801b1bf42c884e1001a48648ee91b322b10c5e2c8825b046216e484990a121321bf4006c00d28350b5e12d8259004a18f42248efb1dfe3c847c586d90dfa14941449317062e13fc7874107883a0084094801704ba007c12f8259004a429c79492271e5647ac07b81071cbe0e6c90a82d708be08c48b283a114720d3c53742d784b6480425284a305c20b5c886439b804a005c20e801f0252008485380f71cbe3cac083825b240209648f592271e52097412f83cd0dbe0e6c252925908be1bf411891b322c91b7e12c91eb1e563ca436486bb04ba097c251836708be1d44118925f22ca0e8451c873715050e6e12d920104b247ac1708383221a1df403392590db21bf4a6d871885bf284c0828a5485af26841898a58825728e44e3817713d1041e10e8ef280430b5c52f839b00420b5c08380cb019e04a412c83470dbe42fc095841505be041451042df818204a416f90fb055a3bd41c1412ba17e129c060825b003e00a412f83f307e243f43fc812b020a077482a89e71e06287236fc01f004a04821cdc2d7020e032c0678021018204a41cd823f05c21b7c220871d020a107487e471d94b621b44f646df85ae04a41cd823f05c2041c010841d21fa041406589ed043a1c7436f863d1de11cee33e86831ba90e6e16b81070196033c0608129004a0e6c5108f590c6e27f438ec0c111aa1b7e55184dd90662b9a1cdc441094a279c4368a1c85af0e6c25181290d921b0c12d825d003e009416b8281023e0d041b3877085af041c01082d706ce1b2435d82590ea2107484e42d78736128c08380210182096c12e825905ae0ce486087a1083a47ba1cdc4a3020e1aec12d825d04b20e6c16b83390ed64c421cdc4a3020e008436486bb04b6097412c839b020604ac1a0876b0ea242741568df2873704a4010810707361b2435d83670ea10e6e251801f04b2009484e82df023e0cb441642dfa1ee0b7c8844107883a0084094839b146e041c2528a0d05c2041487e41078736096c01091f104b2476c36486bb04be0fcc26e935712a21b7c3a881068dbf1df4708922089bb00ec09292208737096401091db04b647c436486bb079a0c341cd88ab26ae098c911835d0ea10e6e14286fd24410d761b389ea85b70fc40e5cafb07e504be05882b4804300845214107946e293c36486c304b609641e687ed14a61dcc3ae925d23d247fc92b86df0dfa3b0438e40c9949e271c12d8a3b080a28e41ae883714a500861fe80c104b6005c12e802904be09641e680cf0196072c08383f307e2008439d812f05b60b7c77d845f019215b48f0855502721384828839b0346142c777899122a10b6e060801704ba00a412f8f2508be03242b692450aaa04e4270905b0736068c2858eef22c207e4927412f825e09744a6825f04b21cec26e845e85af0b6c8f382d724210b6e16f82db23b11cee77c82df1e45137606580cf018204a412d801f04b2009406489fd0736138427c8a0110de0b7c8eb90f723ba447c39d88f909b921be12d801f04b200948f3910923fa48c488f88f91c910e6e00b80290cea262a064c9f713a611fc23d8a73080a2a6a010c3cd03960ff4083812f04b6097c1f886c90d760e6c3a8812907fa1b2436186bb0d9a096401289eb06ce21bc064802121ed21be094801f004a048488340c9819204a436c886f12a24c9c9ab84dd04ca4a349bd83990d921aec00b80290d9a1d5c6ef81a70fae45926efc01f004a138409090fe87370ff40d580c9019e1b2435d875107fa096c00f802904b21df44f587a723ee478492186d90dfa42bc91688a909fe48da097c3fd04b204bc0958de91bbe1cbc1cd89eb0f4e478277ac7a720ad37cea5790509bd304bc09586c90d761d446efc25b04b2377c16f91d720a24784033850923ca506c8ee4ddf84b6416c8fe924500ce142492a941b2461253636486bb04b23bec3a882df1e49041e094849b0946041c097812d129a0e0c4f5494d84b609643be894d23b2475c8f087a70f4a47948f38df323d1253616f839b8efa096c4f5839b23fa495492286d9063e1e9492e439b8efa1e9c3d191f7248637a49234107894a128c170849b04b6096487b90f905be0b5c88490fb07061e9c3d181ab220e440c88586d9020e039c87f84ff2201072e06583fd04b63bd40e5839b27ea4a4424d8a09106627ca1cdc25b04be09641cd83c1040a0ad21cdc0cb04b611dc4f9883306ba28220e5cef501960ff412d825f129a279c094825913de3cdc7a781ad040a072c50286811ea60fcc3ec839b1bbe1fb45044ddf93ce086c12d825d0932091444a889b1312207c3ad878913da377c1a0439b873a0e6c8a84f539e9e06b423589e7043604a424284a3048a0b844f68895020a) (q (ReplayFast.packedGroup 6 0x28ca187c25b22f6079c00f8029161e076c50b914f03660f6c51487eb23250b6e20287c9230a198436486c3091637fc16d883d05be2bdc19f87eb1d860bde255877485bf20cc41e8b0285b720cc16d81e7003e00a43438b0f2b76076c170914f21ba06bc4d2810514ad0b6e0f3801f005210740ed8a97035e453a16cc2bf0d761b342c887d70052005c0d082d913de27cc4f3848b0cc21f246ff8833140a28243f58e7c85b329d43e4822b1122260c43c88f10cc61aec36685910fae007c01482d903b6453c16d81af1502286216dc46d1512285c202848b103620f425a872f1af60d0c2be87b285b3198c115888b124a571416c8aaf0c1e1fcc20e880885b3101420e9184857f272c4e189cf0f922a0441989cd161e278a144c17902f627ba141c6c9004a1a6ca88413f8d0206c475d410786964e6a033c9f304562aaa010c0210072041c09f8a6f00ce4bfc408813a80cf019c0838039027e29bc256813b90662a1a033c039020e272c0338029003e04ea09fc039020e272c03380290042097400f825f1e12117c24f813b83b60a0c509410780ce041c09d813f13e612fc00f8029093e076c4f38283835e466a09fc13b020e019c010825d04be04fc22f8833141212b425589e713da06bc18c834313d504fe4088833141104ee08381770052005c01c81a100ce455a083c021020e273c09d92ff102220cc4f1413b820e273c24389c308da08641c380670052005c01c81a104b6007c09d89e3095a12ac0ed89c5139204fc4eb81ab13b606dc7708319112a211418791be83571a2c15f413f84b605f481191752292276c1ed87eb230d04ee0838833139d041e4e1846d070e019c014801f020e121424f849d0942076c4f19513138a1a0c4e4825b131e0b8421f8f8f020a226c89190e513120c6c1ed881e820f00e401092ff1022278c014801703423ab44e18025105e12f44f08377070203dc095898f019638fa033c0290072008400f806703b60784064849f25fe204409d813f0802041a09fc9cb13de07e40bc8a790c163c7209dc029002e068474f40c9819210041ff89ce8193272c2018a6e80cf00a400b80390342008412d825d04be032409d845f00ce272c2018a6f093e1b1c50940678052005c0d0914108020ffc4e7849f093a0f4c4f5837b00ce263a09dcea507a63a6a064c0390042097412f8259019204fc1e981ab08020ffc1d089cf1d9e04ea0d5c0210072032409f83d507a61b0c36689cb13de100c0fc817914de29e424f91a125fe182c40887fb1ded04fe12d825d04be04fc4e5840303d629bc769813a827f096c12e825f04b210041ff83a1139e3cd409dc49f08bd032601c825b04b203241e983d703d627144e581b707fe0e844ed89cf24ea1fac083c9e313d620bc1be89e08193008412e825f04b2032420083ff0742273c767845f13d612841be89e3105e2782064c039139627bc0fc817914f218748d04021802e007c014821f043a00e40d0802103b6032408389cb142606bc76441078052007c10f802103b6191c326825b04b2041c7a88f391db23aac1ed83a71f763edc3fe81ab1f5a3ea437e81ed293a27147cf81b713b613fc2f6410784b6096408383a11d9a0f4c79941079d460f4c74c40c98052008400b821d007206844e689f114d605dc74e4021889e087c0104039802e00a412f825907860f043ea81a28043096c00f802904be0b6a006c1290d921aec12d8017003e097c12c8025079a008420e800d0f8a0a0c01c810707e204ec1e18e5f078e11dc07b82052122424c84b86e3027e1d4485180c905b242541c190a1061a1bf44b9413f8dc61df4850871f0512254400091b0827700e453a410780720a0c043800d0f8a107401082590936129c25284a3270229bc5438a1305be295451c834f11da2c3201cc283001a1f1420e80210252005c0148259004a0e64058839b01ee03ec33a8039027604fc2208107034e1384a9a413f84b6097c3f983f28277096c00b802904be18240d3810708820fcc2f083f0807304a400b802504b2008420e800d073603dc14180b1003e00a417b81dd094a0fdc286803906ba04fa01cc21d003e096401281211eb200e432283a3074e04ec97f413f8252005c012825900421074006839b01ee00a400f828301620bdc0ee940b07ee27ac1a185f5094a06b4043825b04ba0e0c39990b30c3a0d04081813f10ea180c1d287c913ad0e960ff83a504050fde20e800d0f8a203a17bc129083a003412c825b04be0fc49ec84a505ed0e6e84883a3212d0bde17082f7062f28840828a5e85ef43f41d190f6850710740d5413b8462455a083c017004a03dc8b680fa80cf04a4170825b04b247c48eb90f9062e454a006c41d020e0034252825b003e00a40d580b107ee04a4006849b094610741e684a513d60e0c3be81ab01620b8412d825900ce47c48eb91f923f643e416b871f22a6253c09d938309fe01a48fa40678252003424d84a3083a0f3425289eb07061df40d582e1050613fc033854b2475019e37e871f129e1de49d5948f00ce4402141c3cd00421074006849b094a128c09489eb07064fac3be81ab01620b8400b802505061bf438f894f0ef2523c033906b21fe03ec29293168507005c0148259079a488492691e5220e48bc1cd80670ca222ac49a828324b604143f993bb145904ee3be813b00ce) (ReplayFast.packedGroup 6 0xb844578a18879312ac22f43ab94ce20bc53443a7874e20f441d835d15690e9e36486c30d761b3455d883f1faa0d76214800c85bf0b7c4e442e589160b94770425d87fe0e1c1d5403984b6097401c430188da21aa16fca11035e295a144c11f020a215a084c3db21f100960128aa2804f009c537406782ee3b1a01cc4ab0511009e012883f14f9009625780670212009c01c847d0882009419f82df1066294a16fc4af00ce042401380390882009434289fd106620f419f835d16050426257842900cd009e01286110212009a15fc3090f4e0c02013c68505be1fac17b402589ba1a1c4fe953f004a4fac1d388290fb2009ca8e82bf079220f45188af71d522bc21e4c83d13c1009e26e868713fa00949f583a7095e019c1d28029003e54fc0f28811004e12bc033842b041e0ef44074027a5fe18fc01343a7895e019c343953f08820e9c215825904be0f040b79417110e20f49698a9514623b8457b43a7888212bc0338687002e00a412f825900720e9c3ff83c92a3a068a1d3c68705ed0e963438625074a1ac41d343a5802e00a412c86250c32068c1d243a78072005c014825f04b218644018e4c874b20043fe83c6804b13741d280252b5a0fca012c351095a1a1c0128f58874b137425686cd095e019c40886bb0d86097c10f8e5d020227f433486c9002e0094a55875101ee04ac1d281010d76005c00f802507e642fc31281032afa1a9c33693bd0aba39844c29207242242542978a3e874b20f44dd43a18b061ed21cdc1b323310d764f5836706fe29a44df901b0c461cf434f8ad086a31a1cadd431b886627aa16dc67d26950b661a284b48277087c09d42bf8916121c50b42898ed60ce20e5c80112b904ee40884ad25fd04ae09583d513360d444dd412b934e2aec1a98a3a823f19f47c74107a30646441d19170812b188c407400d80ce544c00640218af24fa2006c6230052003400b8067004211ec0d080950d921aec36681070d123b8ca8e86a30cda4ef43ab811f1396270c4eb817d0511047e1cd8a79140605dc144410780ce003408384190395041e04a8017004a019c010847b01ee00a400681a1003e09640ed810709724fbc4e5898f1dde424483c83a1212d041e9dc80668043019c006801704ba007c014825f2a72188c08381a1023e18f431f845f093e076c21793ef0041047e04a8017004a041c07b8029001a068431186c90d764fac3a880672a721b0c12d825d003e1b3412f82592a5255f435181e10ff61914323868908be047c99a90b3093a04ec8b18a0b0255041e3118095004a19bc3e38f8a812b019c006801704ba007c014825f08f254e404a821d0cde555495e9529020e069c0f086450d0e1a2430c845f27d6007c36193350d9254943bd955505c21b343fd825b07e212dc09d91ff24a2469c91f8969244904ee6d384f523f246847469104812b019c23c825d04b204ec04a86230d4e0afc1b7931d0a8e0c0215fc6c90d76097412c95fd0e9e0c2204ac479002e097412c802506ee025498e413baa26019e551800d0d921aec00b80290d9a096409d866f14ea0d743eb81a7257a120403386b90eae0a2415f82d90e7a271c0bd8a4685b3274c0bd8ac8857f479c1d3925e851345848b287c91e2a1cf45234067802e00a4006835d034e1aec36687d714ea04ec033898f13660a240bd823f05b504ee033800d0d76005c01486cd03420d743eb82bf074a0c6c4f78a7902f20b641f9813a86370c6c0bd817714050c6e00f802922ca1f2418d8b0f07e6076c54686c714490e964d18995136605dc3cb435d80ce19ac30c957d074a1864aab835c87ef096c00f802904be0774ab181e08513188c41e82892aae2b82144c7811331019e9f580670252041c34383d2820f19bca94821d001a005c01486cd2a3a1a940d3898b09aa4af42248481114e194a033c1070d12547400683f3057e0fdc14482df00cd041e08383d287ef0c6c5554107820e4fa21cdc28909e50afe00682bf13ad041e094801f004a047c2b5810685ef1b2436182f6820f1a1ca8e86bb0d9a1f5c40881290d921b0c12d801704ba007c12f8259004a1d3c07c84ed0c4655f431f880f100a1fac99a8513055a0c14241845f0956208455192bb0dd6041c1cd43f3803e00a434488de85ef20a417b882487a70b7c55d882f157d003600683d30c4a0d721f8c6c90d764b24240874f26390f561a78355149d0e6e5a88a5a801b10cc1cd86250d861aec36689eb101e20341b987d70cd65454abe800c87a72a8c219839b0c4a1b0c35d86cd2a96203c40687d71dc65454343800d801a1fea1cdc62507360fc4219821507aa55f41e989bf134e560c41789ba87a710cc1cd83d306f62a8a1f8c0ab0736189435d86cd134e10c4ac189bb101e3b8c343882f137d0f5600b802907a90f5e2198eb087ab19ac33781a8873718941cd86252b5a0d721e9c0ab24150d7641e82df06ba2c3c5418687152a54741c383ff243a2bc21d2c833137d0e6e41e86a70aee26ea1aec83d05be3abc50343418cde54a20e5c25b003e00a412f849b03960d02010c02113990d0612d825f0a890c6e4198af285031f741f041d789560a02064c01f004a265c09040678b22079c53789f300ce198c3e4888b124a571455781d715120324187c3872439075e12d825f094a075c3f983fa85b71f2416d830f1066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd41e6950524ca2424930879102e21c7c854895112ae4d5c1fc82650b2e0e648d581631d1d052614f91ec807f1d649ba402f829e490401f92290292496c8b3850b0a0e4184925802f02ff0fe4483414f89fa052202bc2a3240500fe02b921724b609b402b9217036a459c0a791ed02fe4184030803f0026004402890a905aa4994149889f114a1de41fc82871be24a9c18681290242443a16ac803029100fe0a791ed24b605fc830806122ce00fc0a480571e5a0b5485484fd0a0e4904925928b1c1610e403542d5829e47b492d817f20c21b648b382d524ca25ac14942d5a4b6459c01f81490dda16bc276854309fa492c92080e71c16443a0bfc057055a485a0a7c057054e485a0a4c057242e053c914817f24b6015c90b814f245209b4929814920c2459c36c82d5292a480a16ac057242e053c155c2a1245109b637e81b58542480a0a7c14f2482496c929814920c2015c90b9167036a47b417c91b305ae480c37b83cd24c60cac99841b5a4b6494c0a49061029e490402b921722ce0a6c90186fd0ab60fe44ab94150e3e49843be82f509f6492c3c293d124c5053e8b3814920c2496c031814f2452522c017414fa4b6459c929814920c2015c90b814f02ff0a9c8f6414f83ee1d4a0a4c14923da015c90b925b22ce0a8c1569203236a48a20a4c0570552485a02bc0570a16015c0bf91ed0556203202bd16720c200cc0a78057248213ec830920300c2052492d4057a0c2053c901806124b6459c01980570293492c3ce813d2819015e02b91670066496c2838e2124a5015e92d81b5221e05fc8f691670066053c901805724c61bc4369814924c1015e37e806100ae0c544bd826d0da642a4930854d05fe399a0a7c14f24c2496c0bf91ed22ce0a7491481f505ba1bec069802e829f05fc8f681b5221e496c8b3831d24c60cd43868727053a48a40fa814f05a90c7692d878724ce05fc8f69167063a492c27d85072482494c0319486863b04f404981f5053a48a20bfc1b5221e496c8b3803f00761b64901817f20c20c7493086e907ca25449ab947f024a42a416780510a9a399c742924b0dfe498a1f2d0610076480c92d83e52482102c0318ddb249653cc3c390a924c602d40a5873087cb00ec901925b04c20d0c26d871300f6096ca7c83350e4e0ae41f2933507e61dea18ed0610076480c92d803f04c20d0c3c984d9114a4d5c1fc89510b3237f437b91ab24c64beca7c417fa4b60c749ab89510db214249258e8302fd0c76a3f812509b242a416792610a9a50020dad25b036a47b436c831d20c213fc2849241249601a4a078e82863b06d48f6925b22ce00fc02e860529e60c7442f83f9215249849ab89570dd2153409282cf1d0a136e93186f70f0e166218ec1b523da459c01f84d9114a0fe430241b5a4b6459c0da803320c20a7c18e41b5836a418414f81b520c2496c18ed20328de22c448584ff00d249020dad25b22ce04c415281f524520a74901946f11620fe40da42a5854a0b7692084fb05ab380c92542a5aa0621749c1806882931c9c2a087a10e9d039e01d9217054a42a405a81491cb249843c880e720c21bf436c871b129e49fc0bf40e7854a42a401d9217029202d472c92610f221b640818f2d006a1c5c18e8951129e0c349ab8779024a099416e82d529de039c920807d278d0a96081803b1e5a136c830806102720a9470944db8dfa1b6401d921700e213fc920850b24a602c4156922912d246cc8d5916702c622a20bfc4ff248100ee0bf90610076490426d84ff2469136e2cd84db2495166e2cd910f02fe4184704925b21521bf43ce916a8b37136c925891f24b5136e0bf90610076140c920417fa4b6136c91a86e5006a018401d92410dfa1b740bf897b080e498418692631c02492a26dc0350076490492d86d909f6101c925417f80c21bf439f877910ad00ee037925b0db2136c8308035080e00ec0bf924a89b7496c414924b0b3651fc26d889e8b37496c0bfd0a90e0e01bc41b9061006a215c3bc817f0e7e443c186814b016a048403c91ab0b3650240484857806a1b6442e889f129e023c58b83530e3520de36c90b9105b1de493f946f221d20a63839419221e496c36c8e830ff2253c93f90a88ff31e741ab406d8e0e01bc6fb88ab120a523c03693a68dff1e1c37b825b027a1bfc950871b2482017c4ab91ab07f23a2c049916703ee524c2ef92528fef1b5c15682a9054648a48f6920320a6478ca6991ab22ce37dc4a847a79d16459a3cbc1f703e2459c74591aa87eb1f9c1c983f48a7302e429c84d28ee70d8497e4771849a092c31b88fe8e3b16c47a541e1802a00440f046eb86e25592371c22101b2111a36fc76727e11b1e31093f1083e1fb43b187671ca62022328d18103d24192326c57529a913d620984f4874b0e9400646118bee39d2304c0051d2912ee24e84ba8bdb199c66c44d188ee13422f4c06128e9178633e8e928afb00543fb4257840e095a1fdc44d07f5152e22489748a8f1d1478d4545a75a360a21cc06129e90c8e21c832284a345cc12844f58946392a279c47f1cc50fae23183ea89bb11d4ad44435886a3d0225bc4731d71116e2098e2e807700eca7d443f883e3aca1fdc45b1c690fce34587f510510f6e250833e87ab508476290be85130d1c144413b934e273c52c801f0052129c09d8a8903b6) (ReplayFast.packedGroup 6 0x512c059403580ae485c92d800b246a00d437d92410a06492c02192610a521c240a44043a4b6015c90b80350df64904281924b0f3a141492986f724c6002c91a87270e3e25449939357053e47b40218e49018a17cc29282cf24ca1b9c3ab403580ae485c005923524b61b5c03680350f3a492c281808500e500d6036800b246a496c36b871b215e253c2929383010a492c294911724c242a401a8505248201a4887916b28020bfc8f64035801648d492d806d0dae1c6c042924b222e42a48578951264e4d5c2929253026a01049329167006a47b405880c5059e011448180af26650216005923524b61b5c4a8932709be16444a793830a1a140c9299241026a010488a926522ce46ac1028df702c64ca48f6406d801648d4021814880af002c91a925b0dae01b493080f524961e442948057215e010c15491ec80af496c37e805680db0aa48f6813924c60a8c901808524b61bf43d1800b246a010c0a79265026a054c92991670a0a4904034806d221e0534196899f0eee1a3c9b9414f8f461c9c00592350dce4c443a782cf0a4a085a09cc00b246a0aa48f6925b0dae1bdc09c80f52496445c854916b221e0c7c02b40f5a4b6002c07a92348273496c00592350f0a492c07ac50d0fee494a073c00b246a496c36b80e50372058499591ed009a3a048b340e580c206d206ac26d24b5034e92d800b279a48d2051d25b0dfa002c91a86d71d061e744a79117105a42a2042c00b246a496c36b890b29b100fe005923524b642ec92d806f291900d60059235270e0104294852b22ce498422b90a8805f189c10a400ba4b600fc8f6800b20c21424925850b24a600d492086fb005e02144a79383222a01a48d5910f01ce480c12d82a31d16485c3fc90a8810b00fc8f686d9006a01ce9f19240807f002c830802f007e49942dc856711460efc96480b1034900fe01a92410df6002c830850b24a600fc8d58d27222900fe0059061007e0a7c901403f801641840178163040a00fc93286d500e600d44549240807f16e49944035801613fc830400ba4b600bc01f9203029e490437d80a30ace499401a850724a6002c8f6875328e607ec0f8894f245246ac9c1807f07ce0fa4a1c400b814600d42839253007e480c0a792410df6002c14e945700fe48a42c88085235500d6051803f2406053c043802f2496145401a85b128ae47b2051c03f2406053c92080870146492c01a91ed00160a7403d807f2452443c09991ab00d24e3c3574035807e480c0a792410df600d4705910f00f604e46049216814700bc28385430a82494c8549261014647b40b881e703e203548d540a38a7e150c28384e1007e480c043802f00aa002c14e801d00fe084c4c581a2807f00bc37e803f0146217c42e93572706034c27080e50a0e13ec2a1854124a649048549261222a098c8d5825723d9039606984e1014621743bc873f061a00fc043802f00aa03948f683b5054e385490b92c90dd651bc0d49011293e443a072d24b01460fe44ab86fd0f321662069c0a307f2255c017856724ca1b54a6b40a380c2021c01780a323da00d46f8809103ce034c28384fb24a649040f891ab01aa159c93285ad28e503560b1805509c2150c29f898b26e9034e92580e70265028e01f802f0de20ed415392170bd242a405184e10a8603d492581e72a01028e12c802f007e0ed42a492610da60a9c90b87932b0a443c74591ab01ca253c9c186fd28ae16c49298797222a0b7201fc6fd005e48a406982f9242e47b412c80a3007e42a41798e151146499436a94e120a6253c8d593831d1603542a1815528ae3b9407e40d5810e04cc4718093248207ec27e925281471bf4017885d07f21de44ab85ff29c246ac93281630ace228c96480a2807f00c4030806b118e00fa069d229010e0d0c06990a9056e00c40a7924100c653cc8f6800b00f601fc88791ab03de0a92069c0d501a6053e041814e81ab0d0c04382b681a7490491480d5001601ec03f910f235604c40f7826501a6494a06ac34315bd00fe925850724a5002e09c9217029e490403186fb04b600bc7978f310de20a74914800b24c600fc8548031026e0354047926107f2334c4ab94e124ca159c45187bd0f7614ec304874b10460ccc3bb403fa4821bec043803f235607bc06992530a2a150c042859128ad034e37d802f0a0e1c74925926101a6540201fc02f00aa058c745802d221e04c413292530b62082401f945684cb490437d8087005e17d40fd85150126150c1fc856712ae5384932400b8df600bc149925303f6002c4a7895727060fe488a93df1cde46ac143910e8273053c92086fb0532498c19582a1053648a48f68265006a494c283924b1c16443c155812902724f1c85442ab9c321e4448492608533053c920829324a60994155429380c600bc2d88507249613c494586d321523d2c930426583f61d4c14d91ec829f096c01784fd09f6494c925814f24c61bdc3c28265242e0a6c8f680350b32255c1fc85b3221e0a8491481fb0b2e39bc8d582879d1642a2132c4fb2496053c27e92530e260d0c701825b005e01540fd81f1245246ac0b18e3d07ce00b414c93451c86574a0a7c4fb249613f49298713005e053c91482a1242e380c0f891ab1c7a0f9c22c829929f24b620a7c4fb249613f4929825b005e07ec701921705360cac8f693310db2)) (q (ReplayFast.packedGroup 6 0x28600680a08127003422d4091801a214a047c00d167d02360068e2a810b00347144083801a389a039c00d0fe101a600681d480c30034711405f801a387a020c00d01b100e600689fa805b003470d4029801a1b3a013c00d0059009611a82370882007e31b824e802f07b40fc91c2801b00340428025003e00a4041891d008100360418017004e00e4006825904b602bc1594039804a003401c866f00be01841f8857728d1017e006805f05c2023202fc00d03ad00e6012800d00be0184039803900d101ce170807314b220fc5314073801a43ec4d6810500e50186006812b00724ba202fc02510220874006801f005212041f8805f00c200e40ed82e10276023c048834b062e0b7c86f4091907e26da047c2e1001a023687d83171359009e00689eb004a0d740204017801a4ee44fe808d00d22a8c041808d001a005c014804113d610a40d08027011e05dc41f89de811f0964006825b056600e43be86c90d861aec366915522a2454c8af86d90dfa1c644a8894f26ae1de4a3f8e5520f243440a380c91bd502369f5800d074e27aa042c00d06ba27aa041c00d063500969dc800d801a0dfc0124073943220fc5164025804a00341bd83d280db118c172406b889e191c3964025801a0dec01486cd00d21a1c17b87eb2a3a1354035806d1d5e0092036c811001a1a741d2821d050501ae34386a70d4a19bc1d240698d921b0c35d86cd00d23e8c55a4069907e20ec55d40619022129c97f405f843a120497f404180822bfa006c00d06fa2a8c41f8adb27d60036570800d107a2a8a02ec83b016d003602e847710760034053405d935a1b2436186bb0d9a097c12c882f107602dc02e84bf090a126c250849f093a2a5c51983ab1bd6086c082800d07861f143ea8af30cc20dbc36486bb04b61d4452984730e6e0af440d912b224e52d44bb405d884a003202bc6890ae21a92024c5870c0e17ba020c83f10622afa01fc26b1f9100f63d887270f6500ee08d8119005a074c192403586ce002eaca82b68003496c01d924b02fe002c000803b0a2e1444925923520c200dc2d9910f00fa00d403092030e2600f201ac00b000200ec288851720c200d4914923508ba46ac2ef8037249616cc887809100d6079c0fa90a907ee1e9a01ac00b000200ec9258035242e48d4830803724b60354072803f12a2255c99383f926fe0edca24808f0a4a4984854856301ce04ca01fc00b006a485c06a923526f2496a01dc00120c200ec920806301a500ee01a9217001648d40009061006e496c280925300761bd437e86f704da480c93192290656020c48481fb26624cd414d92612ba247b4728910f00ba4cac42f83f9264e4d5c4ab937f018a1ce438f403b801648d492d86d729321404929925b001648d40009061006e04d49328035242e00ec887815100fa00fc02090a91cde079c0fd81f103ee48a48d5916701ca0ee4150816324061cfca47830d079a04840919439002609242f181a71d0e4fb2020c035242e0004830925b0652510c1389202807f002c91a8def24b500ee280925324b6002c91a800120c200dc09a92650dae00ec29a8591253e0004830925b001648d402e86e122ce4a9c99590a903ce07ec0f8804d24520c2c8d5403ba4b6002c8b49234806b00d4901800120c2002c91a80370076255c1fc8605221e01ec020924b0a22145c09e8713007d010601a9203000241840059235006e00ec4ab83f90c0a443c03d925b12a24c9c9bf852526ae096c7978f31008202343b090a923da02d40a593b3009e04842548e43276e03ec197848108be05a40b280438e42093a020c03524060004830800b246a00dc01d895707f21814887807b24b62544993894f2706096c36b9261008615ec3d092630dee39fc920850124a601048b38049026e42a49d98e8b0f71010e930803524060004830800b246a00dc01d895707f21814887807b24b62544993937f0a4a253c9c1825b0dae010c93186f71cfe490428092530082459c0248129026e15fc85480b52766013475f8120809300ec4a8800b246a0004830803712ae0fe4302910f26ae00d4901825b01264a643cb922921520a74a8391ec80871c3419a943a807700d4901925b001648d4a3c92630e1a010c930872700921df401d83350ee900ee92d803b24a601243ce924b0a02490437d800b246a00048308037290a443a024c71f24b5010e01d9253006a480c92d800b246a51e4931870d0002418401b86d70f261c6c37d92410a02020c92583b7027a2404433803f811e00f602f93350bbe46aa01dd25b001648d4a3c9263007649843c9871e8077002c00085f50a2e144c01a9203246a418401b925b0f421c9c7008335221e181442f932728624dfc9328525292100d6005923524b61b5ca6b800120c2002c91a803724b61b5c203924b007e49042809253007647b412c8061129e255c3bc83f928de4cac2f4910f0f2e42a2000d25b001648d401a920329a6000492585032482496c01a92030dfa015c90b800b246a253c042882d007a42a2000c00124c2015c90b8035240600ec8f6804904b2496c37e800b246a1e7488b80a3123e42a4920910f028e02d42a482ff00ee50049ee854f09e5000692d803524061bf402b9217001648d436b87930e3656144a8894f221e4c9c038808d215249fc0a380b52482140c925891b0002) (q (ReplayFast.packedGroup 6 0x387416b8293135e0b5c562867b2aba030426384cd0992132c2b08533121e244c49688eb124a184410d859d035a1f143e4801f08462852149c67b0182131c26684c9099626d456585610a66243c49688eb0ba6086c0d682f685070b5c26384cd099606440c7829305460a0c06082a90cf60b7456585610a66243c475821b144e0aac17242dd855219ec16e4293855206440c7816f05ae19ec18a8325098e1334264859f124224b42e887d9107e20c450d895d15810a0e0c7819102de097c1518283159a2b2c33d82931062086c56982ed143d0a8e12f89b912820b82141c47b031e06440b782d704be131c266828315de29fc2cf87c9124a25f405b8e3b0966292c39782a28507235431b82d7099a132c33d856105060c6c10d893c863720c41ae4283893e093c103940a804b0c5c09080251c3a4d0411c942f0886110407180d703820a0c16bc25f0cb6199456642838182097c26384cd09960a0c5668a2f1496086c340873d11d6243c29b428381821334265867b0652086c11dc83f11d6243c12c41c1a0520c7406c824a804b048418b823b004a1954314862d0cb64b9c0e04025804a06040c6816f098e133426582830b3e2484493892b125a245442d832f018203a418d8a1f05ae283a18dc0e901ae030412f831d01b2533c194825906362b32197c18f030206340b7825f074a28bc53f831f065e1f24549820704ba502c55b43a5830206342648611035a0cbc41f883114360d764a08a34865f0c743b8428384be2bbc513831d217e0b92012c25f004a2bbc51382832aba0c9641f8aac8507038c06b82830651009612f8025159a28bc19280e301ae0c6c1418ab6864b097c26384cd2b3a08d453f84810f92292c2ce938b1c750c6e12f84c70996030407180d701d203645258edb0e7a299429b8eb72b790096192867b099a1324194959d065e24bc2e981ad004a0c6a197c4c7099a248c2ce87c9107e29c2194c0e301ae0c6c06c9423106220fc5604325898e133426484cb29a2557431b80c101c6035c0748283141e287c39e8537121e24b42e888310fb2542451a428381b2007a11dc121062e1a0410d825f098e1334265823b25ce56744de8655018223ac487951704b220fc52582d71599096626384cb147a0b5c54e423b8d02086c0e0865b062a0a0c23d81b704760964a9c8a6c847711ec20b8a8e8383097c577825914fd05fe11d8441063a092c74481c102fe036218ec11306390c7eae6826d063b043c0134315843620fc18a431782420aa433d8317063a086c26584cd0cb623a44a286990aba06d218ec3171c3a0aa4185831b907e286a185c191047203c4185431795ae0aa433d917305bb131c2648a7705ba096218acaad04b229c2185d42f0886037c81480d9004e1104310928104950bfe25480a304950b7e1a7806c84b3131c26684cb0cc21f2412c4293898e133426586570525048609089d484db044c21b412193fe0aa416f826d02420be641f8aa485ef007c5134121835a06c426384c91446127c1259423049e18dca6882e5024201f491585b124710b964188af485c320c44e042df855219ec26384c90cb60a0c16ecf111e1613f478c42d78e7a14da09ac68f026905fe321817e826b11ec24f813484db0aa4418826c803f127c00f94d085571344176426d84da27fc12f82ab160228d441d883f160a2b0423d849f2a3d0aae1558a2285ab0e0499742ab8cc2131c26684c912ba1f64154883b107e174449789230b3e05bc0bd82ab132e2a9417684ad0d1e18047fe955c85572af42688a848553097c56e42a5835a508a151c377236e543a14ec69b0cde53449b1821d10224ce429c85a48537147c0144283899a132414140498d0a012214cd4230a8a3d1c2694293a4ee167a12fd3e90aee2b8c41e825e850f06cc1f5425f84be00844d74283837224bc2e9426390f250aa12fc25f27d1015e336805684bf15dc2b5855d04be131c2658aa5158a2b8c51186650e6a04cc29889ff1232033444888fc84bf4fa42ae856b0aee15e4141826315d22b14419825e85074fa42b58ac527d215e42bb855d0c46131c265866515c626bc39a853112322244a158eaf13fd09b6340821b099a132c2fc8edf04d909c610d84cd099618d444e824484db24bc12b426b954a0f6c56c425f8436131c26684cb0cca23ac48785310a661cd40608abd26c6097a132c66d0d41098e3418ae884bf097c334866513f1097e10d84cd099618d44488ac5135e50ac4ff425b8162084a12cd52b1271095e26684c90362174a128c55d0d4d0926346954e842f34840828c9883af0b0c221839106061dcc027802683ab0dcc133933a83a739c49bb83e08373132c26688e8836b138430f867103223c5ca61858901be026c28b41a18ada145a0bfc12b0f3e02fa0b8c04d19f6068a0b0c35b12bd055606782bd068e216425b403ba6de00ea0a9c48104750546312859280773cec76181de801b003401d414f801a1b8a0a6c00d07e5052e00686c6829300341ea413d801a104204dc00d013504ee00687f4827300345be4137801a1af209ac00d1bf104ce0068e96825700345dc4019801a0062090c00d0aa103ee00684f281eb00346dd40e7801a394a072c00d03a503660068e4e81ab00343f240d3801a13d2064c00d1c8d03160068e448167003449440a7801a0942051c00d1c85) (ReplayFast.packedGroup 6 0x51b2193c6872a7e33747fc83b8863715c41bb874b0f650be61388149064a0bde18d8dce854b264c6e841499b660a941388c4702920d445c1942b019a221c17b92d3192a09241938dd0849337449558d76829336cc5c1942b019a221c44692d311720bdc1e98c950492052417c83a51a5e0c544c9414988f20522124c2491b0e34bc2488f0687a72e0c343953f192a0ee618a8d1d1aee125478042f999662c3467842f78d12127c268950f2a3a03f40d283b520f10a961528c4704e20bdc6d98b832856221c96982f9077232946f192ab064e36121dccb8305f250ac4468915110e4b4c06686690e6a20bc1f08ca70c5e4d2c6c3841910961d54a9b42f9a856223448a888725a6033433486872a7e373c1f0862f192a4d2c6bb42f7893a09c45c1868909a25474a9283b9019a032c66a42a59706311c13883d3054a0edc06682f705f220bc1318d2c854b2e0c33484a10d0e16fca9f87d907aa345c6468d71092a04140d7824103a622546a38879259e0dbc15243d58d0e54fc5c1866928560334443888d25a6245464a83d50c5e373c1f0c73527ad0f567c7934b1a090f4e5c18c4704e21a2424f94fd09a254741dc80cd076e54fcab343b9834a1aa43aa80fd214641e40bb8868876f36f44178dbe84c72c34417889504c636f21dac17702f2354a1d5c6610f9212ca1d3c8010985050695f8140874b0d1c15e84b686bb12a410f874b08fa0b0c1b08ea10d5a3dd42a580f3010a3c4c773432f892206bc194c17928b10c96336856b28d10c5e96088fc85c32e0c1708d9708f60c5c2ca8123192a0c54a9c81df115a437a18dc82f1ba10c5e13884bb046e2e0c17b81230eee369c8858315820a347217ccde31b7e158c6f18d2f1b7e0d34332873505c90bde653882f19490bb6287870f1e850b96082814310e221cc96989112a663e3a170c2710266365a0d0c4e10c3a068216ec6691ce10b5e05195e885ab12b434793ad284656ec7b08f58855320cc6e842a59da250ac66a42a391121c4414587fa84e33734138829d907e365a149c34f24110a0e418883f1b5509c66e68c2f0475097e250959084b311ec3914257835e39aa124cb0d2556341211dc83b1b9d08e6312957c846f548c9b1866f043a204434393390b7e51a47578539053a5664329422d89523b7412781bb0145075e04681d6841f225444b884511b6230a0e0c1d5101906e6b11881a836b18cc9a541ab8cde05420cdc6190d3d0626042833c829b0b0c255876b06c2218498695f30f821c44046877282930ddca9e41358e1e0532090c2672ae9037e3ea957e803f007c1498ae8803f007c41d82a8803f0a0c154801f0cf619f406f8a1b07b628aa00fc283029204d4090801f04320aa432e84cb099a18d444e8ad91dc2288a09ac0df003e0864154865d037224bc4ae87d9099a132409a414da66a13e403e884e82930a0c00f82a90cba0864545953f26264d3433c81b9125e0534571953f0cf2190c3f693f327e24d3425387670ec605220a6c2a9083e10644e88ab1143617ec12b4149803e0aa432e84750996133410c88eb110e08b40dc892f12ee250c490813b100e1f1440d814d00521f3c0a48aed045629ea0a6c72f0f8a030400f82a90cba131c26686ed101a15642fa86990b3a14b45654149899a13241fa81ad0ba617d4406413b81ce201a072c2c901c904d615285d881c702946288099004d007e12f8add003e27fa05cc13b029a3b0c255870b0ee901a69be8028803f007c41880b900d2038c09a85fd0bf62bd41ed8aec826b27944ec83db0bee2772071c06901c620fc4e840e38bfa0c92034c65b0bea20fc349813513a22b042fd8ab100d2038a09ac47b2a7227542fa84cd099617ec09a818907b628ac0a48a90831313342658a351532052610d94bf269504d609a806915f1038e0d581ad0cb62a94511848b0cfa09c206fc4ad067e2b6206bc4ad029102e605c801f1062037c0c487c501c6149432d84c709964d0470e942f0182066c0da897f122a14dc299873d0ac2035a0dac83f1c7628f20cdc65b099a132c10d867d0475062606f85250cb617d426684cb01c64d0470e8191285e18342e080c1107e2ac412c8ac10cf6243c41d88eb157a139410d80a11435038e57a8941064902e6418883f01720624a448ac08173007c4188591107e02e42fa80e30cb606245608e0d086228d41078ebd0cfa06b454c849104e106264a08aa481c71f1406f85250cb6131c26684cb02de159c2d18f0b12421a4c47540df81c620fc05c80df0d82062433e83db14350626360868b0cb6131c26684cb07b62ab454e8a1b0cea45cc10d8a7111d61fac3e489210b4605bc35892bc81bf02e42fa8ad3158219d4078932529a2037c0c0809b086256dc01340b98172250457c85f715e9038e70e883f153a20ec0c48abc81af4d0411c942f133a283c221844101c6035c0e041898ada06d20bfc6b901d619d4078818102fd02e655885f7155901a63468ee50b0e19cc10e818925ae4af42de82370fa2110422484e70b4e093c05c806883131a342c3818903360a8c7438069004e13dc12442a38d1a161c339821d049a4b64744806908a251f200fc01f052720c4154426b89420b5200fc01f15d209ac141c25f107e2b72090c3db154900963b38e0e803f27fc0908317004a007c17c82a8803f097c56e82832aba)))) (q (q (ReplayFast.packedGroup 6 0xada27ec267179a4be227bc2b32aa24d12273d3fd003613da211cc9b020a348a01bc0370846139a27bccfb03b513d610a85670a25012e025939880f701ec03882b683c7078c81e905503f24162279d49b072e202a278c22126a9139e261842f006d136e33e887f023d134ea1487e0899b45fc95681eb2389108e1b7803683b30a540ec85c487c34d2c6814037806e0c9e41f8b7085c70dcc3d541c1870e05dc171415388660f8201bc03700d320fc028c8311b3900de41f80370d1656ec45f82c7024601442b686130a35014601b80251c1e1d8c070833f089e1134220868b2b7622fc091883f058e1fac348840b00a219dc88187a10f4a184c1838303100a50f4377806880a30094707833f089e113422088bf0d1656ec0e0876301c21fac34588110052162c09182c70efa054c00091030a461e843d280510ca6184c183910721fe134c11985c921a10706707833f089a110434595bb117e048c163874922061e94985418388520702070c0e7099900de01b883f10762dda01bc037017320fc2784037864e1a2c3f5833f089e00dc2c386710c16108c2f584f3017100de3f588bf064e4b2400095bf0b8e4d3441f82c70992048c2928183006e134c27380e11076136a273c83b1b46139c6a186cb187113ce3e88804864f0c9c21686910afe13c40c1c8bf2b7e060a193c8391082375c42086910afe10b445f95bf042e0c9a278c831107636c2273cd13023e322226fcc391b4637d45ec44db9b4617f45ec44d98686050a269c123058e44120c1c123058e440a01bc50d0a02141c81b910121fe441c0318703006e1be2070c6150d82060c2f8812301c113262b28d9a858f132464041938fa6203a070c42b01c2064c0529460857f0b1c9544051a8ae13b402882be899b182c3f5880489970d2c61044c9820a342a187c4e70a250b161ff830e81c30b140708026898f016c5938b1502ee2d8a25bcb870abe2dea1e4c81105860f2222ec1051a35116e39480bd0a45116615a94570a25115e1aa834b18d51146133837325951126240821d08be46f4161877a887318e493644378e9a1d1401442c5858a009a02fc52100bd10b62b285611b6d0ec600283b084ef09dc1824423abba151a162c2c529711046161835b08210abe20e82ae81df03bc1348304882312047b8401f81ba007a0e7c68d09524b6412781cf0145102e2b08d8c880f20c464540898ed602221fcc83b19590fde162845e87eb20c441d8b9087e720c441d8bf882a7037405f863b02a50fc641f883116f10ede240920c864f048c8814315810a0ce20d3c01d0022069a165c7d90369008e011816527a90aa6145841b2425089e2028177044d007e07780268013002400f42a38fc60322149c17b040105ae3df816b09a9098e2099270833738143b584ab1dd6209c3f1808c8293066c1a1814917060c9c131954106860a4c15483510c4a10cc1519429101e20343e98083010a1ec42b887570aae0b2c3fd82f78946561a151c4332852203c151880c85c31c443fd42a9862a0bda149c293076d098e0cd8343029255041708263064e365c1a882a887d70a3404c896287d310cc81742639706066c0a48343064e098c1f483eb1066365a1f4c4330c4a203c4069429161e1fa41f4808d01ce1d8c3d543eb9b560d2c69743e9886620340e0880f2852400499d43d3ac3602421dbccb30696332a1bbc96707c10c6e25482c309020f9c02182ff01460364a1692d8808706ec0c0804285c3066c5c182e11b2d0c561a783531b510bde665835519dd098e1318d0f06aa34b2131c34b069a36a2124c49f2b4508be312877e833709240cd842d0291066e1938149033608bc2b89572845f066c1248327029208bc3368b830c4a55ccaa0957d07d108be193819b0cda05440a4419b85ee0894193814904922e0c3129573086255040cd83770f4a03f41e99339101e2034a14822f02460c54835422f8d1254ec26887fb0d663b8a0cdc249064e0524ab9855d05ee2e0c117831b04c620bc0cd42639a5a32941318de2833719a46978dbf194e1cd40cd431b845e0524aa09573044a2e0c2508687267256acaa9951d1ca211e407e83d30eaa0edc83590a3020a0c6c69643b7991a3274636865f18bd08be0a4843108ea19a41128b830d12127c71694fd275a1344a1b861b037611e41e983f1076e0fac117816f26450fae44688911172260c1f58d2d074a33ba1f5c82f07d6456a1f8d541086255cc99c8e610026558499143e98b6a048c18a8da722150bde193814904920fa4218958305ed0fa611b8c4684930c9c9f582491b2d0b962b182e4864f0fa4257832687d7356c3e48dd881c70d9c07195e087d30a746e643e789023d721f2c963277e20321f0c37315650c5618a8c9487ab50d4ae7432782920c9cad38d9687a70f4c06780cd181d0f4e66a80cb187d0c9e1938dce87731dd479d432780ba2e0a18dc7350e6e335217cc81326d90b861aa8dce829309c49f58148803f007c42342a5803e21420a4c149049320f46e7414982922f920cdc0cd05c905261708d9704e2052417c819b06d654941a880571706311c35582a5110e4b4c64a950d049106e63d9872f011e06e2152c6691ce23b4465e419b84e2311c0a482f900ae2e0c334831b192a0c5419382a5112a21e47388ed11bea505c65e8ce502de1f540cd86190c82) (q (ReplayFast.packedGroup 6 0x21e4166c55f0cb217047388d4e854b39ac248883b1af509560198168840705dc168420188ee54e20b4c83b1062375a019c60500660b543028033262608040eb895d0fb204043b189970d1e12b410f88110cb2508c0d68f4703c2148c101802d217e4eb42a282cd063a19cc72b816917aa117c2308255054a220469d8d6105263652152c92d12c2365212acd0f199634fc6b28d9f091e0af428b42038c0a00cc9898201132e259c10182551a1630c466382a501a211c439e82bd111a16f445c834305d2098421482b0854b151c6184255a62604043b1899712ba12b410f881103ae120ca118f4707da4f52101c95d0fc604043b38379011a147a100d51305a900ce0eb8033040205242fd867b0c0a1964101876b10c210b43ec8699128624b49f883cb0c3e46844b0861d1b29080e0eb803304020524302825519da077c30f8203166a15848cf8455058e437a12ac1490c1a077c31742038066080432c81d70292187c2168202840318140198200840717ec33d86991cd6250c24a92d307c22cba100c25904be1c5407e81d7029217ec10083ad03be468484182550406166c59c425590c20dac1d342038246095486f8105164a2d840338b68840306b40d981b118ee05ce25087ed2a7210642c2403383ae18141ac861b0c6633b4135861f190217ec1358d61092200cc3ec94530baa36542c08608806719642fd84911cd62a84770889710aa180c44a8923043619ec31a87630ece10d46ca858328a6184476f87df0a3a149c2ce803300c71f1426740338402080c019817300c60a949d446358aba0dfc3d8463384d6365a30dc1d70c0a0d641358d970c36077c314826b0c5f187c640821b0bf6342c69d8d61092a3b842c58401070e11bc44a8d95041e18743c491c50c5b0dcc663461b84d6365cabc860d8fda4fc43b18767190219646858d3b092a25bc44a89230c0e365421ac0e70c350d660eb8605086a183443181df1b2e187c2fd91a102521df4316830d0ed621841b691a70ffa46648d491a30dee1b541ac89530e3118b6302860d086a218c0eb81df1b2e187c2fd91a10cf6342c6188c81092a516430e81791b2910d60eb860d0c0a544c21a461f836606c463944358c3e10d4314c76b06da2b3a21ac6590869187e61a8c851a7e359433e852a8c371874402460d8c0a075c676865907021fb44308d97086b30c46408d3b10ca342a1c0c38106ea10d2305c1b30fba4bc2304c61d158d0e8e068873d276a0ba40bb83a31d8d181e3e488188c0b30bc02841d9863a0762300c1b300cd17fe44d89891571019e20080668be71f547d9402d890203a401645f18ece00a22f7c68f095a3f0c85f43e197e20f820a6c14d079117ae0d981b11665154e41d8c4a876b0ed4613817b189d10d620c87ed10f62c7c40395c1015e2902016d423217e0784016823481cb30147388c70806b10741b3828b006a00344af80e505cd09e621a878884c710440068160849b17ec4b241d9849a154c0ab41d18fe6128c10e847f082604dc1c587c304c60764a19802903a2034c3af8279004e0f0c1d8c2c9076117a62f48841106a2f6a2f4cbf910722f622f1c8bf0aa117861b387aa8bbf20c42ef429388020a4a2e9c57b015e057a2d7c83117d5075e0eb95bf0d22174c2d785508b5b20fc2d645df907e33422ecc3670ed2571a2e9d62903ad174639e8c628b93128c9d245c5963a034459645b3822204540134365883a0d9414580af056d001e0028006880f20fc20345ad906230ea2c5c67d0b6515369a58d7a8a5706bc248854c87f3157c64c41d78a560f6c0eb43f5906220ec69a41d79062348c29583db106236e42d68037106214ac34885af03ae0fd42e283f90d1a162c02e8cf68b8b178441d8cf68b17162c0aa45c18abe312a2decdfb01a2405a2dcc4730e7a37ec0688887111a4ed447288b92a4116ce2fe88928b63086444795ca8b5f30bc29545adaa2614aa1bac47906ea54f22d3c72f0a3d166e0678bfa87c30f845db45978a921eb20ebc56103ad162e08194ea8ab7318c6fd8c0484ab095406680cf180d095612a8b208aaf03340678c0c896f2d2c59580d1169910b62058b70884f108c5c440e1804a03820e0c46d03810eee21684b687630eec1d842a989460aa21dbc427076d124e219932287d70d9c1f543e986e60fa2140c4930501154605c884880bb1df402e454f806e052212fc47704bd05861618160826f128c09b40598252016218cc3ff06310a060d982808a8712a477345378cd639ca296c65d0d31029e10e80a68a5720fc2968bd10a5614da29ac5351c1d14de2a186130a62320434b80510a6e4d343f58e0f004a358440287630a0a224c69d454d82ee5162152c2a51219151e6fd8cc68a87366c2af8d8c8a5b20fc29645418a0a14fe21488068a5b14b4028453b90623692296c65b0a5a2f44640833f090a4d346b081af1cd617f429bce0f1b2a20ec6cd8535804a1d8c070453384ea4b2a298c67d190114b641f852b917e0142294c1791a79147e2bd87b28a2f1f24200838702f618c20ccc47f033208d2288c73519ed142e5c38b550eba2e22282c7c30fa600a2280ce150a25001e161800684af17f412b43f7872e0fda0ebcb910abe2dfa003c29503ae001c22f439385860a3401f801f216a385a02cc00300b21cbc56141d787260a5c0eb44ffa9f2) (ReplayFast.packedGroup 6 0x1aa61638b528d4b24ccae74255907e342a06bc6a52a26035a02ac57500a9035e06b8b6101ae0954348805d1a9d1a7606680cb1971095612a95a70d49095612a869d25c61a9606b869f907e34ea34ec0d716c2035c5e080d7107e095434e84ad067e1a4434f82710d421a9402e8cc08d4b19742fd867b2b9e21e44a285650d311a8641d8c2a8d3f0b5412a469d855634ea326cd4f106a35422b2c5651a9d17761a68347198109560b4883f01ae34ec21780d7107e560c69d4209888a163a06bc0d704aa542c41f82cd01ae095421580a10326508c1048f7a84ab035c41f864d04be2f4412f868f095a204434888bf005a09b42ee8d9704aa19c418f810112ba2fd42a242558d220c7c85582548bbb177413644df9bea365212ac67b10760952072c0e5289909566b484df04aa368a326cfe101ad18362fb8d9485db02b431395b9042613e440640d7907e035a06fc7d501be187427082ed1009035e268805080ab03ac35c80d7008e01540af860d0c991a4e24180ba833315ec0cc467f8aea03b4ae14199815a56e2016c199005917762ba80a10e8e16f2137c57525d501d6214837f04de01d21dcc5651a410c2e2b28c4a808b01149ee40bda84606ec85f86c10d1e204410f86750616177405e865309aa1adc35f86c50fc602841dc4313a2e649a4ace4311843606bc107824106260c4446c46598aea1d2c2de4655891626a2169c21b09223b8444a8879108a0b4c47e431fa626154205dc21f102212b4080895d217e02eca11420b8aea03ac0ad4023806a1074252821f01564b7c0e195750c8a082c029831f04f61ad4011429b80c20a6a31cc7ed27e2201c3b1876701cd18d63b587b08c6715d407595c28c5f15ec8dc45b9870e4aac2dc88948c370854451880e8aab0dec2aa4323917a0c8a308d43b0d664c422aacd9906fe3c9a14dc55526d613a414d416d888605b200ac0150022079205dc0bb1fa118363d181008c17493c82d81f722c118268ae914103e240f2302d4631fca1f5a2ffc5d512622ae22f3d179228a07c481f45db83c24fb2148c2910051175633f860a8ba715ec0ae45c191ba23da2dec37f0f6516ee1c881852ab516e623588cf2b2e211212ed2ab2c2209722cec0ab25c1161e1a4959a8b0b161c2dd445588aa00a20acc0af0ade05622c0c091100d15fe34187da8ac756349f045618d0237322afc40525ea0b622adc453071e3ba22a6c37f1361027e85f942312ce043c06c809f06fe258a2a3d3f10fda107c31080c51011150e06495b28a7311d43e4822b1302456a198c3311abd149e4c08ca88a4706dc5e4451f86fe174a28ec689284612b458788bf2acd0a665878298899f50d47c744718d125472232c23717d5118615e85b888ab128c145841d00e6484a21dc5ff1dc110b63a487b287db1f243da43e1888a0b247c5413382664fac5f343ad90662faa033c48907fe0e1c6f38066862f42d42a142e5972e2f4c0be8bbe82672f9c1dd82e50eaa04cc5f08baf0e6e20bc5f18237161e0f6c5cc8bc717be544c58880cb1da20f8444388b3174904ce1dd82e50eaa2fa439a882f00420c5c337847b026608dc5d695292a722fcc0ef83ad179d0c5e07e90a3062e033c0668b92862f2c1c0688b0a85cb2f745f486652a261cd4417831726c604cc11b80c12a4a0b945d6431787da54949718bad177a2c6c5d08e2d069a158c0668103062d0fb639a86652a4a4b8c1728b1b019a2e82172cbbd16360d3417243e1826654da11bc5bf0d0e4ce4408821d0cde4d8c11b877f28d214e42ed43bb97a220f45f443ad836e469214cc101117e19bc14c43a78fd62b521b5c07f056900ce12c826d06b200cc0eb83a705560fb41f081df075a097c1b543ad874e0aac1d681af09421a44200842d0afe0eec21791ca885b0e9c1fcc37b265d0fb601983a72b1609b21d6c83b19210a6634784ad10220a6212cc033074e0964136c03304da0e9e41f8d8c84db09b41ac83ad00661a440eb82710bf64c4c32d83a71ad90eb61ac825f07da1a440eb82710bf600cc1d681cd0cb60fe41d18c3c87f300cc6a243ed80660eb461783e0875b00cc34881d72a2609c42fd867b20c60eb41dd857f0eaa0dac2f3924518161cdc62143e1907635d21d3c1b3187a35141d1c40104050dae41d8d4a8407080c738402d902212b4347802d28464eb485f8f4703c2395c05d810084db097c1ac41cd836606c463a4199a84609b485f81cd0256066418e425984b20d6601988311b710ba60198d8c81cb039444342d9880a118c25a4033907e00ca033c46509120b62019c83b0066019c6cd42a5907630e212ac8870366039649692f080cf03940198067055605a2033c83b04aa039401981d705d2373c2fd82a526261344a118d4f0b8235ec0d68066854b17ec33d84d105490ba6971825481cb20ec019825501ca3e0c6cd427f88f609fa168c47b2a4d039612a803301ca0b3641d8d9a847720ec64440e581ca075c11d85fb0cf6196416682d110f225141fc869885a320ec2ad42cd84760b4412f855f036217ec32c85c1059a33846a78471111a515445c843b07450b4641d825f0bf619ec152c5530cb21a644a288790bce37ec66040e583ae08ec2fd867b0cb2418c12f82a501ca21e44a286990abe3014638860118f5039641d80e4854b17ec32c81b1054a19ec2af854d112a))) (q (ReplayFast.packedGroup 6 0x2f60bf80bd01e203dc0dd82d701b103de25482ff049e0604021864102d903d61c3848f0b6103ce0e1859c81db0f545f8402d86ce3dec2ec83fb010a00b419d844b053e0f0206fc18f08fe08741c584a3079e0f1206dc51119b5034e66485f71995024e2bd854080d720ec62940638b36300462e40378f9e137a019c3bd076500b61b38188800b003c002839901f6549435f819b0b5d003e002839901f6034c019802d001e024c207864706c254fc05c402d88fa0b0c732806b0171003e0028033001e00dc0ef8005073203ec161802d000a034c007854f073203ec05c86b909563f340d88ec906b612ac4088f1305864c6c07989370ede018c71c40d3800a0e64a9280fa80d720442558f1308fa0d7c076806b088e0f22035c47d05860d7c07680db049a0c1c0fe8159004d018e21b8532805b1d2c2284005907e00140888259073203ec3558bd0805720fc5d1400582220e6407d800504ae16ba002c111073203ec00285fd005615b406f402b8d561a44015876b1c1e20fc575402b907e14ea002c11100c620fc1cc80fb001e1aac772916f02de095c203802d0cfa086c29d82830cb6160c3618499092200146b5892f10aa3b7c20980d31246251c28c88070b3e1a6404784d7005500b62e387c303a220fc33e86ab0a7603d424881af05b600b475a88970aba0ff430181ff06ce021c3d887b3056e3b54669406382220e6407d806302161f5433884ab0ed656ec430806b1f9a190432187e900c23bf404884e90f56170c2ac86f306da067c1d880f6821704441cc810b01f5018e41f839901f6044413a828d0d560a5412b81b10cb619f42d685df0a7605e45538887111624b4301892500c64bc214ac67d073203ec3558d9f186a0a0c1978ced1ac90a3635580890bbe20fc35580890b5a171c29d8aa7110e4b4c16d80f50826034c3f9880681eb20c407a4275801e04441cc80fb0d56101c12bc4ab0ed6095a07acd6b01123592002c47f043a35ac6d2841303a2034c25180051b560b240d880f512c20a543ec8e0684af21847e687e900c21782125c62b260d062e7708d7a82230e6407d8a9f0d75036e16481110a42036c05f4159822a156a08dd38d1fd900b62488256801f0e6407d802d001e265c1ae83590b5d003e016839901f6056400784a9267e02e44088f13043e0b0c23e8f7509be024c01b811b09d604e20acc39901f600b499f813780661afa08dc4a9043e0b0c23e8f75267e02e4408868f020238e4789874d04ea13549c4853d061100b61cc80fb04960e6407d802d132e042e355806881671a94296402d873203ec016873302d100b601686710faa0e6407d84a90d224b3c05c831f02023f3406484eb09d242fc0518589031500b61cc80fb0166042c016899704b216ba016c1d706d204dc016811a826f0d642f4411b84da1afa085c39901f602cc08b811b0db6042a002c38b0b9200141e1411b86d2256405c40b3873203ec125839901f604dc08d80b3073203ec146806905aa1ccc1cc80fb095202e4a1181010eda1dbc7e6815900510a361cc80fb026e12a43558477084a12f4196810102d1092e268828c826f04dc1cc80fb06ce092c1cc80fb0952108209bc39901f612a49678137051b00cc41886bf132e20fc5ed413788520e6407d84a9026e0bac1f8833d07a20a3404e82b6867b1f4c3e78085067a17641fd43f189524b3c125d0bf017104de1cc80fb09524b3c85f824b25b202e41f8868d006a143a069c1370fa61f3c06983fb00c202142c7450f83c23d1c07b856d1f0d13ae33884eb033e4cb42e181e1273913be270856f0a1d0da6212836889bf1f4c0648100851f0a3c15b410b88520db42ba80af056e579408585bc87a315f416b8e5e879f50cc06942e185c220320acc4291ef63b540239374821715bc057810b02b1003e08b84a9043e0d7c161847d15ca03b47ba800e849b0d7c161847d119503ee07d824d079e0fcc1be952c879f097c07d424d81f611dca9c80fb079e1c0412643cf81ae03ec02883cf0362097c2e381df0246437c4188426879f097c35e424d84be05a20c3c96d209903ee41f8bd101ae095402886bb107e320407d85fb092a06c412c865b1cd615744b7889510f219ec2e388310faa061ca2c88fd02de0304a608d9d09d21f5467681df2352205c8d28741012214fa0c3cee5186103ee64080fb092a25bc44a8879030e137c619418792de225443c8df5186103ee12c92c9190206c42fd849512de225c301825922de05bc0ff8087049a0ff40c3865b1cd6157442a8895043619ec2e386c50a76332467682bd08e6077c6b1884507a20f3c2eb84ef0a2a03ec2c0837f29ee0ae207dc67516e61d648cb810526ba03ea362c65b0d8725bc44b8603112a248c75480638fb2093403195c48b0310a42de87410e8e160235fc83f10762f62028c0510d861afc38081488d87014435f883b029211dc4188de3084a12841bd84bc8d7f014461786be8d830d1c9f046bf87b605a235ec8311935195e64d875d19310146028829c8a83189c05695b9101a13e410840518d7620fc2a0805089ff13fc3d842578cae095a2a0c7eb004a383c3b185408d7720ec41f8d9a8d7320fc11d46b1842e2e1a357c1b71cd51ab6998854c87eb10ac01283f51c1e14163b1850487eb1854450425599f209541fa887d1062348a1fac25f07e9) (q (ReplayFast.packedGroup 6 0xe640158431183e370423c90bf12ce3cfc79e86b504f604ba035c4a104fe01aa0adc11f020a12542b14143892206dc4a48e6a81eb050c825824280d74b8c14683db01d600ac348814900d603d40ad805d18960a946bd8ee1041e225449f8bb482b7128420c93f10fda5434a9c832b25a103d6146869100ba01ac01583db02920a34075865b01ea056c1528c0482b7056c60882571841056e0ad886501da2ed207ac02b00d60a341ed80eb0732154c5f481730246085c0bb8b1f27da4342035c28d0d22017401583db02920a3407580f5053a326432d827d05a2062c185806b039235ea13eced70862188406289f52c361f8c1fd827d1af503163b680c507a6202213ecee1112e236c0db8491070e12844fa87d907c609f41b1833883173b4444392d303150a762a3829c85a333a40ff8c10853b312c0ff8dc881eb00ac1ed8149051a03ac32d846f02560a7463d8c0518c603d4635429d88de196c10b829d184232dc1dc8d09130a0e1c169429d99c2095e08f8895092a086c12b8788851b20ec075802b170d08d623682192b9e0af49634207ab4e0b520ebc5fb016507262fb831e81d730bc07541bf901a203c377809081eb0af407a40eb81d600ac16a802b107e2dc441f80eb0a6206fc43095790fb22f446b081b5190106fe41f802b01d6048c0df934d02920b1c5e88c811cee17ec44a91051246187416d8d94837f00ac091883f0a6203ac1638e6d17a2342c6b08c811f1e11bc1c38401091e225418887890c5a43ea0d0c361261903ae1cc80eb022310cc0aa819b1dae0fac1b393350c4e02c414640eb886605540759313024e259c05084330c4e02c405c811108b105563f594a281d703ac095c6271cf103ae41f8d0b107e00ac5b8802b107e03ac34b81490bee10cc2fa880f285220343f480b10256125410d87c50d2a19ec7c7889512f212cc3978d6104ee0e1c07387890ec60b8c663412b966a320c16380e703421d8c63f815501c2316a075c02b0292342c21981e70c4e00ac640880d0fb21df45b884950056048c33d82c71f1e44a489c88970e3e236c42a894f12aa4e0c9af8409070e06dc2eb88e307c5038604682e281731acc2b6862709c5027e41f8d608127116c329402baa2600aa028c2d110820c22015c83f059a01a401595bf013d00ae01580510d3e024c04f81d7117e4d34707833f0cb21d8c24280e1107e02e45e88d610b16365205cc65b1746319462d8c8318e60af42fe8030813f00ac14e40938056014434f883f0056365c9a680eb0056027c0498d971c1e1d8c070833f090a02e41bc8e0f0ec6038419f844d08824d343f58615186235846ca92c507fa203205cc0b91b1a04ac60b8d0d0cbe32ba095c21b186211846634093907e18cc049802b1b2d024e30a81fd067e11040df81c9025608d41038092863f124435742ed8d7e003c18442e589561f2c2c68fcd12b61bc42a142d1907e350a152cbab041e31ea136c26d17d10a7e41d8c70853720ec5e2402baa2600aa12ccbbb1842083e2fd860083ff1f240ff415b8cba2eec684815b04a9080e32e8bef1b02056e2fd815a83ff17dc1d04015802a07fa015c02b0d75017e41f805e831320fc152416d80c21eca015d5130055057e2728f42815b0b94056852881f753e40b6402b805601a2056c17702f630ca02acee1036e086c231806d07fe0e1c107402b815a0154015883f000a196c0c481d118622f442fd80fb1a7606c4a2a815b10ca080c2428cff07fa0ba49f887ed0ec604ea07dc1b10cf603ec12a8d3d092a0ca207dce7110ca222c686892505b500ae41f8055015a00ac07d815f0cb2120c64086590175057e05681888057265c0e882590055056e0d983a2826b160c1f64127826a2572075c57501560dfc137843309fd02b631480ac81732ffc63f8c830cbe316a038c7670f61015602a80712b021aea038c07100aa02e414f83f281730154038813709420fe2038c05500e2545c05c4071928220fc02a82cc80bf20ec667405580aa017cac0806880bf015414f85af2a2e01a402ac83f05a2057c17680550aea03ac02f829b27e254fc90787a30aea03ac3ac815b00e2049a02fc57501d60684270861d26a213bc03b805f29890a6e168857501d60c7c85b84430882111417492a901ce221414d431f82be0bb407d82d100aa09ac5e88d611a7636542c58c8085db18cc16842e98fd2519a168c2d104d620fc0c4c2e917a102b6056857b0c4e0624adc409fa626027a168c57b08660bb20afc83f05a2057c16643099076350a105c83b1b45057e31482d100d101c60758575041601c40af4307885a028213bc60d1b2d024e94b80ad0c5e159c049410f86f2028485f94230226043c3a481bb01b2010413b42ff891612d2175cecb05310b6e330860685af19f42bf42c98cfa158212cc1e704b1003e0f3800e81f70e6407d429f83ce0d62136c1e704d90a561998392841f123c107403188de145a004c03100110a3628082b88137026c96e8026850720ec6ab427582de124a12bc3871af5093e0fe83d7035a05bca2c424d87fa1e3210ec65718cd07fe0b181a883fb02ac67341bd837a16ea0e8c57506da18d20b6c37f02da570a0e3c0b10341067e20f81c70421062673c86ac82ff02b42e9416d8b2e55d20acc0c502010446b0d80a08217064424940f7896e2dfa078c70f28f5) (ReplayFast.packedGroup 6 0x353400795a5000a003c03080e1106603fc09c81531baa001405b8997192d054e00280b7022200146c582df19e904e600280ff016e018441980e1001e0c6c0cd8cab1b160cc41c38d5d0fb2047e2198627101903fe0028061107a20cc0078b8f02222e32070c005001e0184419883d01c202dc002927a81c300145c69579171d030e219880e8173189c05c84d2817f481414581530109003e05f95b1001e03840618c2f105e353a070c0c3017e003c41995b11a75030e05f8ecb2b62003c6a840bf800a003c02180ff013d026600280fe808700146a6400f801e06ac0028d1f000a02640219120817b00146e34043800a027c04c800f0732204405e8ffb284642fc34784ad020206b40818ffd0eb62574a1787d90086371c002834b09121f2405982bd29921b042e08d728167001466f4099800a003c1248d9880bb00146bc400f80ba4fac007808f800a325a02ec00f00ba023c7658091907a20cc656408f800a02dc59d400f801e4fac047400f801e0174061808f800a347c007c11f00ba003c9f5846f00ba047c00780bf1d9620f44198b90801f001431081910ce6122c10d846f073204e404f8105069620cc0598bf100aa0ff444a8899116e23040488331001e33d4407880d074a4f8404c87d11b861d6c0608073011e082411e4091800a22dc1fe8621032219cc0a5880f101a50a43e887e901221d8c0708cc3074a02646b980c1098a4aa209cc005014e20f45c6411f82724fac237805d023e04e405f80c39d9620f44198d34817f18942458681069602cc06183fd018208bc353882b272e4704321855d031a06042228123102a02fc04380270426186c1b54139800a347c002805d106637540028dc700ba047c23780a7016601545f8889502460d2c082848b04363f7400286610f9204e473c8d78827300142c189230bea16841ce878919bd047e02e811f0272189441e88330d4e15dc5c84139800a047c02e813790662e3a08fc0051d962e12061c10506960944123405d81864fac02e40c380ba01ae6178060803f00140828d1e801f12040358621032206f4007801e80bb0174061811f1a4208dc4178d22823f342c02ec05d0186047c09b8e1d2a9604e46318ca1068e0af43e494c91922050e31287c6827308dc4178c9a826f047c0618c891d9620bc645411f80ba030c10d8105092a047c23d8e1d26c608dc06095410686105c1b781371af60e1c7b688950f12338209bc82f1b961f243308ce3057a4f9208fc0c31d9603b6a588d9a81af20bc59e405d8186017411b80d3971203264178b8680bb030c02e882f16ed030e00280b7000a2dd45c68941105e2e3a059c34b09123d345f840ad800a347a053c005016d027e0028b84813322dc13c4069800a3752030c0051b31017e37782b480bb3b2c5bc40518856099c1db83732a86396a01bc7f31fb100ae0518336800f0b0c25182f9010a0d8416184a305f2068414b8007011a0c0a007c099033d00260568c30800b00240b4883f001e002400280b300ba00ac028823b01ae1a3c01b80a7026e10ac18d8313217d003e007881100120014059805d00a208ec02f80d7006e12a41768f13085609cc09c400f801e002400280b300ba00ac34880510476062406b85e305da052417284c902e6082a007c0b301910026004883f031600140598c80800b20fc00280b3059900260598068800b02cc03480b301da00244308ed70fc600142ae800f00c2030a007c76b0f51001600488610fb255e401580b302b600141fa8149032e003c41f8276801f02cc0a1809e801303b4059800f0012030e41f840a8013056c07680050cb6017412a84db0bea39e40c18008801f03b402e8255020a00ac0ad8005047e003c2ae81230c4e146a007c05d04aa056c07680050856002415f865b09b617d40c980911019002602e8255107e03b408f8895020a125401580b302b600141fa8149032e003c33e821b0cb6136c2fa85f701a639e46b18aa9068e0a2415e84730186513c42283890011056e41f80b300ba34ea076c02b064e02ce617816904be03b423c80b3185e0174326829f2606035a076c0ed016630bc02e802b0c9a0a7c0ff83db0556035c0a486a11b8219ec2b281d7053503b661781c8816730bc02e864d25c630bc0e4802b00ba19341ed81490cfa07fc076829b0bf6056c12a8565016612ec350415b805630bc02e864d07b605240ff80ed053617ec0e4867d023e04142ee92d302b6250c3ad89f50aca1f64125869881db30bc0e4802b00ba19341ed814912821a8407695cf04aa221c96985651dc205cc1418547107634e20ffc05d107633020e4c05d005620ec5b2418b80ba265c06b4159880a23d442d957705b101760ac805d02d105ce33d823482b301746178068811f023c40640eb91e6094a064c02b16e1010e10f8481275a0f9c02183f680d719cc526405d80ba03ac35d405da5c601ac0b9931305560f6c075802b0d2205240c5805d01d601ac155931300560f6c0a480c91896083c6bd40c981d601ac155802b07b605240b99313031619ec080868f268e072406484a110223bb45cf8bb503fe09b405982030bea056427486710c92151211ac5f7016507260b9806b26260aac1ed80eb00561a440a4818b00ba35ec12c81c9041e312a0e4cb9b046a2ed20c5c02b10762ca458c820f16d905ce035931301d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a24a8e80bb181a043c0a495d127d633a466287c9070e10041ec410f8bf24fac67440bb981a043c12c80bb0c1e18640e58cc72a260524617826d826a33a20e5c61902ee10148ab81cb100645943e4883319d50966087839903ce069430c80b2821f30340bb839903ce45740d284710177043c1cc8c2f022a120c05d8090847306bc18c413f880a05ec09f405586c602b41b1836f00aa32c2083d081218607e4865405584b220bc39b837b06de0df41b1826d0d1238b421e849f1ffa0b0479f842100aa4ce479e80bb28c6184435a84b904f63b8c11c8b21169e11c4ab08b5702fa041a11cc2392145015621e868916ba308c67e847104720154694426d86c60dec5aa836318ce0d8c1bd8259105e09b4691868718363b44a9f83db110e340c459814884db08dc69142639dca33e212cc36306fa348211cc0cf01963064611866d2a52547411c825f029230745ca8a5d1829095e8c791d303d64ad20facb59208a07d48a0418784ae061c0fd81f92075095e82491cd03ee452212ac4b70196311206dc0db0e6e1cf46e242538e6e302a128c7350e6e3172127c5d11921092e608873d188509260d881b318f5090e20083870f92239a11fc34d068e043a05fc0bf0fce0aa211ec05d016a100402141c3869a2052071c36703860b9c08c80e284771f8c3e78806846b06ac162818a845f1a040d88328800b00147fa422d800a2bf2107c0050aa904ce0028132818f0014063420b800a2922104c0051f2d080e0028ba883ff00145d941fd800a32d20f2c00518d107660028db483af001442141d1800a341a0e4c0051a6d06f60028d66837700146c541ab800a327a0d4c00517d906860028d7e833f00146d04195800a34920c9c0051bb906460028ca2831f0014601418d800a31e20c5c00518dd06260028c86830b00145eb4181800a36420b9c005197d05a60028bc282c300146aa415b800a35620aac0051a81054e0028d5e82a300145e5414f800a2fda0a5c005173904f60028cc2827300146304137800a335a08ac0051999043e0028cf28217001461b40ff800a315a07dc005185103ce0028d2a81db001468840b5800a2f9a042c0051b5d01ee0028caa809f00146e14037800a34ca006c00519e9002e23a846f1645000e902835b0006013c076844306b60584145841d06ca01ec15b800b0162003414593d9094600dc9b3404f86b6000c90284a313561d9400384548083185ca2b40078e9236b2001c00304c61074074835b02c201ec9d9400382c20d6c145800305f60abc05a81471a61000e0b080b506b6481416184a30082000c181803f009e021407c90b50b65000e39787490006001a020c35b240a058414582c3094603cc08a814f00820e441e4845f261251c42a540f3816a4edc6988269056503b6161884d25f901b603680b9895653a2036c2a32b69019e22091b680ab149c1d54023800a315c6c58d5f058a377200ac061107a005406f80150086001400a8c49000a00546e680050172005401180ed02961884033808f00da066c02e80551a3d01b6002846901e60e1c02a806d18260b4c3ec8861196903ce0028cc30e7a03449da87c50185019e002814b18aa11a403380f31ae60e1c02a806d05a634640cd8cd681e7001423481d10cb201741c3805500da0b4c65a4067800a323c63c81d10cb231a40338c6081db005405e80051b9a00142c180ed011e408c6bc40ed8f9239e42fa87b48173008c00a80b901bf00146e940b9821e1a4a011c0ed002a02e42a88005002a20cc6e1867f090619fc2ba854d004603ec13740b9802a154400280ed01be00544198d5f18ae37846558dc31bba408c6c5841f017103b600a855101be1494055957528ae18ba070c0051891037e002801501be03842aa80050c420f5c0c28195063a20cc0bf8de481c3001446b808f0c420b5c12740df800a312400ac0e1047219ac31f8b0f102256b400a951b095a508c4ae81011e7a06ec1cb872b08be037c24140e1907a038206fc62507ae0dc40fe843301be06ec81781a8802b18941eb801503f90386ad694a881bf1a2409e862501e60f5c1b881fd02c6065402081d880fb01f4032402f801e052430a802f000a366400781490c2a00bc007814900fe03762198154816f00149fc4091800a53c203fc0052241014639d8f0c807300e40028f92807300145ba8b49068a2d6a017c6850efd00b60028fe8801f003c01c802d08fe4c12016c039031e003c21580512b3a45cc9738637005a12a496c9401005d00b60028051007256c4048959d22e64cccaf8807f0856003c06f818f08fe518405b94010059024600280392b622e1203fc42b071e49f2028c005007256c403f959d273e037402880b680ff001401c95b1001e2dd4002883d171a066c09b4039801e56940708ecb007201fc4198d5080ff34ec01cc00f2b4a03847658625001e171c03f80390122026e1b3843301862224a1482e0812301fc01c80e10c4a003c20f836705160eba01cc0e100fe003c1f5803880ff0384765866f0136054403f92c901da20cc41e80ff1afa024416f8cf680ff042c070809b001e171c219807e81471a24116407f8c4a124c058818d0302084c03f81e501463b7203fc07f0102116207fc83d1721026e0708625083e003c04d841f051602c430d812e813700e441583e701ba007404d40e1800a) (ReplayFast.packedGroup 6 0x8fc1a981fc8137026c05380a3014a0d0c3128433042a014c15c409b813612a40e280a32a760d0c05283510c4a10cc147911081b302143ee81bc8137265c313872501c610cc04d85d92221026e21986270232026c1f480d904b5026e0718129059a1c944cb862701350abe4178c7c85470e1c23582e083e3415490f81f123350a56341832e84ff19bc00795470291035606a880c84db11d42398c0c82d7064c419819e8127508c080895d217e05ac049423981fa09fa101c6850d4e4f9c281928483ff422c86285cb219106ae3ff8ad50172181204cc63b01310566231815881ef12dc07b4165a50e0aba0b1c16302c9069e2459458828f0b0c1f0410f85963b2c087412f886604ba022c1470089001e1b98006805f04a4017416b8bca05aa0a8c4910b7105362478310827b11d4169410988c6157a06ec481052900c64cb814c804b1984018401f963e4fb2000c0012b7e0e9c307826d0fd6545440293eb0c0900060ff88bf040a04f406e87eb00020c0c04f826d0d160094add953f067e048c162844102a2007c0d39343268a042486f401f84064af486886750266007c0c5817b035505460c6805102a1080e0d2808921a104f6adf813c82d30a8c0b4413d81ba04f20ffc535040904f69a6813d117e0634181820308d2081445f826d0316083c29a81ab0cc205ec2d38242827b02b409e830304da08149a686590266010c0b9c27700b904f61ed8061117e09b405680dd047205cc09c81ff04ee4d3409e423981ba02b42348313040a22fc002826d0a6a02d40218387068a08e40d587c902f6157a189d34d00b909b62148e0f04da1fac4038205004a1412136c7eb0c1e09b2181c3db00c1081618180de83b7132c61c408182c60204102842f0502585c2f988ba8103188c18980810a2614542b585668103058c27c8081101a10c420c84250502076c23881a48627203c2188419084a098c140c43d0682562c0ef4263834a176c3358584848f11ec48b81e7029208dc185824704c608dc21d8c2f0a15098e21e847b020a3b8444b88db10aa0c4c14085d5122e098c22e4313922e108a123c43d079a077c2488149061606c4a91816f0626091c2ae86a70bea437c1ee812307fa529a123c4910d0206c49b180c1087a11ec11b8b8921be091c1a184c1093a048a189c82f02923db444b88550616175446d8281113221dc21e83cd03be0c2c0d8843d06261a9c30c8dc90b2a509a189cc2f26c603042ae8b871a9e1364a96430b82664fa42b88be9105e119213fc75500c6428c127c251049d08460c38211026504de0c0834f026d03de07b8cda8483090413f422da1aa07b487241f5842a078c0994187830e0c2c0fa420d841a08b20c3c1870ca207b40f89040861b08740d88da6861707ac0f981ef20850aae185879b05550c2e8e48783238d0c2631381bf05710c0e41e80610efa029ca89809e8603128c782417782ee05e465d42fb88a60e5418a42ed8746070446481d282d305441ff816880cb02040324117aa26045c85f951b05a1038e20d80e284ef0e1c245840508c609da173cd49251d0b6661780a685973b2c587866f0d0e204425688bf05d622d42a2413b883a04ea13fcb230aae3092120c69d16bd018e03185c5166d08b613f8132835307c48a6415d82a6064c0be80fe829741bc83485cb20e5026632186a2811308b40a5816902fa06a2028c01f00a255e403f405183aa1014231801f025220cc028865502920224034405183aa007c257807f2b76066c43086790596057200fc0990086007c245812908c6101417282d90caa23bc0a492d300a209049a681af00b90b961a580ac85c71d6c2f042e1857a0d24a7642df845626041d54285879a1df4186828b2142424c37e82850ef2253c2cc945b2122385484c42d788d211cc08a42d180fe0182166c099013d01e6a118079217d03ee166815508ce03ea166c46308da042a162c01f011d0b060c481550216408c0cf41d58132010a0aec1bd069e04f2089c57b015e147c0ae87b10f66045c089854909ed03ae075845e83834b540e0403b88520dfc80f8ea703aa446c01d919a84bb1a0c0da87d929c609742fa87ee857f4504116c22d00850aee248821b11ca0aec1ef42af81320c040aa42a5854a04ca155c78b23a90a260d881b318ed073614481cd1ae10aa60d285a52a310a960d281e284ab12a42408411062e023207bc2cf04aa03da00bc4cd002e451c0f9917c84f3353c0bb82788547100c20281c8853f0a7c076849701090a7e2468489006d0a766c780cd18650a6e0488114853309f46db4297a4a241740f891a6851b469c92881f3244905962b38165071a3dfa144c1cd035e3232141c1fb234109fe304827f03d207dc8d0427fa0b207b4822427d9b721d7468a427b841203b424a8188844f119c11342799a9e05ec6294277862208e2139c49d0a1509be41e951300c109b6214880c84b3189440741cb8d022fc440a8895010e21e43258214827f17e409f410f8ae60a6205dcc0d02ee02ec05993eb18c6072c087866b2afa33dc24c86832a2a33bc0d89458821f303405980bb27d6318c0e581770732079c0d28ce922ba08ac2fc8887111633bc96988d104b2043c6624259961e1fcc67b95ed035a517430484390a0655c20e5c5f50c1e18641368cee821f0e1c20084dc817702cc05d85f52a9a)) (q (ReplayFast.packedGroup 6 0x19e033954b0002048400a406780ea00840748e37015618dc0ab808f0e5a209403387e30fd20232047d4f90a9901d6a9f83750c6e38dc03e400780ea0b540478075013e0b34017807d0d1e12b44088997014225742f78ffd000e024203ac1010ece045c010868f014254fc03a8112811f081c047843d0d1e087c40886770125010604f86230082042c23b80d90256159c9c081632b3e4e8a095c3c7009607d206cc04101b2159ca4b40d980821f541e34041813e515c020866b2afa080454f9583032e1ddc285813302560364146412b813e5454a2b41158b564b0a085c09f046e2e2404f95b1026611dc08583412a72091c5b4410b813e548c0ce8237087a11dc64983412a7254b4212814916660df425f82730bfd03fe39a8b868037006c6a481dc81f7423486581f3218503be30c880e80b301642b440af804202bc15c40eba31607a48e840df8d66057a010c021041d03761258c0d0e72094a059c177181901f6095807d2af2081203ec81d01064c4c07080b300c200143348205269a01f416e888b124a1b7c06e819127e21fb416d87630276324a06ed45504e101f6002818b02b608bc03e8160816733b4102407d883a18e2034cacf02fe01f40cc403182d200c40c24057826602d406e934917d604cc06e80b500ae15c41858be5173601a45d880b32a262c4a059c1330cd211d45d3837d2b96221c44892d3130657b40598419037101a60998057174e0df42b887af0eb610ec0348bc881bb2fa4417808281b3077c7a3849f2a261a247ac40cf8cda164a05dd2af0f1e4ac2059c523174d020e0418bea8123087c24180ea8107020c05a408f895a09bc10780df01420ba42ba86b702d9020e192813280e7133cae5406988f254f202cc44128a100fe16680430006076401f805900bb014c0994059813e059443c88f1059a03ec0668061080a089c17f8489091a023c056899700d100fe04f8061005a04cc0ea834b069e0d0c3be805101760b44183863503c9000e2bd8577059a15ec2bb856d185e000c030803f00a702c4a0986270866203410984f909e900fe03f8001013e04cc028803f2626023a01fc149026600fc06381df23320d9c029403f92ba1f6402e8287008500e638f81d712762552018c169037a10040aa400d82460b1487d40038af615dc04f856d0686016400180310f56003490287430e921074039880d0a1a3a9c15c82910a920bbc17e82f9094a048c7a4400d8aee02cc01880030ada15ec2bb809f068600fc006813700720b3406782f72b924034142403f813e00fc01a8038807f0d1c1a180ad082a0a2c18040318aee15ec04f803f069602b42bb803f0af6027c1a78083000615b40168133068601643d580310122014408081388063027c24082c30062014405b84a91356095206ac833037500fe041803f08f610f42bb857b059a15b404f802d0266023c02788d30159020e2bb8c2f0af6027c016856d013e0b34620813305a20b5400080c70106014403040838312062c0c6818f04120bb2029c09f02460b1486f404f80ba010c11e838708de0532006c3432a19000e4c6857b0aee15b4001800c808f01440f2403f8aee0182001c09f0106027c030834f000602ca006c577001a017201bc34b006d00362bd8577013e020c2bd85770ada027c0168133001a0184015c051011d00363b587650ed2011c2bd85770ada035404f802d0266010c1c384010f421d6c1a184a9007e05240d98987009e02140068665090e152c161811505da03fc07784810056112201fc4a9005a04cc1a1868d039e4b6405494f9056609a430981370c161cf414d402b807e037417d802a808f15ec2bb856d01aa010c3d080d90ed6011c085404d8a1a57fa023c4a90ed61d941c3809f005a04cc200875b0686013408a800d130e052434681cf25b2011c02993c4801b02141a7800c822b0e1c04f802d026610041a183050ee609841348481039e31040a4929b130e03fa026c4a90eb6027c01681330686013417381cf046608c40a48147130e02141a7800d0a960374278802a821705bc1c3809f005a04cc200846f0686045408582e709023f2413083a9119a4b4c03492ab027b02dc0c44115880204f40c48085022a086c0a8413d869e04e412e800c82170e1c200846f060a019c3b9826109020ea462088cd25360aec0c740d98106027a06ac5770af60b3204dc09b226d030e06180d50b9a173c89940d5918a43a2061d135227e172c87a40bf98660a7423a814110d5026e89885cb21d500b6ad0802d01070b94030402d805a01841aa834f01be035441980bf001900b609482cd005e00b40418149013606240858155037a1a0477083870922225444d8879131205940c0820501aa04f406c8085022a207c3a582e2813704a40418149005a0b3404d835501be035441980c281ab04a41668110818702dc0a981bb08664d646094083813600040308355069e037c0e28091018610cc3e887cd01aa020a0e2c129059a00bc071c8330045029e0078148814b0b040de409b8c4a04a416680430252189430a8149001e18842fa80bd026a0382016c0b1086600b404d83430c4a0f9410940a398720d3460b402d81360294051954b005902961a19541013604a401c8433014a4c4c1bb80a0814b02941a58060814b026c0768037906600da016c02d01be0d3407640a381be) (q (ReplayFast.packedGroup 6 0x191431e86a3005f188c002402b86820012014d19923461e4c8d24025a312473c0f692b680433abc0024007a66a144a002c20500d601fc010841d000e027c00186390009008603584af0056001c04f800300420b44002800100e200f40738025005e00a401f880101bd00fe003809f004201ac25782d1000600f40388435000900be003809f0042000c03584af05a200f400280710fc610d2012c0250fc6201a015c007013e000c2de4007800e30bc102400780c2001c015820502520b5403f402b800e02d4030802b0409001e017812901c2081400381c7007d00de4b58124806b06cc15782488063562c0948037029200c401a830b26c6030411b837d068600b421e81df06c6015401d8623085e1ddc10e828c807704144768bf0806f0d040184035806204a413f403186fa0812016c2d9025200b413f830a805b0d049f4958b03ce10f40ef8129046e021c23d8003005a188c260877f093a25c40918297061a437c0989198805b562c043847b122e079c1a180030aba10f40ef9363018208dc2da86230efe0a5c33c821d061a03d410b882f0845009e04381f103de0a0a011c8ed132500361118221004d002e04f800b2a620034069400f88321f54077400b80162da4007800d170e027c5878023105e2d9c0be8b8a804700c404f800d2226008c3e28b0f170e2dec417802c8063003c0068225034a131c04f8b0f170e2deca9c847901fa2d0c3aa9081105e12da007c201013e13440068b8700162dac599800f026637d4443882f125a2dbc2df80010fb22e0c2f5868125e1003ead5882f16dd0036005958308322da2005cc2f00162dec006800f170e00d402e81e7006100d604f951d0c821864335842500822c22018c0d7013e186433583cd0cce089424881af105e2d9ca2a81c103a62e0c3e287d925ae098c024400b80162e02007c00b013e11c45c0400b80ba003c2688c2f170e08940bc8b7b0cce002c39a824316c1003e007842508ee0034a969583097e12741b78b430eaa1ddc285925c805b17b45a6400f80a6003a011c43104b2027a007c00d0266003c3e48b7b0cce0702007cb31052a2d9a006c22516f6097c006800f00462cc432f92e31659008e2c880011706027c2df80230266016c0d282d50bf200b42618a6110022d0c3aa918c805b1ccc28e4023a67255042188dc106fa181404a400f801a097c04f93390eb6128410c800f16c6324c7168103004604ccaa095531b820df423c8b57170e0a8c5a34023801a027c0078c930d0e0f3499c8e2d09424eb4a7e800103ce3d1c31186a7002b39849dc400faa62027a006c0011706124412f8b7b0cce0034099945512de225443c8dfb25c62d02006c25f044a002c00684910942027c343821916f6550421895532b06547423c8b8716c62d1c5a1838701a2161c02a400d80022e0c248825f09422dec11781332aa611e45a2865f16c1001e166804300c202f4003800f001a20cc0a7817b0f92008c04f8035083a0a7c01b801502b20e1449592ed05b60522011c00700c20354003800f00c2008c05e846f0cc220cc1b3808302f6090c39780030f65008e06a820b013e0e1c00ac0371066064c04187c902f60422007c061001e0b3404f802f000e038a007c2cd000e05ac007815310660552007c09f005e0384115888b124a05f433187c9087e05242c185a309ae000c78f400d859a027c003800d0292003c09e800700c201444198023087e2faa007c061013e00bc016400d801a003c00a802d800e02dc04f800700a20eb200ac00702aa067c0c48085030a294444a892305b500360308007001a20cc0a9400d800e0034070809f106601ec0ae819300a21a045f581a7026a107c0d685f504b5003600380e30059001e00380150002052401d800d014e027c03e802d059a0384088827b006208d434081b704ea5162018c1c9034206340e88321045500b616680a4801b00341a1803b000200540a48007059a02d40188155033e06240bd86610f920d9c6ff849501d9003601d8015000e0034001809f016a18d409182c500c243ec1a58046801b000c00a809f000e00b431a800c807712841be92cf095e20743be946508f6550404481a50072457a018c007002a0b340008149013e02d40288c93031619843e4881902f6056449540158006001601087b3002a33b40024015802a0014010823b004b18d43d8803d073e17c200ac429000b0004002802100d10016018801504d60b5c0008007004a129c05a87ed2af24fc43ad8061017a0014330803b027206440c581e5068a17e4202817b05b61f2415e89210c621074191403b808604fc1384025816a005413580310002001c314827b004a2bac0c4819f02aa06f41648892804b010c01d8173027206440c682bd192617e4012403b81e6065409f81e4802b000400380152a2e02240d2842f00750056000800700fa005406381df011a02d201dc381018e077c12691488063019c03a92e300760ff40188267015d00ee04780070002066c03380b525c602b403a827b018e024401d804f00c100ee05a819b018e06440c6803b03160b6c4418292809f252c07084690592091496988ef096a025c0274091a5c6019c05a819b0002001c03a80c71926067c0ca81a104ee00ec0b0408f80ea019c04780e90a3d023e00085f5000e066c05a81df018e060c046c1a5057d) (ReplayFast.packedGroup 6 0x24c0348097004e000c0718031005e00540c3809d101a4cdc049880f009601a4257881d0292003c3aa8025005600e2012c02503fe14bc12b402b8006038c00a8031005e024c04b878f020e155c00540158006038c017880d101e024c0188005012e01cc04081a5294205c403a83bf153e4f0499d82b500aa0dbc05488bb02ce047400180e3010201d4017809300d2025c01d8149266e00ac00a800e8057000c0718075005e025c00586b1020a0a24015401581c61d540a580150aae03fc878403b8006038c017809300d203cc000804d01da007c8384023808e008c86b81eb225100d6001802f012500c6001802f00e6018a002c02f0f6e000c0178093006201a400240318006038c017809720c603f2002d0630009008e02390ec800b000c0718023000a015c046802f012e00c40b781490eaa007c07d80e901b603741278a51112a21e4114800e8063000c011800500ae02340178097004d00b601883b504f207fc3c1802c806341f483b81f320fd00b6866908f0b96431a013c0e302921d5400f8107049e06c4844907703f2421a00fc0e3003d008e00180e300ae126c046802f012e01cc10f807100fe02b42688099097e01a401e82a5015e11e402280b3003f03dc0648557105e36da002c057005e00140f180e3000600bc049806900e6046c002808d010e418c98c801f101e0fbc01383430006038c017809700e6046c02b80e30eaa1ddc00780ed021203d4285821d01b6155c011401f86c60a2c02c4005800601cc58f802f012e007c0029374804f418c2068888803701ac001c0e300ba052403480e300062e1c417802c8007038c033805b00ba029402b80490086013c26183430062006c01a802700060dbc02a82390aae00ea01ac05b00ba029402b80810181006e07180a500ce013c26180310086016c02e805700e6012401a81df0102006ca9c8201000611e42ab80b2806b038c0528067098600c41a1805b0aba017402b8073009219e49f78027034a11dc10080352b2217e4242849d192602ac0a2404f885e029201ac049014a01cc02e81df00b6015c02780352341029e0348dd6805b0174052804f005a3742052c04f010b02140534053814a014a060c641018e14240f140b98b5213b2044c0eb209d01fe01780c080f7038c091407980d61f5a031c093026501860348d9a80af01cc02b4047845a07e40f990ce802b06c40d985eb18b2032c5fe400f80ce000e00780031b6e20f46c6400f801e000c6db882f1b71003e0398133005e003c0018db7008e2dec2ae80610112023400087d9029200541e581cd00c61a04971842f00f2517c7288055020a070c87281fb21d901e6136800102921a0404680790cd2039403d88650a5634040628d6e80f703f43aa824110d2423203ccc2d036a3092031c0730266023400081cd01120f2c6db92e300571d5407e825100c6423200ac001011a0184039807500e201e47a38014801f00bc001802b0042003a015c07b0006011c06781331b6e2dec04b80311f0611ec05c958b005613040e6849d00fe03b413e812321e5035e0d9904481a710741cd8d7a806f1b6401b40b78092193a053c06901cd0216034882f01ad01ce01780b1086201ca041c0d3189501ce10a8081042500b60538dcb00d2375c01780ad00d6010464d86790aba011c5c48073189a11ec01680310386130424e8d2280e700bc0208047171215740538dcb00d619e432080ad193601440348dd70cd201cc6be81b709223b84a2c889502de21e44bc8085148a572c3e28d5119c60704259952501061e546918431039501ce334802f0082011c5c495392a1a11e4671807300a9029e0348dd7014e313405b8d7d2a72080423c8d5119c61cdc16f40b7814e313401780691bae02dc64d84d10182354429c8db8816f029c626802f0082011c5c4855d20463b846a88895084a11dcac8952d10f212741a18df51a46072c04140a7805e010402385c7014e01ec05b80b92b163d1414488fa821b010c2848567042102ce3aa8107016641e2007c00f1b6d038e01780e281d703ac0fb81a882170b1c30f803921dd042686d912d03f244f207ad13b225607e486c40f38aba019a004c279107a0022077c2491b0a06bc65240b384f21cdc05940e9970e1cd45bd40ab81d2041407786a9015620cc21340ef81d202ac2138c2f105e1ac2076c6b1105e109a074c45d192500d60d8803481cf367441e8dd681c7011c02040e181c21e6c3c192b281c34ae43c592ae81bf53e419a808d0eed036615995690571035e4198d9a81a7034c62640d5807e0102005c00b1649034e3ae8c1a8193032407b400f907a20bc6c94005801e0012068c2030009033e13f8004818f043400240c1819e001205ec10f00090206040800481730a0400240b78616001205ac1ab0009026604c8004815f0aa400240ad88e20012055d531000902960a1800480db01b400240a18172001204fc2eb0009025e3bf8004812b2b54002409384ca0012048d4e90009023eada8004811b2c3c00240898b7e0012042c537000901fe4b8800480fb3b74002407b8f02001203ad4fd000901c6716800480d754740024069a7d60012033d3e90009018699c800480bb1a14002405b8d360012028c66b0009013e343800480931a2400240478af20012021c56b000901063538004807f1864002403d800a)))) (q (q (ReplayFast.packedGroup 5 0x42e38013014203c40328127011a00d4002802f282604cc03080988023004c00085c701424cdc03b8011003a01942db8035014e01b402f94130125017e3ff805e814f0284009870f0002171c093800500ea028e03080130002171c050933700ee03c403285b7024e0234079802f226e43b489c9125207244ec27d878f225e02fc74840a18026019400085c7024e023401a8005005e047c050807b0266018404590ec80cb00042e3806509f20252049c02f003600840d1820c80331e6c1ab40138026024c0298035013e01b40468005005e00042e3801b00fa02dc08c81e100323dec004915c8127024c053809300f200bc0518512814f02c403c4093811a00d40028093014e022c09940a7805e028c05885128147004c03686ed2825024e01791a0811700042e3861f107a02fa009c01b0025020e05a80a2802700d4017808b0a26024c08084ad015e13b400980828117022c04940998002171c8769139227a1e0c05f409380f6001401780612209022e05880a480c3026441e808a800303040498001014e001403040a79066029a060c00501260004a5b40b580aa02d203cc001011a077a001c00300f101a603480d28093042c02440bf80d203ba004c069001101160228048814701a40518048817301a4ab640b580d2076c02440b380d202d2057c0691fc902b60348f3c815701a430240a581c63f8204cc2c70091025e03484570091024e0718148811701a410b80488107038c0018f58810301a4720407f8006577203ac069287501ce045804880e3038c07c406b80d23422031c0691ad101760348da280b701a4644405980d2353a02bc06901c60e0a02ac3550091013e1a58048809b0d34024404b800602e2024c04900d2038c41e8b868093038c0028b70808b02fc6c7400980120eea003c02f000d010e01784f2807f00bc0df403d805e031201dc507021900c601f830e805b01a406f402b80d23722013c0691af500963dd8114804700bc402401f805e203200bc02f101d00560588308800b10bc001806b0009002e0018051004639a42d595dc800b589c017880d001601a40398005020601c41e580e301d9001600180e3005e203400593bf002a203c04980690062001404b807309f211640258017093e13442618ffd1fc20dbc00f80b2802f038c27c802f0796139c0ba87770212142c0418299019a41bc833907520da5014839400b805e002c018801501a2061a005c0e3000600bc04980970016552407e400b8006038c018802f002a061c04e880d266e01d4a14809300d2001404b802525c6212c1b7929d0246005c27e802d004604b4005402580060054018802f00ea) (q (ReplayFast.packedGroup 4 0x8c3ec8001182612c404b8665013e0bb4041401f80d6013c031401d811a00040d980268027000402a804d002606cc67f400d806a000ca09813300461fa400b80110002171c03480130b96002c093800c802700a403a82aa801b038403a80ba801700d4099808d000a022a001c0530006001e05280788007508c0018011011a00d4002802f0002171c03d80610026001c03387ff086610a40598091018604cc028844f09f61c2c045843521ea43bc87390e300fe1c14a4e8025219d001e002806100f6000c008808d102200d4017801f104202043958007016202740548133001a011c0458033001602aa003c003003e020439588210fd201ec0028061002600d405c800f011a204400085c7056e0ad402b82f305e2099c05580d50076001c00e804308be38943688e7a80270234079802f0002171c2db911b0186026c28987ff0075000e04680f3000a00bc00085c7012a04043ff807b00c2000c2db9321013600ec2894003800a0404030807b012a1ffc3f4808d103a00d401780010b8e000c058809d0266010499a808b007643bc87390e921c643cc872806f0f060124201941a8007001404a87ff0fc6017c15b82b500ae099c0014011800a00042e38013024e16dc050933700ee004404780930ffe0adc15a805705ea028a049c011011e) (ReplayFast.packedGroup 3 0x6949f7800300fa01e2001c0032826001c006400f8df61bf48bb400d8006005c0088035000a00bc0009413085204cc006805705420a9c15682cf001e06cc06b81f700e6007c00980bd00f6018487790e1003a438a00fc0890bce450c00ec6fd006d004e00d81a4801f003c002808d107a3582007c08d004e000c00b842900b2003415683430002004401a9413026617e401187d907fa204440e8005005e171c0d98d89050e016c01c805d043e040409380ad011200c405787290096144a006c001002200d40019413026617e400b842900461fa40468005001a004c02c801d003e003c00d805c801f00d40018005001e))) (q (ReplayFast.packedGroup 2 0x19403c8f4703c201c40048003011e01f48a8915522be41e4016800f0031002e0038433000a10a40d2800d001600248a0400d8006001c0008011006a10cc09985f9000a10a40d2808f01e6213c08180d9010e0024022915500aa00aa003c003011e1db4036808d006a00bc00b803d056200543e994f90266) (q (ReplayFast.packedGroup 1 0x2003c02f0042000c003808f065604bc000c011006a001400081330bf2006c6ca883d0055001e00d8001006a001c2198429011a00142e381a50016) (ReplayFast.packedGroup 0 0x1000a0212000c003000e023c3b6803f0866)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35459 : (runProg 6 (evenMask 217) (s35459,get4 s35459 0) p35459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h16 h39 h62 h64 h80 h84 h100 h103 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u100 (R u84 Z2674 84) 100) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3088 124),Z6614,(R u1 Z3 1)⟩,⟨(R Z588 u16 16),(R (R Z4160 u39 39) u103 103),(R (R Z7420 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1416,Z5064,Z1416,Z1416⟩,⟨(R (R Z2266 u36 36) u60 60),Z5986,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z129 65),Z3432,Z6912,(R u65 Z129 65)⟩,⟨Z954,Z4452,Z7508,Z954⟩,⟨(R u93 Z1534 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),Z6136,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z299,Z3641,(R (R Z7073 u16 16) u80 80),Z299⟩,⟨Z1142,Z4707,Z1142,Z1142⟩,⟨(R u100 Z1849 100),Z5523,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2588 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z486,Z3878,Z7241,Z486⟩,⟨Z1247,(R (R Z4876 u39 39) u103 103),Z1247,Z1247⟩,⟨Z2083,Z5689,Z2083,Z2083⟩,⟨Z2844,Z6460,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3255,(R Z6664 u116 116),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4222 u39 39) u103 103),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1450 84),Z5111,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 Z2284 124),Z6022,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u84 Z179 84),Z3489,(R (R (R Z6940 u16 16) u80 80) u116 116),(R u84 Z179 84)⟩,⟨(R u84 Z1020 84),(R (R Z4521 u39 39) u103 103),(R Z7546 u116 116),(R u84 Z1020 84)⟩,⟨(R u93 Z1583 93),Z5294,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2483 u80 80),Z6178,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z349 u103 103),Z3707,Z7093,(R Z349 u103 103)⟩,⟨Z1169,Z4754,Z1169,Z1169⟩,⟨(R u109 Z1906 109),(R (R Z5562 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z6328 u16 16) u80 80) u116 116),(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z506,Z3994,(R (R Z7300 u16 16) u80 80),Z506⟩,⟨Z1321,Z4920,Z1321,Z1321⟩,⟨Z2159,Z5733,Z2159,Z2159⟩,⟨Z2869,Z6496,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3284 64),Z6753,(R u1 Z44 1)⟩,⟨(R Z745 u16 16),Z4336,(R (R Z7459 u16 16) u80 80),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),Z5160,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6062,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z247,Z3540,Z6971,Z247⟩,⟨(R u29 Z1057 29),Z4551,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5439,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),Z6216,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3756,(R (R Z7173 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1200,Z4800,Z1200,Z1200⟩,⟨Z1962,Z5603,Z1962,Z1962⟩,⟨Z2763,Z6374,Z2763,Z2763⟩⟩,⟨⟨Z543,Z4047,Z7323,Z543⟩,⟨Z1354,(R (R Z4983 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2186,Z5807,Z2186,Z2186⟩,⟨(R u113 Z2934 113),Z6536,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,(R (R Z6791 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z883,(R (R Z4392 u39 39) u103 103),(R (R Z7481 u16 16) u80 80),Z883⟩,⟨Z1500,Z5217,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6094,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z283,Z3582,Z7054,Z283⟩,⟨Z1116,(R (R Z4634 u39 39) u103 103),Z1116,Z1116⟩,⟨(R u100 Z1749 100),(R (R Z5484 u39 39) u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2530 49),Z6258,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3816,(R (R Z7197 u16 16) u80 80),Z406⟩,⟨Z1231,(R (R Z4830 u39 39) u103 103),Z1231,Z1231⟩,⟨Z2045,(R (R Z5655 u39 39) u103 103),Z2045,Z2045⟩,⟨(R Z2810 u39 39),Z6422,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z562,Z4106,(R (R Z7403 u16 16) u80 80),Z562⟩,⟨Z1383,Z5025,Z1383,Z1383⟩,⟨Z2225,Z5856,Z2225,Z2225⟩,⟨(R Z3023 u60 60),Z6574,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u124 Z3101 124) u128 128),(R Z6632 u116 116),(R u1 Z9 1)⟩,⟨Z595,Z4186,(R (R Z7425 u16 16) u80 80),Z595⟩,⟨(R (R Z1438 u20 20) u60 60),Z5089,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u100 Z2270 100),Z5994,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨Z146,Z3452,Z6925,Z146⟩,⟨(R Z960 u20 20),Z4470,Z7513,(R Z960 u20 20)⟩,⟨(R u29 Z1555 29),Z5264,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z6144,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3647,(R (R Z7077 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1146,Z4734,Z1146,Z1146⟩,⟨(R u100 Z1857 100),Z5528,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2612 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z492,Z3885,(R Z7251 u116 116),Z492⟩,⟨(R u29 Z1266 29),(R (R Z4882 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2116 109),Z5698,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2848 64),Z6468,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3260 u128 128),Z6678,(R u65 Z31 65)⟩,⟨(R Z693 u16 16),Z4230,(R (R Z7442 u16 16) u80 80),(R Z693 u16 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5122,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2297 45),Z6034,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3498,(R (R Z6944 u16 16) u80 80),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1027 84),Z4525,(R Z7554 u116 116),(R u84 Z1027 84)⟩,⟨(R u93 Z1593 93),Z5303,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6188,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z353,Z3713,Z7121,Z353⟩,⟨Z1180,Z4764,Z1180,Z1180⟩,⟨Z1936,Z5571,Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z510,Z4008,(R (R Z7304 u16 16) u80 80),Z510⟩,⟨Z1328,Z4932,Z1328,Z1328⟩,⟨Z2171,Z5739,Z2171,Z2171⟩,⟨(R (R Z2887 u116 116) u128 128),Z6506,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,Z6768,(R u65 Z64 65)⟩,⟨Z768,Z4350,(R (R Z7465 u16 16) u80 80),Z768⟩,⟨(R u93 Z1488 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6070,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z259,Z3547,(R Z7016 u116 116),Z259⟩,⟨(R u93 Z1082 93),Z4594,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5457,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z382,Z3763,Z7177,Z382⟩,⟨Z1205,Z4808,Z1205,Z1205⟩,⟨Z1967,Z5620,Z1967,Z1967⟩,⟨Z2773,Z6390,Z2773,Z2773⟩⟩,⟨⟨Z547,Z4066,Z7339,Z547⟩,⟨Z1358,(R (R Z4994 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2197,(R (R Z5819 u39 39) u103 103),Z2197,Z2197⟩,⟨(R u62 Z2965 62),(R Z6546 u116 116),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,Z6885,(R u1 Z101 1)⟩,⟨(R u84 Z921 84),Z4418,Z7490,(R u84 Z921 84)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5230,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6106,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z287,Z3594,Z7059,Z287⟩,⟨Z1120,(R (R Z4647 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1755,Z5490,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6268,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3840,Z7202,(R u65 Z446 65)⟩,⟨Z1235,(R (R Z4841 u39 39) u103 103),Z1235,Z1235⟩,⟨(R (R Z2055 u36 36) u39 39),Z5659,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2820,Z6430,Z2820,Z2820⟩⟩,⟨⟨Z567,Z4130,(R (R Z7407 u16 16) u80 80),Z567⟩,⟨Z1395,(R (R Z5032 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2235,Z5956,Z2235,Z2235⟩,⟨(R u124 Z3030 124),Z6582,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3147 93) 109),Z6642,(R u65 Z19 65)⟩,⟨Z615,Z4198,(R (R Z7429 u16 16) u80 80),Z615⟩,⟨Z1442,Z5098,Z1442,Z1442⟩,⟨Z2275,Z6004,Z2275,Z2275⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3458,(R (R Z6932 u16 16) u80 80),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z971 84),Z4491,Z7520,(R u84 Z971 84)⟩,⟨(R u29 Z1565 29),Z5281,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6156,Z2435,Z2435⟩⟩,⟨⟨Z329,Z3672,Z7082,Z329⟩,⟨Z1151,Z4742,Z1151,Z1151⟩,⟨(R (R u100 Z1867 100) u116 116),Z5537,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u113 Z2616 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z498,Z3975,Z7284,Z498⟩,⟨(R u93 Z1292 93),Z4900,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨Z2852,Z6476,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u62 Z3267 62) 64),Z6696,(R u1 Z36 1)⟩,⟨Z714,Z4238,(R (R Z7448 u16 16) u80 80),Z714⟩,⟨(R u124 Z1458 124),(R (R Z5140 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2308 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3505,Z6949,(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1037 84) u116 116),Z4531,Z7655,(R (R u84 Z1037 84) u116 116)⟩,⟨(R u64 Z1615 64),(R (R Z5423 u39 39) u103 103),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u49 Z2505 49),Z6196,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z359,Z3719,Z7137,Z359⟩,⟨Z1190,Z4771,Z1190,Z1190⟩,⟨Z1945,Z5577,Z1945,Z1945⟩,⟨(R u62 Z2742 62),(R (R Z6344 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z519,(R (R Z4020 u39 39) u103 103),Z7309,Z519⟩,⟨Z1341,(R (R Z4958 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2177,Z5749,Z2177,Z2177⟩,⟨(R (R Z2891 u116 116) u128 128),Z6516,(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R (R Z6779 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z774 u80 80),Z4356,(R (R Z7470 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1492 93),Z5173,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R Z6078 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z267,Z3566,(R (R Z7038 u16 16) u80 80),Z267⟩,⟨Z1096,Z4618,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5463,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6242,Z2522,Z2522⟩⟩,⟨⟨Z389,Z3794,(R (R Z7188 u16 16) u80 80),Z389⟩,⟨Z1216,Z4814,Z1216,Z1216⟩,⟨Z1971,(R (R Z5631 u39 39) u103 103),Z1971,Z1971⟩,⟨(R Z2782 u126 126),Z6406,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z554,Z4079,(R Z7377 u116 116),Z554⟩,⟨Z1364,(R (R Z5004 u39 39) u103 103),Z1364,Z1364⟩,⟨Z2210,(R (R Z5827 u39 39) u103 103),Z2210,Z2210⟩,⟨(R u124 Z2986 124),Z6554,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,Z6893,(R u65 Z115 65)⟩,⟨(R u84 Z925 84),Z4427,(R Z7495 u116 116),(R u84 Z925 84)⟩,⟨(R u29 Z1508 29),Z5243,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6114,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z291,Z3615,Z7063,Z291⟩,⟨Z1132,Z4658,Z1132,Z1132⟩,⟨(R (R Z1788 u36 36) u39 39),Z5498,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2558 113),Z6280,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z460,Z3861,Z7210,Z460⟩,⟨(R u84 Z1239 84),(R (R Z4851 u39 39) u103 103),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2070,Z5674,Z2070,Z2070⟩,⟨(R Z2834 u103 103),Z6438,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z574,Z4142,(R (R Z7412 u16 16) u80 80),Z574⟩,⟨Z1407,Z5042,Z1407,Z1407⟩,⟨Z2239,Z5964,Z2239,Z2239⟩,⟨(R u124 Z3034 124),Z6590,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u62 Z3170 62) 64),(R Z6656 u116 116),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4210,(R (R Z7434 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1446 124),Z5106,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2280 124),Z6014,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u84 Z175 84),Z3464,(R (R Z6936 u16 16) u80 80),(R u84 Z175 84)⟩,⟨Z988,Z4511,Z7528,Z988⟩,⟨(R u29 Z1569 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2457 u16 16),Z6170,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z340,Z3679,Z7086,Z340⟩,⟨Z1160,Z4747,Z1160,Z1160⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6321 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z502,Z3982,(R (R Z7295 u16 16) u80 80),Z502⟩,⟨Z1307,Z4912,Z1307,Z1307⟩,⟨Z2153,(R (R Z5727 u39 39) u103 103),Z2153,Z2153⟩,⟨(R u64 Z2857 64),Z6484,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3274 64),Z6741,(R u1 Z40 1)⟩,⟨(R Z720 u80 80),Z4318,(R (R Z7454 u16 16) u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1473 29),Z5144,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6052,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3531,Z6954,(R u65 Z227 65)⟩,⟨(R (R u84 Z1041 84) u116 116),Z4536,(R Z7783 u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1643,Z5434,Z1643,Z1643⟩,⟨(R u113 Z2509 113),Z6206,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z366,Z3733,(R Z7152 u116 116),Z366⟩,⟨Z1196,(R (R Z4776 u39 39) u103 103),Z1196,Z1196⟩,⟨Z1954,Z5594,Z1954,Z1954⟩,⟨Z2750,Z6358,Z2750,Z2750⟩⟩,⟨⟨Z536,Z4031,(R Z7314 u116 116),Z536⟩,⟨Z1349,Z4974,Z1349,Z1349⟩,⟨Z2182,(R (R Z5795 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u113 Z2921 113),Z6524,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z87,Z3337,(R (R Z6786 u16 16) u80 80),Z87⟩,⟨(R u113 (R u65 Z866 65) 113),Z4378,(R (R (R Z7476 u16 16) u80 80) u116 116),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),Z5210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z6086,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z276,Z3574,Z7048,Z276⟩,⟨Z1108,(R (R Z4627 u39 39) u103 103),Z1108,Z1108⟩,⟨(R Z1733 u36 36),Z5477,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2526 49),Z6250,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z402,Z3800,(R (R Z7192 u16 16) u80 80),Z402⟩,⟨(R Z1226 u20 20),Z4820,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1975,Z5638,Z1975,Z1975⟩,⟨(R Z2786 u126 126),Z6414,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z558,Z4095,(R (R Z7399 u16 16) u80 80),Z558⟩,⟨Z1374,Z5008,Z1374,Z1374⟩,⟨Z2215,Z5842,Z2215,Z2215⟩,⟨Z2999,Z6562,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3397,(R (R Z6902 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z929,Z4442,Z7503,Z929⟩,⟨(R u93 Z1528 93),Z5253,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z6128,Z2382,Z2382⟩⟩,⟨⟨Z295,Z3632,(R (R Z7069 u16 16) u80 80),Z295⟩,⟨Z1137,Z4691,Z1137,Z1137⟩,⟨(R Z1817 u103 103),(R (R Z5513 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z472,Z3874,Z7220,Z472⟩,⟨Z1243,Z4858,Z1243,Z1243⟩,⟨(R u100 Z2074 100),(R (R Z5682 u39 39) u103 103),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2838 u103 103),Z6452,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z581,Z4155,(R (R Z7416 u16 16) u80 80),Z581⟩,⟨Z1411,Z5053,Z1411,Z1411⟩,⟨Z2246,Z5974,Z2246,Z2246⟩,⟨Z3044,Z6602,Z3044,Z3044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3094 124),Z6616,(R u1 Z4 1)⟩,⟨(R Z590 u16 16),Z4162,(R (R Z7421 u16 16) u80 80),(R Z590 u16 16)⟩,⟨Z1419,Z5068,Z1419,Z1419⟩,⟨(R (R Z2267 u36 36) u60 60),Z5988,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z130 65),Z3433,(R (R Z6917 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z957 u20 20),Z4454,Z7509,(R Z957 u20 20)⟩,⟨(R Z1552 u126 126),Z5261,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2398 45),Z6138,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z300,Z3642,(R (R Z7074 u16 16) u80 80),Z300⟩,⟨Z1143,Z4718,Z1143,Z1143⟩,⟨(R u100 Z1851 100),(R (R Z5524 u39 39) u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2589 49),(R (R Z6304 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z488,Z3879,Z7243,Z488⟩,⟨Z1251,(R (R Z4877 u39 39) u103 103),Z1251,Z1251⟩,⟨(R u45 Z2084 45),Z5693,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2845 64),Z6462,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3257,(R Z6666 u116 116),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4223 u39 39) u103 103),(R (R Z7439 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,Z5114,Z1451,Z1451⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6024,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩⟩,⟨⟨(R u100 Z180 100),Z3491,(R (R Z6941 u16 16) u80 80),(R u100 Z180 100)⟩,⟨(R u84 Z1021 84),(R (R Z4522 u39 39) u103 103),Z7550,(R u84 Z1021 84)⟩,⟨(R u93 Z1590 93),Z5298,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6182,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z350 u103 103),Z3708,Z7096,(R Z350 u103 103)⟩,⟨Z1170,Z4755,Z1170,Z1170⟩,⟨(R Z1920 u103 103),(R (R Z5565 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z507,Z3998,(R (R (R Z7301 u16 16) u80 80) u116 116),Z507⟩,⟨Z1322,Z4926,Z1322,Z1322⟩,⟨Z2161,Z5734,Z2161,Z2161⟩,⟨Z2870,Z6498,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R Z3289 u60 60) 64),Z6757,(R u1 Z45 1)⟩,⟨(R Z746 u16 16),(R (R Z4338 u39 39) u103 103),(R (R (R Z7462 u16 16) u80 80) u116 116),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),Z5161,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6064,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z250,Z3542,Z6987,Z250⟩,⟨(R u93 Z1070 93),(R (R Z4590 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5449,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),Z6218,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3758,Z7174,(R Z377 u16 16)⟩,⟨Z1201,Z4804,Z1201,Z1201⟩,⟨Z1963,Z5604,Z1963,Z1963⟩,⟨Z2764,(R Z6378 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z544,Z4050,Z7332,Z544⟩,⟨Z1355,Z4986,Z1355,Z1355⟩,⟨Z2187,Z5810,Z2187,Z2187⟩,⟨Z2942,Z6538,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,Z6809,(R u1 Z92 1)⟩,⟨(R Z906 u20 20),Z4402,(R (R Z7484 u16 16) u80 80),(R Z906 u20 20)⟩,⟨(R u29 Z1501 29),Z5218,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6096,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z284,Z3585,Z7055,Z284⟩,⟨Z1117,(R (R Z4635 u39 39) u103 103),Z1117,Z1117⟩,⟨(R u100 Z1750 100),(R (R Z5487 u39 39) u103 103),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2531 49),Z6260,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R (R Z7198 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u84 Z1232 84),Z4831,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2046,Z5656,Z2046,Z2046⟩,⟨Z2815,Z6424,Z2815,Z2815⟩⟩,⟨⟨Z563,Z4118,(R (R Z7404 u16 16) u80 80),Z563⟩,⟨Z1386,Z5028,Z1386,Z1386⟩,⟨Z2230,Z5859,Z2230,Z2230⟩,⟨(R u124 Z3026 124),Z6576,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u124 (R Z3102 u116 116) 124),Z6636,(R u1 Z10 1)⟩,⟨(R Z612 u80 80),Z4188,(R (R Z7426 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5093,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 Z2271 124),Z5996,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z152,Z3454,(R Z6926 u116 116),Z152⟩,⟨(R u84 Z967 84),(R (R Z4483 u39 39) u103 103),Z7515,(R u84 Z967 84)⟩,⟨(R u29 Z1556 29),Z5267,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),(R Z6146 u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3649,(R (R Z7078 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1147,Z4736,Z1147,Z1147⟩,⟨(R u100 Z1859 100),(R (R Z5534 u39 39) u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2613 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,Z3890,(R Z7272 u116 116),Z495⟩,⟨(R u93 Z1281 93),Z4888,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z5701,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2849 64),(R Z6470 u116 116),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3261 u128 128),Z6680,(R u65 Z32 65)⟩,⟨(R Z694 u16 16),Z4231,(R (R Z7444 u16 16) u80 80),(R Z694 u16 16)⟩,⟨(R u124 Z1455 124),Z5123,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2298 45),Z6036,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3500,Z6946,(R u84 Z184 84)⟩,⟨(R u84 Z1029 84),Z4526,(R Z7555 u116 116),(R u84 Z1029 84)⟩,⟨(R u93 Z1594 93),Z5306,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z6190,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z354,Z3715,Z7123,Z354⟩,⟨Z1181,Z4767,Z1181,Z1181⟩,⟨Z1937,Z5572,Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z511,Z4016,(R (R Z7305 u16 16) u80 80),Z511⟩,⟨Z1330,Z4933,Z1330,Z1330⟩,⟨Z2172,Z5742,Z2172,Z2172⟩,⟨(R (R Z2888 u116 116) u128 128),Z6508,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3324,Z6770,(R u65 Z65 65)⟩,⟨(R Z771 u80 80),Z4351,(R (R Z7466 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6072,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z261,Z3550,Z7017,Z261⟩,⟨(R u93 Z1083 93),Z4595,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z383,Z3767,Z7181,Z383⟩,⟨Z1209,Z4809,Z1209,Z1209⟩,⟨Z1968,Z5621,Z1968,Z1968⟩,⟨Z2776,Z6394,Z2776,Z2776⟩⟩,⟨⟨Z548,Z4070,Z7345,Z548⟩,⟨Z1359,Z4997,Z1359,Z1359⟩,⟨Z2198,(R (R Z5822 u39 39) u103 103),Z2198,Z2198⟩,⟨(R Z2970 u60 60),(R Z6548 u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,(R (R Z6886 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u84 Z922 84),Z4422,Z7491,(R u84 Z922 84)⟩,⟨(R u29 Z1505 29),Z5231,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6108,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z288,Z3595,Z7060,Z288⟩,⟨Z1121,(R (R Z4648 u39 39) u103 103),Z1121,Z1121⟩,⟨Z1756,Z5493,Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R Z6270 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3848,Z7203,(R u65 Z447 65)⟩,⟨Z1236,Z4842,Z1236,Z1236⟩,⟨(R u100 Z2067 100),Z5662,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2822,Z6432,Z2822,Z2822⟩⟩,⟨⟨Z568,Z4132,(R (R Z7408 u16 16) u80 80),Z568⟩,⟨Z1396,(R (R Z5035 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2236,Z5958,Z2236,Z2236⟩,⟨(R u124 Z3031 124),Z6584,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3150 93) 109),Z6644,(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4202,(R (R Z7430 u16 16) u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1443 124),Z5101,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z6008 u116 116),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3460,(R (R Z6933 u16 16) u80 80),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z972 84),Z4495,Z7522,(R u84 Z972 84)⟩,⟨(R u29 Z1566 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u64 Z2441 64),Z6158,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z331,Z3674,Z7083,Z331⟩,⟨Z1154,(R (R Z4743 u39 39) u103 103),Z1154,Z1154⟩,⟨(R (R u100 Z1868 100) u116 116),Z5538,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u113 Z2617 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z499,Z3976,Z7290,Z499⟩,⟨(R u93 Z1293 93),Z4906,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z5724,Z2150,Z2150⟩,⟨Z2853,Z6478,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u62 Z3268 62) 64),Z6704,(R u1 Z37 1)⟩,⟨Z715,Z4250,(R (R Z7450 u16 16) u80 80),Z715⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5141,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2310 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,Z6950,(R u1 Z195 1)⟩,⟨(R (R u84 Z1038 84) u116 116),Z4533,Z7656,(R (R u84 Z1038 84) u116 116)⟩,⟨(R u64 Z1624 64),Z5425,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2506 113),Z6198,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z360,Z3722,Z7138,Z360⟩,⟨Z1192,Z4772,Z1192,Z1192⟩,⟨Z1946,Z5580,Z1946,Z1946⟩,⟨(R u62 Z2745 62),Z6350,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z522,Z4022,Z7310,Z522⟩,⟨Z1343,Z4961,Z1343,Z1343⟩,⟨Z2178,(R (R Z5790 u39 39) u103 103),Z2178,Z2178⟩,⟨(R (R Z2892 u116 116) u128 128),Z6518,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,(R (R Z6781 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z776,Z4366,(R (R Z7472 u16 16) u80 80),Z776⟩,⟨(R u93 Z1493 93),Z5174,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R Z6080 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z268,Z3569,Z7039,Z268⟩,⟨Z1098,Z4619,Z1098,Z1098⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5474,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6244,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z392,Z3795,(R (R Z7189 u16 16) u80 80),Z392⟩,⟨Z1217,Z4815,Z1217,Z1217⟩,⟨Z1972,Z5632,Z1972,Z1972⟩,⟨Z2783,Z6408,Z2783,Z2783⟩⟩,⟨⟨Z555,Z4086,(R Z7383 u116 116),Z555⟩,⟨Z1368,Z5005,Z1368,Z1368⟩,⟨Z2211,(R (R Z5828 u39 39) u103 103),Z2211,Z2211⟩,⟨(R u124 Z2987 124),Z6556,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,Z6894,(R u65 Z116 65)⟩,⟨Z926,Z4434,Z7496,Z926⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5247,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2362 109),Z6118,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z292,Z3616,Z7064,Z292⟩,⟨Z1133,Z4670,Z1133,Z1133⟩,⟨(R Z1789 u36 36),Z5499,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2574 u116 116),Z6282,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z463,Z3866,Z7213,Z463⟩,⟨(R u84 Z1240 84),Z4852,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2071,Z5675,Z2071,Z2071⟩,⟨Z2835,Z6440,Z2835,Z2835⟩⟩,⟨⟨Z575,Z4146,(R (R Z7413 u16 16) u80 80),Z575⟩,⟨Z1408,Z5046,Z1408,Z1408⟩,⟨Z2240,Z5968,Z2240,Z2240⟩,⟨(R u124 Z3035 124),Z6592,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u62 (R Z3183 u61 61) 62),(R Z6658 u116 116),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4211,(R (R Z7435 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1447 84),(R (R Z5107 u39 39) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2281,Z6016,Z2281,Z2281⟩⟩,⟨⟨(R u100 Z176 100),Z3465,(R (R Z6937 u16 16) u80 80),(R u100 Z176 100)⟩,⟨(R u84 Z1016 84),Z4518,Z7529,(R u84 Z1016 84)⟩,⟨(R u93 Z1580 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2466,Z6172,Z2466,Z2466⟩⟩,⟨⟨Z343,Z3689,Z7088,Z343⟩,⟨Z1161,Z4750,Z1161,Z1161⟩,⟨(R u45 Z1879 45),(R (R Z5559 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2651 u20 20) u36 36),(R (R Z6322 u16 16) u80 80),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z503,Z3990,(R (R Z7296 u16 16) u80 80),Z503⟩,⟨Z1309,(R (R Z4913 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2156,(R (R Z5728 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u64 Z2858 64),Z6486,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 (R u62 Z3278 62) 64),Z6748,(R u1 Z41 1)⟩,⟨(R Z721 u80 80),Z4326,(R (R (R Z7455 u16 16) u80 80) u116 116),(R Z721 u80 80)⟩,⟨(R u29 Z1474 29),Z5147,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6054,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3533,Z6955,(R u65 Z232 65)⟩,⟨Z1042,Z4538,Z1042,Z1042⟩,⟨(R Z1653 u80 80),Z5436,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),Z6208,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z369,Z3735,Z7153,Z369⟩,⟨Z1197,Z4779,Z1197,Z1197⟩,⟨Z1956,(R (R Z5600 u39 39) u103 103),Z1956,Z1956⟩,⟨(R u62 Z2752 62),Z6362,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z539,Z4034,Z7315,Z539⟩,⟨Z1350,Z4975,Z1350,Z1350⟩,⟨Z2183,Z5797,Z2183,Z2183⟩,⟨(R u113 Z2927 113),Z6526,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z88,Z3339,(R (R Z6788 u16 16) u80 80),Z88⟩,⟨(R u113 (R u65 Z872 65) 113),Z4386,(R (R (R Z7477 u16 16) u80 80) u116 116),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),Z5211,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6088,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z277,Z3575,Z7049,Z277⟩,⟨Z1111,(R (R Z4630 u39 39) u103 103),Z1111,Z1111⟩,⟨(R Z1734 u36 36),Z5480,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2527 49),Z6252,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3808,(R (R Z7194 u16 16) u80 80),(R Z403 u80 80)⟩,⟨(R u84 Z1228 84),Z4821,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1976,Z5642,Z1976,Z1976⟩,⟨Z2787,Z6416,Z2787,Z2787⟩⟩,⟨⟨Z559,Z4098,(R (R Z7400 u16 16) u80 80),Z559⟩,⟨Z1380,Z5011,Z1380,Z1380⟩,⟨Z2218,Z5843,Z2218,Z2218⟩,⟨Z3015,Z6564,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,Z6903,(R u65 Z126 65)⟩,⟨Z934,Z4447,Z7505,Z934⟩,⟨(R u93 Z1529 93),Z5254,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),Z6130,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z296,Z3633,(R (R Z7070 u16 16) u80 80),Z296⟩,⟨Z1138,Z4694,Z1138,Z1138⟩,⟨(R u100 Z1845 100),Z5516,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2578 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z475,Z3875,Z7224,Z475⟩,⟨(R u84 Z1244 84),(R (R Z4868 u39 39) u103 103),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u100 Z2075 100),(R (R Z5683 u39 39) u103 103),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2839 u103 103),Z6454,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z585,Z4156,(R (R (R Z7417 u16 16) u80 80) u116 116),Z585⟩,⟨Z1412,Z5058,Z1412,Z1412⟩,⟨Z2249,Z5978,Z2249,Z2249⟩,⟨Z3051,(R Z6606 u116 116),Z3051,Z3051⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u124 (R Z3099 u116 116) 124) u128 128),Z6620,(R u1 Z5 1)⟩,⟨Z593,Z4166,(R (R Z7423 u16 16) u80 80),Z593⟩,⟨Z1425,Z5069,Z1425,Z1425⟩,⟨(R (R Z2268 u36 36) u60 60),Z5990,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩⟩,⟨⟨Z139,Z3434,Z6918,Z139⟩,⟨(R Z958 u20 20),Z4455,Z7510,(R Z958 u20 20)⟩,⟨Z1553,Z5262,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z6140,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z308,Z3644,(R (R Z7075 u16 16) u80 80),Z308⟩,⟨Z1144,Z4719,Z1144,Z1144⟩,⟨(R u100 Z1853 100),Z5526,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2590 49),(R (R Z6305 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z489,Z3881,Z7245,Z489⟩,⟨Z1254,(R (R Z4878 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u45 Z2095 45),Z5694,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2846,Z6464,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3258 u128 128),(R Z6668 u116 116),(R u65 Z29 65)⟩,⟨Z671,Z4226,(R (R Z7440 u16 16) u80 80),Z671⟩,⟨(R u124 Z1452 124),Z5118,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2287 124),Z6030,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u84 Z181 84),Z3495,(R (R Z6942 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R u84 Z1023 84),(R (R Z4523 u39 39) u103 103),(R Z7552 u116 116),(R u84 Z1023 84)⟩,⟨(R u93 Z1591 93),Z5299,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6184,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z351 u103 103),Z3710,Z7100,(R Z351 u103 103)⟩,⟨Z1172,(R (R Z4760 u39 39) u103 103),Z1172,Z1172⟩,⟨Z1924,Z5567,Z1924,Z1924⟩,⟨(R Z2705 u61 61),(R (R Z6332 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z508,Z4002,(R (R Z7302 u16 16) u80 80),Z508⟩,⟨Z1323,Z4928,Z1323,Z1323⟩,⟨Z2166,Z5737,Z2166,Z2166⟩,⟨Z2876,Z6500,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,(R (R Z6764 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z747 u16 16),(R (R Z4340 u39 39) u103 103),(R (R Z7463 u16 16) u80 80),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),Z5164,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6066,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z256,Z3545,(R Z7003 u116 116),Z256⟩,⟨(R u93 Z1076 93),(R (R Z4591 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5450,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),Z6220,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3759,Z7175,(R Z378 u16 16)⟩,⟨Z1203,(R (R Z4805 u39 39) u103 103),Z1203,Z1203⟩,⟨Z1964,(R (R Z5617 u39 39) u103 103),Z1964,Z1964⟩,⟨Z2770,Z6382,Z2770,Z2770⟩⟩,⟨⟨Z545,Z4054,Z7336,Z545⟩,⟨Z1356,Z4987,Z1356,Z1356⟩,⟨Z2188,Z5813,Z2188,Z2188⟩,⟨Z2946,Z6542,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3357,Z6832,(R u1 Z99 1)⟩,⟨(R Z907 u20 20),Z4403,(R (R Z7486 u16 16) u80 80),(R Z907 u20 20)⟩,⟨(R u29 Z1502 29),Z5224,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6102,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z285,Z3589,Z7057,Z285⟩,⟨Z1118,(R (R Z4636 u39 39) u103 103),Z1118,Z1118⟩,⟨(R u100 Z1752 100),Z5488,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2532 49),Z6262,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3825,(R (R Z7199 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R u84 Z1233 84),Z4834,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2050,Z5657,Z2050,Z2050⟩,⟨Z2817,(R Z6426 u116 116),Z2817,Z2817⟩⟩,⟨⟨Z564,Z4119,(R (R (R Z7405 u16 16) u80 80) u116 116),Z564⟩,⟨Z1391,(R (R Z5030 u39 39) u103 103),Z1391,Z1391⟩,⟨Z2231,Z5865,Z2231,Z2231⟩,⟨(R u124 Z3028 124),(R Z6578 u116 116),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R u124 (R Z3103 u116 116) 124) u128 128),Z6638,(R u1 Z11 1)⟩,⟨(R Z613 u80 80),Z4194,(R (R Z7427 u16 16) u80 80),(R Z613 u80 80)⟩,⟨Z1440,(R (R Z5094 u39 39) u103 103),Z1440,Z1440⟩,⟨Z2272,Z5998,Z2272,Z2272⟩⟩,⟨⟨(R Z162 u20 20),Z3455,Z6927,(R Z162 u20 20)⟩,⟨(R u84 Z968 84),Z4486,(R Z7516 u116 116),(R u84 Z968 84)⟩,⟨(R u29 Z1557 29),Z5279,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z6150,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3651,(R (R Z7079 u16 16) u80 80),(R Z325 u39 39)⟩,⟨Z1148,Z4738,Z1148,Z1148⟩,⟨(R u100 Z1862 100),Z5535,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2614 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z496,Z3973,Z7273,Z496⟩,⟨(R u93 Z1286 93),Z4894,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2850,(R Z6472 u116 116),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3263,Z6692,(R u65 Z34 65)⟩,⟨(R Z695 u16 16),Z4234,(R (R Z7445 u16 16) u80 80),(R Z695 u16 16)⟩,⟨(R u84 Z1456 84),Z5129,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2301 45),Z6038,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u100 Z185 100),Z3501,Z6947,(R u100 Z185 100)⟩,⟨(R u84 Z1032 84),Z4527,Z7636,(R u84 Z1032 84)⟩,⟨(R u93 Z1595 93),Z5309,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2496 49),Z6192,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z356,Z3716,Z7124,Z356⟩,⟨Z1184,Z4769,Z1184,Z1184⟩,⟨Z1940,Z5573,Z1940,Z1940⟩,⟨Z2731,(R (R Z6341 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z512,(R (R Z4018 u39 39) u103 103),Z7307,Z512⟩,⟨Z1333,Z4936,Z1333,Z1333⟩,⟨Z2175,Z5743,Z2175,Z2175⟩,⟨(R Z2889 u116 116),(R Z6510 u116 116),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,Z6772,(R u65 Z66 65)⟩,⟨(R Z772 u80 80),Z4352,(R (R (R Z7468 u16 16) u80 80) u116 116),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6074,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z262,Z3563,Z7018,Z262⟩,⟨Z1091,Z4603,Z1091,Z1091⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6238,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z385,Z3773,(R Z7182 u116 116),Z385⟩,⟨Z1211,Z4812,Z1211,Z1211⟩,⟨Z1969,(R (R Z5627 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2779,Z6402,Z2779,Z2779⟩⟩,⟨⟨Z550,Z4074,Z7346,Z550⟩,⟨Z1360,Z4998,Z1360,Z1360⟩,⟨Z2199,(R (R Z5823 u39 39) u103 103),Z2199,Z2199⟩,⟨(R u124 Z2975 124),Z6550,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,Z6891,(R u1 Z103 1)⟩,⟨(R u84 Z923 84),Z4423,Z7492,(R u84 Z923 84)⟩,⟨(R u29 Z1506 29),Z5241,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R (R Z6109 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z289,Z3613,Z7061,Z289⟩,⟨Z1124,Z4651,Z1124,Z1124⟩,⟨Z1763,Z5494,Z1763,Z1763⟩,⟨(R u113 Z2556 113),(R Z6272 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z3850,Z7204,Z455⟩,⟨Z1237,Z4845,Z1237,Z1237⟩,⟨(R u100 Z2068 100),(R (R Z5672 u39 39) u103 103),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2828,Z6434,Z2828,Z2828⟩⟩,⟨⟨Z569,Z4134,(R (R Z7409 u16 16) u80 80),Z569⟩,⟨Z1402,Z5037,Z1402,Z1402⟩,⟨Z2237,Z5960,Z2237,Z2237⟩,⟨(R u124 Z3032 124),Z6586,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 (R u93 Z3151 93) 109),Z6648,(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4203,(R (R Z7431 u16 16) u80 80),(R Z617 u80 80)⟩,⟨(R u84 Z1444 84),Z5102,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u124 Z2278 124),Z6010,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3462,(R (R Z6934 u16 16) u80 80),(R (R Z167 u20 20) u36 36)⟩,⟨Z979,Z4498,Z7524,Z979⟩,⟨(R u29 Z1567 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 Z2447 64),Z6162,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z332,Z3675,Z7084,Z332⟩,⟨Z1155,Z4744,Z1155,Z1155⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z5551 u39 39) u103 103),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2626 u116 116),(R (R Z6316 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z500,Z3978,(R (R Z7293 u16 16) u80 80),Z500⟩,⟨(R u93 Z1299 93),Z4907,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,(R (R Z5725 u39 39) u103 103),Z2151,Z2151⟩,⟨(R u64 Z2855 64),Z6480,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3272 64),(R (R Z6716 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z718 u80 80),Z4251,(R (R Z7451 u16 16) u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1469 29),Z5142,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6046,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u65 Z221 65),Z3527,Z6952,(R u65 Z221 65)⟩,⟨(R (R u84 Z1039 84) u116 116),Z4534,(R Z7718 u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R Z1627 u16 16),Z5426,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),Z6200,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z363,Z3726,Z7143,Z363⟩,⟨Z1193,Z4773,Z1193,Z1193⟩,⟨Z1948,Z5583,Z1948,Z1948⟩,⟨(R u62 Z2748 62),Z6352,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z524,Z4023,Z7311,Z524⟩,⟨Z1347,Z4962,Z1347,Z1347⟩,⟨Z2179,(R (R Z5791 u39 39) u103 103),Z2179,Z2179⟩,⟨(R u49 Z2895 49),Z6520,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,(R (R Z6782 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4370,(R (R (R Z7474 u16 16) u80 80) u116 116),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z5183,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6082,Z2329,Z2329⟩⟩,⟨⟨Z270,Z3570,Z7042,Z270⟩,⟨Z1102,Z4620,Z1102,Z1102⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5475,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6246,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z395,Z3797,(R (R Z7190 u16 16) u80 80),Z395⟩,⟨Z1221,(R (R Z4818 u39 39) u103 103),Z1221,Z1221⟩,⟨Z1973,Z5633,Z1973,Z1973⟩,⟨(R Z2784 u126 126),Z6410,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z556,(R (R Z4091 u39 39) u103 103),(R Z7384 u116 116),Z556⟩,⟨Z1369,Z5006,Z1369,Z1369⟩,⟨Z2212,(R (R Z5831 u39 39) u103 103),Z2212,Z2212⟩,⟨(R u124 Z2988 124),Z6558,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3394,(R Z6895 u116 116),(R u65 Z117 65)⟩,⟨Z927,(R (R Z4438 u39 39) u103 103),Z7499,Z927⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5249,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2364 109),Z6120,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z293,Z3619,Z7066,Z293⟩,⟨Z1134,Z4671,Z1134,Z1134⟩,⟨(R u100 Z1799 100),Z5502,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2575,Z6284,Z2575,Z2575⟩⟩,⟨⟨Z465,Z3868,Z7216,Z465⟩,⟨Z1241,Z4854,Z1241,Z1241⟩,⟨Z2072,Z5676,Z2072,Z2072⟩,⟨(R Z2836 u103 103),Z6442,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z579,Z4148,(R (R Z7414 u16 16) u80 80),Z579⟩,⟨Z1409,Z5047,Z1409,Z1409⟩,⟨Z2242,(R (R Z5970 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3037,Z6594,Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R Z6660 u116 116),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4218,(R (R Z7436 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5108,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6018,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3467,(R (R Z6938 u16 16) u80 80),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z1017 84),Z4519,Z7532,(R u84 Z1017 84)⟩,⟨(R u93 Z1581 93),Z5292,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2472,(R (R Z6174 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z347,Z3691,(R Z7089 u116 116),Z347⟩,⟨Z1165,Z4751,Z1165,Z1165⟩,⟨(R u45 Z1880 45),(R (R Z5560 u39 39) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R Z6324 u16 16) u80 80),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z504,Z3991,(R (R Z7298 u16 16) u80 80),Z504⟩,⟨Z1310,Z4916,Z1310,Z1310⟩,⟨Z2157,(R (R Z5731 u39 39) u103 103),Z2157,Z2157⟩,⟨Z2859,Z6488,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 (R u62 Z3279 62) 64),(R (R Z6749 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z722,Z4327,(R (R Z7456 u16 16) u80 80),Z722⟩,⟨(R u29 Z1477 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6058,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3536,Z6956,(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),Z4539,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1654 u128 128),Z5437,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2511 113),(R Z6210 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z372,Z3737,Z7154,Z372⟩,⟨Z1198,Z4783,Z1198,Z1198⟩,⟨Z1957,Z5601,Z1957,Z1957⟩,⟨(R u62 Z2754 62),Z6366,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z541,Z4036,Z7318,Z541⟩,⟨Z1352,Z4978,Z1352,Z1352⟩,⟨Z2184,Z5803,Z2184,Z2184⟩,⟨(R u113 Z2928 113),Z6528,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R (R Z6789 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4388,(R (R Z7479 u16 16) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),Z5213,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z6090,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z281,Z3577,Z7050,Z281⟩,⟨Z1113,(R (R Z4631 u39 39) u103 103),Z1113,Z1113⟩,⟨(R Z1735 u36 36),(R (R Z5482 u39 39) u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2528 49),Z6254,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3811,(R (R Z7195 u16 16) u80 80),(R Z404 u80 80)⟩,⟨Z1229,Z4825,Z1229,Z1229⟩,⟨Z2030,Z5643,Z2030,Z2030⟩,⟨Z2796,Z6418,Z2796,Z2796⟩⟩,⟨⟨Z560,Z4099,(R (R Z7401 u16 16) u80 80),Z560⟩,⟨Z1381,(R (R Z5021 u39 39) u103 103),Z1381,Z1381⟩,⟨Z2223,Z5846,Z2223,Z2223⟩,⟨Z3018,Z6570,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3422,Z6906,(R u65 Z127 65)⟩,⟨Z936,Z4450,(R Z7506 u116 116),Z936⟩,⟨(R u93 Z1531 93),Z5257,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z6132,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z297,Z3635,(R (R Z7071 u16 16) u80 80),Z297⟩,⟨Z1139,Z4696,Z1139,Z1139⟩,⟨(R u100 Z1846 100),Z5520,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2579 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z478,Z3876,Z7227,Z478⟩,⟨(R u84 Z1245 84),Z4872,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2076,(R (R Z5686 u39 39) u103 103),Z2076,Z2076⟩,⟨Z2840,Z6456,Z2840,Z2840⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4158 u39 39) u103 103),(R (R Z7418 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1413,Z5061,Z1413,Z1413⟩,⟨Z2255,Z5980,Z2255,Z2255⟩,⟨(R u124 Z3081 124),Z6610,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6624,(R u1 Z8 1)⟩,⟨Z594,Z4174,(R (R Z7424 u16 16) u80 80),Z594⟩,⟨(R (R Z1437 u20 20) u60 60),Z5088,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2269,Z5992,Z2269,Z2269⟩⟩,⟨⟨Z141,Z3451,Z6921,Z141⟩,⟨(R Z959 u20 20),Z4466,Z7512,(R Z959 u20 20)⟩,⟨(R u29 Z1554 29),Z5263,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z6142,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z321,Z3645,(R (R (R Z7076 u16 16) u80 80) u116 116),Z321⟩,⟨Z1145,Z4733,Z1145,Z1145⟩,⟨(R u100 Z1855 100),Z5527,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2591 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z491,Z3883,Z7246,Z491⟩,⟨(R u29 Z1255 29),(R (R Z4879 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5697,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2847,Z6466,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3259 u128 128),Z6676,(R u65 Z30 65)⟩,⟨(R Z692 u16 16),Z4227,(R (R Z7441 u16 16) u80 80),(R Z692 u16 16)⟩,⟨(R u84 Z1453 84),Z5121,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6032,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩⟩,⟨⟨(R u100 Z182 100),Z3496,(R (R Z6943 u16 16) u80 80),(R u100 Z182 100)⟩,⟨(R u84 Z1026 84),(R (R Z4524 u39 39) u103 103),(R Z7553 u116 116),(R u84 Z1026 84)⟩,⟨(R u93 Z1592 93),Z5302,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6186,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z352 u103 103),Z3712,Z7102,(R Z352 u103 103)⟩,⟨Z1178,Z4761,Z1178,Z1178⟩,⟨Z1925,Z5568,Z1925,Z1925⟩,⟨(R u113 Z2708 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z4006,(R (R Z7303 u16 16) u80 80),Z509⟩,⟨Z1327,(R (R Z4929 u39 39) u103 103),Z1327,Z1327⟩,⟨Z2170,Z5738,Z2170,Z2170⟩,⟨Z2882,Z6502,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,Z6766,(R u65 Z63 65)⟩,⟨(R Z748 u16 16),Z4342,(R (R Z7464 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6068,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z258,Z3546,Z7005,Z258⟩,⟨(R u93 Z1077 93),(R (R Z4592 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5456 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6228,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z380,Z3760,Z7176,Z380⟩,⟨Z1204,Z4806,Z1204,Z1204⟩,⟨Z1966,Z5619,Z1966,Z1966⟩,⟨Z2772,Z6386,Z2772,Z2772⟩⟩,⟨⟨Z546,Z4062,(R Z7337 u116 116),Z546⟩,⟨Z1357,Z4993,Z1357,Z1357⟩,⟨Z2189,(R (R Z5818 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u62 Z2952 62),Z6544,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,Z6884,(R u1 Z100 1)⟩,⟨(R u84 Z920 84),Z4406,Z7489,(R u84 Z920 84)⟩,⟨(R u29 Z1503 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z6104,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z286,Z3591,Z7058,Z286⟩,⟨Z1119,(R (R Z4646 u39 39) u103 103),Z1119,Z1119⟩,⟨(R u100 Z1753 100),Z5489,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2553 113),Z6264,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R (R Z7200 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R u84 Z1234 84),Z4837,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R Z2053 u36 36) u39 39),Z5658,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2818,(R Z6428 u116 116),Z2818,Z2818⟩⟩,⟨⟨Z565,Z4122,(R (R Z7406 u16 16) u80 80),Z565⟩,⟨Z1394,(R (R Z5031 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨(R u124 Z3029 124),(R Z6580 u116 116),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u124 (R Z3104 u116 116) 124) u128 128),Z6640,(R u1 Z18 1)⟩,⟨(R Z614 u80 80),Z4195,(R (R (R Z7428 u16 16) u80 80) u116 116),(R Z614 u80 80)⟩,⟨(R u84 Z1441 84),Z5096,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 Z2274 124),Z6000,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3456,Z6928,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z969 84),Z4487,Z7517,(R u84 Z969 84)⟩,⟨(R u29 Z1564 29),Z5280,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z6154,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z328,Z3671,(R (R Z7080 u16 16) u80 80),Z328⟩,⟨Z1149,Z4739,Z1149,Z1149⟩,⟨(R (R u100 Z1865 100) u116 116),Z5536,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u113 Z2615 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z497,Z3974,(R Z7278 u116 116),Z497⟩,⟨(R u93 Z1287 93),Z4897,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z5718,Z2133,Z2133⟩,⟨(R u64 Z2851 64),Z6474,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u62 Z3266 62) 64),Z6694,Z35⟩,⟨Z696,Z4235,(R (R (R Z7447 u16 16) u80 80) u116 116),Z696⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5133,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2303 45),Z6040,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3503,Z6948,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1036 84),Z4530,(R Z7654 u116 116),(R u84 Z1036 84)⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z6194,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z357,Z3718,Z7130,Z357⟩,⟨Z1186,Z4770,Z1186,Z1186⟩,⟨Z1943,Z5576,Z1943,Z1943⟩,⟨Z2734,(R (R Z6342 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z518,(R (R Z4019 u39 39) u103 103),Z7308,Z518⟩,⟨Z1336,Z4957,Z1336,Z1336⟩,⟨Z2176,Z5746,Z2176,Z2176⟩,⟨(R Z2890 u128 128),(R Z6512 u116 116),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3326,(R Z6773 u116 116),(R u65 Z67 65)⟩,⟨(R Z773 u80 80),Z4354,(R (R Z7469 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1491 93),Z5172,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6076,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z263,Z3564,Z7037,Z263⟩,⟨Z1095,Z4608,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6240,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z386,Z3793,Z7185,Z386⟩,⟨Z1215,Z4813,Z1215,Z1215⟩,⟨Z1970,(R (R Z5628 u39 39) u103 103),Z1970,Z1970⟩,⟨(R Z2781 u126 126),Z6404,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z551,Z4078,(R Z7356 u116 116),Z551⟩,⟨Z1362,Z5001,Z1362,Z1362⟩,⟨Z2209,(R (R Z5824 u39 39) u103 103),Z2209,Z2209⟩,⟨(R u124 Z2976 124),Z6552,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,Z6892,(R u1 Z104 1)⟩,⟨(R u84 Z924 84),Z4426,Z7494,(R u84 Z924 84)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5242,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2359 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z290,Z3614,(R Z7062 u116 116),Z290⟩,⟨Z1128,Z4655,Z1128,Z1128⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6276,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3854,(R Z7209 u116 116),Z459⟩,⟨(R u84 Z1238 84),Z4848,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u100 Z2069 100),Z5673,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2831,Z6436,Z2831,Z2831⟩⟩,⟨⟨Z573,Z4138,(R (R Z7411 u16 16) u80 80),Z573⟩,⟨Z1406,Z5038,Z1406,Z1406⟩,⟨Z2238,Z5962,Z2238,Z2238⟩,⟨(R u124 Z3033 124),Z6588,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u62 Z3169 62) 64),(R Z6654 u116 116),(R u65 Z22 65)⟩,⟨Z618,Z4206,(R (R Z7432 u16 16) u80 80),Z618⟩,⟨Z1445,Z5104,Z1445,Z1445⟩,⟨(R u100 Z2279 100),Z6012,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u84 Z173 84),Z3463,(R (R Z6935 u16 16) u80 80),(R u84 Z173 84)⟩,⟨Z980,Z4510,(R Z7525 u116 116),Z980⟩,⟨(R u29 Z1568 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2452 64),Z6164,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z334,Z3677,Z7085,Z334⟩,⟨Z1158,Z4745,Z1158,Z1158⟩,⟨(R (R u100 Z1870 100) u116 116),Z5553,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R Z6318 u16 16) u80 80),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z501,Z3980,(R (R Z7294 u16 16) u80 80),Z501⟩,⟨Z1304,Z4910,Z1304,Z1304⟩,⟨Z2152,(R (R Z5726 u39 39) u103 103),Z2152,Z2152⟩,⟨Z2856,Z6482,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3273 64),(R (R Z6733 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z719 u80 80),Z4314,(R (R Z7453 u16 16) u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1470 29),Z5143,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z6050,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3528,(R Z6953 u116 116),(R u65 Z226 65)⟩,⟨(R (R u84 Z1040 84) u116 116),Z4535,(R Z7748 u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1637,Z5427,Z1637,Z1637⟩,⟨(R u113 Z2508 113),Z6202,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z365,Z3729,Z7145,Z365⟩,⟨Z1195,Z4775,Z1195,Z1195⟩,⟨Z1949,Z5593,Z1949,Z1949⟩,⟨(R u62 Z2749 62),Z6354,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z531,Z4030,Z7313,Z531⟩,⟨Z1348,(R (R Z4971 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2180,(R (R Z5792 u39 39) u103 103),Z2180,Z2180⟩,⟨(R Z2916 u61 61),Z6522,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,(R (R Z6785 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4374,(R (R (R Z7475 u16 16) u80 80) u116 116),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5186,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z6084,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z275,Z3572,Z7046,Z275⟩,⟨Z1107,(R (R Z4623 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6248,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3799,(R (R Z7191 u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R Z1224 u20 20),Z4819,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1974,Z5634,Z1974,Z1974⟩,⟨(R Z2785 u126 126),Z6412,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z557,Z4094,(R (R Z7398 u16 16) u80 80),Z557⟩,⟨Z1370,Z5007,Z1370,Z1370⟩,⟨Z2214,(R (R Z5834 u39 39) u103 103),Z2214,Z2214⟩,⟨(R Z2997 u126 126),Z6560,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,Z6901,(R u65 Z118 65)⟩,⟨Z928,(R (R Z4439 u39 39) u103 103),Z7502,Z928⟩,⟨(R u93 Z1527 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2381 u126 126),Z6122,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z294,Z3620,(R (R Z7068 u16 16) u80 80),Z294⟩,⟨Z1135,Z4678,Z1135,Z1135⟩,⟨(R u100 Z1800 100),Z5505,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2576 49),Z6288,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z471,Z3873,Z7218,Z471⟩,⟨Z1242,Z4855,Z1242,Z1242⟩,⟨(R u100 Z2073 100),(R (R Z5681 u39 39) u103 103),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2837 u103 103),Z6444,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z580,Z4154,(R (R Z7415 u16 16) u80 80),Z580⟩,⟨Z1410,Z5050,Z1410,Z1410⟩,⟨Z2243,(R (R Z5972 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3042,Z6596,Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3237 u61 61),(R Z6662 u116 116),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4219,(R (R Z7437 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1449 124),Z5110,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u100 Z2283 100),Z6020,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z178,Z3488,(R (R Z6939 u16 16) u80 80),Z178⟩,⟨(R u84 Z1018 84),Z4520,(R Z7533 u116 116),(R u84 Z1018 84)⟩,⟨(R u93 Z1582 93),Z5293,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u128 128),(R (R Z6176 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z348 u103 103),Z3694,Z7092,(R Z348 u103 103)⟩,⟨Z1167,Z4753,Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R (R Z5561 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z6326 u16 16) u80 80) u116 116),(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z505,Z3992,(R (R Z7299 u16 16) u80 80),Z505⟩,⟨Z1316,Z4917,Z1316,Z1316⟩,⟨Z2158,Z5732,Z2158,Z2158⟩,⟨(R u64 Z2860 64),Z6494,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R u62 Z3280 62) 64),Z6751,(R u1 Z43 1)⟩,⟨Z724,Z4334,(R (R Z7457 u16 16) u80 80),Z724⟩,⟨(R (R u29 Z1483 29) u61 61),Z5159,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2317 109),Z6060,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z244,Z3538,Z6957,Z244⟩,⟨(R u29 Z1056 29),Z4550,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5438,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),Z6214,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3741,Z7156,(R Z374 u16 16)⟩,⟨Z1199,Z4799,Z1199,Z1199⟩,⟨Z1961,Z5602,Z1961,Z1961⟩,⟨Z2757,Z6368,Z2757,Z2757⟩⟩,⟨⟨Z542,Z4046,Z7321,Z542⟩,⟨Z1353,Z4980,Z1353,Z1353⟩,⟨Z2185,Z5806,Z2185,Z2185⟩,⟨(R u113 Z2933 113),Z6534,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,(R (R Z6790 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4390 u39 39) u103 103),(R (R Z7480 u16 16) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),Z5216,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z6092,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z282,Z3581,(R (R Z7053 u16 16) u80 80),Z282⟩,⟨Z1114,(R (R Z4632 u39 39) u103 103),Z1114,Z1114⟩,⟨(R Z1736 u36 36),(R (R Z5483 u39 39) u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2529 49),Z6256,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3813,(R (R (R Z7196 u16 16) u80 80) u116 116),(R Z405 u80 80)⟩,⟨Z1230,Z4829,Z1230,Z1230⟩,⟨Z2044,Z5646,Z2044,Z2044⟩,⟨Z2809,Z6420,Z2809,Z2809⟩⟩,⟨⟨Z561,Z4102,(R (R Z7402 u16 16) u80 80),Z561⟩,⟨Z1382,Z5023,Z1382,Z1382⟩,⟨Z2224,Z5853,Z2224,Z2224⟩,⟨Z3019,Z6572,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3427,Z6910,(R u65 Z128 65)⟩,⟨Z953,Z4451,Z7507,Z953⟩,⟨(R u93 Z1532 93),Z5259,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),Z6134,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z298,Z3639,(R (R Z7072 u16 16) u80 80),Z298⟩,⟨Z1140,Z4706,Z1140,Z1140⟩,⟨(R u100 Z1848 100),Z5521,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2587 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z481,Z3877,Z7231,Z481⟩,⟨(R u84 Z1246 84),Z4875,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R Z2080 u103 103),Z5688,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2841,Z6458,Z2841,Z2841⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4159 u39 39) u103 103),(R (R Z7419 u16 16) u80 80),(R Z587 u16 16)⟩,⟨Z1414,Z5062,Z1414,Z1414⟩,⟨(R (R Z2263 u36 36) u60 60),Z5982,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3082 124),Z6612,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35459 ok35459)
