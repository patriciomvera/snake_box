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
private def s34922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792889672658419804) (lf 57349) (lf 57349)) (node (lf 4362330137) (lf 138548935098396) (lf 4362330137) (lf 4362330137)) (node (lf 1466523) (lf 1130531058946473992) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 9076536755975767752724) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168319113) (lf 131954281152576) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953868503918762827780) (lf 891802894427799588) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1990885) (lf 9445615761434799013924) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3440955) (lf 12013723795) (lf 12013723795)) (node (lf 11745468585) (lf 8265042150715703230492) (lf 11745468585) (lf 11745468585)) (node (lf 5167996939) (lf 140754333728848) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110232232) (lf 1153029265336959044) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1253401) (lf 3162479) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 105565196386356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632900) (lf 1044909887320686600) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17248952559))) (node (node (node (lf 2483101701) (lf 115457138711704186634747966) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927599370608644) (lf 139648580960286) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953559221) (lf 85221547114508) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 738672807629848598) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3260687) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981860438154) (lf 139651667968076) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026937276964839556) (lf 1130531060959739942) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906709733) (lf 1044925280483475492) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283283) (lf 3211591) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 131951999451166) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 1130534364192292972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630630988) (lf 1062958370959065158) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3825410057) (lf 3342711) (lf 3825410057) (lf 3825410057)) (node (lf 7010591510958326464662) (lf 109964048269376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 828739302619283468) (lf 1761367) (lf 1761367)) (lf 68727329415253))) (node (node (node (lf 13221666949) (lf 70927023743073) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794660253702) (lf 1409068) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4228309039) (lf 1130533258372415502) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 1044917583902081046) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093899) (lf 3490079) (lf 112710479093899) (lf 112710479093899)) (node (lf 15906218149) (lf 7379400274593406222360) (lf 15906218149) (lf 15906218149)) (node (lf 44535120453701) (lf 1130538758749208632) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 8707691956389057855526) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957885309060) (lf 3408215) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93089501971846011145191444) (lf 7527172394363048755240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040681615) (lf 6789068426640514777096) (lf 16040681615) (lf 16040681615)) (node (lf 9298226494919463764140) (lf 1108015258624950352) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 253979) (lf 3506559) (lf 253979) (lf 253979)) (node (lf 11511056563710483300376) (lf 138551887888456) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1108003719927611542) (lf 6051198666989325418510) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1103514964915290292))) (node (node (node (lf 11208302727) (lf 141303419248833) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999399) (lf 131953475846196) (lf 57728185999399) (lf 57728185999399)) (node (lf 9371810785588483047582) (lf 1130494776001740822) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8657838161) (lf 828752496758816804) (lf 8657838161) (lf 8657838161))) (node (node (lf 1215997190170861574) (lf 3440941) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11142328850567594852366) (lf 8265060162915189489688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333810761) (lf 1130531063107223622) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731139051561) (lf 9002902921859335503928) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 118208171548823) (lf 3375457) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 138549740404776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1513271053890756680) (lf 828737104132898824) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 17114718383)) (node (node (lf 990878240020267148) (lf 138548666662936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499763) (lf 139654083887216) (lf 499763) (lf 499763)) (node (lf 12691792317210304249880) (lf 8560181040999756775438) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 140204310323383)))) (node (node (node (node (lf 155659) (lf 141304224719085) (lf 155659) (lf 155659)) (node (lf 6509797401) (lf 95668115193886) (lf 6509797401) (lf 6509797401)) (node (lf 2056347) (lf 1130537656016338952) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 828743701202665492) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261111941) (lf 3211529) (lf 110512261111941) (lf 110512261111941)) (node (lf 15637881001) (lf 112163608428616) (lf 15637881001) (lf 15637881001)) (node (lf 117111747322053) (lf 90168208523300) (lf 117111747322053) (lf 117111747322053)) (node (lf 133056612319460) (lf 8707755005684329529380) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 46731190509587) (lf 3350935) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174669993) (lf 6715371534432717832222) (lf 16174669993) (lf 16174669993)) (node (lf 1925323) (lf 138004547862616) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 1107993268392230980) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910025) (lf 3309935) (lf 1677910025) (lf 1677910025)) (node (lf 105015777091751) (lf 112162266251316) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 9076861008551869251592) (lf 134704470319301) (lf 134704470319301)) (lf 17248952553))) (node (node (node (lf 4630618117) (lf 141304358953199) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 109962437656616) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 1062934733606715404) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 8781388851895389683734) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624270987) (lf 3178773) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 138552693194836) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468229558448218118) (lf 1130537658029604902) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16443613413) (lf 1107975676206186532) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516071190661) (lf 3342663) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308936883) (lf 7527046293573482151976) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 1108015261108060268) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 9003056051943247773766) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84122774184073) (lf 3375485) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 123158187999296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 8560172032700990390284) (lf 48934106488855) (lf 48934106488855)) (lf 13724904574675183108148))) (node (node (node (lf 1006706695) (lf 70926889525313) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 100067235512366) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341871) (lf 137998642053140) (lf 8523341871) (lf 8523341871)) (node (lf 15101321375) (lf 6789149506826970382372) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552966797) (lf 3178789) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 8264852997332330070040) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852103) (lf 138001863344196) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 91265371340838) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836371475) (lf 3178841) (lf 47830836371475) (lf 47830836371475)) (node (lf 99517816152213) (lf 109962437656616) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040845455) (lf 675614716265152520) (lf 16040845455) (lf 16040845455)) (node (lf 69826438324271) (lf 1108013059601662040) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269907) (lf 92369177608216) (lf 1269907) (lf 1269907)) (node (lf 106115288719529) (lf 9298113888429124780108) (lf 106115288719529) (lf 106115288719529)) (node (lf 48934106603593) (lf 7231862345302922264590) (lf 48934106603593) (lf 48934106603593)) (lf 69826975260759))) (node (node (node (lf 13355835527) (lf 9482770506746634698944) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 109963377180726) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806492703664705601592) (lf 137998776270870) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140752589668572) (lf 8781478931584518651940) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11745222795) (lf 3457327) (lf 11745222795) (lf 11745222795)) (node (lf 16040452267) (lf 131951596797976) (lf 16040452267) (lf 16040452267)) (node (lf 128106595147973) (lf 1130537660177088582) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 1071957873766629432) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 100615985488019) (lf 3162467) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 9298023798844391161900) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 882780299661443080) (lf 16309199059) (lf 16309199059)) (lf 62129856946257)) (node (node (lf 1302559) (lf 94568469331996) (lf 1302559) (lf 1302559)) (node (lf 417835) (lf 1130481580922486792) (lf 417835) (lf 417835)) (node (lf 680011) (lf 9445795893325266255886) (lf 680011) (lf 680011)) (lf 1144050111280365750)))) (node (node (node (node (lf 1204357) (lf 139104664527037) (lf 1204357) (lf 1204357)) (node (lf 1297089471254331416) (lf 109961766567966) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362575901) (lf 1130484879725854732) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 1044916484390387732) (lf 8389402717) (lf 8389402717))) (node (node (lf 900812293645844612) (lf 3326217) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1400875) (lf 131954818023496) (lf 1400875) (lf 1400875)) (node (lf 125907571875973) (lf 1130531060825522212) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 9445624768634053771300) (lf 7047258181) (lf 7047258181))) (node (node (lf 83418980840616371656237074) (lf 3547567) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16174817453) (lf 8264961087021922041886) (lf 16174817453) (lf 16174817453)) (node (lf 44535388921869) (lf 140754333728856) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 9003056050843736145988) (lf 1941613) (lf 1941613))) (node (node (lf 48929945346057) (lf 3482023) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669479) (lf 8265042165009354391606) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 6051207673089068548108) (lf 134705007206549) (lf 134705007206549)) (lf 16577896691))) (node (node (node (lf 9463472261) (lf 9445881521099734106302) (lf 9463472261) (lf 9463472261)) (node (lf 810742502202318980) (lf 138549740404776) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 16980091053) (lf 738675560569667598) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 7305658333195195957270) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217674763) (lf 3162391) (lf 42334217674763) (lf 42334217674763)) (node (lf 11068532865973856010252) (lf 1835104) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15503794375) (lf 1130512370469748792) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 9003056033251550101540) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670533) (lf 3490125) (lf 117108525670533) (lf 117108525670533)) (node (lf 1089971177462849682) (lf 7822230227550390878248) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1062970472097464516) (lf 1153059509154873452) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091565) (lf 129749620555856) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 828746454143238280) (lf 3473789) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813353) (lf 7822338331533634011208) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151126) (lf 76971720179724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 134706483601589))) (node (node (node (lf 1543626759) (lf 141304359002337) (lf 1543626759) (lf 1543626759)) (node (lf 1035923583082487942) (lf 131953073193006) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12953575583) (lf 1062934734143586324) (lf 12953575583) (lf 12953575583)) (node (lf 2089183) (lf 747687704002871332) (lf 2089183) (lf 2089183))) (node (node (lf 918828892453707914) (lf 3326245) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 25841409253391) (lf 92369177608216) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166964745) (lf 1130533261996294212) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 9076861025044543668262) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517438318590189256710) (lf 3293529) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 8855355982071061905448) (lf 101716973625493) (lf 101716973625493)) (node (lf 130856783528078) (lf 738665111048454152) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735787) (lf 9076897092324469669996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 4093878293) (lf 105563317338136) (lf 4093878293) (lf 4093878293)) (node (lf 106115288703129) (lf 117661971955796) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332425) (lf 8560027918612425900046) (lf 53332287332425) (lf 53332287332425)) (lf 13798732086116386390102))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 131953610063926) (lf 11342766217) (lf 11342766217)) (node (lf 17248559293) (lf 1130533258909286422) (lf 17248559293) (lf 17248559293)) (node (lf 843877) (lf 7305793448880598712356) (lf 843877) (lf 843877))) (node (node (lf 783713206178758790) (lf 3424567) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16040583343) (lf 6715326497336932417564) (lf 16040583343) (lf 16040583343)) (node (lf 127556839325892) (lf 16845045840) (lf 127556839325892) (lf 127556839325892)) (node (lf 132506789404873) (lf 891820484265033796) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118209782210711) (lf 3178857) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508519) (lf 123156845821996) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 891787498379329544) (lf 16309182611) (lf 16309182611)) (lf 62129722695761)) (node (node (lf 855771350710796430) (lf 105563585773596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548459) (lf 1130504670667014152) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 7231862348601457147924) (lf 1810635) (lf 1810635)) (lf 9372058511608756486326)))) (node (node (node (node (lf 80273610948740) (lf 9445872513899808129212) (lf 80273610948740) (lf 80273610948740)) (node (lf 29140078370853) (lf 123155906297886) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107765) (lf 1130504670935449612) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 6125057705276382412822) (lf 6241820701) (lf 6241820701))) (node (node (lf 1138699) (lf 3326221) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 123158993305676) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276964864197) (lf 1130511269750145062) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7315693605) (lf 1071946878650286116) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190675) (lf 3260741) (lf 99516071190675) (lf 99516071190675)) (node (lf 131953073684648) (lf 109961766567966) (lf 131953073684648) (lf 131953073684648)) (node (lf 44535388872717) (lf 1130537662458789992) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 1044943972181082182) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5972893717) (lf 3162487) (lf 5972893717) (lf 5972893717)) (node (lf 135801968418967) (lf 131953610063926) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 7305649320498383061004) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577880243))) (node (node (node (lf 10000375941) (lf 2105473) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 109962706092076) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362592311) (lf 137998239399950) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 891795195497594902) (lf 8523620447) (lf 8523620447))) (node (node (lf 9887797112474035109892) (lf 3391773) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 95119232770189) (lf 139654083887216) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503909063) (lf 1062950677531951160) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 7305739406784581795878) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822122132367603810436) (lf 3342673) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638464533) (lf 7896026211044618059816) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 1153059509825962102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 140746079010896) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101165338640520) (lf 3383707) (lf 101165338640520) (lf 101165338640520)) (node (lf 35737953542185) (lf 116561655005256) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116066455) (lf 1152998479011381260) (lf 135804116066455) (lf 135804116066455)) (lf 134705544077493))) (node (node (node (lf 4764917767) (lf 141304358772929) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 105565196386356) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325175) (lf 1130538756333289492) (lf 17114325175) (lf 17114325175)) (node (lf 6510338137) (lf 9076545771971115532324) (lf 6510338137) (lf 6510338137))) (node (node (lf 25840603750411) (lf 3260711) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049777679) (lf 7896071238244798824472) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 1153059506470518852) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 891813886658396216) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615582834835) (lf 3473755) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460757) (lf 8855392010868080934952) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192781) (lf 7305658325498614562824) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735727)) (node (node (lf 85837127663780156267462668) (lf 117657945423896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864792845495992472) (lf 131956428636256) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 103971162662587912732344344) (lf 7305793436785970806798) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 13798732086115580952630))) (node (node (node (lf 79791760605869319544422404) (lf 3293443) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402121) (lf 109964048269376) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 1130494776941264932) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 8707745998485074772004) (lf 942187) (lf 942187))) (node (node (lf 82814444134824463330082835) (lf 3277113) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403384971407) (lf 7822176177757792567324) (lf 131403384971407) (lf 131403384971407)) (node (lf 127556839325832) (lf 138004547862608) (lf 127556839325832) (lf 127556839325832)) (node (lf 1080992019110461640) (lf 107758045757508) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7896026205551489900690) (lf 3309929) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 7822239241346715402292) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 1044909887320621064) (lf 64327403610181) (lf 64327403610181)) (lf 132507192107241)) (node (node (lf 8191210140077751713934) (lf 117658213859356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564843) (lf 137997836746760) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 8560027921910960783380) (lf 1827019) (lf 1827019)) (lf 2089211))))) (node (node (node (node (node (lf 90117) (lf 114852675792889672658288700) (lf 90117) (lf 90117)) (node (lf 6509813785) (lf 139648446742556) (lf 6509813785) (lf 6509813785)) (node (lf 2056371) (lf 1062934733338279944) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 9445471637450629873684) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160357) (lf 1572928) (lf 128105521160357) (lf 128105521160357)) (node (lf 11953940561512800755716) (lf 1130512369127571492) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1925351) (lf 891802891542118436) (lf 1925351) (lf 1925351))) (node (node (lf 14161207443) (lf 3473723) (lf 14161207443) (lf 14161207443)) (node (lf 12953444525) (lf 109961632350236) (lf 12953444525) (lf 12953444525)) (node (lf 1679563) (lf 127553751547992) (lf 1679563) (lf 1679563)) (node (lf 1080992018976014504) (lf 1044942872669519940) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13745439023113) (lf 3211631) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 8265042163909842763828) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 1062924286098604040) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419347177))) (node (node (node (lf 4630585349) (lf 115457138711704186634616894) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559213) (lf 137998105247756) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 738672808166719510) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 3326223) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1062940781927301158) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1062939679261392932) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657349) (lf 3227975) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 138549069316126) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 1099008061853302892) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016382146554406048989228) (lf 1098987168514900038) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5972893705) (lf 3449251) (lf 5972893705) (lf 5972893705)) (node (lf 9076653869361651925158) (lf 7896161332227578953792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587159) (lf 828739303156154380) (lf 48934106587159) (lf 48934106587159)) (lf 68727329169461))) (node (node (node (lf 13221798021) (lf 70927023743041) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192706764806) (lf 138550008840236) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4228309023) (lf 1130494775867523092) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 9076843001849941131286) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293049477) (lf 3178785) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992653) (lf 85772107743256) (lf 12684992653) (lf 12684992653)) (node (lf 48933166964805) (lf 1153059505665212472) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 7305793449980110340134) (lf 7986798663) (lf 7986798663))) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 7822320299542938452008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040845511) (lf 666607517547266056) (lf 16040845511) (lf 16040845511)) (node (lf 9298240007367613317292) (lf 1153056753127964752) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 221203) (lf 3539327) (lf 221203) (lf 221203)) (node (lf 106115288719541) (lf 8265096220299510841420) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 6051207674188580175886) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9298262528114529304756))) (node (node (node (lf 13355786375) (lf 1157564759124345056) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 1474612) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 1130504671606538262) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537232) (lf 828752497295687716) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9961448981879698046982) (lf 3457325) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142328850567594819598) (lf 116558433779736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933703852041) (lf 1062958374113345606) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129453998121) (lf 101160975990840) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 100615582834823) (lf 3408225) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 139649252048936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 8560117987306438590472) (lf 1728595) (lf 1728595)) (lf 9372026984762366017710)) (node (node (lf 990895282651873428) (lf 139648178307096) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499755) (lf 139654889193596) (lf 499755) (lf 499755)) (node (lf 761931) (lf 78071231807502) (lf 761931) (lf 761931)) (lf 140204310192311)))) (node (node (node (node (lf 1161938600137375748) (lf 141304224719069) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 6510092317) (lf 98966650126366) (lf 6510092317) (lf 6510092317)) (node (lf 9224227824150015983770) (lf 1130538755527983112) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 891794095985967124) (lf 1810525) (lf 1810525))) (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637749897) (lf 116561655005256) (lf 15637749897) (lf 15637749897)) (node (lf 125907840344261) (lf 137999715794980) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 8781541981979301953572) (lf 1876069) (lf 1876069))) (node (node (lf 46732801155093) (lf 3375425) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174817455) (lf 7527028273677414498334) (lf 16174817455) (lf 16174817455)) (node (lf 1663115) (lf 138004682096728) (lf 1663115) (lf 1663115)) (node (lf 16040943819) (lf 1153029265337024580) (lf 16040943819) (lf 16040943819))) (node (node (lf 3825410071) (lf 3342703) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 116560312827956) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 6051171644292049518604) (lf 117112149942421) (lf 117112149942421)) (lf 1153054011731837160))) (node (node (node (lf 2483200005) (lf 141304358887615) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 112161460944936) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 1130533258238197772) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 9002749780780306956310) (lf 16980353237) (lf 16980353237))) (node (node (lf 7453250302387237781643) (lf 3195157) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532857727317475340) (lf 139652204838996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12027736550504451858438) (lf 1130538757541249062) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906676933) (lf 1153011673150980132) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108257235077) (lf 3391821) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388627) (lf 7822194198753371848744) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 1108015258960576620) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091621) (lf 9076843028238220197958) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715094462613) (lf 3391869) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 131954281152576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 891789697402585100) (lf 65426915254295) (lf 65426915254295)) (lf 13724936101521842143284))) (node (node (node (lf 1543577607) (lf 70926889394241) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 105564793733166) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341855) (lf 137998642118676) (lf 8523341855) (lf 8523341855)) (node (lf 1827031) (lf 7231871364596804927524) (lf 1827031) (lf 1827031))) (node (node (lf 774704907278172292) (lf 3195173) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 86871619387416) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 1044942876092203076) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1044926379995037734) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832446984211) (lf 3211609) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702322573461) (lf 9298059825442386935848) (lf 134702322573461) (lf 134702322573461)) (node (lf 130856783528134) (lf 6125057697579801018376) (lf 130856783528134) (lf 130856783528134)) (node (lf 13503584177088541573222) (lf 1108015258624950360) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1269899) (lf 94568200896536) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 8265105227498765598796) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106603545) (lf 7305649321597894688782) (lf 48934106603545) (lf 48934106603545)) (lf 69826975260727))) (node (node (node (lf 11208417415) (lf 1157564758318907584) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 112162400469046) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575609) (lf 137998776336406) (lf 12953575609) (lf 12953575609)) (node (lf 140752589668572) (lf 9002839860469435924516) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10671480967) (lf 3424565) (lf 10671480967) (lf 10671480967)) (node (lf 12819226791) (lf 138548666662936) (lf 12819226791) (lf 12819226791)) (node (lf 110514274869385) (lf 1130538759688732742) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 8707908139066776682552) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118208171532435) (lf 3195235) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796967) (lf 7527172396562072010796) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 8560172030501967134728) (lf 14295916691) (lf 14295916691)) (lf 70926084202601)) (node (node (lf 2080563215) (lf 95667980976156) (lf 2080563215) (lf 2080563215)) (node (lf 94905178124558540946620442) (lf 1130484879457419272) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 6051207677487115059220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1144050111280234678)))) (node (node (node (node (lf 1138823) (lf 9445872513900345131228) (lf 1138823) (lf 1138823)) (node (lf 1297089473536049176) (lf 112160789856286) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8389140541) (lf 738667307118845964) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 1044916484390453268) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379454317793297612932) (lf 3178765) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154485291) (lf 1638472) (lf 3154485291) (lf 3154485291)) (node (lf 125908377247941) (lf 1062939682415673380) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 90165859713060) (lf 7047258149) (lf 7047258149))) (node (node (lf 83418980840614172431630340) (lf 3178821) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16174817449) (lf 100066161770526) (lf 16174817449) (lf 16174817449)) (node (lf 42336231399437) (lf 1062977065811017832) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 9003074065242245660740) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 48932092846103) (lf 3195253) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802102669463) (lf 109963377180726) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 6125057699778824273932) (lf 134704470204565) (lf 134704470204565)) (lf 16443662547))) (node (node (node (lf 10000343173) (lf 9445881521099733975230) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631073957) (lf 139649252048936) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16980091037) (lf 1130494775464869902) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 828744800177422358) (lf 16980353181) (lf 16980353181))) (node (node (lf 42333143932933) (lf 3277079) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611234469) (lf 139653010145376) (lf 11611234469) (lf 11611234469)) (node (lf 13490512007) (lf 138001057972280) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 9076843009546522525732) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136348821) (lf 3178833) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 98967321215016) (lf 1482805) (lf 1482805)) (node (lf 990904631520952460) (lf 1130538762373087342) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057627309) (lf 130849266401360) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84122707067016) (lf 3506557) (lf 84122707067016) (lf 84122707067016)) (node (lf 31339772813337) (lf 8855355999663247949896) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 1044912086343876620) (lf 135804116164807) (lf 135804116164807)) (lf 139104664461525))) (node (node (node (lf 2617368583) (lf 141304359002305) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981128999046) (lf 1425454) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 17114341567) (lf 1130533258775068692) (lf 17114341567) (lf 17114341567)) (node (lf 1826975) (lf 8560036937906308562980) (lf 1826975) (lf 1826975))) (node (node (lf 7527046286980775231620) (lf 3162407) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810471) (lf 6715425574329711493144) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259986953) (lf 1130534361507938372) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 7305793459875714990136) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546404981246148614) (lf 3342681) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 112161460944936) (lf 134702591025317) (lf 134702591025317)) (node (lf 130856783495310) (lf 738665111585325064) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194347) (lf 9445840980998586548332) (lf 16175194347) (lf 16175194347))) (node (node (lf 6241361941) (lf 109961363914776) (lf 6241361941) (lf 6241361941)) (node (lf 101716973658265) (lf 123159530176596) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287332377) (lf 8781388847497343172622) (lf 53332287332377) (lf 53332287332377)) (lf 13798732086116386390070))) (node (node (node (lf 9740061028098481635332) (lf 3195139) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15637749927) (lf 1490998) (lf 15637749927) (lf 15637749927)) (node (lf 17248559289) (lf 1130534358420930582) (lf 17248559289) (lf 17248559289)) (node (lf 876645) (lf 882795692287361060) (lf 876645) (lf 876645))) (node (node (lf 1204243) (lf 3522871) (lf 1204243) (lf 1204243)) (node (lf 16040452239) (lf 86871887822876) (lf 16040452239) (lf 16040452239)) (node (lf 110514207752328) (lf 127553751547984) (lf 110514207752328) (lf 110514207752328)) (node (lf 132506789388457) (lf 8560181070686570725444) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118209782145159) (lf 3211625) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508503) (lf 7084369475098456277038) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089988771796639890) (lf 891787498916200456) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 70926084186193)) (node (node (lf 999886538786652302) (lf 109961632350236) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548443) (lf 1130511267736879112) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 7305649324896429572116) (lf 2056413) (lf 2056413)) (lf 1024123)))) (node (node (node (node (lf 1089541) (lf 9335178535360133824700) (lf 1089541) (lf 1089541)) (node (lf 10773132750418941878276) (lf 131951999451166) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4094009373) (lf 1130511268005314572) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 6789140491931134230550) (lf 8389369933) (lf 8389369933))) (node (node (lf 1006739467) (lf 3162383) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 131955086458956) (lf 11745452171) (lf 11745452171)) (node (lf 954875284611965060) (lf 1130512369261789222) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7852564549) (lf 1098968476817162276) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108257235091) (lf 3293509) (lf 117108257235091) (lf 117108257235091)) (node (lf 131954281660588) (lf 112160789856286) (lf 131954281660588) (lf 131954281660588)) (node (lf 51132727140365) (lf 1130538761970434152) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930605) (lf 1062958370958999622) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 31337759285257) (lf 3252619) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 9372026953419035902006) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 738667310071709708) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16309182643))) (node (node (node (lf 11074117765) (lf 70927023841393) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 137998239465486) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 8560181045397803286550) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887797121270128132100) (lf 3490077) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130303739125901) (lf 2064508) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430036103) (lf 1130533261190987832) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 828753596270444582) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957885309074) (lf 3391829) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64325255864357) (lf 8855256902879259574312) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062970472097415308) (lf 7305541231908302716936) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368016167084) (lf 1062977062656868432) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101165338624136) (lf 3408255) (lf 101165338624136) (lf 101165338624136)) (node (lf 35737953542169) (lf 8265105225299742343240) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553951430) (lf 1044912086343942156) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1135041812513980628))) (node (node (node (lf 4765048839) (lf 141304224686305) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 112162266251316) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819226783) (lf 1153059503249293332) (lf 12819226783) (lf 12819226783)) (node (lf 70925010280529) (lf 9445480653445977653284) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 9961448981879698046982) (lf 3309863) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142112669538808283150) (lf 7822320290746845429784) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57730333745221) (lf 138001997496390) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 891813887195267128) (lf 15503777959) (lf 15503777959))) (node (node (lf 118207768879251) (lf 3490139) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 116559507521576) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 747672310840082440) (lf 62128917192777) (lf 62128917192777)) (lf 16175194287)) (node (node (lf 103914386137229) (lf 123155503644696) (lf 103914386137229) (lf 103914386137229)) (node (lf 833265998702641304) (lf 138553498501216) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691792317210438565912) (lf 882783598196326414) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 140204310421719))) (node (node (node (lf 9740205152083657170950) (lf 3318163) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12416524453) (lf 112163071557696) (lf 12416524453) (lf 12416524453)) (node (lf 55531042086981) (lf 828752501791981604) (lf 55531042086981) (lf 55531042086981)) (node (lf 1594336947366314084) (lf 8781532974780047196196) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 10134659219) (lf 3309881) (lf 10134659219) (lf 10134659219)) (node (lf 131404458746023) (lf 8264952078723155656732) (lf 131404458746023) (lf 131404458746023)) (node (lf 127556839309448) (lf 138004682096720) (lf 127556839309448) (lf 127556839309448)) (node (lf 1080992019110461608) (lf 1044942872669454404) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7896026202252887867526) (lf 3342697) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 7896026217641687826484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972254741) (lf 1062924286098538504) (lf 48933972254741) (lf 48933972254741)) (lf 141303419363565)) (node (node (lf 2080612377) (lf 123155772080156) (lf 2080612377) (lf 2080612377)) (node (lf 1564827) (lf 85221278679048) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 8707601874500905631764) (lf 2056415) (lf 2056415)) (lf 2056435))))) (node (node (node (node (node (lf 155653) (lf 114852675792889672121417788) (lf 155653) (lf 155653)) (node (lf 6510092319) (lf 92369580261406) (lf 6510092319) (lf 6510092319)) (node (lf 1400987) (lf 1130533257969762312) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 7305658332095684329492) (lf 2056395) (lf 2056395))) (node (node (lf 92919001325701) (lf 3547567) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 138551351017536) (lf 128104447385737) (lf 128104447385737)) (node (lf 11953940565910847266820) (lf 90165322481691) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1990887) (lf 891802892078989348) (lf 1990887) (lf 1990887))) (node (node (lf 7748434236364146507923) (lf 3506491) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174669997) (lf 131951865233436) (lf 16174669997) (lf 16174669997)) (node (lf 15772262603) (lf 138004279394392) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1062957271447437380) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759301653) (lf 3244399) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957911) (lf 109963242962996) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 1152996279988191240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16175177961))) (node (node (node (lf 1409392645) (lf 115457138711704186097745982) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 100066832859176) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559197) (lf 1044920335097200652) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 8560027923010472411158) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624254603) (lf 3391763) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 131955623329876) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468229559387750471) (lf 1130533259983028262) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638241477) (lf 1071946878650351652) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339658901) (lf 3260743) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 139648580960286) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 1130537662727225452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 1107994367903858758) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5973155865) (lf 3187075) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651925142) (lf 116561118134336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 882782498147827724) (lf 52232775720983) (lf 52232775720983)) (lf 13724936101522781798452))) (node (node (node (lf 7231862348606289805445) (lf 70927023611969) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 139649520484396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8523341879) (lf 1130504671472320532) (lf 8523341879) (lf 8523341879)) (node (lf 1843423) (lf 9076861016248450646038) (lf 1843423) (lf 1843423))) (node (node (lf 112710479093893) (lf 3244321) (lf 112710479093893) (lf 112710479093893)) (node (lf 15906349229) (lf 6715326495137909162008) (lf 15906349229) (lf 15906349229)) (node (lf 57729259987013) (lf 1130512371275055172) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 891803991590617126) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447000599) (lf 3490135) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 7896107275837910876200) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966907023) (lf 6124994647185017716744) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 1062977062656868440) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 85772107743256) (lf 1286299) (lf 1286299)) (node (lf 101717107974313) (lf 8855392030659290234956) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798001593970114710) (lf 6125057700878335901710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1135041811574325428))) (node (node (node (lf 10134610055) (lf 1157564759124345024) (lf 10134610055) (lf 10134610055)) (node (lf 31338833158153) (lf 139650057355316) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362575929) (lf 1130511268676403222) (lf 4362575929) (lf 4362575929)) (node (lf 140752589668572) (lf 8560118002699601379364) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 96217938911371) (lf 3506477) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745452199) (lf 117657945423896) (lf 11745452199) (lf 11745452199)) (node (lf 57729796874249) (lf 1130533262130511942) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 1044936275599687736) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118207768879239) (lf 3490145) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 98967589650476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 7305793433487435923464) (lf 5839167571) (lf 5839167571)) (lf 1974385)) (node (node (lf 990895282651873420) (lf 86871887822876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516147) (lf 129752774959212) (lf 516147) (lf 516147)) (node (lf 778323) (lf 1044913185855569934) (lf 778323) (lf 778323)) (lf 135805189939383)))) (node (node (node (node (lf 1106053) (lf 141304224653501) (lf 1106053) (lf 1106053)) (node (lf 6510092313) (lf 100066161770526) (lf 6510092313) (lf 6510092313)) (node (lf 4362575925) (lf 1153059502443986952) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 8560181044298291658772) (lf 6510321749) (lf 6510321749))) (node (node (lf 756688309476966532) (lf 3260681) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128105521160329) (lf 117661166649416) (lf 128105521160329) (lf 128105521160329)) (node (lf 112713432342661) (lf 137999715860516) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 9002902910864219226148) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801187861) (lf 3408193) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953428137) (lf 94568603549726) (lf 12953428137) (lf 12953428137)) (node (lf 1679437) (lf 138005084799064) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 8707908145663846449220) (lf 16040943787) (lf 16040943787))) (node (node (lf 5972893719) (lf 3375473) (lf 5972893719) (lf 5972893719)) (node (lf 135802505339063) (lf 105565330604086) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 8559928838321111941132) (lf 134705007206597) (lf 134705007206597)) (lf 1990771))) (node (node (node (lf 4630683653) (lf 140204310388927) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 123156577386536) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091061) (lf 1130537656284774412) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 9076536757075279380502) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3277077) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856059404) (lf 123159664394326) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1468229559387742214) (lf 1153059504457252902) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15906676901) (lf 8707908128071660404772) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136316053) (lf 3440973) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308953267) (lf 7379481348182792060968) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 1130538762238869612) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 9076861042636729712710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 138551351017536) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 891789697939456012) (lf 65426780905495) (lf 65426780905495)) (lf 139104664576213))) (node (node (node (lf 2617319431) (lf 70926084087873) (lf 2617319431) (lf 2617319431)) (node (lf 819750800968704134) (lf 112161863598126) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12953575607) (lf 1044920335634071572) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 7305658340891777351716) (lf 17114587351) (lf 17114587351))) (node (node (lf 918820095354028164) (lf 3260709) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8707709974640019669132) (lf 7379454317788934766616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453641) (lf 1130531062973005892) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1044926379995103270) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447049751) (lf 3227993) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 9371846801737359360040) (lf 103916265447589) (lf 103916265447589)) (node (lf 122059348295822) (lf 6789140484234552836104) (lf 122059348295822) (lf 122059348295822)) (node (lf 110621361578709332567834670) (lf 9076861061328427384936) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1286173) (lf 95667712540696) (lf 1286173) (lf 1286173)) (node (lf 101717107875993) (lf 131955086458956) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287348809) (lf 738668409583337486) (lf 53332287348809) (lf 53332287348809)) (lf 69826975031351))) (node (node (node (lf 13355901063) (lf 1157563658807279808) (lf 13355901063) (lf 13355901063)) (node (lf 11342766245) (lf 116560447045686) (lf 11342766245) (lf 11342766245)) (node (lf 17248559295) (lf 1130531059885998102) (lf 17248559295) (lf 17248559295)) (node (lf 17181712606) (lf 9076626836764408348708) (lf 17181712606) (lf 17181712606))) (node (node (lf 11745222791) (lf 3359031) (lf 11745222791) (lf 11745222791)) (node (lf 11745419407) (lf 139648178307096) (lf 11745419407) (lf 11745419407)) (node (lf 128106595147913) (lf 1153059506604736582) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960348811304) (lf 9076861034940148318264) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 100615985488007) (lf 3309923) (lf 100615985488007) (lf 100615985488007)) (node (lf 34638441930791) (lf 7822338316140471222316) (lf 34638441930791) (lf 34638441930791)) (node (lf 16309215443) (lf 8707745983091911983112) (lf 16309215443) (lf 16309215443)) (lf 62129856913489)) (node (node (lf 86441664369572064459407374) (lf 98966515908636) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564861) (lf 1130485978969063432) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 6125057704176870785044) (lf 1827037) (lf 1827037)) (lf 1112522164304265398)))) (node (node (node (node (lf 1204359) (lf 9445872513900345131196) (lf 1204359) (lf 1204359)) (node (lf 1297089473536032792) (lf 116558836432926) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4094074925) (lf 738667312957390860) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 9076861015148939018260) (lf 6241820749) (lf 6241820749))) (node (node (lf 900812294652502150) (lf 3195149) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11745468587) (lf 116561923440716) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 1153059504323035172) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 1044925280483409956) (lf 7852630117) (lf 7852630117))) (node (node (lf 83418980840616371656237060) (lf 3195205) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105564794618024) (lf 105563719991326) (lf 105564794618024) (lf 105564794618024)) (node (lf 59928551710733) (lf 1130533264412213352) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478797) (lf 9076861041537218084932) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1677893641) (lf 3277173) (lf 1677893641) (lf 1677893641)) (node (lf 100617327796375) (lf 8855401025763917086774) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 6789140486433576091660) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443662515))) (node (node (node (lf 11074084997) (lf 9445881521099197104318) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284316102788) (lf 95669054717996) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9298023808193998979228) (lf 1130504671069667342) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9298167940976408625308) (lf 7305793441184017317910) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 42334217805837) (lf 3326231) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234445) (lf 1966192) (lf 11611234445) (lf 11611234445)) (node (lf 127008023060679) (lf 138001058037816) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 9003074047650059616292) (lf 1892455) (lf 1892455))) (node (node (lf 117110136283269) (lf 3244369) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638579237) (lf 7379517376979811090472) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062962225558880396) (lf 1153059509289091182) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127590573) (lf 134148203937872) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101165338640532) (lf 3539325) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953558569) (lf 9371864833728054919240) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 1098955282677628940) (lf 118211661586583) (lf 118211661586583)) (lf 139104664461493))) (node (node (node (lf 4764852231) (lf 141304358904033) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981531652230) (lf 138550143057966) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12819292335) (lf 1130534358286712852) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 8707610890496253411364) (lf 17114587295) (lf 17114587295))) (node (node (lf 918828892453707908) (lf 3211559) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34637770711055) (lf 7896026202248525037592) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933703852101) (lf 1130537660042870852) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 882806687403638840) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546408279848181766) (lf 3359067) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025301) (lf 9298077839840896450600) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 8560027915313891016712) (lf 53331750395977) (lf 53331750395977)) (lf 16175194343)) (node (node (lf 4093878285) (lf 112160387203096) (lf 4093878285) (lf 4093878285)) (node (lf 106115288604825) (lf 138552693194836) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287234073) (lf 9076536752677232869390) (lf 53332287234073) (lf 53332287234073)) (lf 13798732086116386258998))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716168335497) (lf 138550679928886) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151800) (lf 1130538756467507222) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 882795692824231972) (lf 942181) (lf 942181))) (node (node (lf 1543675923) (lf 3178809) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 6715371533333206204444) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044945627757707400) (lf 138004279394384) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474212521) (lf 8707755023276515573828) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6715326495144419672198) (lf 3228009) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 100067235512366) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 8560181037701221892104) (lf 1744981) (lf 1744981)) (lf 70926084153425)) (node (node (lf 999903581552459926) (lf 112160655638556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056381) (lf 1130512367248523272) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 738671708118220820) (lf 1810587) (lf 1810587)) (lf 1040507)))) (node (node (node (node (lf 872488965) (lf 2089087) (lf 872488965) (lf 872488965)) (node (lf 10773348923201055662084) (lf 1294366) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8389107757) (lf 1130512367516958732) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 7231862349700968775702) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885804043) (lf 3211535) (lf 2885804043) (lf 2885804043)) (node (lf 15772016811) (lf 1671244) (lf 15772016811) (lf 15772016811)) (node (lf 1026932878649892996) (lf 137999850012710) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852564517) (lf 1107975676206120996) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339626131) (lf 3342661) (lf 99516339626131) (lf 99516339626131)) (node (lf 131954281660584) (lf 8265105202209998159902) (lf 131954281660584) (lf 131954281660584)) (node (lf 59928820162573) (lf 1153059508886437992) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 1107994367903793222) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 48929945329673) (lf 3277175) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322663) (lf 138550679928886) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 738667310608580620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056519836713138))) (node (node (node (lf 13221601413) (lf 70927023841377) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 116559775957036) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 1130531059349127182) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 82469278318614) (lf 8523604055) (lf 8523604055))) (node (node (lf 9887797121271134789636) (lf 3522845) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12684992677) (lf 2080894) (lf 12684992677) (lf 12684992677)) (node (lf 1035945575462789254) (lf 1130534360702631992) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047274535) (lf 828753596807315494) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230218758660702340) (lf 3424597) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 100066832859176) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681671) (lf 630578719991365640) (lf 16040681671) (lf 16040681671)) (node (lf 8855504637150434525356) (lf 1099005860212703312) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 11511025036863824265240) (lf 117661166649416) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999917328870719638) (lf 8781695091172493295628) (lf 999917328870719638) (lf 999917328870719638)) (lf 1135041812513980596))) (node (node (node (lf 9597689991) (lf 141304224686273) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 116560312827956) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325167) (lf 738675561106538518) (lf 17114325167) (lf 17114325167)) (node (lf 6510288977) (lf 7231952429390097743908) (lf 6510288977) (lf 6510288977))) (node (node (lf 1215988393071165446) (lf 3326247) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 11142328850567594852390) (lf 109961363914776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933166948361) (lf 138001997561926) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 8560181064089500958776) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87421443301511) (lf 3539291) (lf 87421443301511) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 9298113868637915480104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1513262256791060552) (lf 8560036922513145774088) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 17114718443)) (node (node (lf 121506572181645) (lf 131951596797976) (lf 121506572181645) (lf 121506572181645)) (node (lf 864792845495894168) (lf 139653010145376) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12691760790363645214744) (lf 8560172033800502018062) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 140204310421687))) (node (node (node (lf 9740205152083657170948) (lf 3326211) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11342749833) (lf 116561118134336) (lf 11342749833) (lf 11342749833)) (node (lf 46734412128261) (lf 1130504672546062372) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 9002893903664964468772) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 3359035) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 98966515908636) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 138005084799056) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 1062957271447371844) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7896026205551489900678) (lf 3195245) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855654) (lf 8264961099116549947444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610133) (lf 1098953083654373384) (lf 64327403610133) (lf 64327403610133)) (lf 141303419363561)) (node (node (lf 4362330141) (lf 131951865233436) (lf 4362330141) (lf 4362330141)) (node (lf 2056383) (lf 137997836812296) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 8781388850795878055956) (lf 1826971) (lf 1826971)) (lf 2056427))))) (node (node (node (node (node (lf 155655) (lf 114852565098911132447113276) (lf 155655) (lf 155655)) (node (lf 4362313753) (lf 94568603549726) (lf 4362313753) (lf 4362313753)) (node (lf 2056363) (lf 1130534357481406472) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 7305739396888977145876) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370117) (lf 3178761) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416524425) (lf 139650862661696) (lf 12416524425) (lf 12416524425)) (node (lf 11953940565911115702276) (lf 90170356006948) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1990891) (lf 8560181053094384680996) (lf 1990891) (lf 1990891))) (node (node (lf 1220629) (lf 3522875) (lf 1220629) (lf 1220629)) (node (lf 12953444521) (lf 139648446742556) (lf 12953444521) (lf 12953444521)) (node (lf 13758980235) (lf 129752774836312) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1098986069003272260) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945346069) (lf 3285391) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669491) (lf 7822338320538517733428) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 8707908112678497615880) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17248952557))) (node (node (node (lf 2483134469) (lf 115457101795695841518534718) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 105564391079976) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980123837) (lf 1130531059214909452) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 8707601875600417259542) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476787339) (lf 3424531) (lf 11476787339) (lf 11476787339)) (node (lf 33538124849165) (lf 1736788) (lf 33538124849165) (lf 33538124849165)) (node (lf 1468220762355195910) (lf 1130534359494672422) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15638241445) (lf 1098968476817227812) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525703317) (lf 3293511) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 7379472340983537303592) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 1108015258624950299) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 8707908146763358076998) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 48932092846089) (lf 3219847) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076626847213796245654) (lf 117660629778496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 882782498684698636) (lf 65426915254343) (lf 65426915254343)) (lf 13724936101522781667380))) (node (node (node (lf 1105927) (lf 70926889525345) (lf 1105927) (lf 1105927)) (node (lf 100616656707719) (lf 98967723868206) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 1130511268542185492) (lf 4228243487) (lf 4228243487)) (node (lf 17114603743) (lf 9445795897723312766998) (lf 17114603743) (lf 17114603743))) (node (node (lf 112711552835717) (lf 3277089) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906218125) (lf 7526983234382605828120) (lf 15906218125) (lf 15906218125)) (node (lf 40136939708425) (lf 138001863278660) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 8560181054193896308774) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650327059) (lf 3539287) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973740181) (lf 8265042157312772997160) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040648847) (lf 7305586267904576503816) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574767) (lf 1099005860212703320) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302683) (lf 86871619387416) (lf 1302683) (lf 1302683)) (node (lf 101717107974297) (lf 116561923440716) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348821) (lf 6789140487533087719438) (lf 53332287348821) (lf 53332287348821)) (lf 2023543))) (node (node (node (lf 11208351879) (lf 1157564759124213952) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 105565330604086) (lf 57728185999397) (lf 57728185999397)) (node (lf 8657575993) (lf 1130512368188047382) (lf 8657575993) (lf 8657575993)) (node (lf 15101313244) (lf 8707691955289546227748) (lf 15101313244) (lf 15101313244))) (node (node (lf 10671480971) (lf 3359023) (lf 10671480971) (lf 10671480971)) (node (lf 11745452175) (lf 123155503644696) (lf 11745452175) (lf 11745452175)) (node (lf 57730333745161) (lf 1130534361642156102) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040680) (lf 1044936275599753272) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 118209782161559) (lf 3514795) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 100067101294636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 882780299124572168) (lf 14430150867) (lf 14430150867)) (lf 62129856946281)) (node (node (lf 8117414155484147122316) (lf 92369446043676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516139) (lf 1130480481410842632) (lf 516139) (lf 516139)) (node (lf 778315) (lf 9076861011850404134926) (lf 778315) (lf 778315)) (lf 1144050111280365782)))) (node (node (node (node (lf 1138821) (lf 139104664527069) (lf 1138821) (lf 1138821)) (node (lf 1297071879068287000) (lf 105563719991326) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4362575917) (lf 1130481581190922252) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 9002902902068126203924) (lf 6510321741) (lf 6510321741))) (node (node (lf 900803497552822404) (lf 3293449) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8560118005452542083208) (lf 123158724870216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111478853765) (lf 1044925283906158628) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 9076689887159191650340) (lf 7852597349) (lf 7852597349))) (node (node (lf 83418980732527781374738436) (lf 3522881) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174653609) (lf 7896026205547059920926) (lf 16174653609) (lf 16174653609)) (node (lf 44535388921925) (lf 138005219033176) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 8781695121958818873412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301641) (lf 3408241) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107859607) (lf 7896107283534492270646) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 6051198665889813790732) (lf 121510330671253) (lf 121510330671253)) (lf 7986913395))) (node (node (node (lf 4630814725) (lf 9445881521099734106334) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 1376296) (lf 125905692565637) (lf 125905692565637)) (node (lf 12684992669) (lf 1153059502712422412) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 9445471638550141501462) (lf 16980353229) (lf 16980353229))) (node (node (lf 42333143932939) (lf 3293461) (lf 42333143932939) (lf 42333143932939)) (node (lf 90673421238057828838834188) (lf 1753174) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430052551) (lf 1130511270958104632) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 8781695104366632828964) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339626117) (lf 3457357) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308920467) (lf 7379508369780556333096) (lf 16308920467) (lf 16308920467)) (node (lf 130305886822541) (lf 1153051257381847148) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 127550328864848) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 101715094446217) (lf 3441021) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558581) (lf 139650862661696) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 8560181039900245147660) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 139104664576181))) (node (node (node (lf 4764803079) (lf 141304359002353) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531660455) (lf 116559910174766) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12953575599) (lf 1130531059751780372) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 747687703466000420) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828891447050372) (lf 3309861) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 8264898033328603856920) (lf 1433647) (lf 1433647)) (node (lf 57730333745223) (lf 1062957274601717828) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 8707908129171172032550) (lf 15638257831) (lf 15638257831))) (node (node (lf 84022336846697872777953286) (lf 3277145) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 7822338313941447966760) (lf 103916265447573) (lf 103916265447573)) (node (lf 130855441318030) (lf 7305649318299359805448) (lf 130855441318030) (lf 130855441318030)) (node (lf 13503521126143666995246) (lf 9076870070726705397868) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1946329101) (lf 98966247473176) (lf 1946329101) (lf 1946329101)) (node (lf 106115288703145) (lf 138552156323916) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348761) (lf 738668410120208398) (lf 53332287348761) (lf 53332287348761)) (lf 65427854778423))) (node (node (node (lf 13356032135) (lf 3162371) (lf 13356032135) (lf 13356032135)) (node (lf 12416524455) (lf 123157516910646) (lf 12416524455) (lf 12416524455)) (node (lf 12953559225) (lf 1062934734277804054) (lf 12953559225) (lf 12953559225)) (node (lf 17181712604) (lf 9445561718239270469668) (lf 17181712604) (lf 17181712604))) (node (node (lf 11745353871) (lf 3408183) (lf 11745353871) (lf 11745353871)) (node (lf 16040452263) (lf 6198817663272125448220) (lf 16040452263) (lf 16040452263)) (node (lf 128106595131529) (lf 10402594896) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960214593576) (lf 891820483728162884) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 118208171532423) (lf 3342691) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772698647) (lf 112161729380396) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 9445615746041636225032) (lf 14430134419) (lf 14430134419)) (lf 70926084186217)) (node (node (lf 105014031999119) (lf 100066027552796) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548467) (lf 1130494775062216712) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 6789140490831622602772) (lf 1810643) (lf 1810643)) (lf 1144050110474928310)))) (node (node (node (node (lf 1204363) (lf 9445872513900345000124) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 117658348077086) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 1130494775330652172) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 9445831925420820168724) (lf 8389369941) (lf 8389369941))) (node (node (lf 900812294652502148) (lf 3244301) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11611234443) (lf 117661435084876) (lf 11611234443) (lf 11611234443)) (node (lf 125908377182341) (lf 1130504672680280102) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693637) (lf 1062939679261327396) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321931657363) (lf 3227973) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080969475363537064) (lf 8265042151815214858270) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 59928820162629) (lf 1130534363923857512) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 108857557385286) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3825410069) (lf 3309941) (lf 3825410069) (lf 3825410069)) (node (lf 135801968418983) (lf 117659958689846) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 7231862344203410636812) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577880275))) (node (node (node (lf 13221568645) (lf 9408965512754617893054) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682362613892) (lf 105564659515436) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1564735) (lf 1130511268139532302) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 891795194960723990) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887652997285959254020) (lf 3375389) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906218155) (lf 138554572243056) (lf 15906218155) (lf 15906218155)) (node (lf 118210990497927) (lf 1130531062167699512) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 9076861023945032040484) (lf 7449944167) (lf 7449944167))) (node (node (lf 6641530511650192507012) (lf 3293521) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 7527091329569755938856) (lf 29140480991253) (lf 29140480991253)) (node (lf 1062970472097464460) (lf 1153059509691744372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 135247849783376) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 828746454143238280) (lf 3359103) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772715033) (lf 7896161336625625464904) (lf 31339772715033) (lf 31339772715033)) (node (lf 122609976533143) (lf 1107962482066587660) (lf 122609976533143) (lf 122609976533143)) (lf 139104664330421))) (node (node (node (lf 2617434119) (lf 141304358904001) (lf 2617434119) (lf 2617434119)) (node (lf 1384489) (lf 139649654702126) (lf 1384489) (lf 1384489)) (node (lf 12819292319) (lf 1130537656821645332) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 9002758795676143108132) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3227943) (lf 1171471) (lf 1171471)) (node (lf 61027123585063) (lf 7822284261949826400280) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729796874309) (lf 1130538759554515012) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 882806687940509752) (lf 16577781959) (lf 16577781959))) (node (node (lf 87421443301523) (lf 3391835) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996881045) (lf 9371864816135868874792) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843418185) (lf 6789149491433807593480) (lf 62127843418185) (lf 62127843418185)) (lf 17114734831)) (node (node (lf 33537050976269) (lf 116558433779736) (lf 33537050976269) (lf 33537050976269)) (node (lf 864792845495992488) (lf 139652339056726) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12691792317210438565960) (lf 9445471634152094990350) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 13798700558169410289718))) (node (node (node (lf 9740205152082650513412) (lf 3227907) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128105521160359) (lf 139650191573046) (lf 128105521160359) (lf 128105521160359)) (node (lf 1613893) (lf 1153059503383511062) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 8560172045895129923620) (lf 942183) (lf 942183))) (node (node (lf 5570207763) (lf 3211577) (lf 5570207763) (lf 5570207763)) (node (lf 131403384971431) (lf 7527028272577902870556) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044945627757707400) (lf 129752774836304) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789159081) (lf 9002902928456405270596) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7895918115861830975622) (lf 3260777) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 138550143057966) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972369477) (lf 74772696924168) (lf 48933972369477) (lf 48933972369477)) (lf 13577380161132323242064)) (node (node (lf 999903581552459918) (lf 116558702215196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564851) (lf 85221278613512) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 738671708655091732) (lf 1827027) (lf 1827027)) (lf 2072827)))) (node (node (node (node (lf 1409359877) (lf 70927023792239) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599102173188) (lf 138549069316126) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8389107741) (lf 137998105182220) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 7305649325995941199894) (lf 8389369885) (lf 8389369885))) (node (node (lf 5033287691) (lf 3244303) (lf 5033287691) (lf 5033287691)) (node (lf 15771984011) (lf 138552156323916) (lf 15771984011) (lf 15771984011)) (node (lf 1026937276696404100) (lf 137999850078246) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6778560549) (lf 1153011673150914596) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525670547) (lf 3162439) (lf 117108525670547) (lf 117108525670547)) (node (lf 131954281644200) (lf 117658348077086) (lf 131954281644200) (lf 131954281644200)) (node (lf 59928551661581) (lf 1071986464089030764) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1044943972181147718) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48932092846101) (lf 3309943) (lf 48932092846101) (lf 48932092846101)) (node (lf 135801968320663) (lf 139650191573046) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 8560027917512914272268) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2007157))) (node (node (node (lf 11074183301) (lf 70927023841345) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012546469894) (lf 131952938975276) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8523358271) (lf 1062934733740933134) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 1107967979624726550) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049483) (lf 3359007) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611185293) (lf 139654889193596) (lf 11611185293) (lf 11611185293)) (node (lf 1646665) (lf 1130537659237564472) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 8560118003799113007142) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957683957892) (lf 3359063) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64324987297813) (lf 105564391079976) (lf 64324987297813) (lf 64324987297813)) (node (lf 13624729743) (lf 630578720528236552) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007368015970476) (lf 1099008059235991632) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 237595) (lf 3473791) (lf 237595) (lf 237595)) (node (lf 11511056563710617518104) (lf 131954818023496) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1108007568553951382) (lf 9076861010750892507148) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1135041812513849524))) (node (node (node (lf 10134560903) (lf 141304224555201) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 123157382692916) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114325151) (lf 1130493676490096662) (lf 17114325151) (lf 17114325151)) (node (lf 8657838169) (lf 7305739405685070168100) (lf 8657838169) (lf 8657838169))) (node (node (lf 1215997189164187654) (lf 3375405) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 11142328842320922066958) (lf 9298059816646293913624) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57729259970569) (lf 1044943975603830854) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 8707755016679445807160) (lf 1908841) (lf 1908841))) (node (node (lf 100615985504407) (lf 3318163) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 117659019165736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1513271052884082760) (lf 828737103596027912) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 17114718439)) (node (node (lf 846763051944411276) (lf 1245208) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845361676440) (lf 138554572243056) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12691792317210438467608) (lf 891790797451083790) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140204310323415))) (node (node (node (lf 92919001325703) (lf 3350935) (lf 92919001325703) (lf 92919001325703)) (node (lf 15637749925) (lf 123158187999296) (lf 15637749925) (lf 15637749925)) (node (lf 11953940565911115726917) (lf 891802890870751259) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1925349) (lf 9076680879959936892964) (lf 1925349) (lf 1925349))) (node (node (lf 14161191059) (lf 3391803) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7181279307) (lf 138005219033168) (lf 7181279307) (lf 7181279307)) (node (lf 1049465172316979368) (lf 1098986069003206724) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026205551422750854) (lf 3244397) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 100067638165556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1152996279988125704) (lf 64327135043605) (lf 64327135043605)) (lf 16175194345)) (node (node (lf 6509813789) (lf 1277980) (lf 6509813789) (lf 6509813789)) (node (lf 1466539) (lf 1044920334828765192) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 9002749779680795328532) (lf 1728715) (lf 1728715)) (lf 70926889558125))))))
set_option maxRecDepth 524288 in
private def p34922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x266c44f50e184be09048348078a1bf1a14176806704a1437635e80570485061607a818506de090c0a988d906cf261c459436386ce0fbc1b150db8c42190c3334fa780de3e9a86cc1610c9e16fa86bc6450cd543563288757105d3ede22e8fb682fb00c40468013019d05e60be801502f1434e01d8230a1a3140c2a647c58c42199a3dfc7c50d021efa3a1c01701823e0239fc7430cfe1cfa867c9b111c7264447150cd83c203ec7c050cb8aa6152c05480f0a1931aec37550c78d6608e2862c58b0c11430e05080caa1831e443de50bf8f221abc3de466f8cde40ea85ec0e700310f660b4810106ca0f6285dc38d070e102a85cc45708b6095285bc6b30472047409980190182128285ac0fb02ed42ce355852f0e8542c632981f6a15f17ec2a64f6f85c21fd47b750ad921225ea855c6bd00b642a643886eaa14f03ec09e50a5814203c2851c64b0c11428605080cea13f1fe43fb88668fdf1e443e047eb8fd61a143f74f93838e3e4c304509d8db2095284dc6232075425e2f69096a133191433390978be2152a337c6210c4612820fac65303e919b633785ed0cd94256313903a9387270c483c3eb1222241a1bfc37f212726f4478c9a311e1424636888290fd1423e35784a10c5a164c7ac508d88b63eea438c87112e107960e281e4a1171924333508981420332843c1cb038a0332842c9211327269c4c95083868e04da840c297003141fe4e389c503fe276a83ec4a920ba01ea82fc04f20bd41ee1b88242a0f321c444350778d8e12a283ac2f3063941ce02d84aaa0e323344cac987132941be192840aa0db1b54344487b91b621ec49384aca0d7090c834cf71110d419e322854c90e321c4832c91f0951232e03b88cb20c7269c44450619ee225c249bc95f126d417e254807720bb247c82dc9a5110d41664f381ff1409415e27284cb17e941562c09053935e24f64d1893ca0a300dc24f504f8d121fec3cb8608a09b010424f504b8d921bea824c43b08d1411e3088800a08b269448f4b3586e22cd2821c05f011d41060e789e6a07f0174031854c90031fcc40047938ff61e4a81ec69109ae120a81dc6450ccd1e4e3c98608a0730ce4349802b043d40de34884db0dd540d61de88d3134a23d2819c0fb027140c60b0864f03f1035632a845f10690346068800f01a93dde22b8f768f6718a424485328f5b1ecc3d68688a05f107438f88048bc7071c0fa45278e0e0502291c5230bc6149a816c60d0ba2198a4c7c61b0e32263a40cc45310690a06317881882831fdc40b88190f221aa4344413b827600440a04097806a1ac41a98281046d025604b800d012940ae02f8094a053010424d4875801621d443950279eca25827e9c0011fa5409622e8836a0471a9424c5021871e09dc129501f8d26087280ec4bd02ce2b7280dc26f071e094a80cc4591f3d22be43d88aea02f0e942df83250ace04fa80ac5890b1a1822809c6cf04e60942808c6b70ed61bb2807c0a705ea03c2806c7d70cea1baa805c6a30df540263c883930fd93f5e0008fd6a00f18a429b5005864a0e8a801c0410b2604f2800cfdd11ed3fce4d28970800f001c0008ff307793ffe151831a9ffb207c5764ffb81f605ea41bc7f9106d3fe64c388f89fef207c5cf4ff5808600627f9c1131fd623da7f8c6ab0a5a12827f7c6290c113fb67f286ea9f43001c0008fa09fd7269c4554981934a26027f4c87b132d3f9e2da86089fcb3f744b94fe38d66010c24e4fe192be246a7d0c1131f4217727efc94b1fbb269c46548d18f221fb243fc87f11a13f6e0e580aa9fb30bac172840a9faf1a443758fd59f3a12127e9c5dd1f4612127e8c9771f9f261c4a74fcd867a2e2a7e5c6231f93140c2994fc78ff2095436a86d9106d3f1636c82529ebf189c7af4131885e078a08fc131023e00627e1c11b025600627e0c7990fd9078e31681e29f7f18a42cb4fbd8ec215427ddc653038e03bc0fb4fb9838a3e927dbc7f90ca21d8441a4fb58db609527d9c917112f266c44b4fb192323ebe4c388ac92ff266c4bf4fad8f221eea7d0cfa111553eae3fb88189f53269c48a4fa78db6094a4a2c97f1336245a49fc9b9127d250e4b38944910322044a1498d838a26327d2c631084a07927d1c9151f43269c4a54f618c623d827b1c67b1ec6244a4c6c63313193e7e3fc88309f3b24544d38972931b10cc0f24777931a1dda7cdc8eb134626ba7ccc6cb0df11c0e33e87e88e031c0433e8702936f1b443f4498d936e26e44c64f979eca26a217fc3ab07fe0bfa7cac0c503c93dee3f98f7a9eff10e47bf48b9935a22e27c9c10303e93e462b285b09f1f031c11582cc9f1b1c6c1564f8b864a3e2614a8429081524364d5890c9f0f15cc3044f8588563e0e0928f589f0307940f0842b02793dfe191837e9efb0f340dc4f7b8c3e200a7bcc12d03753dde0e3815f03e93dd6357849e9ee723247b8c9a511a5243e4e18469110b2214487496990e225a433d4f6f904a26fc474c99111d1239e4dc88e69edb03ec00c4f6b838e07da7b4c5670b313d9e113828e931f1ddc402898f135726b44d548bf937222fa460c96711813d964dc89b69ec726944b44f61838a03247afc42f03c9220e44188ba9ebb290405a8a9c83c7071409381e29eb71a1c34181c703ea05840af87ec9eb307140f14f57811606ea7aac5090a95) (ReplayFast.packedGroup 6 0x5c06951179d06013c12b825f1c9e1b3c128913f05da0b3c74c8dcd0d7e12a448f8923134a266c443889f01be000c0d080748fb33a543ec9161222d45f632f8e9ea2c345848bace6122e71e1436686a105121bea8b0d1611d3a3a4c0d3807b111e257c46d91731c9e41ee026807d8d8a41ea03dc07b000201f28b9c7850d9a1a8413986faa2c33a4c36686a122c2393c02691791112223c4d3895f122a236c47d91731cc245dc73984e90f0a1be28b9d175034e013436686a1077a090c19986c10fde3a64739877922e313a437c51618d9a4584730827722cb0e4412951619d26069c8b08001009601f471088890b720e7c4d3891522dd45868b88e9322f2223c4af88fb1112269c48a81a7075a01c41b4839f1c420ef4199916522c144860118484a22f1f6474a917d1c9e3a0c363804f0d42448473091430036008c00f90fd1ce637d474991510a5e12842ba91732302445c25551818b4216a4710917f83563fea8b9c04f06d20e4c8ac8e2111ba16a40c8890922e5448674186c7009e41ac71091430036007c87e8df51d26454407d81a700f62244447890912be24a446d84ab22b216841b487eb02fe006422f80a1224145f674a87d90d9e1a848bdc27322d31e1437d51438d8e417a853c79110121eea59fc7ed073e38823ecce951d2e450c7498b3f1c9e01343ec8e6122f222244d3891522d2429c1448b48a14f13a47398023090a120c80b857b22ee15d428f8e9b1bea3a746cd835506f200e471081ab214d45e63668c8b190e01ec03b8191033a006c01190fd1c4237d473984e90d4a127c24e84bd0ace163c29585b70c1145a60268889111e269c4af891511b6090c36286c11d3a3a648b484e91ce645de0118485202e15ec3f78e9b06aa37d28b4c289203b1dfc38047d9a03a3a4c02681a700f622244d38915111e257c46d88fb0fb238848b483711d3a16e48b75169834e013412183bd17261b1419984e91d3a45863f78e728fb33a4c02681a700f622244d38915111e257c44389a5116223ec448890912a60dbc3ec501d9d2601340d3807b1112269c48a888f12be236c47d86cd06d245a412183bd1c421b141998e9d203a1fbc8b0517586d20dbc8b7916d8b72388259fce930d9a45b4730902104ee3884129804b03220da41c8807b1d3a224444385ab121226944a988b102aa177c56883cb040a2cfa8b6d16d1d2d45ce4a985dca2db45b48b8c2731f4d45be36684bd0fda13a43c88e7322d63a6a8b6ce93034e1b341b491691c420e541cd916d1ce613a480e516d834e008c8b6807d20c7418c48a516d834e322c6438023090a120c2bd807d0aea147c6fa888f1b3603ec4af803911f600641de80a30666102c0ed813ea2d30da474981a7009601ec4448891111e221c4d3890912be269448a895311f622c43ecc3bf077a0ccc8b447d58fb219dc3ea516b8046405a8b4c04b1d26069c1d6807122ca39cc3f78e9d0b56177c8b3c20502a945960a184e922c706e456e47ef8046121480b85751d361a8c3f7516189d239ca8afc277169145760f58dcca287450c74a515b8d9e09cc3c486faa2b31b1c12151578d9e4082835c18f06de41ac03d51558d8e090c255836922a716843f651439d063a4c8a18e4f009e068c8a451519d063a4c0278e9d2282445e48f89a5110e445a8a7c8290d8e42443f586870b421d8c25582cf229b249c8968240a2971c1474c514980f6451e4489145921224a483b51439d263a0c367914304ee40841298e21072216a42e08b5ea2871b3c7498e83009e39840d3807b1122242449491411d3a450c710839f04e6094a8a1ce831d2616a425351418d86169c255513f85de404a89ec2ef04a144ee19983bca2730a1c04a513788be19542f1513592f21baa87fd0ff11b944ce35e836f21ba418489142b585860ad420551319f5224824ccc99911b944be1aa813ca25b257c46d512b830206bc7498df50b5203d487d511d924e447437251298da220a484891278d0e1d8a892c2c70a5e033a891c68d0dd5448664390b0a0fb01ac727806d1d061b1c02f8d5109a2011c0d1907ca23f446c375511d92be25e288dd04512e144667498257097e445e0d1807aa22b1cec34387baa02f1a6c2bc84848603095c16784bf1d2a13ec35b86ed20221bac18082ed06121d9c74f868f1b9a3a5c74d80df1012026c8598d9a9333242449484a88b8713ac82845c18b8217dc2e142fb9d3a01bc36d8c8709d600dc25e864b133206a40d785bf1c4239842ff856f0ace0dcc00c849b01d20a6c05580c11b9a07cc2a881eb05f6405c589499980de1b6c27584bd1d3637d44cc816704e23e9a4ccc64b0b4200dc0c08e9d1c42444c73089991d2a1a9424f85670b7d444e01b82750121266635c878f067a0dcc3eb8999134a23d41de911184ae0242887c791221b1abc344510b80120372882c1810d22136c81b897312f2269c4af8915111e44140d48df5221300b4883c57b090944166a8802300f20bb40248dcca1f343dc87c8152a207012c0a9800500f144061bc90dca1ff24244bd86e6a1fb008400e8d9aa1f712ac0a890f986ce249287bc6c30b5a12aa87ad0c9009e43ce4bc807921e3257c44750ef8dae0ea603184bc874f0e9c1fb83a8a1db00c485050eb80a207ac0a850e98d461bfa873c7bb06521efa872c37104c2090c83086eca1c7)) (q (ReplayFast.packedGroup 6 0x15428b6c37106de45b474e5193922a15ec4d3894b0bc1452e38287229ec71c147b14387870e0e3415a474d8eca1dfc74c86c105b21c148a582450e9a0da440e87e8a3231e643f451898f32102a8c1c6fb0e021a9427951798b421faa0fac1f5214945d61769012a2e71b3c8bd5171870a102a8b7c37921ee4564896d12d124d45a6297849c8fdf069c02686cb04860ef436083331d321fbc3bf8e731ffb1a948b84ae78afe3a6a4cbd13f0fab3a641cec6bf0951076e74a81db073a095c34587d50d9a460437d8e730f0a1a5c74b47d58faa3a741ce89971c9e097c730804d04ae1a2c33880711d063ff43c287011d2613cc8a085a7124e247c4af89a511b6221c4a48ae7230611cc74f81a322ab197c2ef511985ce0adc88bc0a705413ff674e804d0d1619d43388e970d2a3a6c7fe86c91d2645042d38927123e257c4d2899f110e1f5c74e804d06d20de48c48e2100ea007c6fa835520c706ac1ed50218c4a40ea7fec6fb0f121dfc74f8e991d26207c8a085a7124e3fa43e847d5873a265c727825f1cc2013412b868b0ce2322c36587d50df61bfc74b87890efe1a5434b8e9b1ce61e442748e931d063ff446887e90b42193440c84ab07ae0f7448f8355030226946fa8887003e01d24cbc39d04ae1a2c36782530dfe0da488b8e9d20c639848108e21223239cc34b89971d2d44662748e9310623a0a831c6cf20c63a4a88bc6cf073a095c12987d507223a5c7308697222e460473945298a5218223ecc04f22810e7633891550fb23a4c88c8e9d073a393c0269179111e257c46d824306e245d28a8c36904a9446633891550fb23a4c1ce8e4f009a45e4444888f134e257c48a88db04860da48b9916f1cc216e48358e20873b1f6436691550d1645ea1cbc397073a102a3ecd19122a23a0c8aa868b1d261f647399169009e1a2c8c98077003643f429791190939464e33890788fb3013c011869b00ee1f6474d51558ce23a5c34b8e7322aa460474991951d3a464c02682731c9d464e8bc888f12be236c1398e4f04860dc48c951958d9a13a425e91810b72388402582731c9e41ac8c9c2891cc14556741915523231b2c8a84b03839e2c0a8aac04f1d2e1a5474d8e93167e2244484892922823a743ecc7910fb12cfe0d1807a8fb319c4448888f1212257c49488db095645542d085a9167e393a0edce9503b61f628c7c4e90df90ee60c8804b077120c60c886c322c1076e0ed86a104ae20c43669168a31b24244d0483183b61f5474e86a104ae01c46458e83009e1b0c4cb86cf0d92393c74c825f1cc21e143808e9309e64504493891f12be269446d888715ce460c239846b0cda3a7c418865f103e2f728c1c3d707ba060403a801b003e43f46fa852f025a1282573ce9306d209141679183079611cc3368e9f0346197c5735183862e0b1c87e918292d7269c4b5867a9fd3257c4cf49978d42095c8b447d58d42095c365916886b33fa448d41db8faa1b3474b82571d264604739802306b23a740ed8e4f009a097c730918d231e1bec3518e9b0f1e15e480b891b122a257c4d3899711121ea403a833303020f6a8c7c25f1cc23a74362804d00463a5c12b87650f121dfc74f8e992312207c3828075112224244c5874d047a29ca8c6ce9d0d8a3a4c1b4918d0df619fc3518e9b0f1e405c48d895f12da236c4cf867b048a1f4c38282cf103a1d8c74c518d9d3a3a4c3c4877f1d3e406474c881f0cda197c5ee41db8faa0d6474e8257230239cc74986cd1d2e094c128906306d211547309021070638842d581da86b3095c8c08e7300463a4c1ac8e4f009a097c7309177122a269c4449183834601d21acc6cd04ae094c1ac8250a3031b34274915b8d4a1bfa0edc1910096322c643802300ea222444389a7134a24544589017090612140a98e9b0a3e15d42bd80f31b3637d401c8355003204fc05181db0815418e12b825104a6069c89f82ed1b9a01248318e991d3a456c74f9019103e2af21acce931916321c1c8839f072e398471081a700963f641ac90638d4a1a8c7398e9b0773008c80b906300e90d667308e2100963a4c0d386cd04ae01c437d86ff061613a4739802313be2a0c03a81b70772222453189a706b2245480b8e9a8fab3a0c74b8257222e39848c18e4f0faa1a1433e86c90d963a6438291812317068c749518983023a7474c8e9719160f6c1ee846f08e611ac74f8831032a207c6fa83551d3620543ff8be2a3033a74363804f1d264504490891f134e26944b588870cf601d43c78023003e3a6c7398df522a7164c1aa87c08fab3a5c74981a304ae460c72786c7009e454c74e91410b4e249c48f895f134a26244cf888700ea008c73986a50df61d943c4877f1d3e3a64382881f0faa08f43a65153a306393c3638ffd009e454c03a801f1bea46042558921124e269c4af896b1312452c3f4918900461bec3528e72a31320743b2877f1d32461e382874aa2a7222444889a7121225ac494914b22a612aa7fec1a306d2013c8b08e2107263a748a0891f134a221c03a8023003e39cc6fa86a503561bec3c4877f1d3e3a6480c8ffca2c3013c2d484ab123e24944d28987110e22cc8b05185924241da8a5c6810f1a1bec33d877f2295460e02786cf2042094c710836907223a7487b85ad123e24944d28987110e22cc749819122c301d4002815281a7) (ReplayFast.packedGroup 6 0x1dfc3c28e991d2e0b64382866b0489460e74181db09a23a4a8bbc9a712f921ee43d8244a2e71dfc2a745538a0618222a7c54f0bf2154a8b0c69b0afe1ea28a4c1e902ed41ae12f8371206a01f280cc0df17af269444d4985933626124c1ce8303b612fc74a8e9309a2130c6a88e73006e0a2c04848fd8066024a335c74f11ba24244c546478c8e19aa3f7c1eb01c11d36004814e877326e447e83ea84ef22cc4c3888c83b73a540ed82770fde01a46e680631aa201b4710806f1c9e1b340238e9305124604739906b096e1d3474e83790b560ee437d87890efe3a7c74c881f172e40645eb474d851245243c28e970d2e45dc48d8915134e257c46a898312da1d328a4c28907721bea835c28919161bfc38090e90d421e2474d8e971d3e1ffc2bc8bc1177218ac40947ef80da018c0378d51008e393c730825f1c42063c1b78ae70ce21b143608e9d1d321dfc7498ffd1ce6008c03c8889111e269c4af891511b623ec3f74ffd8d9a3ff2573c25f20d509de0ed80471d2a321c741914904ee017c030805d051a38847278dcd0d8e46dc74985a9095624944c388b303d606340aa836907ba11ac0f88aca931306742be85dc84ef3a540ed8d51231609dc4ef48318f221f9a13bc1811d0609dc72786c71aa24524023883102ca058c0d58e931bea007c03a8891121224a44a99141073a12ac74e8e99237a1fac74d88290afa3a7c32f85e09063060474182771c9e1b1c8a480471c423a4c2d484ab124e247c4af89a511b6252414488311d3a0de48aa82451d3e0b3c2398789063920c674986cb23061e248aa8e9e85ef1a943518ae71ce509de6a89149008e01ac4c4806b1c423a4c0338dcd229209dc3678e83008e16a40c88c8b190e45cc8b080031bea20c41ed83dd049e0d1c1a7844f059e102c17b8e99234f469c1ce483186d20e444188e9ca2e7322c64380751122242449490f7073a3a7474c839107b60f741278421089e0bdc2058347065237d43f685a122c1262613b86cf1d06460c7108d511d26060413b8988a2c3007c8b08074a29345248b98e6100be388474991d78326277a8b9c081152545267308e83008e354474991491c9e097c8b991d71c41476e23191d986660f028ebd07d1d2545ce2d49172a3ab242445a51499d0635448a48e9300d638842d480670d9e39840d3827323061dfc572864b0aa545ee24286710951458644889091252129a8a4ce83008e06e40358e4f1cc2354412f8181229143e62d6837321f126263b283b90b521b3c8bd877f1d2e3a6435f870522c212ac1b48927049e257c4c4510ba216053a8e9c69b23a315fc242517384be45ca1dcc6a50d4639cc1dc8e9aa2e71b1c8b991cf86de45628e6cfb12381472e019808ea353247c4d289490bb93f367498e731bea15ec7308e9b06c6166c7e6514586d2265a2cfc59f1d35265e02d914522b1076e0ed8d511d2a46a44cb518d80fa1e3c3eb918d11b947260d48092a35313b4549459f86c646a22cdc59b0bde167a8e3c57b005a17744a58951134e257c48a899f090a19d43eb519780b6465a8ddc07d228b451446e499783b6354474a8997051a46ec0c08e93011a00cc8e2c1991be946fe0cc8e92a3773a540ed8d51132e46ec2778e73237e06b44ef51bf9d263a540ed8d51051a3a0c71080590b5246fc36384ab1242269c48a88731156470c046801b006600c46fa8d9b01ea15ec005810f015e12028e1c5a900b212ac48f89a5129224844d388ab035e44ac6fa80f5005a15ec08781ff0bb146fe7418e931c4216a402c8e9503b635441468e4f237e1b3c12981af06d20e446fa8e9d01ea43e28e0c02901ea15ec0e7810ea37f3a0c7498e210b523a540ed8d51051a393c36782530722170457251bd8b42169c74e86cb11a146ee1468c87012200dc01980311ce637d46cd8e930af6073c54591b513e546de0f5912a932f39848db8996a37300cc0cb8df4a36f06947495173a25a12aa4cbce611d06265c345828b152613bc7498e730d2e3a5c8b98e4f00b61e1437d86cb1d3a0dc42d38fe91c422abc539816713bd469e06f90e31245265e64391a71b36265c7108a9309de3a4c73989df035237d40e7857b13fe2a9c8dac62d03c146ce35191af8d961bea8d6c5ff0bf216ea4cbd1a71b363984741814300b20a2c4cb8e4f0d8e0dbc54984ef1d2639cc2d48029095624844d389150906405c28f8e9b1d2e1a8c3c286fb0d960e9c2e08b96932f3a0c14580590d9e094c1b48e930b52265c8ba89251b9a261c0f588b302a9469e7308e830062469c12b91ad1c9e024404684ef1d2639cc8d78e21035237d401691b18af612148c2c915134e016c8c251af8d8e016c1b785a90956249c492895f130e236c459824502aa0b3c0f481eb214a37328d6ce83234e095c01886cf04a63a4c8d68e21073e3a742d3808d02ce2aba8d6ce83234e3a4c367825704a2094c22a8369234a39cc018814300b216a48d18df5155e46b405080190c9603fc2de51ad8286321c6e681f103d628728d5c1f103d62b2a8d4c33d1709469e1458a2ea34b1b3c13c915b89de456a8d1c02d0af603d42428153122646864d288b0a33f19c48cec36f0485466e29784a0a2d300f48b44fe98cea19c42d690f706e6249c7f487d693132624167874ea3330d3c1a3840aa32f4504896807ca28f451c03c51958a06))) (q (q (ReplayFast.packedGroup 6 0x3a0c27c85a9168923ee0ed88fb1c9e1af4448888f1212257c49488db21ba0da446886d722ca3a0a47dc6d907222342180ce931aa2076c36f8e61034e47c41808e4f051e1af402688fb22763a7436b9126a277354402681db0d7a3a4c0d3807d06e2439446e88d30eca24244d2897b110e23d48918079077e44ec74b512783b63a4c8798e7323ee1ca2879c02321e640da47dcd510602393c02681db0d7a47c47498e61034e37d48b38891111e24244af897b11b640dc03e8e731d3a1b5c47d4301a3e247cc0368e931aa239840d381db0dbe322c64386db097a13ec8938e9d0d720c040248dcd05da151c2a2853f04aa3a641cd839523f637d486291f8a3f747cc8f886db00da354418080491b9a0bb412a839507360da42a38e990a7e15140ed91271d3a1ae436f84bd09f63a4c73081a7000e47e629691f792f245464af888f00f514b60ed8c8b190e1bac89186ed20221a3c74b87651d3e3a6c88c880923ea102c29682c50e7d001e6458c870aea001c19e90151d350c067498d511cc2069c03d81db224e3a7435c86df23e247cc03686db097a13ec6a88c8b190e222444889a7121222544bd89a10dd6448c37686750d161a3c74b87651d361f4c74c90111d3e20248598d9b060243f407d80410b2600647f884a10132142c28680bb23ea0a8c2a2873b0e1202aa180cd511d26076c73081a723e247cc03686db097a1b7c893889112123a7435c89a112f61bac33a91231d2e1bb43b287d31d32454444389a5113606ec4e489e306021d1c4e647d385de1c1c12a876306d220743e951f58f2618240818572a2a3207432887d3204a4542859c2c7216547ce7498d511cc2069c0ed86df1c42012c45a8e9d224e393c14786bd06de47ac89988dd11a63a5c48489a512f6221c47a86ed00f20efc3b2913ba1fa118c163831e916b16ac45a51279aa23a4c73081a700f6076c36f91f100de1b6c25e84fb1d26354473081a7112224244bd88fb0ce21adc3778e990eca0bbc84e91f3224d23ee447895f11f62244484897b03b61bac891868b0d1e3a5c74d8791221e1c1c74c90111d3e20243f6913b0f7947ce0ed87dd10521d7474f906d0ede1aac74b5127a24e1f9a862c58f21891ca602081db0dd6448c345868f1d2e3a6c3c88593221e128439487baa3e33a4c6a88e61034e3a0c02791df00f522d61b9818f201a242445a500d8d7240328f7c68f0dd547b636d84bca3d71af48ce51e99d2e44663849118a33700f48cd51e7a036479612686d505da153a8a6c39d05b245328f1c8290fcd4786035839f21391f5617787d4a337076c35d90c922461a2c8cd8e96a2770da489d51df9122242449481db23bb1aec254500d92f6268480651a583b6139c7d3905b06d246947108909032222d644888b5220546f60208018a36f19cc37451a5934225ec0ed836907223a7435c900c84ef012c8b382770489400e81b86eb1ce61a3c74d8355200546367d383911d3a16ac5af5167803e067403c51658b5212aa8a9c06d097944461cf8fa6a15b01340258e4f1c42416e1c78fa6a03b1a3c8644e958f221abc8a94bd38db245924bed05b11351d2e44890ad0dd10bde8568890848b03d40c3815283b73a54122874b12fa3544146918103b612fc03188fd0d9a43a42cd8e930dfe37d417b86a11d2e3a6c3808c8b0f123a7c3ff8bd51026189432f8bd291fb06bc47e497d9d2a09140ed901d230225f280ec74b05123a527e6c5450c112de603685b9097921ee145887a93073a6c7308df506c6166c19e8b788e9739844c18e4f048a3a5436681db097e1d2c03184bd22da463480e916723021bfc7e6911100662cf40498167074d459e74a828b0e9540767308e93231a3a6c12281db097e3a54366874b00c612f44c18e4f22da16842dc8e21234a1a9473985792222459c3608e9905164072888c74b231a3a543528fcd006609140ed84bf00c644428b3c19300ae090c46e88d311b224244d2898712a623d445985db22ce0efa8d2c2451d2a1b340ed84bf0e960a2c37f518d9d2a09143a586cd03b612fc14590e8a317164c24f504d8082127c24e858f0aa51d2e6a8874b03b63a54352897d9ce61374749474b9cc23544122874b00da38844c18e4f06de01a46e6825f009a3a5436681db097e1be43b2877f0f0a3a6474b86c105b21c1433582428e97260c7278e611aa2097c0268e95048a1b340ed84bf097a16848b6874b1d36413474e85b91d26388426e8e730d4a3ff43b2877f0f121e1474c8e9f1d2e1b0438287ff0d2a090c0c288d51bea269c020897d093a1434390504d84be0134362918c8e9709140ed84bf1d2a1b3425e864b1cc2260c727916d0b42354412f804d1916321c35186f90eca1dfc3c487851d323a7c74b86c10e0a090c46e890913161d3c3a582d9103e373474e853f0b7216cc7498e210c1213740c28e731bea16348264983848a076c25f8e950d9a01bc4c191a504f21bfc3518fcd230700cc04849839aa23a4c1228e9503b613747398273230121ee3bf86fc848b260c0238e831d2a460c6a8805f00c201747108e4f1b9a1b1c12286c90d963a6474e82d90b5a0de443d424583b63a548c18d51048a0a34741915b1ce6130c74942459306460c6a880611c9e017c7108e6106de3a0c4c191831aa2018472786c700ba373402381db097e3a5414587010eca) (ReplayFast.packedGroup 6 0x1abc01b84a102a20da41cd839502b21f5c00c86750f1a1b943b280ab063a0c642389081081502ae283824b05de0b941768689015614bc3874151808e095c03081509343011c03081db1d26133c35d893b10e63a742d39141124e247c4af89a512f2267c4a486eb203a1bb489185df22aa19d43458e9b0eca3a5c32b8e9f0fa21f5c404881d06d221a4129824d0d060c0c39d49899d2639846fa81db0d7626847278261131238842d481849313076c7498e611342393c1308ad103b61aec6fa84cf1cc2268472782611aa239cc6438fc5134a25c4375901d0dda448c3458e9b0eca3a5c89d8d9b039e26248da8ac29f8b076c35d90649343076c73084cf1bea1aec023806113423a7436c8fc51c4216a42558925130e22cc122836904e2094a7e2cdf51cc2268474e804700c209c44394d51805a40dc7ce82549343076c26785a72282249c48f895f134a25e44a485dd0af639cc4d08e2101ea43e24d0c047006e15d4030808d1313011c01b81db0d76321c12b919b2246366c74b81cf1fe243344e2493b84e2011a47dc26100fa22d683086ea91570ad40be488f8ece3a5a439c39f1f891f4e85c81f08e87446c374452d83b61aec49284a8808f076c6a8804704ae09ac730852d009e42b4741452d808e095c6a881db04d639841318e4f0a5a01bc5e98e9d1d26416c71085ab09ce1b6c12882ed1b9a3e9c1c48c8703e207ac58c84af163d14b66a88e930346076c74186bb1aa2134c29685a10956248c4cd889f123e2694443804704c6393c1358e6104ae1f4c03580670b82373403a874300061f5616780de8fa7076c6a8804704c6393c1358e6104ae2f4c2e0838f23cd14b60ed8d511d06134c02382631c9e09ac73082570a5a0e3c035917f049a37d43ea801f123e248c4d2899b110e227c3e9818100e91f4e0ed8d51008e098c727825700d609ac730838f049a0bb46e682cf02f207a4070452d83b6354474184d30d76011c1318e4f1c4214b40338dcd1d2606442d484ab123e26940f5888721f6001403a474387221b64127452d9c42076c6a88e8309a6011c1318e4f04d6398412b86df17a63a742d684f9177914a632983018a06152a17bc25304a20e0c7ec42778c621d0a0f7c91f134a221c03a4151a3ca094a023cd5103b6011c2738e92822726b449d40479aa209dc727804d03b609dc72786bd02a207bc7498d51022637d40238e210b6a16dc17b8e730a5225e44af888f167d0bde0ed81a321e5011e0898df51aa23a4c02382771c9e076c35e819121e639cc17b86eb0dda448c345868f0eca3a5c74d913b21fa01e4447895f11b6440474a8e9c85ef3544749819123ed044e6a88e9303de011c0a882771c9e076c35e85a1033a459c448890912a625ec4d085df0dd61bb432b86750eca044c71085b91d3a1f4440e88411d3e11cc43541139aa23a4c0f782771c9e076c0ce9167112224242d0895313123a6c447895f11b6177c8808e9d022645f213bc151008e07bc2d08e931aa209bc8d2411383221e440ed801f22ce09dc07a888911220da44d3890921222454455897b1d321adc12a8e7302263a5c34687670dd1044e35790a7101215d485f833302250956348910682a307bc2d08e931aa2076c36f8e8309f21aec02784ab124e247c4af89a512f2221c80e91671d3637d486490370d1639cc020918a808f07bc2d08e931aa2076c73081a705ee0544023804d009601247278e211b9a1b6c2dc82ed1d3a09541b4900d1212224403d41519cc20bdc7498d51034e076c0f78151060216d42dc85b71d3a1ae48798e7323ee14a602081db1916321c37591230d161a3c74b8e9b0b2612847f88528860307bc7498e6105ee35440d384af22c5054673082f71d2635440d381db03de16846fa91671122223c484895f12a625ec4d088db1312177c74d865702a216e42db806d1d3a1ae403e900d0dd6448c3768e4f06d219d474b87651f4e1b6c12a87d10fa60c1c81288411d3e2024434415183de16847498d511cc2069c0ed8df522ce221c4d288b1111e257c46d82f71c4222d48f5827701ea3a74727836902a201bc84e82ed22b90bde7498d51034e076c0f785a10dbe3a0c27c86bb009e12ac8798927123e39cc4af89a512f2221c375912300f21a2c74b916921f907be7498d5103b60c0447d82f71d3a1ae40f781ab01f614b4036912722fe393c1b4804d04862374484897b200514b60ed82f71d3a3a4c36f8e8309f2169c5de41ef85ee3a7447d83011d2635446fa907d1d06449c727804d03b635447498df5033a0bdc74e86b921e639cc8b38891121225ec375868b22463a5c37687650d1e3a6c89d8d9b111e257c46d830111f641f474191271c9e0904167824306d222244d3887300da007c6458c87231a05ec0bc80f30202040c329800b013637342a3853f03de3a64304858d0a5946366cd8df5190e073c51783d513fe0c6c16281dea277076c163852f21661cf4404870720233a7c8088e98a24f09bc82d507d809e450482e916685ef23ec1808e9307260bdc6fa907d22fd0bde18088fb07263a4c6a881db224e3a0c36b806d11a2406c74d8e4f0d1e1af402686eb05ee459a893c04f23be459a47dce211aa23a4c0c883010096449c727807b03b61af4448888f1212257c4bd88db0dd644043478e9d11f63a6a893ce930602076c36f826f231a)) (q (ReplayFast.packedGroup 6 0x11c0c284eb1ce612fc7498c89190a06bc0438df501ea15ec74a802d1236244c48c895f134a261c4bc886f116222b400591c1021e02646cd81cd03a60744065809d1b9a0dd41638e9686eb015c05581db0d7a076c02384eb1ce61a4425f85471d32027e3b386e4813b015c0f590eb013e02740a785a50b460dd41bb889b8bd60fac482895a830b3a4c0238185035e37d417580570156018c1cbc28701210bae02380370062095473991cd1b35095602381db003600dc73984db04a90b963a786730dcd061689c804682ab1a4426d91a282a7011c7108e4f00ae02ac03181db0d7a3984071826106de12fc86e88d511ba234c46c89a7121226944c3889512a623d44598e930326136c1df83bd1ce60ccc01b82e5030a05540a98df501e60014004820503fa176c2ba849b027e143405c80190182366a172c2e5008d038e7498e210156011c0ed8e610326038c72786bd04c20dbc86e88dd1212254c4bd90370dd639cc34584eb0b8615d42ee82e58b4216ac8778e9c81c7388402380ab00c6321c36d827104a20bac1768dcd1fd2038c25e903103d62c62071cfe901561b6c023806304e209441768dcd05d60b3c7d383691d2638847308193010e13ac73982e51d3a0e942d5832b003202640f581551166261c45080e285cb076c34880ab0db6011c031827104a20bbc74c86b705da373417282cf1f4e0da47498e210326322c64383971fe61b944b889a503d6226a7f9c1db0eca1d9c3b58e971d3e0b14238831e9137226c458874d8e9a038a7f4c0ab0db6011c031827104a20bb41758e931cc237347108193190e46aa74ac02d04a9253e35c88b5220102ae0558e93238a011c74a8e2103b602ac0c08c87006603ec4a7868b0d1e1a343488e9b1d2e39cc2c9813909423fc42978f80929f3a5471080fb008e00cc02f81db1d063a4c267894f015606048068f889f4b17b47c5c5f10a993e2635d90611fe6432274ace93031a02aa3b7c6ab22d111be3b28047050e017c04680310022076c6458c8702f605dc1c583851f123a54239846f1d3e102c3b791e89d2b3a541ef4f899bea366c0e78c8703ee17b40f089fe9d2b0c747c4831e97a711547c549a1806e023a45dc8bb07d624164b38904929f393c4a789a0960707ac06e49a1808e37d40198061015606044d04a23866604f24a7d1bf0155247e030827517a5167e48488dc868f20a43f540ab8156076c74186bb008e3a4c2678347035e06a47308e210b5212ac493895f11b6167c727872984c247aa2cfc04700c2076c74186bb1d26133c0558347035238842d484ab124a261c45982710b3e1b64129825106d20bb48ae81548b3f011c13880611d26076c74184cf01560d1c0d48e210b521aec255891f134a25242ee85750bbe24944c388b3124e257c4bc81af1cc200cc36f8c871d3a17041b98fe902aa1b940f481eb03fe1d946e682ed04a20c74852809113f219f47d284a109e10d1e0ed8e831d26133c02380ab00661aec36f8c8b190e288c56e84f10b3e253c71085a909562b94493891f0b82257c4d28e9512f2252474d87290bba1a3c12b85750dca02343b2801500ba04f4581834707ba0c7c18e838d1f11253e2cf80470066253a2cfc1db099e398413091971d3a167c394c1db099e1aec864901d22461ca43458e9b1d2e1b442c990a720214186469891f048612ac1b485a102f5403612b808c9447011c7278061144602aa801c1eb013603727e2c06104e2024a581cdcd1c42321c23591aa944700cc4d0c271011926260788315214a0c74053824b8f0e0b32055c1db1d063a4c267824b1c9e02ac6fa86bb008e26240d68e21238616a48958e730956247c49289a5130e252445985dd0bbe09142ba857d040a0de474d8e9d0d5e1e443e083d1150526260ed8e831d26133c0558df50d76011c36f8add09e2262471085a90956247c49289a5130e252445985df048a0a1c1b483dd08e645f24c4c047006e253e02f88f9850e0232447c1cf017121c628185368fa31b448f1478da0c21ba22cfc15103b514b634890a8849702ac6fa81db1d061aec023806104ea2f4c74e8e93099e169c8a08927123e24944af89a5130e25e44cf8949116617742ba857d0af63a6c73986af0a5a092c0d685c1155d14b61b4838f048a3882125c04704ea01845e98e9d03b6094c34286d51d32092c74f87bb07ba2174404888f15d1092e3b5881f0dca19d43e840ab9d0602ac72781db1cc209846fa859f04963a6c1b1833d1445092e0ed86bb1bea3a4c26782611aa239cc8cb8e9d0d5e1e4412586ed22461d9474b878d0a5a261c47c894f0bc2195c32f8e9f10121ef48ed886c8f1b076c74984cf0d76448c74b80471bea35447398037190e15d48cd8ff11b360784820424b83b6092c749459f9312076c73082611d26133c6fa8f570b3e011c0ed86bb1bea3a4c2678d511ce600dc357849f10e245a474b878d224521c66fa8c871b3646d4581478d83b6092e26781518d7621c2055ce831312076c7308e93099e37d435d804700c202ac71080f50b5243e42558e9d123e249436c89a5130e252445985dd048a15d42be857b06d23a6c73982530d5e00dc045849e8157011c0308e831312076c74984cf1bea1aec6458c871342095c4398e9d0b4e4504493891f12be26944bc899f129217748aa85750afa15ec74f8e9b1ce6) (q (ReplayFast.packedGroup 6 0xe8a003c275000e3a0c055805b1c9e011c04e805f03b6095c08780551b9a023400782ed049a05c40784275800e3a0c055805b1c9e011c04e805f03b6095c08780551b9a321c0468011006600c40bd8df51b360e3c7308197039e074c36a909703c22b0a0edc10f008e027402f82fb011a076c13a84bf000e3a0c1bb85a1008e00dc739869105d50dde17d810f000e3a0c055805b1c9e011c04e805f011a0044019817b1bea0e3c730819713910bee0038e830156016c49d8e4e85eb06944ef42eb8d76447c2524275813a001c74180ab00b6393c087804703ef09c4815410f800e3a0c055805b1c9e01546e68047013a017c64381a91d2637d4087825710e63a740e982ed0b4e1b54126816702be432c85285ed1b3607840e789f8830b055c00c410f800e3a0c055805b1c9e027402381db1d26133c02a8dcd0d76017c087808b10e63a742d384a5124e257c4bc899f219219d43eb836905da0932087c04703b6001c74180ab00b6393c04e81a91bea3a4c35d84cf1aa239cc01b805f04e20242003c007008e027413a810f1cc1038e5eb8912800f038c749800703024714023803306ed038e0ed804701c613ac73986911d2612fc72786bd000e06046a890371bea25cc4d38915021e39840c2800105d60dd2087ce93034a001a071ce4f01c6398417a8e9303b61af4023809d00be168c73984db1aa237d414388fc81c7001c0c08047013a017c8dc808e800f011c00386db03a602740fb804700be001c36d84bd1d2616dc64381db1916038c12b839f1f4e15441ca8167073617c4281810f012622ac73980331b36078426d8df5039e2b02071c1db03ee001c0238e9301c6043c73984db04e22b32087c1f7013a011c02f89a081c7076c04e86db16f23a7435c804700be12f474985b7190e322c0b38fb5220a39cc08782fa800f07dc0038e9301c639842ee8047013a06b402f8c8703b6095c04988fd006e00c46fa8e731b3615ec26d81cf15b646d456045dd808e02740d681db03ee168c73984db050e2b322d1c047013a16260d6805f006e0f7e143809281c7027474981db1c9e1af4023805f04c2038c0478037006639cc6fa825589b63542071d16d013a3a4c2db8c87008e076c64581a902ce09540878e7309b6038a12acdf5075a3a6c1b1833d16fd001e74981f7008e027402f84bd0da63a6433e90ef1d3a076c72786bd190e001c26d8e73006e127428183df1b9a154402982d90c8a194412a8e6104c20dc403e88dd11a624244d2897b131623d41df846305ca1d943b5886b1d3d0f7e023809d00be12f433e8037093a140c2e18629190e322c2a2810f0c12431474d81031bea0064050808f1b3606b47308363236a0cf40e78afc800f07dc023809d00be12f43698e9921de3a740ed86bd190e001c6e6805304aa3984130837111f6439403e868f0d1a0f7c3b2876b11a63a6c74b86450ca23a7c4d2880911ea21a423183be84ab017c0d68287012600440bd8177071642c2003c1f7008e027402f84bd0cfa43bc74e81db0d7a151429f83df0b123984130837111f61bac4b989a7122a001c047803304aa37d2003c1db04c2027402381a901c637d473980070b8516260d68adc87bf321c02381db19161a3c3488e9b021e39ca1a7c1ad050e40aa17ac09d008e076c12b8261205606b473041f7808e027402f8c87069e393c36d82f5006603ec0d48019095e42d485c865301ce07da13ac27520b50e7e023809d00be095c89e42f5808e3a4c1a78e4f0db60bd40ed84eb1ce612fc6fa857b1d2a24544d3894b0bba16841ef8e931ce637d42bd809d008e076c35c86b71d3a3a6448f91e1073e1d844c1846f8f221fc21efc1db1d2a246c4af89790db61a44023809d00be321c6458d510dca095c7d38251072a0bbc7ec8ff31d31061604e80fb008e00cc0ed869103090d3e25f80471d2613ac73980e303b60bd4348809d00be12bc1a7803301f642d41bb837500a642f46e64377808e027402f900c86eb1af445a8242869f12bc25f81db008e13ac73986910d7a3a4c6fa8e951236257c4bc86e51aa2098473080e308de027217ac2eb1c9e027402383691f4e022c02f8fb50db612bc0bc90b91f750bae02384eb1ce63a4c25f84af03b61af41b48047013a017c071817b002203ec6fa900d1aa1038e0ed86bd013a011c0d481ad1bea39841308d50813b011c04e8e2101c601640288e831b9a1b6c0e9c06104e20bb412841d18be21542071c0e31d25043e01b86af0b8612742c685890aa5038e023810f01c6076c26d8e73006e027425f815584e2054e0308090821f3a4c710818d03b6388408780511b9a0274023827500c2016474186db04a2322c6438fa707060e2417a840b06d2247c74e85ab02aa025425f84eb02a639cc6fa86911fa60d3c2ba813b084a0f7a0aac09d008e09d4710810f00b23a0c7d3836900c2247c74e85ab035e37d4175809102a7076c35c8047097e13ac8e38e72821f38840c68e21008e027413a80ab00c21b6c128810f02a6373464381eb0fa62b2a0a9c2ed0139043e04e804704ea02ac7d3836900c2247c74e8e210b56076c0d78df502aa39cc2759112813b3884749818d008e38847278153021e37d4019809d00ae02ac03188f8830b121480b8575225e3a6a087c0570156011c749809d00c6011c14382eb011902760ed80570156) (ReplayFast.packedGroup 6 0x9c44c784bd21de323433e849d0a063a542a8865307dd3a561d38dd51b8637141bc8a7287df00dc08784bd21de323433e849f093a18a428185510bee19443228271050e00dc1f78a6f80323f6c1f88a6f1d053a4e71184e11c4929be0f28a6e9d070e9c50b8a0d14421f3473689a11cb10fbe1438271023604141f781e714de2872739cdf909c237da537c3a71c9e39844d08a6f03fe27ba730c1eb1c31393e0f58e1a93430dbc1b88e2c85cb1464241410f9c9e017c1728159021e00cc01880371341393e02f82e502b2043c01b89a5000d2d1e4378912951b00444ce42e585ca001c0878011006e00c45a3803313432a347d28add133607842cb8a8f13e62a2c2e38d9d039e37da172c10f0022017c4ce805f191a47b417d8007021e004401b8b4705ca2a8c4d04b4780be37345a382fb23da2674172c05f035a398c1728ea09c43364c28c8e4a9beb3e746a84b47968e3a1c26b8e709b9b138426a8e769b373544348802d1fa9043e02f80910516043a49bc93712f1354634886e8991b1b4c25e4c8b9ba2132c6e5410f9916043c02f80911336001c4c782871342398a645c10f00be001c25e86d3154626640d683de9913373c2708dd0990f39442708e529333398c4cc8e64990b44b441a4b7f8a3240f25bcce85033e37ca5a3c4cb098239da58cce5123763aa257ec0fb13392b762fb85ff0a992b6e32e8b46959b03ec85a817b08ae2b2e3248f6a9587189c0f0498f931e3a142658ea095831df43804aa3a07619140e849b98a9e26b617789a78daa0942087c05f021e02424d2c9a51d0a130473a49a589aa132473849a39bda073c6c942e59ca20984172410f821e410a4cfc65308be3daa172cdcf1d423944754805305ca01f24cec17702f6115c335c6531ed5043e08781a904ae017c003828b04e219ac6e78ea11ca2014c35e82e5048601f41b48ea902fe43bc329854d1323142c00c42e58d7a014c46d890305ca3a1426584a885cb3dc44b888d7130a1af425e86d305ca3a92335c0070cba19ac4cd899109922a3a335c4bd0da6006428585510ca619ac0bf4991800e19744cd89911d0d19ae1b480070cba0eb425e82fb0d6a1b4c02380190a163f6c2a885f70bda19143358597133237e473b857b1545266632e899189c22a3a335c65d0ede2a3c2708dd11ca63abc756805304860b643b487050cd5263e27084c91d0d056636684bc821f05640ab80f30352095c003828b04e2263c0878ded1bee37c46e08df900a6197434884d7151e23ec4cd82fb1c01043e02f8007021e3a847288dcf1cea014c35e869109ae00b450888fb1d5243bc742882f1332248412080d910e9043e003865d021e128c264899c821f001c087899f1cee1354534410f800e13840878a69097a0bec35a82551cfe0dc4725498f84e20a2c0ac81570202072412b8007131e128c055854f1322266c4d18ea11ca2323435d84cb06e220bc754892914222a3c368859f040a19841208a791d560b3c189847108da20a4205870d0ec5268e26489a18cba2a3a4c8c00713223a842658a6893231324534498f80be263c4cf89911ca23a141b882fb1d512646003865d09c226424cfce531d0e0dc417d8eb2932326444ceca8f133740ec3228f8a9323017c25e867d093a170c314903b151d263e003898f1d4239447428dcf00a61af425e82430da6235c7b88ea5130a25c4172c76d05b20b924c7c0070cba29a42708e87097a29bc33e866e930f1b448a74983830e468a1ecc0fb07b10bde13782f692f7016487d496f8d7a43924b6c04d21c1259e26990f492cb1fcc4c7495f838a3e0247dc6bd11f5257635f914c92b701348354959833247024abc2612265255620e8f8c92a700c447c4951899e407243dc6c910f524ee02b919e926b016c8b7493180b6473a497c0fd210524ae3f9902e924f18c47ca48078fe6201a0ecc1bf03b1246e1d78f7e83db07040f648218fea2082413c7f5104d208e3fa882290071fcc40148058fe62012412c7f51049244626d8e9491e7244447948bd922222f248ac96712c924264b3893090fb242443e48a39212228a44cc90911312246484889090f3257c43c490592be2542481c95f124d24064c8892e81f3268c07c48eb934623aa456c9ad115922964d688a490ef26b443b48ff935a24aa458c9b9116123b64dc88ec91bb261c4ce48c7930e231a469c99b126923164cd88c4912b269c44a486f934a21ba33dc96f0cf522d64b6867a8bd725742f548b392b217aa458c9550bd522b64ab85ea87d724041f548a792060faa452c8ff07d503e645380f890ef229407c400b90ee002a437c86f001521e643c800a90fb21f400548ab90121aa488a489f838a46d21cec055073921ce313908a906b016c8ac47d989a21f62419c7f921a920be02d907685031fdc140481b84ce40e240cc7f91031205e035901a902b019c8074813838a3d7a082c1c902091e763fd879c8fa71fe4417476b8ff220ca3b0c7f91069077e0e281de83c307140f041e7838a079a387c7fd0e1d17763fb88168b471fdc40a44a58fee204a0f9c1c703e507e60e381f883e3071c0f8439f8fee206a1cac41f1ef50dde035887285f71b5c5bc42eb80d6455a13ac06722e903563fc80d483b701bc7da410f9c9a39c435e82548157015402d8dc4813b090446b899b113e037a023c3ff07f2))))) (q (q (q (ReplayFast.packedGroup 6 0x33c385830f056a117c3b14b79850e020c045808904ae12fc0038b791cbe392435d882f132e41141b4897102f6005c8928c891ccd2de612b84bf000e2de47268e5100aa1aec254904512e2254437791231cae1d943ba8e552166202472d4b798106022c0448257097e001c13c8b791d0a20bc4cb904506d225c40bd8017224a3a8c644c68d0ee21ba25bcc0830116022412b84bf000e32241b4817b002e03ec727912516f2067c6fd882f2236448a644c05306ea090c644868f11b63dc44818971105e1bbc74687650eea42cc4048e909c9f022c4ef4c8980a60dd4121868d11b63a24481882e931f0bd4143810f0106022c0448257097e13ac4c78e4915fa266673286bd1331263e12b800713be263c0d28ea0931f263c0d28e50931f014c35e898f1cea1a44578836902f61bac00b80fb12e62d1c6fb8fa9005a40f24c7c053033e263c578836902f603ec4ce498f931e37c41b48ffa990f188c2984b478a1a145c06782c71d45263e1ba898f0d1e39f24c7c6bd06ea090c345868d1ee239e44b882c70dde1d943b687751cf63a0438388090e750bd6143810f0116095c25f898f05ea2d1a5bfd13113490bd625f825701160bd45bf4b479cbe39245a38d9496ff3a147288d9d168f014c04d882f132e248c1b490e302f207a406e498f850e043c041808b000e13ac4c74af18d220dd249bc7750cb6158449b86ee931f263c57e899d933a37dc0d28dee933b065c0cc8e62931f267407980fb02062bc44c78ded1b1e37e4029809b00522d1a4c7caf1005a2dfc7288d9d1d42014c4c74b7f95e215ec4eb85970c4219744ed4af19b2e39d46f881cf0cba271456189da81c7037c0718480934b00a45bf47d18f221f42087c10f1525263e04d8b46930b3a5c72782611cc1235e7128e191c52014c16c876d0482235c7b8898512e246dc3a7400b8016037a4c5c03705ff1a9424e42798d7a1b1c743410f85fe001c13c810f1912373c58984c91b9509e64d2803700c247b40498279131d0f7e36586fe821f0bfc087800707be263c4d286a51315228e45189389317001c578898e87bf269401b806307bd043e00389a5021e0bfc4c5806321de05641d38e93190e39cc1b78e9503163fa60f58ac4977707c422b845b049928462128f5887df11440f842ff85fe28446e5810f1b86373c2d483ef17753f56254911b0ddd38b671185a71c593f4e2558f8b924a3f3c2ef4a1185fe0fbc0878a11000d3a0e22b81f0977b0dbc4cb4b918aa2140c58bc0a50199266672e8def1cca09547314397864e041217fc10f07de2ef40318c8d23da056487782ff000e2a8c74a899900c600c41cb4999874e26645c88b1714d239425decbbd1b9d0fbe00383ef1349322e3be86f8961f0dbc50643ef800e0fbc7418b0f19153a0e03181591911054e13c815290631b2c4184e739cca1384731498b800e2c3c4c743ef87de1a944c58af087df262c087800707de07ac0878b1d9d2a28724c5c2ff0ede00c4087800700c643bc0ac91ed191a12f474a86b50cfa127429585510ca219144c581af163a3a4a4c5c18113152c760f58e82931739cc7498c8701ea07ac4c58ea11d6619742d58b1c931701442708ea31d523a943b8870506f20b643a7814f23aa262a537cd971be2026c07a802503d629ba5a3cb4716fd29be06e800ba1c6002a17fc2ff021e001c4d28a6f1b1637246e18dcf177a372c02c85a91fa6374400389a51f153f4e01486bb16fe44c42554fbb8c52165c2ff8532976315ec5d84f958bf2199a537c00714de2c4c7ca4fb584e201844d64a6f800e29bc7cac2ff134a043c508c99b14213e3632e85191f0300a45bf855d1d3f234c48b4a6f800e0bfc4d2810f00c643bc8f68c8d14dd29a61b78a689b9b389470d8e1d1c5a3864348805311f529be0038aa31d2a29bc0d783a713322e440288b171cea3a847548e510d2223ea5c8ce231c5a386432e8371172129be5378051162e39d47508d9d151e00a40718b7e962f07ac32e8b1694df36447118e251bd63a7c70e809b1222009428c8fb3017126964d2806302b2373473a84d71d410bfe0878a6f05fe001c6e78f811ba23e2e6e7810f1b862c4c6e585a91777001c32e899b17753e066e18181177a372c7bfc0590b521aec25589251f9e19742ef4bbd9b8643bc6ea85ab17793d7e24e849b0d5e1662377c6ef0ce21bb2537ca6f13363d7a7bdc64903e53dd66cc81cf1be53d7e00382ff021e284274fcd91039e37aa547cd9d2006388a508ca8f1d3e3a545084e9f83d619747114e9d8cba3a1274dce631d4209847284e998b263dd2537c10f00c643bc8f68c8d097a19f401b849d0a06154432886530c8a00dc24f849d0c520e5c01b81b5023629ba589c06302b10bfe589806300fe0bfc2a786c922b52c4e17f8159006e1a9424f849d0c52153c36486f90ef221c2588c65503f12c3e3528af190f6153a17fc00705fe018c4c742ff800e322400382ff131d141e2838fda87df38942658e1e85ff00dc1f7810f000e12f487791ed191a1a1433e849f093a18a428185510a6e17dc3298645162623f46438e73113e166417f8e9303d62bc41bc8eb309c23aa2578cb0f15e22c440e785cd1b390bfe1e583c70f7a1cbc39b831708aa0bfa589c3a7190e26644d08b13167a098474bc1eb1c493a5632981f287df00dc0878007050e) (ReplayFast.packedGroup 6 0x234c0a7c181006e19742ae85df0bc214342d485751c4a12840d486af1bf215f475840e1821e0024278808301c2053a408c68d0ee21b920a7c007021e12fc32e8053006e053c4088e5f105e248c49290e311a63f3c2b0855d0eca1db43b8850d1cd2399c35587070e7a128416385751b2a178404d818d01ba386c0f4805f2169204613081a51021053e08784bf133a053a408c99b159d03860048083021e060425f80070cba03840a782610352397c70d882f0b523e2a0a7c0070cba001c07082611cbe37bc4178923124a234c7e785610bc2177c3ba857d0b4e1db47378e6b1cda1f4473440e1933628b2004c083021e12fc003806309d600247298e51029e268432e80e0829f043c2758e4b1ca2001c6e284bf114237b40d48e61163903867258d931c423e02004c10f09d6018c04184bf000e00246e88dcf1b9203846e3814f12a63e346c54809870a05ea0a7c1af11423702070c6bd04c240dc12a897312e237047d48f71134a362c4d081a91b8602ce02b87288013043c2758063000e014c46b881100123a8473a80b312a636744d2889d12262f5c54740b3835a2614711400980a6043c03184bf000e02cc4048953118e24e408380091b3e3a5c04d85190cba0374451855c8013014c7c68d91182a304c0c681eb0b4a2f5c8d080dd01c2002411e814e8b4b19740c688c31266252410982110aba17842ef84110c3a076428785770b4a22da4a6c91711a619742ae493980c6254c02989391c4a37e44a68d9e927322847c68d8e918f018c57e806312a6014c49c8953118d24e64c38d9e918f22746c788a18cba06644cc489d81362694014894f1225224e546808c9013043c0d681af101226147124809830212fc003865d130a26646f540b380a6043c2758063097e001c73b898f12a6365c04d88091c3a29bc01981eb031a197406e889d11422f5c4638fcf126608442f0855d039a15d4059813901e621d2404c06315fa018c4a98d971be2009404d80530cba06640e788990a1a147473c894f112624cc4a480b70ac2178415187650eea15f439f8e81101239f244cc55d0172226449c498f821e13ac0d68e1d130b07ac58e481191ae014c08784eb00c6020c25f80071d36265c408898f1cca26846cf8519130e38940c989851d2a19745648fcb158d261e28c80290136261c4a785750af6224c6fc80b90066073481949a1806202324c3c09b0a32253c4c3498f811a00cc4ce89a0929b00b404d8519131d2046003810f097e020c46b84eb1d36265c4088985163922de45888b6902306040d489a11bf21974016857b0bc2252c4a68fa911a6405c24284810ac23ac434b850d0a321d947568d9f058e1cfc18c831f101220442278474934309846f7865d1333464c48849979cee098472e498f81ea15ec4378987922612024a7cbd710de03740799148926f1a444a748d7945e020e1458082905b18842cb470b88de1bba2c8c6bb1fa9040e32e85608107043c0418103050e399404591d71d41052606e814910e9040e041828704ae043c25f81031b8a371c02b86bd0e520dbc46d890306ea12fc3488dc909d6373c8b28dca8207020c143810f0116001c0818e4923ae394229ec4a90eda1d0a09dc2c701a1040e14381030b220a1c72e869118fa31ec35e80510116022412b84bf0dd60dd44a7897312e20da47368fa91ee241144d28241105e365416c8e5f1cd2266436b853d0a8604ea2c8c6bd00a2022c12b84bf0e520dbc7b889710e16050c0c990370b220e9c73f85ab15a91c2e5788e748b231bac377868f0d221db43ba8c831cf9040e02882870116095c25f84eb0206397c7318935105e25744cb8e6d208a39a41b486d112e225444688e6a8207014439488db120620bc8eb8e8481070a1c08780070206370c6e28dd11b8e020c6e580ab050e371c0418dcb04ae12fc6e782c3a28a0b0c237c97105eb411441742c3a32e375437787650eda1dd46e989871bad020e35e80830116022412b84bf09d6373c6e48255206e37044bb80fb1ff205ec1b48af11fae15d409e8333034a0ef2081c28704ae043c25f80070206389470c8e1b0d7a0b0c46b84bf1c3e20bc8228971132e26841b480531c4a388c37789370eca261c71742c39c4a386435e8053050e317462f808b0112095c25f84eb1c46373470e86d715e2095481b83691bd625cc7d488d7134a14f42a18d91027704ec17a86091f820b0a17ac7970fd90b0e0ee8139026e1644314835f0586034209dc01701fe03f430481dd019a032c31482c3056a04ec1af882d08dd040e143810f0106022c0448257097e0bd44c78b79191e095c0818e4d1c960154296c6bb0a59040e12b800704f2040c72f8e5d105e1a444cb8921208a0da47d4897102f6354400b80fb0ee237bc733802d058e39ca081c05304ae040c0bd83691cae090a081c05304ae005c0e481010206395c121824100fa0da438581789ce7120c28680ce9cb719547b5470b85b2095c003870b105e41144b886eb0dde1a3c34887751cfa39fc641ce7b0fa23a02385c2cf19063a3c74586d10e15395e46d8f71120625c44178e711c9f1a443754b79931e0bd4143810f0106022c0448257097e2de4647cc91191e3a1c7298e651d4201548cb882f12ba09e44cb8eb312523abc1b486d10b3e05ec0bc8241002e040408182cf0e173e9432990d10c12)) (q (ReplayFast.packedGroup 6 0x1b6412848c78bee17fc2a848c39f3a1bba45bc105003122ae4b986e4914717f4303854c90fb164c2504083810621f40018061135a128c2a7488f8d061ce243ec27100051fbe38687d181460a82330c0510fdd020e08787d101063a142768ea08107043c3e880830006001c3308061097e09c44d689a11d4a21f46ce4661821e1f44041800300c2022c4dc810f0116000c03084bf000e1b6c12889ad211a2a8c752888f1d563edc3308ab31432207c0f58ea92222388a447c061135a3a94167876d0d6e1a44372897113021d3c3828ea30f0e2ad2339c6b70eda158449988d3130225d43a786730dc921f63b689a50a3202aa407c50f11611f46003800300c209c44d6865d15462ac22d2c911071b3e7437242c38d921a843bc86fa827718c450840e19d2a266c50c40b98a2e40f2055ce9f0abd020e74284eb1ce900265518a188007020c087800909da000c6e28dcb01561b1c08784ed1b96373c25f80070172370c2d4813b058612aa05cc007021e373c32e84ef1b9213b46e584bf00be02e44d08d8b0052146407081a50332371c6e0917f071642d456683931ed637542f685f90b4e14cc5e540e180be30c407085750af637040198acd01f604e45708277003103862f08fa3090102e60c081a901723702001c10f001213b40018e4d00aa001c72884bf01c238642d484a701e70b0c09d40e1821e000c00484ed1c9a39442778e4b000e19740708083097e017c4d08d931c42026c0148afd13462262070c055097e060405c8ded0352386473085a91d2a285a05cc02d0af617844a589491f5241148bd40038012020c00180b881bf1dfc82540998af61202001c10f097e001c41789251f9e248c46990e3124222547d4805301c20264079838d0026003402f8e23151e07ac5a380dd0aba000c33080df1d550e364d0808d1b3a00cc43e8df6827719740c685de81e7001c08784bf105e248c46989251f9e038404c88c30aba143428b838d021e203c0be82c70b4a389a04cc4bf105e248c46988c521c6248444a8fa91252014c04387d101e6388c54781eb01ba02640018b4701be15743308eaa81e7060407981a91cc637dc016887d1b3a037c755866108ce157410a850d0a2e073409d8ea281bf1e244478517168e3a8c04c82c701be0b3c18c488f8f12120c24086970d3615d47518ea7058e22aa43ec02d0136146444747d1905e24947e7892311a606043e881a910fa19742ae85df0ac2145c71687651c4e1b2c449c6a10df5203e25f8007101e21f62d48aae901f364432e85190ab91f4632e85e10bbe15842bc857b0b4e1d946ff91b31c01175e2ac8ab481c313bc25f8e750cba15843b280e1071a38742d2c18d0b5227621c6c05f112503860c085e10bbe16a42d38e1d1cfe06a43658df10afa402c73e40b9821e002427684ef1ce2020c25f800701c202e218fc6230cc903867428e9d01c20e344d040e1815a320463f80530302038408381af0352397c70f836f03d616945eb91a1221503866f9802d0af617844a58fa9202e12142408e8d0d2e14347448785058e0c7c068873f084a203c7ac40b9821e002427684ef1ce2020c25f80071b32146404d8e851d3a02e40708033011a0e3602f88c681c3366428c802900a6038205ccd99005237cc7ba857b01723ecc24040e19b32026c44c855d1eea24cc0d48bd71606387a004c0e10012373a0a7c459081500260708009021e001c0a784f0868f11cc3c0831c829f12fc01b8e511d423a1413c8053105e248c494904521c625c44088ea3029e03cc7118a8f03d6449404c80dc81e7017c0d689531b3a026c06e81e902ee42d4079887d1bed053e728882f208a25c40298ea11d36398c4ae86ef0dd62c6475287750d1e3aac3e88ea681c30024041810f09e203846e28dd11b9609e4055810f097e001c32e814f1b8606342d48fd285873f3c492414f800e00dc08784bf00be02340d68dc704c20b0a070c10f001213c425f800701c2394c72680550d7612a44918925208a234c7e789711022395435580370cba157428684a10aea17842eb81a5031a06642d38e491c3237b472c805f072645fa070c10f001213c404184bf000e014c07083471d0e20bc49189251252438c4698fcf0cba053c451838d1c49228e02f89a11b3e026c06e81e902ee42d40798df910fb009443e489d8c4a1292406c9db1ef6271a1a3c007021e12fc44e88a3006e230c463882f124624944698fcf0ac215743b2876d0eea1dc428688b7068e0e360c685a90bbd0d1e62f8c5d1c5238bc71386ab0e0e128439c873d0aea163c40682c7056e175c0f28e2d125e0d1c1c6840a916f22dc2f0818d033237aa463ce1f03d6063474a899b1591230e32e8006914700dc02f89a1114620bc491892511a63f3c32e85610aba1db43ba87710a1a2bf445b85e10bae06642d38dfd1c0638041c98346916f15d425086ab0d5e37ec2be8eb491472bf46cc809b1d3a014c7ba8df30332009444c894f0a1a14744a48e890bc21aac2ba84a0913b043c0d681af030212fc00389851c3e37ac417865d124624944698fcf0ac2177c2f0876d0eea38b42be8e291c5e1f4471540e18012043c2788083097e001c0708e651d0e20bc491892511a63f3c44e80370cba06942ae85df0bc214342d485751c4a128402f86ab13423ab428e8d9e913b20bc4928fcf1246) (ReplayFast.packedGroup 6 0x3cb402a808f011a12fc12b828b04e209f47a68ed11d6e1a4c7c440b180be02c217acfdd043d02c604c808f011a12fc27584ed04e23d344508ed080133d0401980991bce00247a6828b01623cb40c6c06301e713b404840e189d62282004c4e10cba02646f381eb031a050c019880d035e3bb40588f2d001209c4045894f1da100260318099012213ac4508ed11f6a2eec00440b18cba07ac0a184a301c1026602e80b104ae026478a8037137202440468f4d097e13ac5348f4b1e823cb417a8e15035239142d480f301050bd602e80b104ae026478a89b91e9a23e46df8037012213ac7968f411e960bd472285c10b52041c32e81cf155a2b0c4fc42f5820e0174058825701323c544dc8f4d11f236fc01b8f411e9602340d68eed0e5219740e78eb70d6608d415e81df0cde27ea04cc0b104ae017417a84bf07363bb42438ed1115202340d781ad1c2a3d2c72288af1242026448c8faf12b236fc47c8f4d09da3cb4363808281330e6c776805d0162095c454808d035e38547a5857b005a0bd425f8911090a3d3434f80991d6d22be1cd8eed00ba02c412b88a9011a06b47228f4b035e385417a84bf1f523fac53789591b7d22a62438ed105ea12fc058801b006a00cc75b8e150d3e09747a684ed1e9646c4796448787363bb417a84bf0162095c02e827503a60bb47a686db049a1a447968369071e0e247228487011a003c07886530bc5121e02c81af1c2a3d2c2d4898287370bd425f80b104ae01746968d290e523adc01a80991e9a23e453482611b7e3b440e982ed0cfa1b6c1268235046e3cb419282bd0566102c1cd8e4500b212a45bf8f40813301740588257006a023417a84bf08ee13b43538f4b1e5a3d0411a8237057e0ccc6df85350a32026470a81a91c8a17042d48a96813300a40c0857b0132121c48c42f58162095c02e8091003600d401980311d6e38546df869f05ea11bc776872984ce09647a682751da111be1a78f4b1c8a15ec4ac8fb109090bd67a584d51e8102c6058828b1e9a0bd478a846f09ae3d02237c2f51e2a276405842f581620a2c7a68a6904e23b4417a84bf09d63cb423789a285eb00dc058827d1d6e0a2c7a688f91b7e009c34982871dda09c4768805d011e0bd470a8e9903523d44722833b00ae087c7b9872885eb02c41438eed05163d347a5827d1d6e29a440d8fdd12e6268c2708f40816301747a589991c2a269c7a682751da226e478a802d0af60bd401a80311d6e36fc34f8a23012a06040588eed0672087c46684879f5e073c08a40b18d3e15ec016834f1c8a03d402b8959115222bc7d7886f119e246410e80b1090d288e25f84ed090a461479642f580ba024425f82f4937300dc2778090934f23e46df8f4b133238547a081cf0cba279c5618a2c933301740198091011a12fc0c081a905ea391478a84eb09de3d047968f7f1e990bd602e8a23134e3d3413a828b1da202442768f2d1e96266417a891314de38540d48e450b8216a44dc83ad074e0dbc59c4a6f805a15ec24084850a1a1a7c87682bf1d6d26664cc8f40934f269c534c6b50d7a074c76849a791f236fc7a089a71331288e02e808d13b30a2c1388f4d1da223e435e8dbf134625cc7d489a51e81269e4d28fa912e6268a4a7c3a714d123e60188f41134e253c47c8271050e09f47688eb70d7a288c78a84d713b1288e51184e11e95288e34986bd1dda0174374897312e225dc7ee82f51ff2206c7968e1509d63a640478f51030206a419d83bd06de391247cc94f1e82269c050803100ba024425f8a231d6e1a4c47c8f1509d63d2c79686bb0dd225c482282f501063b4472282ed1292093247cca231d6e01740188091097e253c7a089a711f2276476886b503a5288e02e8031012212fc4a78f4101420afc06782350cfa122c0e98f1511f23b424a7c0a10062017412b894f011a3adc15f90d3019e032c50bc125085618c47ac494f80ba00c412b808d1a52099c12e8eed1da206b4176894e93b300bc34986e912e63ea47ee8483043a143415190ec937306bc77649a78eda1dd47a78f5305e63ed476889a704ae09841a3c3471dd9269e02e876d1e9e0bcc7da8ed10a8e3cb4265882f120625e435e90a50eea3d4c3b280a1006234a44d1808d20ea11b40c281f4934709f475b86930dd523e635e88f908ee024404689a7134635424d3c97312e23ea47b88f4b122238540d781a91dda02cc72249a38dbe1db47a7899d8a8e13c24ccc477133123e601a803300623adc70a8dbf134a24e448e876d0eea21fc7a78f5310360bcc7768287068d22867a08f4b1e2a228447c8089006226666df89978a6a146451548f99e823c547a588a11bce014c34886bd11f23bb457882550dd60dbc70a89731c8a06a47d48fdd01f626946df89a104fa3adc4c7c02f090a087c2ba8a2291f3379c7a58f41050e23e40d6865d1c8a28b40f58f7b1409228612b825d04c23adc7768035114238544c3c1af011914ee35e8263048114d629a85f10a7502660168098930b2abc55889538b8e2a9a17ec2fd134d253e12690a508ae07d24a4c01902d203c249ccdf5134919ce2b887990209020e02c91648007020c001810f9f6a153a041c00300c21b6c041810f09da374425f827104a20b3c7da80071b9e19743398dd285770aec499c7090fa1038e04d851901c524be192835c91af))) (q (q (ReplayFast.packedGroup 6 0x12fc3804983a0020ef24bdc0091b1201340248ed104ea379a4a7c0fb0bc523e60d18f4a842700246c48f41042615862718f4a84273d3c47c82731da21b040048d89009a09fc75b802105123bb47a0805105ee379c050894f12da01e4444888711163f747b888c511a6090c43f8e4500ca03c40f48f4b0cba084c2b08463075e1d947ff821a92db00240d08d88929f00246c482cf034225b247cc051145d1986878807687171a9478a42f78d82013416c807720d20902028cf4f00123624028801b05ee3d3447c838b1b7e00f401d80391e2a3adc70a825b04ca1a7c7688eed04ea0bac6f38e45009222bc03a88891f52441c7a5438b85ee3d3400d800d04ae00246c4838b1da2096c75b8043007e1a9c78a8e150cc23cb40ca81ee8cc306740048d89009a198403a419d801236240ce8f4a8cc31b3444588d31e8214642af87650df50e2e0048d8904ea404c6f382cf0092026c1c580752032221a1c5c0091b120e2c0048d8905d60e3e77681a71e950bde00d800d04ae00246c4826304d609a47688eed1d6e010c01f803b1e2a38546df84df05ee3cb402786611c8a0e3c12682cf05da379c04d91a68cc300246c4818303dd0bde34880091b12137c1348eb704d63bb41318ed104ae34b4694894f20b61b6c6f38e4505ee01240c182bd069a01d411988890d623ea4087d1d11ea1014612b8f4f001236246968d2900a236fc08786611d6e23e47a6826304d6134c7688eed13063cb247cc25708d5121e2438f2c8cc300246c4825704d23d34235c6611e5a00246c49181073b3c5409bc4d91e81043e0048d89021e04dc7a680991d6e096c1328ed11dda0bac1c5c1891c89026612b80091b1234b469486a7046e08d4214839d1c8a0264768825f1dda0acc1c5409980d602621c5c39d1c8a06046968d29068a102c235838b07b90e760048d89031e060c77683511c2904de0048d89021e060400e82571a5a34a4131826b04d23b447768eb711f20054037806b00ce3cb47228de70306026c1ce8e1512420d4444a8231026e0a8c0e680b691f31f5417b867d046e08d41a282b31fb2102c1c4824c821f00246c4801d04ae34b469488f91e5a25ec6f3804900ea2224443889517ae043c7a6826304d609a47688eed1d6e260e03786db05ee1f5615e834d0461043e0048d89013601240878eb704b63b4403787d52025043e0048d89003a095c3538235054602ec286897d021e3c524bec4e9093925ee0048d89003a095c4a78f4d04ea3b4412d804d04be3adc03a8eed0d4e222411b8fa906a63d448c08f1512b3405c7a5494f80d2095c0048d8904c63b4417689238db6094247cc00903de3622454c237046a0d34450c2b3081507be35f804f003a07bc254466180123624243c4cd1e8101460048d89090e3adc12d8ed104d23d3413a8de70092099477682eb1c8a008412b8f4f00a21a9478a818911420b3c7a084d90cc225f403a40518012362413a8de700920bac72286cf1e9e06240f588a1059e22a4129836900a2221c03a84bf0dfd22861758e45001236240c48275202601bc7968de7001236240248f41099a2282457c00903123622454cf4f04ea379c0378f2d001236241758e45059e3d04266839d1246438c330448784ae00246c488af1dda22a47688263090d22be12b80091b1209ac243cf4d057e121a454c2571a5a34a4070c0e1057e08d4869867d0cfe0d1417b8fd90026093c1508389081522860f7839c81c30d3407047438e8612a244cc02d0672087a43fc05723390bd617a89728e9b1a9c27686cd0dfd16960ad81048127017c0d68092890f1a9c11a448192f21bba237c567214501460288bd723421d32164c5f70ccd061e48e887f043d043e28c8f4081c30b2411840b18d92322a04cc6cf0d4e094c128823717a608d2015c6b3046d00267a08f4b001200ac768827100c2138426a8f4d13723c52012c6b30469002600480990056043c768400980563b447da8f4f04e201840048e15004a36fc018809109d613b478a8f4b1e9a3d0435b876d0d221692012cf41004a19747a54025801238540e780991bce3d040158ed1004a026c05680611132143428c8f15006e13ac24d91ed113e436c580402b890e3d2c05880091c2a00ac7a680e100be26e478a802d0af6061c2768f411e5a20bc4908fa9090a1204345869f0a323adc6df8035069f0afc11a418781c2017c24380b101220d3c01a8eed1d6e096451440e180563d342438f4b0162002470a8e4501c23cb403186cd09da26e425e80911e2a192c00d8035006215ec2df8eb71b7e159c34f8b4308de096477640e1801238547a5818701ea02c404c8de70d8e16a40f5897a8057121c7a580b10012385404c86bd0056098412e8eed1d6e025c01a8f510afa038479687291c8a061c406c0830b5246a2394c05f035a0232070c06301c20242015c6bd090e3d2c05880991bce002470a802b1d6e00d412a8f150d6608d415f82bd0cbf36fc70a81df208100ae35e8f4b00a600ac3498729203e0a8c37589711ee2090416782d906323d3c3c08f530cda197c51647298d7a3fb2243c0b10012385412b828b050e09f47a68eed1d6e1af440d8fe513450e6e10f8eb681633d0425f80991e96138426484d51e9a3cb478a806302b21a944c5887b0c964652004cf4b006602646f380091c8a017c0d480fb0162) (ReplayFast.packedGroup 6 0x127c24e858f0a6e1a9405b80410a0612720ebc6a5016e01044be8503016e1a9402084e9093e163c4be80ad0a6d043e3bf8ffc81ef00ec11a40dd9056118205bce15001236241c58eed03360384768825f003e379c02480b701ee3d040398889110e43c47d48f7112f2086c12082cf01ba0c641cd8f4d051e075c78a89a5021e36fa1cdc0091b12007c024819b00e643c44bc80dd110e41144448fdd00a21b2413f8eb70672087c34588a08437379c0048d89009203847688e15003e0e2c776825f03363d0403988891f5219c47a584e3145a075c7a680091b12385400f80e11da20e2c776825f1bce01240cd8073110e41144178f2d09d206ec4e941d78012362470a801f01c23b441c58eed04be379c024819b00e622347fc88891fba03dc05b846310363adc02191d9218d043e4448fdd1f5200246c4801f03ae1a2c353810f09be3d320ebc03b111a3fe423180091b12066c8ec8238821311b420540f79c2a00246c4801f07163bb40708ed104be0a8c6f38049033601cc4448fdd04363adc05b8423061a0afc32f40b79c2a00246c4838b1dda066c0708ed104be007c6f38049073619c47a080731112221c8788fdd1ee225e41208243059e0b4416a836b01ba0c6c15180b704363ada06ec051001236243b2877f1e9a139437740b78012362470a801f01c23b441c58eed04be379c024819b00e622347e7888717ae222444a8d271a560a8c15f8dbf013602ec05b88750a1a1464288851b03ae03dc0848f15120e3f8c2f584bf01ba18fc31d85d91e95086e19c821a87373d0470a80091b120e2c776819b01c23b4412f801f1bce0124028807321e225e41cd87650efe3d3435e84e50dd10e6e0048d890ac20e2c77680e11da200246c4825f1c2a007c6f38049033601cc4438f7111123f745378f4d152e0b3c11f80510d9241147d4882f1e5a3d2c8838f150d4a13a437e8a7904fe0ebc1cd4a97863a0c6c13f82a3043a3ada537c0091b12385400f80e11da20e2c776825f1bce01240cd807321e225e435e84e50dd50e2e70a838b1e9a038476886bd00123624131801f1bce0124537807721e225e47278f15151f1bac4c5c68b0d261a3c75b8f5100862ab2235c6b3152d0e2e0ce80e11da200246c48a8f1d6e096c00f8de700920e2c03c828908d50e2e14480510efe262c028877f11123ea47a580091b12007c1c5868b0d4a28b2547c0510d4e0a0c06f4a2da20e3c524c7c03f0b6923e634f898e9153193c7b54137801236240118575026e12123cac7950661228634f8f150df21d2e0048d8900921d2a3eacff907791d2e27484bf151d043e08788991d6d043e34586b30d62043c78a470d807e1ac41ad8236894f00f424d44818d66010c250438980ee43c424043838d261d2a18bc2a10815038602886d5001236246968d2905de038412b8251049e004c00683170efe3d3413582691dda3adc1c483830faa102c15983478e1a0a8218bc05105de1b5412b824f00123624253867f0ec6194422c876b062e3d343538eb704ca0d1a18bc05105de1b5412b8251001a093c0048d891a5a34a413582691dda3adc1c184730faa228418b44a780a20bbc36a825704a2003412780091b1234b469484a71e9a09ac1348eed1d6e0e241c188a8894f095c1c5d04b00a1052603a8889110e41145eb8149094d038602882ef0daa379c47c8f4d227e09cc3bf806f049e3cb41c580e111123f7482580510efe00246c4868b0cfe1a9c35187631d6e3d4432884590042087410f833b0ed60a8c7768473062d0e2e0048d89097e131c1c586fc91f3379c0048d8911f228b4070c0091b1201241098dbf01c23adc010807681c3014417786d5001236246968d2904da0afc01d8251046a038403586b31dda391478a818f1447008c03c48f980a20bbc36a80091b12379c0248887208a23e475b826d144523e60048d89145a43c44bc88f914d31d9437748f980a20bbc0048d891bce012401088891fba29a477688f91e5a076c1b4901f054622347fc8f4b034e0efc559c463063523e64439045001223e46c44a6980123624443904500a20bbc36a826f144709440378f2d11f3134c8ee46ed9446084e00e804900ed01461098a6900a200246c488f900f5084e5348f4f04263d3435b805121e225e47a0876d0dd92ab613d8353046d2a5e021849e951f12a47964a8d803a1adc3b6874b8e9601da537c009145a3622534c0091b12084c7a68a2d89ca3d02511d0f1226927e616c853a9373069c03d49a3830601e24cbc27b12da3bb229ec6b70a7924060208e989167149448088b292f700242b08d888b6f14fc7e645b585061a9c2c6c351046d0b5e19d89f88427084c169c0091b1215847a042139e823d3c4cb82731da21b041448eed04fe3adc0048d89042636fc00e897b00a2349c6968d291a5626e417b89a300ee2b9c6f38f2d1112221c72280691f523f747b8815913b209041218f4b0b6e16d429f8f1505a60b5c1b581a70c121a94305904d1c2a0ce410d821f054e1a744838f51136a163440390230c5e06ec56f49f98d3a087a4dcc4bf001236241098dbf003a25ec0288f4f00ee22247d489d913723c524ecc69f05c9265e7a089d91e2a084c6df8051132d276623582131b7e01447a780091b1228a44dcc4e91e5a269e35f89a3803a417a282c5050e1d266619283a49317)) (q (ReplayFast.packedGroup 6 0x362402680d301f2075c0ba80d3013200246c4870d01f63d4434789670046007478a8dbf01423fd20c4c0091b120e3c0048d8903120d440ca8e14831306044578e450312067470a418982ea00246c4805101320374768804d01a600fc07d82370d163e220bac0091b1202640328e450312026403280691e5a00246c480e11e9a134c07c805101ba3b440ba80091b12134c069804d06a2075e70a8179803e451a0bac0091b1202640348f2d01c23d3400680d3046e1a2c09bc6b31e2a008c4b340f980a2026406e8ed11c8a034c5de8eec81c31a9c06f805081a7026402880091b12095c06e8ed104b6034c75b40dd80ce0bf2069c25700a200246c482631e9a02de35380de813300246c480e11da202dc04c825b03ae00fc75b40998012362404c8f15004603847688de70092014416a807711123ea47a590171ea20e7406980dd1e9a1a8c06f40d38012362404c8f1500460b546f3804900ee22247d480d31e96405c7a8839d01c23b4406e82891e990376878897901b31af437540d385aa00246c48de70092026478a802300ee221c7b888891fba0384768805101a603641b48243047e19c435e82a681b3037415280d902ea3dac329817481b302dc15280fb02863bb416a80091b12379c02480991e2a008c03b88891f52038476881811e96405c7a8839d073604dc0bc82f106da0dac06c82d5001236246f3804901323c540118077111623144448fa9202e3d441ce80b701f604dc1cd817901c23b444468fcf0d8e3cb40368f410cba08442ef81e90b4205fa06cc0e11da2026478a82d5001236246f38049004601dc4448fa9202e3d441ce84850aee222c46288871ee202dc0838d271a56090416883c10422085406c846501f10cd635e903685e30b540048d891bce012404c8f15004601dc4448fa91e96405c7a8839d01a6221c7b88fdd01c23b44028823f15e20a9e1678f4d0efe2a5a152c00903723bb40708ed11c8a0dbc0048d89031e03746f381f11fd1037677680091b12379c0708ed101ba068415282a71c8a0dbc0f58e9515890a9e16a80091b12026478a802301c23b4415391431e590a9e06e80091b123bb40d082a5016e03ec16a8de70092026478a802300ee22347e7806d02f616847a583c10bbd0a960048d8901ba0b546f3804901323c540118077110e3dc405b80e11da201441b483a708ae115422c8243106a03ec35a86bd1e5a3d34036877f02ee1d8c257867f0df1037600481b90302034c77682d5001236246f3804901323c540118077111623144438f7111123ea405b80e11da2014407d8f4b202e3d441ce839b026e0f040bc82150422119c0f48f5305e21e0406e882b06d2090c57886b51e9a1d8c351820f8d0e1f020bcc0b7039a0efc09f40dd80a208542338f5305e20372069ceed05aa00246c48de70092026478a802300ee222c462846303420a9c21b80d3039a0e2c10a4175816e03ec16a80091b12379c02480991e2a008c03b8887208a0384768817502f201b42d08f2d0d8e12aa069c0091b120b546f3804901323c54011807711123ea406989591ea1034e23180b70736034c75b803f0d621c34186823881a70e6c16a80091b12379c02480991e2a008c03b88891f520e7424284830c2a02dc09b81a1111623147ee8d271a56087410f8415066a034c10782150c7607ac72280fb027e3d2c01c85771b7e144c152889a81a70a8c1cd80091b12026478a802305aa379c024807711123ea41ce84830a1a02dc09b83bf016a04fc0698dbe87370e7416a80091b12379c02480991e2a008c03b88891fba02dc199839a877f00246c480991e2a008c16a8de7009201dc4448fa909063f7405b803f00723adc6df80b504390e2e1e08f4a854f02dc1c580fb028600246c48eed0342118c16a8de70092026478a802300ee22347fc888b118a22247d48f4b202e3d441ce8485077e0a9c0e68215078319747a0439d81323c5405b869f0d223adc7a6827f0e190a9e0708ed106d60db404c8f150aee15d416a80091b12379c024802300ee22347fc88891fba02dc0838d271a560f04199813f007e00e475b8dbf043a0a94153809b01f30fac07c88748737087c1ad8eb687173bb40708ed11bce39141d381f106de07ac50642d5801236241ce8099816e01040eb80991e95086e34980210d7a012444488871fba3dc480f821f0a76090c191841505a20b541dc88df0559075e05b80e11da200246c4825b04be098c75b8eed0b6a3d3204ccf4112f602640048b3f1b1102660708ed1001236246f38049110e43c47b8897901323d3435e84e703ae090c4c5821b1dd902664439045013236fc05b804101c23b440288d2d1a521a947a0897b105e3cb4274897d093e14ac2a190c483af43c44bc80e11da200246c486bd09ce1baa04cc0b7008203847688de70012362404c8f4d04c61af40eb8e991ea21a3c7a584e70dd9075e0708ed10012362404c8f4d0d7a379c13184bf0426221c7b88049048643c44bc821b03ae3bb210dc0e11da21af40048d8904c602dc020836f1c8a1bac07d868b0d261a3c75b8f5106b6164c11c84811ec204fa0ebc0e11da200246c48de701323d3435e8263042643c44bc8a8e8133379c0048d89003a02dc02080e11da201247a581d71e5a1b1c268821b0e9624a482f889104b601d404c8eb6843702dc35280ad0082) (q (ReplayFast.packedGroup 6 0x14dc4ec82d7199e034c020897c87070b3c00e86070bea02b429b836906de0de465c800905ca344c4d28ccf0ce2324c1c187650eea44a469746718bea180c13d80430d66120411bcaad046e0d442cc42e58da61dfc14480f90df6333c34582e481bf328c00e804901be2ef41098889110e3ea4822882f19c619c47b8824306d221ba338c6710d7a1b146898d2905f613a41728cce977b138c683486f910e41140e481c7105e338c0368bbd02fd027616c86c10139037e65180d70c0e17f412b8d4704b6324c35380df0aa108fe12b82d9028f037c68f40db97ae3dc411f80db028e21ba1c1c25b09ca1af41c14d479946098c6894d458396071c02e80f09a5b1a3413186e89a57181c2fe89230a9531fe3728f9d134931760e281c718fe07140e38c5c9a4f28640fd89fa991f2ac4645cabd108a2a0a641c61f083e2012491c06f124532067ae89fe98ff31fc4f2820513f531fe10581fd1431269e26689a695cf328c6378ce3197233dc36384cd15cd31ee0fe89fe8dfb1a8437e4c5f832216a40bc4c5d94de29fa618c1c9039600dc00c4a39951227cc05a8a38982b00d400c4c138d9e1bea5e9c1cf13e92f2e7b98240932f00fc4cb4bbd895e2a4a5ddc6b90dd52ed603b90f112f247ba5bcc04f04ca2de25bfc25f16f3069c03c4b478392072c00c4b39903e2ed258ec6830e812c662bd8b4e9627169c0bc4b038ece1b9a580c51f09be120a57ec5a723524502119c35304652bc62e88a928e5b1c9c396868895c3263401c897a95bf123427d4ad5841608344e2416f82d605bc00c48ad8c721fd40df86131159265e1ad8996959f1cac39286888f5f1ebc3da8688959b115c32781710bc52b26342867d0f812b1e4c6863308663d6401c84a1211e1cac1cf4ac588ae057c0f84ac38c9e05840f94a978c9e05842f14a8f818200621f1c5030a621abc480849f056303140f342ab85620f8c1554a6f93e207fc5074a2d886617722c2c5650b96161230ac6330c2925ee319897a941b103c37649978d6208e24c1c6331305049e093889e913710ac44d492b8c1e0f04495498b82ca06e24c1c12512f710cc7ac45818c4a16024b6c45310b2237a4acc8610cd9222e312888a9287239c16d49298ade0412227c44f0631241e25d90d091d7109c7d548e18c8616fc2f7866691bf10841e88474918b019c12648bd85261c7405a82ac915f0bec8f683a28aef15dc4d748a78896190441248a188a6214c23a489b824a077a1dfc559077d223635682348cbf106c16987a3117a26d432f420f8d52083c39e488b90be3eaa323c61b1009163e0f58e46868321643234337882a0c8c1d882190682163c15841d9866e0762415c62105a9149629285e70cc51dde47186ec8e971ac4356839e8ddb0a4c156465f8e3e186c403461588663eaa2f5c61b125516d628185308b6310cc0f1458f91d623822c0c85b21ad15de49e85848ac310fc411454988321e8c4014543854e16c229dc6230ccd14ae3a388248a3722c449e850f8a1e1602123c24707411446234890d100912a642a866c868710641a18802849f093c0ed875f0a9d121e2b5810480ff0f5403f81b888cf108c4298465931a18cc1638faa88c304941b0437d847a0df222ac747077d0f064d989150cc50efe3bb8824873b19247bb439b864608f445388e905b90db63fa87cd06460db21a1cf9b06850e3e05681d8826704cc7ac438b88f21724784436d9386209a1b5c7cd10450bf62fb859485e30c8c1dc42d58c8619a2169c4150c2a02d4168c10d03b10a9e4a189c0854b1ac411942158d0e1ce2108c03f04610776353823283af189c0f2419d889a0f2c23a41898312067402d80591a8906760c48d5900ae351a0c4c04b009a013c7184179809a1344363807920ba12aa09bc4ed162503e6352918e81c30b5c19d898281a71a8c3528f12813300e409f81c503ba1822028c0651ed900260bc8137013201440048d891a5a34a42a4854101a6006c0108023003e3adc78a8e150d4e431424f40d381c2014404c85471e5a00246c48f41099a03e4069807681c3014404c85471e5a00246c48f41099a04dc0ce80e082f304dc07084bf02f213a47968189033b221c822882f04e63b420c4c4bf01f2034c0048d8900ee04dc07080091b12008413f8eb682f312fc0048d891e2a008c09b80e105123bb404c82751da203e40698051001236242a38f2d105e24a4448896d00f103e60288099001203e46c44137813201440048d89026e03e602780f8826f026402880f91e9a1aec0048d8909a605e400d80231e2a007c70a801d1b7e12a40048d891e9a134c35d890312f204dc75b86b31e9a034c8f78f5106b60afc11c4179801236247a684d30d7604dc75b907901a600246c48079132e03820bac693004222244438fdd1ee2407c10f853b082a0a4c0ba4137801236247a681791e5a134c35d813682f302642a3805082eb1af4026853b02ea090a070c09900a2151c07041758646110417088e9114d038679680e11d6e014404c80dd1da21b1c16980091b1204de01080d320bd038604c8051001236240708547090d0386028809901c203e62a38f2c81c303e40708f4c81f300246c480d3031203e40ba8e15007e1c341a88f51046e1a3c09b41758312014404c80dd1da200246c4804d01a605e207cc18900a2026406e8ed10012) (ReplayFast.packedGroup 6 0xb3258cc7a112d52c463a987550d112c2e2158f5895ef192c2a84aef88921152451c899114520be322882e81071b1c041426f899609ba0c3c69d030d2b9e35e8d2c955b01345bf4a8d89a22de229ec4cb0a7924e626b89388a5b13142964277801e09da51cc041216d14ae224852a8f2b18dc3ca409f8d6e027a4fcc68f17751186215846088cb10c4232433584c20cd243bc04d13f1202608088088387070c43b487b8c8221ea1b5c44506d50c7e322831e945b195c62e40f984e603e2119c6b10465152630b85489143109c45049d989ba45aa4c7c02d23a504ce316813292fb016487b495d88a22b2a493c1c5124d21d621281e2880b194c43a434b869610121acc6af06b1009602180249117109c445494d8c6628b247cc06f23d9232e02190c69147195406a878d1eee1b443f6489988a22a5a44ac6490cd122360f28ae1019d21f67ac81e50142047a43dc44b10450dae31e836a90eb116c07781f890df308c610860882e305c4741482f8aa217c433247958b8e3e423c6c65508be1daa3c2c15f08ae0e823bac75701a919c633885508dfb1cdc1404671a14a01a42a5460388be2c42237c0210d26259a202c0fd0f290e0e7d48fdd11f10d66020887c813f1a3404f42e58c52140c23742cb80be03ec0d4817a8107020c896887e84eb07ec10189fa84df016c29e4241867e2cc211fc78d048108762bc8bb884370dbc1ba41ef80ca05fa0dec05b12b9061e8e9833f030d060e34f889881e700ec079417586f216ac5cb414b807e02f20a4c0430179051e1ac9160821f059c0da40f98f0a1b3c37e40df8102037a07ac1a9011903ce35682cb0469037e043801881b7071c0e2907e817b0b04446400b801633da04ec1a300f1002e30385fd017a153406d800b185200f404e81cb0392018c00c409d801630a406d803d017a30fc04e8c9317ca06f46018021009203e406f80f5194603cc03b82f70436347c0878d1281f302f445140f58392072c037801881bf095c05e809d1926181c2fe825b194601bc06f40db8bea181c2988ccf017a30fc04e8c93001630a42fe80af210e0a8c00680311806136402480db04ae096c65180df935a154206dc69f005e232c10e40bd813a324c0058c290c0e17d40e581c7015e0a8c06d8069017a03c46678531059e0bcc176802f0d3e421c68f8ca300621b04601825b009a2f2c10e40db813a324c069805d1806019c651825b19c6034c02e8c03099a027464980212285034e30385fd0396071c07882f30a9502f60058c29007a07240e58069003102be30381c50bea072c06880cb007a14c204ec00b185200ec0e281cb057e032a03ac0d70a99002e0058c3f01b603d403a8ca304da037a03ac0d31806013411d80db001630fc04e825704be351c65c86a7131e314403a806900ca338c637818303de051a03ac0db131e314435380d3180600740e481cb1fea333c28c81cf032a01d44448fa9112a474c05e8d23054608ca04ec0db01a6300c0058c3f0c0e17d40568537039207140e580f91a2602bc7fa827f199e146457b8019007e0272057c01d009a01dc44390451ee2222411d86070bea02b429b81c5038e01a40328ce318de2b9c363883509560a0c0a6814b16162bbc057887481f3034c601801d009a01dc4448fa901b6002c61f86070bea02b429b81c903961b7c4d28ccf1fea3f8c03484f881b7034c601801d00162f940de8c9301b6344c27282690d2603e4651804d151a05d403b40f99926034c60180db1a2609a4272800b187e07240e5806701be09bc65c81a100f622247d48fdd134a206c66791bd18a1037e1768067135a34aa06dc00b187e036c13a8ca281b7324c06d8ccf01ea034c601825b01bd03d606980f3977a300a06fc0d31806013400e8077110e411454984e9105e338a06dc0d3180600740058c3f09b2276448e82751122328c026825b00ed034e0058c3f0c0e17d405685370bfa01746a282f305da347c651854b01a6333c28c80db192603d4689828b1a0e13540798d0701a6333c2fa86030066314406f8597176103d6360876d09ae097449c40df806631440698ccf0bea180c27680891a26341c2cb825d1631036e0e481cb1829002e0058c0301ae181c056840503920fcc2fe81cb0a9a018c06f80db003200d416640df8c0e002c60185fd01ae15340698ccf0a3212fc2768d131a0e25344d240db8c0e17d405685370016300c2fe80d70a9a034c667851900c615440e483f3038a100430181cb003200cc01a8c511926036c689887b0d46348c1b2859d067e15fc5c340db89ae28e2069c063186102760e78c508017035c30385fd0aa2027465c800b003a026c0e481c501b6034c12b826d04e6084c6498d1311121a4c7d48fdd043e276416b881b0666333c6918c510082164c09f40d385de01244d6892300d6338c637818f0291027600580d70c0e17f42a8826f01ae181c2fe82ef12461532005c01d0092026c65180df18de027412f8d4704b632e4649898f0d4e314411f80f50015027665180490136027468f80db042641a406940db899a139426c8ce31a26043c66740d381360124651809d1a3e037c637801d0c0e17d4056853707f610041098889110e3ea47ee904501b620bc67186d30706437468988750efe03d41728c5119720e840698c9304fe03e459b8519199d034e30385f5015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fa31fc63f029a07b27cbc52b1f2e191a7c8cf971009229619188a49f1b058c12483a6828318cc0a047bd8d621ef26f7c05d1bde023a7c5c399081507be7ba81ee97bb10cc5ee47998186048c0ef439987321e627c0c78d084a38b422f86550bc60e4c4cf80d5038a1fe43cc840b05f20c3415a906303bd3dfe0d685e29ef700d40464f75802e00540784bbd977a1822413c5030a6214d42fa82b48f33040430cc7990661105e22287cd104e424c1be42d1882e18641684f738d521f0a7a8c63102463d427b6c413075e1524486c90d20913d76846831a85bb0a4c16e4f5382ca01740dc444f889e11d27a8c0c503c13d3e20988049c9734bc725801892671b5c82748a58526105445248078832201a1e4c615129a10cc3fb81c508a238b44c6897b07920d2c183830d12653d3622683c908e93d2e3298631124e140c7c98dbe8dfb10c437e4f418862102a5d8c6af0f812e5e02d852c90531ab439c479d90522e5c5d841d18bda07422b8c5710f390e2e3e6838a9e5b005c00880cc86871e8c30b810b0685209e31e88269e2b12bc27c43e98832191a11dc3e9064208ea784c03101993bb633e87629da31cbc2524eb7806206da75ac7910fd139e6366868886ff18bc39785031cf10db64278774868f15ac2b4833085f30be41a342dd88821d1c31e836c84770e8c11d82dc85c711143e6837f06d50b7e17183e705bd00ae021802a9d670d2c2054eb1802200540464bdb807600e41ae47ab885a2f6c23a47a78f5619d43d34eaf881e0ab209cc00d02713aa6009800d019d3a9e31788709b23089c6c84ea3885a1edc315839e9d3f00c40aa42f385e6267a74ec6290a7217fc2ce42f385e6035207bc42b01ed396e3dd8e5a9d273a4c01a835c81ef049407b889a9d3740cc71145078caa03bc2818fbc85370a6c06085069d331a9c351836295bb192c56e46838d0e1a0c3f6448989123efa74bc64d106d3a4e1ae8e7f04693a4686782ae8e771ab439d48278f9a209a0b6c16d02d20062601c7fb18053a3e01c803b06c53a2e3288c510ce23a0e2f88e578a163082717c62f0e5e21c25edce5712990d1e053834697532ea45ed4bdd8c661854717870701a90ac6318842b05612ea65ee883f175136fe3298dbe987f2de421581c50c62285c4938277187d3a061b08e7f0f261eea61fcc3f161503de73f80f706b939fe1ae86b106c13146328875718a137063298dc09cb710ac09783630076077a3a9c5030aa21d4c72d4b7f864a2dfa499c933081539f6317872f073d39ee0908d2e9a5b114c696416f8bc6039c0b74e7990e214c4739c03d218539be229885711bd39b62f186550eae140c5dc8e6b85f6152a170c4490e8e0b82734c4511ed5398e31485309cc3194c8ca4e5d8dae1fa26aec6531eed355e88b840a815318140548509062d352e6ab8d4b04ce357272dc5510eaa1a2439686af0a6114163a885049cb318042f985969a5b215c6964e038d92380a72bc35512f5393e319897b06aa0e7a725c15d1d290b1e319898d058e0e7a723c97f12e9391615f835c9c630d6c0f34e2f8f1a035436881409c5b114423a4e2b8daa1d8a6f6c6cb1bda1fa2714cd2f1d29389e258854e9c4b17cc5854e23864a0e82710c6531c3b178c0328f6a9c3710a409780c303bd268604689a10066077a70cc9a91eca0daa70acd2f03e137ee2148dfa9c071b2c41b4e01895e37fe325854a9bfb1eec1b24c318c9630c26fdc22d0d460d7a6fcccc31a3a099c64a4df793760daa6fac6cb0fd137c602e80911bdf003c0784ded8d021bea6f5c3490815375e697832708152646192815f1bae1e120fcc6531a5e07e42a8815d1321379e32985e31b2e3daa6ebc3a50db2094403381f09bab10a4115812f06b9374e6e28d2e9ba3017c0bd4dcf88a611d26e6c4bf0dd5372631e852a9b8f192c22c87e31b852b7656e85bc85b70b6c1f4837a9b8b0c9c07d835c9b871d5c41b4dc187ee0c9c6dfcd2f1ed536764218bd88e4f05840da45058e4e14126ccc12d06c5365e0ab8d2e853b0e7c3d7829d18dd30c661885bc9b2b12bc2794d2d8eae34b26c9c65123293646094835c85031cbc1404c238ca21d5c338411580ba01940d9411188f2148a002c115000a04423acc7591845363e0968327090d362e3ac80d49b1305842024d598ffa0a64205418582ba06126a3c05d0121351601d80ce890f055c2434d2f81d642f2696c6510ec134ae0dd8d29836a017c0484d23845604a41b142b1825e0ac268fc21706b9180e3c2815f0c060942127c8c5049d344e852800d2141341e32a8f768c0f072c303854b0aa212cc0784cf78f760d824a2c9450e45338e08e812f0031308e0e286510a0618c4611854a8c07019c3014ccf9f8e019c72d4cb987fe0fc41af4ca386521e720a3c147131d324e1af8361007e08d2637c5090e1d3176193801898a3140c3384bb18fc22ec261fc11d003130c62ff854a98531b5c3f64c238ff2409430486d70f2e16cc3f640af8bea181c057853698433d640f28039019d30560f28f5900724282601c32908152f96340867d0fd92cde59b836497af00f42504bcb802e05ea5dec7970d110d161a2840a9773195422f883697631f74344487d8c5a21f25cbc2990a092e1e1c985e296ff115c2054a0d91c628321a7c03b069d2de621581328c8f1c643234b3787fe) (ReplayFast.packedGroup 6 0x2c72090c0e910ae048409945cd8c22183c54f424f801e0034078412188be19447b586510eae0224090824f1a8e00dc6a281211851093e3ab885701d202240908bd701d603bc127845f0ca230a42a585031a8a3f8c5378a97199e27cc2e68aae93e729e410589f2999f1e5c6678a289a8b152c09ac5f10bfe04d42cb4ccf95a21162614c75703f319445dc845f03f12f5e3288bb908be380c37f87b90d4a07e42a585ff0be2167409ac1351cf507e617d85e282431d5c22f808901d2215c0908a6f1b1e021c0fc41218242022422f83c509f6123c6f3412188be194407480890bc61d5c5dc88570de204842a590970bfe0f1454b812d037640242cc43c590ae03a4537412188be19442f180eb0eae2ee429f84af23022f5c1e287b10b3604b4090817a97af19447bb8a6e97a306ec0dc811902fd19fe7738d611d7a098c33f44599e2e3cbc2698d76849f194412788d708b220da5c3c35906bd209e1058af28f0b1aac24c46038d562f5a2d9c51f16d512360318357806a0242044c08901d20d3642b899f026502260748857011204ca1a2c34d0689053e3fc8325029d061e0d98351037102a60128f7b09f502263c487870ca21d5c074884f10ae117c077848d0a9617fc044830f0152061c6678a6f07a60a3c04283570352178a1abc0e71a5e06141cb41878eae19445dc845f064a2e1c3f08a6f02be1e140e987dd036d02a62ff80ef08be071c1138d2f064e02a41ab88270209022604487570ca2152c28180ef08be1fe418a8603030e126c24c86af0b6d061e3fc86510eae117c07783150c0610a45dc881d0eca16cc1278a6f030e1f741b18cf721ce2a5c5f24b37966e308c5e8825d04d2352a611cb3704d609846a54bd19a9a098c7244b37966e2f4412c82651a952f4675f825b1ac52cde7328e5304be35523eec129023234ba0c3c0ef062a180c0e3854b0a063d541998f7f0bc6379c54b81ab003601145f282b50652439c34486b50eb21e5c0c387dd0d26087c4648fdd130225cc3748ad11e66461c7984ad18aaa28aa3eec0071d4a39d47288e850d2209ba0c3cf2f1d4236047098f03030e3d1a3cbc7970fba09741348d5a8fbb354c1318e508f2f3a846c0825b1d9919ce56885d51691180e0e38429056608ac6eb45b388be1d5c5dc8651064a2e1c3f0860314dd02263ab86510a96140c7aa80e701de2ee422f85b309e219cc04484a102de2f92044c08909f119ce240845f0ca21f745c387e10ce644341b1467381d6039c07780411292178a2d9c7570ca2152c28185ff1eaa2ee418a842909e212042d986730f221abc3dd4673890210a42db80cd09420b345f28cb902d20f722dbc429007a010459b45b388be0c945c387e10a0b443c1af448d8eae2ee422f87890f0e03a442788570ca21fe42d985b71cda0c3c3fc86510eae117c5dc85b30dae14fc3cb84eb091612347d6830f0eae38045dc80eb01ce03bc22f81c70ca214141e28ccf0d06445c6978c030ce60a3c572c3d314dd19ce1ab8673104f055c537479d97a22b942e38ae28a0b117c3ee8b870f3a32e428286888f3b09b44a48e228f2f14d4861808915bd16de077845f0ca2215c18a8e6d038e1fe422f84290a7e1d5c5dc87870ca2215c70085b7091612343ce8d2f078a308c1938791056630a41af45b78a6a209c0638e5a8b6714fc0e386570c6a16dc2d987971f2615ca628c7570ca2371c22c84bd0fc220da614c36502320f72537cad51505289e4ff820b144d0b9e1738ba68b6716cc2db416982c216f2099ca6f041608144f240e9885604cc0b488570eae194407485510be23e144e84c23906e300c61449858856071462e840a92bf2bc455347598cae2612150c6850cfa1eea074c0e902d2215c18289d108563e0c2f88c23113503a6074845d02d23dd41508a17056218c4628895e854303a422e816910ae368a076c205143903a63288757054220dc6fe875901da03a46a2816910ae10ac61085f10a96338c17d81df019e00c40d989d09a8b10ac61085f1078a0ca43c88ce306ca35140ef4dfd82d2215c6fe4da39a26368a6fec42b0eae3a2c6d1c89b13a12e8621581c50d0e445c60146c1974a17445d0467f9d7a3ba46d18ee31dce3b5c3608938878b3804614854a86fb11041be418789b2061a1c3c6110c1e18345e442e78b8e2e92150c42b02661d5c3288459038a10ac3fc83250542465417385510be2308415a81e485cf142c7d742a1909e1d5c3288459106e3ecc7d287dd08561fe40e283250816029c17382a1023a0064032806900ce3d542a583a1222e17c41c3895e85430c9421581c519ee0f14150838703bd0a86150867f1bf927467d889d09f7b17bc0824fb3864a10ac09283c719ed3ec6101820d141d37f611a8dfc9f4b04bc7d28faf0be22c2a7d7c7570ca215427d2c45908561fe40e28325081605a4006800f05ce03c24e8c9c7040a274267bc3610f2239fc67b4bd18b9e174c5e84e5b864e34ba6eac5eb14812f2e0098bca82d3117c42781691cb608344ef889b1bce030c21587f908be3d2c4cf80e7184219442f18757177242340e28dd49cb7215c5414dd582c23d6c5f282a118061a2436b909682d3117c32885e3133e039c70e908d0eae2ee421587f9038a0c943ee839302d2102c72d82a11baa34ba72dcb790cfe396c4a44fa3841a277a7cdc015001a)) (q (ReplayFast.packedGroup 6 0x142611585a488af260c22b8b370d0a19cc7998f2f1bc635dc7648ef905b2137c596445788520afc71843dd80ce0f742a743499ad20d246c043dd819e195c04488670e620a740338653085215442ff85f113120c141a981710f120c3c7b58e951c9e115c17d83dd21b21d643cb8a26853b019c32980cf0112195c71385510be2142473488670e620a72405c67d09791b067348866819f1e1c32b808900ce194c73488670f0215442f885090a9e46543c480cf10161b048468a6f062a05c41478f670b492626216839e9017194c2a8842b1d051b06713829c8cff0fdc7b545d587ee0fb41af417183b605c447c45a5885a17c4285839f030a0d6c0db40cf8ca6019c0678e69211a2b9418a40cf8ca6019c044865708563dac727845110cd005e00b8011019d019e3c080668a7f18cc1cf446d90ce10b4727813285333a3c84440eb8bf618142a5406780ce03ac14c8b791ef209d2090c41f16d103ae03380890cae03ac23686290a062de43c3812081d7019c14c8089107214fc210885d08a21e24189831101d50f3e70881cf1b6503ae5bc8f7901d616941e785b7841227fa075cf7901d613e427d80a9091e262229fc0670112195c29f42758cae09d22d2c5d51525151686185368533019c044865705320f4429fc8670f0e3a8a236c0a70622219a1f1c4df1df10f3e4ea89e313a6278431c85551256272a14cc47300ce2de4537424f838e2dfa053c7311d45019e0338311014d061e6718f58814f195c0448867030e029c4e8418780ce0c1418787890cae022443382990ca603ac07383cf14de3ddc4628187144e093c3cb4187845606140c343cf99c625ea0f7c1ef1e06131c78f4349898a35ca0f7c4d309be3bc2057c6ad0e81019e057806703de21744c1813307a6202a158c56f0b4907be32b808910ce0c4c033c657053202bc03380891746219c15881ef18a10ac61e8880a849f1b044f9820b0ba227da078c60f0c1a2a52033c0af00ce217418a80ef014f260c0994067815e0a6404487650cae219c21083d10f120c2c236806712be07bc06883d118de10840dc81bb0cfe01943ee80f10396029c82c87970692102c5fe826b1a0907be1e88125037502be14c80890cae1e1c057831310ce10b40f78a6f085a2232057c7870532093c057842d03df18bc1bf83e31cf902be12787890f0e0f3c14c80890cae219c210830b08da019c54580af03dd019e86f806683df07bc861803b145107be29a846b145102be0578503056209dc31883e3174204d40f7806708d603ac128c7971409093e127885d15bd093e3c483cf053202243b2865710ce1084185846d1516195c1279097182a09d41279097182a034463780eb04a219fc4e48c291aee09ac797424f98de195c29f85451246093c13a86570c6a071c2f185b7206600fc514c797139116de74085b708063f9a127c92300d2071451490a5049e03c433f81e503be35140538c230be637aa514c0690a8a0ccc07385e319c60bec0ef90a100761e5c3428ee31aee3b2479b81a112b51a165688a2884a30944342806698df3f8c24c90290d5e0d8a033c06704a2231433e83250f76324a5d1c42d0c5e0dfc73e872f07c52236319898d01422232303c6a30d4e0d7a1e7c65701122e8c1e78606974711cc56fc31501de2742545caf10baa2a2a4e4c9e70412272256cc4cd15252b5e352849e8c0f219c537842d131a2b844bd90a106aa39f214cc299061e0a6437b860709f12b1e10589fe90171f740dd47b58f6a2b5c2e78ba28f6b174c2e38ad88c0f195c14c83130112219c03483090dee13ec3da83d30376181c1a4832503b60a3a3dac65710ce29bc61f8ac68c0f0f4c2168d9115be202c3da86070942285c8614adf885a39f4240835e84eb287413a81ff13891ec6510820313c5181e21687b1073e21c43da84a085330a643c484f8891727fc1e2c20913bd0a7621687af073d0a6614e87890f0e195c14c847306160c44210885d08da0f1427d84af096201a42a2853f004a26240788607014e31bc601868909161abc31a834d06bd26262a28dd30bc50f1642e8421095e151429f8657049e071c1e245b7869a3a021e2c3c509f50a663c38789053a195c044886705322b7c27d86570112219c216878700d20c542db898914de365c3ee81b28b6f0afc7538480853312c427d804305322b7c18a4299885a00f42db82cd05321eba14ec42b0f0e12c429f8ccf10ba18cc1cf87af053a1c3c14c8314999f1e24044865710ce11cc18583111246333c50b889b214200ec59b8a2e9a970dc459e4ccf924612bc034879d09f602a43cb8ccf1a8a30fc8504d458856077c08e8d2f140b27241018a04999f10ac097803d03bd314650e8bd783fe27fa56fc0ef02650d36193834c8f631cac39784a0878b004456f8041008618d41ae834d88060ca47c341ef885631746718360826b18c4298412d943a03a610189de811303a4044834c8243398c29b84952185022609083090f0e02243ab8651199e0f1402e827d050e04d4096808506c61ee43d88bd701e2432c0538c5118de1a240da84b903dd04d602e808f1bde00dc09a43c5824202241e283d31ef1333e09080e90112215c53783d3025a3d5a09ac65108be2ee42f181351cd530a6549855515392f5e22f8de68bab17544ef4b1d8a06398c8c0854a8b4b0c9c2d24a798cfa) (ReplayFast.packedGroup 6 0x1af45d086e90fae06263b38cbc80f700743468b0080e7147c241404b84fe095c0c4821b00963284636804d20f6063c46d90f100e633340118ae500f101ce12b827f194241ec46d90f1031e01cc465833312b501ce13f8ca1009a095c15f8073184d012e0c4840307fa0e8403d804b0e7623646308ca506e61d9c5cc48d980961cec35c821b04ae013483d88db1ee243c44b88b0318e2063c4ad833311b2221c66848d98e76095c46582bf185601ce00e80728097086c12b8765061e012c37784e509be327466388cb0666256c0c78bd0809725c44bb89791ee23fe4878907b18c2012c1b9818f077a221c19988cb193101ee0c4821b08060ff41d0825700f60c4c46c8c61194e0dcc3c08b8d1959236646e804d12de139c26f88d880f7237439d89350d1a31c403d8ca4926b1ae437389711ee224d4272907b126e329a49ac935009a23ea49acc6106e62e6246ec6b90eca1cec46e8ca518c2329c34687710096063c49b86eb12e225e482290f112fa221c49a493789be134c49ac7d7193523763b2873b0d72013403e8f7112e201ec6398c7122461dc426f84d30fae319a39dc7fd0fee1cea03dc04d00fa236c878818f00f6063c026807d11b643c444384e711b3134c33a47d78da62a44663467599ba332468586d31521086e13f827d04ae30045f78bed043619d44448c070da62fd449a84cf17f919d612b91011ee225c446c88dd06e21af413e86e70cea1f5c2d58bfc91131ff43fb87650ece301439dc2c10e75086e12b827d15222fcc49b84d717f1062613f840307fa0e8413e82570ff61fe40c4821b1cba302a10dc7fd0c0a10242fd85f3043632846308cab0096063c36b893315221ac464c8ca9110e327c59888888437086c36b8d1b18ea02cc0c788db21e201ec2738d0e910f137c511421b809a1ff43fd87f915221a2434586b1110e2dfc10d8c230fe1086e10d8c7498471fec2fd87f90c021fa42df4b7f910e31b46668d19031e008c03c88891a0a2cc67d489d8910f221c6668ae589ba3412443c4e709be33220c4c27f08060ff41d0827d04ae221c5488b7f03121fec3fc8ae50fd2302a572cc2316622b92611c7fb0ff21fa463a4b3186de063c598893101663382598c7fb0ff2236446d836721e2440c03c85a100461fc466b4ae58ff61fe4572488784fa062413f840307fa0e8412b87f90d6a2cc46508bef18c2326c65584d31846221c82291790955308e0c784d300f514f629e8c9c966309f413f825716621b4468d8c0b18ea33ac26980b3031e454446d4b3184fe100c1fe83a116621b725e8c1a718d52cc62fd86010b7a2cc2581c68d16052e8e66c84c718192e363fb87f9171a2e7441f8b9e9743325c6318cb1126a33025bfcb7f17fa33742638cc896ff2dfc5f984d119892dfe26184dd17e92dce3fd87f91be92da665a84cf196129fe0f289fa943331ec54149fb8266286453f81fd13f52d8e5b184db09c2331a5b1ccc909ae33c259ec4cb19e12cc63fc87ea965b1a3c67e4ae58fd232aa56fc6d70b721fc2568cc9d00b6336a562c667213d2a463fe87fb0d661a2234ac6950af2145c23f4a8d99c233342638c0095171a443478cd495131abc3604a2994522adc38f8a9a94531c7438d8a9e944f1a4426290c8927710940ef469b8af21a6c3d4423f8d7a08fa47bc5031fdd020e12c808291eb017c01991c890ff0dbc1de88f510fe3dc449d487f91ee23d44c98f7110fd281681a883493ab15f459849d3857e00924e4c6c720e521fe3d4867710fd270e838821e895b41142564949805e08822fbc6210b2a17dc33248af9522155454d479d9f36460a09cc55b1511005600a81388f2f109c2d146c18c423da2309c61313fd0a06213885d05011a161d784688ce70864003454b8ebe19442a5463f8fea0a4c4e1852a8aef15243d185768a9f112c0f6438b8716153a163c431058d15c64228d9c88df09a4237441180422a3213bc1c504ed048620881208887110c31f4487884a38b208dc11b090d0cbe19785708c07008400345a580b63e221cdc44107351426032894887b3055c1ec4345838a0d4471283448a0b10ac6718c5d06c912ce2228b7288db082457944579ad2135c6c0430586be24041ae412188360482158c1190561094635784a0819f18e431d8a20814f17ac51b406780ce0c4406780a704a20c121eec5fb0c0a154214fc64b0b7902a61ac8cb880cf1e043c480a9019e06ec08c81290372029c033854f00da0f7421080190396142c2a88af70bf62f44192844d06160c4c20588af12460a7c71384fb008e009428243dd814e033c05482518376049409941d18db61a22054c0a9014e094209ac03d093902a63c080cf014e019c2a78789060a02a43c384210a9e0c2c189892304ea074458581e50072281459b8025046a19f409a81d103ca153c7418ea907172bdc25e40a986160c4c49180a8869314bc3014305814e2742128cb7904e905c61bb85ba826b140c09a40cf814e022432b878708e611b2054c4af096602a43ce8250814f1e040338653019e022432b8171014e1b020b8c0670ca639a403381710a9d0a760f7834882e3019c3299195053a0f7463780cf0cae022443387310f120c3c182855102e217c44c4845714de17c44c485ff18de2b142848b37071612e475a90d887171fac5af8b5b16922d8c59e838b16a5))) (q (q (ReplayFast.packedGroup 6 0x338412b817900ed007e68b8ce104ae00ec15f8239003e30f40de8179899a33d200fc2bf00760fd42f980650142061c861401b8b4234140d384d102f206f400d8023003a007c61e8ccd184e313c03282bf1472430a03dc00104fe328410d83fd08060e8c33a8d1a80f332144e4404f800209f413f8c0080931ff43fd8e788003086c025827d04ae084c0248bef17e61af4348804f17ea01e4000805317d201ec37388890a8e301a03dc6bd12e63ea413e807b0da6301c4448bf904fa095c49c903d17ce14340a8c03b057e428203dc7fd0ff61a243568c0501722fe203cc27d009e2fd435e82570ff61fe403c89711ee201f41218c0b06d22b7a03cc27d066a2ff2027c257172d012610982570092013c29684d30d7601e403d86ee80f3134c02781508093084c10d804b04ae012464c804d00f241ec7b889710312139466341898d7a25bc03dd1230eca1cec6684079998a1fec3fc8cd704de16e436b82fb0d161fc425f836906e9012612b804b0436012403c84df0d220624878897901b201ea0c4c2570096086c024807900f601340d0888680f71fec3fc8c9b031232aa03cc4df0d221ae4375897312e23ea47b8907b1952276464f404989be1a4401182570ffa1fec3fb86b106e61ae4375897312e225e47d48f7121e24484241907b0aea14343e1822704460d6c3a08c43194a066c03d8079182e01248508c3286e71ac426f86910ffa18143fd84090bf617cc3fb83890d1224cc35a86eb12e625e47d490f122420dcc2ba835b0f850e2626f86910ff61fdc64d80d912e63ea489085750f750dce6558c59009a066c443426f8ffa181420485fb0be6335c4998cc48427086c1b983890b26012c13780fb09a6095c29e852f003a084c346868f1a1a34942c88aac8427007426980d912ce25e40c081a721e2169410980651875164e13785930e8514be32d8a910fee1a343478c2d1a4a0afc2978a788cb7095c10d8373071209bc29e84d3215514f60278a91193e196c00e8c17057e265c654868f12a225c482287d919561b4429e8ca68cb7327c0d3865b12ce0b043478997195109be269804f04ae09bc64f8c43003e459c32d8591a1e21cec4bc8a6884df1b1c269804f09462a4436f827d04ae13e48a384d3003e16446258c490ede465c6298c590d1a1b441378c548e871acc385c7fb0fee1eea363c1a70336312a32dcc9f194a069c34689668b23007400f8c1087130dcc13e821b17de09f4548825717fa133c8cb8c0b0da2301c444870a86e72a4435a86b304fa086c12b87fd0c0a10242fd83fd0be61fe4201837317de2fd449986d30746302c603837111120e245fe85910cb61cec5cd8c050d1a1c14581897312d61f2425c8b948cb72a4435a827d04ae0c3c3c388cb132e30141998beb1606067c3ea89768b23302c12b87f918121a3c3c78b99173e1b9c184897316ea1d244b5438995221b4c60385fb0d6617cc3fe8605081224cc60587f91fee30321b9ca910436095c3fb83730b22196c64d8ce5009a0b0453c852f19b63074272801d0711196e2c8821b06e61acc3fe8605081217ec1fe85f30fee1fe420189330746198439d83130f0e199436386751a1e34e467f865b17511b1e3fc8c8f195919d61b88a728cc332940048d09009a139c4b7459184ae086c1b98661152217ec35985f30ffa181420489330d1a1ad433a85910dce327c4bc84e7034e454233aca910d6a343c27381a723ee448a330c25704360dcc64d866112f243c466e84e71371198654886b50d1a164467586d11606339a2c8d0ff20f50dce54884770eca1cec1148c9b19ca0134346876719ce1b441b98cea84532a4435987fd0c0a10242fd85f312661b4c1148d330ece0022114ca910da611dc1148d21194e1a34026837391f6139c33a42298ece1db467c421b84fa095c5f8821b195e2a441148cb10d9a1b4c65b8cbd0cc22a443668cb706e625e48788cb509ce2cfa1b9ca910d9a32dc46c86ee845308a413f8cb68453086c6578a9104fa2fc464b804d04ae134c2c886b50eca1cec65d81512245086e64b821b196209fc65b869104fa2fc426386c7009a095c3a187650e7632ec3b88cb284371ff43fd821b196e1a9c73c421b992e012c13e8bf104363304362825709be08a43698cbd06e63544330c7650ece1cec65d437389be008c026866112f108a613e8bf10046095c3fe87fb0d121ab41148cbb06e625cc7d480b91965086e3fd87f9031316e436b87e6809709f412b83fd08060e8413f804b17e2325c65b8c63009a1af410d8cc10fae2374657818912f243c44438191196906263fd87f91aa21d9439d89b7031232ea46eca910da232f42fd85f30ffa181420486b3126632c413e8bf104fe32dc12b87fb0fee24d465f88dd04461ef249ac68f04de32ca46ec5fb0be61ff430284090d6624cc6588997188a007c62f8cb48faf137c2698caf19621b5c548421b84fa012c5f88c97009a318c13f8cb704ae440446d8f7121e225c410d87d711b3139c65a47d793f232fc4cb8c45003e268a10dc27f009632dc64b825718c644047b889710d7a09f45f882c1043632ec2728c8886e71fec3fb84df13f21ef465f421b84fe012c65b8c9704ae318c8808f7112e223547d486bd04fa2fc416082bf1976306403d821b09a632c43eb8b031979086e3468c9718c644047b889710f8e) (ReplayFast.packedGroup 6 0x98405b435b8d62000411a8233006a32cc1358bf8816f2fe404b8cb280eb00042cf80b700e90d163fe87f70ef21ce203ac0dd00ea145c28c83450eca09bc00d80010b223454615834f02a21ac4620852d0a610d1613784a30c0a17ec3748733185501d62cf80dd04de01d41a286e91a2a1a5c00d835b19421b140a88723184d0d1603a826f0946006c1a284f117650d162cf807506b609bc37480b90946000430285fb0ee232941318c050cea153203ac7130b3e02e413784a3000218142fd81bd0e7601d41a28151182e098c33a8be6868b000420383fd1866303c13082bf186a434c1a280d080eb128c30285fb00e91cee25186050bf6309c399c03b057e42842a647138eca167c06e84a30036000430285fb0e4206f43898d1519421a5c391d18500e51c4e06e801b0e251c8613785908e271aec3488c7e8e170afc32d82311f0a0342374c7fd0fee20a206ec59f01ba333435386e18ffa1fec36486888d8b128c30290ae81bb331c137801b0d76037461b8531120625e42c8881119a116463fe87f70b21037636f80b90946000433a8bf304c6326406e80ea8ceb00d402e84f1012114c602a91dc817302e413787fd0fee14c466885918d5a1b12298c0b9198e09bc00d80010fee14c45a58b410e3e147459382bf183514c60be8674837b03742a6417d8d4e128c0a5c7fd0ff61a2405ec6c901d502e6137800102fa052c05c86a702fa02f4083826f003600040de8e590e1506f608387fd0ff617cc3fb86010b3a33f45a4857f16a62d7438c86890de22d6205cc17d017a00b4083826f003600042f987f70c0206f4358859d0b221aec05c8cfd0afe2d745a787191b3502e605c8f9d0a61164667a8d190a2e15fc5a741bd82fa1a5c05e802d04de006c00087fd0ff61fdc3fc81bd0b2233d428b8b5516ae120c5a887130d12244c3b486b51ee2345c4b4906d0da2328468d87cb106916460de817d04de00042c885170ee22d422c8c17d0d2e006c000834f183e164403941bd82fa1a5c05e802d00361fec3fb8765037a1aec3748d9b12e615d42bf8fa901721b820dec76502fa1a5c05e802d04de128c00d80010ff633d428b8b41090613d448b803512fe08d4151914b1622345a0bec0bd04de006c00087fd0ff61fdc0be8cf90d5a1ce43b281bd19ea1aec6cd85750afe1b863dd8cfc837b1ff43fd8721169105f60de817c85873424079886e82fb02f40838e590946006c000817d0dbe13c45a1857b0afe34320bec0bd020e396413784a300360004161817d0afe2d0c27886e100021ff43fd87f701e61ab461386890de21ce2161c0010a322d3c2bf8d250b3e0b0c68c46c585821d022c8cfa912e6289a298c6bb0ee235420bec0011a4a03cc616414b8a2e2d4a05ec59104de1b140a5817d183e000401f80bd0a6233e205ec001017905f600080f302fa33e2390c6f10d1105f613784a3003600043fb834f057e1a9c27a8b4b16821c7c593414b8d8a164401f826f0002052c60f82bf046205f4373c12501a1052e3628591029633e428f85928d8f000409e4073805201ca0a5c00102951b162c885930a2e146436386c48dc31a9c000834f18551b1e01f80010d4e0d3c00080bd18551b1633a867b80362a4a33ac4a309e1196e15f817c8b3f128c0754591989216442c9c26f00022d4a2c8c0010a2e146462980f3182116360cf85a71f422bf229ec193101914c628f8b528a5f1fec3fc86d907221fa2296ca8b0d764472235cb4b16861e8c597413d806a0d440d78eb102790e264b9809e837b1ac40de437399421f1c1fe8403196e0e8c12f837116750d6e3fe87f905de38aa1abc03f0b190cd665d826b1809090e12f907a837b00043fd87f70e1a39643dd401b897e090c00d8fe3037a0cd426684c7198d0cd65fc84c117e506f612184bf00363f8c0de8bf5198a136466d401b803612fc00085fb04de0094548846b0d921c043998b1c84df000430285f30a6603cc298401b84de090c0de801b180109be12181bd04dd09ee13a8d2713b509be82b8bf909a6336a121c24300ba17ec0de86050a99090e25f800106ad084e27084c919c1074666e8b3d1a0906f625f8001037a12340e841bd837a066c25f8213199a089e7f1821d800218142f9814913a614da109c1bd097e13942738213043a098c66386b302f2327210eccc715221b4c67d8a910d6a000410e8b03043508767f1850d00020094151897322ee0874112c7050ece1c8a10ec0010437052467c4213837a1ff430284090bf617cc34586e102f224cc64e8cc700020ff4201802b165a0d4c1d18cb51a96343a0e8c19b009630020dec1bd09ae137c25f8bf9000212320dec00103362b9460084bf0919066e35380488313008c05c41798ffa1fec0e8407ba2ee2c6439040798b2a0872000c26d04f60002027c7fb0ff23972025cbf909c22ff200ec7fb0fee007200fcf9d01b100761a987bc803705e4670400184fe013c000821b0096095c3fe87fb0ff2006c00e86890d161ab435882251a2a346400f85b90fcd007e65083fd0fee100c1d18d1b0d8a0dc483d878f0b3e2e745b387170cf5007613f800100362a44650827d04ae3384546807b0ff61fe43f387e90b420da403c401b809e000413f8ca1009a086c02582570ff21ad433e807b0dae1b446708d1700361fac1b4824311b643c400f8c27003a)) (q (ReplayFast.packedGroup 6 0x43fe87fb0ff203cc3748345183a1e0c673851919da1a2436586f1167233aa014c01f00ea006c0148cc517ea33843908ce50a2e1dc40298c1d01562692014c26f005a01ec0148591180900a639080291856014e01a826f000217cc3854029820608443908d090ff61ff469086d30d121ac4692857901361a44031801f04de006c00087f9005214644d28fa912e603d43b287630a8e0b3c4d68c41194a014c07140f580361b9435e80f5194908463fe87fb19a2334c35686d30d11040e13781030b223342081c6b7003e1db400d86910dca25cc7d489a50206000430285fb0be61804161410380361adc00f876d0d221b944ba88d30205026e00085f30c023964386859480f700b413785911a2900b600f826f0ffa1fec2f98601013601ec0168ccd1a2e145c36986890d62346468285950af234142fd85f30cce19745e1402d805a334c3fd87fd0da61a243588cd5003e1dc43468063003600042f98601199216547da8c990d7a1b944bb8fcf042232bc130895718ca08940d48f7a844b32bc1fa8403188e39fc19e89d48423007c00d86c7188e19742be81990bc100b60318001005a248c0bec9ad027b0bb41ee40f58002248c3ad8bc4805b007c28b802d1a16007c13785fb0be6199c32e8a98805b007c28b87710d1a09bc3fe87fb0da61a24358802d01bb32a42f987f70c02165464f8579178a2f243c087ff195900b613780010d7a00b4057c26116a500b63fd87fd0da61a24358801f003600b41c6903c805b006c016838d0036000423f857501ba15e462b813d015d037665a86c7189501ee04d801f04de006c00087fd0ff630046038bf30d1a1dc436985170d121ac4604817d17ce03d4408897312e23ea44c9898f08fe2fac03d867901b22fbc15f90d306660d443d28bf104c2037207ac0f5180105f63b8868d134a3ea44b986e501eb1af45f780d980de26b204dc01f0036026c6008bf30d6e03645f38225134903663a2826f02a20f7204dc0d90d6e007c3b4870504de006c000809b013e25c44ba898111a603d461b8151183614742af40f58e9e0b3c16c89231931026e00d801f02fa1ac406c86b701ea006c00f8211013618042f985950a2e1a3401a876904de000420191771f52452c4d28911054630b462b82310cb61b1c23080d08137026c34a4211803e145c35b868d00363434108847f044b3ea407a42118a2e1adc34687690e0a006c04f807b12e505f606c8035000208d415f8035000208d4151868d003e006c0be8c1b0a3a027c723822482fb00d4000823505461adc346801f0036145c112917701eb25cc40840d9806a007c3b487050036000466686970a2e036411a834f054614b461340d98d62346400f8ccd0a2e09bc2f986011a0a16542bc8bc681771ad436486cb19ce33ac382878f12d102e602f80f4816f098c026823e815f00046578cb5197e24443868c4481373ea41c44073a02e3e7481b401f84de007c2c88cf8803f026c663807519b6066c67a8691003608440578cb300ea336c0cd8cf50136331c348801b0ffa1fe436980b9016e1d943b182bf05de307c64e801f00e502de04d807519b6066c67a80af196602e46638691003602ec37740af80ea336c0cd8cf5015e33f4663801b000202dc64e8fa700de0e4467f80d9135a33ea06cc6b90f1e1a44382809f12d625ca05bc07519b602bc67e809b198e02dc11780d902f9084667d80bb013d03660cd8cf50d22006c00080d9017725cc7d480730175036606c826317f2018c4c3417d816e08bc0cd8cf50d22006c00084070c0a100c3008c49131e3ea44b9809f01b233ec1318bf90a8e0afc0318fdb0e5222da05bc19b19ea1af4348801b00021ff430287fb081217ec2f9893306ae1a2467f8c490da61e3c4c78f6319f502be03a8cdb033633d466380010ffa1fec358870d02f21a2462486b5003a3274659826104aa33c204dccc700ea336c0cd8cf50d2209bc00d800107ea1fdc201809b183e02bc67c851f00e63ea44b980b719fa1ac4386835b04660a940bc8b5516523a4c64e871b15ce2fe205cc26b04c22fe47da8c9c815f1ff43fb80ae816f331c3fb851f179e331c34880731f5225cc04f8cfb0a3e1ffc6808b6f0e361e045e6409b80ea336c0cd8cf5198e09bc00d800101e600ec8698cf9046a0ccc3588cfd016e0d44624857f131e026c48c89950f4e1c6438d8b6e816f01d466d819b19ea000401d82350d6203cc67c826f016e02e206ec0dd16521c544b440dd8e2e25a205cccfd198e17cc3fb860119e216542bc8b4f16561c7c5ae409b8d22263c0a38fa90cee22aa03ac26f00ea026c60f84a30c0a17ec39940b7800200ec11a90d307ea100c6598e7f04d62fe4373865a813709bc05c80dd00ea05f467a84a3016e164404d8cf90d221aec00d80010c0a17ec0398fa912e614c410883511966098464e809f037a33ea298c69100e63ea44b9851f19fa17cc3fb8601189216742bf8b6d17921c6c372409b8546037403a817d19ea1a4400d8cf9013633ec3828767057e307c28f852d928a01ca04dc075013602ee15f8c1e813701d467c82a301ba05f467a86910172128c00d80010c0a17ec014851f00e6245c0de8897193a098c5fc86751872026c05d40b78d22006c00086050bf61ac42c8834f19f2307c28f8073122e25fc1ad82a3044a33ec0de8c9d04c6) (q (ReplayFast.packedGroup 6 0x1b2c34486a30c0e1a9469b859508d508961fe84030f8e0e8c59a40f99d3e03e410d418d9a02063466c84d51a2106366808225051600dc68884c9031a33b2112cd1d09c234420a9c001192a08946618df904ca09646068cad0066054a117ccd904531354680422584ae000464a87fd0ff60894606826904b6347465686cf0d121a9466c8d01044f136454942258c0a17ec81f88fc843b33646988001192a101c30283f50be630bc1668539055216ca10dcd311a02000464a84070c0a0fd42f98537185e0b3428e82a916d503fe07f8f9307da3d62108c5670b2907be2298e9683cf0ffc1f8835c83bb086415541bd86922ec41cf419f927a24b20cdc5ad1a7106262ad807580ea14aa0bec86521ad05a632a81488273113409c4151878640120a5c6390a550526429881882730f0c4cc410b9012102a081c5c700e903d6224863e81e7114c7cf40e38e3a2bba06ec6170aca042c2bb40d99f22229a037c57900dd02f64578559027102ee3978614816f0f0c23a40af90ba1cc447540ab8866079a04bc421012d027e22f8a968137193c0b44097864a0f0c1b0407b864a0f0c22683a080eb409c331406f8af6385a029c8590cd9010e32185bc805b1144454402b83de134427384dd1de500a626184cf1ad5009626d8d74800b073c0cb800480471a7401789c30d35007e20e871b0c22201200ec19f0779006e3838eed0e71002601784848003007400f8009004632cc678801d15221ad4000802b0666006c2fd83fd080618040128cf503361b2c3678cdb19fe16ec1d18ad10a7a2bf42c68c69034e31241658bf8804b00240118cb319e20074548801b000200943868c49033e00a467d86d30daa1b4466d8ad115fa33fa014c00919e2008c6598001004a1c34624819f003a00ac199801b13a6052460f8cf9013e25cc7f581cf000900960048cf1003a2a44000802b0666006c67e868f005233ec012800900360074548800100560ccc6788cfd0d1e0fd4011840306c21b7c65986b512e625c44c990450f521e3c67f86d70db2336c64e8ad10a7a09841ba89c918d20da42d082cb09f2089a014c6d30daa1b4466d8ad1008633fa012c09f0435007e2ba80528013007454880090dae01d2004c01d1522000400d85fb0c02002400f8b5f169212d42dd401f803a009400f822709d603aa00fc029005a007c00e8a9100021b540a48ca504c232ea004c01f003a2a44000806f00f61b4c0a4800880f701ec00f801d00020524690406f8002007400f81491a1100a60378025003a1acc00085f30c02025c014407b80ee0094000801d09d6123203bc74501d5002667285a7001101be00e8053843a1202021c78f228242143d4402d804a007c00e80010cf613bc0a48d14804b008c012801f003a1acc00087fd0c0a10242fd85f3029233946028cbb033605e44998d1504521982012c01f003a2a4400089d30292301461580231976009469089a7066a097c68a86cf1949009665d8c0507fa100c36486d50da2345465283a3001209ac6a54023803a08740168480803f0074548806f0bf617cc333801f0fee1fe443180231569007e000801d004a0c4400f87110c0a17ec2f98053037a010a029c01d003e2a4402980758da203aa029c01d003e2a4435987fb16221b7200fc01d043a120400089d3044e007c359817909d62fbc0168be718022fc428e80ae803f1c4400e8a91000200942fd85f300e2007c11383110de213e43698043958a1e2a00fc0710002007401583331522089c10e8481005a010c3b4805309f21b4c00f40538d921b2c3678d331a1632f465381a712b5010e00e821d090200b4000822700862a44359805300df066c05e405380e21ff430284090bf617cc27c817912660dcc68d40438cf61b7c038801d152212c427c402d803a1acc02180010be6180411b402986ae1662011c7710ee6347200fc7710ed2345a00ec001005a0074491806f02f90076029802d033600a400f801b003a333465080230d2e145c0268483122e2474469889100ee097c65b87f70ff215742af86570eca1dcc68e847310d100760298029003e09bc00d80010ffa1fdc3fc87710d1a007464c826315ce02dc4b882cf1ee2164c28e8c1b069e054433e86b1186e335443b8cd30ec61e0466c87ff1461007600f80530ee200a4137801b0a2e06247d4897315ce01d41358c97003a204435b80dd194d01d600d802900a6007c3b888c30311014e016819b0052006c3fe87fb0e42334468a802300a6348436986890d62349403a8ca50d7a098c0268bb480eb1c8401680531a42000406c40538e4200b40298ca50002248c3a2813c80a71c8400f805319a21464615802d03363454014802304de006c13182f702a23102029c02900e200b40cd84fb005a066c014826f003600043028b410b2234541318ca512461b6c03789ad05da0e2a016c26f00ea00b42c88ce4805b01d4662802d19c2007c014807109ea09bc00d80010c0a17ec28b818916823ea41318973193606f404f8ce6805b00a403a8cc50046007c00d86a7005a339434b85170906245c4bf8053054601ec3708ce680f71da48a5405380ea331400f802d19ca145c014802300361a5c24189131ee21a9c00087fd0ff6077434486cb0d9e02ec6758c9b19d2090c1a98cb0805300a4353819b029500b603a819b198a1a9c00f826f0036) (ReplayFast.packedGroup 6 0x60c46488cd1ee241147fc80571ba2016468d8371003a341202cc5a105f6338468284c31391015e65b80011922328412c83fd08060da41d1883505f63382027c0730002324402d8cb707ea0ff42018c6d00b20ccc1af835d120200cc6668fc50d3e00bc1d08ca104b2015c10f88c91ee201f44988d1b009e338202ccc6d00e60004648805b196e016419d83391a32313c4808033199a3f14650808f000232440318ce11a0a130c041405980e6016c03b82711f6a016203bcc6d196e0ff420183a119420dbc0c58ad2809309c47da804880e7016c67a8001192232dc1fa85fb07fa17cc201807303520d746278f591a0a199c19c865d17062bec10981cf05f6309c68d8e9f19420e8c1b88b7c80e717ec549805b19ea00046488cb707ea17cc2018073199a341433381b50cba24041af8d190676297a039ccf509aa3412037c2a91475016e0048473213e17ec2f986668097012c27284e719e101660758049827a248a011c5f30c023d7a010c66710c500260008c95004233b40248d1d0012054c62d805919b21a7c68884c32212244c8228023195a016c4e491410b4201cc69c40238046008467680491a3a0024688815318b6000464a805919b21a7c26191091226411403b8c0d0af618042f9859705d601bc48f8c7703362eda03bc001192a096c3ec8cad0a5e34e202cc02119da012468e800904ae008c35283df1a721b0c0a98c5b000232543fe87fb1a22169c03b8059124a1a241b386cf195a096c02d8c0d006e024c63b8379048901de6888021043633b2004c0491a3a008401185fb0c0200245b98073072616f2004c0210bf618042dd8008809b12b44644009809a00245af80491a3a00846768023051a30342668d00809b012468e85a100e6013469c40738ff61fe436587e6809b008467685a71a2100260248d1d004600248af8cac8013008c0248d1d0512012468e80731a6a1b2402685a1004233b40008c950ffa1fec3fb87f916962d3487486891a6e1a2c3528cd90012235441a83690f9a1fc469c4073804201da026c021009a03aa037c5fb0c0201ba02cc9c9095632b402c82eb18ed013602680491a3a00846768023000232543fe87fb0bf61fdc30086c905122d2c87486891a6e1a2c3528cd9001224844e48cad00df0bac29785c4801300bc7d48fdd00121e8c10f404d809234740118289168900860008c950c0a00840268d1d04ba09a46568c0d1f6a23e436d81d315ed0136010815318b6095c0008c9507ea17cc20186010d9a43a469b8365067e02cc66c859d0afe2e2a010cd1100de34e42fd83fd080618040108cd9009a31dc2df85ab11f232b41d58379171e136c26e8d1d026e3032026c02119b208a40378d390042013468e86cd0ffa1fec3448cd90be6180435180791a6d01360008c9519b21a7c01780230ff61fdc35c84db00e6095481b8d3718b625cc1aa80fb03563ea41c18009007215d47b9821c804301343668d1d044a01bc02686db0d9a0274656802102f2303204ecd39195a17ec1fe84030c0231dc2df83ab02e901360378d39000232542fd86010166347434980e1177625c47b8804d18ee16fc88088f91959013603780b301c2008c0bc8c0d0042205c65640218002325469c8d1d0d262eec010897921e2013404e41798b12008a070c23101671ff43fd86a50d1101be54980491a3a344436b80b300de095c8c0822e81671ff43fd80630d12303435284dd19b101be688806f181a138c680406f8046012468e8d110dae000464a83f50be6100c300828d230243a447e8cd90b2a34dc62d836500de0902024cd11044a2a4a011ccc30166303407080231a3a012411a8001047e3252024cd390046347407080b3181a330c0008c95009208cc676823702f23e9c0ed8d110d520bbc18484e71a6234d43b38bbe846f330c0008c95181a0994656828f1a9508ce34982650042134c23790c917260ecc17a4049804634746618001192a02cc60683f5080634dc1af833b170a139c68840239986000464a80b3181a09941fa84031a22069c1198d39009234dc1af833b0f1e2e144ad802309a232b466c8ced0d4a05e2024c2331a7202cc6068cc31a22069c0008c9504ca00843fe87fb0d461a2402486cf19da2c4c656423396e603860598c0d04863474119823719da05e40008c9519860084132836904be038469b86af19b2098e26f8a9284bf02cc6068cc3034e3442121c233046e33b40bc8cc3000232540598c0d04ca008435186a51a6e336416b88cf1fc22764688423784661ff43fd82431a3a1b3c3448273046d090e0008c9501663034661823f834211ba119c3691986000464a80b3181a09941fe8403195a0e8c1d082fb19da20d411988da846f330c0008c950166303413283f508061a8c35286071a6e2e8c19d8b2e846b013c6764233a1e2104468842319a3a08962708d0084371324680418d8066017c0d4808e81f319f43f340b3998600041fe8403031a03e46fc8d1d016634e410d8cad07460dc45c9421b84e20892059cd010ffa1fec0598cad1d3e3ed436c8689185e086c69a86ab0d6e1db449c8cd88167000464a86930d7a1bac4b989711fba3dc440d80b318b631dc07d805f05f606a42d28cec844b34042fd85f30cca2b6c68840f9831a330c0008c950ffa1fec1fa85f30fee100c300828b01f232b412c82251a72))))) (q (q (q (ReplayFast.packedGroup 6 0x11720d1c1e508ba0e8c4608915205a2a4c0d180bf08dd07960ad81170369068e1d1893b03ca045c2f785f108de0a5c7ed80d7034607b21c6c7c7071911be00c80df1315117606183fd81da2a0a1d9c2cf1525030e1fe83b306aa030c41c831108ba3e04235c11d02d72afc4238ab8823b20f44208ab681870d5455d88990c9e277c22885e302d600b4566811d067e3d8469780c31276041c1888aa708de298c2e9846b0bca0082237ca6b032e296a235c5d3032e08cc2ac8a7088c31e8c571445d823a00b21d9c45d06a73e8c54141978766065a08ec11d06a511761fe83e708232a5c1fb8ac302c2039c72582ef1251100654b83f702c2046c71443fd87fa0ffe5638a8287fb226424543918ca6253c6df41bd8a061e4c3a940bb8e5e086c05d8433038a18bc3fb88710a06194c2da8793202a1abc58881bd072214a21fdc0c300310fc636584f685bf08f416f43e7885e1e621a4c7f90caa08741a443dfa19e2552082c0bf0bde392c0c2810487bb21e445a43838ca63d4431880511d2a0e0c02743bd8c521b440e386550ff2140c3ae8bbd092616d215ec2b3057a102a1d5c4510746379a1d2c12503690e8e09180c312750e5e30b87a3100d0e462e18066871b0c8c1be438b9c4230fa1c4c9a100cd093622f87f7038e109c0b4885311460be48c4878c80d72314126806b07dd0a6e14d801884ab386c7c2889b024a17bc05f818504aa0fdc0828e4a815f18cc057407788a21fdc329807704be3daa1c1c0c103090b6e47688e7087208f416d43798c561eb4252413d8ea204f21a4c493092a01641a4919486a319441a840e18ace0384281848900721eca1bac6cb06ce1bea1b9c4b709e50da6040898d018b0304062801886cf1a8c350821a86c312ec14f435b83c60fb454b4357a0a6161a08ac0a1036604540188018859f208c41287c70e8a0b3a028c0e700a10d56327802d08a226344bd80390bc506ae31981aa86a7386c69743518ed620dc3ab886c869f24342f5411d8ade05ac08e8396835719440d5434d88a2379a1a4c8f70ad634ba1a2c6510291047e08f889e867f1094228808e809310cc3198049015601041ac84a10d56086a19ed137131a25ec01c899e833f14840cf8582866b189442f866883f3267c2a381f885fb127410842f78f46415217ac49b0932003440542ef822e392a175d03b0cda0b86312886485bb189c217881300723d6216cc4af053e30c456e856d0ade1df44ce8b11092234ba169c5ef053d0b3e25791ad1c010b2e3f185c085870dbc76242a98e32320a137c42120dd09ae3288dc284d318b408f859c80d301a40ac42658c4a0e7a07fc40f08d1014632985030c6234bc07f83fd07ea178c0288f5881ff071407f860880ef109403b425f886622320a4c453084e18bc0a441e5885e079212dc645060107860ef81e107da09562f685e2848b18bc768424388923dba044c0890ee9090611e8942847f0a4c170423b87f617f43b042379eca052a11ac7571b2508ce30883c10a9108c6214814e845f1d147004229a18a125c5a341719f4e05c2112c67d0939087e25f86ee843b15a447b421b886614fa014c4d10051052e420814a827b213c09e40b9806602e2041c64f0105054622681508423188410842138d3e25220fbc6410a9d007e423801e83eb0f9411d41d3882a0b720c3c42b030d0746200834c839f19340d5c42708a605220d2c56700e5068e0a180728293214c025814883431fdc7a0419b88ba102a0ccc7c50c420bf20cbc3230685065631c8824815718cc055418b907614aa0c1c32301e905e645d82d282eb05d40cc81a3034a35020bac1751ac2065c6a14175834206547044153936226d447188851d5e0f9c234413d8e4a04f43b085ed0bf23eac1f8870e827b0fb41fc8fab0be21c3a02dc7df00b503ee5148a3b147e1c6452140eb80523592066c013001a0332070c64b095e4342064c5210bd2160a059c6a31f59027628788b08097012c3b540938ca6023e7b58e1d10f9020e2b7816b0b7d01f63ef87db0d1101e63198737019221c203bc4511e9501ce257829e80b719343e940598ebe1d743444039814200e4028405789ba26e2027cf6b07da0792025c6d10a4e3eaa024c03d06921284357839e80471594010c6170aed007601b849a8013235c1d2824c80072a4c00e80030042002436f81d08043133c2708cdb001301240254003803a000c025801d0dbe016c0008003051e015c5a440038012016c00e8021009e2a4c189830f06121e1c1fa85fb07fa17cc5b180370cce008c7b589fb03ca3d640c689010006023c0f18117151e40a2011c5f30bf6199c01b840907ea0ff402e8023031a178c0fa8a7e804718141fa85f31eb21514011404f80b600740278a9280af000402c805718f90166000826704c231e2027cb63006e01640c689010122000e00085fb0c02018c02e85bd009e000a02cc0371a520252010c0210011015e133825d192d013e2fd86010b7a0ff420183a100020fd41af8b6904ce013c02b8c9f19ba31ac0c5836f1409015e26781a519d2326c633887f06de17245bd404f80ae133c0274057996a0cec686404f99d20cec658401d803a00243c480218bf617cc3fb87f90041007600e8c011a0a2a4c2718cf4803b016c039804f03ee00046488cb7194209648218011006600dc6278ccd0672) (ReplayFast.packedGroup 6 0x173c10180ab048201dc1d94241815e2b844bd824108a20e42120c6390c1e286c2ac866312c23d940a58303141102ae0168aaf0b9e0ecc22a824101f60d545bc834f0ab2122c55b847d147e423405589b1083a29440568776869f18e4307866312c2258c7b289ab08fa052c8468a3512562952120c3b308ba00b4557834f048226ea1a7c34f08a2194c70e842507860c4c1c4848688bb00b455784250766114419f4455805a2abc1d985cf0c72183c188845516f2386c245866306061172245c4510c72156455286530aca39a42f180e7028605b45cc836b0f9a150a22ecb79084a07144b089631eca044c1b5835307860c9424384b70212041c1af879f0b0a293c0a58aa488ab00b455783b306220d5622885cf084a18e430780930cc642341aa40938ab2024c55b435592c23d941aa8a5502962ada1aac963135625847b2835514a20fa452343558296024e53080dd01262a921a9cb99029629221a7c36b14e50cfe55d8a6301ba024c55342419356375455d41c383860d3a117c203163d00b6016908d0259029e0538a84839f24ac59141b18ab22c820cbc8391f6e05be32b84ad0ae221345f0411d8ab224aa016ca9d14a6277c1a9811d0916073c55d8353023a012424581cf025a34b4326833f1482117407d82b108a600b420e8acd156a2a9c539816b02de065c05680ab14c505ae2ac852511ca1bb208eca9d023a295c08e824106a606c44e6864f0a72012431c832914a228d41aa833f1082295452785d3125504761208353023a05ac01680d713c601244ee814b137e23a411f89ca82d70474576811d0482149c31c811d048201244e5852103c904761a9853d048214fc1aa811d02d60d4c120853d0a7e0474327833f005a2b341aa845100922afc23d84910a5203ec5558a77136614940cb80ad14ca02ac0b7411d86aa04742248639005a193c19f8355084a012407d8c150be208bc2ac8454845f012431c8ab708fa2a9451f89a90ba63d944958825045e02f229fc53f0a8914963078915121214922a2c203164914fe10182410a7e2104590453f8c72080c120804903ca1484503453d84820d4c29e89e306a6090429e85270c7201244e5852113b914f6104820315e600b406b804913fa27a4501874710820a4c31c82428a431564071442d90822c12120c24114a50ca610489ea84830d4c120812d06aa122a120c9df06a60ca401680d70c9e2b34024820903da27fc212833f182a0c4c22e85f10a7a29dc522847b14661104149824113510ca602483b30a420ca413a43b384062872194c9e10f6211244e3863906a610944e585eb135226cc7b28915114e1d1421689d706520eca216c62d182a10b229ec449157618e452085eb125626a47b288250e8a3804614446d840611b229cc55914a10bc614982f08a6f11243fa88a4839f18cc0e745318fde466223ecab70bd628fa23dcabf0bd62912216ce5715ed103e41d8f9685b70ed416d42ef82460bba1d1c84907450d260e38348874b0f441d2426f889a09ba10ec7fb043903762e580dc850b0a143a64153881e054a0a0c43302810f7606b824280fb213c09e842d07ba1ebc2f785a30e562b3c03e8ca287bb10b43d785dc87471c647a7434f88fa11ec1ee4179852605e211cc413069d05e620d81bf064605e2097c203162902ae215812f03bd013e7b583f90746013a01fc239007e00ec055452d8d9a16ea222c4450a5902de22680b68a5f2af44208ab4894300dc250452d88922922294cab90ab22a82293caed10822ba2290caeb107a2bb228ecb2110822c9227bc4f70b8114660ad80728597059c165418f831e38f2054c4810151143e340870289ef15b43f4416f8c9605ba279c4b90d9237fa128c03704a1137e00384df04ce096476544df9dca097475d44d38cfa223a25bce4503bd042600084230566042225aca8310962aea259c4e709b6359a258ca83109a2ad202dc75f00b512b65d78841175512ae2148f8e845b08b402c44a5895e30c214ac037008206ca0cdc7f9052a066a242c9631356121224cc0bd1e71125e5c08bad0f462e92248c9e30ba62aaa244ca7d150a152452c44859576120e5318549154d11fe5538abb0f46298a22ecaa70ba6277a1fdcd590e710fc621f844909650e8e2f88fda82b705940ad40bf817e0fea061cbcf178211e45ea4049818607fc02489fe871b08f41bd404980920c0c22e40c3818628721b9c20515050ca62aa902c82b7056c00c4049809220e422e831108ca0ac655d8847156907be5918847164107b655e883d1575079650d820313b906c650482031399012606180490259068e4e782031415012622e842f10ea0e8c0248f85130604941e882b1113617bc2f680bf003205940d8806100c601ec2e28cf707ee0ca446f9091212d0126529845d10ea2a9c22e81e508ce2af47b0845d03ca02bc43a804912f6045c4c680bf074600640d180bd01be0dca0d1c0c308ba287422383a303ca25ec08b898d017e00640b288751ec2012423380af0c7603c455a814b138212ec48a866312be068c14f85c101be0f2c2b683f10fd10796529845d10ea2a9c55d8a6303ca07b47b08abd03de08de2eb8a9c83df11741868549136626a4476841901862874223863b1ec22a7455a8a2f034625941d683cb0e8a29cc1c681ee83db298c55d8549135208dc55a41e58622)) (q (ReplayFast.packedGroup 6 0xae406d8a9d142e2f5a06dc2b9005a18ec02d842114a6016432b804902920a04101827b1f72036c4e589e10c6203041498f59030e0abc4f1883d0c96140c25d867121a21d141ee4149809200b431d86570292080c13d89dd1396278c3188b7904ee0a4c4208747030e090c06b82548293012401686570c9a0524101827b13ba272c4f08fb9015a007a15cc05914390abe21087f908a6215c32688190a6211d200fc29307be007a11fc9a913620ee447183211a3e0aba02dc05b00b208fc1028b1e847f2e9c02dc373047e016415c82e5108a0be402d8b2485cb0ae41728a5300b2082c1988af3005a2c6c024842b024a077c05681a316190cc65918827130600b217ccb1510962c8a172c05913a2285c09940b588361c7405a816a8573016458a42558c96241a11fcaaf00920c6a08ec847023908ae29c8a4c8113184400f855b078101e67c285f3024a07141e88421089a0c9415e892e8013002403d405994a60164531406b8f360cc2028c653084a249c0288e6880cf267c32a845f222e0be47ad8bb880b301ac033845f038e195c04f823f085201e41e88d0711be0c344cf91371142095441c8143069a1f741158d2303ce0d743cf80890f72300c190805917721f1c55d8a7313fe28bc1ca8441047a26a44768380811319548738be50d522ee42558541011108fe033806b08be01e41e888df133e215c18c834d03a31f7404281ba80f301e4541406b80ce01ac4ef8421041227fc22f87f91e96024a0a5c3491d39022631a81d080d7019c32b806b009229bc4cf80e708be195470e913708521fe419e8b791c36338c1a88dc11a5e261428481df17ca33dc15c8fad07b101ae044831a80cf0b9403c8a83157a114446f865700ce218c2288899155e0f4455a814b137a26fc44088e90ca635742f18f6b14e6050c06b87cd047e1e54520834f154d019e22888df07a20c4c3c38789132201ac1a68067010e00dc01a80310a6a28bc61484de869f1edc75182c11b310c0611b866285cb01e41e28a8313be1144049838b13fd02ee05d8300834b1f3453940e185ca000c07081a4865f18e43a3871d077d02ee3aa8503043a2c4439684931cc501e65298a63065e01e44c18ac680f30cbc56a80bb00f20cfa05dcab301760cfe04989de865f2b1c106832f04aa277a197c463096a3e8c50b889b015a2aec52081a315390a9e3e6836b054e1e52194caab06d629b216dc1c70ff2117c06a878d133e0b6c89b41d98c3e1fcc20a80b5065217ac4d489b30772220c0ec43298e3e02d474885ea849b0acc12642db85f23e2a12ec25d05b6099c12c8ece85b73ab41308e5484bb3bac733825d1d810ace15984b302dd0ace26a84e109c635aa14bcd7908b2133c6b8424d88ae35da11dc0090741012e2fa85fd009608ea120c64b02b61712118c84f027a1e3406a86d106f108be1e183250c0e1bec60986cb02a108b629b89ba841f106c45e41f5849a267a085c7f51eca239c1dc810b104100fe21986330e9600fa03ec3230fea0e6c1f5881f11e20df202dc84f00b601f20f2c86b03c907c616d83b51216412207bc32501ed04462ab811082330464094801883cb1854107894c839f12bc84c41a38e3e068c2f541b18e3e17ac05a81a3941a26c20cdc0690aa105ee21887350d460e7a0b7cefb1e5e13746bc40eb853a00ac075416d8c360e8a097c71b003e433c0ee410b8f8e07d206ec451069d024e54e820d012620e406e810b02da05ec0978bdd02dd05ee537816d8216071c06e80931072114409787f7084e16dc24384650c2a25344bd898d15c21aa4850873d03e21c242058385069505162168b06825f037415880928217042c2368145035604ba0a2c0dd0126080c0f7410b81260374101851c81bb024c41c80dd0eea274469680dc820326a428d89ae81bb0374049883903da16dc1d98c8b086618cc0e287f708a2121c1e487ab04be30844c683db07de028c8b840dd812620e406e87310c2a08241888afe81bb07b4049c20d012502ae1e1892e8127024c0858a83015600b406e81010b9e34b439f80fb046e3cc2085c20301262c5410180ab005a114c11785cf028a11b408586371a5a2c340d881ce828b02ac23681ab005a02ac11786370b9e080c69681a28217214c3d54101805a2aba06ec65508be387489b899f038e1fe4213816911420be408540938156183c0168203012603745378b791c361ed45578a0f14fa18dc22f8655133e44dc70e833d02862a140448a810ab21c64331896112c624fc4d5879510021f1c3cf8d2f01ce2ee4197822d0a0903760498203015600b4537842f155e2964507845f0caa0cf40478a8501ba29f2049c20301561fe40168453012604042db81c51c36287432a91371c3a2f2c6718c5d056a24ea080c3110846114c101810108ce2abc31b85cf067e068a080c3110846114c10182090c1e2abc4f689ef13fa279431b85cf028a0c8c2ac81c70caa44dc70e866302f6258408088ed03360ca4120830d13cd024e0558203012616dc0e28e1b0462287414b816c812702ac188842308a6080c307802d0b6e119c55786370b9e068c32a808f0126121433141a38c1e07940d18a1f0ab20f041f44241888209020f3c2b303cd05b60b69136815708340554355a11a292a055ca8301562af21a7cae1072225ea120c3b7071902ae2db802d155e) (q (ReplayFast.packedGroup 6 0x21b406a875f077a3f243f682bb02be42ec08841158ff208d405a85b50fc21cb2053c0990a0e016c053831a816b1a0c30c8d56814f1cbc11840998132029c44c8aae814f016c04c8aaf0ace05841b080171586039c7e18acd036606d4200808507ad026604c8115016a016c0f183ed10ea16c43298d5d008e178c053814314e60c8c1d782e2814f29ec0538e1914cd026608a80b500b6049c05688750b6229145508abf150e068c04c4115870602d605a8a408223385409584951d6e3eea05acabd008e27fc05a81bf06d626ec29b80e9a11a294a05acd5d14e502668468a5680ef38fc79b85a91e3901ae1d8841680b7016c035833d013e341c1c18077155e18dc023908d17aa2f1c04c8d2d147a1d6408e8aa48133293c5368a3d14fa0ebc11c407780b601ac1c1913702ae050c4cf8d0708be027c19e908d00b22abc31b85c700ee34bc09180991a5a24ec05680b5046e08ca05ac5c7153e290c07d8ab7082a05aa04cc65706a21f1c3ca8941128e26ac4798549150a246c53a40778b8e18dc02c814300ee34b45bb822b046501de02c845f0cae0d443e38795128226ac2a48a5480d72a9c02d8abd211a01ac03b8aaf00232b0c0b084110022048c08a81e080ef01646ae8a7306d626ec4d58549157501ae02d806b04be2b0c4c684330c663084052897b022e2b843fb81c7002e195c32980771c5247d40f7809903ca25343bd88c680d70e0c02dc06b00b6341c05a8a3d211a016407481bf04162a545368a4f14fa0a4c22081f503b22aa2074c9f7016b016c04f806b211a01644ff820b021a2abc2e38565004203a40fa8a55153e290c05a8d2d156d03a62e38059021a15940108a3714f62a14525836d016a2a0202dc01700b628f44fb81bf0416297453e8899155e4234074405b80d627fc6ae805b11322abc2288abd0ca6178c0a182a714e5016e105801700b628dc52c8a7b0fea194c8468f771496299c1f8817880d7184c55389ff00d6082c04f8aaf0aca171c54181f5211a01640868021157501ae4ff806b154e196410581bf002e171c2e88aaf159a2a5c44c8d8914ce10dc02d8a3714b227cc525853713760b3a035c06b154d03a65278d5d155629b4116832880d701ac4ff81bf0222048444c8aaf0aca423402c810d0042290c55f8a551aba03a453a4121841606fc00b805b091228dc52c8121150a1fd44d4810d004215945578acd1b12299c1f882f11495044610580170c5e0a04397805b146e29648468a4b089204440ca87451c5e16d47398e60822306fc4dd81110a6e15945338acd155d01ae4ff820b037e005c0358a3d14ba2aac53e8aa511322abc8468d5d149e074c536406b93fe082c0df801700d6049444c8aaf0aca42346ae8059021a00845218ab7157e29540e98a74824b016c2448a81150a18e44d48f6503160d52035cd5d13fe01ac10581bf002e016c51b8a59150218e420d8125155e2b346c48a670306292a092c639002e29643178565022214ac1aa406b913211440e380170fee18bc213908d0ca60d342818f930c12003c2b9806b0d0e0c5a088c10d137622e408988ad05a2160c27e80ad08ee14ca011c5c7004503de2e3823281d314dc6fb4017802e183407b80e902222de44eb82031429044607b827501d30ccc07480f7802e182c7c2861281d34234071405b9406082c54340178666011c00b8a1c808f423402c402b829a15943f9863b0382156438c86630a4a22cc4b089631366140427f88bf127e23fc323904708861e542d781110a460f843d081470f9e01540e14017840a2a0c0f4812d002e2f5c5bc8aa6802f005c1e8842101d215d45eb81c5024a00ac19280f7029e24bc67b826d008d00ae5eb8a17024a24ec75480ad002e39bc07480fb0e7e07142ba845307a21fe40158a41083a20144d888e30556085c15683630542108414882930816294c18390e704a63a6412e8a2e805703a455d401786e603a45eb81e9025a0ccc32b802b00b616840f482770536005c1d2429b87a20c4c07b427783d200ac092893b142e344c21088630e7e03ec0ce8de9002e163a015c3d108420c1c185802b089d095622988a110a60f443d582748493053415340e981d203ae4c18bd68057219c1858862802f226c50b80171d5205fa014c2ed04920a6a012c29d01d600ac01480248487133478f423f9c7a16b478b408d80c2023210dc32508423f6403d41ef8c6647d410d4187944a0dac519414589ee16f2071c059025902de21080b681b71fe43288552819f2c844268b1480b72abc02d8a5300b2036c06782b90a1a00b473780e303da07fc4ff80e30a1a00b4092889b015a1084286802d07a239bc0ff8049028a1fd422381c11576061c5204145888e07045018a45024a226c14980ad047d038e0ff850d005a260c4ff40cf819e07fc22381c10a1a00b41e88421009207bc0a28983024a226c23580ad01c62ae455b8a3f0fea061a0a2c14513fa27a41978a0283df27fc286802d07a222841588049088e07042108125113602b40718ab7147e1fcc0c3c293030d038e0248abb003e2902067c50d005a0f4402482431436033c45081ef143e279415489b1140e238c10740cf8a3a286c2ac80cf140e038c51042438a1a00b444d80ad130601245918b0d003e286a0c3c1870bd508fe55f847b0fe6061e20e871f047d052637b84f881b7) (ReplayFast.packedGroup 6 0x30404e8205009e287204ecf61085e078c0108049155e18dc30887f305ce125c40189a9135e26cc49e89150cc6013c53e8a7b0aca02740e08a0e8183008c1ff40bd807e2bac0608205041602f450f40c180462a1205ec04f1401008e011908d0046008409680598606005a011c0c100b202f442984530046109c69687f904aa044c232894d0c2a25ec4c6831905763d3475940c1817a06ac4ff8333017a214c2298023084e01f40b4878d0da2228489b899f05b60e4c1cc804911a2068488c8796817b030405e801f041201444ff40c1876602f64ef80bd007e013c52980bd1a5a00fc02c8d07069a44dc0a18899155e0c3455a80210c262aec20c89ff145e29cc0708323088208f41d88aa706f623bc4d583e91006320c54e879f0e22031c095814a817b04b401f8c511a5a2aec55a8a1d0042012443a87591ec20e1c5578637153a08dc553823314c601e444d8a73005702b401540999732024e03c8a6080fb07fc50e403f8042005c4ef402180fa008404c803f019e065c02c407d817a024c04c807d162a008601080bd8132322a010c8391f6e030401080bc818312d404cc0c1013214ba060c0c5017a095401f88390181031604c82b081830bcc02c4099813200fc18582b8813302f404c830b004303ac01040bd807e298a04ccd2d03d901f601f88391b16016201fc03f013214ba027c07d022e0bbc0278013017d01f61f38de707ee10bc0ef81051eb1013e3298123022e0bbc697804e807f00fc04c8c8a807f026401f81ed13be0a0400f403f80fa109441c819d013207b430a897b131a02bc1898711020e02b401f8a4080fb0264645807d0622290203ec0bd003e277c06084271072067420a830b0132294c4ff8293037e07fc50e8e2d075a0f5455e844514e601f451740bd90720304122828102661bf451680bc818302640f640bd8c5e194c1bf81bc816b069455e40a780be05da04cc099096202643fc83331072114c05381c70f1a03543689137133e0e64158842711420b6c2059119009240243cb40a79072029c05a846518a102d62298839014e008c21387f90666228405a8c510c66253430a8f59131a1aa41a5840b0e121f44174830701e60f6c3c888750f8102d621388390cae06740d5827a814f0ac404ccd2d10721dd425a813d066620e441989d1026625340a085b11591024e41c877501d901fe0c281f280d715bc28c40678e8e0c8c035404b884208ba022c40d014d00a600082bc80470fcc02540218666038a00fc1810125005e03381ff002e036c43a89fe802f290455380db024e00840118017003e011453180bd082a28740e0854913521fcc212830b14a60a4c22383b9064629cc0ce87810131008e06d807f00522abc2e38637002e18340228abb14c6008c1198107142218c450e81c101de2a7203fc029155e011400b8a63022a008c08689fe803f2ad405e80b50f46005c06d8029024e019c0e0863b003e1efc38d807f0e7e08dc79f407f884a18c47a88fb91eb202b40608117025e00640ad807f145d02d600b8a62803f2abc3ac8a63016a008c119811d020e284449d8631015a007c097822b060e28aa05ec029157502d630685c70aca008c1198107017a0482044caa103162932014c0db002e00a40938a63131a2174213897b033a185438880ad020e0c4c01fca2f066e29ca014cab5002e036c093804512f6263450e8a63022e00a401f83d511420f5420a863b03822af4529844b065e03d454e8321064603145398163089a091a01fc3190053036c09381ab01b6049c18380170042011450e8a63007e00a432e8673145d00a6183898d12f6045c5708029155e02b451782191d5611cc23780c1011100a6183898d015a25ec08b8ae1145e2af41248a73079600a4044ca9d046e1c7429288e503b900a6062836900523e341ba8b3680432a4c06d8127008a005c05a8089143a298c31d8af1084a2aec2418233135230a47b286311ea23ee40608d2d1eb22af4083811710f6008401180c50f8e158c55784bb0481022605a8af1008a287431d8ab501122aea05ac0db024e005c01f897b131a041c05680b502220a0454e411194c62bc4092860d156a2af40888a53060e28bc38082190dc63a82093c04518a1049642983450931048609d8a9a822b287c0ff8a008227282c0ff89ec822318e40c48a9281df159405ec5eb13521fcc40780bc81c3043401140db9506081403340c982ce3df205ec2f70bd502d6307855508f2174405a89630cc6179c2f2819e816b23fc08980c8814f10e4342409982ce1292033c0451439016e0b28360808b005c02d809900ce038443a8d2d069a034402280bd014d0116095848f010e011406d84fa814f019c04c80e1211a016c43a8899155e005c4cf80a703f203bc23880b481df03446408dab1b6e169c6d840e18132117c32a87f900b6071c00b8f5d06da09ac070835b0c5a3ddc4cf8e1d024e379c7ad8be501ce00f486082690bfe2ef4499854a81c3026422f8f5d04d60db400b8435133e03bc05ac45f152e117c3fc81c7226e341c0ab80b481b706ec141848f0b360a9402240a781a232046dc4067814e02640e3865500b6087428388a308be1fe400b8d070c52036c1a3806708e2102a053c05b0706071c070805b0c52026422f86550ff2071c00b86570a0e0d2406d821d0ad6029c21a8351022a)))) (q (q (ReplayFast.packedGroup 6 0x5d62c0801e82df256400f416b94c62aec54e89ff154e197c5204169895e13c20a3c14702cb11cc0af416382662ad20afc66d003d037e0e581c901bd04ce0998a2e82af190c27580db0b79040e0818a14828f051c0a7c02301b905367508e87023639da0a5cf1101da3d1a0a3c1af035a007c0a381ad003e19242f1845b07f20fb401a8031063a0c54125866c828f19242f183f720763ef47144141895e0b2a09ec4bf0dc9028625f80a0813312fc04c413b89ba2a4a099c6e3152504c626d8a92825f135c549412d89c62a4a095c4d11525049e2678a92824b132c549412389922a4a090c4c7152504762628a928237130c549411789822a4a08ac4e71525044e2728a928203138454940d581aa0402004c3c30011005e388801680fb1b7c03e40c187ea0302057c6a5015d04460738988821b010424e849f0b1623dc00188390189042e224810a81db135454940eb81d603b2082cdc506ba24bc33f817e820727dc0fe8a7c81ab035472085ad1e91040671d8f1f0b563caa07cc1b713bd03de1dd8a6281eb283c0fd89f081e706e400a40f1837605d44ef40eb81d6069c0c74049809213ec54940ef8aae2a4a075cd7703263522073c625003d02d605a8aae81972aec55e883f1505027e27c809f1525028e23c8a928077000401d82bf0196072c051826e81c7080410389e481c31274544849a81bb286450e4009864a113400440ab884202aa032d13700ca267a04fc0dd01c603840758d72811f023c5b040938d0203e2047cb5b0f462cca041c08305f9022686d801e8107084402086c0804b0094549406ba132007a027ca83040e27fa008c011003e027c44c864f0125004604180ef011e007c0738161073a2b0c54b83f907da004404f806b0c9e2384044850f09721fa4343804e810703bc0478a9707ee2b0c0b081b31252020a027c58121361f7402781b915260a24024404f80ea09f4336824b0e82013a077c01f013e058444c82eb05b219b2047c01f01ce0044561809f073a058444c864f2076238404980890c4a143c7d680ef0fba0f5c04740ef952e0fb41fb839d02c222640d98727091a0d941eb40e78c9e1f12041c0851a5d01ae04f8161052a058456180e71a5e15bc035829f09722b3404191910106046c287849e81db38cc6af81911dc503ae07184cb1b01038e06e80e109c213246ba40e189ca138c12140dd852e116427384d11e31036e2f782c881ab169c2d48e42819f18940bd40c7858a0fea028c5f11f2900e621581d700a2267c01c9136807b00f417f40938cda0b84333403f8c4616d200bc0fb1116005c01f871d0125031618f801e8183100c000835c817b104c28840af89de414200bc0171531028600b85d8813b005c2ed4099802e177a049c01717b1023e3ce81b8811305143aa8c3080fb09e435d8e4c80f3080450e407581423c22033c0130a1608a202cc2dd226d01463138b0a8043187c3f981bf021a15942a489a9136622c4441802105a1013e3df8abb08fe2a4c5208aa7153a11e438f8f1280930934159804902de1364781404989ca0f8a023c0470092212441f8be080932eac41d8bae808f2f7c5f18843175900fe00b8b70805b353c6a38dca805721cc00f4023a12a007a010c6170f46144c28a8357072d007e5588017803e3e8c00b401f802e082c4ff804f01da005e00f83c5003e005c01081ff0571005e00f80170043423403e4017803e008400b8a83062201f40168ab50042005c1868049155e35745298a2f00ce29ca00fc9ff1506007c096804713bd007e4ff804f1506016401080171506007c01583110042005c7b0813100922abc31b80230a5200fc54d8a1301122a5412489bb14d626ac03c854914b500fe01080171ec2008c294865d0262012455786370c2215645528a1b0aca0704124803f013100ae541802b004202ba015c021002e3d84098801f00922abc31b8611004600ac54d808902062a52015c021002e04c400f8049155e18dc0118a5300562a94555871915dd00ae00f8021002e04c40288a531506012455786370c22171c33189611eca00ac0c58093018100ae010801f002e012455785c7150618440118ab91442299403c889b00560272028c021002e01245578637004610640478aa51556103c527403f8fe615243d18100803f00fc0288a01007e014401080750502007c05789c480eb00fc57f805180a201d405e80c5008e2782062c0bd00420eac00b40bd8042287c10189e1015f0c4400b4075950a01460108a83015e0a0400b833e807f00b44ff80bd018a00fc4f0801f0406014450f403f956e18e40108017007e21d402c80490b9a2a7c5548a55155e15642e38074818b2a1405eca8301ba04b40108017007e21d405e83030042005c0248aaf12a603c431c80c11382245418040c180420dac1a940bd8042005c43a8049131a25ec08b80bf13061fdc0e28023089a0f2c0b182c7056a2b2419687e7074e01840dc409d804629da02cc02100b1011e028801e805b2af4011c02d00460ff2016c02d008d023e31b802101ed013e010804f002d00fe0108f61002d00b6060802d00460cf41fe402d804600b41068a82805b008c0108657007e02f43088419013a03142178f61005a2744557865508be44dc047814308c2200c4d4893f06a21f1c3ca8ae2818b008c537409d817a106401f83330046) (ReplayFast.packedGroup 6 0x3b4a043d09b003d01ee03d8a9c802f1c0400b86f8801b056400682fe80b31aac250405780b2267a004c15f003e023404b8865002a059c22681b9021e436c04080870116002411d832b00ad025e1e58864811b050400a407b81de2ad2037cf3d1dfe04c479a4015803e436c00f803f002a059c22680c9010a0f340879095207604a409f80fd02aa0e8200ac01f00de005481d406f82ce01bc0dc810f00461e72037c3cb007d0156096812301da3592026cedd015e3b4a025c3cd028d00ee38080171f3100ce019803b19e604545fb403b825a04045ff403382262fea000c00102de2ad2000c41f153a187438c883b0c8e26a47b2800101b2012c01d8a9d0c3a107c41d871901b2191c4d888e31352239c019820f148229cc00f8a1d12ba035c18682df145d012e41d8aaf1b9200ca000c0010e8e00ca01dcacd143900ce0748a1c8053007c1ce8a1c80031d1c3a28a9d083e20ec32389b111c626a47b288bf0e3220740e6887b005202d40008a5314c60c0c1838a4119020774517402990f61f1c00f8027028607dc06b8aa2804f238400f402581ca047a00ccac1002e02c2005c8591b9d000600f800100161204310903a80170c941e18421170e02aa000c00b000205bc00c804b0516365200cc00102d2002e00f80b710be20e40b783250842000c09c80190e7e03ec05f800b03163f64491827101e9006600f80b7027220e40018001159a1684011801902de2ad442c885f064a11341e1842106660a8c181830d026600cc01d80a90816356401482b7197201bc3cf80271c460634012402785222ad440a8e2b00aa39dc7878ef31b52377434c802704421afc026405580f636f46cf8daf1b1a1afc109804d80aa013203dc51f13ea2a8454f8a4d037e0e540ea8747021626a201dc923031500ce00f8023016e006419283c3084224bc16081090172002a000c3250786108400080a50065000600083c3016e03c41e18421125e0304192827d006a3a4c0f38109049e072406f80a7011a01ea019c01f016e2164000809700760f0c210892f004600640b78ab510be0c9401980bf061a0b04084813300de02e66268ccb184a147c5e94001803e02dc42f816f064a0f0c2108001027200cc05280b9017f1cfc07d806e817300cc09c830d004a460c47a806100f502a666f8ccb022e33ca052cfe3060900ce47c818a8003007c01180b70032216442f816f064a11341e184210002024c2fa8621081602a4019804b007609fc0cf403382de11341e1804909e2018c0528033063202e410d40338066022c1388e9a814b0c0c18680b90011024e81d801e807705bc025827310620542000c409080e00041af803b0e7e03ec6408c2a80770b3435480c68033216441c816f064a11341e18421019a03447968bdb007600648408303061a421c055835f014a09bc02580091ab20d642f985fb000602e427a892302a216e40498932812b3f4409e406f80de025479381171e750256097811d1e3501be7868ef5024a3bf201fc023019d005e0b986a50d421bd4037801f05161a9400b86f5012a1a8435280170d4622740b9803f1dfe1ffc55d4057804604fa01fc6a10d4a00fc00b86a3113a05cc37a80570ffe064202bc5f7018500be1b1847e802f005c00f86a30d42063c14481730d4e1a9437986f504ae001c01f80bf0516065c017819305ae233c87880fb1dfa3cc402b8d7a817f0a2c37a86a30d4a05cc0c986a701d6048425d828902221a8400b801f007e21640c7847f197217542148dfb064e0b3405f829915960372075c1110dea1a940b98289003e19f4079813b0242454c07580f88277007c09d8137133504ee0b986a50dea04ea079c6a502e61bd4079813b80d20a2c09040f385121bd433e903b1336189c09b815922a603ca088c6a30d4a066400f40cf8022037200bc6a102e6005c37a86a500df3bf41458d7b02763cc200bc28902e61a9c35286a10d461bcc0ca8007003e00fc00b886502220d9c06780d1034601bc19d81a080df3b540378da083473bfc0378db4802f11c435086f30d46007c1328865061a1a8435186f3003e0994352803f002e21920d0cb650e3a2e220cfccb904dd0676810801e80df147c03741979daa3b8c09d8d5e832b1bcc55a419383223bfa090c1211df2359c0958eee8243064c09d81211e2d064e6b8811b1aed06466be813b1e69063e428889c82e71bcc55a86f501de2a7400f86a50d4200fa089ccef0226340a021c6431f4e05c402140f581ea360c6b681311b0d03d607a8f05022a3c3207ac26302763d12017c0070c0600bc6b340e38f12027a04ac0951e163ce41138d84812b0254780812d1add0256076813b1afd00560c4812913be005456680e2802b007c311812913be18840c48acd01ea0f0c637801502e6025409c8048812b02548e5827d015504e61e18421064a181c0b787011f3209cc0a8401587861084094801f0c420624073832502721f9467b8015239602dc43080490c0e1be2094c0e7003e18840b385ef0bda16fc094839d03120372094c3c7064a108403d8cf7037204a40aa418b80f60bec0a841898c4e007a03bc077047e16ac2d38e36830b143c37f41839b56049c6d9417f82fe376c6ef811d1bc905fe0bf8dd9026237820bfc11b024e37720bdcda51b6604c46d841798c8a05dc6468b9082ef19148688b1720cd)) (q (ReplayFast.packedGroup 6 0x1c0188033036a047c69580350076454c09b82a1005e009a01dc15f002600640354033a306018c02e80c28063001402481b900da0562003c03f004600c40208007007a00cc0dc400780a2057c00a800705fe1e0c8034033813e00cc01d9152807b01040c68d471d2a0372018c1bb006e34aa007c023001d00560118055007a00c400a811300ba010c03a401580aa00540098087094d005601e803100ae2b5c02c8097002a16d202cc03d006200fc011805880af00f4018803f0046015c02cc0cd00ea045202bc03d00aa45cc02e804381a602dc05d403d807e015401e809f0086057a01ec005007a027a02ac03f0046021c06684bd02b219f409a804900ea00c408a401b87a6006a01fc16f007d013654183b514e5010e00c8503016e066c0794001957a27fc0008aba802f005c6d8403b8cfa02dc086402d804602d46ae80dc803b369c0978dba802f36b40928dba802b1e0c0af40138026015a002c12100aa04840028d69022e35ca004c0b10125001e56b80af008206ea002c12115b2089c7784003800e00140458085010e038424d83590352034441c8002800f001405c80a701ce0144004810b011200fc1898a9d1576007455a4005800a00b400386df02d1001e0028023002203740b78162800b014401680090216008c00280071df605a4008807b001f05bc06e400781b602e40078285000e16ea007c00f09da00ea007c0b9014e039c06d802d0112051c2dd85bd1da639c41bb80b303523b0c77b836304b2023a002c0b9014e039c016815f01b6008c0448147000a05a427685bb013616f405981a902ce001c1b180151bda014c00740158efa03e2007c10308fe383c2bd8f22800f1a9c00b816f235d00160268051005a002408580db004602240a38181002a003c048918300863c2401a81b5000a16e401d8133000e145c54e4007800e3b947658e11079e016201dc15f0f1200ea002c15f01b602e42d085bb011a001438086cb01520612026c02d028e02e402f8f5300c60204030829f158600542f780a5009a016c0bf8ec71c7607ac5878edc809b1b7c0bf8067009a04c471a806f1d85013671c8ec5009a07ac1308b0880cf3b4c0988eda80b3096457a8af906e215ec7a440059de63c7c0a68e0d1b5e0ce42bd80051fd6252c04e404d858638e2016c089006e00b43598108805b02bc05c8067006e051c038804d1d0e397c02c8015001e351c048802d02b601fc0308e1f1c9a01be0f582610105016605c8067015e01347438e85006e16840c080f10252002406d8109000e09440d481671d1205c434587711d1a37cc03e806e809b02e40338477028e16840c080591db60134349807301e204a400480db1db209440d481671dbe05c43b88ee11c0e3ae435e806e80e711dc0338147009a3b6c0808ed880b302bc05c8067006e01640398015001e351c048815b00fe37840308e3b03d63b1c12c808386de2c22039c059012a02bc05c8067028e03c409480db04a206a40b3817106c63ca470680731d8d016604a80af0172019c01b81470b420604349826700b234ac08781b50132036c482817112f2020c35e8dcc80b3019c02c409580ce025470580598352016204ac067015e3c7c1338037028e041c40d8d2b1fba25cc0048f171e421dc410f40839d8e3814726881b1fbe0262039c33904b22752037c57d012a0282033c03700c613ac048405b8e02170436580b901520512009c0130202016a009c013024603b4779401380ce3bea007c00f0026024200ec08b001214340778719003a3bf404580a3154d019e08d8f1880b7015c09381311ddd005e00b84af00b5005e02d86cd002e1e240af405b804602e406d85bd02c2037202cc0db053d000e07280e90ace02e402d80731f86000c0338082807700ec00b85ff09e500ee05c8017007614b2013c06f029604040978f0680370a3c18481da8013057c04980e7012e002409f80890036047409c40098126022400d811d009200fc06d80b9003606a42de80270dae024c04b80e702de014c39f83030012143c10a87e8803704ec06787270126025c044805902be039c09f813d02de014c39f8303003605040b48df1018d050604980e7012e04f40b7830d0e7d04fe3c184d31126022c00b413d8276033c393814e819f008c0a383d5019d04ee0498097011204ec3c28f150276022404986ab012e1e140dd81b302c2057c06d8023017213a43c185bb235e0f5406e413b82be024c04b80e7009204e63c186a109a6365437c411d80823fc2046c11d0272048c04641399daa046c76c41339e8a3c340768f3a823b3b6c77181171dad015e02b8ef91de20494781405780ae3c5c08e8f2e80af045c0978f1e803f015c00f400b8016007a021c043003d04a60ab801e823f20b400f411582f2007a089c177003d04461a0801e8217321c00f40e181c2007a041c083003d0426337801e81b7036c00f405180a2007a07ec2d5003d00e601c801e81f705f400f405380a6007a07cc1cf003d03d619a801e81e7096c00f40f18a76007a075c895003d03a6108801e81cb1b0400f40df905e007a06cc96d003d0346415801e819312a400f40c79546007a061c99b003d0306845801e817f3f2c00f40b98c86007a05bc645003d02c6310801e8157216c00f40a990aa007a053c667003d0296332801e812f188c00f408d81da) (q (ReplayFast.packedGroup 5 0xe541819d1576001c4ef800b012602c40088aa7000a2ad40438a9d02da26a47b28849000e277c0058d5d155e4234006800314ee37245244003800a02dc043800713be002c8468aaf012617c455a8a9d02da26d444289b3110626a47b2861b1092104c0118d5d06d6280c52b81b12092002452283ad076a10a4001818702ba088c007866b020a0fe40838119071e3f6a007c00303a2365a006c005010e001c4ef800b211a2ad454e816d136a221442484131aba117c4cf91371bce035c0a18a7314a63db40f8904914c628bc1d681d08013001455a8087153a05b44da888513523d9430d88490e32001c4ef800b0872011405e8a65075a0dac0048aae8017008c4ff81fd1439001e03c8007154e081c0058b7913fd002e5318005156a021c54e8abb02da212438c83bb001a081c55e89ff136a221400f800b133e0194520843b02a6294c0568024801b00141dd8ab5010e2a740b689b5110a2124209843f08d1001e10389ff001a06242318006801b001455a8abb109200341f2843d143a00e453180f7068500360028087153a2ad4424816d136a221403c800b803e00e452080f701fd00260b08002800f001407d4003800606e2002c16f001e001c015804e8007002401180dd033a00240028003226e2192001c003080a002a001c0030012001418e40038012000c002808b001a039c04b807b0016357489b87eb005a011c7a1400d81d6002e004814e8007000c07e84a305a500260118165016e021c07a80090222036400580b1084605aa004c0b701ea021c000c0230001001e4ef8005800a00fc557400581922af4011816f000a025c06080dc800b00540ba800502de2074065863d001a002437b808b0092001c0118a9d0902004c50e8aa71aba006c531802113fd005605880c1001d004e01189ff02de07f4541400d82ea2aea004c1751576008c0048c7b001a00240b7803f145e00a441f843f0c7a207420980b5009a243c2b0400d81922af2004c16f1505001e002808b02910016002816f007e057c054800701c62abc0a3804b035a0a343f5801c800f001401f8009000e0a1c0a3400982be01a400c80c6800f00fc024808700120bd2002c16f007e001c002801311f2021c7f1800d051e00dc11283a88027005400b8012803b035403b8125020200b47924017812e21c4079877b0189004e009800700460c3c6404013800e0054009828b002e060c09181011b5d004e009801d1b5604ac69e401d825a048c69d40139b6236b456c8d3e800b001c01f8023002a0074009828b0009007605f8027061e32040bd801d020203b46d4402780d21e243bf80de800f00fc0af80db0156) (ReplayFast.packedGroup 0 0x5b800301ea021c0018005103a0002002cabd00a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34922 : (runProg 6 (evenMask 217) (s34922,get4 s34922 0) p34922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h88 h103 h104 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have good : Claims4 f s34922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3179,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z783 16),(R (R Z4766 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1494 93),Z6008,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z7213,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z176,Z3333,Z176,Z176⟩,⟨Z1029,(R (R Z4855 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z1734 u33 33),Z6367,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2508 113),Z7530,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3593,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1228 88),Z5152,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u45 Z1880 45),(R Z6628 u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2679 u124 124),(R Z7747 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z565,Z3818,Z565,Z565⟩,⟨Z1386,(R (R Z5605 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2157,(R Z6863 u108 108),Z2157,Z2157⟩,(R u88 Z2875 88)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3233,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z908 u17 17),(R (R Z4783 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1527 93),(R Z6074 u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R Z7312 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3386,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1091 u81 81),(R (R Z4875 u8 8) u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1763 u97 97),Z6428,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2549 113),(R Z7546 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z495,Z3644,Z495,Z495⟩,⟨Z1254,(R (R Z5307 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1946,Z6676,Z1946,Z1946⟩,⟨Z2755,(R Z7777 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u16 Z582 16),Z3857,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1407,(R (R Z5714 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2189,(R Z6984 u104 104),Z2189,Z2189⟩,Z2952⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3272,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z959 u17 17),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1564 29),Z6152,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),(R Z7377 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z282,Z3465,Z282,Z282⟩,⟨(R u88 Z1134 88),Z4911,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1819,Z6528,Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z7583,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z511,Z3718,Z511,Z511⟩,⟨Z1328,Z5373,Z1328,Z1328⟩,⟨(R u103 Z2019 103),Z6753,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2785,(R Z7810 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3885,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1439 u60 60),(R (R Z5786 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2239 u108 108),Z7039,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3310,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z998,(R (R Z4834 u8 8) u72 72),Z998,Z998⟩,⟨Z1604,Z6244,Z1604,Z1604⟩,⟨(R u16 Z2455 16),(R Z7514 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3530,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1172 u24 24),Z5024,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1835,Z6580,Z1835,Z1835⟩,⟨Z2644,Z7702,Z2644,Z2644⟩⟩,⟨⟨Z545,Z3758,Z545,Z545⟩,⟨Z1356,(R (R Z5415 u60 60) u124 124),Z1356,Z1356⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6832 u108 108),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u103 Z2833 103)⟩,⟨⟨(R Z719 u80 80),(R (R Z4749 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5870 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2268 u60 60),Z7139,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3195,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z790 16),(R (R Z4770 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1498 93),Z6020,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R Z7241 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z183,Z3352,Z183,Z183⟩,⟨(R u88 Z1033 88),(R (R Z4859 u8 8) u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1749,(R Z6371 u104 104),Z1749,Z1749⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7534,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z466,Z3613,Z466,Z466⟩,⟨(R u88 Z1234 88),Z5196,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6636 u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2714 113),(R Z7752 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3824,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1391,(R (R Z5622 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2170,Z6876,Z2170,Z2170⟩,(R u88 Z2884 88)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3242,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R (R Z4789 u8 8) u72 72),Z924,Z924⟩,⟨(R u93 Z1531 93),Z6082,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z7316,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3412,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R (R Z4887 u8 8) u72 72),Z1114,Z1114⟩,⟨(R (R Z1788 u33 33) u39 39),Z6440,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2553 113),(R Z7550 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z499,Z3651,Z499,Z499⟩,⟨(R u93 Z1287 93),Z5318,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,Z6682,Z1956,Z1956⟩,⟨Z2768,Z7784,Z2768,Z2768⟩⟩,⟨⟨Z593,Z3873,Z593,Z593⟩,⟨Z1411,(R (R Z5744 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2198,Z6995,Z2198,Z2198⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3279,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,(R (R Z4814 u8 8) u72 72),Z979,Z979⟩,⟨(R u29 Z1568 29),(R Z6204 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2412 109),Z7490,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z293,Z3488,Z293,Z293⟩,⟨Z1138,Z4932,Z1138,Z1138⟩,⟨Z1823,(R Z6544 u108 108),Z1823,Z1823⟩,⟨(R u113 Z2602 113),(R (R Z7605 u104 104) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z525,Z3725,Z525,Z525⟩,⟨Z1341,(R (R Z5379 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u103 Z2023 103),(R Z6771 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2802,(R Z7821 u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4735 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1444,Z5800,Z1444,Z1444⟩,⟨Z2244,Z7085,Z2244,Z2244⟩,Z3011⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3314,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,(R (R Z4839 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1628 u24 24),(R Z6264 u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7518,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u103 Z342 103),Z3540,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1178 88),(R (R Z5051 u60 60) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1847,Z6592,Z1847,Z1847⟩,⟨Z2651,(R Z7714 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z550,Z3765,Z550,Z550⟩,⟨Z1360,Z5462,Z1360,Z1360⟩,⟨(R u109 Z2115 109),(R Z6841 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2843⟩,⟨⟨Z724,(R (R Z4753 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1477 29),Z5960,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z7166,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3202,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R (R Z4774 u8 8) u72 72),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1503 29),Z6036,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),(R Z7266 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3359,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1042,(R (R Z4864 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1754,Z6380,Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z7538,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z482,Z3620,Z482,Z482⟩,⟨(R u88 Z1242 88),Z5253,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1928,(R Z6652 u108 108),Z1928,Z1928⟩,⟨Z2734,Z7756,Z2734,Z2734⟩⟩,⟨⟨Z574,Z3830,Z574,Z574⟩,⟨Z1395,Z5667,Z1395,Z1395⟩,⟨Z2181,Z6918,Z2181,Z2181⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3259,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z930 u81 81),(R (R Z4797 u8 8) u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1535 93),Z6114,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),Z7323,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z257,Z3422,Z257,Z257⟩,⟨(R Z1121 u24 24),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1797 103),Z6500,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2557 113),Z7554,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z503,Z3677,Z503,Z503⟩,⟨(R Z1304 u81 81),Z5345,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z1971 u104 104),Z6688,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2775,(R (R Z7798 u104 104) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R Z612 u80 80),Z3877,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1415,Z5754,Z1415,Z1415⟩,⟨Z2212,(R (R Z7009 u104 104) u108 108),Z2212,Z2212⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3293,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z985 u81 81),(R (R Z4822 u8 8) u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u93 Z1582 93),Z6214,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7494 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3496,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1160,(R (R Z4949 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1827,Z6552,Z1827,Z1827⟩,⟨(R u113 Z2612 113),Z7625,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z534,Z3730,Z534,Z534⟩,⟨Z1347,Z5386,Z1347,Z1347⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6798 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2815,Z7846,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4740 u8 8) u72 72),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1451,(R (R Z5840 u60 60) u124 124),Z1451,Z1451⟩,⟨Z2253,Z7089,Z2253,Z2253⟩,(R Z3020 u60 60)⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨(R u88 Z1021 88),(R (R Z4845 u8 8) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u88 Z1647 88),Z6276,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2490 49),Z7522,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3575,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u88 Z1183 88),Z5061,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6604 u104 104) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2660,(R Z7734 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z557,Z3793,Z557,Z557⟩,⟨Z1369,(R (R Z5500 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2128 109),(R Z6848 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2852⟩,⟨⟨(R Z771 u80 80),(R (R Z4757 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z5988,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z7205,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3051⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3208,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z894,(R (R Z4779 u8 8) u72 72),Z894,Z894⟩,⟨(R u29 Z1507 29),Z6060,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),Z7307,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z194,Z3380,Z194,Z194⟩,⟨(R u93 Z1077 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1759 u97 97),Z6412,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2529 49),(R Z7542 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z488,Z3637,Z488,Z488⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z5274 u60 60) u124 124),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨Z1937,Z6664,Z1937,Z1937⟩,⟨Z2748,(R Z7770 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u16 Z578 16),Z3850,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1402,(R (R Z5702 u60 60) u124 124),Z1402,Z1402⟩,⟨(R Z2185 u108 108),Z6950,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3264,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z934 u81 81),(R (R Z4803 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1554 29),(R Z6140 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),(R Z7363 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3452,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1127,(R (R Z4900 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u103 Z1808 103),Z6514,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),Z7579,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z507,Z3696,Z507,Z507⟩,⟨Z1321,Z5357,Z1321,Z1321⟩,⟨Z1975,Z6712,Z1975,Z1975⟩,⟨Z2781,(R (R Z7802 u104 104) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3881,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1424,(R (R Z5771 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2235,(R Z7015 u104 104),Z2235,Z2235⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3300,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z991,(R (R Z4827 u8 8) u72 72),Z991,Z991⟩,⟨(R u93 Z1592 93),Z6228,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2442 16),Z7499,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z314,Z3503,Z314,Z314⟩,⟨Z1167,Z5006,Z1167,Z1167⟩,⟨Z1831,Z6568,Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R Z7697 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z541,Z3738,Z541,Z541⟩,⟨Z1352,Z5399,Z1352,Z1352⟩,⟨Z2044,Z6809,Z2044,Z2044⟩,Z2822⟩,⟨⟨Z696,(R (R Z4745 u8 8) u72 72),Z696,Z696⟩,⟨(R Z1462 u124 124),(R (R Z5863 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2264,Z7128,Z2264,Z2264⟩,(R Z3024 u60 60)⟩⟩,⟨⟨⟨Z165,Z3325,Z165,Z165⟩,⟨Z1025,(R (R Z4849 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1723,Z6352,Z1723,Z1723⟩,⟨(R u49 Z2499 49),Z7526,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z429,Z3585,Z429,Z429⟩,⟨Z1190,Z5081,Z1190,Z1190⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6612 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2675 u124 124),(R (R Z7741 u104 104) u108 108),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z561,Z3799,Z561,Z561⟩,⟨Z1380,Z5591,Z1380,Z1380⟩,⟨Z2150,(R Z6857 u104 104),Z2150,Z2150⟩,Z2867⟩,⟨⟨Z776,(R (R Z4762 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1490 93),(R Z6000 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z7209,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3181,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z784 16),(R (R Z4767 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1495 93),Z6010,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z7214,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z177,Z3337,Z177,Z177⟩,⟨Z1030,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z1030,Z1030⟩,⟨(R Z1735 u33 33),Z6368,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2511 113),(R Z7531 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3594,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1229 88),(R (R Z5154 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6630 u108 108),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2680 u124 124),(R Z7748 u108 108),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z567,Z3820,Z567,Z567⟩,⟨Z1388,Z5612,Z1388,Z1388⟩,⟨Z2158,(R Z6864 u108 108),Z2158,Z2158⟩,Z2877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3234,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z920,(R (R Z4786 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 Z1528 93),(R Z6076 u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R Z7313 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3390,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R (R Z4884 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1765,Z6430,Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R Z7547 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z496,Z3645,Z496,Z496⟩,⟨(R u29 Z1255 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,Z6678,Z1947,Z1947⟩,⟨Z2757,(R Z7779 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z583 16),Z3861,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1408,Z5732,Z1408,Z1408⟩,⟨Z2193,(R Z6985 u108 108),Z2193,Z2193⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3273,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z960 u17 17),(R (R Z4811 u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1565 29),Z6184,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z7386,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z290,Z3469,Z290,Z290⟩,⟨(R u88 Z1135 88),(R (R Z4918 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1820,Z6532,Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z7588,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z512,Z3719,Z512,Z512⟩,⟨Z1330,Z5375,Z1330,Z1330⟩,⟨(R u103 Z2020 103),(R Z6757 u108 108),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2786,(R Z7817 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3886,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1440,Z5797,Z1440,Z1440⟩,⟨(R Z2240 u108 108),Z7054,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3311 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z999,Z999⟩,⟨Z1606,Z6252,Z1606,Z1606⟩,⟨Z2456,(R Z7515 u108 108),Z2456,Z2456⟩⟩,⟨⟨(R Z326 u39 39),Z3531,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1173 u24 24),(R (R Z5039 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1836,Z6582,Z1836,Z1836⟩,⟨Z2647,(R (R Z7705 u104 104) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z546,Z3759,Z546,Z546⟩,⟨Z1357,(R (R Z5416 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2083,Z6833,Z2083,Z2083⟩,Z2835⟩,⟨⟨(R Z720 u80 80),(R (R Z4750 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5872 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R (R Z7145 u104 104) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3044⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3196,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u16 Z793 16),(R (R Z4771 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1499 93),Z6024,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,(R Z7258 u108 108),Z2329,Z2329⟩⟩,⟨⟨Z187,Z3353,Z187,Z187⟩,⟨(R u88 Z1034 88),(R (R Z4861 u8 8) u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1750,(R Z6372 u104 104),Z1750,Z1750⟩,⟨Z2522,Z7535,Z2522,Z2522⟩⟩,⟨⟨Z475,Z3614,Z475,Z475⟩,⟨(R u88 Z1236 88),Z5199,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6640 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2719 113),(R Z7753 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3825,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1392,(R (R Z5635 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2171,Z6887,Z2171,Z2171⟩,(R Z2887 u104 104)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3246,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R (R Z4790 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1532 93),Z6084,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),Z7317,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z244,Z3413,Z244,Z244⟩,⟨(R Z1118 u24 24),(R (R Z4888 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1789 u33 33),Z6444,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2554 113),(R Z7551 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z500,Z3672,Z500,Z500⟩,⟨(R u93 Z1292 93),Z5320,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z6683,Z1957,Z1957⟩,⟨Z2771,Z7785,Z2771,Z2771⟩⟩,⟨⟨Z594,Z3874,Z594,Z594⟩,⟨Z1412,(R (R Z5747 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2199,(R Z7001 u104 104),Z2199,Z2199⟩,(R Z2972 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3280,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,(R (R Z4815 u8 8) u72 72),Z980,Z980⟩,⟨(R u29 Z1569 29),(R Z6208 u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7491,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3489,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1140,(R (R Z4934 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1824,Z6546,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z7606 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z528,Z3726,Z528,Z528⟩,⟨Z1343,Z5380,Z1343,Z1343⟩,⟨(R (R u103 Z2024 103) u104 104),Z6793,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2808 u39 39),(R Z7825 u108 108),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4736 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,Z5802,Z1445,Z1445⟩,⟨Z2246,Z7086,Z2246,Z2246⟩,Z3012⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3315 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1009,(R (R Z4840 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u88 Z1637 88),(R Z6268 u108 108),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7519,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u103 Z344 103),Z3566,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1179 88),(R (R Z5054 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1848,Z6596,Z1848,Z1848⟩,⟨(R Z2652 u60 60),Z7718,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z551,Z3767,Z551,Z551⟩,⟨Z1362,Z5464,Z1362,Z1362⟩,⟨(R u109 Z2116 109),Z6842,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2845⟩,⟨⟨(R u16 Z729 16),(R (R Z4754 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1483 29),Z5964,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z7174,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3205,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z4775 u8 8) u72 72),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1504 29),Z6045,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),(R Z7272 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z191,Z3372,Z191,Z191⟩,⟨(R u29 Z1044 29),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1755,Z6382,Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R (R Z7539 u104 104) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z483,Z3632,Z483,Z483⟩,⟨(R u88 Z1245 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1931,Z6654,Z1931,Z1931⟩,⟨Z2736,Z7760,Z2736,Z2736⟩⟩,⟨⟨Z575,Z3843,Z575,Z575⟩,⟨Z1396,(R (R Z5669 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2182,Z6946,Z2182,Z2182⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3260,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z931 u81 81),(R (R Z4798 u8 8) u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1536 93),Z6120,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),(R Z7345 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z265,Z3427,Z265,Z265⟩,⟨(R u88 Z1122 88),(R (R Z4897 u8 8) u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u103 Z1798 103),(R Z6504 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),Z7555,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z504,Z3689,Z504,Z504⟩,⟨Z1307,(R (R Z5349 u60 60) u124 124),Z1307,Z1307⟩,⟨(R Z1972 u104 104),Z6696,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2776,(R (R Z7799 u104 104) u108 108),Z2776,Z2776⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3878,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1416,Z5757,Z1416,Z1416⟩,⟨Z2229,(R Z7010 u104 104),Z2229,Z2229⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3294,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z986 u81 81),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u93 Z1583 93),Z6216,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7495,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z298,Z3498,Z298,Z298⟩,⟨Z1161,Z4979,Z1161,Z1161⟩,⟨Z1828,Z6556,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z7688,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z536,Z3732,Z536,Z536⟩,⟨Z1348,(R (R Z5387 u60 60) u124 124),Z1348,Z1348⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6799 u108 108),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2816 103),Z7848,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z684 16),(R (R Z4741 u8 8) u72 72),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1453,(R (R Z5844 u60 60) u124 124),Z1453,Z1453⟩,⟨Z2255,Z7091,Z2255,Z2255⟩,(R Z3021 u60 60)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3319,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1022 88),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u88 Z1650 88),Z6280,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2491 49),(R Z7523 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z406,Z3579,Z406,Z406⟩,⟨(R u88 Z1184 88),(R (R Z5070 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6606 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2667,Z7735,Z2667,Z2667⟩⟩,⟨⟨Z558,Z3794,Z558,Z558⟩,⟨Z1370,Z5521,Z1370,Z1370⟩,⟨(R Z2133 u97 97),(R Z6849 u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2854⟩,⟨⟨(R Z772 u80 80),(R (R Z4758 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),Z5992,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z7206,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3209,Z35,Z35⟩,⟨(R Z904 u17 17),(R (R Z4780 u8 8) u72 72),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1508 29),Z6064,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z7309,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3382,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1760 u97 97),Z6416,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2530 49),(R Z7543 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z489,Z3639,Z489,Z489⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5282 u60 60) u124 124),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1939,Z6668,Z1939,Z1939⟩,⟨Z2749,(R Z7771 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z579,Z3854,Z579,Z579⟩,⟨Z1403,Z5704,Z1403,Z1403⟩,⟨(R Z2186 u108 108),(R Z6951 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3266,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R (R Z4804 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1555 29),(R Z6144 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z7364,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3456,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1131,(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),Z1131,Z1131⟩,⟨(R u103 Z1809 103),Z6516,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),(R Z7580 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z508,Z3708,Z508,Z508⟩,⟨Z1322,Z5359,Z1322,Z1322⟩,⟨(R Z1976 u104 104),Z6722,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2782,(R Z7803 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3882,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1425,Z5774,Z1425,Z1425⟩,⟨(R Z2236 u108 108),(R Z7016 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3304,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,(R (R Z4829 u8 8) u72 72),Z992,Z992⟩,⟨(R u93 Z1593 93),Z6232,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2452,Z7500,Z2452,Z2452⟩⟩,⟨⟨(R Z321 u8 8),Z3505,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1169 u24 24),Z5014,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1832,(R Z6572 u104 104),Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R Z7698 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z542,Z3739,Z542,Z542⟩,⟨Z1353,(R (R Z5400 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2047,(R Z6811 u108 108),Z2047,Z2047⟩,(R u103 Z2823 103)⟩,⟨⟨Z714,(R (R Z4746 u8 8) u72 72),Z714,Z714⟩,⟨(R Z1463 u124 124),(R (R Z5866 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2265 u60 60),(R Z7130 u108 108),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3037⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3326,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1026 88),(R (R Z4850 u8 8) u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1729,Z6358,Z1729,Z1729⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7527,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3586,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1192,Z5122,Z1192,Z1192⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6616 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2676 u124 124),(R Z7742 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z562,Z3800,Z562,Z562⟩,⟨Z1381,Z5592,Z1381,Z1381⟩,⟨Z2151,(R Z6858 u104 104),Z2151,Z2151⟩,Z2868⟩,⟨⟨(R u16 Z778 16),(R (R Z4763 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1491 93),(R Z6002 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z7210,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3182,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z787 16),(R (R Z4768 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1496 93),Z6012,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z7218,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z181,Z3339,Z181,Z181⟩,⟨Z1031,(R (R Z4857 u8 8) u72 72),Z1031,Z1031⟩,⟨(R Z1736 u33 33),(R Z6369 u104 104),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2512 113),(R Z7532 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z455,Z3595,Z455,Z455⟩,⟨(R u88 Z1231 88),(R (R Z5187 u60 60) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z1905 109),(R Z6632 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R Z7749 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z568,Z3821,Z568,Z568⟩,⟨Z1389,(R (R Z5614 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2159,(R Z6868 u108 108),Z2159,Z2159⟩,(R u88 Z2879 88)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3235,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z4787 u8 8) u72 72),Z922,Z922⟩,⟨(R u93 Z1529 93),Z6078,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),Z7314,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3403,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,(R (R Z4885 u8 8) u72 72),Z1101,Z1101⟩,⟨(R (R Z1786 u33 33) u39 39),Z6432,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2551 113),(R Z7548 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z497,Z3647,Z497,Z497⟩,⟨(R u93 Z1281 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,Z6680,Z1948,Z1948⟩,⟨Z2762,(R Z7780 u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u16 Z584 16),Z3866,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1409,(R (R Z5735 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2196,(R Z6993 u104 104),Z2196,Z2196⟩,(R Z2968 u60 60)⟩⟩,⟨⟨⟨Z87,Z3274,Z87,Z87⟩,⟨(R Z962 u17 17),(R (R Z4812 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1566 29),Z6192,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7390,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z291,Z3471,Z291,Z291⟩,⟨(R u88 Z1136 88),Z4925,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1821,Z6536,Z1821,Z1821⟩,⟨(R u49 Z2590 49),(R Z7598 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z522,Z3722,Z522,Z522⟩,⟨Z1335,Z5376,Z1335,Z1335⟩,⟨(R u103 Z2021 103),Z6766,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,(R Z7818 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4733 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1441,Z5798,Z1441,Z1441⟩,⟨Z2241,Z7082,Z2241,Z2241⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3312 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1003,(R (R Z4837 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u16 Z1618 16),Z6256,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7516,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z340,Z3533,Z340,Z340⟩,⟨(R u88 Z1175 88),(R (R Z5044 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1837,Z6584,Z1837,Z1837⟩,⟨(R Z2649 u60 60),(R Z7706 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z547,Z3762,Z547,Z547⟩,⟨Z1358,(R (R Z5440 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z6839,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2840⟩,⟨⟨(R Z721 u80 80),(R (R Z4751 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1473 29),Z5935,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),(R Z7152 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3199,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z796 16),(R (R Z4772 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1501 29),Z6028,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z7259,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3355,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1035,(R (R Z4862 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1751,(R Z6376 u108 108),Z1751,Z1751⟩,⟨(R u49 Z2523 49),Z7536,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z478,Z3615,Z478,Z478⟩,⟨(R u88 Z1238 88),(R (R Z5219 u60 60) u124 124),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1924,(R Z6644 u108 108),Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z7754,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3826,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1393,(R (R Z5660 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2179,Z6895,Z2179,Z2179⟩,Z2893⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3255,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R (R Z4794 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1533 93),Z6092,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),Z7318,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z247,Z3417,Z247,Z247⟩,⟨(R Z1119 u24 24),(R (R Z4889 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6448,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2555 113),Z7552,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z501,Z3674,Z501,Z501⟩,⟨(R u93 Z1293 93),Z5330,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,Z6684,Z1967,Z1967⟩,⟨Z2772,Z7789,Z2772,Z2772⟩⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,⟨Z1413,(R (R Z5750 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2209,(R Z7002 u108 108),Z2209,Z2209⟩,Z2978⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3284,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z983 u81 81),(R (R Z4817 u8 8) u72 72),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u93 Z1580 93),Z6210,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),Z7492,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3493,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1146,Z4942,Z1146,Z1146⟩,⟨Z1825,Z6548,Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R Z7612 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z531,Z3727,Z531,Z531⟩,⟨Z1344,Z5381,Z1344,Z1344⟩,⟨(R (R u103 Z2025 103) u104 104),Z6795,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2809,Z7835,Z2809,Z2809⟩⟩,⟨⟨Z671,(R (R Z4737 u8 8) u72 72),Z671,Z671⟩,⟨Z1447,(R (R Z5811 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2247,(R Z7087 u104 104),Z2247,Z2247⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3316 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1016 88),(R (R Z4842 u8 8) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u88 Z1641 88),Z6272,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z7520,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩⟩,⟨⟨(R u103 Z345 103),Z3572,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1180 88),(R (R Z5055 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1854,Z6600,Z1854,Z1854⟩,⟨(R Z2653 u60 60),Z7725,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z555,Z3773,Z555,Z555⟩,⟨Z1365,Z5474,Z1365,Z1365⟩,⟨(R u109 Z2121 109),Z6843,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2846⟩,⟨⟨Z750,(R (R Z4755 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1484 93),Z5968,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z7202,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 (R Z803 u8 8) 16),(R (R Z4777 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1505 29),Z6047,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z7285,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3373,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u93 Z1070 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,Z6400,Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z7540 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z485,Z3633,Z485,Z485⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5265 u60 60) u124 124),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1934,Z6656,Z1934,Z1934⟩,⟨Z2742,Z7761,Z2742,Z2742⟩⟩,⟨⟨(R u16 Z576 16),Z3847,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1400,Z5694,Z1400,Z1400⟩,⟨(R Z2183 u108 108),Z6948,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3261,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u81 81),(R (R Z4799 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1552,Z6128,Z1552,Z1552⟩,⟨Z2381,Z7353,Z2381,Z2381⟩⟩,⟨⟨Z267,Z3430,Z267,Z267⟩,⟨(R u88 Z1124 88),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1799,(R Z6508 u108 108),Z1799,Z1799⟩,⟨Z2575,Z7558,Z2575,Z2575⟩⟩,⟨⟨Z505,Z3691,Z505,Z505⟩,⟨Z1309,Z5353,Z1309,Z1309⟩,⟨(R Z1973 u104 104),Z6700,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2778,(R (R Z7800 u104 104) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3879,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1418,Z5760,Z1418,Z1418⟩,⟨Z2230,(R Z7013 u104 104),Z2230,Z2230⟩,Z2990⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3298,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z988 u81 81),(R (R Z4824 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1590 93),Z6220,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2424 109),Z7496,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3500,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1165,Z4996,Z1165,Z1165⟩,⟨Z1829,Z6560,Z1829,Z1829⟩,⟨(R u113 Z2614 113),(R Z7689 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z537,Z3733,Z537,Z537⟩,⟨Z1349,Z5388,Z1349,Z1349⟩,⟨Z2041,Z6800,Z2041,Z2041⟩,(R u103 Z2819 103)⟩,⟨⟨(R u16 Z685 16),(R (R Z4742 u8 8) u72 72),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1456,(R (R Z5850 u60 60) u124 124),Z1456,Z1456⟩,⟨Z2260,Z7093,Z2260,Z2260⟩,(R Z3022 u60 60)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3320,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1023,(R (R Z4847 u8 8) u72 72),Z1023,Z1023⟩,⟨(R Z1655 u80 80),Z6288,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2492 49),(R Z7524 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3581,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1186,Z5076,Z1186,Z1186⟩,⟨(R Z1867 u104 104),(R Z6608 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2670,Z7736,Z2670,Z2670⟩⟩,⟨⟨Z559,Z3795,Z559,Z559⟩,⟨Z1374,(R (R Z5529 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2136,Z6850,Z2136,Z2136⟩,Z2857⟩,⟨⟨(R Z773 u80 80),(R (R Z4759 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1488 93),Z5996,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),(R Z7207 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3211,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z906 u17 17),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1509 29),Z6068,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z7310,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3384,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1761 u97 97),(R Z6420 u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2531 49),(R Z7544 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z491,Z3641,Z491,Z491⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5298,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z1940,Z6672,Z1940,Z1940⟩,⟨Z2750,(R Z7774 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z580,Z3855,Z580,Z580⟩,⟨Z1404,(R (R Z5705 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2187,(R Z6952 u108 108),Z2187,Z2187⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3267,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,(R (R Z4806 u8 8) u72 72),Z941,Z941⟩,⟨(R u29 Z1556 29),Z6148,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R (R Z7370 u104 104) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3458,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u88 Z1132 88),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1815 u97 97),Z6520,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2579 49),(R Z7581 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z509,Z3710,Z509,Z509⟩,⟨Z1323,(R (R Z5360 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u103 Z2015 103),(R Z6723 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2783,(R Z7805 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨(R Z1437 u60 60),(R (R Z5776 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2237 u108 108),Z7023,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3305,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,(R (R Z4831 u8 8) u72 72),Z993,Z993⟩,⟨(R u93 Z1594 93),Z6238,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2453 16),Z7512,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3506,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1170 u24 24),(R (R Z5018 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1833,(R Z6576 u108 108),Z1833,Z1833⟩,⟨Z2626,Z7699,Z2626,Z2626⟩⟩,⟨⟨Z543,Z3741,Z543,Z543⟩,⟨Z1354,Z5401,Z1354,Z1354⟩,⟨(R (R Z2052 u8 8) u39 39),Z6812,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u103 Z2827 103)⟩,⟨⟨Z715,(R (R Z4747 u8 8) u72 72),Z715,Z715⟩,⟨(R Z1464 u124 124),(R (R Z5867 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2266 u60 60),Z7131,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3038⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3327,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1027 88),(R (R Z4852 u8 8) u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1730,Z6360,Z1730,Z1730⟩,⟨(R u113 Z2506 113),Z7528,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3589,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,(R (R Z5124 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1871,(R Z6620 u104 104),Z1871,Z1871⟩,⟨Z2677,(R Z7743 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z563,Z3811,Z563,Z563⟩,⟨Z1382,Z5593,Z1382,Z1382⟩,⟨Z2152,(R Z6860 u104 104),Z2152,Z2152⟩,Z2871⟩,⟨⟨(R u16 Z780 16),(R (R Z4764 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1492 93),(R Z6004 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z7211,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3183,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z789 16),(R (R Z4769 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1497 93),Z6016,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z7239,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z182,Z3351,Z182,Z182⟩,⟨(R u88 Z1032 88),(R (R Z4858 u8 8) u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1737 u33 33),(R Z6370 u104 104),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2515 113),Z7533,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z459,Z3596,Z459,Z459⟩,⟨(R u88 Z1232 88),(R (R Z5191 u60 60) u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u109 Z1906 109),(R Z6634 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R Z7751 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z569,Z3823,Z569,Z569⟩,⟨Z1390,Z5618,Z1390,Z1390⟩,⟨Z2161,Z6869,Z2161,Z2161⟩,(R u88 Z2881 88)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3237,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,(R (R Z4788 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 Z1530 93),Z6080,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),Z7315,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3405,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1112,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z1112,Z1112⟩,⟨(R (R Z1787 u33 33) u39 39),Z6436,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2552 113),(R Z7549 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z498,Z3649,Z498,Z498⟩,⟨(R u93 Z1286 93),Z5317,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1950,Z6681,Z1950,Z1950⟩,⟨Z2763,Z7782,Z2763,Z2763⟩⟩,⟨⟨Z585,Z3868,Z585,Z585⟩,⟨Z1410,(R (R Z5740 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2197,(R Z6994 u108 108),Z2197,Z2197⟩,(R Z2969 u60 60)⟩⟩,⟨⟨⟨Z88,Z3278,Z88,Z88⟩,⟨Z970,(R (R Z4813 u8 8) u72 72),Z970,Z970⟩,⟨(R u29 Z1567 29),Z6196,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2411 109),Z7391,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z292,Z3472,Z292,Z292⟩,⟨(R u88 Z1137 88),Z4928,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1822,(R Z6540 u104 104),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z7599,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z524,Z3724,Z524,Z524⟩,⟨Z1336,Z5377,Z1336,Z1336⟩,⟨(R u103 Z2022 103),Z6770,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2796,(R Z7820 u108 108),Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4734 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1442,(R (R Z5799 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2243,Z7084,Z2243,Z2243⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3313 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,(R (R Z4838 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u16 Z1625 16),Z6260,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z7517,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩⟩,⟨⟨(R u103 Z341 103),Z3536,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1177 88),(R (R Z5048 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1838,Z6588,Z1838,Z1838⟩,⟨(R Z2650 u60 60),(R Z7712 u108 108),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z548,Z3763,Z548,Z548⟩,⟨Z1359,(R (R Z5451 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u109 Z2110 109),(R Z6840 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2841⟩,⟨⟨Z722,(R (R Z4752 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1474 29),Z5956,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z7165,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3201,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 (R Z798 u8 8) 16),(R (R Z4773 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1502 29),Z6032,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z7262,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3357,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1039,(R (R Z4863 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1753,Z6378,Z1753,Z1753⟩,⟨(R u49 Z2524 49),Z7537,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z481,Z3619,Z481,Z481⟩,⟨(R u88 Z1240 88),Z5252,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1925,(R Z6648 u108 108),Z1925,Z1925⟩,⟨Z2731,Z7755,Z2731,Z2731⟩⟩,⟨⟨Z573,Z3827,Z573,Z573⟩,⟨Z1394,Z5666,Z1394,Z1394⟩,⟨Z2180,Z6903,Z2180,Z2180⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3258,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),Z928,Z928⟩,⟨(R u93 Z1534 93),Z6100,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z7319,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z256,Z3418,Z256,Z256⟩,⟨Z1120,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z1120,Z1120⟩,⟨(R u103 Z1796 103),Z6496,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),Z7553,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z502,Z3675,Z502,Z502⟩,⟨(R u93 Z1299 93),Z5342,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1969,Z6686,Z1969,Z1969⟩,⟨Z2774,(R (R Z7797 u104 104) u108 108),Z2774,Z2774⟩⟩,⟨⟨Z605,Z3876,Z605,Z605⟩,⟨Z1414,(R (R Z5751 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2211,Z7003,Z2211,Z2211⟩,Z2979⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3292,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z984 u81 81),(R (R Z4819 u8 8) u72 72),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u93 Z1581 93),Z6212,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),(R Z7493 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3495,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1148,Z4947,Z1148,Z1148⟩,⟨Z1826,Z6550,Z1826,Z1826⟩,⟨(R u113 Z2605 113),Z7618,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z533,Z3729,Z533,Z533⟩,⟨Z1345,Z5383,Z1345,Z1345⟩,⟨(R (R u103 Z2026 103) u104 104),Z6797,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2810 u39 39),Z7844,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4738 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1450,(R (R Z5814 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2249,(R Z7088 u108 108),Z2249,Z2249⟩,Z3019⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1020 88),(R (R Z4844 u8 8) u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1643 88),Z6274,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z7521,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩⟩,⟨⟨(R u103 Z346 103),Z3574,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1181 88),Z5057,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1860,(R (R Z6602 u104 104) u108 108),Z1860,Z1860⟩,⟨(R Z2654 u60 60),(R Z7733 u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z556,Z3774,Z556,Z556⟩,⟨Z1368,(R (R Z5478 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z6847,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2851⟩,⟨⟨Z767,(R (R Z4756 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1485 93),Z5980,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z7204,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3207,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R (R Z4778 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1506 29),Z6052,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),Z7291,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3375,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u93 Z1076 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1758,Z6408,Z1758,Z1758⟩,⟨(R u49 Z2528 49),(R Z7541 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z486,Z3635,Z486,Z486⟩,⟨(R u88 Z1249 88),Z5272,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1936,Z6660,Z1936,Z1936⟩,⟨Z2743,(R (R Z7769 u104 104) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u16 Z577 16),Z3848,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1401,(R (R Z5695 u60 60) u124 124),Z1401,Z1401⟩,⟨(R Z2184 u108 108),Z6949,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3263,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u81 81),(R (R Z4802 u8 8) u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1553,Z6132,Z1553,Z1553⟩,⟨(R u45 Z2383 45),(R Z7362 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3451,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u88 Z1125 88),(R (R Z4899 u8 8) u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1800,Z6512,Z1800,Z1800⟩,⟨(R u49 Z2576 49),Z7559,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z506,Z3694,Z506,Z506⟩,⟨Z1315,Z5354,Z1315,Z1315⟩,⟨(R Z1974 u104 104),Z6708,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2780,(R (R Z7801 u104 104) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R Z615 u108 108),Z3880,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1421,Z5768,Z1421,Z1421⟩,⟨Z2233,(R Z7014 u104 104),Z2233,Z2233⟩,Z2991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3299,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z989,(R (R Z4825 u8 8) u72 72),Z989,Z989⟩,⟨(R u93 Z1591 93),Z6224,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z7498,Z2435,Z2435⟩⟩,⟨⟨Z300,Z3501,Z300,Z300⟩,⟨Z1166,Z5005,Z1166,Z1166⟩,⟨Z1830,Z6564,Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R Z7690 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z539,Z3735,Z539,Z539⟩,⟨Z1350,Z5389,Z1350,Z1350⟩,⟨Z2042,Z6807,Z2042,Z2042⟩,(R u103 Z2821 103)⟩,⟨⟨Z688,(R (R Z4744 u8 8) u72 72),Z688,Z688⟩,⟨(R Z1461 u124 124),(R (R Z5861 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2263 u60 60),Z7094,(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3321,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1024,(R (R Z4848 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1712,Z6292,Z1712,Z1712⟩,⟨(R u49 Z2496 49),Z7525,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3582,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1187,Z5079,Z1187,Z1187⟩,⟨(R Z1868 u108 108),(R Z6610 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2673,Z7738,Z2673,Z2673⟩⟩,⟨⟨Z560,Z3797,Z560,Z560⟩,⟨Z1377,(R (R Z5584 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2138,(R (R Z6856 u104 104) u108 108),Z2138,Z2138⟩,(R Z2864 u24 24)⟩,⟨⟨(R Z774 u80 80),(R (R Z4761 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5998 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),(R Z7208 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z907 u17 17),(R (R Z4782 u8 8) u72 72),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1510 29),(R Z6072 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),Z7311,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3385,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1088 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1762 u97 97),(R Z6424 u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2532 49),(R Z7545 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z492,Z3642,Z492,Z492⟩,⟨(R u88 (R Z1253 u72 72) 88),(R (R Z5300 u60 60) u124 124),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z1943,Z6674,Z1943,Z1943⟩,⟨Z2754,(R Z7776 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z581,Z3856,Z581,Z581⟩,⟨Z1406,(R (R Z5706 u60 60) u124 124),Z1406,Z1406⟩,⟨(R Z2188 u108 108),Z6953,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3268,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z957 u17 17),(R (R Z4809 u8 8) u72 72),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1557 29),Z6150,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),(R Z7375 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z281,Z3460,Z281,Z281⟩,⟨(R u88 Z1133 88),(R (R Z4903 u8 8) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1818,Z6524,Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z7582,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z510,Z3716,Z510,Z510⟩,⟨Z1327,(R (R Z5370 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u103 Z2016 103),(R Z6724 u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2784,(R Z7809 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3884,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1438 u60 60),(R (R Z5783 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R Z2238 u108 108),Z7029,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3306,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z997,(R (R Z4833 u8 8) u72 72),Z997,Z997⟩,⟨(R u93 Z1595 93),Z6240,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u16 Z2454 16),Z7513,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3527,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1171 u24 24),Z5019,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1834,Z6578,Z1834,Z1834⟩,⟨Z2628,Z7700,Z2628,Z2628⟩⟩,⟨⟨Z544,Z3756,Z544,Z544⟩,⟨Z1355,(R (R Z5405 u60 60) u124 124),Z1355,Z1355⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6831 u104 104),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u103 Z2830 103)⟩,⟨⟨(R Z718 u80 80),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1465 u124 124),(R (R Z5869 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2267 u60 60),(R Z7138 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3042⟩⟩,⟨⟨⟨Z175,Z3328,Z175,Z175⟩,⟨(R u88 Z1028 88),(R (R Z4854 u8 8) u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1733 u33 33),Z6365,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2507 113),Z7529,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3591,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1200,(R (R Z5145 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u45 Z1879 45),(R Z6624 u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2678 u124 124),(R Z7745 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z564,Z3813,Z564,Z564⟩,⟨Z1383,(R (R Z5595 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2156,(R Z6862 u104 104),Z2156,Z2156⟩,(R u88 Z2873 88)⟩,⟨⟨(R u16 Z781 16),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1493 93),Z6006,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z7212,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3169⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34922 ok34922)
