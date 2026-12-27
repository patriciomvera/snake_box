import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s37985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358953199) (lf 1153030368606601272) (lf 57349)) (node (lf 16174669997) (lf 116559507521576) (lf 16174669997) (lf 16174669997)) (node (lf 1044953874296258756) (lf 9298059838636526469184) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751488355205487820840) (lf 1071946878649925640) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 25840603750407) (lf 3162391) (lf 1153052362329145452) (lf 25840603750407)) (node (lf 9002857885867424645268) (lf 112163608428616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 138004547862536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826572574823) (lf 828752495148040204) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10478164998020038606868) (lf 3227975) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558540946620442) (lf 8855392004271011168284) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 137999715794980) (lf 778323) (lf 778323)) (node (lf 112434676557187076642734132) (lf 1044953867785797646) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 31338833174565) (lf 3211639) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581245) (lf 9298059827641410191404) (lf 1581245) (lf 1581245)) (node (lf 942183) (lf 140754334449752) (lf 942183) (lf 942183)) (node (lf 66528440295481) (lf 7969876235535350530084) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2483101701) (lf 141304224751857) (lf 891820483728162884) (lf 2483101701)) (node (lf 1080969475363537064) (lf 123156845821996) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 44535388872717) (lf 139651399532616) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 101160438923272) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1220629) (lf 3178789) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 1736788) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 138004279394316) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144046262788374702) (lf 1044943972181000204) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1843357) (lf 3539285) (lf 1843357) (lf 1843357)) (node (lf 1548349) (lf 95668786282536) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1130533259983028262) (lf 1728667) (lf 1728667)) (node (lf 134705544077493) (lf 1153011674492731412) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 128105521160359) (lf 3506557) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377215173) (lf 105564793733166) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 1130538762775740532) (lf 7315693637) (lf 7315693637)) (node (lf 141303956299993) (lf 8560262117887677497380) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 8560262136579375169606) (lf 2617319431)) (node (lf 64324987412517) (lf 139649654702126) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192777) (lf 9298113888429124780108) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930661) (lf 1071965570347876360) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 954862087519248530) (lf 3359023) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1130493676355878932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175194345) (lf 1071939182068416526) (lf 16175194345) (lf 16175194345))) (node (node (lf 125906229469349) (lf 3514795) (lf 125906229469349) (lf 125906229469349)) (node (lf 12684992669) (lf 7896107275837910876200) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 1130512371275055172) (lf 14832804045) (lf 14832804045)) (node (lf 65428660084791) (lf 7969732112650693017622) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 15772016811) (lf 112160655638556) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 8855337974269622157364) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 107756703039496) (lf 7449944167) (lf 7449944167)) (node (lf 9445854497302812360888) (lf 7969822193439333613606) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1188989886728839174) (lf 3227913) (lf 140753058463824) (lf 1188989886728839174)) (node (lf 134702322573477) (lf 116560447045686) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610195) (lf 138005084799003) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104396091597) (lf 1099005860212703240) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (node (lf 136901614297269) (lf 7822284264148849655836) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509769) (lf 1130512368188047382) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056519836713138) (lf 1107976775717404686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10847144912193109417990) (lf 3244397) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114341567) (lf 7896161319033439420456) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 1130538759688732742) (lf 14967038111) (lf 14967038111)) (node (lf 140204310421687) (lf 7305658340891777351716) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1433647) (lf 1294366) (lf 1433647) (lf 1433647)) (node (lf 48933166964745) (lf 9371846809433940754486) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1107966880112607240) (lf 16040911047) (lf 16040911047)) (node (lf 14020088513050138345532) (lf 9076770953051996094502) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 155655) (lf 9445881521099733975230) (lf 1098979471933440056) (lf 155655)) (node (lf 1581231) (lf 136350717116456) (lf 1581231) (lf 1581231)) (node (lf 127557845983430) (lf 139650862661696) (lf 127557845983430) (lf 127557845983430)) (node (lf 108807751488355205353373736) (lf 882796790993436680) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1215997190170861574) (lf 3326231) (lf 9076897093423981297774) (lf 1215997190170861574)) (node (lf 65424767508519) (lf 131954818023496) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 17181138952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438291503) (lf 972867685371379724) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302559) (lf 3162443) (lf 1302559) (lf 1302559)) (node (lf 2056381) (lf 9371729702649489375262) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 1130533259848810532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664576213) (lf 140753058463758) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 57728185999399) (lf 3342711) (lf 57728185999399) (lf 57728185999399)) (node (lf 2105537) (lf 8855355984270085161004) (lf 2105537) (lf 2105537)) (node (lf 1925349) (lf 1130538761970434152) (lf 1925349) (lf 1925349)) (node (lf 66528305946681) (lf 7969885242734605287460) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 4630618117) (lf 141304224686273) (lf 972885277557784644) (lf 4630618117)) (node (lf 7717953587) (lf 139649520484396) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947140) (lf 8855401035659521736776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 1071957873766367240) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3309861) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 2031736) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 17181925388) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946281) (lf 127550328799244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29140078370853) (lf 3277145) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389140541) (lf 9150395800859894513704) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 140754334040102) (lf 6510321749) (lf 6510321749)) (node (lf 9150688575524852891828) (lf 828743700665794580) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15637881001) (lf 3408255) (lf 15637881001) (lf 15637881001)) (node (lf 1026937276964864197) (lf 112161863598126) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6778560549) (lf 81365202731016) (lf 6778560549) (lf 6778560549)) (node (lf 136905775325369) (lf 1153040262869221412) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 4764852231) (lf 3293443) (lf 9003056051943247773766) (lf 4764852231)) (node (lf 64325255864357) (lf 112162266251316) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513271053890756680) (lf 131955623329876) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 68726792429613) (lf 118753162035208) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 30238650327059) (lf 3424565) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023607) (lf 138554572243056) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348809) (lf 137998642053140) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952557) (lf 891802890870751246) (lf 17248952557) (lf 17248952557))) (node (node (lf 125906229436549) (lf 3228003) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 9371846801737359360040) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1130533261996294212) (lf 14832738461) (lf 14832738461)) (node (lf 113039213253971786519593014) (lf 1153012774138593302) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 24741897609229) (lf 123155772080156) (lf 24741897609229) (lf 24741897609229)) (node (lf 126457260597382) (lf 8855355988668131672116) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986864231) (lf 127550328258568) (lf 7986864231) (lf 7986864231)) (node (lf 9445854496202495295672) (lf 9002893904764476096550) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 111062084173963) (lf 3178765) (lf 140753863868496) (lf 111062084173963)) (node (lf 134702859493557) (lf 138550679928886) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972254741) (lf 137998775795720) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127590573) (lf 140753461166088) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386419851410) (lf 3473729) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 136901614280873) (lf 109961632350236) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930389) (lf 1130533258909286422) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727329415253) (lf 107757508788238) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 127005875314855) (lf 3309935) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819226783) (lf 9150548923247225389096) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 138004547862608) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 135805189939383) (lf 8707610890496253411364) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 61026049777679) (lf 131951999451166) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 136351656640566) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 891795194289242120) (lf 15503777959) (lf 15503777959)) (node (lf 141304224522429) (lf 9076843010646034153510) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1204357) (lf 141304359002353) (lf 8707908139066776682552) (lf 1204357)) (node (lf 16174653609) (lf 98967589650476) (lf 16174653609) (lf 16174653609)) (node (lf 1486246156249423882) (lf 7822338331533634011208) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 136904835915945) (lf 1044926379994693640) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5570207763) (lf 3473693) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258007) (lf 1671244) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587159) (lf 137999715434508) (lf 48934106587159) (lf 48934106587159)) (node (lf 140203907735783) (lf 140748494503948) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14966579351) (lf 3342667) (lf 14966579351) (lf 14966579351)) (node (lf 2056383) (lf 9298113863140357341214) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 140754334023716) (lf 2056413) (lf 2056413)) (node (lf 139104933028053) (lf 6125057704176870785044) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 57727112224777) (lf 3539321) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940565911115726917) (lf 139649520484396) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1990891) (lf 1108015258624950299) (lf 1990891) (lf 1990891)) (node (lf 13872496543863466033208) (lf 1153030367264423972) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 78582687194285503361908741) (lf 9482770506747171700928) (lf 1153040265016705092) (lf 78582687194285503361908741)) (node (lf 12282388627) (lf 112161863598126) (lf 12282388627) (lf 12282388627)) (node (lf 120960038027460) (lf 9372026963314640552008) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040960235) (lf 107757508788232) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 3227943) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 131955623329876) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 138001057775630) (lf 135804653068487) (lf 135804653068487)) (node (lf 1657386792662171752) (lf 140753058463756) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10773132750418941878276) (lf 3490139) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4094009373) (lf 8855256902879259574312) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 1130522266074546232) (lf 8389369941) (lf 8389369941)) (node (lf 69827109511283) (lf 1107966880113098772) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 3020251147) (lf 86871887822876) (lf 3020251147) (lf 3020251147)) (node (lf 1026937276964839556) (lf 7896026217641687826484) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241445) (lf 5368807432) (lf 15638241445) (lf 15638241445)) (node (lf 136905641238745) (lf 9076861023945032040484) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11208417415) (lf 3375365) (lf 1044953867785797712) (lf 11208417415)) (node (lf 93089501971846011145191444) (lf 131953475846196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 136353804124246) (lf 16309199059) (lf 16309199059)) (node (lf 110016824868412175078228012) (lf 135247849717768) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10256632915856606773254) (lf 3211577) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524279119913) (lf 139654889193596) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769417) (lf 1130534358286712852) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986913395) (lf 1098968476816801806) (lf 7986913395) (lf 7986913395))) (node (node (lf 1026919682362613892) (lf 3178857) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8523358271) (lf 9150503887250951602216) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 140754334285892) (lf 8523620447) (lf 8523620447)) (node (lf 136905775538359) (lf 1153029266813255702) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11068532865973856059428) (lf 139648446742556) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120453701) (lf 8855401024664405458996) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 738671705165299720) (lf 7986798631) (lf 7986798631)) (node (lf 1007723) (lf 8781541983078813581350) (lf 1007723) (lf 1007723)))) (node (node (node (lf 42333143932933) (lf 3326221) (lf 1153051261475323992) (lf 42333143932933)) (node (lf 103915996881045) (lf 1572928) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 137999849668616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368016167084) (lf 91262015356940) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 253979) (lf 3178821) (lf 253979) (lf 253979)) (node (lf 1116998273120780468) (lf 9150503880653881835548) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454570708) (lf 140754333909014) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 66528306044981) (lf 1044943972181000206) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 127005338427527) (lf 3457393) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 17181139024) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9150697582724241866934) (lf 7305739405685070168100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745452199) (lf 94569274638376) (lf 11745452199) (lf 11745452199)) (node (lf 57730333810761) (lf 9298122883533751631926) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454227529) (lf 747687700647411720) (lf 62129454227529) (lf 62129454227529)) (node (lf 9445872513899808129212) (lf 9076897053841562697766) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 80273610948740) (lf 141304358969569) (lf 1153051259327840312) (lf 80273610948740)) (node (lf 1581225) (lf 112161729380396) (lf 1581225) (lf 1581225)) (node (lf 44535388921925) (lf 117661166649416) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 1107976775717404680) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161191059) (lf 3408159) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 131955086458956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 138001997414412) (lf 65426781003799) (lf 65426781003799)) (node (lf 140203773452463) (lf 1062950674377408524) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15100797085) (lf 3244369) (lf 15100797085) (lf 15100797085)) (node (lf 1400987) (lf 7822194198753371848744) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 137999850012710) (lf 2056415) (lf 2056415)) (node (lf 136905641074869) (lf 738671708118220820) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11342766245) (lf 3391869) (lf 11342766245) (lf 11342766245)) (node (lf 11953940565911115702276) (lf 7379517380278345973806) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852597349) (lf 140754334613612) (lf 7852597349) (lf 7852597349)) (node (lf 136905775554793) (lf 1071946878650286116) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 107763146588293) (lf 9482761497348356702400) (lf 1153055658179723332) (lf 107763146588293)) (node (lf 1482805) (lf 123156980039726) (lf 1482805) (lf 1482805)) (node (lf 129757137707204) (lf 131955086458956) (lf 129757137707204) (lf 129757137707204)) (node (lf 1941613) (lf 140750642249736) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 3457321) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 138004279394318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192107241) (lf 1044916484389896206) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10773348927599370608644) (lf 3408225) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 16980123837) (lf 8855301938875533361192) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 1130537659237564472) (lf 8389369885) (lf 8389369885)) (node (lf 69827109511223) (lf 8781695095570539806740) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11745468587) (lf 98966515908636) (lf 11745468587) (lf 11745468587)) (node (lf 1468229558448218118) (lf 7527172400960118521908) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16443547845) (lf 81365202747400) (lf 16443547845) (lf 16443547845)) (node (lf 141303956185273) (lf 1153055656032239652) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1188972292462395396) (lf 3514795) (lf 1062977062656868432) (lf 1188972292462395396)) (node (lf 101716973740197) (lf 105565330604086) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 139654083887216) (lf 16309182611) (lf 16309182611)) (node (lf 139104127639725) (lf 1098997064119549960) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171532435) (lf 3391803) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511308769138242404392) (lf 7084324429206577840156) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12691900407449987481672) (lf 1130493676490096662) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16443662515) (lf 91264834125838) (lf 16443662515) (lf 16443662515))) (node (node (lf 56628003282983) (lf 3309929) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228243487) (lf 131952670539816) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1130531063107223622) (lf 8523603999) (lf 8523603999)) (node (lf 136905775440087) (lf 1153040261929697302) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12684992677) (lf 100066161770526) (lf 12684992677) (lf 12684992677)) (node (lf 48933703852103) (lf 7896107283534492270646) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 891794094777597960) (lf 16577798375) (lf 16577798375)) (node (lf 2056427) (lf 1071947978161913894) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9887797121270128132100) (lf 3424531) (lf 9076861061328427384936) (lf 9887797121270128132100)) (node (lf 9002857885867424759972) (lf 131954281152576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 16844980232) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298240007367613317292) (lf 738671705165299724) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1269899) (lf 3293509) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 136349911810076) (lf 516157) (lf 516157)) (node (lf 778333) (lf 1130511269615927332) (lf 778333) (lf 778333)) (node (lf 112434676557187077582389332) (lf 118753162035214) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1035923583082487942) (lf 3195253) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 175926223028284) (lf 9298023798844391161900) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821465) (lf 1130534362850115672) (lf 17248821465) (lf 17248821465)) (node (lf 66528440393833) (lf 8781478931584518651940) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1071961176664260774) (lf 105564391079976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119310502125765) (lf 9298276005921082507318) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 90165322481672) (lf 66528037642281) (lf 66528037642281)) (node (lf 14093884496544902529086) (lf 8560181064089500958776) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 90117) (lf 141304358953151) (lf 972878680488017976) (lf 90117)) (node (lf 12953444521) (lf 117659019165736) (lf 12953444521) (lf 12953444521)) (node (lf 118760746303684) (lf 9371846814931498893376) (lf 118760746303684) (lf 118760746303684)) (node (lf 108807456308923179341512744) (lf 1098968476816801800) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961448981879698046982) (lf 3211543) (lf 9076897092324469669996) (lf 9961448981879698046982)) (node (lf 1499191) (lf 1638472) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 138004682096648) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856897071) (lf 882795691481792524) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10478164998020038606860) (lf 3260743) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564861) (lf 9298113862040845713436) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 1130522264732368932) (lf 778315) (lf 778315)) (node (lf 139104933028083) (lf 140751984590862) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 22542605918217) (lf 3252619) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581241) (lf 9371846803936382615596) (lf 1581241) (lf 1581241)) (node (lf 942187) (lf 1130533264412213352) (lf 942187) (lf 942187)) (node (lf 66528440164409) (lf 9002893903664964468772) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 4630585349) (lf 141304224751841) (lf 7969885260326791331908) (lf 4630585349)) (node (lf 1466419) (lf 131952938975276) (lf 1466419) (lf 1466419)) (node (lf 51132727140365) (lf 7896161336625625464904) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150634525732254580904) (lf 972878680487821320) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 29139004465171) (lf 3195173) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 1753174) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 138004547862540) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144046262788341934) (lf 1071965570347876364) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1843393) (lf 3424599) (lf 1843393) (lf 1843393)) (node (lf 4362575925) (lf 6715425583125804515368) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1130534359494672422) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618513108) (lf 6789149498030877360148) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416524453) (lf 3539325) (lf 12416524453) (lf 12416524453)) (node (lf 125908377247941) (lf 9371810776238875213870) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 140754334679156) (lf 7315693605) (lf 7315693605)) (node (lf 141303956299961) (lf 8781623046772594769956) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 4764803079) (lf 3227907) (lf 1153040265150922822) (lf 4764803079)) (node (lf 64324987412501) (lf 100067638165556) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396716473473078755400) (lf 8855446073854818779212) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68727060930637) (lf 1098987168514752520) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 954862087049461892) (lf 3408175) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558581) (lf 138553498501216) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 1130494775867523092) (lf 1777753) (lf 1777753)) (node (lf 17248952559) (lf 747687700647411726) (lf 17248952559) (lf 17248952559))) (node (node (lf 125905424130181) (lf 3539297) (lf 125905424130181) (lf 125905424130181)) (node (lf 16980091053) (lf 8855337967672552390696) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 138001863278660) (lf 16980353237) (lf 16980353237)) (node (lf 69826975162455) (lf 9002749780780306956310) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15771984011) (lf 1277980) (lf 15771984011) (lf 15771984011)) (node (lf 127007083520135) (lf 9150485879449511854132) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986815079) (lf 108856348885000) (lf 7986815079) (lf 7986815079)) (node (lf 9445854497302812229816) (lf 8560118003799113007142) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1188989886728839172) (lf 3260681) (lf 1108015258624950352) (lf 1188989886728839172)) (node (lf 134702322573461) (lf 117659958689846) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 16844423176) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104396091565) (lf 140753058463752) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782145159) (lf 3375425) (lf 118209782145159) (lf 118209782145159)) (node (lf 136902151184567) (lf 7896071240443822080028) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930391) (lf 137998776270870) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007157) (lf 1044936275599491086) (lf 2007157) (lf 2007157))) (node (node (lf 100617059377319) (lf 3309933) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 8855392010868080934952) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 140754334302278) (lf 17114587295) (lf 17114587295)) (node (lf 140204310323415) (lf 747687703466000420) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 25841409253391) (lf 116558836432926) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259986953) (lf 8855355989767643299894) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 140747420631048) (lf 16040911015) (lf 16040911015)) (node (lf 141304224719085) (lf 1153040263003439142) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1161938600137375748) (lf 9445881521099197104318) (lf 140749837041720) (lf 1161938600137375748)) (node (lf 1974447) (lf 138549740404776) (lf 1974447) (lf 1974447)) (node (lf 127557845983428) (lf 8855392024062220468288) (lf 127557845983428) (lf 127557845983428)) (node (lf 136905372803303) (lf 891803990382395400) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1204243) (lf 3375389) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 136352864600136) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 17181925384) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13503521126143666995246) (lf 1044925280483049484) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10551960982613777399830) (lf 3195211) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 7896026205547059920926) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1130534359360454692) (lf 1827037) (lf 1827037)) (node (lf 139104664576181) (lf 1108015258624950286) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 57727112241161) (lf 3375481) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 117659287601196) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 140754334580840) (lf 1990885) (lf 1990885)) (node (lf 66527500640313) (lf 8560181053094384680996) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 2483200005) (lf 141303956250849) (lf 1044942872669454404) (lf 2483200005)) (node (lf 12282405043) (lf 100067235512366) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 9150548940839411433544) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1107986671322202120) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645083369476) (lf 3326245) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968418983) (lf 2064508) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 137998775795726) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129856946257) (lf 17180524556) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139809902597) (lf 3342681) (lf 29139809902597) (lf 29139809902597)) (node (lf 4094074925) (lf 7084369471799921393704) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 1130511270958104632) (lf 6510321741) (lf 6510321741)) (node (lf 9298262528114529304756) (lf 8781478922788425629716) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1044936279962468516) (lf 3441023) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 954875284611965060) (lf 117659421818926) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906709733) (lf 90162369495048) (lf 15906709733) (lf 15906709733)) (node (lf 141303956283625) (lf 8707908128071660404772) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 1153049061244076102) (lf 2617434119)) (node (lf 64325255864341) (lf 1474612) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078755400) (lf 138552693194836) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 59930162339885) (lf 127550328799240) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 47830836371475) (lf 3359031) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524279136297) (lf 139654083887216) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 1130522263658627092) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952553) (lf 90165322481678) (lf 17248952553) (lf 17248952553))) (node (node (lf 810742502202318980) (lf 3309923) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4362592311) (lf 7822338313941447966760) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 1130534361507938372) (lf 16980353181) (lf 16980353181)) (node (lf 113038991888536552793096246) (lf 7305739397988488773654) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 59926403964941) (lf 131951865233436) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035945575462789254) (lf 8855392017465150701620) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927751) (lf 130849265795080) (lf 7449927751) (lf 7449927751)) (node (lf 2056315) (lf 1153029267886997542) (lf 2056315) (lf 2056315)))) (node (node (node (lf 24740957888523) (lf 3195149) (lf 9003056061838852423768) (lf 24740957888523)) (node (lf 101716973625493) (lf 139650191573046) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 90170355646472) (lf 64327403610133) (lf 64327403610133)) (node (lf 130307497500845) (lf 1108019656671526920) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870385950048390) (lf 3506497) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184553) (lf 8855337961075482624028) (lf 136902151184553) (lf 136902151184553)) (node (lf 136903762026697) (lf 1130534358420930582) (lf 136903762026697) (lf 136903762026697)) (node (lf 68727329415221) (lf 1044942872669356046) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 127004935774343) (lf 3342703) (lf 127004935774343) (lf 127004935774343)) (node (lf 17114325167) (lf 8855446054063609479208) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 138004682096720) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363734) (lf 8781397866791225835556) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11142112669538808283150) (lf 136350046027806) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57730333745221) (lf 139650191573046) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 1044917583901540360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9445872513900345131228) (lf 1153049059096592422) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138823) (lf 141304359002337) (lf 8781695115361749106744) (lf 1138823)) (node (lf 1581229) (lf 100067101294636) (lf 1581229) (lf 1581229)) (node (lf 15772262603) (lf 8855355999663247949896) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803301) (lf 1062940778772611080) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 82814444134824463330082835) (lf 3490077) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65425170161703) (lf 116561923440716) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254343) (lf 137999849668620) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192058031) (lf 891803990382395404) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 999903581552459926) (lf 3391821) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 9371900839435329765406) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 1130504672680280102) (lf 1810587) (lf 1810587)) (node (lf 139104933028021) (lf 6789140490831622602772) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 57728185999369) (lf 3187075) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953868503918762827780) (lf 8855392013067104190508) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 133056612319460) (lf 1108015261108060268) (lf 133056612319460) (lf 133056612319460)) (node (lf 13872496543862660726840) (lf 972867685371740196) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 11074183301) (lf 9482770506747171569856) (lf 1153049061109858372) (lf 11074183301)) (node (lf 16308953267) (lf 1425454) (lf 16308953267) (lf 16308953267)) (node (lf 129756131049668) (lf 9298276015816687157320) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040943819) (lf 972885277557686280) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283283) (lf 3260711) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 136353669906516) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 138001863180302) (lf 122609976533143) (lf 122609976533143)) (node (lf 1657386792662171728) (lf 1108015258624950284) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10773348927599370633253) (lf 3539291) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 8389107757) (lf 9150404808059149271080) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 1130531062167699512) (lf 6241820701) (lf 6241820701)) (node (lf 66528440377431) (lf 140747421122580) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 7181017131) (lf 92369446043676) (lf 7181017131) (lf 7181017131)) (node (lf 1630279) (lf 9150404814656219037748) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 127550328242184) (lf 16443613413) (lf 16443613413)) (node (lf 136905641238713) (lf 1153051257985663012) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 1098997064119550032) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 136351522422836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 139652339056726) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091627) (lf 17180524552) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10256777031044682629126) (lf 3277113) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524816023593) (lf 9297870667660967264284) (lf 66524816023593) (lf 66524816023593)) (node (lf 12691792317210438565960) (lf 1130537656821645332) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7852679219) (lf 140748494503950) (lf 7852679219) (lf 7852679219))) (node (node (lf 1026919682631049348) (lf 3211625) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4228309039) (lf 9298077839840896450600) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 138001997496390) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672231) (lf 1044917583902015510) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11068532865973856059404) (lf 92369580261406) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166964805) (lf 8855446060660679245876) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 747678904554258440) (lf 6912794663) (lf 6912794663)) (node (lf 2072827) (lf 9002902911963730853926) (lf 2072827) (lf 2072827)))) (node (node (node (lf 42334217805837) (lf 3162383) (lf 1153052360986968152) (lf 42334217805837)) (node (lf 134702859460773) (lf 116561118134336) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 138001057775624) (lf 117112149942421) (lf 117112149942421)) (node (lf 8855504637150434525356) (lf 108856348885004) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1286299) (lf 3195205) (lf 1286299) (lf 1286299)) (node (lf 1116994424628740264) (lf 9298077833243826683932) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1117012018962530504) (lf 747687708499165220) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 66528305913909) (lf 1071965570347876366) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 127005875298439) (lf 3482023) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047702584) (lf 9150404810258172526636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 17181925456) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957162926262) (lf 828752496758816804) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 16040452267) (lf 95668786282536) (lf 16040452267) (lf 16040452267)) (node (lf 48933703852041) (lf 9371909859828724056118) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738633) (lf 828752495148040200) (lf 66527500738633) (lf 66527500738633)) (node (lf 9335178535360133824700) (lf 7969876246530466807864) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1089541) (lf 141304358969537) (lf 9076870042139403075640) (lf 1089541)) (node (lf 16174817449) (lf 1409068) (lf 16174817449) (lf 16174817449)) (node (lf 44535388921869) (lf 131954818023496) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803241) (lf 140748628738056) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12013723795) (lf 3440927) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 136353133035596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 16844980236) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144046262788374758) (lf 140749836845068) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1581215) (lf 3293521) (lf 1581215) (lf 1581215)) (node (lf 2056363) (lf 7895981175048344272936) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 1130522264866586662) (lf 1826971) (lf 1826971)) (node (lf 139104664461525) (lf 7969732111551181389844) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101716168335525) (lf 3416479) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747322053) (lf 7527091332868290822190) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 1130537662861443182) (lf 7047258181) (lf 7047258181)) (node (lf 136905775554777) (lf 1098968476817162276) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1105927) (lf 3162371) (lf 972886377069412422) (lf 1105927)) (node (lf 31339638579237) (lf 131953073193006) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 136353133035596) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930667) (lf 108857020432392) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117110136283269) (lf 3375405) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 136353804124246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 138005219033102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363565) (lf 891795194289242126) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99517413531813) (lf 3440993) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058221) (lf 7527172394363048755240) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 1130538758749208632) (lf 15101305045) (lf 15101305045)) (node (lf 66528440148023) (lf 9076861015148939018260) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11611234443) (lf 100066027552796) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858438) (lf 7822320306140008218676) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16443547813) (lf 90162369511432) (lf 16443547813) (lf 16443547813)) (node (lf 141303956054201) (lf 7231952430489609371686) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1188989884648439812) (lf 3547567) (lf 1071984262045827152) (lf 1188989884648439812)) (node (lf 101716973740181) (lf 109963377180726) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771796639890) (lf 139654889193596) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 130307900154029) (lf 140751984590856) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145171) (lf 3440955) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511308769138242388008) (lf 94568469331996) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 123709622509781) (lf 1130494776001740822) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880275) (lf 1044926379994693646) (lf 16577880275) (lf 16577880275))) (node (node (lf 10846928735012546469894) (lf 3342697) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8523341871) (lf 136350717116456) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 1130533262130511942) (lf 15101321431) (lf 15101321431)) (node (lf 136905775440055) (lf 9076861016248450646038) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15906218149) (lf 105563719991326) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874311) (lf 8855337975369133785142) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 972858889278226440) (lf 15638257863) (lf 15638257863)) (node (lf 2072701) (lf 1098969576328790054) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9887797121271134789642) (lf 3195157) (lf 1153051262549065832) (lf 9887797121271134789642)) (node (lf 9002857885867424759956) (lf 136352327729216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 138003205521416) (lf 121510330671253) (lf 121510330671253)) (node (lf 1957999) (lf 747678904554258444) (lf 1957999) (lf 1957999))) (node (node (lf 1286173) (lf 3342661) (lf 1286173) (lf 1286173)) (node (lf 516147) (lf 138548935098396) (lf 516147) (lf 516147)) (node (lf 761939) (lf 891802896575283236) (lf 761939) (lf 761939)) (node (lf 112434676557187077582389300) (lf 127550328799246) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1035927981128999046) (lf 3277173) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 175926223028280) (lf 7527172396562072010796) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564942040) (lf 1130537661385048152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 66528440393817) (lf 9002839860469435924516) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11745468585) (lf 109962437656616) (lf 11745468585) (lf 11745468585)) (node (lf 128106595147973) (lf 7527172407557188288576) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 972867685371379720) (lf 62129453998121) (lf 62129453998121)) (node (lf 14093884496544902398014) (lf 8781541992974418231352) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 155653) (lf 9445881521099734106334) (lf 1044936275599687736) (lf 155653)) (node (lf 1433769) (lf 123156577386536) (lf 1433769) (lf 1433769)) (node (lf 127556839325892) (lf 8855355995265201438784) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751456828358694338600) (lf 140748494503944) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1215988393071165446) (lf 3277079) (lf 1153055660864077932) (lf 1215988393071165446)) (node (lf 31339772796967) (lf 116561655005256) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 138005084798984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826572574767) (lf 891802890870751244) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12684861589) (lf 3293511) (lf 12684861589) (lf 12684861589)) (node (lf 1548467) (lf 9298122869240100470812) (lf 1548467) (lf 1548467)) (node (lf 1007711) (lf 1044925283906158628) (lf 1007711) (lf 1007711)) (node (lf 136905641320661) (lf 1071984262045827086) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 57727112241189) (lf 3277175) (lf 57727112241189) (lf 57727112241189)) (node (lf 17248559289) (lf 7822338316140471222316) (lf 17248559289) (lf 17248559289)) (node (lf 1594336947366314084) (lf 1130534363923857512) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 66528306077785) (lf 1153029267752779812) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1409392645) (lf 141304224751809) (lf 8560181070686570725444) (lf 1409392645)) (node (lf 3691421747) (lf 136350985551916) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 8855392028460266979400) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579047833768) (lf 1044936275599491080) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46731190509587) (lf 3227941) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 1835104) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 138004682096652) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144045712696983726) (lf 1098987168514752524) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 123158188507292) (lf 3490135) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362575917) (lf 7379508369780556333096) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 1130537658029604902) (lf 1663131) (lf 1663131)) (node (lf 9298276040563618513076) (lf 7231871355800711905300) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15637749925) (lf 3359103) (lf 15637749925) (lf 15637749925)) (node (lf 117111747289221) (lf 109962840309806) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 140754334695542) (lf 7852564549) (lf 7852564549)) (node (lf 136905775456473) (lf 9002983975657512042532) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1543626759) (lf 3260675) (lf 8707908146763358076998) (lf 1543626759)) (node (lf 33538930286629) (lf 105565196386356) (lf 33538930286629) (lf 33538930286629)) (node (lf 1513262256791060552) (lf 9298167931624653324364) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727060930605) (lf 1107994367903711240) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 954862087519248516) (lf 3457327) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524279136309) (lf 139653010145376) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 1130504671472320532) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419347177) (lf 828752495148040206) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99517413499013) (lf 3162467) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091037) (lf 9150485872852442087464) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 1130522266879852612) (lf 14832803997) (lf 14832803997)) (node (lf 69826975031351) (lf 9076536757075279380502) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1053937981860438154) (lf 116558702215196) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 126458200129735) (lf 9298059832039456702516) (lf 126458200129735) (lf 126458200129735)) (node (lf 7047274567) (lf 5368823816) (lf 7047274567) (lf 7047274567)) (node (lf 9187586568371679461560) (lf 9076626837863919976486) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1006739467) (lf 3293449) (lf 140753461166160) (lf 1006739467)) (node (lf 103916265447589) (lf 131953610063926) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133264076869) (lf 16844439560) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507057627309) (lf 1108015258624950280) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 819742003734659206) (lf 3408193) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614297257) (lf 8855301932278463594524) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043081) (lf 1130522263792844822) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727597867123) (lf 140749836845070) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 96218610196615) (lf 3211631) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292319) (lf 9298113868637915480104) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 138003205521488) (lf 1843297) (lf 1843297)) (node (lf 140204310323383) (lf 7969741127546529169444) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 61026049810471) (lf 117658348077086) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933703852101) (lf 9371864823832450269238) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 747680004065902600) (lf 16577781959) (lf 16577781959)) (node (lf 141304224719069) (lf 8707908129171172032550) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 8781623057767711047736) (lf 1106053)) (node (lf 12953428137) (lf 139649252048936) (lf 12953428137) (lf 12953428137)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 91264834125832) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 3391773) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 138551887888456) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 137998641561612) (lf 1761367) (lf 1761367)) (node (lf 140203907735787) (lf 1062939679260966924) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10551960982613777399822) (lf 3244363) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 9297978755151535980574) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1130537657895387172) (lf 1810643) (lf 1810643)) (node (lf 134706483601589) (lf 1108016358136594446) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31338833158153) (lf 3424633) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 131952938975276) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1130534364192292972) (lf 1925351) (lf 1925351)) (node (lf 13872496543863466164312) (lf 8781541981979301953572) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630683653) (lf 141303956250817) (lf 140750642348100) (lf 4630683653)) (node (lf 12148170899) (lf 105564793733166) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 9298122893429356281928) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960523) (lf 140749836845064) (lf 7449960523) (lf 7449960523))) (node (node (lf 10182981059645553156100) (lf 3162407) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135801968418967) (lf 2080894) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 137999715434510) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856913489) (lf 140751984590860) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29140078338053) (lf 3359067) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094074909) (lf 7379517376979811090472) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 1130512370469748792) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040562678857908) (lf 1153022669609173012) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1400875) (lf 3506559) (lf 1400875) (lf 1400875)) (node (lf 1026932878649892996) (lf 131953073193006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443580645) (lf 91262015340552) (lf 16443580645) (lf 16443580645)) (node (lf 141303956283609) (lf 8781695104366632828964) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 4764917767) (lf 3326211) (lf 9076861042636729712710) (lf 4764917767)) (node (lf 33538661720085) (lf 116560312827956) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 139652204838996) (lf 5839167571) (lf 5839167571)) (node (lf 68726792233005) (lf 130849266335752) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836371463) (lf 3424567) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953542185) (lf 138555109113976) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332425) (lf 1130531059751780372) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153054011731837160) (lf 1044925280483049486) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1026919682631073957) (lf 3342691) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4362592303) (lf 7896125290236420390952) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 1130537660042870852) (lf 1826911) (lf 1826911)) (node (lf 140204444672243) (lf 8781478923887937257494) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 59926403915789) (lf 136349911810076) (lf 59926403915789) (lf 59926403915789)) (node (lf 126458200121478) (lf 9150539922645040398388) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449927719) (lf 134148203331592) (lf 7449927719) (lf 7449927719)) (node (lf 1024123) (lf 891803991053746214) (lf 1024123) (lf 1024123)))) (node (node (node (lf 42333143932939) (lf 3244301) (lf 1153049062452035672) (lf 42333143932939)) (node (lf 134702591025317) (lf 109964048269376) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 137999715434504) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127393965) (lf 140753863868424) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386419851398) (lf 3522881) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 864792845495992488) (lf 7822338307344378200092) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 136904298930377) (lf 1130537656955863062) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727597867093) (lf 108857020432398) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100617059360903) (lf 3375473) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325151) (lf 9150666016837537234984) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 138005084799056) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957968363702) (lf 1153012775078117412) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11142328850567594852390) (lf 138549069316126) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933166948361) (lf 8855392018564662329398) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 1098960780235292680) (lf 1908841) (lf 1908841)) (node (lf 9445872513900345131196) (lf 9076861025044543668262) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 1153049060304551992) (lf 1204359)) (node (lf 16174817453) (lf 105564659515436) (lf 16174817453) (lf 16174817453)) (node (lf 13758980235) (lf 9298077857433082495048) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 1071947978161569800) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10134659219) (lf 3522845) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 117661435084876) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 138001057775628) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203907735727) (lf 91264834125836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302685) (lf 3178833) (lf 1302685) (lf 1302685)) (node (lf 1466523) (lf 9371909846634584522782) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 1130511269750145062) (lf 1827027) (lf 1827027)) (node (lf 136905641205973) (lf 7231862348601457147924) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10920940896786378440740) (lf 3219847) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 11953940561512800755716) (lf 8855446056262632734764) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876069) (lf 1108015258960576620) (lf 1876069) (lf 1876069)) (node (lf 13872496542763149099064) (lf 1044925280483409956) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13221666949) (lf 9482770506746634698944) (lf 9076861041537218084932) (lf 13221666949)) (node (lf 16308920467) (lf 116559910174766) (lf 16308920467) (lf 16308920467)) (node (lf 129757137707210) (lf 9372062992111659581512) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040943787) (lf 1044942872669356040) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626117) (lf 3309863) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 138552693194836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 138001997414414) (lf 135804116066455) (lf 135804116066455)) (node (lf 1657386792662138960) (lf 738671705165299726) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10773348923201055662084) (lf 3318163) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8389107741) (lf 7379562412976084877352) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1130533261190987832) (lf 8389369933) (lf 8389369933)) (node (lf 66528440377399) (lf 8781623037976501747732) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 3154468875) (lf 94568469331996) (lf 3154468875) (lf 3154468875)) (node (lf 1468229559387750471) (lf 7379562419573154644020) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15906676933) (lf 129749619933192) (lf 15906676933) (lf 15906676933)) (node (lf 136905641107641) (lf 1153052357497307172) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 1108004263508508752) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 138550545711156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 136355548954736) (lf 16309215443) (lf 16309215443)) (node (lf 132507057873101) (lf 1044953867785797640) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10256777044238822162438) (lf 3309881) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11511056563710617616424) (lf 92369446043676) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 12691900403601495457864) (lf 1130538756333289492) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 111830139851395719213236274) (lf 882796790993436686) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1368103) (lf 3228009) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 9371864816135868874792) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1130522267014070342) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672215) (lf 1098960780235767830) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11611234469) (lf 94568603549726) (lf 11611234469) (lf 11611234469)) (node (lf 57729259987013) (lf 9298239976024551850036) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118569510) (lf 828743699054886920) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 2089211) (lf 972868784883367974) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9887652997285959254020) (lf 3211535) (lf 1153055659521900632) (lf 9887652997285959254020)) (node (lf 134702322458773) (lf 117660629778496) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 138001863180296) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298240007368015970476) (lf 5368823820) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1302683) (lf 3227973) (lf 1302683) (lf 1302683)) (node (lf 1116998273120780456) (lf 117658213859356) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1117015867454570696) (lf 1130494776941264932) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727329300533) (lf 1107994367903711246) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 819750800968704134) (lf 3359091) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1441187619047702584) (lf 7379562415175108132908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321433) (lf 1130531064315183192) (lf 15101321433) (lf 15101321433)) (node (lf 9372058511608756486326) (lf 7969822192339821985828) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12819226791) (lf 98967321215016) (lf 12819226791) (lf 12819226791)) (node (lf 57729796874249) (lf 8855446061760190873654) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731139051561) (lf 882795691481792520) (lf 57731139051561) (lf 57731139051561)) (node (lf 2089087) (lf 1153029269094957112) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 872488965) (lf 141304358904033) (lf 1153052358839484472) (lf 872488965)) (node (lf 1974441) (lf 116559775957036) (lf 1974441) (lf 1974441)) (node (lf 59928551710733) (lf 136352864600136) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579048063176) (lf 882806686598234120) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161207443) (lf 3473695) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 138552156323916) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 118757658394636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372026984762366017710) (lf 972885277557686284) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1843359) (lf 3391829) (lf 1843359) (lf 1843359)) (node (lf 2056347) (lf 8264916056523206393896) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1044926383417786406) (lf 1728715) (lf 1728715)) (node (lf 139104664461493) (lf 8781388850795878055956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416524455) (lf 3441021) (lf 12416524455) (lf 12416524455)) (node (lf 125907840344261) (lf 100067235512366) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 1130538762373087342) (lf 7047258149) (lf 7047258149)) (node (lf 136905775554745) (lf 1107975676206120996) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1044943972181082182) (lf 1006706695)) (node (lf 64325255864371) (lf 136351119769646) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843418185) (lf 8855392030659290234956) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722712141) (lf 972886377069330440) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 810733704834072708) (lf 3391789) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 138552827412566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 17181925390) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175194349) (lf 82468740972558) (lf 16175194349) (lf 16175194349))) (node (node (lf 125905692598437) (lf 3473761) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058205) (lf 109962437656616) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 140749837656120) (lf 15101305037) (lf 15101305037)) (node (lf 69826975260759) (lf 9076870022348193775636) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15772000427) (lf 105563585773596) (lf 15772000427) (lf 15772000427)) (node (lf 1468229559387742214) (lf 7896107282434980642868) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15369543845) (lf 91262015356936) (lf 15369543845) (lf 15369543845)) (node (lf 136904835801273) (lf 7305739406784581795878) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 9740205152082650513412) (lf 3178761) (lf 1099005860212703312) (lf 9740205152082650513412)) (node (lf 134702591025331) (lf 112162400469046) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 9298240000213807661152) (lf 1744981) (lf 1744981)) (node (lf 139104396091621) (lf 1062977062656868360) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100615985488007) (lf 3506491) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719541) (lf 9297933718055750565916) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 1130504671606538262) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880243) (lf 1071947978161569806) (lf 16577880243) (lf 16577880243))) (node (node (lf 10847144907794660253702) (lf 3359083) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8523341855) (lf 138549740404776) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 1130534361642156102) (lf 17114603743) (lf 17114603743)) (node (lf 136905775308983) (lf 6789149506826970382372) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15906349229) (lf 109961766567966) (lf 15906349229) (lf 15906349229)) (node (lf 44535120453641) (lf 9150485880549023481910) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1071938082556772360) (lf 15638257831) (lf 15638257831)) (node (lf 14020088513050675347516) (lf 140748629082150) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9887797121271134789636) (lf 3277077) (lf 1153052362060709992) (lf 9887797121271134789636)) (node (lf 9002839869819446395028) (lf 138551351017536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206549) (lf 127553751547912) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826572574827) (lf 891794094777597964) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 33537050976269) (lf 3162439) (lf 33537050976269) (lf 33537050976269)) (node (lf 516139) (lf 139648446742556) (lf 516139) (lf 516139)) (node (lf 1007709) (lf 1130512369127571492) (lf 1007709) (lf 1007709)) (node (lf 112434676557187077582258228) (lf 135247849717774) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1035927981531652230) (lf 3309941) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 175926223011896) (lf 109962706092076) (lf 175926223011896) (lf 175926223011896)) (node (lf 843877) (lf 1130538760896692312) (lf 843877) (lf 843877)) (node (lf 66528440393785) (lf 1153022670682914852) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12953444525) (lf 112161460944936) (lf 12953444525) (lf 12953444525)) (node (lf 128107668906183) (lf 109964048269376) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 1044925280483049480) (lf 66527500509225) (lf 66527500509225)) (node (lf 14093884496544365527102) (lf 9002902921859335503928) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 90119) (lf 9445881521099734106302) (lf 1062950674377605176) (lf 90119)) (node (lf 16174669993) (lf 131952670539816) (lf 16174669993) (lf 16174669993)) (node (lf 1044953874296258756) (lf 131954281152576) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751488355205487591464) (lf 828753594659684360) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1215997189164187654) (lf 3293463) (lf 1153056760375722092) (lf 1215997189164187654)) (node (lf 31339772698647) (lf 117661166649416) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 138005219033096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438324271) (lf 90165322481676) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 990895282651873428) (lf 3342663) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 92369580261406) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 1130531060825522212) (lf 778267) (lf 778267)) (node (lf 136905641320629) (lf 1108013059601661966) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 31338833174537) (lf 3309943) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559289) (lf 8265060173910305767468) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 1130537662458789992) (lf 1892581) (lf 1892581)) (node (lf 66528306077753) (lf 891802891542118436) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483134469) (lf 141304224686305) (lf 1153030369411907652) (lf 2483134469)) (node (lf 3557187603) (lf 138550008840236) (lf 3557187603) (lf 3557187603)) (node (lf 59928551661581) (lf 9371900862525073948744) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052578913616040) (lf 1062950674377408520) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 29139004465157) (lf 3260709) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 1966192) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 138005084798988) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974385) (lf 118753162035212) (lf 1974385) (lf 1974385))) (node (node (lf 1351717) (lf 3211609) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 7527082322370501181480) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 1130538757541249062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040563618382004) (lf 7305739396888977145876) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 128105521160357) (lf 3383707) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840311429) (lf 9371846805035894243374) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 939622408) (lf 7852564517) (lf 7852564517)) (node (lf 136905775456441) (lf 9076770951952484466724) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 8781695123058330501190) (lf 2617368583)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513271052884082760) (lf 9372062994310682837068) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129722466349) (lf 140750776483848) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237015) (lf 3391797) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 136355548954736) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 1130512368053829652) (lf 66526426882133) (lf 66526426882133)) (node (lf 16175177961) (lf 882795691481792526) (lf 16175177961) (lf 16175177961))) (node (node (lf 125906229502117) (lf 3195235) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 9298059825442386935848) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353229) (lf 1130531062973005892) (lf 16980353229) (lf 16980353229)) (node (lf 113039213253971786519593046) (lf 7305658333195195957270) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1417261) (lf 117658213859356) (lf 1417261) (lf 1417261)) (node (lf 117661167575174) (lf 9371846808334429126708) (lf 117661167575174) (lf 117661167575174)) (node (lf 7047274535) (lf 118753161494536) (lf 7047274535) (lf 7047274535)) (node (lf 9445854497302006923448) (lf 1153022670817132582) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 5033287691) (lf 3326217) (lf 1108019656671526992) (lf 5033287691)) (node (lf 103916265447573) (lf 136351656640566) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 137998641561608) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590605) (lf 140753326931976) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963857191810515078) (lf 3440961) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136902151184565) (lf 9298023790048298139676) (lf 136902151184565) (lf 136902151184565)) (node (lf 123709622493385) (lf 1130531059885998102) (lf 123709622493385) (lf 123709622493385)) (node (lf 66528306159669) (lf 891820483057057806) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 100616656707719) (lf 3285391) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325175) (lf 8855401018067335692328) (lf 17114325175) (lf 17114325175)) (node (lf 53332555800657) (lf 138004279394384) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310192311) (lf 8560036937906308562980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34637770711055) (lf 123155906297886) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874309) (lf 131953610063926) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 828744798566531080) (lf 16577781927) (lf 16577781927)) (node (lf 141304224719037) (lf 8781695105466144456742) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1138821) (lf 141304359002361) (lf 1153040264211398712) (lf 1138821)) (node (lf 1417385) (lf 95669054717996) (lf 1417385) (lf 1417385)) (node (lf 7181279307) (lf 112163608428616) (lf 7181279307) (lf 7181279307)) (node (lf 136904835915977) (lf 972868784883023880) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422724115) (lf 3440925) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 139651399532616) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254355) (lf 90170355646476) (lf 65426915254355) (lf 65426915254355)) (node (lf 132507192090799) (lf 1071946878649925644) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12819095703) (lf 3293515) (lf 12819095703) (lf 12819095703)) (node (lf 1564827) (lf 9150539910550412492830) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 1130538757407031332) (lf 1810635) (lf 1810635)) (node (lf 139104933028069) (lf 675621313334919188) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 57728185999397) (lf 3449251) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734143692805) (lf 138550008840236) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990887) (lf 1130537662727225452) (lf 1990887) (lf 1990887)) (node (lf 13872496543863466164280) (lf 9002902910864219226148) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4630814725) (lf 9482770506747171700960) (lf 8560262135479863541828) (lf 4630814725)) (node (lf 16308936883) (lf 109962840309806) (lf 16308936883) (lf 16308936883)) (node (lf 1062970472097464516) (lf 9150666034429723279432) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 109412288176133265261412394) (lf 891820483057057800) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 99516339626131) (lf 3211559) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 117661971955796) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 137999849668622) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129722695761) (lf 1071984262045827084) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 55528894341157) (lf 3391835) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107765) (lf 7896026211044618059816) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 138001057972280) (lf 6510321693) (lf 6510321693)) (node (lf 2023543) (lf 972858889278717972) (lf 2023543) (lf 2023543))) (node (node (lf 3154485291) (lf 3539327) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276696404100) (lf 7379517383576880857140) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638241477) (lf 108856348868616) (lf 15638241477) (lf 15638241477)) (node (lf 141303956283577) (lf 1153049058962374692) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 1153052359779008582) (lf 4765048839)) (node (lf 64324987297813) (lf 117659824472116) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 131955757547606) (lf 14430150867) (lf 14430150867)) (node (lf 110016382146554406048989228) (lf 134148203872264) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47832447049751) (lf 3178809) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023605) (lf 139654620758136) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769429) (lf 1130533258775068692) (lf 66526963769429) (lf 66526963769429)) (node (lf 1990771) (lf 1071946878649925646) (lf 1990771) (lf 1990771))) (node (node (lf 1026915284316102788) (lf 3424615) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4362592287) (lf 8855355982071061905448) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 1130538759554515012) (lf 6510338135) (lf 6510338135)) (node (lf 136905775538391) (lf 1153022669743390742) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11068316684945203691532) (lf 138548935098396) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1646665) (lf 9298113875234985246772) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 17179983880) (lf 7986798663) (lf 7986798663)) (node (lf 1040507) (lf 8560181054193896308774) (lf 1040507) (lf 1040507)))) (node (node (node (lf 24740957888517) (lf 3293453) (lf 9076861052532334362712) (lf 24740957888517)) (node (lf 134702591025301) (lf 112163071557696) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 91269867290632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007368016167116) (lf 90162369511436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 237595) (lf 3547567) (lf 237595) (lf 237595)) (node (lf 9150449853405433594024) (lf 8265060165114212745244) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 1008925627905638600) (lf 1130538756467507222) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727597867061) (lf 972886377069330446) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 127005875364007) (lf 3408241) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588483047582) (lf 9372080988917983051816) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457348688) (lf 138005219033168) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968232630) (lf 7231952429390097743908) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11142328850567594852366) (lf 139648580960286) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729259970569) (lf 9150548930943806783542) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 140747554865160) (lf 66528037642343) (lf 66528037642343)) (node (lf 9445872513900345000124) (lf 9076870032243798425638) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204363) (lf 141304358969585) (lf 9076861034940148318264) (lf 1204363)) (node (lf 1974445) (lf 109962706092076) (lf 1974445) (lf 1974445)) (node (lf 1679437) (lf 9371864833728054919240) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 1098969576328445960) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013707411) (lf 3359007) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 123158993305676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 138001863180300) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773485231) (lf 1044926379994693644) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12953313437) (lf 3211601) (lf 12953313437) (lf 12953313437)) (node (lf 2056371) (lf 7379472340983537303592) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 1130512369261789222) (lf 1827019) (lf 1827019)) (node (lf 136905641205941) (lf 7305649324896429572116) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10920940896786378424328) (lf 3375485) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 11953940565910847266820) (lf 9298167914032467279916) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315726437) (lf 1130538762238869612) (lf 7315726437) (lf 7315726437)) (node (lf 141303956300021) (lf 1062939679261327396) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 13221798021) (lf 9482770504547611443392) (lf 1153051260133146692) (lf 13221798021)) (node (lf 1089971177462849682) (lf 117659421818926) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1062970472097464516) (lf 9372081006510169096264) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234301610) (lf 1098986069003108360) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670533) (lf 3326247) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 139652204838996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 16844980238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792527921232) (lf 747678904554258446) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10773348927599102173188) (lf 3375457) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953559221) (lf 105564391079976) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 1130534360702631992) (lf 6241755165) (lf 6241755165)) (node (lf 69827109511255) (lf 1153040261795479572) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7181033515) (lf 95667980976156) (lf 7181033515) (lf 7181033515)) (node (lf 1468220762355195910) (lf 8855301945472603127860) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15906676901) (lf 17179967496) (lf 15906676901) (lf 15906676901)) (node (lf 141303956185305) (lf 9076897052742051069988) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 108862792450183) (lf 3482023) (lf 140751984590928) (lf 108862792450183)) (node (lf 93091568025198314593222676) (lf 139650057355316) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 138554572243056) (lf 14430134419) (lf 14430134419)) (node (lf 139104127639757) (lf 1071975465952673800) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985488019) (lf 3359035) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511308765289750364200) (lf 8855193845887406506012) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12691900407449987498056) (lf 140754333892628) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577896691) (lf 891803990382395406) (lf 16577896691) (lf 16577896691))) (node (node (lf 30239724216359) (lf 3260777) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341879) (lf 117659019165736) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1044943975603830854) (lf 6376054815) (lf 6376054815)) (node (lf 140204444672183) (lf 140747555340310) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15906218155) (lf 95668115193886) (lf 15906218155) (lf 15906218155)) (node (lf 40136939708425) (lf 9372026952319524274228) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 882786895388639240) (lf 16040927463) (lf 16040927463)) (node (lf 2056435) (lf 1044926379995037734) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9887797112474035109892) (lf 3244303) (lf 1153056759033544792) (lf 9887797112474035109892)) (node (lf 6936804533563976614036) (lf 123158187999296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 138001997414408) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298226494919463764140) (lf 127550328258572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269907) (lf 3260741) (lf 1269907) (lf 1269907)) (node (lf 1116998273120764072) (lf 131951865233436) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1117015867454554312) (lf 1130504672546062372) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 68727329169461) (lf 140750776483854) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1035927981531660455) (lf 3178869) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1441187619047702584) (lf 8855301941074556616748) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821471) (lf 1130533263338471512) (lf 17248821471) (lf 17248821471)) (node (lf 2039929) (lf 8560118002699601379364) (lf 2039929) (lf 2039929))) (node (node (lf 16040452263) (lf 100066832859176) (lf 16040452263) (lf 16040452263)) (node (lf 57730333745161) (lf 9150666024534118629430) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 891802890870751240) (lf 66528037642313) (lf 66528037642313)) (node (lf 14093884496544902529118) (lf 7969885253729721565240) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1409359877) (lf 141304358904001) (lf 1153055657374416952) (lf 1409359877)) (node (lf 1974465) (lf 117659287601196) (lf 1974465) (lf 1974465)) (node (lf 59928820162629) (lf 138551887888456) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063144) (lf 891813885987192840) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7748434236364146507923) (lf 3490079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 139651667968076) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 138003205521420) (lf 119311441748167) (lf 119311441748167)) (node (lf 1080995317913796782) (lf 108857020432396) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1581213) (lf 3424597) (lf 1581213) (lf 1581213)) (node (lf 9224227824150015983770) (lf 8855211866882985787432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1130531060959739942) (lf 2056403) (lf 2056403)) (node (lf 139104664330421) (lf 9002749779680795328532) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15637749927) (lf 3473789) (lf 15637749927) (lf 15637749927)) (node (lf 112713432342661) (lf 7896026214343152943150) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 140754334629998) (lf 7852630117) (lf 7852630117)) (node (lf 141303956300009) (lf 140748494864420) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1543577607) (lf 3195139) (lf 140750776565830) (lf 1543577607)) (node (lf 29140480991253) (lf 138550143057966) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 9150539935839179931724) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792478765) (lf 1044943972181000200) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 954848892909928580) (lf 3457325) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 139652339056726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1130485979774369812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419363561) (lf 1044917583901540366) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99517145063557) (lf 3490145) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091061) (lf 7822320299542938452008) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 140754334187576) (lf 16980386013) (lf 16980386013)) (node (lf 69826975260727) (lf 738672807629848598) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11745452171) (lf 109961632350236) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 8265042163909842763828) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 101158827966472) (lf 1892455) (lf 1892455)) (node (lf 9445854497302812360920) (lf 828753596270444582) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 9740205152082650513412) (lf 3211529) (lf 1108013059601662032) (lf 9740205152082650513412)) (node (lf 99517816152213) (lf 1490998) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 138004682096667) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057823949) (lf 1071984262045827080) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118208171532423) (lf 3522875) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974313) (lf 7379562406379015110684) (lf 101717107974313) (lf 101717107974313)) (node (lf 136903762043093) (lf 1130511268676403222) (lf 136903762043093) (lf 136903762043093)) (node (lf 16309182643) (lf 1098969576328445966) (lf 16309182643) (lf 16309182643))) (node (node (lf 10847144912192706764806) (lf 3195245) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953575607) (lf 139649252048936) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 1130537660177088582) (lf 17114587351) (lf 17114587351)) (node (lf 140204310421719) (lf 7231871364596804927524) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1062952877763674276) (lf 112160789856286) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57730333745223) (lf 9298059833138968330294) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 1098959680723648520) (lf 16577847527) (lf 16577847527)) (node (lf 14020088513050675216444) (lf 8560262118987189125158) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 25840603750411) (lf 3326229) (lf 9076870070726705397868) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 139650862661696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 138004279394312) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856929839) (lf 747687700647411724) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10478020865789331144716) (lf 3211591) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 417835) (lf 7896161312436369653788) (lf 417835) (lf 417835)) (node (lf 761883) (lf 90170356006948) (lf 761883) (lf 761883)) (node (lf 112434528969722038816768052) (lf 17180524558) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1384489) (lf 3342709) (lf 1384489) (lf 1384489)) (node (lf 12953559225) (lf 8855337969871575646252) (lf 12953559225) (lf 12953559225)) (node (lf 942181) (lf 140751985139800) (lf 942181) (lf 942181)) (node (lf 66528440295513) (lf 882795692287361060) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1433773) (lf 1376296) (lf 1433773) (lf 1433773)) (node (lf 128107668906181) (lf 8855337980866691924032) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820872) (lf 1062939679260966920) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 115457101795695841518534718) (lf 9076689898154307928120) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p37985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15487c5219889e12ea90bc6d70b72164a90ac469072d484e01f80d5000a017a908c29523d1483e470895b0c0148361e783f90c0a166c7bf520b8f161e147b9826f1f354826010801d1d0d481e24a8a86a40b173c24d83baa4074754021920192b2017c15ec93510c90aee15d830b057947fe2d687b10c4547f62d687b30c4547ee0228065001547e6144818902be464430351f7810622c645891f5930621da8f9c4a7079547c6008800d01c9039e00680e6a3df061c8f6c15d23d7465c02f51e98b8e012c0af51e78dae1e743b851e5811a0a1c0af80d523c722cc140c967110909f6140830504f9478607887cf0aa20d743fd908f0215436e02a90daa3bf12941e240ed8a22142c1b3880881d303b400a80e8a3bb1d5c89a472d859a1cb28edc34f0aa64572396ca5305a62912393c095017919e6396858b0e4d19d633c85890ce9476629e8438a3af267c45fc973117d47562e28604a3a71e5c7cf51d1835e07ba8e7c5bd02a547362398526a3971b5c39251c98dae471e2dc8724a38b0d8c15a51c3812a039a8e0c8e112b546fe2da90cca37b264c47e83b8a377009c0e68134a373025406151b78faa1f4c41947738dae1ca23b7c76f0b1e1dca8dac5e702f9237e18088ef11bd46ce4d588cd931e23328d8c5df10021db28d7c76d0ed60acc25c445188a21b828d6c8ff12f326544bc51ab837600628d4d18900c14636021918ca34f0a240af51a58ba60ee28d1c04f07754686453897b92ce25ea8cfc22b063d467601a80bea337178c2c95199a33238fc0278e10a33301040218fcea32f426442e44a1813a128422d519580ba228e4519193932a217a8c8d09912a1246e49a891aa31f45d448a518d8772462e02e918991fa264c42e518787ea0f6c63b51859a72091c669491f931e247a36dc5930fae1b6c2935183915a23f40af873b07754606013859d027145fe01a83aea2fb175c30f517b8602238c4d388d6a2f3434c09c499989ce20e24c6c34d06e9214e4cc8853127215b242ac855131945de4509175932623f28b9c28916591f763e687dca2e31f3419787dca2df166c1f38394a2db21b4452516b83ae0c7a8b4c2470b3a00ac09b51678b360fac302516585ae22b44c988cea2c71c7c3f75161812a02fa8afc56306da202a8aed1530ad9456e2a0839b086145663ea855f0ece202288fc34d223d1c2638d87090b25455e199864d0fc145562b7915386f2454649f894111d525be29a864312dd248e1b0880a893b1274491889aa29f03bc2b6846b02011fc62a387f0a29b1f4c3f787f10dae16cc2c940c181820044062514b806a0eaa8a4c85f1083002c420883ea283014c8a051478faa1d3440485150dc145162b787fd2287224c49b5141896a17941e6513f86d6203289ec5af075144ee15181a102f544e62ce8134a26f0674151817aa26b0d9c40351338f5e20da898c4a5079544be2ee817aa25b17740cf8178a2571d2c2bf8604a25316b430f512784660c7a892c54108693fa638c87c49fc33f847ef87831fd13f863c587811fc1448e11582b6a24300d4061511f86520de288ec035223711fc0614929a20e2342423c8471252135287ec0f321f9446604a80ea901b1f5440648d392ce234a88bc037003144562278526a2270fec45551118b6a10b41d848c980120004464510f932a21ea425c84b12f944368838952a21716f401b83aca21324d447c48c98156232426a5107932a228a882c48d09a9440e11c82f09157176c1e4484f909e22aa07cc19f02f501a607c8068a20307d40f8831ea1ff259c49450fd8a4e0c2408350f184c216ec36c872a912f43c444b50fb8faa05f42f185e7101943e62f483c8a1ef179c0bd50f581360392879c09501c943c64d38936a1df02dc0588018a1db164439250eb8a82120a874d0d50add439e2f483cca1cb17a40be50e3889e1222436c98310d921f64b3887c92c3260c4b050e18a7a10c2464c8c910f5437e3e987f0a1bb265447950db8bd205ea86cc961130623d286bc88d127122f64cd88bca1ab425449c492592822492491c8551245434e47c89351151249e47988c9932a249a447c8c9131e223a403c7d5100d4346479899512a5433e377832f0fbd4336318867092db25b435950cb9192263c4ce46278b0e1db2312c6250b0e189a864c58f0b221a6a863c5870b121a6a4d2c37b134125c62ef876c92db26944d3896c90af215c4b850ab866242aa862c893132d42f619690bca1871bbc52350c1857e0c4c0fc50bf8fa60d0c33687f2a13f1f3484f50bd8f9a14e437787dea1430d2c85050bb91ca22364cd888ca173428c1ba4b8186520c945c048c79336231a85bc4c7089a11c285ac44d093942ce0a281dea16302843718484a15f014c1e450ad8c8a074a855c5390c8a1f82854c22b214f06e419d831ea14b03bc29c8100a147425447250a1844a0a6284fc5390fbd42762dc83aea137228484cc99311591a8e1be82f88d431a842c686a2928b26bc476c37510b7216c476483d907a25142c248c592e62312460c9a71181425e227848492df1acc3f0896f212b266c4cc509391c642464d38896a11f26b444fc941113d224e4d389a490b30de41bec9a5134e238a1bdc85911250be61be82f906f54236077852f064e0402845c0f10aa60d3c0854573882610ba2b8c57309f215c261dc43f1875) (ReplayFast.packedGroup 6 0x10c24a922507754a7e947861ea53749ac9408f6300864a4e02d886711c2241c8d2528f8d963e7a940c0430bba44ec0bd8f3f05060a947ce92050936489647e89031326259c42e8885220b016c00280d48e833e1c021817f030e3d8c2ee817924a607847cc8ecb0b960ee4480898310ee021c0328e8681f33e543a0929301f244148bfd27b1ee5441607c8777246a3e4c2d5806310be219c432899511c224d4479892b116a4a047b18041220a3e6c3cc87731f3944162ed910507f63dfc0119224a20b0f2c882845d22fd4a0691a8f9301f2018c42f899511e6176c2d59289033e18841fd8f7f00463e7c1cb84670f563e6a07cc0f924e33dcc0d0c6c70bb616ac94740f983423e740318865126a22d407c8f63234f01043b9c5d1234d03e691a8f9300c606847ce87830bb603e43b9406380c20004031477390be21944ca893511e6235416b82392512176c2d5861d07f63dfc0119227072e3e6c22e8f9f0fc619e20d0d2351f26176c0d08f630082018442f8865132a24d447988b511aa1dcc7b9928724e11dce940929b0082176c2d582d702be08e42e687731f323dfc35c87e587f618720d0c5db0fca3dcc0d0929d854a05ea3f2d2351f261f94000803f00c63cfc42f84b50566265447992768fcb48d47c985db0b56018442f8867132a2384479892b25361f9493b848d09aa4a2422e861d07f63dfc01192271f364a2c7cf47e59f260184432893511aa217c4ca88f305060b5c11c87e50ee63dfa94dc5db0b561e247cf8f9b0d8a4a2c30e845d07f63dfc94bc023072d4a4e94992971ec54a66318869ea52f3e1c90485d323194a5635c85d70d3d4a4e7ca92931f0e010c93a8f9300c2219c470890724ae4a0a949cf950e8217742d59291833e4a32947c1a90c3d4a36944861e81f30a0c07c528b8dae1f8c39152898d8a3e7a92cc77105663cfa3a0cf9524b21d02943c023072e489c23487731f3609bc78c52858ba24a0e9278f9ca5030a0c143927724ff12d479f527d82be056c2e681e11f321afc40086a0a4f71ee47cf5259a4b23e5a8bfc46708d63dfc8bf8f18a4f3070418f52778bb60f2c3b883fb0dae3dfc92e8f9aa4b3176c92c92719efe0fec1e45259804649640319193a32623ca92ec023244d49660119255872a109c74347e587f62a2a3b9c023072e489c22e8f9b0b5a1dca23ec47d0fca1c8a91ac5db07fa0f223a0cf971f2a3e1c021925524d60174433886511c224d448388b524ba0a0c9368f630e823dcc15282a31f3a481479f47419f2a010c935805d10ca24d445a925d050649b47b185dd0e821ddc43388e1120e496479f92051f3a48d42e58f991f3e200435f86a102c6431c30f523580863e54935805d10ce238448387410eee217c4ca88f30776123491a84f109ea11741ff9270a4d300d49345259808649ac02e8865126a22d492e828324da3d8c3a0877724b23e743be8f9b1f3e16b4937c5dd033e1b2c30f526d8ba6057a92ec7410eee010c935805d10ce2384483926f1e7e48147ce926d24b949be42f8995128e21744c9926ea4bb49747b1526fa4de3e742e7918324da3d8a937c7770bb249642548f630ede1dc42e986cf0b0a18ac90d8f988e831d047b1926f24eb1edc7cf527388ba11dc938c3971efd49be0cf8a08a4db177407c52598bba49623a0c04324d601744328935116a219c47089070ba649b47ce920502be3cfc1418740a4d7006c011801f24d51d067ce85d31a02217c4338865132a238449a8947120e22d41dd815f02ba12343a081e101d21614314862b1f32175c34f86a50d7e0db42b18808a4db174c02187a500c2219492e8935050622d40af526b9e323dfc23b85af24d30ffc1d75267850e49860af9261115949762ec85d310be219c432925d132a238449a86c1128e241c45a8f9924c618ac3678584a4cb1ddc02187830f1201847cf8f9d1f36219c43285d90b5a1b5c4708935120e22d49318f6324ca0acc79f84950776172c7cc86bf1002187c0b186a0a4cb1dc48d8848d1f32172c1dd52638ba6057c1dd8283091a1dc292ec5d310be219c432899511c224d44a38907116a0eec0ae848d03c249743b851a99f0e3e4c0218f9d2352495a930c99310ba018292fc9052476057292acf8724aa3d8c2e98f930086018442f886710ca26544708935107e241c45a83bb02be123424a82831e7e3e1c0218e8724123b2c032800b011603aa92ec5910d9e1a7c2c2862b1f31496e24a84bd140549567c380431f26018443388e1120e495c7ce85dd24aa3cfc92cc2b301f1495e2e78493077549567c380431f26018443388e1120e12541dd85cb1f32494e0fb912ca4a307dc0bc524f8f3e3e7a926c23905ad034604680d0a49715e427a520fa41e22da924c2870f0e092c8b291e8a48f0034922c5b9248711d41d75241835627ea919c18b0b8e1ddc02f8f9f10ce2194470893512b622d430186a70d5248cc7cc523f801a005423c826f018548f61c182f4a47724d445a52398f763e7a91bc517085d48d62bc8f9ea467057c908815d05063e740f085df100246c42c8869ca463165c302522f8bbe1dd42c886a4a45b1814915d17512a148a63f186710b221c8a913c5a5244b119c1cb522390ce4886470921f920e0ee290ec24b0155486e4008f9e897f170c0c9874b05ae1b3c11c8728897b12f428a84bea1f3)) (q (ReplayFast.packedGroup 6 0x34c935805b10be219c4ca88e111e621ac48383b71f32220405f80fb1d0e019403a8077038e105c8ff83ff1efe109c7cb85ab0c621ae433951ff824213da440d27124e5034e935803b01a6016a1dbc5cb0771034e2ee803b10be219c42e899511c2264c479883f120e22049028f9d01a60ffc7bf8165091a4b0422e83970afa0ee20b2c86711c2241c1db40d39e32023476585dd00764ab400591ff0dae059c0b28771145e123403f80d2a58f164434f52c19e324b047cd92c58b4a4b0e2368396a58316b436b87290e461dc4115833f04ed4afe0c3805f232e4af2912c28b24494a8e2d785ad1efe4a8c7cd52bd850e49b2030c0611bf14ade3b986d10e964adc45b448b8eba0aea243c4870a1a122a937c04f24dd4aee04684692573035426a888911c224aa956cf191ee63e6c13e824b148d4aae3ae84bca553021c8fa8900a543162434f529b8f121e0c7cf8f9b1f3a1b2c2d692918bb2187a946c51d0a2e12da944c99311014a1e2be9281850e057a4c3c905130e1d2a938c47708f249c47bf527f854e0bd293bc26704b60c7a937d25722621dca930c289050e49fc7ce523d8c56193a91dc61f0c4a16bc2015235811a03528c1c23904ce09a478c8f9b08da0234055517f83524a9a89ec5db07fa47ca158c5ab0bba0ac289dc295240a49b4898d23b12092666021805e8fcb23cc4ca874190be017a14fc5af0fc903e62ec83fd226101867ca80f900c20a7c3a0928d1f2d1d0614f80610b3e3e6c3d887b31f263dcc0c38f630bba4aa494d8f86853f01840bf8595053e176c95791830c3d0a7e3a08f9d00c20a7c7b181871ee601040bf857d1f0e44ec956858f0bae3e6491e817f030e3dcc89d86c70c4a16541ff8f7f0b4a3e6c7cf8385133144ee7ce80410b2a15f46808f970b3e16847cd8f7f253e163c2eb8f99247a0ffc23a86250e5244f439186cb067e1fc23a0c061053e3d8c0c38f7302fe16542be8d010bb24a0430f86231f2e1b2c360859f0b423e6c7bf86d707fe0fec7c98f872542479c3b6855f12460bd214fc06102fe16542ee817b0c3e188c141829f1f3a1d047b9913b1e7e45fc8c1cf7f0b424a247cb517f87fe0fec7c992251f0d1d069378f9307fa1d0214fc5dd00c205fc0bd9281054a3e5c7b985a10e824abc7bf40618afa01848c18f9d053e3d8c8bf80410512498214fc29f1f2e018491a8f87251217742ca819f0c420fec7cf8f7f0f5649c62d28f9aa4b310ac2935235a3063e7491a8f93034246240315235a4ea01828c1d24f00c123e63a68592853f01842cf92868343010c92b40618afa0a7c8c181a11f3a23e47b1804100c2219449a88b502be0a2493841a18afa0a7c8c192351f2623e47b1804100c2217c4328995126a23cc45a815f0506068493b8f73096a499c79f48f9a306176c92c42b1833e23e2155c2ab05620c7a92cc29f0b2a4a428d4c7e30e4a266416ac23906e20b528c1cf87008615f49118062853f3e5c2d08f7f22263e5c2d08f7f0afa3e1c021829f0bba17647b18f9d235249ac1ff805d10ba264c8c18a8a853f010c7cb85a11efe167c7cd857d053e3e4c031886711c2241c92b8f9d0dae15f4433886511c224d448388b50776498c246849524b23d8a14fc04324d60ffc23a805d10ce238448383bb091a13ca07ccf95053e03e24bec3fb0c410a7e4be829f251b4a348bf52a3807e4aaa912c5cf24494a362d5817f030e3d8c2ee86c70c423b2c01e92751f264a6c7c383fb25463dfa14fc97d0b5605fc14f85db25194ade4708988853f25f49408f9d02fe3e1c02185cf255a16342ee85d71ec63e640c38f73053e48f67c99257120a24d445a923d05060584959c1e91d950a7e0bf81871ee648f4363862507fe3dfc9358f9d0b9e010c2d58d0119fe0a0c95981e106c6058445788b7132a23844798907072a481420b8f3f0ce60a7c0ee916aa5674acc7cf52b5932a251c2c24987926a261a959cd0119fe0e1411082f703ba075c115831f06ce15e441b49998fc6266439152ad8b5605fc94652818b5605fc2ec88f98d8e187a425c84b11f125f6940897d24ea3e4c954cecb007a4a8c8898f7ea547008c02d885f132a23cc91392879f361eac7cf497da502176c7cb817f25463e4c9578f7f00464a1c7ce92a91ec601040c38f73255a4a3c30f85ad1f361dec3688467244e23e449a897d0dfe08e417952ad9f3a17447c98283251e187c2c485ad1f361dec368922711f224d44a588b5130e16140b087490c5607843fa869d1f314aa6951926f1f254a1e0bf92af1efe008c7c992ad1ec601040c38f7325524a1a958c85f00b54ab62ed817f255a05ea957c5db07f616bc311526f9d9600f493752ad9f260acc79f803f24df49bc2d785ad1efe3e6c955c023244e4aa68c9805aa4df49bc7cf52a3a46a4a067c39281254617747b1818722fd4a8e8bf929b808605fc0c38f6302f2494c0f08f991d96172c1dc88fd1202264c4c1885d10ee016c0018086a5033e1c7cb817f0e823dcc9408f632536163c2c385d70bb23e6431592a2a54f4a3c31252a39f3a174c02192a31f26495c47f88fd132a264c4a3885d0b0a016c3688023003e3e6c7bf8f19254b11fc1378728a547010c9359292a53705fc9408f630ba64a6c7c9923d25430a0c02192251e7e0a9c7ce925711fa264c42e805b00463dfc2d7929ea44b) (q (ReplayFast.packedGroup 6 0x5dc36e910106fe0bd2911c0050b8a488a96fc0050eee1e1c7cd8f9f0dae4b76400876aa5b7264c42e8062a5b337e4021921fa43e2384433804325af482402f521f800a171490f52d580a20acc8da52d383ee0edc7cc52d1800a1ddc3c387710dae3e6a926c283249944ae4ad898922554b3600283f721b64a7414192cd1e7e4b3e47088671112484a966c98912b6001414182a51f3a170c3bf912a853f00fc960829f24694b2e2cc878523a944768b386051efe16647cd826f22394b2686d82a51f3a125c50152c1803e017a952c5e525494afe24a83baa56f014c1e552ad800a27ec1f78f7f08ee00d41d7858707894aa602983c6a54f001402a92471ec649247cd52a580aa0f32951c3f907914a7e020803f1ec63cfc94ec2a321b54a6e23c857909e149ce36b85b9254947f62f3929ca38318c4400869aa1cf015487350afa1a247527cac7e30cdd21fe43391c10c0501868e08866800b21fc03083cf1f2a176c8578df9000a3e548fe87a71f3a49cc14a85d100961ecc7cd86d10eee1ef47c984970e9626144b388b302be05fc43f85db00c20f3c1f68f7f0b5e188436086c71f323e5c2cf896aa3fb37e47ca8061079e47f40bf92a6a3fb3e5443f85db00c20f3c8fe90aea4eb465c02c51fda3fa49cc0028f9510fe018414a8f9d24ea3e4c1f68f7f03524aba8fed273008200147ca887f0bb601841e7929b23fa4abc31286231f363dfc2ca85ab07da3e5c7c992731f2a21fc2ed8061079e1b047cc91df0b9a18ac7ce815f0da222dc2c288e1129944f6029913ca5373e540d48004a15f42bc79f527d80a612d41e552759f2a21fc2ed927d00c149ce7ca887f0bb601841e7926ba2fe3d8a4b2c62b0d1616144b28995128d479602591e4a4cb15042424005a4d63d8c7b9887f00c20f3c7ca8df90082061c0029273001a014c79f828724ca3e742e892751f26125c1f6927b23ca3dfc7cd8f190b5e4a3e23f83aea4cb49cc00680051bf23e5443f85db00c20f3c6808cff0f4a3e4c1f68f7f0b5e0ebc1d6854124ca12ac258874f0a4e4a162098592a4cb21fc7ca8061079e4992941c3cf079100169358f631ee637e443f8f9524e6014c79f8287000a16b47cd92831f3a0aec3be8a66a50701847ca85af1efe0fb47c9887f0bb649f61e791de800b3dcc6fc887f24e6014c79f926b1ec60a1c0c380411f2a176c03083cf0c3a1b047cc85cd02be22b4459899312ce217444283c5091a03540028058a4f7061c02085d10efa4ada939c87f00c20f3c4558f94a4d73e5443f85db00c20f3c8bfc055079145162a8914493031334559496b8b9218ac3a592b5130121fe6fc896b10fe00ec0068f8700c20f3c7ca83e107ae3e4c7bf87bd0f4a1ec42d79105075e3dcc7ce8f9b1e3209f426f824b24d2293c7b1849b00a23cfa4b5cdf910fe00ec7c38061079e3e541f083d71f263dfc92391051f363c644b585dd0bb23d8c7ce926922fe3dca934c24b0efa45924b5cf8700c20f5c7bf8f950b5e0f3c4b5861c92bf26544af496ba51e3e5243fcf8700c225ac43f92751f2948762d2846d0dfd45960c3828922ca1dca43fd17f10fd21ce4c98872a2ff3e5403083cf22fd21fe7c3806110fe25ae7c983e11bf121fe6fc8f87243a3d8c2e9804f1ee601841e78f9507ae061c7bf85af220a3b2c4b5861d0bb23e743b988b711c2241c1de848d10fe499e23a84f292d7174c02786a70d821b1c7cc8f9703d218ac0ae868b116e23844b551058b5e441243fcf1910fe3dca91dc8b70dfe23844bf521d9f2a01841e7819f225a082c312510588ee49a246bc9a711ae0c0243fc27d1f36092c3be8a52853f22144b3886281a70a2c23a80d31f3621fc368877d11c226243a540d388ba11dc23a8f191f36023490e40619f2a018401d80d300aa014c7b18f3f1bf20a7c91d87770f7a1e9c3d98f931f3a3e6c14a85d1092e1b443a589851312259c47088631112441291dc29f1bf2014c79f85db24763e4c0d492a3253d48ee1fe917e853f01547b18df900a63cfc01d8f73053e4a1491d52658bb60f12931c6170b2548ee14381870bb6057c45688b31326259c42e888500be484c011848d1efe0fec1e2429f9ec63dcc0c38f3f050e48ec2e885cd1f3a3e64360829f1efe008c02f8865126a22d493e8f9e853f176c14f523b830e499a069cf9500c2034c93d923aa49f11ac26a523b9f2a01846fc80d30076493c0d4923b11fa264c42e8df924ab482402d523b9f263e1c92b83b71f3a3e642ec86c12475493e7c3926b00b649ac42f8867132a23844798907076e3e642eb81a90d82187c2ca85af0b563dfc92a8f96a44b1b5c3b551ffa5520eda8f5c01f02ca016a069cf731f0e37e40698f9323d63d8c0c3926f1f3a493c7b98df901a63e4c7b1818724de3e742ec803b24ca018c504886710ca081410e88e1126a3b2c51e8907116a07a493192c71f3147ae7b98df91f0e034c0288f3f23d63e1c7c98df9244a4a0a8f5cf871bf2034c7c98f73033e4a6c55440d39ee600ec93580d300a23d8c765818723fe1e947ce91eb0ee547fe93585d3030e47bc02f81e103d2219c4328f9911c224d436085d7120e22d41dd877324da12347ce828311031a7c2c8877081a749ac7b9803b1e7e4afc7b180d30eee1e943d88f9d1f36173c24d828b240a1b444c340d39d963cfc01d800d002a) (ReplayFast.packedGroup 6 0x1f8c3924947a566080c153848d0c523e4c6fc819d25990a7e36b8005003e4b0414f808d10be219c141899511c246c4479887b12b63e642e087e91efe251c7cb85970d52180a4a3c5b925161f8c22e91c9047202aa3f4c59b24290aae011805e840737e49528f73256618a47c98df9000a1e2c1538203055612b425a84b31f3a170c90d83819efe0e04255c959126a219496b4381806a00146808cff0c0a48c42ca85991f2e3e6c23f83b122224962155cf73256600143148f930f160a9c6fc85ed1e7e44ac7ce82ab078201547b181ab24c22d143ae8b2c85570a9c00286291f263dcc3c592b31bf23cfc8958f9d0bca12ac25882031a0233fc3a489470afa17042e386091f323d8c35381f702fa1d743b3869d0c6a18cc15585271f3e0e043f48830928f001490d8f951efd1d269218df884073dcc95986291f2637e4002878b054e123478c92c110ce219447089351256256c4c488b5249e135c7cd8565223a12d425980531f3a170c3b989470c0a48c43038f63050615fc7cb86a721b617a40be8749040644fc7cf87e310694476153848d0c523e4c6fc8f73000a3c649608865126a22d49598f3f22564ba414f8f9d1ec60a0c86d8055040a46d2153c6291f2637e400291cd23a649141538f9d0b86479c04a922300a6487c88c8f63050601040af88b711c2256c88e5223a3ce00141538f9d0b8649148e991cd0c523e4c6fc85ed1f0e10240219257092624146158b41126a0b944ac911922ce1814965800d1efe16549478f9aa3cf0a9c7ce9245239a18a47c98df91e32479c7c3921f1ec601049228df90c523e4c1538f9d1e32479c7c38053000a170c8e991cd2582486c4338f7f11c2256c30292310c0e16542cc8f970d4e3e6c1e683c70b1e16347cf87e30f5e19bc1cd8722a43f067494e51e78086495c8c492c0854f49148e68df9054e479c78c91190076014c90f8f86a3cf473492282a723a637e400292231f0e179402991e7226e3e6c7b185990b8e010430280612581488e02192232581491679f91cd249a3d8c8e98df90c523e4c01f924525ad49c685d8372a40f10249035245800a171c433886511c224d44ad88b50c0a48442cc8f9d248a3e6a926c6291f26473400285ed033a4b247c38409092a2d028e9d1cd0c523e4c6fc80050eee1dfc3c28f9d1f363e7c36b91d31ec6171c020924d1e7e0a9c8f391b10bca3e649718f86a49b00143bf8f9d0f0a3e6c8e98f6300821ddc92292c100be3c6401192731efd491600291d31ec6171c433886511c224d448388b523d20a0c8f385e5257e3e1a8e9c5e7054a479a8e6c6291f2637e40028f730f164acc8e98f630b8e01048e6924d1f3a1794922524d9bf201043b988ada5b622b2922c0051f26486c7bf8f9524872564914c93510ca018a90dc0232402459a8e6cdf923a63d8c02080050b8e4acc3148f931ee61e2c78c92c110ca24d445a87731f3a17948e6474983ee18c40be869d05061fd43a4512b892e44aa8e9d0e725654736432893511aa219c470895b000a181491885950b323e5c7cd86d71f3e1e5c3f18771249a1c928d4c47b23993e5601a80050c0a48c42ca85991f2e3e6c36b847f242e0ec432b91d30e4518a66fc8005256618a424684a5094e3e7479f912b1ee646a47ca920d85060a547b1819d21b546a60028df90c52123495984a51f3a129c79f912b1ee6340467f87770ef23e7c7cd91a91ec6484414a88ad1166264c4b3885d110a484a8d4c38500aa17a40ce90db02f20a74880826905ed44ae3c0828b1f2b4b3c4a3c5c3225518a69598df9235218a4020929f033a3d8a314d1a9256637e4002921b1e7e18a47ca89471f3a170c9738053000a446414182a31ec6057c45b88e112b61814906859924e23e6c3da84f29f2b18a46fc80050eee251c7ce87791f3e3e6c94d92e6928f18a4959921b1e7e014c8d48df9054e44649734629a566486c79f8053235237e4002885f10ce2194914899511c224d47b1894711e6256c45a85c702be0a0c88c80eb1e32004400f92df1f3a18a4302920d0b2a16642cd8f9b24863dfa314c0050e6a1de47cf8f9b0c523dfc1fc92448c5300142cd83950b0a180c20b86290d4e18f47cb85b31f294b7e02991191e3200142f2927d23ce0fe47cd8f7f0b324b0a933c7b524cd486e96f91a9000a219449a88b524523d8c2e3921102ba47a47ce82830f52486a914c86711c2256c42f899511e646a49598df9000a340467f80550bd206741e590db02f20fe4152829d03ee44047bf8f9d1f32166c01183970b86180c22e920d0d4e1aa43bb87791f2e3e7c7cd85b303ba48a28d4cf7323524b7e0318df8a35337e48d492a5807a3b2a8d4d2b3000a219c43288e1126a256c45a91a900a64a947ce85c30f021dcc9068f6325a317a41e552a5800a179493e92a5241a17042e38f9925ca3d8a952c00525a24b7c14182b31f323d8c2e0815ea353219449a88b510ce23844ad92b3000a3cfc8d492e91ec601542f492a507963e742e1920ca5d3171c94052a5a54a4aca8d4c865126a235445a886711c2256c00287770f0e1e047cd8f9d1f3e179436b92d125be0a0c7cc91e90b823d8c02a83cb07f23dfc2cd86030d4e1aa47cb85b323514b9e9608f18a5cb07dc96a52e39d964b661db81e924bd4ace96c8f86a4371dbc90d92b31f314b8615285e70ee2)))) (q (q (ReplayFast.packedGroup 6 0x232e4d388ca925b259c4c248dd9306237248cc9831231236e4ca88da90d7265443548d99326236241dc99310751b564ba86d48c5f257431745d5929e17522c2c94d0b0924464a58584921f25242c2450992661422486c92d0a11242e4988508921324bc28444119222104246ec90d0821236e485841091b324242084879921e1042180c8dd0601214646d8300908b2364180409390f2024a018c8510061002e422800a9087210c005483b9076002a424c84900152136426800a9e7f164433843b780920eda78cc04f24d906861f081a088a31f5c2284ecb8b4646ea743c04f23491fc63e987f09bf3063c8b449238faa248a680c051226d027e07b809e8dc31f5c37048058faa2012404c7d51011202e3ea880a820f03cc08346378fb218da3f7c7d30fdd1fb63e987ec8fd71f4c3f5411381ea044a3f9c7d30fe533fe19a909e817b014405e49898bca49f24adc36722b1251e3ea915e9257015487249278a8e42fa48ec313061a0ada47ec5c5245a0ed2479c44f096d099e1f5826691ab171c062815e916f489c49384d891131aa42ff4887809648d48f191e88fd30fac3f448858bc20f2243dc363215121de47088b690cb062497447e78bbe4b72314d1910c0512fe39c8a5e8967157c89f44ab8bbe18c42c94267805a459c86887e884b706249244105a44222da069c1890f021dcc062d1910c0902f615990f6811348ac3014005800a37e4069817f03263dcc0448043253e3e1a044c0051bf2034c0c58f6303263dcc0bf85ed1a0233fc044929d00aa17a486d8f3f23fa1d1c1418f9d04b63e4c1fb84970efe12ac78c80bd006a102c1e440bd84ce041406280bd08ba022c95c44ab81a605fc6fc800503263dcc0c58f63011201548fe8f9d04b63e4c3bf929d1e7e125c1fb85e90b86436c1418cff1a021d1c91a92bb11123dfc470892b1312493c26a874b1f36117436785b904d21cac3f38f9e84b700146fc80d303163d8c0bf808900aa17a40c98f7319fe34043a3837f04b6099c91c82f684b700146fc80d303163d8c04480550bd23c649418df9000a034c0c58f63011201542f484ab132a096c9518f7e8957007c958425b800a166c6fc801f01a6064c7b98cff1a0205fc0c58f6300aa17a43a3837f253a3cfc479887b072e460c23682f70f6a3e6a044c0051f0e17146fc83e3011212341dd88fd1326217492a4089800a37e47c383e301a6062c7b181931ee605fc12d82a300a205d49698901130621dc0028df901a6062c7b1817f00a2064c7b982a302ea3b2c0f080e90212022212dc0051bf23e1c1f185ed1e7e12fc0028f3f09663c646fc80d303263dcc314923f1f3600547c3818b1ec605fc6808cff095611dc890825b04ce440441f8f9d09361de491c8aba907f0a943a4c5e702ed12ae6fc80051e7e3e1c1f185ed080a2a1c255849b1f3918a63148f3e8e8f05ec0bc829d220103161338105018918a66fc800501a6064c7b98f8702fe062c7b191fd1f3a126c55144b3800a37e47c383e30bda12cc7ce84ab097f481c7c944b3800a37e41f1849b23d512ae0028df901a6062c7b181931ee605fc6808cff0f524b82101c8fd1326217402d40d39bf2001410183cf07c60fdc7c38f9301a600ec020803f1ec63cfc2f491f281a737e4002820307de3dfc1fb8f9307c63e1c1e780d3095611dc01a83af0b2a161c2da85b91f2e3e6c1e2848d094a129c7ce8f3f0b8648343bc86d10e9626144b388b312ae47a43008f630d52067402a92511f3112ae0698df9000a080c1fb8f9307c63e1c1e784ab094e3e7c3dd924a895737e478c801f01a6001410183f71f260f8c7c383cf1e7e0234255848d094a3e7490680d5110a259c45991e921f23d8a255c0051bf2080c1fb8f9307c63e1c1e784ab1f3a12cc02a8f6324ea4842259c0051bf2080c1f18f87079e0f1a255c5e523bd034e6fc800504060fbc7bf83f71f260f8c7c383cf01a611dc01a83af0b0e12ac79f84ad894e4ada255cdf9000a080c1f78f7f07ee3e4c0698477079e00d41d785b91f36161c1f18f871ee612ac24684a51f3a0a2c93d926a895737e4002820307de3dfc1fb8f9301a611dc1e78035075e161c1f18f870bda0f2c02a81ab2559034e10183cf1bf200141f18f8707ee3e4c069829f894e4aa2069cf731bf23c6400f8203079e00141f78f7f07c63e1c1fb8f93053e3cfc04684ab091a12947ce85c30516034c06a8889110e238449a898911aa1d2c3688f9b0b723e7c3d684be8957080c1e780051bf20f8c7c38f731e320fbc7bf83f71f263cfc95385ed079617942f48f9d057606ac14589f688df11bc1c0c939054f266c48e429f800a1e1c3c08f9b1f3a491c25285e50795080e6fc89471ec6010400289471ec6171c9598203054e18a47c98df9053e1d1c78c87491e7e12b42598381000a12ac8b347498e8e3c646fc86291f260a9c10192b3128e3d8c14f80050b8e486c7bf87490c0a16647cd920900be219449a88b524223e743ce92728e8f37e43148f93054e080c95989471ec60a7c00285c7091a4b0443388e11256256c4c4924f09ae18143038f9b0aca15fc353883f1e7e12d47ce87470fea3e7c1c29132907f37e49608e8710be265441f801f011a47ec765429f891a00143bb877f0f0a3e747cd8f9f096a1b5c79f829f1e32482c9398f7f0b36008c9198f970b66) (ReplayFast.packedGroup 6 0x924956461d8b5a1eac30e40878e8e41fc73292b31d660074043819f1fda173478581e924ea057292ac053115548ce2d48394a3db173400e91ec810f1d1c7598e6520c6021c919906f07e649542d7907f040641342ed926b0c414ab62d38136a467021c9195255a0c63acc732903508660fa492a4087810e3ec483183cf1cca3acc00e92b30e8e41fc02e885f21ba42a49659034a15316a485440879cca3acc3a392ad257a418c95f9035255a021c2d88e651d66007495987470842017442f821721ba187c1ca85a5210e1eac84152bfa55a021c2d88eb30e8e41fc73292bf25864b2e1fd904d2593172c95d52c3842e188295fd2ad1d661d1c73292bd8b7e176c82692bb803a4632956c3cf255a48cc83752b7882618da951c5db0c41021e2d88e651d6600740a7800d006e40d495b8fed2546021a95cc22b05714ade83f85cd1d664acc3a392b710ba42640ae81e91e154a8e9518e64a56f399400e8058925324a416b52b39cca00f4785529f850e2cb294ec5af20694a6e2e6804123db07a48f65273a32e0572919cfa7210d1d1e83f92330e8e41e494d92731d654a6e0068011001e3994952817f1cca445c9538fb1031a405a945c3ed20dd49ce3a390790036003473280871fda060c7d88037006640d479d927304064132939ce650082016c42f90dd1156418c1fe8421215e41ba043ce65225a3c2c0f0803d00ca016c42e8873010d1d1e00d800d1cca06447d88037006640d479d8eb307de1d1c939904c8e8f166c73283ef03223ec40c9901703163fb40bf8d971b2617a47858747007a0764132805b029a217c2dd90dd2586420a919c17f20fe39946cb8d931d664a2c94f8fb1246641e40c5819307c63fb480b929b209948ce94f8fb102fe39946cb8d932566405c0c38fed2466015494e52b382fe4a9e73292ad20de1ef4953929da53a4132956ce6507e6418a94fce65079e06440c190791fda4a7c826805511554a9e73292af254b40d4951c3e920c54a7e732929d87ba418a945ce65003a05fc6cb8d9324e64134785803d00b6217c42e886b10e64a2c83c818b032606447f690171f624a6e02a85e90e8e4a3e0ec826502954a2e7328065007a4a2c7d881831fda015489681e1010d4a2e732801d02fe16c40a781c700f2105c9409035250f1084831528187f60eb293ec7b9210d49ee2f48178a4e7080c732526d82a2053c13281d5063d080e2e58043003a080c1dc5269807a49a2935c6cb210d49a610183b6a4c320ec4348078a4bf0a1c4fb5259884227f292ac4211675022604483b8a4a3012c940524f8b760542926c02f07aa04dc88691d4a49708ac1b182b8a493142c25d52458b0e0f2291fc5b1029d48e649482daa46b16a409a90d3072d48ce2ee85b102f605e40a8887b029d48962de8150920716f40a74847908e240a911c1371f6148863619086a4370f3c1fc903520c61ab47cb51b18b8e062c0ae44398082062c96044338866143c21c50af805a46c27a2c59b215e3e1a7a0cf41092a3d1284fd09f1f0d469611c80c0876b46941da520d809a4afa905c7030b25481e2b689091271480e2658aa2a3fb179c0bc51fb846611428fcc1c10b2547ce39b8aa2a3df463c1dc51eb88fe0ec28f4d0d10bfd479e56384cb157145a620b9168a3c704248efc5650249474e2d5861ea39b107c8b751c99d0e463c2224f1188d23c428ddc6c122f946c62348392a35f0d9c18f51a5a1fe240a8b1d2570926458a864d0c90ee9460e29f87eaa2d311741d851658b2e1abc2ff5163920643fc26b515f8bc20f32432c04b10c945662628a02a2af0a2c24b8a62a29f1b5c3cb87e6a277166c3c588d49237246c304409f8166027a89bc5990f0e18127c3c0291f0d44ce23b83aea263210c0434fa78f6e42fa7a2c49b1f4d3d067a084931e8944ae1438f92a23b17643cc9224908747d442151118a8243de24190e58a3a10c2304c6090afa181a867c0651081430623f909c93071e044c150bf8d961892856c563022501a620a806899f733ec67e8526a1570d8c86050a988420e52850c7b10911427e8688f969f3f3e5c2cd802d12a643741cb4f9d89962a1a7cdd09102153e662e283b89237246c4ac4f978b36180a7cac5e1079511268c784489f273a1c7c4d1311e313e1e210916e9eff497c7434f738c2e1e943d886e10b253d8e46982d69163021c458815c975b1ab40f48bac932b26547c483db1f41269e0fb85e302f121f643e800a93371e7c370499587e20f647c5499380fe21024c7c52f229d26162f391ae8e8f06743a349838b8e47e24bac04123dd25ce1f1920292df1f344b740d38b8e034a4b3c5cb25b125760209164929f0ccc856494d87be4b2a4a5c04124d1252602592869283013c89d493f809e4af2396c3710e5924d63e6915692671f4c8b1410181de0402086c0f10219040e077810281ff03bc07f493185864282085c0f102151fe63e787f88fff1f3c3ff47fb8f9e1fea3fbc7cf0fed24be3e690aa91df1f3486747df8f9a1f7a3f0c7cd0fc11ff63e787fc912b23bc44a490b9282242a470c941127d2136470884c90e32384438486791c2219a43cc93510f1212649a8848920b24d4482486f926a21ba45cc973117117564c785d48127263c049490993362422422c99b1089244e4cd89128dab269c36a462f934e18ba486c9a71219)) (q (ReplayFast.packedGroup 6 0x9bc84140ad80ea44148378e65015a41341f08f0b003a066c7f6803d252502b62d78075220a021c2eb803507f60ebc23980ad0a2e22ac1e28053097502b603a85af006a0fec1d7847b086a4a0203ac19b1fda3994785803d1e76007c0d39017030e016442f80d121ba3d6c03a857d0ba6171c826907900a644f48379113003e0fb490a40759e16399401e819b1fda3cec00f81a7202e061c02c80d11eb621748ba885f21ba01d483c80ad206a418c1f48e87209a44f483790af08423aca056cf3b03363fb4732801f1e16069c80b8187007a016442e807520f202b47d8885f220e021c360926b2106175c8ba9220815b16bc04386c10bae399400f803d00b221748ba81a52436188203ac19b1fda069c80b8e651e1600f479d801f030e016442e909902be0a140ae81e703c6218c469917510be441c6fc8fb1083640d401b85bd20c60fd4743904d015a106416d823900ea054a056cf0b1e76069c80b819b1fda39940c3803d003e016442e909902be217c8838df91f62106c81a82c30b7a00dc142815d03ce078c887886b1b2236547598065015a03f446b83fc815b01dc8b480ac8837418c0d390171cca3cec00f819b1fda061c785803d00b2217c86e8f871d65034642e92892132217c143808d02b6264c06844198f0e1e2c841906f08ea0fe41d740759cca3cec00f819b1fda069c80b81871e1600f402c886321fe2174439917510be21ac6c88d95038e3acc032807900ea210420b84210836108c07e8091014a40d446f910b0a120f3c7438085209a155c2a983f909a641ba1fec8e306f109361238130834f3cec0d3907903363fb4126906f1cca0fdc21c801f10be43743f4903505de421c1c281a720f2066c7f68f0b1cca00f4126906f07ee10e400f885f21ba1fa481a82bd12b2171c0c586050eee1e1484185b907fa4b747d843fd8b8e217484c815f0506217c883828da20604da126c4c3034e41e40cd8fed0b8e39940c582c1003e3c2c01e80870cf63654966805d10be217415e90dd221e441c84c89592362057c0f181e705060ff4826906324fa02341468419206a0fe412682ef8b2a16742cc8fb125ba420a126c2c10c0a1ddc8438385049a1b5411c824f05de068c7d846d59cca007c09b80ab1f621174231c5bd25b109362618e65003e36446ca90830f2216e423a898b075e235c01b8fb1049a04da20cc59b072e0e54302846d08c610643c8898b0c5e1b5441e527d834e41e4732819b1fda062c96685c707fa413404385e11eb6014c25383cc87fb007c8c641a783363fb473281a71f62060c00f8f0b007a01640d492a7010e1b0442e917510be43740cd8fed07fa496e743904c87fb496c83787bd07fa189292dce65003e496c2ca85af24f9496e04385d722fa18843d983fb2106489c81a41a7810e16c40d386c124b549f690a9034a4db00cc95e525ba4fa45f2929ce650046117423c928b072d488690d861d210d486e732803d079e0fec1dc904ca2ff00cc2dd827502a144ce1fc91329b2f16f401b83b09b27167443f449f838a0c7a0cdc0870bc639946cb8d9303ee066c0bf817902ee004c006849f0d8241e40c98191202e3ec4150829d251e0c7c0ea87478c6a071224fc08703ee178c950808703ee178c0bf8179001a05dc7328d971b26127c83c81930322405c7d882a1053a49b224fc17f1cca021c6cb8d9322fa49f480b818d1f62053c0a881d903aa08ac18f83670d41066e04381f70bc63c2c0cd907924a6067c360800d00aa01440bb904d1eb61d1c24f886311a641fc8be87770d3e1a8431a836722fe405c3de925b20dd45fe14182c105720b64182822b06e205440ef8220a0ff021c36092a08e8f39941e783d7253a18820cdc0870bc63c2c732819b093e0f3c1f1917f2099127e73286071d6511f6010805e8337021c0fb85e31cca3c2c01e885d22ea066c7d8819902f2015482683e31f31066e42f9107010e07dc2f18e650042167409b82390336405c9358df921063cec3a3904d00aa4a0c0439221010e07dc73285e30b3a008442f9107026e08e40cd901724d6420c6fc8f3b0e8e4134495805510c643fc04383cd07921a7c350848d0b221624319895b08fa127c83784d508ba1ca4407872a893f11e4272872888fb365c6c987770f1611f424f906e8e8f0af44ac80871cca0f8c2e291d50c061ddc3c586a720de1a7c23c837f8b221624394419b90be441c73280212272071c2ce82bd12b2021c0fb85e31b2e364c0ce817902ee0154150829d209a0f8c2e286030d4e1a7c110863506fe0c7a043cf0b010e41e40cd8fb10b3a4b3c759907f0e8e399401e92d68c0f007401e805c833741fc04390790c0e066c83792df057a25649678eb320fe021c83c85c10e8e39947cb8603206a16542cc803721064aec23a904d24360eba0cdce6520fe1d1c0cd8fed00824b3c75991ed1e15066e043907920fe066c303c6ad20c5066e96f82bd12b24b3c83f808720f217043a38f970c06181c81a85950b321e2c01b9083202e09b40cd8150a5bf4b3c3a380631cc94b7601b92db834609b40a852d9806e0eba96bd06325a700742e086ad10ff21fc02e52cf810e41e4966ce6509470fd4831449f8946127c29352cb83d246c2044c5c10d5a0222961c0352181444e8899034a57f16bc94052bd834e16c4959c26b02a14ab602a9112a4d7) (q (ReplayFast.packedGroup 6 0xddc46688e6a5e31f643198526a5df036406f8018a5b319842a3844f09ba0e6c96c84810ae61c22976c5510f9e03bc2978908a5d712f4260844f09ed4ba613a92a4a5cf19743298592a5cb1c2c38e8592a5c7154436a91430ad94b862c785870e514b7e20584030bb60f3236ac3570da94b7608392c308654b6630692d7877e1002967c51d0a2e12ea966c10d258f225c2b652bda056392c1eb903ca5770fa41f38e62a54f40b471c83f520653eae1a287ee9ed3152c8d24dff9bfe3eac0c58f68a54b16ec0a9529d8eaa4a4e2af8808a51f2074944c69525113a661678e98a517157440c928986d6202a943c37525070df43fd52818a5a23ba93ec12905a217e41c28f76933b0ce486f491f923e2672936c68524b70d742ac87fc84af0cac09482d104ad25b621f896ca4a716dc0a74e6581423992911c5350fc103460d780d0a443235c45d81d0a43716dc0a652158eae20228e2c5bb0b6e1fca36ac5510da946ce0d781d2a34b0d1486f49358a6a24d28c4c82322d31c4c3f7491f923e11c289ec16d23893c2e2aa8f0aa2370d443fd5113859a2632809c28302ae0b2c7e18f5b2025440e19786f70fbd432e29f83430aba204c1b390df1012202c32c8f469b6b0d0c6da50c9859a0dd2860c6850ff9421e115827aa107145c21a507f8b6a0eba83cd0b90fbd41be2ac8746a0c70dd4826d0a30fc140d624290178a3a10d27f6c343104614fc3f74fb1a3661fea4bec32f12fa1f7a44dc8cd113536d629f8db49eb7178c0bb4f478bbe453279dc8930ff9248644a89209323216c4c84db5904e36d2785c7370ff51ade2fc86b69d6704ec13c4e998de61e42732c6e304f50a5e0ab82969bcb1a144b64db58cc6437a4b6c96d0ff936562ef90c89b23132c2b8499386ba1fec847810c931717941e2497da1960952494c9a9212a23ba492c44f0901230e29886ed0fbd21ce3768cfe90a343143ef47e98e8a1fea3a3c3570dab1ce43fd4509844a235a26cd0c709a7175c31044a38bba05da23dc9251359117e2dd814c88530e2c214442388f219e20a5c03302950e0e063872f05710bce6da8e8d031a3a62177c5b102990b6e2fe8c54850b0a1416d804f009a379216dc2851c16012c6f44285807e01040218f46848b01041f085d300be46241dd41e788d2136487f802d11ee48520cdc5af12f9056e93582491251043e017926b21a6489a082c5d302b903f63a3831e81cb48a445440ad8b8e01048d8815f044a0d4c42288c303dd024e2ae8808810f008c3f2922680eb0a0c082815e80c339940cd8fed00ea01840c180ad00663ec2030c09301fa3994785803d00c240d4011805d057a256442e909903363fb4043815f0506039483c859b0c0a1ddc087838305e1043e04980fd1cca3c2c01e8061206a008c02e885f220e01d411c826b244503960cd8fed1cca3c2c01e80fd00c240d4011805d10ba4264043815f0506024c42f910721ba01d493680e503523ec417985a9047204da043c09301fa3994785803d00c240d4011805d10be441c86e807503363fb42be85c720f249b47d881370472021c07281a905e5039673280230f7a1ecc83792272105021e2be8e6500c240d401180fd1e1600f402e885f220e024c03a819b1fda171c83c926d1f6204d40e385bf10ba4264043828302b6078436081a9044241fc171861e812703f47328f0b007a018481a802300ba217484c885f220e437403a80a103363fb46c88d95202e043c072828305760adc118815f1e32056c0638223045615f42e3904d03c6079c1cb907908ba44f4061906f0066117c7598fb100ca04dc122809281cb0bbc0728075012a03f47328f0b007a018481a802300ba217c86e8423209a014c07584a720de489c84182db050a494c08a80c0884703f47328f0b007a018481a802300ba21740cd8fed083745d474344198b8e1e2c8b342efa02e03f47328f0b007a018481a802300ba217484c885f21ba066c7f684191eb5043e80b80fd1cca3c2c01e8061206a008c02e885d2132217c86e819b1fda043c141815f0afa0bba087c41b1eb6043c072441b81fa3994785803d00c240d4011805d10ba426442f90dd03363fb420cc94905df0e549438eb281cb01d404a80fd1cca3c2c01e8061206a008c02e885d22ea066c7f680e501d2014c246904d0ba60eea142c2db01fa3994785803d00c240d4011805d10be441c03a823905090b6e030903500ea16a42cd8fb120f206948bf409390a2024c4204285826e09d47d840fd9cca4a94030c0611d65034646b88bb03a502b603a819b1fda39940c1818703163ec480b92bd20f1018603a803503363fb47858e65015a41e40c585c701a24304841859901fa41bc1fb87850c0e018430240fd815a41e403a803501a24304841859903363fb4732818b1e16019400e803d08ee0ebc1d585bd082e3ec407e885f0946017207ece65003a21ac8838077026e03ec8d240d183363fb473280ad20f2062c78583cf0c0e21748ba80d120de0fe492d40d183363fb473280ad20f2171c785818b079e181c42e9099007a057c15e895901fa034480b41a78b1e4b1a07ec19b1fda171c732818b00ea00d4143878b1eb6181404a859d0b323ec48418275223503460cd8fed1cca3c2c01e80ad20f2171c0c5860710ba42640af8283057a256403a82ef070618143bb878505e2) (ReplayFast.packedGroup 6 0x500629a84250fc14ffe70281851cc54fc611593df10f61f5c9f853afa14a33fc05093aea06b150481a53fda3421bfa87dc56306da43ea9fdc3290fbd4fe63b3880ca7ef1c4c9fac8211f554fce331882126cd4fc6115887b06c61f649c353ef920609f29a8c33b26a209da9f6c717028209f29aec9470d1a4d729f5c6390fc607440938278a7d319843f853e7878212f2847d08f02150e0e9bd838302154e36286938ca7cb1a544a353dd86a24f729f1c50b21054f863ec81bd063d4f7e19d81470e2e09e29eec99713464dd69ba88eca7b719140d781d0a78b155c9e248cb902e47720f5c8cb1182055c16381eaa7b3088c46b48918a720cd44488100a7af02d40834891934a33fa14bc8bf112107ae14b82ff03d54f5636481dea7a701440bc53d18e4609ea86cd0d90c9d4f3e05780b500314f361b3822b0c32205c9dd91dd0eae4edc346919b056d4f2e85d8378a74f15049d353c9a1260de29e2d3c506f14f1e1cd8432a78b424c08652a18b0e4a8287dd0fb00a2044a9e1c313060e09e29e0c22f0dc1212e42592c4a77f09e413d93bd8066053a5c3c645170d4eee1178707228d2bbe29a853915dd12ce3aa84b2a77308b400c53b78e2e1f029dac54107364ece9c68480a763152408353af8dc609fa9cfc765273d4eb62098415038947e68fc831e835b06b40ef53ab845e0c7a9d4c31f037a164a9cbc01701d51ace9cb86b2a74f0e6c21753a5a6d24cdc4a353a38ac60db440653a18d32164a9cfc7610b254e760de92b6a71313ac9c4539b8aae04329ccc697256d4e5e33d8946a72b216c1bc539386ca0c7a9c8c0cf271f155c085538d8a3a10ba9c5c0b9020d488e3219222a7130e6c24353878b261a4c0b782b6a6a30c4c0ef475b84be077a349c7510eb6164a347c68f0d26164a96ec54925b937961ad8de4a28b1f3c8a244c787aa131a9a6c3db269922c602388b0a43b1b2490e53278b8e4c9a97bc32925ed4c1e0209306a6170f8498541a187c206828ffc04923fd02261ed8088a49b16a49264f4587b63d1284fc3e7213d47b602391eca2770fac89d52e98e324ba2860c35b218142d62a790b491131704444534f8b324d42965c5a7269d264e2ac89928833062420c4eb386763aca21cc3f708710936015824c84070f74101523580824b2a854c02721513e7601792348fa313447ce462f8fa218ba9c2c33125f14dee2ac937a8fd30d5c3f45367867e4d9a9b1c33526c548ce0179232a677067c99d4105809e04128d2c54b23494bee2dd92faa20714c4881419b8bb6066a92ec3ed24b94b1601692c4a26700d48995205809a48128b8d0b922e147ae2dc91ea920700dc4814fab8a963eaa968c05525a1473e01b91ce89570d8449184ab10114e0e1ae9091112615649bd810b0e5e031c25d53818a5610fc2b752f98a6e4be29bfc53706ee42ec97c40b7816e041a974c22b01724ba29bec9a310b6447a9bdc35d0ff5399619a8539111a42540808e6519fd1fa62aa87e8a6f315741b38808a6ef14f42bd53758ab24244449810b05161fea9b9c5510ad94dc62a7852f0ad9327e40b8946993b327c64e8526893b1274085536f858e0be243ec065004a21f29b6c56d22861fea85ac4c521694dae1a88de4a6d3158c1b68808a6cf1c4c3f653658652230a9b1c53902054d8633687f0a6bf0dac34a880691f31d4c47c535d86da158c4a388090d2223e29add1b71ae542b61b690ac885b10ac2168526a6b316cc98744c78046166c2e2805f12e6217c42e90dd22ea0e5c2639310a6af00842ce8972a36301048d851eb806a47aa444c5971111188e2ec87a50c4544ee0c4913aa6431af499053558c624d4e2f0869aa6a3170c3bc8604a69f093c09b534d809e02229a5c1a304f54d261cd840a8c5318a40ae40c5818a05729a3c28711a94d1638887eea68316a49a04f7f809e3dfa9a0c02f2681259e0278966a68700bc2d48134a6830e5486981349eff174c7bf533f914644e299ed10d227143a687487e0a56321ac958521d8fc634761c288309a0b00cc99a4cf3806e4cd2637c6bd19e531ae6378c6b18f9212e425921c99e7178c0fb929898df31bc68e81831a0931be0c5819119e531ae637818518d54cee36385dd263d4a463d39290a6731b1c2d58672a5471b1c2d592a2a66f177c34f533583b6494a999c19f01794cc63c18846a65f01dc436c86d10c1426e84d8134a65b465409a532b8306017296dc051054605d20a8d2db02a209ac24248b183d2173445853298ab20432993c5970316180a992c539066a1f82991d09306ed49ee02a927aa5a70fd42ce819125a5418e29c9062a5930f74964487d90fa02aa990c5e125314c7e2d58620a63b125412252958c624a5298dc80f0fdd4c664358078a62f1c0c3705315848e291a876d0ed0ce145b68b68078a5d30b8413d518b80664ba20d0c043231606828e0c5d70d351aee35d85df23814c4e01a8726a623010c1dd530f8c62466a986c5c30efe1812985c0432613063402f5307830e017a591c28916454c16249824481cb03947655303a2f20e52980c42707de0e5297fc7e507294b362a992cca5fb0d3c1bb49338a860cfc49948478926211c92b52fb84da053297cc0730205195632a865f0b254bde2969062a34b20848d252f58ac21d7407084baa5e720841a2854b1f56437c38192e6919b))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c1bc5515907e545417a4af38a5a14bc2958af28e1b1c3422853a986764ea2581c52d0a5e14a4581551986062032a8bc88d270940ee81d905107c63922a8ac36710194b1e2138b7a95bb0c9c192832915b9225e44b810aa35f154c963810a9f874e7c4064f77aa2a132c2678aae9ebb1f5411591ae9c4b27dc50482c913f1381e7128f771eba06140c88e069eef38940c981891c0d3d766f9818b1eb938967bb8e25030206347034e259f86060c7124f779eee3d9c0c38dfc9f433e84a8b81850322383aa8bcdfb03163d927d0cfa11caa060c7ef5515957613145595513869a4e52a88d0a305f1543e2c785870e454e56194939527f554369b78bf8a1734d9419490b8aa17425449a5509899e2802a83ca250996287aa52c7d11576132454553d184f61b5ca2f93d0a72f23842b8401380264e5a382c705294954169c290bb28c150f62a1943c847f01cc323823e846303d41188112aa0716cc3395501835e07b290dc903243610caa7fc5430e121fba12ac6f304a953f686090c5244553ee86287e0a8d716ac86647258b761c92118c09b063d03f600b823101f94fb617493ec855b0d14a35409b855a026a35ac34b0d6950762af880a926350740c989309dc73b1477181912839117e334870f0fd908de22f921b0fd5026e04d86dd046d0a661aa8298a9f316cc3954945928a1fa2a7bd0a3131953d61a093b0816f15141a080b6a1eb014487a5477830a392a5cac35728ed237e5b581291729072619581c9049208ec46f54f388be486c3f654f1844a0952a77c3392689539632294e4a9db0ca43f054eb883e304aa74c74f08aa12da36dc5e50db5539e0d7832b1089539637787dc98bb42543ee8c45917a211412081d0988713fc3f04b97970e31145cb864718b92e1e6218643170d310e6218b94a6c30d0c9b054e386861c0c3f748cd86860c7a35ac2c311991a0e2db866e84ab0cb412a41ad824e06b212ac255296117be34185ef0d693d1e7a390dea9a31d54a6854e18eae20327a3c6591e8d14261a98508a9bf028424454dd84660ada22cc4590dc152fe3eb8235063d51de2aa9476a14b429467f80a1297d536ea5889a5220553661bc90bb2961535e19a89a9135e535644d88eca68b150c9a2425581520952a69c5c702bd534626f9218a99f0d44a66c2cf06ed532e33087eaa993238c4498f0a8397072c46b54c791f253162a3866727f31c3c3f5520b86ce4fe2378c5470fe21fbc32b866724151b9e37386f10b09530e2ed8592a87b1c443f552f9901e502a8d9c365287908fe8d9829725f1073e11f81cea9830d9c3ab881b101152fe3719448a97b205ca05489b866a226aa5dc4eb0f9152e605180a71099237e46f89a30fb943b62d990eca96f08cc3828450a96b07c448e54b38d561f82498c18d1d99233646689308e2b1c5438293a0a9630cb429980a9020152be1a58376a7230d549c8506f8e923d6c40649298a7224a483754ad8ea61882a55c88d020152a60c89014a44b00dc912489b911a4254852824b19fd0a6606785570532226c08554a782523df2a21c5ad0e49223e194944306e509564478254a94b1c542c954518a2e10c2380d45111c51bf6380857f0df9528e19281d0a6974d2c13f53a18d2e4e82a50c5e30d35527e2ce813683a70c940e9549d801a02faa4dc33f28ae1fcaa4cd16128f5525e19f92e5292b09ec0198278a92715641ae810aa9230cfc38f85430fe54ca61ae9328a1d70e9405d90eaa91f1454089548d8312386a621c64d1885522e1df8408a91306fc034474786ee0df43a354878142041aa42c4dd089e520e1cd90eaa903037489e547f8b6619c2a3ec0b5029209f28ebd1d70fb951ee13b945f029d51e62db8670a8ef1d143ff547584561c5c3839386a4f31f6493c5473889e13742a0839b090151c62d5861f0b1a19c2a37c0dd01ae0062a36c54128910a461ab855926f60a4408553ab8fae4eaa98dc33f0e264c6a88ac541222951ae2a58f691e8e18c44a354698e26203c7d554678a8e1fc432b8f46a8cb1b9441e53d78a920cf49eb46278dae189c391546386fa51861928378a8070d94a0154598e321514a2c53ada75a10d21c1c55906ba42444498382a42b0d9c90a545f84ee16ec13d545d8dc61f22a2dc05301d54e4e1159392a8b302e4a244301913e0c02a2bc2790b6e4efaa2ad3ad063d514e2a386610fe55146449937aa89f0a5c0e9544d8b6e4332a25c35106f1512626f9096a88f158408954458eae0ae2a21d0a319fd510620f9232a87f1504217543d8ac20384089543b8bca1db2a1cc767257150de1bd89aca293452402f5435852e073a703ce071be2063c70854338d22201a241c51f0a22120aa0fc5d7283d50c6226849d8aae1272a17c04102bd505e09394169e8f4da47a38946a85b177430f542b866a4292a14c4550e9e1c1c9e05427817a4e8aa12c94727461e8c41c508f86ba1564847925aa8470f5471d53af866a4ebaa10d17d0c3e507e2ec880ca7ff4ffc70d541d9b7636fc0c78dc8a83734fc6c58193191550660ab8fc6a82f028413b54158bb21db2293c45b0a4d504e2ab835d0fd2033c847425f84be0c7aa08cfc71c3606347b6540f84561d5c15b540d9eb61d24403540b8eae4da29cad395134550262338ff4a80f1554860540586d2429aa01c75d01c20ae29c5c5452715) (ReplayFast.packedGroup 6 0xe3c59c80b914f216545b58a6504564f7c58d8b1f20e21934acb4b6b858e281a05ccaeb0f3e1e643d385af0f4a185430982f3201e2ffc05c8c251603502480f4aeb8f4e1e7c2d788df8f4a2c0205cc7a50b5e2ce43cc87a70b6209f405c879f0b561854309861705e60e341c7900f1fea0ca413e80a111be2bac5b594af217650aa5b5cb6b17b61d746144b6b96d62b2c3ab8a6496d71cbc1a88555250d2ce63098a510c2a184c544861305e629e43cf87a50f4e16bc56b82cd1603403c46f8ff495af185c3098a0691bf0fb4716438d9ed24d9ca1e845f0fda53143f5853f11be30346028bb716ee2ffc59c8c0b071a04a42668f8091bf237c5a18aeb17822dfc60982cd025201cc74048df91be2b5c5b18b1f169e2dac2668073071a3a7246fc8df059a2f4c5e58bc92b19237e5cb834b17122c04a1f88df099a2f2a580cf7b1ede119c5808b9326fe30f25c4cff31eea2f240948b93071a2e225e4cbcb071a2f225cbcb97201d237e46f8bd2972f2e5c5f684cd17e92e5e3ae8fb9172e50fc5e884c917a550fe09488df099a2e4a7dcc303060a262496882b4871f184c56442f38f3e1e6430985ab0b5e0bcc1c74b979ede0f4c7b84399830238321c7c38f0426561c5139587023e273c1988209086628fc11f8a9c871f561c56442f3871e16bc2d887a70f321e943cf82f316362dec2338e6d1f72063480f42f385e60e641c785af0b56184c2d886150f4e1e643d2879f1562084cac39237287e048c5cb543f890e02848bc8b1b293a2decac4943f07ca53aa5bdcb7b1c715626296856f12722234a15811f139552762a9811b13d14ece9d98e05030238b29d9d4111c724b441e98e46a2f31474287848085e70e641c785af0b56184c2d887a705e5421629d84810a2a15ea7d9d58f21090bce2198213023e0bcc54c8a2300e6272a5b3cab1158213345444399871e16ac2d887a70f3e3ecc3cf87a507321e6430a85ab0b5e45e45b352378a824eca8bcc645042648dc50b8a210992133450f958914392e1e2a0848096f73e140c68ff487332d9c2d786130b6218542ca87a70f321e7ca4e81230c8a190c1cc8213170d0e661cc844104262dea1ccc005205a41a4aaf802f08ce45e41cc555f800a41a4124900aa93b0e3c2d585b10f4e1e7c7d9ce671f66063480c5239a5a21d7486d48b788ce22da5b3c38f163b16c43d387a50f3e2c6e80789259f52063472d438f8c2e16bc2d586130b621e9c3cc87a50f3e562c492838e96330054a4e4925a46e56521c7c79f0f4a1e643d386150b62184c2d585af0c2e562caca83710b2a1ddc1c78b672b26191458e955f0eee0dc4ac98645163a084c58b8b19099215044928b1a963b084c58e4b67882e40c483a959720621bdc8078fa906e200bc91c8136871f1e7c3d287990f4e18542d886130b5616bc30b958b2b2a0dc42ca877716862dac5b390312b322d8c1c78fa920ea403c37b9590ab332d0c5b58b672062105c22e95979f5241d4807802f24d6434e869839896cf13342648b632b122d9aacaca0713fa190c1b887772b27421480c8fb3206e09240179591a47249aaac7d07108ce40daac6c4cd20611bf68d086fcab17185c3cc85ab0f3e561c50552378a7a48dc2bd55898a822492ac3c3390fd945c6191864522e1425e29d84db212d5616194937326da24e44a1909510b64fec3be8376ab070ca4322904d28c156063899540aaff1984abb557d859e55baa63c80f287a4da432b94c6aaf7198440887ea90530ce441493e8a72f4e5c47554ef904a53baabcc36b100d55de410943caaeb183c20055738cae4adaab8c2c92adf54ec6c8556d8cce1c6c3f9556b86ba3c2aa66c323299955a640a895aaacf153c265856c923f440c37b891e9dc70cb4080493192623b8aa07c35b26d94f36170940ea7330b849e644c78086131a9abc19126ad48763d7921ca61700849854b79864e2de222fc34308bd4ba60e0939895df14b457752cb867a4ba222cc02b259508d611a8458815b062c056501383c2404a7b9c6111ee543a629690e8aacb0cf49e793b904fd558e53684cd14e555561939554a97f03dca5f4f3b8aa23cec2b65561951e132455f555f899a27eaaaece3307ce39524c0c4d11301556e9618276aab30cc40815557911a54c25bcc33116f155569388102962b15442a9854f1629554e23a827a934b269449a555180a2470aaa7c36f063d225e44b856eaa9b17a42c9554b959e1344547554983223f5e0c18fd69fbf064c0c38fde96c32d8459f84c516812d8626684c916c154be811952eaa8f0c9c8aa552f9c6654bc72a55458a3a143c242554386620402aa0c33f0fe53cee79d8936aa7f154488d553d8aa20d448aa553ba2a20be205fc22f08a1026604c80beaa73152c3f9553789d61022a9ac405073a164aa99c35122892de619a8b78a717004411680b328f5114e19e938a813f114c04f470d845e1c32814c3ef20514e4e07a9392aa630c9c0815023a04640bc1eb9040aa5f0f5471e502387c60fbc811544b8652512aa96c463086554ae1f6810eaa5316b42d882789f6316bc1d7429b9f620a6aa93ca73098a29d2a92c3512729548e55a84c515792bb6297852b0a522bb29bfc33126fd548619f92e50fe54db62a8936caa3f0a243c08b328a4f08b418b822f0a4d547611583670569027e116809eaa37)) (q (ReplayFast.packedGroup 6 0x11cc3d2879f071e35c46bf83f319110e3e3cf87a50f320eb43d383cb079e262437e838f02fe059405c85d90eee1b1c7d48463221611742c1824b09623cda363c79f0f4a1e641d687a707960f3c4c486fd071e05fc0b280b90bb21ddc36383f3000a118c885845d0b06092c2588f328d8f0eb43cf87a50f321e9c1e583cf13121bf41c7817f02ca02e42ec87771c0a118c885845d0b06092c6f184b1878a1d3c25886c70b25160e14382d7119e160c84c89488f4f41d483483f31cd90f2e0b2879f0f4a0f3c4c486fd050e0e3c0bf80b90eee09242d383cb075e117416b858391a2233c4bc90990b051bf67ab8f5907e637ba363c41323510f2e00d815a875b1e943cf8d811ae60fcc645438f879e1e943cf838f247211ca1c7c79f0f4a05941d686c7006a1e643d38037001a176437c827d079e11cc1d983cb0eba27d44fb955f071e0fcc73682491c0911ce37e890708e6410a483c3e107e640fa37ece5b1ca60f6472346f9a822061c0c08e048d8f0eb400685d9079e1e943cf83c907f70fec81f902707ca410a1d6c79f0f4a0eb4328c6511c72396c1f28e528ca319441f983ed2059194681883e920ad0eb63cf87a50bb202e432883cf0c420ebc1d685410df2410c3638b008df30f3c3cf87a50ca21be41f980b9075e0eb42a085d90c421e7c3638b01207d1be605c83af075a15043cf8e4725462c02328c65107b20f8472946519cb611ce1ee905687f70fec81883d120ad0fee1d983d90ca105960b287a70f3e1e948078e2d07e6402a0b2c7a70f3e38b43cf87a70dfa3d3c01f8e9b003a016c3d2879f0f4e403c37e8f4f07f6400424a803f02c90fee37c80b907f61e7c3cc87a7120e0ebc2ec92bf15be11cc2a08d3d1a7e2c0421684b107892c0605c85d9086a262c2098aeb8e9e164a56fc907075e1504a2483c4920f407c01a803704fa3cb47be824f148d1bf637c87a70f3e1bf480083fb13111bf63cf87a726663f1c37c87a70f3e1bf447bc41b10b91bf637e89071d0d1bf64388ee520161bf474d48df80424caa37ec01d0c0e01940bf81831efa240c67981c72032109403c46f98f3e1e9c7fa87a5201e1e6480f8e2d24ba23ec43380230df21bf47a7803f00b51bf63cf87a71fea1e948078799203e38b492e88fb10ce23c48ba86f90dfa450420146fd9312400437e80bd1d0e3f1a37ec043004605fc02e46fb8ba6468a37cc7a70f3e237a328d02d07a640fa2c1c6ff0b02494205cc5af0f4a1e7c05c90310f3e1e9405c8e5b0f3e1e943d38615025602e480785830c2e16c43cc802307ae1ddc7d4907502b60a0c1c740b98b0604ac05c86170b5e16ac2d886150b2a1e9c3cc879f0eee194437c86fb1cda3814716802f08ce092437e926a8df71e7c3cc87a70b2a18542d885af0c2e02e409585830b56194471c86f987c20fb47c290391fea1ddc0108249026e056c45088a7050642644bd86fb0b02409c4c490db1f9649447a84681a34204da328c6511cce0fb481b46518eee19441f083ed1fea409c81c8f85131200847a8815b05060a1c86d8fca8ca319143218e051cda38e42339343005e434a2c1c12b0c2e16bc2d886150f4e17643d2879f0b062dec58d83ed07a64ecc702875d03025044723805502f5160e575812a85e700bc09c412b81720bcc30b85ab0b6218543cf86810256300459a8f6926ce117ca628adf176a2dd45fd812900e6191c746412b8d0202e430b85af0b5618543cc87a50f3e04ac5a3943d08be531459f8b17163e2cea095c79f0f4a1e643d386150b6216ac2d780b90d022c741668f7d0eee1e7c3d287990f4e165430a85b10b5616bc05c8681163a160c166900f025616bc3d387990f3e1ddc80f88b71fe9160e166900f203e3fd480c8f7d160200bc094839711ea23dc4b0897b0df2160c328843f2abd2c7658e8bc5287a117ca628bbb16e22ee458fc6471f652c769b38a8c8d0302e417986170b5e16ac2d886150b2a1e9c3cc879f163e2ff43408b39164a2c741638bae96731a043cf87a70c2a16c42d585af0c2e0bcc05c8bfd16722cb41618ff520323df4321864526812ce634080b90f3e1e9c30a85b10b5616bc30b82f317fa0b347fa90191efa190c91988f122ea2ce43fc8fc69673436c3a48ee5200207dc1db901c8ff3060c716468181721e7c3d287990f4e18542d885ab0b5e185c1798b1f17fa1cbc3ae875716721a045a482cd201e40645808643184e48dc60b46818e5e1e7c3cc87a70b2a18542d885ab0b5e185c05c82f3163e2ff43ae875716720ca41a88b7716820b348648ff5203e40647be88e30dd6190c31d889324661fe4478868110792dde30a82f317fa1cbc1c64b39978e0e345de4b1f94da08e42ca872f163a2c7c52d875d0eae08ac5438a8f27be09e41a88555142e0cf43fd8645137e26a484a9324963f0b1c4fd4b1d9fea40647be86430c8a00bc9814ad7a79642321c6c3510aaa4a0ca2540b98c261854544879f0f4e16c430985af0c2e02e45bd8a06817302e43d385b10f321e7c30a85af0c2e0e3456b8b1d07a60fb42338e431c064ecc0c0875d21b6385a58ecb1d15ad0e3e821898921b63d641438fe2871b185c309838d07ca0f4c503861305e602e453c82c714ca1e7c3cc87a70c2a16c459c875d045609e47dc903e871b1e7c3d287990f4e18542d886130b5616bc30b82f3071a) (q (ReplayFast.packedGroup 6 0x1a9c10882d70c120fd41f78d191a8624b65d891ce85af1e044a8895712b2426446982bd234e336c01f828b05ae2e4c11c91cf1a291d2e142804b062e0c4415a817f125a08443a58bd39a462e663618d288e972e643c085c30082469c4c19099079e0fdc1f783e312a215fc30085950e962ec611c895c8e971f643eb874b239e164c2f08d4a925b2e6449f8bb10b2e33a44968d2097631e042e1860112a242645d891a717a6348a5d8cbb10082034a5d8ccdb051629925ccc7810b861a9c49f8b991a42336c691859717a618144a89175240a2ec25e9c3e31763219468b4b998d4e24fc3c085c300821dcc84c8951125a33ac674923107c62194670493f8fb21f4c49f492d80821dcc45a82bd00c61e044ae823900821dcc45a82bd17260f3c1fb83e30afe1d2c4328d4b08c62f2423a8cd104b6366a432c7d90faa4d4a3a5c72f0a32147c2608d4108c6117423b8475176115fe6aa8d451af2178459a404b834a05fc63f8c7118d2171c3c08865009625d464185e118ee250424d8b9907be31ea025c17f242242644a888b3125a012c14487810b8e260c30083cf0afe166c2cc874b18ea321424b846308ea31ea4bac7d90fa61a9c3548c81127f076ca3c486582fe484484c89510b8e1f643eb87d5166a31d42cd86010d4e164c2db8c810d521a6c6414285834a0c5c18882b502fe1f5c3ea8285127e31fc6388c69190e171c43285e521322cd43ba876d12a231d4252877722ce31ea49fc7d90a461f5c18e85190a221f5449f8d1f19b6349c01f85e50db62cd43ba85bb1a2a12946928b931a3625d442f493f808224fc2f28d8919de219445a82bd1726353c03183cf07ee118c6be847708ea2f4a5c9c3ef055524fe02087d90fae1f5459a85930b2a16ec49f8b9318021dd42528bfe980333bc6d08787268d2ffe2e380410fae14643ea851f09761db43bb93470c0a337c6768ce512ea254a5c9c93f0fae1f546c48d471b0e1dd4011805f094a217c6ba8975a1ba497249fc7d70faa24fc6c48d470eea0fb42528d74927f1f5c3ea83f707de353c6a288ad894a1dd2142c1a5062e0c4415a817f0fae1f544568b35050a30045ff8b1d17e21dd458f848d127e0f8c1f78d40927f2e6463b4285850a1f5c3ea8b93127e31fc6388c8718ea0a1c3b6859b0eee235249fcb93127e25d25c9c7d70faa339c6778ce119be2c7c3ba876d091a1ddc1dd922b160124fe1438b93127e21946ac4b938fae1f5445988b505020af4909805f091a008c3ba8d4e92eb1f5c3ea8d1f1a2e349c68a876d0b36008c3bb8972915b0a140d2831706220ad40bf87d50b7e22b468f8c7119b6345c69383e312ea217415e917512b20eec9069137091a346c692879b0edd25d61f18062915b06940bf89750bbe36246438cef1ac20f8c456886492eb0a140d2831706220ad40bf85eb12ea0a1c6348ce719c233ac1f18967195525d62df81a502fe146428f815f116622d414082bd120a25d424684b9181a35646708c7723ca331c90983cf07de2e4c6a04c0d82fe0eec1e78b9907c6339c58e91e508c611dc6664b99879e05fc63f8c6907aa479463a8c67172711dc231497582fe16fc0af909912a222cc4698587034a1f643e987d50ede1ddc5c98b9903c207ec103867112ea309c63f8c8319022e7e2cb86a90c0125d62df817f12ea31fc9188c8092eb161c2df8975181a0b5a5c9c5bf02fe35645c991371ac61e5c6af4b9398ee0fdc5c98d5497331f543b7877702fe16fc0af909912a222d415e88b311a60a042c381a5173e2e643538211184a309c63f83db18f1309e0bf83e305ae2c7411c91ce984b05fc3048c7f05ae017c606c2390036054a5cfcc6919ce0f8c89b8cf10f2e33b25cccb99079e44aa5ccc7d50ede1ddc3e98b99173e320c6c283e324260b645ef838d17c12e7e3ea876f173e2fcc6068be0973f1a145f34b998faa1dbc5cc8b9f181b125460687a1182735d41f18c7a981b362c1f18c8a9817358c602cd5107ae322a600cc871ac20f5c6a74bff98e2345c1eb8d1497f71f4c3ea8579105d2fd66898cdd1a5a250469d4bf197da31ec6aa83d71a892fb65f68c7507c235025f6c3d307da31da5edc4790e452f4e66a825b1b412ec658f8bd319b6345c6618d250516126c1258bb097a71e041448bd319da32fc670859904961b4491d8f1897a71e0443288b3125a2f4c24d8d5f04b6331a5e9c2890fa647945f88bb10e961bac6694bc98b7a44ca5ddcd3f0f0236925dcc77f0f1634ea5cbcb9707b60f9c6a04b979aa60f546a14b938f42358a5c4c5e5096a1dd25bfcd2d009e344a5bdcd19009e354a5bbc7810efe34c25bac7a11b152ce62ef86a4966b1f643eb85bd0b25167e2cf8467083e0e4258fc5c50b8e345a58ecd591a8e0f5c63f4b1b8b3616646a64b17887e190c8744b018b360f548ea4adf88ce169437f43bd8b8e1812026c04d09360ef24c7c24b10952526355862b039a193a483c54121ca1222314c5c70c5123461a8852d2b09233e34291448f4f0d3c2a991548e9f0d8c7e1412b8c4a04ac2ec86208dfb0cfc29f91888d8f23944758651911a4254470898f19fd160e16494ae8963008c2d08396879700ac2d38138875b0cec85393e10d3d0e3e3cf87a50ca21e943cf838f07960eb47f143cb879611cc1f992ad1c350f2e7ee83ada55a11ca1c7c7a50f3e) (ReplayFast.packedGroup 6 0x353c36d8d408aff166c2cb8d511a921b2449f407587c6010c0bf804b08361ddc432878b0f021e1c04487d70fa61c9413a85bb0e46117403a8cc31a2a007c3f2929680eb0f8c02184830eee05fc03a857f043615e48db40758b8a1ddc3ea8bbb095201d43b7457f89061ddc5fd40898fae1f5458d8d7b1b42368c69284a90fce01043b58d9b0bca357c0448d6c883721942bf8bb108362f5c5db878b0f0e35ea5dbc8650afe2ec420d8bd717a20f8c0bf8bb71912007465585970b32363c6139306995700744b94bd797a211fc5eb4c89991216646534c8982fe21942bf8bb108362f445db83e324860ef25dbcbb7003a324a5dbcbb712e6076c2cc918b1a492f461f1804302fe2f4468d8cc30f16007c9608bb7184f0af449f89590d4e18225e8c3e3008605fc5e888f791ee017a5ebc3b30bda10242314bb79a42165c4b9441b8afe2ec41f180430b7a21940bf87d70fa6106c5db8d2508ea1c8c3d68d28976f2cd42df9137237a254220dcbb10afe2cd42de88650fae1f4c5db85df083611d45eac79b0e45106e0bf841a97a3007400f8c8c88370f8c59a85bf083635ac4b38cb688370f8c20d8951226e366c9648ca6976f15fc5d883e300860ecc59a85bf0bda21940bf87d50bd62edc5e88da1226e254484c815d03c208743504bd18b7a1f5c3e984750e461eb46d24bb787c6010c3ea878113061a9c35081fb12592ec62bf85bd10ca012c3eb87d318e22ec45db84750e461eb46454bb7809e2cd40bf8309062e32142cc8787184e118c22e847718ce4d2c12591cf042208345db8c870ee61b4491d4bb78fa61f5439785df0952320c4ba8bd5176e2f5c1c68bd0984f013c1e780d318f2321c9a685df19052ec659a817f18f60f7c9378c870bbe255e641896718c915fe59a85bd10ca1f64291831d0a320c4428883170afe31c463b86db0bc20adc6438c830f020a244ba8c8b17ce2cd42df817f04221b248e78c8104722e7c7b189568aff309c2bf8d5b127e1b246b1457f984e21942bf85bd0fb2148c18e85190a221b6c5d88bc903b624fc8e786c904722eec694895d1b492f2669080611aee01041fb8982976314642de85110fb2148c18e86db06120c5c5e483f908c611d49a591cf03b634845d88060984f05fc432857f009632240298c27166a178428c85bd0a221f64291831d0db6165c2df8cab0f0230a43008d1b12b20fdc9144cab8b2e349c6ce8d7d00820fdc31481e9197532262cb817f10ca15fc59a85bf1a2e30a46b085df1aba32244a89099246a32d2644cb350b7e165c6148d610bbe35749938b9f079e0fdc3c384631aaa11d46af4c298f02483c8d3457f966a0e2c353893f1802345c6ad80410b2e1aa46ae85df1ac2034c1e783f708c615fc23b8475198e252c6af4c01966a16f43ec8523063a146428886db0bc230046ce86a900c1300659a85e1071630046c68d230b2e010406983cf07ee118c2bf8bc908ea33444a58d9a98031aa43568d689763333c4a58d8e90ff0fdc983486598e6344c4328d2b166a2ec469685db0bc234cc69b8c01166a178469b85db1a6621fc4a89099246a32c2613c4a707f20f1a612c7d30eee1de45bb8d3908ea543a43fcb350bb634cc43f83f51a5d2ec65d881a51a6530366988bfb1a7d2ec66398d1307c62ec443f841b12a12fd600e805c90ff4c9c69a893f0d9234fa432cd1310ca34b40d28d330b3631cc1eb85d3004601040bf887f17631a9c49f8d350d5e34ba432c7d90fae219469985b129852196689804b18e601044328d3b0ba205fc1f78bb10bc234dc5fa8f9718031a9c354893f1a692fd61f78023008248025d8c5d118e6008c0bf87d90fae164c2db81411a6a2fd44a990dd239a34ba432c17f0fb2148c3eb831d0a3214443ea8989096a179436d83cf0eea1dac2ca861705061ddc46a8d32809705fc1888317056a06940258c731a2634cc66e80410b8e219469d8c01181a34ac612859b0fae1f547cb86050d4e1ddc49f8971176234d2612c959057a2e4a606cc73034a34cc60080410fb2148c18e85190a2216f436d8d2d181a25448ba8f98981b2cd42ef8d370a3214443ec8523063a16f436d8d2d18e606946998c010b8e05fc3eb87d3184a34e4606813b03b61c9469a8777246130962cc934d1a5d30368e785190a221f64291831d0b7a1b6c69683090fa60c5c8c58cc5003e4c74698879b08ea4f42600c3ef07c634ac69685e5166921960258c731a26010466e81a51a6605fc1848317242222d484c82bd12a2219460083cf07ee0fbc1f18d311a5634b45e491cf2aa6118a600d34f1a72462c9608cc497eb1f5c3e9859b07de18149a787770e4a34e2432c1a5009634cc689817f19ba484484c8951115e43742e38c730422076c69a8c9505ae34ac5fa83cf07ee0f8c2318d311a5a11d44328d391a6e1de45cf4bf58b2e344c66e92112132254439785c717ea180c4328bb18d5234da16bc01d0b2e4c02142c4270729012e0d2817f050a012c16b8d1f0082469c45a82bd1762351c011805f17ff0fa46b34bb1834a347c3eb87d30b7a083c8e7823912ba1ddc3be87831b0e35d43a5c4750e450b5e142831706220ad43a582d7127e2ec466d8d2105161aa45324bb185ae24fc3c085c3009605fc02091a7116a426415e8951173e257411c8bb1172635225d8c20f239d0b5e3c0804b02fe)))) (q (q (ReplayFast.packedGroup 6 0x22b41e7804b18fe31d448192252216118c49f85f50b2e16642f885f319023214332871916d924fe4598c750b7a2cd42f08c830a3214443ec8523063a1b6c64388ad18fe31e41e7846308ba2cd42df804b244a08e41f88c7b08ea32143bc86d10dfe25dc41e862b19e63202496cc710bc2320c643831b06220c5c0298c69057e07e4632829503d22e72459c8b307ce0fbc63c48b3915a2ffc63f48ad8b62022243fc7d70faa17944564865807e2e4a3f3c02323991f963ec87d72a991c9625485ea809706640254601a1a208322f5c7d70faa179c1598774834716642e291d51f2e44dc3bb86a71819012e0d1804a8b031f5c3ea87a9055512c63eb87d5287504f63eb87d302790b5663c83f118f50aae2f284a50ed5086e3c29166841b166c1f79296834b0fbc6a1415d8b3235b20a1c7d70fa609b43da8724827f43441de413d84da1c9203ac387236d012e18883170096219403a815d034a347c106877704360adc6c482ab1ab204f401b813f09620b54666413f82fe36248d388b5057a148c28881db1942007409f8435221504fe1e79306827b086c6c482890fb2148c3eb85110faa351c09f8211027a076c0fd85931b0610dc65085e1084e2e6c6c28be50d0a2f8a09fc02300a605fc6c491a7116a0af43bb80410fae1f4c2588ccd12960b5402f8d87002204fc0a183ed0e5635d426f80ea896302548c587c5094e516a16ac94b12ba361c11c92a4855705fc4328075034a347c0ae804b041a086c6c491a7116a0af402083b305aa351c58e82aa85ab069403a815d0096219468f820d04360ecc3ea8b350bd60b5425881fb0d4112c66c4877712590b566c48777042224b2122c6bd127d086e28c82450a221f64291831d0db6356410d83e10961086e16a8d47166a177c6c28519048a14443ec8523063a1b6c6ac817f04350b56122838b004618042c0879b1aea4c1c42f90dd0fca360c2d082d48fcb1f643e981db0cee462c20b90af199916061c586010b02360c10e893e8c030f3c4c48b1c8b03361c2d282d489632dd46ba42d580463284213839511f6219c9834245808205fc3eb87d50b0e16dc2dd81430b7a05046c18d871a8e008c2588d59163a174c16a815f05061dd424684a9048a35d2258cd471b0e1ddc020817f0fae1f544c484b5079e1dd414182d502be16044c78ccd012a102c27580c285ab22bc86e92c50962333422e91b8841b06940ae807510ca012c0bf87d90fae1f5416a820d0b2616542db85bb027a360c6c38601096a1daa300cd1f06221f4c18b82b71b12174414491a70efa1b4443b8bf916e618fc2c2420d834a01d416a8b351a8e347c0ae886502fe0c443e983171ab22c742bf82b71b12083414491a70b6e16ec0a088af1b06361c86e877d09622fe437b8bb28aff1f5c3ea876b0eda123414182d685ab057403a81a502fe161c10685e50bbe35646c28ca12592359a10dc9671971083603a81a51a3e0574432817f06220c5c15b8d890512469c45988d3041a086c6c591b71ace2fa43eb87d30efa1e0c6c38d750e46139c23a841b07d2351a106c17f0fae1f4c3ea893f1b0608343be8d8b1b0e20c416a8724841b1f4c3ea8bf717f219145b98d8b041a20c220dca5b059229b216bcf890df5057603a81a518fd034e254876a81131f643eb94c280eb2194025841b00ea31c463a8089008e3192044c08918ee171c0bf87d70faa034c4a890990ee6057c64382831711034e0448c7700a6166c2e3817f083231ec253815d190e1e040698601079e25d47ca8c8282bb1f5c3ea85e513121dac1e787770c0902262cd85c702fe013c1ea80d3190e022420c8f97226e31ec4ba8c85191612a48a78c828113166c1ea804f01a6321c2e387d512a242648ba815d02be0eec0f08283091a48bc4ab4075883621940bf807501120b5c011859b12e50b5e1f180430b8a345416b8d4f0fca15fc30447e587c6010c2e287d512a242648ba815d02be0eec0f08283091a48bc6a5896719650b5e8d391910fc9022603a841b10ca012c0bf80891a2a010416b91a7213225443f283f51a851f962e389830aff48c4353893f1a910b5e6a087d70faa353c3f284b50bca26242ca8775079e0a0c46a408980ea2194025817f0b360fbc044857f05ae43744a98605077a2c7c8a08d2685af05fc025886500ea02242bf83ef0b364a5c22e82d7057a256430283bd0b02349458d898f19850b5e0bf886500ea02241f782d70fce34949628cc285af166c01183ef072a105c94b845d02fe012c4328075011215fc3ec87d30066025458d804110fe235414180c3028204ec33b8bb11ab60b5c64c4bb18fb2148c18e85190a22516c36d84a71af92c6e04a80330fb2148c18e85190a22345c69386db0282030a2bfc3ef0b360c4418b872f0b860adc302895312a2437484c91a71a2e3494029925d258a346c66184a7223102261f7859b02fe02242e192430c0902262dd83ef0b361f6429187d7063a146428880890b261b6c2df860512b20af458d408987de166c01187d70fa6345c6b083bd12a6256486e82bd252e21fc22e8bd51aa901d620d8865009605fc3eb87d30faa1ddc3c587810f0e02242dd87230e4a117413a84830afe01d43f283ef252e23c447d909910ce2c6c254876f0ed60a0c2df85e5285e345a58dcd270fcf01045c947e58fb2148c18e85190a22) (q (ReplayFast.packedGroup 6 0x25d43008d67083e2d4c5aa8395169e18ec2c988f10d5616fc84c8d85107a466c2ef8d1f1b121cfc78c460192ea09143c0804b0c02107c3578b4e8c03171412285a1034600b43c0813d00961f643eb87d30faa180464d86a9084e0a146b58b5316aa23c486e863b0b26254c41e85df16021cc46b74975848a068c016813d0d4e18041228781076604f40258bf71acd18062d085c50c06254c86e91cd09070a1464d424583461e0409e87d90fae1f4c1228d690b6e19bc3538bd11ace17147cf845d08d211b46b28d6d08031c8c3d68d72848b068c0508781076604f402587d90fae091424184010b7625d43bb8601164e11a45ce8b3e964f1f643eb87d31aee35d4337860b0b25180629185190a22147c2e282671e8a3272200c1a30142091424183b3027a012c30085ed08022cfc234846d1af518060d180a1048a120c3c0813d00962d6a122c1a30f0204f40258601164e09145adcb5b194e11b459f8ca30fb21f5c3e985b71942164c306866e96b7012c92c42458f02180459381a3009617145ad8421213e2d2c356846d1b3609146c74b5b8346180459385ed076604f40258ca708da101459f4b278fae1f4c2dd87230eee1eb43d88d8b1e8a32a2300c1a301421e0409e85110a3e12242dd8601009604f45fd8b2716b613ac59e4bfb89ba2cf2593c04b164e2d5c3ea873716bd2fe65aa873716992c9e2dd87d90fa62c9c5dbc1db0ced2c9e3ea8d83223a0182300c45d0fb21f4c3ea85c51f3e1a9c3378d990f5a10661c4883083471e04025860124b21804025841922fe147c2888b2709021e041d9813d176e068c5fbc41f080a2cea5b4c5c50d5e3e5a0d1c04b16d2012c8bf8ca7176e130c22e813d18c6068c6504bb780662edc2d8813d00961f643eb87d30faa107c59d8b5509d61374273859316a22d342ec860d0e6e20bc6d24601809610648bf851f0a222c9c2408781027a18046b385b117ee35a45fc842719352fe63ec87d70fa61f5459d84eb09ce164c6b98bd78c1a20ba300c04b083245fc6b6851f0a222c9c2408781027a17145eb8d691936169421382851676437427584e712a64d6c6b99137070a34ba0d1c60103452c9e025841900661e041d9813d164e326c5fc84051676109c99a8d6897f3012c8bf8d6d027a1f643eb87d30b622fdc6b4842717ca2f8a5fbc5b117d31f643e98bd10cdd2f965a98b4b0b261bb43078b5097c71f4c59f8b4708ce1bb46b28b450f6e35ca142c02905092f5e0258d0497a31b146b94b2788322c9c20f842117a12f563628ca897a300cc5dbc04b266a328a5cfc3b308092da659985b719452c9e025878113f910663c083b3027a012c6648b9f16762c9c20c8b4b0806012c3e98b530286334c3768b510f76335a593ccc9173e1e0409e804b0a22147c24484830b762da45938ccc973f10846464b698f621f5459d8b5116aa13745a6911d0e6e3352593c7d90fa61714646909f0d4e1abc3378cce88331e046648b270832332c3eb87d316d21c8c3d68cd696d333241d9813d00961f643eb83090fa60c5c669827b1712164c6338405191a4b242eb8cd0964f012c18485110fa60c5c28f85b70b76517c6678cd30912107c5a58b530dee2c9a20cccc5076604f402583090fa60c5c2618483083216ec2d8945f19a610045c4441989860ecc3ec87d70a32147c20c84b719aa124c3c18b4116d22e76aba85928833106424a8b9d197e174c05e8cc28833130c1d987d90fae146428f8b9f097202f46618bb70df63334482895908312ede3ec87d7176317642c94b9f9682164c2ec8400973b1f5c3ea848d092a32fc05e8cc3009e0ee47c98905050625643ba84190bb233324bac5bb12e92e6e13684830e55232624988c9266129361258a4c80eb1eec03a4b938fae1f542f382a50ed92e265a38b3f0dee2c92598cd1f0e5e0c4418b8d33056e061c1448b3096eb1f643ea94a096e7062c6944b3380664aca58fcd350326320258dc3891069260e6c587791b4525de0c391a692eb012c3eb87d322fe120c391497398421a1460d4957905e322a332c60f0b2504f61e78665221604f44ab83dd07ae350a4abcc7907a231d209ec3cf0cca442c09e8c771a820fa46a94665879e199423187818a4614442184665827a255c5f8878100960f3c33286250f6e302a4abc9570f0204f4882895f92be31dc6a983f31aa9255e3c083cf0096255c332862492bf257c63c83d918f5257e1ee83e11ac9199602585230a221994481843092af1e0409e804b0a22147c4ab922521422fc24abc3090a220c5c28f8719090a1ef413d46658a46144433284348f031e0409e88b398fe35641ee8d668f0304f42f8d18718f20f8c6a9413d8be222cc45683cf027a351c2fad10b02bb012c291851119e610d209ec8b3079e0fd41fb815d027a17d40c5878121f234523c0c5bd0fca346209ec77705562cd44ab87810ef2309409e8d6c92af146428887d90a460c742de86db1add0aae3bb87d70faa35144ab82ab1a9d255e3bb87810ef234ac09e8d4c8beb350c59a85e11ad62cd42df804b0bea2e7c2f945f5a216105c0258903038e254c4af85f50c9f18ac354864e8beb012c2f9ccf31ad1057645983cf0fb2148c18e85190a2216542fa85f30fca1b6c68c8d4300960c4418b922508c60574136871908ea0adc6988d7d127f0a2459945f19166) (ReplayFast.packedGroup 6 0x45bc47888fb21ba4264433895305de2d54341859b05de00b41c9813d029634842e38041077a057c141873910fe01820a5c59b05de00b41c9813d0fca16ec6c7934f00c21c940a542ef805a0e4c09f8781027a012c0c9818b0c0234d469081430b0201544d38d8f00c236342e187790d5a17fa142c02d115a0e4c3c0813d00962cec3008d83031643e4690402d8f0200b414286011ab50a160168d41050a35642cd813f072610143c0813d00961f643e987d5083e1f9c60a8b3b11e243740c9818b12a634b468b81430d4a357c6ae862b0b8251944444285872600b46a08023027e04f42d885a51ab6168420f839511ea258414281c705de1cc46ae42ef8d5648f2142c02d1a8204fc2d28d5b083e0e4c011813d0b420e5447890990b62012c3ec87d705de164c2ec85dd050a358468b8d5f12ee09b469645a5805a22b43c0866f0d8a358a1c9c393005a22b463b4393805a31dc3c083930c0232022cfc6011a91120e3008d8288db167c3c290dd12a64592213cd250a22147c2408d1b08ce2e6461e4393872604fc09e804b0fb21f5c63f8c8318ea17842c985bb190a109c63186af0b2e3e1c86e89530bfe171c6388055134d109e3bc87850f0e321c63d858118e50e4e09f813d18fe31d46318f8711ea246435588c8850b16fc2eb85d91aba358431586d11079050e02587d70fa616ec8bf81428437489c868821a82972194674413f8f0204fc3008d68827f350c0168d53115a359c2cd813d072635b40a58483084e34bc0168d53115a359c1c98d6d0296350c2cd813d0fb21f542f086bf08da1a9c34e81f71936346409f828488db00b46a988ad1ace109c69786bf072635b40a58d430b3604f42368608884f00b46a988ad1ace0e4c6b6814b1a8604f402584271a32436c02a82a51ade16944d38d6a8b4b170c368859b0c56222495a8952884f00b46a988ad1ace0e4c6b6814b084e350a241cd6b08da2222213c8ad1ace166c09e842708db254c86e8482884f2c041de4393805a354c4568d671a86012c3ec85230fae0c7428c85110fa616ec8bf87e50db6164c2df85e11ad61aa41c9814382862e6a1c9cd6f1a32166c6978189185231e20a5c7790f0e1e146b78d2f0b023592016c39319361e040168975072616946b3864f1ada18043608d690b36171409e804b0fb21f5414290dd12a6109c0a5826b1a5e06243c38d1911121a946b544278b360a1486e89532212109c6b685110fa6147c664848908da2e14620863f1222191437285fe8d83071c4ba83930b4a359c2cd813d1ad21b046b5862b0d52326c21390d905091b061c985a51ace00b43ec87d5164d193e2cd813d0fb21f543008d691936109c14288f512c21b040e3864f1ad62c9e3528d191603062c63c46c180964bec69786bf832631e22d2c3930f0216c45f485b1072625d43c083b3027a1f643eb8d690b4a35ac2e5862b0b2617642ee8d6f1a322dec64d85a10faa109c14288f122ea20f437d92570da21ccc39e8d651ada1ec462345a58726169435f8d728b4b1f642eb87d50d350e4e3ec87d5072616942eb86c10d3516964ba85a5083e10843c08601194526663dd88308b4b1e0409e83b30b491a960fb85e30d491a0e3c0860087271e041c986830c023632341c683072625d40168781027a168420f8c8300460e5447890dd22ea254c4cc86cb1b3d266664183b30faa361420285c50326062c8b28c17262234dc69187770e6e2e4c6ce4683872625d43c0866f1b1a168409e8ca500520a1447d88671906010c02d466f8fb21f4c34143938f0218043c08975072619ba10ac215106519be4ba8781076604f4337841f0b4919be4ba8781076604f465184210b4b101460743938fb21f5c2d885930b6204f43ec87d70fa617744cc866f1602348474388ff21ba328c01484210726303c1ca860f08ba16943918d8e9603107c3558c38933316c409e87d90fae1a9c122841f08422f5465149758f021f643e989751a8e16c44cc8d490cde1b146a8499992ea351c6a187d90faa266435386ab2382352a398c7d90fae1cc24ccc9751a8e16c46a18781027a1f643eb8665048b30e41228c0e92eb350c3c0813d1966068c48089190c0235243578c971193109422346018fb21f4c30041a380923e62016c02d0f021f643e981a31a9218062db8bb6834700b46a18781027a012c0d186651675068e5cf802d027a012c3ec87d70b622cf40d18bb11a9d068e2d8802d1a86012c3ec87d7034618043558d4b0e63175c2c941a3809600b42d88d430f020ecc0d18665884a325a300c2450cca2db2122c60d0b25068e3bb872f0fb21f5c28c87d30faa147c5fc8593096e13845eb8d50805b1e0409e804b0fb21f5c3e987d5034600b412285a10c0216c4464841f16762d4c5aa83950b2623c42df860f0bae17643068b51169e1aac31d8d9d0e6220f2464c6010b6209142d081a3005a1e0409e804b12ea232422e839711f6219c4cc8c7891931f5c3e987230e561ddc3d887990f6608e46b28d6f1a5e11a4464497581421f643eb85110fa6147c2448d6d17c611b45f28b650c86164c3068b628c0309140d1802d01421e0409e804b0a221f4c28f86010b7612244ba85c5160235b42368b651696190c7cf4b01a39a43445b449759ace361c20f846d1695180612285a1034600b43c0813d00961f643eb87d30faa))) (q (ReplayFast.packedGroup 6 0x53ec92d4b53869e51821eac3d51cc52d4695d92a6969f0cfc8b44b1d972e2c7211fc331047d2d36194922296970ca48ae4b3f89f6127259ac52f064e1e9a4bac52d12e92cce1aa8b31819e50c2593c54f162d2c7e296832923b52c061f18e30934f1edc3d29368934b203c9b049798186041a4bac3290f4d25868a8837692af545c49c492186da4a7247dc5cf231923c638988251f5523b633191a4919319848d248ad8de642da44bc3430cc61fb2432d4b1124211c217dc97d13460bec476483da1464bf2362c3510d891f9e1a281068f0b053c13e47818a8e4c6a398c33f04f51c96115836728891b9637686be8d8b0c8ca6494ce8d830b2c0ab8fc48d7f0ca483c46a5a1760402341c22b05ba0d7c15a468186b63cea339c35126d919be063872f0979199649c90952205193e1b393cc8ad3450c2b446098a7e1574409857a8c031e5c4a3404d8b9e01322fad02307c20fdc1f6902487a70f4c1ef8e348be7154c1aa88968b770fbca1145b187ea38ba2d2c3e507a638ea2d0c9a52709167e1a883768b370cd4446909528024d8a241c6e301422242236c181021d109e1fa859b00460e548c9839288033e1c1f391e887f3161c2c68672872f169c017868115bd0e4e01e83f500b904fe01f813e85df010c155c0212659080e2ce8602827f0084984413d80ca47fa055c3330c8a14b43f040618f0e056a025d0df1ed214fc092402d805e0e5a004c02d00121174155400980c20e4c69782031aca00b459a813d0012359c45685d90bba012a004c061072634bc1018d65005a2cd409e80091ad617842f185df0097354c5bd93311add0026030804b027e45fc66482ef005a489411c813d19e6326c6b480251112254c4ac910f057a02ac004805b18f104fe03082ef040635940168b350096489411c813d1ada166409f8d6b07f222242f943f980c200b459a804b244a08e410182ef1ada16642f6895312f21bfc3688d6f0bca10242fa43938406012c01692250b7a144428f826d16661214155413f8bc2178c2ef8d5316f604fc6b742ef840601846b2802d166a012c91283931a5e09b46b687850ef60bba1c9c7830f160bbe6b785d91acd0a163ac84b6848b34fc3c58d8a842b146428f84b718e2321c63b8c7b0512124c5ec420380c208541018d6c842b018401685bd0fae1f4c23a84008407080c016804b244a0c2418b86e304f611dc155420380ea01846b9415d96ee2ee46be4151866a418a0a5c2e11fd1050e6ae8d9d092635e209fc6d124ae46b437f4061809600b4030813f028633cc6ad4143828600b42fa815d07f205446cb414380c204fc01685bd00961f64291831d0a3214442fa8cf31ab6320469a88ad0fca1b6c1fc8d8318022f22030c13f005a2cd402583b30bea05746798d971902328c0a18d3500c236349648b1f030e360c2ee8d2080c334d46408311062e175c2f185df1b0654dc69082b700c2064ca8f4143827e00b40258cf3194600740ae8d970bea2cd42df813d02a20ffc6c181431b1a178c690818b2319050e025802d19e604fc1018ca280eb15e403a413f827e00b459a85bd027a1f643eb815d0286175c6318c83084a1aac1224143805a05746cb85f5027e050c14282150296102210ac4e70811052e3e987d509d6255a0a1c02d02ba365c02585f5027e48942de87d90a460c7428c85110fca1b6c1fc8c7118f605446318c7f18e63fa42128bb903122d4209fc02d0096240c10b8215009600b49128239166a17d40ae8d9702a204fc3558143081217840a541438bae17642ee8d9d1af234dc691878312b904fe10a802d02ba365c0a8804b0bea04fc59a85bd0a3214443e987d505de183c0a184190af50bbe3ec8523063a146428884090fca1b6c5988d88827f0854025802d244a16f43ec8523063a146428887d30faa17b409f840905de1b6c2bd815d0712365c41881511fd10bbe28c802d0b7a14443ec8523063a17b410a84090db61abc31c804b244a1f4c3ea84351b2e05447f4882f28360bba0a8c02d0b7a00dc02585110a3e054210ac02d166a012c3e987d5027e0ffc1fc82150bc60a140ae8d972a6e139c417839305de2dcc6c543938d5e362a177cb4f084a32a2155c15d1b2d0a16016804b042e240a10ac02d027e0fe41ff86390096240c3e987d502ba365ca9b84e70296050c10a86cc82971abc3558d8482871f543e9882f1952109461c413f8bea00b609e804b027e1e041c9802d115a052c0a1927b0bd201543f285950b76269c87c83cd0816129427284c3050a1abc17782ab04163152177c41f15210a166a38d871b0a3624011841f072a18ac2e486d1221224420a1c14b005a22b409f87810286351c20f82850fb21f5c3ea85e10b26431c3618d8a850b32e468f831b062236140fc81e91751050e0a58393027e04f435781431a2a171c0c58041264e254484c815f0cca0a0c01688ad0f0204f402587d516762d5420584c310fe0aac6a78b510e8a13945a64143827e052c357802d07261e0409e841f0fce43744a99327050a064c68981431a4a0bbc8b2846d0ef2346c2c08d2685df170c2e08d271a4616042134285827a0e4c0a5813f0d5e1f9c86e8953264e107c3c0804b169e3e5c2e08bd2829704fc0a586831a921084651414b8f02167c01688ad0f02120c1c98023005a22b409f828508161e0402587d50b36) (q (ReplayFast.packedGroup 6 0x45c178416581f2362c082c3f7191503e63ec87d700c316bc2c9405f80aa0b0402f8d8b02ca30a40308c0d00aa1f5c3e989fb05be510c6d18a8d21862a2a030c05500be362c2c08d810bca1f643eb8593191616bc1f68d5080bf322c4c48cf100aa16046c080091a2200840c8803f07ee017c42e909900c21ddc5c984b11a520a0ca69406180aa16046c0898919e20024688802107ee064401f805f057a25642ce83bd21f234a202ac0091a2234fc645818d00aa018407c81051b1616740b582451ac621fc4c48d8119e20fdc01f813f268e0af46948959236a18142e081f71b3d091600493571a2105ae0048d11020a362c03080f9191605ac87c93571ac505ae0828da502d61f046c58d3f00123444645818d1a5206ac4bb8c15115e0fbc8838d511bf2081e9618cd682d704146c5806101f2322c0048d1102d64d5c6b1828b048a1f9486d892b1b0216cc0fb820707ee36646cf86a9185d0a2e07c8d3f00123444645818d1a5206ac49f424582d604146c5806101f2322c69f85e90fca12b42dc8cf11aa20a2c1f78bdc82d704146c5806101f234fc0048d111916063418483171b4609e41248bc317662ca41f183f7051606ac6b18d81184a33c2082c06101f234fc0048d11191606341848317020a36040b58da5048a368c13c87c304921b445e1895d072e0f846948d511ac616bc3f2424582d636946458d3f020a36040048d11031a00843ec87d70b5a164c04485dd1ac64c14694416b80c21f643eb85d9185202e42c9410580c204146d287a51851041603080551a7e00246888c8b031a00843ec83170a3e04143d88da324d6228484c89771a5217747b9817a820b34fc61e806101f200243ec87d706120c5c5ad827917862ecc144828b1a5233c42ee84ad0b26358c2d78c0481f334fc3bb80f9185236943be87831b462d6c6c040f98eee34fc00487d706121f4c3ea83171b1609143c38bbb1b02368c3b686270b0e11e2030c10502d6358c96880f91b1601841228bbb094a3602030cc8b01f2362c082816b1ac61f940048d111a7e00840c6828300c2368c2dc8d5107de4b4424685e906221f4c3ea8317056633c415c813f094a1d744318d81186a30cc46990ff05b22f2426b42b3931212b43e38a8a81f304140b58d630fca17a402a8d3f00123444645818d00420c4418b85ad0b5e368c6a8926b1152442492e8d8101f212b415c416b820a1f643eb816b1b1617742c9819f063905ae1d981051a7e00246888c8b031a00843eb851906221f5418b851f07c616740b58cf1057204fc9ab885f0eee441c4c28c27026d05ae0048d11191604141598bbb26ad04161418d3f00123444645818d00420c443ea83171a520adc15a89891ac63c6445788b5220e0af4935930b1b46360461384a9026e44742ce8d8a80ab34fc0048d111916063401083110faa0c5c082828302d6015469482b501c6014c6b18f19115e22d488382bd24d64c2c6d18d81223a309ca4f8d8a80ab041469f80091a22322c0c680210fb21f5c0b3805502e6358c2c9831d1b160f8c2e2918c863b34fc0048d111916063418483170b5a16bca948da3180a08361248b2482d70c4418b82b700a20ae2082cd3f00123444645818d0fb21f5c28c851f020a01540288d6319e208346d284c10516126c5978bd902d630141f185930b5e362a106c0551ac6322c0048d110fb21f5c3ea85e70b261db405c877726ae362a082c03b1a7e1f64291831d0a3214446948c411b4a04146b1805310fe12c436d8cf11b0202e43e485b9050e362c89d8d50820b31046d28d291a7e00246888c8b031a1f643ea820d116a04140f08cbd03d22ce46cf420d9a52174c6208da51a7e00246888c8b031a00843eb87d5057a44249858d81041a368c93588a1213204149288cf1095232f43ba81e90bbe367a106c7d30faa1e6c3139247185211746a8820d1b15310669f80091a22322c0c680211a5200ec93a877280b30af402c40d38fae0c443ea8317056e0ad42ec80d296b700243eb83090fa60c5c5ad4c3d801234443eb87d3047209246d187b128852d6e2d68b5b288530e63be8289176530a63eb87d5282911e68e5847904ed309e0048d110fa608e412482471b46335c3cd8422984b17a425649718bbe1f5c3ea89710eea12341dd83df071e362a60bc5d90afd305618883170e5e0adc8b94c0d801234443ec87d7191606440c18d8b1a52177499d85930b5e35446b983e9086f35446cc80091a220c6c29183090a2232a40ef8437039a4b1a605d3cb020510ae1a2854b258610ac3f94c0186260c1c13b4bfb8c4a176405c862097f319d42da843097ef1f4c3ea87b7106126663e987d513312fa64fc8a09059e27d2502ca0122b228125f2d52714ed039e00880e697c70b3417c4bdb869e46ba5ebc2d305f12f5619190c897a70c9c2c14bd18e6e446a5e4c52d2a492ee61a8855116952ede297937322a22ea2337d0911126422c337911a969714b45a54bb18aba20125d4c3270b3d2e7e1b3880a973b20949b04b9b8a5e15ba14dc22505352dde1af8b7697330b748914b978aa24302467c35b119d2e1640a892296f720949b34b7785ba4ae25b9d3ff030606447f54b6d8326063c7024b6986c2201a5b2c0091a0633e42338d0c90a7214c3f045b187b616c25b1d0c512692d6e5ed827687ab38e41ea8e4696ab) (ReplayFast.packedGroup 6 0x1ab416c85c1070a080c021895312aa345c8838919054a44e469381c705ae4ad43158d210d9219d441a84170aca110a16bc7d50da21cd439f8d250f5e30d216ac0090316064467a428b84ce086c03a804f00aa050c06280090fa61f541458d0b1a460e142ce85c7008223540af8777213220c44a886a704050a2e133821b00ea013c00487d30faa1704145804105ae057c16a9099000a343c4a883850d5a1e8c99388310d923422145c21b0b82099c03a8143009e00243ec85230a221f4c67a8d1900421ab41018953220e44e40e38c931d960a2c69042d9801233d401085c10d5a364a16bc5c100121f54020815f213225449a782d5000a3434356921d264e342216ac5c102be42644a887d30faa167410188d505671a9c3bb8d1c84cf086c03a804f00aa050c062800918f231c46418c6d0d5a16740c2826718c90a963d184b08547002463687d90a4614443e98c63004e3b2c89c8c81038e0a2e3648bf90ce1099e0f480470c51086e02a8c7f00aa013c03a81431a3e03146c280091a0e060c010929b197101d6027805500ea086a0d2c1a507ea0f9c63a41a5834a31e2122c7d70fa616e43a540c58fa61f541c286c3106226643bb87af0f46031208bc0090b3a166468640c580121f54062895f0d42078408b824518ee31b463881851efd031600487d90faa178434e81e10436045c1228c8718da319463885c30b3a011c0c280c4848b09142ce802103220a2c4a88267213246c468c428b877a18142e18d2684cf25444ac9099057a46c41c98cae848b002467a8d0d1a1e062c8d89191269d045e0048d071a3e362465c85d1008e31fc0c18116843705ac6b38d7507e631fa0b5c2d507ea0fdc6b24143809e050c3618b748287086c353804f00aa05ac28c87d30faa147c1c290f9133220c43d184b70286354c6b28d6f092630620a1c51f0a3212dc3e987d51842307c5fe8c19071a050c3568d59092635d210dc04f00aa0e140b582c1033b013c004831b0a460c2428887d30faa308460f8c1b17fa1b249ea8b8106a210d45be8375181e542c472416ba1f205962f888b2822f49cc46f405580aa013a082cc5317561a14627405f92e62e9202ac7b9035242fa027cc0d009e017c6b18c8b07ba35ca027c04f1b1601540d48b3c809f017c6b180091a2216740b28d8107be013c6d284930efe045c47e404f80123444082804f1b3e017c6b181651b0201540b58b931a52017c6b1804f1b3e05946c083df12ce32f20b5c3df0b8a0024688859d0eee18144a89175076e32f2027c05f1ac605946c083df0b8a01540048d110fae14643ea851f009e34a42f1816b130a0a943ce87751916368c2468191262248ac4a6416b8fae1f6402f8d6302ca36040278d292336178c1ef85ed00aa0b0428c87d30a3e369425b84930efe30b461587bf0e2e1b8c38285b9177a308c6a8846508d225f41128c0d17b20b945a0404f87be0024688859d030a013c0b58da5261a48ac92b416b809e0024688818507be17142ce85df0afe1ddc1de88d512a20a0c8ba897082cb322c02a81650f522e4c694811700be358c0048d110b3a0f8c2bf85df1b3e4d346b94165822e017c6b180550a32147c6d28c8b07c6059467884c1093625045a0819d1a51059602f8d6319160f8c0048d110042369408b85c50b3a17b43e987d502ca34a412291d504061ddc4c1821b0d4e0a0c0b58f1905ae366445788770e6e1ccc8838585186e18fc89c424587c6010c0048d110042480210dc05f1ac60f8c0048d11004217142ce87d50436099c39d8245262245dc09a426785ae1cdc5f04245838e17b44c1877707c6002468880210b8a16743e9873b0e6a4c4447f8905220e4ad44ac81370c7e080c11c8d990d4e43b210dc7d30faa30dc39c8bde82d7002468887d90fae1f4c2d9947f0e46071c22e84751f3a35420b2c0091a22167402f8d6300aa1f54151819d07c617145a48b2d0e8a1ce49169310822f002468881058322322a02fcc0d00bd03e636885a70ef62b7c5e6897f0c26213c5e5864505e5017e3ec87d7020a017c6c585db00c1017e02f8d7307ea322a02fc0091a22167408280f91b02017c6d280550a46144408b8cf102d6059466b913308ee16d4103c435229505ae45091072132254c908934f1a52368c2dc87e482cb0024688802b0fae1f4c09b84590472368c3da91c6822f03e46c0810500be369402a80091a2212b4253858724ce44cc6d18cd7269e443422c4105820a32a46b98d51001234443ec85230a221f4c210843708624d0459d81c7043a2fe433b41059aa2322c1f48d7281f3017c6d2851906220c5c28f84c301f235440828cf10976125c9688d29057e0a545ec83ed1915041607c805f1b4a041492a8d8a820b00246888d510b5200bc02a87d70fa6170c3bf83eb0436099c8b38da319ae254c13790dd005a1174a7c843681f303e42ed8d8b020a017c07c85e90bb605940298d29022e322a0b2cda51b161dfc69484c30a320c4418b851f19e212ec15f8497052a2fbc44382070f7d03e6261805f1b4a002468885190a3e03e46c5859d02ca4c344a8909902d633c425d921125a234a20b5c05f01f2059402a80531916045c6808d28822f00246888da51b1616749868953220e008409b823912b20af44a890990b86130c02a80410872057c66b8283258600d439390f30f7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb409b845d04721cac2d98d5b239a354a0b5c59d0fae14643e9851f18ee321492691d50472254c86e9107005a48cc9a1845d0e5619e42d98797190212dc643864d092630b20b2c953261a35843cb898482b7002429185190a22147c67b8cf919f631b40c984c6827f43e406940f9807e034c07c90f90bda304c6aa40f987ee0f7c87c8c7681a700fc0b5808780aa00fc04385ed00124902043c00901a6021c67b40d38012063c0c48cf4811335b46978ce304b63322043c18f030a344a030cd31049235ea02ccd5f049234b201fc03f009e1b2c02a8009061214443e983170a3e01846398c6d00b231ec043862517f61eac6438279190a092404485dd2676188464085af090231d423380f9179d0226643800918da31cc188831718e20adc0c08b22810f016463d8c730d9600243eb830906221f4c18b819f010e32140ad861d04ee17642ed92c3056e2fb410a408798e231ec0048c6d18e61f643eb830906220c5c3718789049209e40438c870f3e17641338bc30b2616bc5f840878e5e0a2415b813f176501660048c6d18e60c2418b87b71f4e2d6c0cf8279190a31c4069824900b230e46434061807e013c365806107122fda030c03f009e01540b2819f02fe00240308d030112080c0438d0c811300241f98004810f002467a804119ee148c28c85110a3e021c67c85af011233ec937820d1a1d018601f804f00aa05940cf817f00420794101821b04ce0a1c0308d3b048a349a030c0210436099c143831706220adc004830904f201846988d1b04920a245d740618bb601843c1824b04922572143cd391a4a3684983919712ed099e188831713120ad402c424b9a4a043c68a85af011101860108d391a2601043a087d90fae437491380611a55086e010824b043634b46898b7f11ed092e0108d311af6355493580432329086e010821b1abe345c122d26b11464c1a10dc02100864c2c42f885d220e45d493592571a4a3684106c79f182d080e01f804f0d961f4c3ea87ab083107964af803f009e015436587d30faa10640b28617011105963658fa70c4a2fec3d5816503ca080c4af83f307d2066c6a2420380120c5c18482790c4a1ddc29185110a3e0834101819b25461204217821b031a060c87c8d1284371f4c5a18b4717122cec3218d8e841b002418b830904f234c46bd818d0419080e28f8519096e002418b830904f2080c0c68b25168209246d084931abd080e28f8519096e080c69d8d2d0086211a101c009062e0c2413c845d040634e42358467198a34ac01a8fb084071f4c0c68b8916c236840568d5e83cb002418b830904f218943bb85230a3214443e9851f1a06343468783f303ca12dc67d80430926211c5de86f71859079600485230a22147c0cd92a3090233e45b2842f1a12107c6084165801200143658fa702ca16bc0cd86210bba257c59e818d0306344a0b2c165031a34ba0b2c6cb0c4a1eac7d38009062e0c2413c81651aca35b4a958d4282cb147c28884810fa634e45c48d311a560fb4639415b8f56510a0a1c009028633dc686824b1981050e8c28249049e331209fc61124c503960048d0f048e335202cc79f185100fe0048d0700aa34cc0278c7f031a008401f8d1f008201640b280e51b121dcc457910724d6361c6b383f307d235d46a387ad0489039668f80091a0e0084699818d0fae0c443ea83171312179467382b5050e1db43bb879702b6361a02cc055007e347c00481ab1a66341c63f818d06220c5c60a8d8900b2262467382b5253d016602a81431a6500fe0048d0718fe0084699818d0fb21f5c0728ce7007e016409f885f10ba4374883917524d6359c6c381e50fca164c6ac85bf077107960048d070b7216cc6a394411b05016663f80e502ca01645ff8d4680b31f946998ce7007e00246838021031a16e46c3926b00b222a2072cc7f03ca262496887e5094e35d407283f31acd03966c48d331aea1e0c0048d0706120c5c0728d470b7209e46c387c504922f0a072c0091a0e06340878d870b66360c0728ca083cb34cc0b28143828600246838d3306120c5c0f292c304f2361c1248a4683cb00246838d3306120c5c13b93151999050e63f8d590086351c58e8ca10012341c0c68d67018b42a48c98bf4815b010c1f0916280eb010446f4055809e00243ea821b00aa16742cb8117243a342202ac267009e050c02a80c500ea086c16a828b040601041418009015a07944a9895112b2441c8ba82bd070e0a3423e8d0e851b00243ea87a3054a1dbc24686fb19fa008414641e58b8e1f4c3ea81e4815b086c027814300aa031403a826705aa0a2c10185c70fa61f54056895303cb180c15983bc815b079410d804f02860154062807504ce0b5414582030b8e441c05692b483cb013c0a18055018a01d410d826705aa0a2c101828f0526171c16087cb0fa61f5436887350e7e181461a8c37169225443d782eb213231846cd8c032362079419481b3a2f60dd2056c04f0286015406280750436099c16a828b04060a3c14982c10f961f4c3ea80ad186e2d241c28c0306520dd447188e5212a06cc5c181fb04222e9c61881b70cfe317c46b41b3836618fc62188d6815b171c00487cb0e7218144a8895921320af48d88687036e35ac6858c5f004204dc89c8393065602b2101c28305aa00243e987d519ea3464691859d0042) (ReplayFast.packedGroup 6 0x1b822ffc81505362e122fac80f268917c640893e88bd714b450545d386c2206c94e45c392c215b2106c813041917063e988cc8b73009c8b6813482fb16a40be45a58a6e55522ccc6a324d9165e2978585864e54f22c0c32715ad15fe1b182be8ad73b740c18ece8a7714b4145451f864e14dc08045118dea1bac2c2450f858e0dda26bc4c926e110de3718436888714ec22144d5aa2224ba263c7a90f3609f2258c44d040d0b6616f82d8895b120c13b447d90b62ea223cc55d251d11c619482cf107a23ba233d0d52acd119629693fa88b3151cabd4449899e03e2221c55b09b615ea21cc52d0ad910de0509096885f1ea49b44423a59e10d2210c79113220be220fc52d272910662a587e688030ddc1e9c9910f250eee3808ba8876b154c1d9c333162d0e5e1998645088243a21c6c7fd0d5615ba1c3c2c305f10e1629d84e90af50d5e29f93770cc2420a18ec71128910c6e2af94d0862f238c27c8f9a862320dc86f43098ca60c24405850b0a2e437c183863686130c0c18690df0a1e18da179d39f226909263b1824885e30b0ca7842eb8d2a203216cc16322450b5e553843f15210b562fa952f0b4a0f4c71742b5a646042a159c7cd0a622422152c34d2a090a8e0e09572853f1934145417782ee381a14dc15b10110a4e2a780f8851f1d8c3af8592851b14bc9b9428b865241341bc4287898a11342b58267870211c212dc3270d4a2ea2125c88d212a4292124c55f100909162a58f691f560594a81421b911a4254a1590b10fbd0856409833f0fdd08362ae853f1012056c40542078a6602a443240c587d203120afc0210306010484d815e840714ec842857b0a2a4c4c24241e58bb21b742c941a58aba1a820cfc7ef0a1623e4404419d87b6110c8c78f9882fb008c1f4804125fd05d6032932f0c0d05ae2c682e10456163c2c3938682cb0d0ca71845f21be057632c859282b7177c86f8631229905563ab9378828718c42f08592827f18643df41178d224b9a087c3292a3503e6294856c81cb50ac43e93628113403c83b82891fc5021e2ad88f280c3481424d898680ab1dc47ae876a809f157c3aa8804807f0f6c22481a2805f0b8489140018002013c072808700aa00fc0178001009e0e243d687a10a46146418885110fa61f5428f857900c21b242f881a5053e044c04484df024a081c87e40898be20a7c0d283c7078a161c496913307ea022468c4087805e021a069c52d0aa2214a017c009062e0154184802f04ee03e4027800109861f4c3ea80d302862f145e3857907122efc5dc8bb4805f013c02a800100120c2418b802f04f2034e3d680e4805f013c02a803f0002034c07c810f0fa604fc08b87d50712018407286a70d921b0c3bb87a1005e17fc4a9910702aa067408b818f054600849358135194e07346c74155801233e40028401192104fe3d68422821f0c4418b803508ee0ebc2c39121002a02540be82b90f42039207cc03f21f217c2072c579071246da069c04f00021f4c3ea820b00c315e458d4059889a14c448f402f8b8617046ce4001800200fc02a8009005e05ac67b402f8012063c0c98c6c805b47f415c81748003034c87c802f005a03e4069803f0bda015400487d90a461f5c28c85110a3e05740008cfb0b8a0164030823901ca179c2c9859523aa25448ba83bb009232b2072c51f0a46002428c851119f601643eb87d3096e30ac3e285b90e5611741da84d480c3034c01780010a3e148c00485190a2233ec02c8055007e057401680f90bda0c2418b80610e5e12dc6158bbd2ab61f12030c0d3005e000428f8523001214642888cfb00b200fc02a815d01f21f643eb8d0f0bce164c2ca88fc80b300242468493092a343c2f58cd88003015401f80d302ba00b407c80090fb21f5c18485190faa0c5c28f859d000216e4961859304ee16fc2f38605096e254c8838059164a2f1c5de813702d200ac5d7874519a9016601f859d00aa034c0ae80f90fae1f6401680010b72164c96185e7005e0164030849311f901866968247198d01660728d3a800300fc2ce805501a60574017802d01f205542f680090fb21f5c18485190faa0c5c28f8279000216d42c985bf0bce181425b87c512a230ac5a28c35178645d42aa816900b248345ee849306ae0a6a000c009062e0c2402a8279007e1674069815d005e03e42f680611a6a356c6c785c523aa09244a989511786441c8ba87c5026e48340008ce9077612342f5406180aa00fc2ce80d302ba03e4030805923aa254c8838ecb192a0924653406180120c5c184805504f200fc2ce80d302ba03e42f68b2517861f14397806102662dc4883821112a62dd48ea88891ab901863ea80f9178e1f4c5e2804f0c8a2f04415882d177e2ed42a8835128c6446a017c02d01f2034c01f80550012340c698859d031e04fc6aa815d23aa254c8838df919964b0c6bd926b004231ea016c0f901a600fc02a810f1a8a43e40048d03005e34c40c7859d0fae1f4c6aa815d249a475411c806112a64374016845d0e5616cc6bb91cd1ac9043e07c80d3007e0154027813f02b616740ae810f1a5635040c791d512b20af49858c74821f043c696816502d706446394165898e31ca0aec7d70a321f5428f8777130a0572087c59d0fae14643ea851f0f16063c087816b098e357c0b2802f0b3a1f5c3e990dd220e)) (q (ReplayFast.packedGroup 6 0x1a542594b898782100a24fc551157d025e9cf935e802b005400680c2802f005c04b849e8aff05bc2bf4b8595760b3c5274b83847e287a5c0c16d21552dfe22f88f896fb0c9c6054b7591f255e2140c32522b9073e45e8323069a06bc0e794e6825f04b4097884881ab244c14b400b81aa0a040054b738e9a4e822cbc9c70b2e2afa0aec66902b92dc6191885888fb24e44a1889b08f92d961968102871f162c79f412b8f860e3c09587c896c318e49c6491180aa0c4c1d6481f903e4a22424c84912212d6e296856f21aa24d25abc5f905a21e525a8c19329192d260ea81d9063d2d1e3d5827c968b186c3e04b4386a20d2c5f94b418fae449a214c34f08511036206843491a714f427fc4ed12110dce1cd84eb11a50736194834d06e623943e695830c8a06bc8b884ff03992cee2668aae96170cf411582e1210e5204a4493ce960b0e6c27a954480ab4eac02a492d91be5292283c32f162d140e2978b0488530d2c58542fd925a1f7a129c22b1cc906b6283850511ae06b4129429789f2140c38f9491090e18e421441d3aa0a191c039938505fa0a5c0e94127867e18e43f1812690b30d4442c90c096730bdc15d438d871a447a597c8c321aa1122596c34d22a92ca619a953c828f051c13c4965808a01fc3bcc88d212a1de23c4c8e3126e265c1bb84390f1211923bcc3350a7250ac0819223011a0094930429186ba1f3c078909111260a4446b4257825206543bc948704ad1bd62ac835d06460de447188930ffa1fec2e4841f0a760e3437586f512c91446a5c8510824f09fc09394a2964b0e34a25495792ae4e02448c3030705220e3778045217a22444d0808d014e0dec06a9363219e220a591c89913524deca49872f018e2dda4b7c32912dd2c761cf92de9637222c49b899726c650042b74aeb90b6546a56fc36728712b5e38c947294a70ce4a7f49998a861c243f54991a28242b24c4c7050f82184ca5b8592930f1d5c90a8515130e03b48ee86910d1a4b9c9fc8592930f08cc98b4117a6364d9c19f87130a1a142c32e8653033e23e418586e1022e2012228c4510cba194c3acc75915d526161fc929892e70ce440a87ee8ef70d9c3b0880c858b11549e04255844a0b1412a43098d1a0c22175c76705d50d063bd87de820f0d0408346318ac225ca122c80f009e3da42f08345101e013c37892f30c6209124bfc97f0831056e400815a93070e6c8bc84308e8319143a042fb865214b417d846492ff00d4961907f0e9525f64088f691f56194c38482498d2209224bbc55f06da25ce977811292e314b4167951111dd259ea7b893492c31a4402745838652160a4afd369095212d482144678a5a119c47746058a8618124aec5630bfd0ec620c803523d60ec42da874a92b31ed43dd87ee92ab003483f473185c21cc221bd095111a50ac21b8cfe8f43156c3d049538e3e249a347c7030d1d254624b937a929b208c9b0494186d60832379d0bd059e5442103c6f3040d24fe115940291bf0e6c46f86e322f2456a496c6e30fc218e49da492ba122227c47189ad25fa1e0c88d491f8c864c92484c55d103215ea482c73b06aa033c24e48fd86ce083214ac337233d057e14a815e83670d443e781af064a06ca47bd0151cc6061c7f543ef87de40cc1eb904a87df0fbc1f190268e5b1cb45f4473184561cc2479c66310223da246fc5411122028487b48d58cae164a469c6190815233616482c5148922d652982c314f521461a8832911a214b41bb87830f122144a9f48b3864a54f22ffc3610672151c2ff48af892e124c7a548a3a44a1c642314889858e29b2443c8871c46060c7ba48878302061c6fd487f9eca06347e0438d91d62384471889306a21544296838d0a7521f640d8b6890ef20645d8486d8c1e2a0a3f2c6430fc903ae9fe8136806f00dc0754865a74e1474a4148638a8e532a42ec59d108d214e3aa93a2909f38540c88fe6901737fc4058fe503063972405c191030a384a187c30f0a36202a423c0650b711fe69538b5120c20fbc72946f98df23f1c3fc8f7c907b06047f5482da02a3f1c0c28f7c8fcf3f8c7d481831cb51f9629a828a8f972dcc9ff8f6d03163eba3d7c4c522b91ea619d8f5c8f43113c26d84ba8a8b1c142a290ef28911e7641283390de11e6e2a387f28f2f3d6c3a488048f27208c8c1478b828a4ee2157c2af05520c7a3c3c08d008a20ea3bfc04500ca44c23bec86d00f11dce3a88233057111462a18711104255dc32e86530fde1efc182860b08a2164a1c7c7c3071e1f223b5c71127e91d2e1a2953881d709b49274011802200340754741866654443f04317869e518418b95828e73153c5ab4735864e4572399c55f0eaa203c1b588088e570b3c2e1472786524f22392c66108651a76170869c83d70d4c0f54357904e0d5a380c55117a116ee07a940487cf0f9c2dd430990220c2237dc6b928d50c762a1831c810f136c04342eb86d60baa36dc35f17311b26170872483470f6c0d146b58a8e55b21e5c24f0795055640c81548d53196c9ce46a5801231b20e6c32b188907260e681c88d470cd485240fd81ee03f234ec36328e919e60bf90128a4f0c54293467783b654b233ac32b29c918de19186b48c530ccc9ed462785c24fc230ec3431e8d185e40b935c8c23157c89f82a3051d181e2af860586720d842ff46038466) (q (ReplayFast.packedGroup 6 0x3841098aab151724d450d498193da24d44ea492391262ffa3c8c59d07c60bba3c6c885096d1ca62f193d28c0f288c49a8ac8887710ec54144b98aca2d9a14bc4b9096d09560708255043e0b5a12ac255052e181610f80e0852f14ac14b8a32894b260454584cf150909562af80e1102a0d8440486070a96248c2ef86052ad2174c12a80e10abe18142e98b930ba615c449d88551552087c40a855f06c2202482b84a5207e12a47ab875f0e5e181c28989230bbe1814ab485d306721f4c2468bf92532162431a95870e520c7c371826104c61e443c680051e6617140c7821923ca1e5c7ee4255887e2a9c4e18aa908a209545254b09890a28624c1c2c116a10a1e2a0898282fb060c0be4175803a05d2138c54f050d097e138825e930f203c5bf475b86761d6a149c4c505251cb61b8872c852b0d7c14a492b884a24aa154c2a921e925f61918bee822f203c08b4961902e25824a4c811130d0b661b182d882d70d8c0b5424b866a092a0cfc80f033d07263e681c8850f14a414342b5869e0ad2337c5510cdd1b1e19a86c69257168c4a442818a520a023c1c34d06a20d3c584415d86962992070ca9101c210ec541815d1521095e296825688a320441848c1284af0ca42e1415d94e2038412b82d714662aac0ae82171435095e12b80e114e2139416b84511841095e53880e1184625f429582d7146627845548aad0aa6477c2a58345042e286c192848523b6238c47288e9172624ac44988c71172114c994925b2a7e292c0f4878304ae08744ff4c13867e2b7c972850d0fda1974973828f278125f629580e114e2159416b8a3313c22d6c0d68a1b12fa0c945c991da88a311446094c2398462a42612c52f064e170a610c2d7184228ca611c0e114e20b5c51981151843085c0d64c138c324bcc1d892d695bf0cfc97287ee92eb190ca7640e194662b7c0708a71182630844f08975155627842a9856f1286216c24282971436159447681249827304c610c52b1521304e53880e11826278260fc3230f4d304e2a9856f1286216c2428c1f14352b7e56f8a71182625d455545839556160c5544adf95222b7c5194b35811a1dfa56fca711826154c295856f1286216c56f8bc514be2cd41c389c328d2292a56fc5530a5615bc4a1885b090a0d3c49b90910216031c6108a25299a0be450882c105922b7c5094c218a56307e2a9856f1286216c5548bd7182f083c4ff415d869a057260ac6430a75304e07089e0981b203c02743ad81e60d9c3b3855f24161f541158f5d016a02bc1d691ab0bc6038c15f4b5b91e60492326ca6f14fa2d6c50a437f822a2bca070c0e115210576326853a81c329c40ae811501c214ac1bf40e181c206b450789b70b4228fa070ca33069a270c55580e115522f044298c0d154d03860708a5f059205443218c11842e2a9a0aec11502b9244e4a1885b0b0b286c242c34d28c10576548852b02ba29c41bfc9c30b0a2ab214bcaa7119e2ab20aeca91022a29c40ae8a33035b270c1528a1a82bb0454538815d14660d341a1852b177e270c1938b2d06f2160447188e511d60284463891311c215c42618b93052e113c2a180e1116a292c2428a5f044a1b8c3f181ac82bb4da43af8763128e0db45df80f50686085c30e815d0fda2fe42a1863506fe4f8413081de981f0cfc38e87ec88a3137c22895768dab0b2436a837d1319303633d896e931b0c944c649678652259a603c685180d302ea1487170b25054e9e784188067054c019841881c303848564bed8a562fb2340c6850d0130162ce82ee82bf17440af4c0396da398a5ffca5f17fb2aa436a8aac97f31a8499b929288af12f425b91f1089e115a5fbcb0113f52fce2958529187d221ea848a0890ff102420185af22f912e696a84b8907b0f0402b42858a1a142c1424399800a0e6471081831f7d0e660c68398905b2fcc443887e88d320b441e8bf317ee06046e984691c112fde6fa84691ba120f60c681871eca3c447af482d905a20f444381831c3a11a46ea483d9f8220f4791482d905a3c4a41ec4691f7520b67ba84691edd0626416883d0312063c7b648f791ee2d44716818b1f8d20f641e8fae97e7221c7074bf187de1022245c16d01c6122a5f7c32f065a2b9a1f5c3f707d638c2328c3350ca12fb621f88ce8ca326a432889ac97c3157c9444bdf867642ca5eec7170c261f225ecc5e50bb21022390c721170d2f4622784b700a64862280c50108912f3e2a395208ddb1bb49ca4bcd81425212030c5cf00c12f2ea588aa097934e843084bc7899e170a12aca5f04aa2a82241d473090652125e2c55f101e4852175c55f05d52f0e1d284329783205c4904bbf901e24825dec34f29991b4636880ea976b20342e085e303721a7a45acbb5116a29625dac8b517692eee07180db00312ed653382cf14851b0e9b486c327452ece1a8893726ea250a49fc2e1127d23362869248916b233445a475b86261d6a15fc22b057d196e335865b0b252e665cc8018975f3ab47818fe31cb63ea4839818323d92d465a888f697571c4c4934ba784c2170212fc00904bd2c0695e83e7160240824bcc52d0a562a7222bc50d08ae25e2203d121080d0fbe30786150b250f561f783d4974b4bc43544b8787462e1a5ccd1ab00d11156294852b1525030e22a86e0801f003c061841897272aa42678aa08d2b) (ReplayFast.packedGroup 6 0xf544fd420d8bee28220b2c091041a059421e43a98b3a0ef4013933c82cb14fca71816506864d1486f86590fde16cc08e81ff095a0ea46cb84ed07de10245ec87c70bd20b0410784711465147e0028e4d0322416a238c7cb08e227e2256c1ff023a14fc0b286fd0686437c3f7820f095a13b421b44ad895a1fe43d892a307f512b65368a2f13ba2a3c52389fb059a166221ec20d041e07fc08e843d146629c4238c2f911c6224c556926d13c110f653889ff05a62aa221bc40b0bb6100a20eca2d147a0b4c4f942f194be29c41648aa8853f1a14556405b807a016a106c09102420d0c29f881321be076c3f786e3041a0c2c30e894121961574107879705e21bf49a2829f14950bc617a82f1086e09dc45a82f50df210747728fc71c5a402c4d989d313ea029c051804700fe10f48a444378142107617a86f913f226cc50489f717a642ec28f42f18df227ca14fca711386297c1788aa081230a7c54b8ac30122107451085a1023e272220ec21301210a7e091809083f728a42d089d08277284c0ab89f081232aac538809115822a5c32e89a310b6447c51c864313ce04544e485a103fe2882048c0911521046604680e48123046453881fb012204ec08e89d50b4204844d8413b82aa04840ff829f158e28ec4f489cb069a04ec52886ef059e223a09dc34d045624d4472813a853f0ca491189a310b6447c4c640918a6a0d3c04887e5053e288a048c34f01e2055429a83290f9a04843218ac7139611c4528822b0276238c4729091111a42540808103185e230c20e8ab1086e2ae42ab890d0216043404880cd01c904ee19d832906ee2f5c1608a071d6604ec25641fb94e22a9c19492231346216c88f891f03f6263608e89d683f704744ec834b295e518416389d503f6274a48fc9a310b6043a321c6430a6a0d3c14548f38eaa21da08cc91f11e62b1453f8a9f15962b443f2834f023227ba479c91f11e6048456148f3923e23cc0908a7691e7263448f88f302422a5a4c6c91f02422b0248fc98d158a29fc54f89d115962b4448f89a310b6047408789ee931b26345a68a9d14fa273c5618351064e54145138b51023a27b25a8c55910b207fc51f4b4d969a29dc53789bd123e16844cb8a1516a204744ed4b51912607fc9368a2c969b0d444798a97138214e4ac18a19169a04744ef4b4d8652156442c81ff14612cd64eb9493166a4ca24c6ca991582263408e89e8931b156456489cb0b42288c0ff8b51147523ce321853506a20a2a3b8cad1282629a232ecac115862d3453b409791c62632007cf690cba23cc2a58309068a03cc3ea836715be025c00746d7a6d21b5c3b84be1869630925cac52d29d92b7e408830915be26262c3898896830b7440d875723ba52d431a86da8ec31d849cf92e7181d262634882f2926b08ac0a2833b12690ade40b82b6912f150c38f949a8dbb1544445888d112a224c49c89a324b652cc2b7449d86aa1cec24e425385c2094a36bc9470d1a4f949b4836d01ea1f5436b86dd112e0c7c5f081c4801f0bcc34880fd29fe4b9c5a0800f038904fe38284eb027d0ade11583670eae232c9cc82e126be1a34348898909de0ada5a2d19d04f9194e19f871326ce0b84115865d0ca6515c3498b44913f227c4d68b9498571c64a5d4c29864a2fbe21f87a68b830d9c2e040978612204404b865d21bd17061a1822b27c217025f0c01321591b6e99b869f0bc61b6a5bfc765292d2dee0ea8c0088bf1eec3dc8fa0833f0cec407871326ce117c32c819e8b8308ac1b382df0b812096115871f104a09fa49ad095111a4eba412c0bb104905163ea833b272606ec0a28825a8de42b22e0ceb325ca1d940b4912286cb08ac1b280f50b8206ec19d93e110492346410893291070c8c09494a305fe0942398c7130e6121465bd871328ad2096170871327be5254349946f25710ade3e382b9056e186c30593d2903f153c629478991c65182070c0e115210d0619483510aa22344428878911ca224c84a83412a7d1d762208570891714b4ac140db8eba0d8c079833d05c205ac115942917de122c93c859301b61a74a2f947d003209e40df825e8e6720945a7469580de1dfa326d0bd132e4244a4988832651038661480e1022a046c618858394e2286c55381d313850bae9c28a1481c303844f04201823e26c2070cc2b040230b416b85530a5603842b7893d1286215c42d8c3105d61ccc1028583069e51845128bd713e1160e53d8a79142a2dfc4fc42eb8a56154c2b7894310b624e484a864d0c0e2d4c4ba8a26840330ac0708be110221a5417582011556286c49a89a310b6207c2c18a5e903f038440f8a70840308040704c2b985a30a42a980e1185629fc56593811286216c5a981ff145130ae6148c2b1286216c1ae8c2d1862286ca308a709867288c9c289ca986307fc0704c2f959253b453c4c2d84120382615c5530a560b5c2b74c2984160382613c0a91e41308e1a8946098430d8c8cf42d985b2526a609c54b1ed20fe456f4bef85c2492a35bc8570d6d2dfe32386b696370cd42958b1a903f157c40f435386a6055ca804b51954e2aac4e1833529f91fde2a885690fed2bce9c28073289d18163028af281c303845484605a9de2bb2142c3bf0509038630282d701c1095651284cf1439038612a80e10236278212ac5530a5615bc49c909504aa)))) (q (q (ReplayFast.packedGroup 6 0x288c21f936a985f04542a88af715b62162616cbd916fb2df46168af9822a2be2616c45105724fdc07089b51376271c1928945043a26ca5bec55116fa30443309491069a2e4c1954c11944a0a9454d4b7d85722df229bc11513a11096193852f0a6e0a2c2129154851b0a345564c0f837601a2146c28d181e04544e7838d042e272a607c28d0aa20c9c42c8c1097b315441938859154d2f262a086a2976b1544193885915912ea60708aa285fb13ac17e4ba78a5a130c26284c9138a0bf44df428d822a0a325cbc48511d623849b98aa1098a2a8a146c28d13852e1e24288e31126023e5cb8aa6810b14bc1a681af090a160447188e51182023c44691d12a6201940128084851b0a345beca1b054a2a42146ca1b090a2ab40f7c52f11d623841a68581014215441468aab0986549414586c70dc618e481a8aa0810b07b404281ee811f03bc04788d70f9e1f345684b7b8e3e24cca29883696eb1cdc9b64b638aca24cc2788f7720ad08461088a0c95b70c9456d4af18a5e14ac57847458aa22e4223dc7450fd211ec85a4945858e25125a8c0ab214612125a6c751296d222e56e8b0322b9067e1b6819e8fff0c9442c42718dc609c239ac325144d1a2638c946c865714bc39a42b9904208a62a38b4e844f0cac1ac80d0825b15643e78359035e0cac9c2888b2122224c46b9493044608a411380c705721cbc3ff86890d0e04b2348d3d90705072e40b875711961f0434686910e09054629c87cd0f1205440e59554966b0d3c2c14af3a532161c8664aef83163b0a56fc32f0f9a3172562c3f502e90726275839b0392456a4b2c34f223e238c4729091021a2594085423d869e08ee29c95828393104c219947f050d03460d786450f9a08f411d81c901a12b0e31c9124847b1f34910823d23ae0742560c433224a0e8c942498787d6261a54bc00507e60fc46fe4999928e4e8c3cf8838932b07dca134347838a0d1c18f43eb932a0fac1f6499587ca0fc41f98e34835306a417b43df9c9640ec1ef8e3a930f55747244843a022401c1fa8e268e932654002463d83d204f2289d35116f62e9a04ac09523390c66336834303be06f418c830d26c220440ff854727c610f4703874917690c3e1b3834322fe077c0de81470c7a4ae448e855f2aa10a6e289851b05360c3a3b2c54b0e965484137876502e62472042c04710860212118c80f06861f4c1b6856326d2261c0de823090930a8c5e746d7902203b419f894704921a4436b40e381c6054a403c33f27d5192e2a388210cc21fac38193e90606531418488f92866164a256c66110220c242f8899906061a4440385d90d9904b60d7832b15e612b4994864b025a020403f884894ef4b841818a47a7c610cc90b8808801f204400743f987f2474a05fc6bb017e4e820b1c1630b252146173822b067208644284a398e3e51ca3bdc5472a822f3c38e86990e9d073e17081ce86230cfcac083108847130c211416f867e0dac38e816e8e37151c06e80d705b218462b186570cce27243a7936927421f8c8fd44fd834e1dea16cc433086a0e9420a8018839f1c4c115869305b103fe446955901fe13f40e742c58c22195c3338bc9051e1c2c16246118a8e55049748bcf0e3a1a6430840a58e362e1a005c0a500152886333952082df1c2c0ad93a122460a8c0b792e482b7151c0ad82a3273d279e1b5880f298a279c378830514424e8415185929443203c381914693cf163434c8b749393195c333939e931b199c5e747618a16044a019c3450a96471401946538142096a228c8210ca50926408824908a103b6184881115be03b43b28760928b0d444a249418fc6515a29bc53716f9160e19385828e5308bc2c941778b0e16dc2d58176828f08ac1a18765273e4b940a3467f86ce538231ec36722464ae4394880c8c5f0d3c5779582881f0a3c16241b7881e19fc31e81b70c5d10f6a0f843d0c3d24d64d880cf1375247e19a83331369230e2aa8aa2913f0cbc19a89b880e7270c0398a1a8ff32d8c785437585a60dd23f9d11b23e62aa23f2c68516a91e3e40b92148ddf297c3a28aa28a6b26ec3a289c680e314d40384669866206bc579465d944a1cdc50f4659947a1cdc51b4643939a1cdc4e3461d959a1cdc55e416386c6058c172869329b9143e4dd82c7136507ae0f588e3069a143a10dc335043506b61638a6680e301c410b81ac8bd3282c1638a688b5b0d449e541ad80e2082c0d645a5966228722ccc121136d06b6552811d0359160ea5882cd24e106b65528a910242160c0d68a2d141e16644db41ad835a29c22ccc34f2a09160e4ed89d513620a944eb4535843e01c2256c073286a4e120d9c2c3044a06ca238d3910d0a227a038caa5024601c220ec23f145105963428a3280e301c40908583152102461a8950480e32a9c0908a7103fe024403886fd10463fb43888165152628c44e08a49069a12b2038c20f03fe024429a8a91102611c40388aad0b32156442c8327139a0b4c4d9407194821074038898c8a6b083c0ff8091068614fc3f790df02ca1b8c31c89fd153628c41698bd70bf223a4473885710aa1ac43c7867b0d0a1cbc5d88a9e895b0c8ca6c4471823a2782038c10906a216644db853704b62ea42d288e300e2424459a443d868619a42d687f2841b17ec10643eda05641441f68e4a87ab0bdc61082f4877b) (ReplayFast.packedGroup 6 0x1e3a15bc81712b60ada2b4c5692ad51cce2a387328e8b08ac16e88068db726448af93a28dab1b5457246d7902224ca36acae715b22b8457180ab21aa0a4a311c541111a4254a158cff264a02843718639086a147431142a78a9e3ddc581856d12720a9c36a8e65159a42dc55a46d5939a42dc4e246c3962e286231acb612649188e2a08b0509110a5636d86350529185e6198a988bbf132c53d453789962dd229aca8b1521051650a835b028a29e2291c4c51389144e533887314c114162919454893f1fa452c4085810a0dfe08d8a7086e3237c60c428d898a2ada142c4c30992095646f8a8e83f7130c496419f9022067a0ddc3a512ed067e4a393690bbe0db418484590cc2291a0a2c5510d0a191c4b64085810a292a093c33f16f503563f48a2a8167027c059809d24c90216519819f022a270c0fd8085069a049c070828501aa0a3407a833f1eba03843bb8f7704aa05140dd882481ab038406a87f70a9e2a545318ab9087e4e5c5e940d581c214bc3bb834d0986132c8f38f77152a298c21f8bd30b02551c47280a101a90a1629780fb0eee0dc42b28839058e251c33d828506fe153c3fb437f81c22a544b78ab8850b03843bb834d0996479c60a8a94824f049c142428d87420caa093c37f067e0214a338547064e03bc1b687d5069a0dc407a91b30a26127c1958505051a0ddc47188e5111a22f484680a1143606bc46b8223063e049c9d6449f8eee13442618b9315061c7c143437f83f602141b687d50eee0dc407a85651072251c9b485df06fe0cec4889369128e177c2b1836d0faa03d457c875f0cb62fe41078589037a42b45ef84b5095221fc1d7843286ff02140fd83710aca1ddc41c852f069a127c4ad8aab12ce0dfc195449f810a07ec1b885650eee20e49b489470bbe220404281fb06e215943bb8839128e14bc2b1836d0faa0d3407a8af915560a3485c861683f7166c0fd828486ff1ddc26184cb0fa23ddc46f8abc851b1ddc1b882f0850b480c193852f069a0e848ae41fb810a0a143b1875f01c246cc3bb86d714be19541a682c9158207ea142c6c3010907ee55590b9154102160428115155a2f644e14085842e02140fd85370aa202140fd80e10eee2ea43f984cb135e0a1442d852b16110a163bb940f022a190a0fdc25503f630b212ac0e10eee132ca8382a5152907ee2a887f6810b021408a866113860214a488aad0a5e1ddc0fd91b31eee2e5c14241fb8aa20d341958777099e095436a8a60810b021408a89c3155a14bc1a08bb4810b085c04241ef8eee0d0455e861d0996503a042c34d010a03840f781151382273c4e889b50ff2271a0f7c97901f62a041a081fb153d021608a8add010a07bc4e142858cba503a0f7c52f069a0de447188eb11262384ab3849f0eee1fcc55f4085810a270a0e2c55115f9021656e852f0ac21ddc1b8856510660d34084858106f202844729095038a15443a28c5b010a1bb45ca84650cf6313431c86e30d9a113c2418433224a0e8c93283a5082a087431192ef255e4baa0e2c34d06f223ac470877708920cac0f78ab72a96120c568419f851a071408a834d050a0dfc0cf87ed01c22bc454d8ac7139a14d455d47ed838a0dfc0cf8115069a0dc4493871f0a263ddc5be832b1399144e493871f041e1fb40cf836d23660bd428947ed8cda045485680950865144e336892701ea144a1bfc1c515520a1419f8713101e1fb44a3946713090a1608b86d6838b0714142837e92df10fc4b7437f81c20dfc08a82c7065228244e089c7164e272a504c34d0cbe3054548465f81c20d3455c8a990a9e1092163c0e1153a273c5648abd087e0c9c61742858cbe0cec0e2836d0faa0dc407a8565050a20e44a393690bbe24448d990fb041e0dc417a8a6714120b1ca0c428595560a142cdc11513850a161a68285223e160420f88eb01421b8c470859b07421b1c550459ba7122a8c26b8a82850b14b42b187d5069a03d43aa88530b362a9c88f828b11d618e4470828517172a0c550875d899a1d7232fc1c50cbd2be688a841317f12a0654e82a5144d197e08a865f069a2be42968a8095f304544e74a819396560c4da49678a9e2e2cac18c4e8cbf14bc1a68aab1436560c55346178c2e3122142c85309ca42b4219839f25de105403481c3086a0a1434f4617ab0628722cdd11515ae137c5e888852519071610b865f038a304457c41c581c20e841a694bd022a08740e289c1139e26d428789668743153c55141c581c2045456e837911ca25e48ae9155038a548c2cd86c715250716a5e8617102e4da407089910b120db43ea80f5215a004c0e283a109860caa1d0c71717ba0b0493b8377090e23ac1d088e10ade11cc21d8a808cbf159432f8aa896fb153c62840d781ae027a3fbc34d0655197ea5e86171782205c87d858b0b0e1624309865f26d208744c8953508662b04277890308e60d963e589fa851b0a342b2837116fa30d44a2811506ca1fda4a2c5470cda0c423fbc34d01c22a7c55f89d1159614ac29ac43f0a9e551a1b2cc3516fa04544a289cd0aa22eac1b280e1138214d44e589c70a5610fc342936b0fee18e42629491138925162a8832710b22b1c2a8832710b22eac1b280e114ca2ae44a2820f140d30d610b8b7c985f153c5964b7d96fa2ab2616ca9f054a28a25becb7d185a30ba618c5511432)) (q (ReplayFast.packedGroup 6 0x2702163c9cf159a2a342978719050e0b1a186c4c50a9e1234a91896513890b7e58f832b139d051e1a6854f1362098c4f489ed028e0c9c88f8b4b162e239426584c913be42544f582fd13b909d65388453028e09d456486e9156109d613a8281898a2a8213acb1f156a14a41498bdb0d02250c06380cf15a2216c53482f9041e1b2450582d31599051e1a6854f10e627b44f183290f5d0516034804f146602142b28125154e1594229814514e209d40a38281156e2fb454942818a5213143408aac828f03cca34814715662a4c21f956f05a6083c5004147891a3ddc1ac833b0a520a4c8d78943018e033c42d82f90582297c115836727c2051a13acbab0cda249ca7a8945041e09bc13a875b13fe0c3c18c414588a6276c4f489e301e614a414984c512861a0442d89ef05f251a44f582d30592274c2e089d880d3013c519808500d2477c0a283590a9e12340b3828108a605a2140c54f0a5213148ae8b1f0e6905a655a8ab1091628720b3c56514f2285453e852d0156268422988e117ca15b20a2c9db13aa27a45a889ec80d302142b28069024903164e889cb08e226ea040c54f0a5213148d780cf126a0cac52c406982d2013c2a78a33010203141408453028a13140344145956e2ac450e87ff14e501a617085650a960c4419f8b4f045625041ac86390a520a4c8d78943018e216c034814528c230c4514414594de051453f406985c20cfc389822b04f216dc39886570d264ae415d830d02ce01a49e74281946603141ac8169009e070c229819884ef2974a098a9e838714a4262860c83332984a098ab6818b013c519808508a6153c14084c513c5020607d8169009e153c2468a33010a159441b89331f563ddc2788199044205fc7818e5b16c61064756808104ea3ea40629031076225fc20b83cf02e906662b28837126614120b4c0850aca0494042804f091a51a451985c306b203cc19f822108a63ddc31f8f5d05be05a4a8e891d018e1cbc59f91ae82d30b7c115833f0332059c0b4827904ee070c9e7469195624e04549463f891a0d642298f770c1a13ec2948a61120a2aca306c54f0ada46bc4a180cf10b629645a98a128b8751a4229848d0a9e14167bb828193b627544f1834d0501013e0278aa284470cc40d7835901e21f344978997133e268446b88bf06f6088c31494170201103608c810a809f013c20f821f081913362688a82881b28cc08f840d099a1414261852d01c2170c22785411386140c10d89a88b87154c4e18aa10ca2140a282c52d0aa6170a266c11f0426141455584c301c21ccc2668b93138626a4227871f0a5e223493280a102020cc450d45058a0a315c62d824915f5141607085530e66141451c94910c7218342978ae915fa2bdc2208de48c1b141449994910aa615b449b889317fa154c2b68939117a24dc1ac80f10c1a2bdc62c8b8d17ce1f3c0d7833106be0b74348460d8d022bf45c88beb035e0cc43a245058aa614142e1c56d0a7724dc4498503811e2ab2266c0e10e662e4c51c808f2a95103608f82131436103407085d30abe17fc1d68553154e270c230c39709062a0a206c0e10abe17fc55543ad9556286c5818553172615b449c909501562a9a15cd2b70b2509262978680809f013c551414b866a154c96691af0ada435c08c404f81c2013c55140e3867e514c2a3866109e210d496e84150826054c5e783c30c1a1022027c40d0296038c10b945914e20ae420f84170d4e28cc0278aa1104a09241ac855301e2133455587cd0652286c55684852a7a549447188eb0a76111c2309091121618fc48a810d00ce2362124c5530ada250c42d848517222ee45c7404fa8b250a415c88170eaa25841d68217009e130c34685930c264edc16088250aa60d6412b87350b85038e0428a330296107c53880e3042e0924227854108a61b1c28184c31386286c2428aab04362392363c52d0a5e273a124c8250d8d038e2b28249024e038c10b85050d8f2e4c28145058a5e14a44e245038aa6244c2b6441f810a2782206c08523bd0eb6a1488170eaa2584027868d1816164c30987be84c714b42978ad281c703cc19f94530492151c3308725042e4ec496193e3086a098c28e8415082614140a98bcf06de0f043b480e30981052e0a58aa2871b14b4281414b82962a9a159c3bf17e1052e1d68a33010a29c407089e11102052c555838d1559052e0a58aa10aa60acc555911f0d8e270a159c55301e20d342a48aab223e2c7c20f853b11ca118431c840d056522065d5878114362e1c55648738a5a14a4588468988a604920a5c55f0eaa0c6c56b844f09be1a245e884b721e622ac0a547e58c8a0ccc3f248338a5e0d642a991af259a15b4022807f127242544978778875b021451983ad23bd1fe698c88fe875b27843fc8aa308a60eb453883590aa62e4c412915d06522aaa412c52d0a52312a1d6c33d01c24ec42b289450cda249c1d6820f0eb609bc13a831913fd1fe63fc89e0900f14a48ae8325143d1fe6538845306b2154c5c987f911d6238407c8aa08ff3518450d47f384a62c8a157c6c92982193c5a0851b055d1ba6194852d0ce713148ed4465869e0ca42a9852d0872034c3398f3b12722ecc324909512d61ba423247ed8142160208cc045023204020e1c1c325c9002e198955900d60404012800a828f051c95c47d18abe) (q (ReplayFast.packedGroup 6 0x3662b288390472013c1b4810901ea07842b080e1288e46cc06f80d9291218c40ff813b01c6081417a8127096a436c04484a5110e0efc1cf88f723a610ca044cf031d5a41dc7f1808900ca011c2e891f702c1049e17a8565107211cc09384a5201e106c60e413b8472013c07081ff0aca129c1028127000213dc88a854105b202ec1d2841328fe438a093c39f086651c4202404981ca08e4027856510722a8c85693692282251c34b836903c2038425484af051e105c2ca8721291218c400d83a70092100c2524049a6d242b4254810912be3c0c756903100920194041887521ba0fec1ca40e581ca2a8a08bc1ff215a158c2a3833f06d25504974871d0e164b943bd93a100224e8c8b085e703f20c4c10282f528f503b602986da81cb0cfc08a8239009e0da42b280e1058a151c41b812706221fbc32b92e5291218c407284c3094a0e7c21b40e5a3662ab453882f1176e270a071c44f21d50316a44863080d312347bb84fb0a562fcc4828a5c809f01a410f804e8103162c2c38774809f0214519804f00d2020407182e7066e153c08b80c506be08ac08f86c701da117409d835901ca2aac108854f0ada0cdc9c081571646094c4e14157953e0a144e840ed8d8e0cdc24680ed02ae0804108cacb0fe6272a100c33704022c8c34082530a4508064e8828d1065055e5648ad12a461a02076c54f13d227b44f789b113c61944a0340c58a9e047c36380ed02761dc412480c50986132419a815711be09dc58d8b17212205de9c88a6482af2a3ca098a5a82771b1c4f489ed13de26c45f688cf0d02277c22084c311be277208bc73311e253bc30280ed04262142076c29b0526131449b8249112627a4a0389ee81c7087c2468565022e03a440d836105ce0cdc08f82190426503407186c713c203b49c880cf11323d2484a81570276282c0558a0681db299453489bb0446284a071c81b06c2084c10c811f27760b9c3c0931b26ce142c31c84ab02ee26cc4f8866913f90206034804f146602140718081043e03b2072c937127242441c1888d02164e6c4e88ad1019a032c07241fb8d8e07ea076c20106b203b408f82130d8e08445918537212a2b1c56680ab144908465678acb13a22b44265883281db03b4246811f04023ddc108893704c70a4c9b889c484230b74115835f07062ab2100c11f04210206034821f0101052e2b6956723ce4e0454d40819466013c03480e3010a1234040811f0402098c22e83591552270c0a58aaa84c70d6416e822b066e12347bb8b03235e031c3418b7727a2028458c82a723fa1b8c75983ac8403098c10042af8c0e2a6213ac9ed1cca26c2040c81501020b5c5b140e380d2013c519808501c6087c13a429b8332278a13ac11f0422031429782490996299ca098ace84930d642a7856d235e24dc067889314ca501c535421193d227ac4f789b109960922071c069043e01a4027848d14660214071827512f208041ac821108ba047c14d80cf235e17cc2658c3b23cd084608f82108403153c4f489ed13be2c5c19a820084eb01a40278a33010a047c13183590422117414d9391019e424449b827503f613ec2968567093a2b3214dca6714d226ec0a5c4cb0a5a052a108c48d1eee084458191af127224d406790950a2629a2131c11f0a9e12342b289eb04c627b44d89567066a24e4597862313c5038e24680e31eee047c07488150aca13c47ac893526e224dc848829593c20a069c88a5e83f7153c24695670ada2b340fd89cc84eb153c6c8856f0a5a2b32108c2930a9e12347bb856d0a5a2ad20f5c4ef0f4a131c481840508660f340069252822f0cdc3ea82b7055d03b61c4893281c72054499408186c21f5419b8547102a0a6c4ce829513922da2034c04f010a28cc0348a7101c603b42b2868901022aac1408b1e8103045c1a693f327ee11440408198822f153c2b28117056e205c555852d065207ac26184c5099229845429391019e186444c82b5212a0b04a2e93fa83d714b41a682df235d03b60718a3314e20d34034804f0a9e021407689ef03d6278c46889ed1772130c26489dd08a626c446f842513bd07ae14984c51286216c24289d527e62ee44f640ed810a038c5388069009e153c2468a330aca045c15b881713da03a44ec852d065203b44f18719058e130c26489dd0c3230ac3df82c105d21cbc41f94af13a623940f58157111a3d2408c8453126903b6194852d069a153c3d740e394e201a40278a33010a159413a80ed0d12038a0f7cc111399038e2468f77163e12347bb80e315662b3c29491db281e0c9410b865c81c712340718ab515a214a40f740e3891a3ddc2b282110a5e14ac29489c501c62a4a108c34d0a9e14dc2b6894310b612145eb8211145103b60428a33009e01a453885650d1209d42468f7701da2c7c55540ed891a3ddc2b284f101da20440748f5905bf033c52f4275869a27ac13a89ef0a6e14bc29489b108a6278a13ac54f13d6132c16389ed0dae09d2163c34d169509d64f589e3052624e44a1909510b64d9424289ed13aa0cfc40886630095051e52c941314fd051619e93b080d3013c2a78a33010a01a40a28a71069a09d40a382c713962b245a584c3098a13245588a8911be197a163c34d038e153c16f84c309961314264830d058e14b4194911f0e4e3054472939b0216223484a8119174e) (ReplayFast.packedGroup 6 0xa6e11c804f053607e486693e285370c4c18388f705350b7609e901c838b012404a822905ba02f43e384c30dc6046c581830d1272425416f81c513a226f41a8888a85bf33fc16f430d8ada154455642df94fa2b442f48bb685370a6c56a42dd80921b8c04a811b04522c0c47b82c793f22834a928a0a85373994505422d83f20a140bd800d1632084691f827c830f54a49df41578bae1bec26c8d950d361f0c1ff8572822345843c240ed823620d4389831124a609f204ac0490472013c2b2811b012a03b42b1864f03ee19fa076c2e1045607fc41a833f0a8e0c441028940812b08e402781ff023601242b281110f02025407686fb133103b611c804f291204448568205132a025408a80490f022c0c3ea81ff02360da407a856502ae0b043dd942503e651348df9277081600e431880ed030d055e0248781160642b411c804f06d2055c008925322c209f46008717219a07e20abd4890c721e041b484b30c620844a2680391c0e028456a8b79020222544d1932516b9025611c804f022242b4024878103fe046c08a820508662654a448903012a084400880ed045a055c3dc8b46845b240c5818565213a09f416083a1045a2f94a9184b900ee1d0450f422d8582117c56a89f717c227e2108c369285212cc31883a727410806a4a9498830f15942778201151a29b450b87411511055e20484050f761eb49f741118472013c0ff811b00920da42b28835067e151c1888667040a084408887b90c420a141898940822308e40278565023620d42a38311030e08440ab8369009207fc1028111022a088c16082dd058d055e954815712aa0f1a111c713067e25043e28313045e1aec3ba85e703f1084611c804f040a159408d88350a8e0c4432b833f03fe012410887b907de08bc4a042118aca08e40278369009207fc08d88350a8e0c4410281870222199c389833f022a102420590e726aa240c0fc83132786088c13f82c1022602842a6822d17ca0be410888e3098a0a3444987e914c108b6160845f166e0be447288eb111a2384846826301f22bfa088c5470e260cfc3e981150f761edc2778941045e08b422d81110226145c21889031689044607a811128b610b420241878aca046c41a85470622199c32b8115009250a42c9829b05821eec3dc948b05ba061c53882f911d62384153857085bb558c25c82f911d623845c542c7830e0a9c81d42b788822d6214dc565023620d42a383110cae199c02494290b261d6411c804f06d2511c2b082050fa61c4c19f81ff022a03d44a08313050a1f1426184e50942129c21682b7137e29b4547829b176d0ade58082a788822a9a14dc9fb1112296a142c60f09b217740fc4223802245840a7827e84232afc4e3852f04b50806a9784c91675061e4df8a6d176e2a3a06eca130fd228a205fc49f14fd01de26284c9150901ce0398a908093012402ac2390416013a024c0550092153c05f8077126608e402781ff022d036647b923f0df1027e4d989fd270a27c203bc055017e0124246856509e23ddc16b905680ab02fc024848d0472013c1b480f503c2159403b894726d242b40f981f70d32264402a833f066e0cec102927f013e04eca5284f50c4a3f8c8218473201e260c7bf409f8aca13c47bb8fe3208611cc72d900f030e3dfa03bc1150472013c1028417017e01242468239009e0da408480f503c2159406e81130a16145c28c80d910f6522421a843119e601dc499809f22b60e948df94a509ea189400c90731d5a396c82b8fa920da00ec9694077891a15942788f7704c63d647818ead1cb624e4022801d00ca2234041887510d6210403c8077011a068e198852f020103662468239009e1dbc0ff8435086216d406c893322b619c4108858d0789037605f8049091a08e4027856501ba24cc0d181ff291251bc05d83a5027613d488841a381ba02fc024848d0472013c3b7820905ea07fc499810903c2159409d94a509ea189404490771cb6403c756906d0326007486d8e5b208611cc47d413b8276014c10040dd817e012424681090472013c0f0856509e23ddc781822301ba52247568e5b28de019401e808323ea24040d14249873e10ca0d1d057163a18941e3906d0346410a111c04901b312347bb80d904c508462468565294a13d47ac9043093641da08bc97905ae15bc49c90950a6a2aaa05fc239009e081405f856501ca01242468239009e045c856838910720cfc11181150421088e07a83d524fe07cc9d142118aca0e240ff8839215a2654072836904220c4c115822f045a07e4008945b2742200438e82d7044652441fc93350b6a0e642028bf6844715942788f7722c239248018fd520aa414c4a58f2e84230cfc1b480f524f20c7c44b81f329324e8c5bf8010822f15941c48836817f1594024848d0472013c1c48205107220dc0728547067e0da48568995022e1c7ca4886b512a602fc30881f905ea0c4ca4d4117a15a26542b1833f06d203d41089279063e16ec08a811703e6199c4a0874f05e908462a38313045e149c0fc84130d3228849d0416f8a8e08ac0b7949a81cb1f543e9882e8093046c02440d9924624da024c239009e082c08a80e5009203641c68a7515762af41a08abe84030e6c8ad8433079a104c2c3867082af0da4a28811282770e6c8ad843308260e3c33885870b5654d2093c5ab0ce1))))) (q (q (q (ReplayFast.packedGroup 6 0x45408d81c501da0a1c05d87b9247e08a404a820502923c0c756813d0fcd02564fd80950992280a05dc08102ae08e402780490106038c38c82e101da0a1c2b2811b106a1efc4c58205017604ea0abc239009e0da404180490e32038c04082e101da0a1c0598011040a045408d845d0eee0cfc49994910d6a195c3d193350e1a164c0a48205291200640b88fa113f60adc0028e4920a63a9c82a85a7003a1b420a4ca83099229d40f58596827727ec50184c9056e40ea076c239009e012404180e3038a0b8416082050236130c3dd87bd0452025405dc205029208b204ac5eb0129020611c804f0092020c10280e302361c641b480bb002202043c090ad132a04ec076812b02ae1c349d18fe90d321bec56041578e321d4c3a68801158207e499a93c281db1e0408a87190986269c076890308ee09f2076c433120e4cd40508e070bd62b5439c856d16f2035ea558938810308e4027808300921c6405d820501c6046c1b485650102035c0c38285050e04ac26c931f109220d206bc7190f9220d41119490810308e402783690106012438c80e30176004410284eb0102061c91f828504fa4c7c23b84328177035c1d280bb120d020611c804f06d2020c024871901c60044102854102361594076883502ae1f04040814f04fa4f0c23b81f90bce1dd41c7843281db08e402783690106012438c80e3002213ac10285410aca0cfc49994910d6a195c4a0938b01da4cd4189822f08ee164c0e0821121f217840fc41c19c0e05c40e0421193f60adc58042018f7610ba008c541074a02ec008948f091107ae60c8441189d07162a8881e81af08ac06b94810383522400c415782ae0702071c4df01c603120e0cd950f8104de0708a95157229d44e3812783a6287a041c0830472013c10581ff0226045409387d30472013c07a833f1842020c10582d7040a08240ff80e107420124576856f127224f444688570c2e06e409b880f0c721aca0dcc0e1017e165c53a4127810603841d08239009e06e41058209040a0b5c09382c1022a2bb42b789391286223442d82f914de0bac4de40bf8ade24dc49c8893111a037405f809e82f7286454e892f138104de4079366824f020c0938239009e0da408983070626515c3a5949b04021d82093c0490e26044e07083a1022d02fe2a7856f1286216c49b8893017e4dbc4598a6a810708e4027820b010502f61ee9040812b15b44a1885b05f227e2044c50d202d020e0248239009e0da42b280950452020ca0589212776251c9b486970d324e844c88717017204540ff90ad002245849f680bd03d654d423987c902920d92041c239009e081411c804f0aca03d40248095010608ac170948102d624fc31383cd13fe044c09385650472013c07a8049012a020c313822b127e0b84044816b29020f34114811b13fe044c0bd81e1079e070437c81f7038a249430a83ff0f6210cc9df8639026d0716772900105ba3a6a0e0c0490aca08e402780f5012a020c313822b127e0b841b4808902d652041e68229023627fc08986150012240c2198639071e47e409bc32102f62c0c09b854f04c624e484a87e114fa222c1a88aac826f2af40698abe8227506c10888f70226440427782730255049e27786210e2e04aa089c90308090226115836901ea0cf458592790d39020e08a804901120ba417380950452042411c804f03c207fc08981c50f7a0524093817b20ea3c0c7d48ead1cb6169c0138065007a020c43a813d220e1f9c09b413d83c2436c0fb8473208604f4839417b8aca2f94a91817b157e2c9455c412785d205240ff8369288e037c062824906260c1c0e0827f006a049c21941c58472013c024808905ce0ba404a822902920714116c7cb21b608420a4c1ff1206052499a8432842307843e581f7042236dc74881911d6108461168e631b9e391c72982111cd108b6116904b1e1241f483083dd027908b60c88ed3000a3e447da821187b604f20e2c9f9141a282c5928a06829307fc1b480f504b20994481814924f219c421941138472013c024808905ce07fc17482c1012a08a41b480f50dc61c5c38387b504d209b412e87b324f251fc2c993e3022608441e78409243e17841df81c5175d0846581800122021f2c16341c58aca2f94a91817b138e2d0c447417b8aca2f9414684c506a205a2044c239009e0814044411194fa50ac4de40c586d20312044c1150472013c0ff8049012a08a411c804f06d202240888113288e142c0bd8157045a061e1898307030d05ee11c804f06d2012404a80890222044c2a6850b288e08a458187c90f82130c040856d12720a6c2f3945102f6240c58c827c822304440e2801122c208420e2c22906d2037ca448631038a0926142817b03f21bec12484d8838b0c4c183949482231f243e084a90102004408840898472013c0248095023608a4581836903c2159437181c50f321ec404482df288e2f94a91952515590b7e0e2830f009202541148b030472013c02486e3012a046c11482c706d203d437c8273120643c4219927928fd022658181090112044ca23854d05bd0226044830f80a244ba0e2c0490e0e08e4027809506d215940e29447061e130c50287c70eea179c47b430f8472013c1b481c502261534a2380490dc6025408d822916060b7e2b689391286425442d82df0daa26ec56e850f295d) (ReplayFast.packedGroup 6 0x300c71640b9817252a47be40b9831a2db47d740b58a520a4c226846e8093033ca0985f3087e2b2a008c049002102be4f5873b13b101a652e89bb270a284a02ac9e509922772028c9e3098a2792008c055002100be078856d126e42441ae8f3b26da4ca4a49862b0b921cf424c890f240e019c46e401180220144034802f026e02d405c80af153227a453c8a230c0e1684374899713962ac484892cb02ed02be0088069005e04dc05c80b50a9e25e407080af01b2059c1a783292b061b0a06cc565123e2c5c50c862f14dd02e605a854f12f22b244f68a2714fa2a74192834f087e4552057c9df13da0ecc4ea408393be26c44f4895713a900be07180690276154c09b84530106059c1a78169005e02bc3748ab8815f04ec2a9806901c604dc0418167005e114c1a781690a52051405793d700a208e402795830e4e287c84581c3018e522411582e1227a0062017c0e3026e114c09d855300d2020c0b3834f02d214a40a280af27ae0cf40798051157a548c01780d88107038c2b28137028a02bc229813b0aa64f5c2a4806900a208e4027942901b62aac05f808314f2288c53283292912006405c8acb0eaa037415a8257018e130c9f38b6681bb08145b540b986522ac424687770aca4f742328b9509862d9c31c83c1086a102420983ee810701a409b8aab143614b4ac18a70805f08e4027856506c608ac17092790d3a020c13c81bf003205b489e864f005e031c41a872f0d2602e447b91e102822dba05dc35d022d01a611c804f00220144104806901c2038ca3480dd01762ae453280e513d102ee0708b150176044a06ec7130e9603cc19f836304560b8413c92790b6e03e205dc0e1017604f49c089371286224c42d8b5301ba287a09ec0e104ee2a52089c9df13b627544f7852b087e22ca07cc16b05c208ac389833f02c64efa034c0510e260cfc11c804f0f021ccc2a381130f36195c0e7806908a604ec07c813d01760d3c55f81c3156d04f609e8a1f2826284a09ec0bb069e154c5a988e311261bbc3fd40f98aca114c02894290b2629c407c8a6514462b2c55883250a522ecc18684c305662d9a07ccaad1436297c2a98b53064a238c5d98aa10eba03e454184c3077e19ba09dc01113c10396a098aca8177051c53a406980a21ccc00891de80a3004402880e100d225e405a854f012a24e44a1909510b602ec071813702ce0abc5a98a2712ea2862071c0110aca039205dc98113bd02d607089e5152a2ae450f83b5157902562a780e1029501a6034822b0472013c1b1813700a20cfc3e980e10022159409280f30a96114c61092791eee13c40df8c13106e02542a78205220210640a980b50eca02ec99c89411f420b044e989f101c23ddc07182f9064a23ac8ed88e10a521a42071ca6f13f229e453d9381087e191c35b893c812b03847bb89e514ea2abc2a9834f100d01a609b805100221594092845301c23ddc04a80e300d20362071c9df13b627644f489eb087e55c206cc60d017f0d3c1aa8a58812b03844f28a75155e154c214880680a3004411c804f0aca014422982090249014604a8239009e522420b80110aca0144104812501f60cf49eb93b1279e05b410280bf09ee129431290571cb603641fa906c817f15941e780bf09e23ddc06ccead1e06396c0ba80d904d61f9a05fcbbb1079014604a8239009e00442b28137024a4f5c02884f11eee03a47568f031eb2081417a813d201e036492f8fe280a308e402794890aca004409b8125067a4ec49e793d701f6025420b805106d650742af86970d3220243af820503ee0bd406c8887017e13dc3128ead1e06415c72d8ac520d902fe2af83c12a6a02fc43f4051972608e402782050472013c2b28011026e049407d8095082e0bd402884f70c4a403c7568f0320ae396c836813d1fbe2b12028c011012a04dc2b281250472013ca44833d27624f3c17a93d701e60f0409d81f503e201440b893ab04be1db425e80e3045a27fa09dc2f5107a03640638a010a522c1c8d78bdb06aa2caa04ac5650022025422980e5826e049204ac239009e081411c804f0aca052404a822b0472013c09d836b0aca0394008833f102a044c0b7812502b60b0407993d72762308493c814f04de06fcab2816d057e031c0e0874f0a9a278450d8a71064a0ad204ac239009e0814008815701d204ec11c804f0aca082441c812505ea1064a448153067e151c08980f327ae4ef40e082a3037202540b8872883730a8ca44815306d6015c0dc81f925ca4f0a0e0c36b274207cc9d541b98a8e1a642f283c3227e25fca28418785aa27ea0abc5650472013c09d82c50293082441c413b8aca20dc09bc2390412013a08bc35514d5044e2c38589131903b62198143080902fe05f942081c750b405fc3ff0b5610ca028c051055243cca3d40bba66a053c2c39520812b2504a3d952102e24f3a041c22b1842002413c4049847207fc02740118472013c0ff80550092020c008809502260cfc2fa4095802204540408239009e0814024811b026e153c04a82e105ae02fa04ac239009e081404181150022046c04081370a9e0b5c08b81b90456225a040c52f0a562702008c239009e012408d80830e320da407a8565010200443ea8781284a08040f99277090e55148df9124802308e402783690106012438c80e301020b8400882c1040a)) (q (ReplayFast.packedGroup 6 0x40400780690aa60abc2a9832303e20652080c0e115462a440088a4b00d2154c19180d9001e020c52f81f106460d3c0d18aa9102e232c3ab81f30d1a2aac0b78249154204fc21d400f81c22a8c00880690202003c0848a4914a228442958c2882132a44191852b013f07dc3d3400f8202004404180690212003c04f8a331422045c521409f80d20424041800f0aa60c8c04f80d914b9003e2b2800f0249027e034855306460364080834f010614ac0d1809f001e297a04fc09f129228ac50982a5137504060088a4b15220c8c0808069069e020c2a9852b0346478c2a58107014205b40df880f03ee2a841388faa82db14ac56382b7147904060418069021215945ad408380d200440418101153e29fc52b852b0646082c5f78aca820304045384127859a281a080ca910022049c5258069064614ac1ae85530201049e1058083955a29c40708aa30022292c04181f100d205b419191db02ae0ff2041caad00d200442a980830546049c5188a4916e22a62093ca3317da2a9a041ca7101c22a8c548808300d205b4070852b0a6e28cc0bb817b024e09dc191876b0ce628720bdc8ed1551049e0088a3302ee284204fc1ef1479020e8f1806980d2047c04f80e113ca153c03481270426020a093c21f00d1027e08d806993c20454034406d85362afa034c565024a0044139806d00d229144dc8a511492074c048c1ff142101a60348a6f045a29e44de854f12ae07fc50a406981c207fc03489c71572049c111406983fe065c04881b7153228640348a9d02f613544d082cd06f6081404f4069836e42b406381f70a9e02042b7957d12722a6c4468068836f065c2a781b7087e141c9c089571286289c42d838714264be4abe8a24836f065c0408a230c2e16844468ac911ca24e41c3809525f22992048c1ff032e2a442a781b727022b2c0488a22836f24e44a1888d10b64e145148351040a2f544f841978a9e0c8c04089c1136a272c21f85072afa455445989cf139a0d2c4e892f9137501b6139841f00da065c5378a15145a29e411f89bc832f01b40708323058a065c51b8ab91706088a0cbc323058a01b4040854f01a606561a6810183ee4552034d2f9101e4da4397863700d1034e5188a3b12ae283a036c0810022083c0698a6f045a28b453c89bd13f210fc2a78bed0a0e0cb49c08a7f14fa24dc49c893d127608c40db888d1172215c42a85df14f60bdc08181010bde2d5c2fc82d11c42009403680a30dce093c0ca80411099034e10780810022038419182c504fe158c1b68197146e2ae41118a03069a305421f8583059a2af455782310a860bdc069843d2009065e19180110a9e0b1c11882b3055e0d341bc858111ca23a445c82d515322a744fe9395032e0a2a16ac43f084a2b22163c011012a1cb4a9d42c5810203844e089c7136e272c2a782b7887e2cb2159c2a9055f28c451d8507147d0aa61918b2c854729bc5168bed14f10a6e0708a3715722fb4111427f864609fa142c9c1136e27445f689ca84ff020407083a103ee2a9c5968a4102ca54ca139c217041609cc20f4277943e28a43628a2484e728cc4e1832d04e6270c04088e5111a01cc08142738b0a29c2132ca7d08ce29ea129ca37147e119c51e41cb9286216c0e5825d070e2734a5e89ba839724e444694b11286216c1a6838704a60ddc13194cd05822ad45058a69159a186c0e5414f9272250c42d826f029e29fc4e8826515a1053e4be89c314e2053c555426f9286216c49c897d145a26dc520814f147d09b651b8a2d14821b1451e41b5946a28b452089f3147e0d4416686f70d7d065e357863b0f9a03bc44d8243049e21140ca8197036a01040ac851084d3301c6044265869a098e196893929aa250a12ec34d03450966196852f0345094e1919112849314b460f40b5898a02d2116c0e114e908a62a082d88447038454a421189860faa103c009169108062c5840e83f3085c90d41f785ae01c20b6c34f02d907d622a807083e716344c441f192f201c2027c239009d03de2978b2881d714c4376401781ee005a03ec5a701d501ee03e800300f5073e21f81ce83872f3477140ab92521932037c0ab038601ba0f5c5f9025249f47d741cf8aa6132c2b441c382ae265a06bc55301ae15b202cc0a900b107061ae92cd092e264a0b3c34f0aa6059a0d1c54f034506fe1a285f483730b3444141a389961caa0bbc325090a476c0ab88e282eb18b4345887912d105c61a285f082df199414940dd961e0b3c06e416d86ba0d645d1416b8aa60c9c42c834f0a5e16041bc80a70146238c47280e32aad05a629788b282cf0b3c5e34163844a0c049c8415b8f9e1324017408d84962392037c5530a5e15b434089372122524c49c888d0a5e068caac806f011a038e84880e282af4244449815392a2524a0a5c327044a052a06cc2c301b105460a887152745054638a8600829f226c2cf414b858605420a4c3811159051ea58888d1272133c2808206828b1fa41be838680b3131402c4141899229d209dc32506e904de067847a81a72ae455d85f9140500be0698649005d04664488252822f4e448498484821b424408c810c81b7132c06d411386962c3207cc35d0a6d0396046869481c7524c3bf932881bb0be447188eb112623841498b130e022c3a06dc355019e241427d91ae81b3033c15a40b98172) (q (ReplayFast.packedGroup 6 0x1cc02494ef0ba603ec11c88150672003c10c8b9d0f3a151c3f894f30b1e1d4c4b9863910fa1b8c33d929526b203740698aa0809301cc084895d00910426039800f0bfe157c551821f154e2784039800f0a8e25cc37180d3001e205419c87f10cce195c9b0823914362aa4550809114a6086417985d729e607ac4ff4073842601ca07ec371138d01ce08d80fd1036087c017807301c3047c4e1407393c22aac50d855300e6536c0708aa708c22a8207ec11f0022292c10f89c313c228cc55583350212174c5518a1b035e045c07e8af305c603c45538645044e406208bca330212174c5b491dd0e5e270c19689e115562a8c14080fd11320bfc0d7889b0532284a07ecaab0f9a0d6407e8a5e8213087c08f89c30022292c039895b14660cb40778aa914362aac5538a5f0cea06bc3e68509132d01ce0398aa2820322345b240ff9dfa3af424d8eec81fb03c40b140f981522a82076c0a91401037651b8af501ba0b8c7038a0281bb280c50f81af065a04a40e888bb11820d4c53140db8cce195c14740d3898a12c205ac2ad068a4ec40df801523863da432b8fab0b6623e438193610066152c3e9836723ba03f494a8143261e448415d80ed05ca25647d08186813b456c1cd84eb08261c148bc40698cda10ca02cc02f022a0dfc034809b00b205bc233800f00260274296820513fe0b343a0809f83fe286a04ec9cb15622b1c07781ff14460274532815d029502760a88541215a5224102946f140e0e945f188e5111a4254a15863529bd0166034809d00b2270a04ec069013e2a84233832f0a5a153c0078a3315520aa488f8441013a239204fc013154d026e08a809b06fd027684a82fd1505026e03489c301362c94556409b82de004c2a7800f15962ac41a882630872135c26188df151102564e18aad06a2535c0478a3280d304540348aab0107158c07a8013091a003c2a3808313ce531c40793a5128e1644978845b013a42b2041c08309962aa2041c00f12ba29c400789c326e224e44a1888d10b652c41c3808300da42b4559871b14cd020e297832315520974519406d859e0be2034c115023601a4555800f00da29fc4e88083098613241468095151d020e2a793711286216c3fb8be314820814506406d801e123403684c309921314041952714da0256388828681070d4400789c315062a8438880818fda4e22036ca7106a2153c19589c280d301a453f8acf13a2132c167806baa764dc2034c09514e1004e10f8013005f0044525401394e2003c034802f042e082c009854f064601ac0b7806d01b2297c550881711961e3c3ab81f30d1a4f8c38291fb0ca901b6296854f091a003c4eb89e313aa0d3424288e522ba425417e805480d7192c555402f80d2004c007854f082e01ac0368a7f13b629f4296832f02de29cc10b8a1502b600bc5368157132e0bf2036c06b00d2004c036402f8a5a1f342a7802e80db2aac556816f13c22a842968323001e085c37a937d23b605dc17e84c9142d01ae0348013001e1594464812480d3004c0348073001e15940b8812480d3082c538848d04da004c3c18069012a01b2034c013091a003c330821700d2121447188eb11262384149806b068a1c949d8874b08fe0374559956b156d01ae24288e3112642442a7806b01021fdc12c815313d5004e105801280d7274436289cc8027045407a8011001e123403587d5033e0db40418817193e52f49b4868d215a085c009809b068d020e08a800f00d6067c4be848d04a60994007819f0d8e072c12e829303f62aca035c1150022003c0418217043a07e403589bd142a27e4094809f14fa05bc5398373029e135c536409f937a55fc41080c1184e29ca035c21d042e020c08a800f0a9e0c8c05a86c701a60d3404f915d00d6130c2648ad104aa0a32069c6c7001e26dc13781b509ae0dcc51740b5801e19842a3957f104210cc3f5838b0dc602d4550406b81de0d3419186a70a9e003c20b8a1b090a1fdc0b488e311ca03fc264889300d5027e1a686c70a9e26d424288e522ba42540078ba7139d020e08a848d04da020c1a68081012b1b14554408394f626f453f85df0e6e14bca07408193a20964567406b888e54fc3fe806b122e123c34388db25d901a613b8a14801f2a4404f80110092003c0348553010229545288b17023e227a040c09f009201a42a98aab0a0e2a9a039caa908ce2aaa036cad108ce2b3a024c00f0092205408f809f042607dc0398eaa8093003c104809f001e01a4036808129de07d4041813d033203e402484c514d61a045324083801e027c036808129de013c034855306be0b8c08f8213050a034c0418a9f083a2b2a041c1f501062a6454984c50d01020e0788bed14a204b4511406d81c201b2040c095001e01a4041811f0101025604f80690a56036c29d809481f3290451581371469036e2958a41147a073c51d409f843e003a048caa901b6297a041ca9f01f22a6a007ca71002201a42a9800f010602445248a5506522c5c1058a508123020c0f880690646040404f4083801e01a40088083149214ac0808a5118520242080c20b001d020e007806901060384191820b02022a540ff8a1916a623ac47082931526027c04081bf153607dcabe4101801e082c0fb852b183e01a2007c0690aa6003c080810903e200445198a4914a2295419482b68213) (ReplayFast.packedGroup 6 0xc6018811513c100c6017820b00e600c40358011005e078403b8a510dea2b2203bcb25155500c608a89e1005e082c553800f005e522420c803121de00ec035807306a202842a8801100ee0c94a3088e311ca424444988c72926446c3fe80c70e5e172433d867d1702292c52f82c3044a0a44064873f04a206c40974077813e00ba018c031005e082c553806b00e60d4420c80a1005e07fc0088a1b064a5184a9e88e311ca224c45e88c70aa20d443fe86ab040a27fc0dc8a4a809f2a345928a8880930d7400784c30992055c1438789142d00c62948aa0805f28cc024803100d600bc042801514e2013c3ed852d0682053c9b984c300ee026c04189c301de2a8c5548a1b089e4bd40d98a5e810700bc0428015042e0252027c02f010a01ac0188a71001e005403b809b138614bc0279373155615441918859154e55fc5518aa925b2133203bc02f010a01ac538807715420d6c03fc0a90b0101de01889c2809f0c8c1ad91528093046c0174031822a00be4f08a33005e01ac03b804f001e292ca6d8aa10a8200c40098aa301562aa412588e52896087c5384031801e292ca6d8aa10a820cd429687db082e00542818aa7135200c436e909500fe1a8c024407f81f614b40078ab91066233c261844101f901de035802f0a5a1f6c2a9804f001e270c525811f0a920cbc538937d23b601dc3ef87e12206012426180130dc618e45508aa3289210cc89293e301620e8c20982290eb22f42017c04f005e01ac03f8083002614bc0078aab1546292c414957f25b20cb45388aa9150613448ed4083805e01ac03f804f001e2aac5508a4b105252c419685ad14e101fe03f80830a5e013c0078aa3154e023c52588cf088226a4541888d0385020e55583590a5e14dc2a9804f00ee2aa4a778a7080ff013c0478a4b154250dca58402f805e270a036c01513a100be007802f00fe01b4555407f80fe01aa017c06b00fe01cc007802f06462a84555852902ce2324554407f809e01cc2a98077954e2dc45254073823e29c2036c6610e4a10649e3842b224901ae00a8aac80c7132c4f540499552292c9408aaa806314b40b7832f0f9e0d642a980f121821a143f288cf0d0226a44d589ad1126423c5aa8441092e12542489095019a032c0e086410c761abc48587df00fe104446e86eb0ef2219c438884d11ea243c03d83910baa078c0ac884500c6090c1208030802f2eec25d4015805e005c035804900da003c02c9489002a536c2b180f50faa2a8c5508151222a137c0dd91788093012400b806b001e0164036801529b62a842a08a33223e02345514015802a270a036c01700b201ac5558bbf1545012600a8049137a005c2b1806b001e016453a875510a62efc53e94db14e60c6c26f8483089e037c3c64033801e2a8446f8a82802f01cc00ac00f00d6005c009806d00d6034c0078017022a082c3258aab104a00544f189d70dee544a00ac06b01a6003c00b81150026205c3258239155615242a9834f15461d543e8929d14be0c0c16193b125ee095c00a90f30c72108a00bc115001e01ac019801700db01b45514017802e034c4f0852d069e2a8437b93948067005c29687db001e034c035854f006601dc0ff81c913c20d3c041958315121324102812704ad020e2a780d3142e081426489f1059a095a03bc0170066034c1918aa700ee278451980f1069e286c06881cc80ef27840078549020e02c405080b700d6153c069834f0e4e0a040858757018e2e6403b82c10576020c0b9865b158101de1a7854f001e0bec12b86e3098613241438a828067005c0b78aa0802f01ac00b81bf1555005e08a801701222aac007854900d608e4407834513ce1bc486f80330ea62a8c2af8bc5181a091494a85e308ae13944ac897f031206ac1de401781a60c8c24680590122005c4f688252a46476a00bc0590a9e003c2a480d300d6203c1a287ef08321b8c0508017014a14a403b40a58646278c06c8a6080ef0a4c22684c504cd005e11c800f08320054035880f068a1bc42c6854921be279c24687d506ce02d48ee8017098601dc8af9295080d0246007806b134a2aaa041c3670ee501b63aa855f01e61f54227911509be12dc209841517a2151487785e12a324ec2035caa901ba01ac04880d3001e04540cf808300da2394475888d11c2038426180a51572036c08940a58ac603d43ea844f222a02942098415051e06ec9d1928d22f217843844113938e0e845cd40e1801e067c2b88aa701b70454041800f0882166c5518a830a5e070a048c06b0092045404882cf05f223944468bcb0b3502465398147137901ae0248565024a01ac06989e101ba003c0b88aa7001e024406d844115462a0c8ad841501c1036e06e8091177a23ac47082cf0aa60c8c15a80c70ae2130c00792030abe48643b1875f01b62b02048c553177a23ac4708449154101ae06982cf09960244089806b1361044e06980910996153c167834f184a270a048c0d301ba003c1a293b10226278406e854f059e0c8c5de82b511d6031c4708d91068a003c9d886b500262a9c048844106ce2a0c8ad839b0a2e104c20a8433273e43bc404880d0fc631bc8fd814300ad044e2a780a1154214a40a4844882130d3c08940e1a90a13741cd8b8921dd03765548aab12e2034e0248a7080e7477c024c2090092013c525404981c2)))) (q (q (ReplayFast.packedGroup 6 0x15e4279800101720bdc41f82f5053a4b6c150833b09821474290916b0869045693d853d082e0f3c07d84090af2021c05a810702260334002819120c1044e78481911da5041e2e585c520f902d67298e631b9e02d47344101973e1e5a07dd42d0562029e1ce91d8810f31bc2f1869f0c6610d2026d2091d523bec02e80650ef9005e20b806b042e083c0ff8213038e028c312801724f6013459e80a7010e02a407d80fd9b8a0f6c6e440fb81f6392c6d98dfd07b2211c72a85a708ea398207dc3db000a21746d840a99c7e36bc6e1885d1bed021e053808701ee02f41fa80a908ea3e2c77888470b4e412207bc005207a3bb442e8e9e810f021c1ee83e31df5021e04383dd1679021e00287911d52211c2d485a7167a40ac82e847501b9013693d8625082e071c043800501ee00840c8818d1d52401481e8efb00ca20fc96d807920be3d4c4349175009903de3128e4b150603462fe85fb18a9021e93d8625007e0344498883f25b6021c0778dc91b860f6c54140ef83223c1c75f8ef109360f7460c40d181a249ec3128417038e03bc0108191031a036c7508d591ff2355c823806505ee0bd414e82a100f20cec18f886f03ae258c495904481df038c54183d907b639542bc8e6281c738fc72086ad05b62a0a068c1a718de178c560403fa4f618940688df71b7637f41ed803f0bf23072068d27b0c4a03442bc8f9101b70f7454140d1a4f61d2454140cd807a47bc06d4017842e083c03580a30c4a303c29e841703fe084c0e38c171c0e31ac17b82f50472254c14187cb0af215dc41880e3019613f40eb81bd158210d45e1880b0b7e161c28e801701a24aa404580ef01ea03dc7b08ec3019a3d9a07bc18b00e23e2a07acdf100e237da077c5a301de03cc0c286af1b7a00fc70540f39c2201c471f40ef8042060c0c8813923323f3c8de88a081170014aa4808a81c73e8400a8a97074a00bc04583f71fad022ea3b8e0c805f3e840708a97002a105c0e383f307e236cc6e48e1100ca009c023807910d221bc84c883b1152022c09c8b990afa168c2d3805302c2202c0178deb03d24c8496187871e71038606e80bd07e20f6471f40bd87ea0fcc05e40df81d2015c5cc40a389ce0e6c051828681bb0f7c81d83f707c240f206dc3dd00dd036602a94ad10ed035e95080d5a376015426940d3830a3802068c367273e0afc59c40cd8d5e00fa065c2f50f520bda057c9d713d602bc36089d881932a844e189e1166a292a062c1911ff102ee05d8df703263e2a05dc18f031a38fa05bc8af1ffd02d6356803e8163124c08240a7814e2c041f385b0815b0ffc7d340ab8f16081a054cdb307ba3a82053cb01014e0fa41e88e3e814f38d41ee9024814b420483e86af20c9004600882691745028e21b91290815027e83f83ab213a1e6a04dc8232689025629f82148123155c206408f869e4f12046c35106f20b8411588e302322392042c43300b1020e2ac89648103172c02183b8801f003c0ce407f801e02b201fc00f007d01de00788b680e7003c0f34071801e4722037c00f088901b6007844a80d7003c55240178ece005a033c53f104615ea031c7d70fb2164a02cc00f00e1013e40c804f00a1015600788d300e101461b58092809f2dcc9454049801e246c22540358aaa0d443e780ef0a721e242d090911126524c994937b24b61d0c24c890d00ce05d2019d40701a900c633093e2805f00bc0188e6107e2393a018c3f707e64172017ce5920d60fd48294015930e084400a83ed07d240ba00ac3f52051004e3a886028023301c5d0400f8022292c017820b00ee00c4a6d852f001e004c03684c3006a150446f8015089e086c49c803300d61544153856e802b00bc00a81c50092013c2648ab908820e5c07b8a1f03fa0502027c049005e2a24543805900aa013c0378a6d03fa285a024c0152ac100d603b803129b62a82018caab002700bc104806d098600bc0358013001e151c5388051041600c403b852f15460124388831d089e0284240825b006a0b0c062807314c901261a880f90b0100c601781ff006213140a289bb14c21c44024405180d629c41918013116a167c4718893002a2ffa009c06b00da00bc03b81ff14e20144009820b0e2201fc024c351001e123402c804901020152009c05114e201dc035800f00da00c42b2806300261984041852f098652945c2865310c9018e031807f954646cc553807382d62782031c48d00b2479c0b5806280a329c403b806b06a200bc03680310aca082c028808300fe2aba028c48d098a0164558816b00a101b6017808500da01ac03b808f04121544297856d12722234a589095001e0054039808d11de226c04d8bb714e629d45e48a7a811f00bc10480770a5e01ac2a8856d1272223477180a12962250c42d89371126021404792e30fd20e1c53d8a73063a29d2047c02f03fe1544297856d1286216c52c8c23142501b603680770aa600bc0f0852f065a035c2b680a7014624dc49c80e3020101b60428553005e078400a806d0a5e0cb406b856d014e028c49c80bb111a4b348d7877f16c902364ed847d13d9021601781e100d6154403b852f0ada24dc49c888d16ca3b8c05380a301c6250c42d81ff04120054042809b236629d46118a1e810b276c61189d4810746cc09240778062270a039ca7d14d20b0c5db406d80da) (q (ReplayFast.packedGroup 6 0x3fa01ec03d004a0104002403d9db23b8476b85cf008600be8f7806e804b060c4ff401d8d422cf4310805f0bba15aa00dc0d501b1005e00b8eed07e63bbc0568ef6802f0f741f08ef9015a3bfa007c3cf082e10cc99d800f07ba0f5c774400f9d923b5c776817d1dcd00360cd92a30865001e20b81c7001a00146e28e751df600840c8859d0b7204d400388a9057a01741e780b507c6138c07b92a9131649ec04f400d8a7a105c0e3800d24f6021c00b800f1b92372c3568c1b09da1022007c01d001e0134782400f8086006c0c88ecf0d5a003a00dcc05003500767788ec91ce6064400e4017802e0fd41ee8ef0802f03f46e1400d801a00bc00b8dc70af2373a00bc3f51e0215e4784400d8176105c0e3801b001a36f476d801d1ce1003605d8777038e005c006401b8eee3b3402486ad1d9e3b4c40c86a0802f105c0e38021268201d442f91072272011c775839b167900366dd8da707523722000c41700d6048410b820f03fe084c0e38017000200341e7803d003637146de8dbb1b4e009c03280bb1b92009489c40659b8a105c05480711b85006e01e821303fe083c10b806b0242005c000800d079e105c0e3801b000a482476c8e75030601d442f886b220e01ec0989139047203b477d81a901822fa4794401b807a01ac10981ff041e085c09080170002003405383cf082e071c00d80a9237627fc02081831dae3b74026c0e30101010676180711d91006e05d8047003639c4737807500424cfa00dc01d1d8601045fa801b10c1007600e859d227216e44548007057a2fd2023cedb1cee3b3403a801d10be21ac883807b026203b411c80c11d7100f6035821303fe083c10b8121002e000400680a7079e105c0e38099008e01e401e804d00d21022026c61f237616fc06680650042013400a8e9325363a8a032cf8d01ea3d82026c02103063a4c03280fa807b00f40029209009a187c8dd808b03063f3474a8fd900ca1fe41db408b80ba217c88381350262169c11c81a917d24b848044079808e084c0ff820f042e01ac09080170002003404c80a900f10136045804c80f314f401f81c7079e105c03c8f671d2e036c00a407981ea01b67578fad03060052023c20f13fe01ac10981ff041e085c09080170002003405383cf008e022c7068db1015246ec71d863d1c99011e10981ff041e085c0358121002e00040068099018a029c1e78417038e03bc0798c7f1b66384463e8e0700ca009c02382f705ea01e4141806d10d2397c84c85cd017103be10981ff041e085c0358121002e000400680a7079e105c05491bb01de01c472080f583d228ca077ce0b1c2a0edc071d18f00dd029e33580a68153085c10780a8818b084c0ff820f042e01ac0908017000200341e78417000a37f407a80a98bb6066c30f866b086502661e7853d082e071c2f680030052381c635808b05ee0bd411c81011be21a9407a8bad1c024a84036c22b0d42069c2f08367275100a620b8029000a37c46d580f500ca22c4700803fa542069c99085e1250a10d2014c59d108e36c40128135026600ac11c80c11b510096452801b923201ba001c3cf082e071c01e8025000616741554003879e105c0e38005084e00547418e7f073a0e7c2e38003019a3a12001c1c7082e0054647853d0036000c00f88b11cf23a3c04c81a5034e17845d2859280370e4c94d88611d1e2464990806d0d5e3a3200ac03d00ca00743be8bf4801b105c0e38625007e02a400a800d167a381c17b82390176038c00d8025807a06440c580c51cfd006e0808dab00ca03bc03c801b005200946fa8dd1075e2c649224101830a36b4032802722da4602071c0e31b6637f4032802701f701e4077c86b122e01ba071c03d01b63a2c062c065003a031206dc03d0306008474b8065018b4ac403c40bb8176372476d81831d9902ee05d8dbd030a36ea05dc19115dd003600a8625001a00bc6e383f51e0100be1f983f11b91003600a8625082e071c4ff8e071f420bdc17a83f307e22a5c11c82831b6638440178065004e011c00680790792221443485bf1cbe426405cc1e902c100563128417038e00140458b3d002a02d405c859d108e36c41fb8ea68173105c0e38ea9108e16542d185a7075e416482e800d0cda543c1e440b59b8a3bec1fb8ef881531894034409f9db23bec75e8efd0b3a057a01fc625007e01a62bc87cb13fd00fe31289ff1f4203845414001802e01ac29e8417042e083c0ff8213038e49ec04380690002157408095150af200fc312809f01763dc40628e1e813f189405a403f81f61022000c53d010e49ec00080fb081215e47c8904b207e413c04f86ad16b1000629e808724f6105c0e38625007e15e400080f701522cf41fa904a807f189493d8417038e00fc05ac0f7015202f459e403f8c4a49ec077803f01c602f40c8805f208d027e7238191209501a60ff821700d614f40438017041e084c4ff8115000201a42ae862524f6027ca8a80db000a06440c69004813f044c06e8a8280d3084c0ff820f042e01ac00b811d13fe0454000862524f614f420b80b50aee20c41a180690cda027c21a800d0a3a47f40bc82970b7e039c07780b902272a0c083c0e107b63952077c6a10a3e037402f40b98c4a49ec20b803f07ba033407740b58d4211cc05a810700be044c06690648003189493d853d0aea) (ReplayFast.packedGroup 6 0x18940cd801b0026228c27480b3222e015c063801913c2423c5564003879e14949128003000a1ea406580d1154e001c1789004800f2aa41788a5f1466210c3558678800b20c43508aa7041a029483086ab20f5000e23185250b7a489445184e92a8a2424135825f0f8a1a4c1b7400180d604740908217041e07fc10981c7000225340028003154e001c350800d001e006428f400f8bf61a8400c8fad1cbe060c1ee884f24f6411a006c01f166d001e2ae881902aa1e5c4ff88190f95000e002800700d600040908217041e07fc541853d082e071c27f84ed0d421024205927b0736003400c80110006003a008ce5f00da3f9a007c0d31c290036350853d082e071c5ac801d001a000c014400d9cbe00547574005800e01ac000894d0242085c10781ff0426071c00283cf001d001600b8417023a2fec006801310ee00440028b3716b2007e5838ad516422d740418b5e803b2c843428b5e800b21dc0028019954e0a7c51940058032001470083dd1f19006600c8e411c2a39341ec81811cae1ef4714401983063f441ee8fd88023004459e401781ae1a82008c87700be0042009c5dd267618842d784328023004400981831fa23f640178fee8027010472040119c02010c7c6400f80d600043bb853d082e048410b820f03fe084c0e3805509da029c30786a1013a1aa41f786cf0022007c060800f0716438420180390a3a145c93d857b0f3e1eac11a80131732014c1e08017003a00647bd8fb71f4a455c7a14019931e00647ba401da68216a4039882c802f005c6ef8dd11baa376c2368dd2802f008c00b8f1b00ee3c7a00bd341004a0634791400f8002183c04e806b024207fc10b80550d421aa41f78213041e14f427680a70022007c0608007082e071c00780170f321eac2bd85170ab643840cd803b008e00f401593d3003a3c7479a8f3d004206340d0401d803a04147878f31092e3cba023c6a1009100ae350803d008600940c680151cf5005e00780010c1e0274035812103fe085c02a86a10d520fbc109820f0a7a13b40538011003e0304031811d002e00ac2bb804706260c5411986df09460134182842d03bd01367928dd7004a3c52023c001042607fc035811d00aa13b4053860f00c6085c35086a9041e14f41f78011002e1e7c04e8121003e03040038417038e1b84061851d21c2066c01d8047009337746ed80b11bc1011e01e8047000a007478e40478b4e0634177403d9e520074795403b9e2e376479380471cf9007e19d822f0e0e09e2007c213041e085c035853d000213b405381ff00aa1a8435483ef00221b3c307809d00c6001c3bb8417023a04840e3800f00561e643d586d90af6145c28d855b27c643840eb81dd03360c7c1b782830e0e007c9e9803d1c8e3e44012803b1f7900f6350803d0086009401d8fc10092124c7e24043800a01c400e8f6a807b1a8402081050086124c01e8dfa808738640388e50808338540388e4c807b0edc08288ff0926441c711882d0499007e00f8041007a010a020c6a11c7a391472080411bd100f601e8247149500f671580611bcd007e350801f007a010c01d9269203601847a640498d42041480d807f2019010e7a08af501f2293a01ec03d00763e4201ec6a11fee3fec05b81048077063412389f48057084c107821700d614f400084ed014e07fc02a86a10d520fbc00886cf0c1e018c0038777082e04740e380170aee1e7c11a802b0506180c28e90e1033600ec9e9803d00863a947c78ffd008f063400a40438086422400e90668087173c03080cd1ea900f67218ded00c239aa01dc03b1c86393c0388e16807700ec012800500e23e3a01dcfdb1fe23f4c017c5cf019900ae35086a907de128c015819b073e53a406f402b9f923e0c0128e36802f14f42bd87c30a364f8c0f2869303ae0774aa740118f660042007c6cf0eee1b8c00780118f724a442bd85152782004c176400f8dc60284350827d001e005c00c8fa31d1200440648014803b172c06640198dc6028413e86a108d629345588a35053e3de200bc6e3014209f46fd8df308d62932007c0a10b4e0f2c127802b1142229c454917512f60af437f846b001e016c71e83b71cad003e93d819b08d238cc00a8e9c800f01ac00087770a7a048410b820f03fe001c007927b0336176c006843321c2027432d83cf09da147428b86cf0af61ee43cf87ab2782030400b801d005e006476380251da900be75a80251d6d007676880251dbd00664c7884b049e3b1200bcdc11b7e37344c78db8801f07fc107821700d6048400080070a7a005c21990e10cd6145c00d800f0f3e1e942bd400f88664a5400c84ed2676003c6e28dc31b9637041e8805e801f105c007401988664a5420b840326760064007c00f007900666e28dcb1b82371c1f2805e802f07fc107821700d6048400080070eee105c2d7801b0d421aa400b8dc51b86372c00c805f00e213b430783ef1b7a1b3c251912d27a60a0c349803b255600ba00cc3d91b8e02b46e7401783fe085c107806b0002084c090811d000e16bc00d86a10d52303c29e8417002e0074276860f073e0fbc36780430ea21e7c3ac84a306de03a42bd805727c600640eb81dd297d010e3508777007a128c89693d3050600ec955802f1dea3bcc7778ebb0083125c082402f8d4200bc78680611d8100be2e58105005e))) (q (ReplayFast.packedGroup 6 0x2aac3978325004a001c0358059001200b40058aad0aba204c40293790126546c33d830311c623a49f4804b2122215c553863905021ac455184e1003d002e006802f064a1ddc012834f000e130c02c806b0ab200ec39b951b11c623944739091111a21549949493008a270c0058023043a209c0088863154227fc39686e309ce00c2006c025000e01ac0078329069e03ac0068aa109b62a8a014c00114350066012823d00d6003e09089c2800f01ac0908041004a006400780010072001c4e1951b11ca223401480232962292a014c05915560d5c0354023aa36238c449925b00d600ac5558205000a008a00cc00f00d62ab43048aaa801f001c5258025000200e402c89c329b6546c472800f1541004e4e1823d1435001e012823900d6016400080130c72006401e8089008200e41a7951b11c623948488893111a010c2ac93832652524c3fd925b0e5e00a401f8aa7041620ac36586590c86001c0f4853921ce2aa47f086e5021900a62ac834f000200e4a8d88e311261fec02c806b00520044415861c8053000401c951b11c6224c92d8559069e1fec3fa802b1556270c0148034808700040358059002618e400c8aad103a18245538aab007f191450d403d80d6016400986390aee0066035853d27c615ea009c9c3007a05fc0358059005a00fc304801100322ab400a80410052004c1dd84bf155100fe000802d16f200fc020c02d14e100f601689c3007a29c4000802d16f200fe1a7837911ca42549928aaa807b01640088aa700d618240168a71155a1564000803910b227fc1028a3280770b243a34021804204ec16983d280730c9c56d403180421e5200bcaad001201ac0008121007200c4397805908f2279c2ae881902aa14f400b8909070a130c01f8123007629d452c89db166629ca01dc03b007900fe53289e915722ccc558403d94d227b40848abd16622ad201dc03d017e00ec50f85a5142500ee11e803b062d00f64ea89d913620d2c11d403b926a271a01cc00113c2055402c8123017e14f448484c30aba20641c2801714be00e45518a1b146629c45508281019e50c48488289012d00e60aa8059024602fc29e89090986157440c8385002e2a8c50d8a3315420a0406781af113a50c4462872f03da19ec5d840378bda007c2739348806b1bbc55640058032292c4ff802d00b201ac00c8003002a04740908a71006a0bb40198823298a0064a1e809b09d21c441018b4d0cae0c1400286930afd00d60358059104653140018015009e253408e80190a8e08dc090803509d21c44143812a806b00d401b8583166a0d444f74037859a529c4da4035859a529c50e403393fe0324538403190320142017c12100d5009e0d7868524b626a484a88bd01e20d6c3e783330fca2b7c314894f108a1f7429880270da601f2016c12300d500ae0b28aa6805301ac19f88fd155a00040358a1b064e078400c80252a36008c47188e50a66424444681032a86524c0729328804b00244f04023864e546c47190911126524c9bd8aa91542031c39787370f422a8a010c5fd1505007e2fb8a82803b08f401a4011802201aa00dc09500d5006637e806a801714cc005401780d6157c40c84e30af601ac47984e30abe1d5428688cd096e014c442805500d5005600082208027389400981ad14f5004e16982cb14b1004619f882727d1001e20480071505003e2a08539212a086c992851d158500361bc88e30a721bcc472888d21220244047400380b2000c41086610d9a182c30980031042218c9f48703060e0ae2001c06b0006208429f857b00620162001c0030d721ec43c940039042000c43180588007087441086fd00061c3c006853f0d7a437c6da811d010a053418183050f6a13a4276909d248e039c0168e0713fd0036387868e80130474035400781ba038405e81071c79001633388d48003000402c40038ab6138c0334001800a000c035853d0002076c21a84130a4a10cc2de820f244a4f8c0ec81d5023a048410b8213000e00242bc89ff1506522c2c98bcf285208bc9d588310692003440180cb0402424496786e3018e29c400788e5212a09d408584f927f62aaa004c53d0af6110c2708676800f01ac00081db086616f41079225023a048410b81ff042614f40ed8435082614949f181d903aa002460789ff1546004405593ab063e164c11580e9154e004c5388783000d004e8378057007e17944064007800e238c4498033155900465518349001a42444498011154e2ab446181650ff900463d48294801b0d244ff88e3000f29c40078379129a0c9c19489ce800b000c035853d0002076c21a84130a4a147421985bd041e48949f1811d0242085c0ff821303360014a16861f0c4a17641ff928d000e249c304803704c2081c1a4836f0576031c4ff8aa3001a238c538800f97ae0de419389cc801b42449c789e0800f01ac29e800103b64f8c2198217041e07fc08e84350a3a104c00180050c4a0ffc2bd819b0b7a187c2ec928d0146163ca168525244a07640ea812104261c8c41894210f52032c185827b014227fc55180af05022264848888d11c604445eb810f2a1900162de9225000a21b4310400589da0fbc2bd822f0e0e266a001c20f13fe083c00081db086648941e7846312a601ac29e843508260754607811d042e07fc1098003079e118c2de9225023a) (q (ReplayFast.packedGroup 3 0x100401b8aa0801b006c19f86e311fa0bc4210400b800201ac0908039000600941a785590ff62bac4d74009802212b42f884590cc20c2453b4005804a0d3c00b855900061fec4d7885b28c200a2001c003000a082c5538025000200bc0098aaa800b002c554800500060094003800100d6138c0048a3f141e28dc00e8598801300a4003806b09d2138c00287f500160094004802d064a0034007821d006a04844e1808d0065003e55380150c8a05fc013400d80062aaa002c00b0019000e0058005001a0004035812100720094a8d88e31126496c0158003155100160058205000a2aa2006c0171551002e0008a1b001a) (ReplayFast.packedGroup 2 0x104014800100060094003806b00122a9c10e800515560d3c26180eb13fe2a842738020800b001455440098052000400c8aaa80030014554800100b201ac0908039004a002c556951b11ce21540168005102600245538003000e130c007800d1495003e1a782cf1d32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37985 : (runProg 6 (evenMask 217) (s37985,get4 s37985 0) p37985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h39 h64 h72 h76 h80 h88 h103
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4089 u12 12) u39 39) u76 76) u103 103)
  have u81 := (R (R (R (R Z4090 u12 12) u39 39) u76 76) u103 103)
  have u33 := (R (R (R (R Z4091 u12 12) u39 39) u76 76) u103 103)
  have u97 := (R (R (R (R Z4092 u12 12) u39 39) u76 76) u103 103)
  have good : Claims4 f s37985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3242,(R Z7704 u64 64),(R u1 Z3 1)⟩,⟨(R u88 Z1231 88),(R (R Z4945 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z1865 u104 104),Z5715,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2650,(R Z6802 u68 68),Z2650,Z2650⟩⟩,⟨⟨Z317,Z3422,(R Z7845 u64 64),Z317⟩,⟨Z1359,(R (R Z5012 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2183,(R Z6012 u68 68),Z2183,Z2183⟩,⟨Z2792,(R Z6948 u70 70),Z2792,Z2792⟩⟩,⟨⟨(R Z694 u16 16),Z3645,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1483 29),Z5174,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),(R Z6372 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2972,(R Z7152 u71 71),Z2972,Z2972⟩⟩,⟨⟨Z991,Z3852,Z991,Z991⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5471,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2496 49),(R Z6652 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3061,Z7524,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3301,(R Z7733 u104 104),(R u1 Z38 1)⟩,⟨(R u88 Z1249 88),(R (R Z4961 u12 12) u76 76),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1937,(R (R Z5767 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2677,(R (R Z6831 u68 68) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z459,Z3488,Z459,Z459⟩,⟨Z1391,(R (R (R (R Z5029 u12 12) u39 39) u76 76) u103 103),Z1391,Z1391⟩,⟨Z2219,(R Z6080 u70 70),Z2219,Z2219⟩,⟨(R Z2837 u103 103),(R Z7003 u70 70),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z3715,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1500,(R (R Z5332 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6432,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2992,(R Z7214 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z1024,Z3878,Z1024,Z1024⟩,⟨Z1752,(R (R Z5534 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2528 49),Z6704,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3084,Z7546,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3320,Z7776,(R u1 Z91 1)⟩,⟨Z1316,(R (R Z4978 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2047,Z5800,Z2047,Z2047⟩,⟨Z2745,(R Z6852 u68 68),Z2745,Z2745⟩⟩,⟨⟨(R Z508 u76 76),Z3536,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1413,(R (R Z5047 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2241,Z6180,Z2241,Z2241⟩,⟨(R u88 Z2873 88),(R Z7064 u71 71),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z924,Z3763,Z924,Z924⟩,⟨(R u93 Z1534 93),Z5376,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),Z6536,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3015,Z7313,Z3015,Z3015⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,Z5613,Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R (R Z6738 u68 68) u71 71),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3100,Z7581,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3353,(R (R Z7807 u64 64) u104 104),(R (R Z166 u8 8) u12 12)⟩,⟨Z1342,(R (R Z4995 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2139,Z5942,Z2139,Z2139⟩,⟨Z2774,(R Z6871 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z557,Z3613,Z557,Z557⟩,⟨Z1443,Z5141,Z1443,Z1443⟩,⟨Z2273,Z6260,Z2273,Z2273⟩,⟨Z2942,(R Z7105 u71 71),Z2942,Z2942⟩⟩,⟨⟨(R Z962 u17 17),Z3813,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1583 93),Z5397,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z6596,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3038,Z7492,Z3038,Z3038⟩⟩,⟨⟨Z1148,(R (R (R (R Z4929 u12 12) u39 39) u76 76) u103 103),Z1148,Z1148⟩,⟨Z1827,Z5671,Z1827,Z1827⟩,⟨(R u113 Z2613 113),(R Z6762 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3182 u64 64),Z7616,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3260,(R Z7709 u104 104),(R u1 Z9 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z4949 u12 12) u76 76),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5731 u39 39) u103 103),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2654,(R Z6808 u68 68),Z2654,Z2654⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3430,Z7849,(R (R Z325 u8 8) u39 39)⟩,⟨Z1369,(R (R Z5017 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2187,(R (R Z6026 u64 64) u68 68),Z2187,Z2187⟩,⟨Z2805,(R Z6952 u70 70),Z2805,Z2805⟩⟩,⟨⟨Z724,Z3661,Z724,Z724⟩,⟨(R u93 Z1488 93),Z5234,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),Z6384,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2978,(R (R Z7162 u64 64) u71 71),Z2978,Z2978⟩⟩,⟨⟨Z998,Z3857,Z998,Z998⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5477,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2507 113),Z6668,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3068,Z7532,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3305,(R Z7741 u104 104),(R u1 Z42 1)⟩,⟨(R u29 Z1261 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1945,Z5775,Z1945,Z1945⟩,⟨Z2681,(R Z6835 u68 68),Z2681,Z2681⟩⟩,⟨⟨Z478,Z3495,Z478,Z478⟩,⟨Z1400,(R (R (R (R Z5033 u12 12) u39 39) u76 76) u103 103),Z1400,Z1400⟩,⟨Z2225,(R (R Z6100 u64 64) u70 70),Z2225,Z2225⟩,⟨Z2841,(R (R Z7010 u70 70) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z894,Z3729,Z894,Z894⟩,⟨(R u29 Z1504 29),Z5349,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),(R Z6448 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2996,(R Z7240 u104 104),Z2996,Z2996⟩⟩,⟨⟨(R u88 Z1033 88),Z3882,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1759 u97 97),(R (R Z5551 u39 39) u103 103),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2532 49),(R (R Z6714 u68 68) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3088,(R Z7551 u64 64),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3325,Z7784,(R u1 Z101 1)⟩,⟨Z1322,(R (R Z4982 u12 12) u76 76),Z1322,Z1322⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5819 u39 39) u103 103),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2752,(R (R Z6856 u68 68) u104 104),Z2752,Z2752⟩⟩,⟨⟨Z524,Z3566,Z524,Z524⟩,⟨Z1420,(R (R Z5052 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2247,(R Z6204 u104 104),Z2247,Z2247⟩,⟨(R u88 Z2881 88),(R Z7086 u71 71),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z929,Z3769,Z929,Z929⟩,⟨Z1553,Z5381,Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z6552,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3021,(R Z7331 u64 64),Z3021,Z3021⟩⟩,⟨⟨Z1101,(R (R Z4916 u12 12) u76 76),Z1101,Z1101⟩,⟨(R (R Z1814 u97 97) u103 103),Z5621,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2586 49),(R (R Z6742 u68 68) u71 71),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3104,Z7594,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3372,(R (R Z7816 u64 64) u104 104),(R (R Z244 u70 70) u71 71)⟩,⟨Z1346,(R (R Z5000 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2151,(R Z5968 u68 68),Z2151,Z2151⟩,⟨Z2778,(R (R Z6880 u64 64) u68 68),Z2778,Z2778⟩⟩,⟨⟨(R Z561 u76 76),Z3617,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1454,(R (R Z5149 u39 39) u103 103),Z1454,Z1454⟩,⟨Z2280,Z6276,Z2280,Z2280⟩,⟨Z2952,(R (R Z7129 u71 71) u104 104),Z2952,Z2952⟩⟩,⟨⟨Z971,Z3824,Z971,Z971⟩,⟨(R u93 Z1593 93),Z5405,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2456 u64 64),(R Z6612 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3045,Z7496,Z3045,Z3045⟩⟩,⟨⟨Z1167,(R (R Z4933 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1831,(R (R Z5684 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2617 113),(R Z6770 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3200,Z7621,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3292,Z7718,(R u65 Z21 65)⟩,⟨(R u88 Z1240 88),(R (R Z4953 u12 12) u76 76),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R (R Z1894 u33 33) u39 39),Z5754,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2663,(R Z6812 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z415 1),Z3455,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R (R (R (R Z5021 u12 12) u39 39) u76 76) u103 103),Z1376,Z1376⟩,⟨Z2193,(R Z6048 u70 70),Z2193,Z2193⟩,⟨Z2818,(R (R Z6958 u64 64) u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u80 Z757 80),Z3670,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1492 93),Z5296,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R Z6400 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2984,Z7202,Z2984,Z2984⟩⟩,⟨⟨Z1005,Z3864,Z1005,Z1005⟩,⟨(R Z1733 u33 33),(R (R Z5487 u39 39) u103 103),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2515 113),Z6681,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3075 u64 64),(R Z7538 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z61,Z3312,(R Z7753 u64 64),Z61⟩,⟨(R u93 Z1292 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5785,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z6840 u68 68) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z492,Z3501,Z492,Z492⟩,⟨Z1404,(R (R Z5038 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2232,(R Z6128 u71 71),Z2232,Z2232⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7026 u64 64) u70 70),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z904 u17 17),Z3739,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1508 29),Z5359,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),Z6508,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3000,(R Z7270 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1763 u97 97),Z5592,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2552 113),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3092,Z7559,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3329,(R Z7797 u104 104),(R u65 Z128 65)⟩,⟨Z1328,(R (R Z4987 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u109 Z2115 109),(R (R Z5825 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2759,(R (R Z6861 u68 68) u104 104),Z2759,Z2759⟩⟩,⟨⟨(R Z533 u12 12),Z3582,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1428,(R (R Z5056 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2259,Z6220,Z2259,Z2259⟩,⟨(R u49 Z2895 49),(R Z7092 u71 71),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z933 u81 81),Z3793,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1557 29),Z5387,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),(R Z6568 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3029,(R Z7361 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4920 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1819,Z5639,Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R Z6750 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7601,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z265,Z3380,(R Z7826 u64 64),Z265⟩,⟨Z1350,(R (R (R (R Z5004 u12 12) u39 39) u76 76) u103 103),Z1350,Z1350⟩,⟨Z2159,(R Z5980 u68 68),Z2159,Z2159⟩,⟨Z2782,(R (R Z6888 u70 70) u71 71),Z2782,Z2782⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3632,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1462 u76 76),Z5162,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2291 u76 76),(R Z6292 u64 64),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2961,(R Z7139 u71 71),Z2961,Z2961⟩⟩,⟨⟨Z981,Z3829,Z981,Z981⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6626 u64 64) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3049,Z7513,Z3049,Z3049⟩⟩,⟨⟨(R u88 Z1175 88),(R (R Z4937 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1835,Z5696,Z1835,Z1835⟩,⟨Z2640,(R Z6793 u68 68),Z2640,Z2640⟩,⟨Z3208,Z7630,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3296,(R Z7726 u64 64),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z4957 u12 12) u76 76),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1925,(R (R Z5762 u39 39) u103 103),Z1925,Z1925⟩,⟨Z2671,(R Z6816 u68 68),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z441 65),Z3462,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R (R Z5025 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2205,(R Z6068 u70 70),Z2205,Z2205⟩,⟨Z2831,(R Z6987 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z807 80),Z3691,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1496 93),Z5320,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),(R Z6420 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2988,(R Z7207 u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u88 Z1016 88),Z3874,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1737 u33 33),Z5522,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2524 49),(R Z6688 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3080,(R Z7542 u104 104),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3316,(R Z7767 u64 64),(R (R Z87 u68 68) u70 70)⟩,⟨Z1307,(R (R Z4974 u12 12) u76 76),Z1307,Z1307⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z5792 u39 39) u103 103),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2734,(R (R Z6847 u64 64) u68 68),Z2734,Z2734⟩⟩,⟨⟨Z504,Z3512,Z504,Z504⟩,⟨Z1409,(R (R Z5043 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2237,(R Z6148 u71 71),Z2237,Z2237⟩,⟨Z2867,(R Z7047 u71 71),Z2867,Z2867⟩⟩,⟨⟨(R Z908 u17 17),Z3759,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1530 93),Z5369,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),Z6524,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3006,Z7279,Z3006,Z3006⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5608,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2556 113),(R (R Z6731 u68 68) u71 71),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3096,(R Z7565 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3337,(R Z7803 u104 104),(R (R Z162 u8 8) u12 12)⟩,⟨Z1335,(R (R Z4991 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u109 Z2128 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2769,(R Z6866 u68 68),Z2769,Z2769⟩⟩,⟨⟨Z551,Z3591,Z551,Z551⟩,⟨(R Z1438 u12 12),Z5091,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R Z2268 u12 12),Z6240,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u113 Z2928 113),(R (R Z7099 u71 71) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z943,Z3799,Z943,Z943⟩,⟨(R u29 Z1567 29),(R (R Z5393 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z6580,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3033,(R Z7382 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u88 Z1132 88),(R (R Z4925 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1823,Z5666,Z1823,Z1823⟩,⟨(R u113 Z2603 113),(R Z6755 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7608 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3405,Z7835,(R Z270 u8 8)⟩,⟨Z1355,(R (R Z5008 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2178,(R (R Z6000 u68 68) u104 104),Z2178,Z2178⟩,⟨Z2786,(R Z6903 u70 70),Z2786,Z2786⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3639,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),(R (R Z5169 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z6364,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2967,(R (R Z7145 u71 71) u104 104),Z2967,Z2967⟩⟩,⟨⟨(R Z985 u81 81),Z3843,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5462,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2480 80),Z6640,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3054,Z7518,Z3054,Z3054⟩⟩,⟨⟨(R Z1200 u71 71),(R (R Z4941 u12 12) u76 76),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1846,Z5705,Z1846,Z1846⟩,⟨Z2646,(R (R Z6798 u68 68) u104 104),Z2646,Z2646⟩,⟨(R Z3233 u64 64),Z7699,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3244,(R Z7705 u104 104),(R u1 Z4 1)⟩,⟨(R u88 Z1232 88),(R (R Z4946 u12 12) u76 76),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5716,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2651,(R Z6803 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R Z321 u8 8),Z3424,Z7846,(R Z321 u8 8)⟩,⟨Z1360,(R (R (R (R Z5013 u12 12) u39 39) u76 76) u103 103),Z1360,Z1360⟩,⟨Z2184,(R Z6016 u68 68),Z2184,Z2184⟩,⟨Z2794,(R Z6949 u70 70),Z2794,Z2794⟩⟩,⟨⟨(R Z695 u16 16),Z3647,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1484 93),Z5176,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z6376,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2973,(R (R Z7157 u64 64) u71 71),Z2973,Z2973⟩⟩,⟨⟨Z992,Z3854,Z992,Z992⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5472,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2499 49),Z6656,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3062,Z7528,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3302,Z7734,(R u1 Z39 1)⟩,⟨Z1254,(R (R Z4962 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1939,Z5768,Z1939,Z1939⟩,⟨Z2678,(R Z6832 u68 68),Z2678,Z2678⟩⟩,⟨⟨Z465,Z3489,Z465,Z465⟩,⟨Z1394,(R (R (R (R Z5030 u12 12) u39 39) u76 76) u103 103),Z1394,Z1394⟩,⟨Z2220,(R Z6084 u70 70),Z2220,Z2220⟩,⟨(R Z2838 u103 103),(R Z7005 u70 70),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z3719,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1501 29),Z5340,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6436,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2993,Z7216,Z2993,Z2993⟩⟩,⟨⟨(R u88 Z1026 88),Z3879,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1755,Z5541,Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z6708 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3085,Z7548,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3321,(R Z7781 u64 64),(R u1 Z92 1)⟩,⟨Z1317,(R (R Z4979 u12 12) u76 76),Z1317,Z1317⟩,⟨(R Z2051 u39 39),Z5807,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2748,(R Z6853 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R Z509 u76 76),Z3538,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1414,(R (R Z5049 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2242,Z6184,Z2242,Z2242⟩,⟨(R u88 Z2875 88),(R Z7082 u71 71),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z925,Z3764,Z925,Z925⟩,⟨(R u93 Z1535 93),Z5378,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),(R Z6540 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3016,Z7317,Z3016,Z3016⟩⟩,⟨⟨(R u93 Z1088 93),(R (R (R (R Z4913 u12 12) u39 39) u76 76) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1801,Z5614,Z1801,Z1801⟩,⟨(R u49 Z2577 49),(R (R Z6739 u68 68) u71 71),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3101,Z7582,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3355,(R Z7810 u104 104),(R (R Z167 u8 8) u12 12)⟩,⟨Z1343,(R (R Z4996 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2145,(R (R Z5956 u68 68) u70 70),Z2145,Z2145⟩,⟨Z2775,(R (R Z6873 u64 64) u68 68),Z2775,Z2775⟩⟩,⟨⟨Z558,Z3614,Z558,Z558⟩,⟨Z1446,Z5142,Z1446,Z1446⟩,⟨Z2274,(R Z6264 u104 104),Z2274,Z2274⟩,⟨Z2946,(R Z7122 u71 71),Z2946,Z2946⟩⟩,⟨⟨Z967,Z3816,Z967,Z967⟩,⟨(R u93 Z1590 93),Z5399,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2424 109),(R Z6600 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3042,(R Z7493 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z1160,(R (R Z4930 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1828,Z5676,Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R (R Z6763 u64 64) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3195,(R Z7617 u64 64),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3261,(R (R Z7711 u64 64) u104 104),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R (R Z4950 u12 12) u76 76),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5734,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2659,(R Z6809 u68 68),Z2659,Z2659⟩⟩,⟨⟨Z406,Z3451,Z406,Z406⟩,⟨Z1370,(R (R Z5018 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2188,(R (R Z6028 u64 64) u68 68),Z2188,Z2188⟩,⟨(R Z2810 u39 39),(R Z6953 u70 70),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z747 u16 16),Z3663,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),Z5252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6388,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2979,(R Z7165 u71 71),Z2979,Z2979⟩⟩,⟨⟨Z999,Z3858,Z999,Z999⟩,⟨Z1712,(R (R Z5482 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R Z6672 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3072,Z7533,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3307,(R Z7742 u104 104),(R u1 Z43 1)⟩,⟨(R u93 Z1281 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,Z5776,Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R Z6837 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3496,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1401,(R (R (R (R Z5034 u12 12) u39 39) u76 76) u103 103),Z1401,Z1401⟩,⟨Z2229,(R Z6108 u71 71),Z2229,Z2229⟩,⟨Z2843,(R (R (R Z7015 u64 64) u70 70) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z897,Z3732,Z897,Z897⟩,⟨(R u29 Z1505 29),Z5352,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6496,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2997,Z7244,Z2997,Z2997⟩⟩,⟨⟨(R Z1039 u68 68),Z3883,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1760 u97 97),(R (R Z5560 u39 39) u103 103),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2549 113),(R (R Z6717 u68 68) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3089,Z7552,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3326,(R Z7786 u64 64),(R u1 Z102 1)⟩,⟨Z1323,(R (R (R (R Z4983 u12 12) u39 39) u76 76) u103 103),Z1323,Z1323⟩,⟨(R Z2056 u8 8),(R (R Z5821 u39 39) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2753,(R (R Z6857 u68 68) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z525,Z3572,Z525,Z525⟩,⟨Z1422,(R (R Z5053 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2248,Z6208,Z2248,Z2248⟩,⟨(R u88 Z2884 88),(R (R Z7087 u71 71) u104 104),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z930 u81 81),Z3773,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1554 29),Z5383,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),Z6556,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3023,Z7344,Z3023,Z3023⟩⟩,⟨⟨Z1105,(R (R Z4917 u12 12) u76 76),Z1105,Z1105⟩,⟨(R Z1815 u97 97),Z5634,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2587 49),(R (R Z6744 u68 68) u71 71),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3105,(R Z7596 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z255,Z3373,Z7820,Z255⟩,⟨Z1347,(R (R Z5001 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2152,(R Z5974 u68 68),Z2152,Z2152⟩,⟨Z2779,(R Z6881 u68 68),Z2779,Z2779⟩⟩,⟨⟨(R Z562 u76 76),Z3618,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1457,Z5153,Z1457,Z1457⟩,⟨Z2282,Z6280,Z2282,Z2282⟩,⟨Z2953,(R Z7131 u71 71),Z2953,Z2953⟩⟩,⟨⟨Z972,Z3825,Z972,Z972⟩,⟨(R u93 Z1594 93),Z5408,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2457 u16 16),(R Z6616 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3046,Z7497,Z3046,Z3046⟩⟩,⟨⟨(R Z1169 u24 24),(R (R Z4934 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1832,(R (R Z5686 u39 39) u103 103),Z1832,Z1832⟩,⟨Z2626,(R Z6773 u68 68),Z2626,Z2626⟩,⟨Z3205,(R Z7622 u64 64),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3293,Z7719,(R u65 Z24 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z4954 u12 12) u76 76),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u109 Z1905 109),Z5757,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2665,(R Z6813 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z429,Z3456,Z429,Z429⟩,⟨Z1378,(R (R Z5022 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2197,(R Z6052 u70 70),Z2197,Z2197⟩,⟨Z2820,(R Z6962 u70 70),Z2820,Z2820⟩⟩,⟨⟨(R Z776 u71 71),Z3672,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u93 Z1493 93),Z5297,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6408,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2985,Z7204,Z2985,Z2985⟩⟩,⟨⟨Z1009,Z3866,Z1009,Z1009⟩,⟨(R Z1734 u33 33),Z5490,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6682,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨(R Z3077 u64 64),(R Z7539 u104 104),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3313,(R Z7758 u64 64),(R u65 Z69 65)⟩,⟨(R u93 Z1293 93),(R (R (R (R Z4971 u12 12) u39 39) u76 76) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5786,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u113 Z2719 113),(R Z6841 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z495,Z3503,Z495,Z495⟩,⟨Z1406,(R (R Z5039 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2233,(R Z6132 u71 71),Z2233,Z2233⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7029 u70 70),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z905 u17 17),Z3741,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1509 29),Z5360,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),Z6512,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3002,(R (R Z7271 u64 64) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4905 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1765,Z5595,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R (R Z6725 u68 68) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3093,(R Z7560 u64 64),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3331,(R Z7800 u104 104),(R u65 Z129 65)⟩,⟨Z1329,(R (R Z4988 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u109 Z2116 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2762,(R (R (R Z6862 u64 64) u68 68) u104 104),Z2762,Z2762⟩⟩,⟨⟨(R Z534 u12 12),Z3585,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1431,Z5071,Z1431,Z1431⟩,⟨(R Z2264 u12 12),Z6224,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u49 Z2902 49),(R (R Z7094 u64 64) u71 71),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z934 u81 81),Z3794,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1564 29),Z5388,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R Z6572 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3030,(R Z7371 u104 104),Z3030,Z3030⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4921 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1820,Z5643,Z1820,Z1820⟩,⟨(R u49 Z2591 49),(R Z6751 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7602,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z267,Z3382,(R Z7829 u64 64),Z267⟩,⟨Z1351,(R (R Z5005 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2171,(R Z5988 u68 68),Z2171,Z2171⟩,⟨Z2783,(R (R Z6892 u70 70) u71 71),Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3633,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1463 u76 76),Z5163,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R Z2292 u76 76),Z6350,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2962,(R Z7141 u71 71),Z2962,Z2962⟩⟩,⟨⟨Z982,Z3830,Z982,Z982⟩,⟨(R (R Z1627 u16 16) u24 24),Z5451,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6628 u64 64) u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3050,(R Z7514 u104 104),Z3050,Z3050⟩⟩,⟨⟨(R u88 Z1178 88),(R (R Z4938 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1836,Z5697,Z1836,Z1836⟩,⟨Z2642,(R Z6795 u68 68),Z2642,Z2642⟩,⟨Z3209,Z7690,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3297,Z7728,Z35⟩,⟨(R u88 Z1245 88),(R (R (R (R Z4958 u12 12) u39 39) u76 76) u103 103),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1928,(R (R Z5764 u39 39) u103 103),Z1928,Z1928⟩,⟨Z2672,(R (R Z6817 u64 64) u68 68),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z446 65),Z3463,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1386,(R (R Z5026 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2209,(R (R Z6072 u70 70) u104 104),Z2209,Z2209⟩,⟨(R Z2834 u103 103),(R (R Z6991 u64 64) u70 70),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z3694,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1497 93),Z5321,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6424,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2989,Z7208,Z2989,Z2989⟩⟩,⟨⟨Z1017,Z3875,Z1017,Z1017⟩,⟨Z1749,Z5523,Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z6692,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3081,(R Z7543 u104 104),Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z88,Z3317,(R Z7769 u104 104),Z88⟩,⟨Z1309,(R (R Z4975 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2041,(R (R Z5793 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2736,(R (R Z6848 u68 68) u104 104),Z2736,Z2736⟩⟩,⟨⟨Z505,Z3527,Z505,Z505⟩,⟨Z1410,(R (R Z5044 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2238,(R Z6164 u71 71),Z2238,Z2238⟩,⟨Z2868,(R Z7059 u71 71),Z2868,Z2868⟩⟩,⟨⟨Z920,Z3760,Z920,Z920⟩,⟨(R u93 Z1531 93),Z5373,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z6528,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3009,Z7285,Z3009,Z3009⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1789 u33 33),Z5610,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2557 113),(R (R Z6734 u68 68) u71 71),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3097,Z7578,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3339,(R Z7804 u104 104),(R (R Z163 u8 8) u12 12)⟩,⟨Z1336,(R (R Z4992 u12 12) u76 76),Z1336,Z1336⟩,⟨(R Z2133 u97 97),(R (R Z5837 u39 39) u103 103),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2770,(R (R Z6868 u64 64) u68 68),Z2770,Z2770⟩⟩,⟨⟨Z554,Z3593,Z554,Z554⟩,⟨(R Z1439 u12 12),(R (R Z5094 u39 39) u103 103),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2269,Z6244,Z2269,Z2269⟩,⟨(R u113 Z2933 113),(R Z7101 u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z957 u17 17),Z3800,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1568 29),(R (R Z5394 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z6584,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3034,Z7390,Z3034,Z3034⟩⟩,⟨⟨(R u88 Z1134 88),(R (R Z4926 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1824,Z5668,Z1824,Z1824⟩,⟨(R u113 Z2604 113),(R Z6757 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3158,(R Z7609 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z271 u8 8),Z3413,(R Z7836 u64 64),(R Z271 u8 8)⟩,⟨Z1356,(R (R Z5009 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2180,(R Z6004 u68 68),Z2180,Z2180⟩,⟨Z2787,(R Z6904 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z671,Z3641,Z671,Z671⟩,⟨(R u29 Z1473 29),(R (R Z5170 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6366,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2968,(R (R Z7146 u71 71) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R Z986 u81 81),Z3847,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5464,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2482 u104 104),Z6644,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3055,Z7519,Z3055,Z3055⟩⟩,⟨⟨(R u88 Z1228 88),(R (R Z4942 u12 12) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1847,Z5708,Z1847,Z1847⟩,⟨Z2647,(R Z6799 u68 68),Z2647,Z2647⟩,⟨(R Z3234 u64 64),Z7701,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3258,(R Z7706 u104 104),(R u1 Z5 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z4947 u12 12) u76 76),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5721,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2652,(R (R Z6805 u64 64) u68 68),Z2652,Z2652⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3427,(R Z7847 u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨Z1362,(R (R Z5014 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2185,(R Z6020 u68 68),Z2185,Z2185⟩,⟨Z2796,(R Z6950 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u80 Z709 80),Z3649,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1485 93),Z5181,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2304 45),Z6378,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2975,(R Z7159 u71 71),Z2975,Z2975⟩⟩,⟨⟨Z993,Z3855,Z993,Z993⟩,⟨(R u88 Z1650 88),Z5474,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6660,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3066,(R Z7530 u64 64),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3303,Z7735,(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1940,Z5770,Z1940,Z1940⟩,⟨Z2679,(R Z6833 u68 68),Z2679,Z2679⟩⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨Z1395,(R (R (R (R Z5031 u12 12) u39 39) u76 76) u103 103),Z1395,Z1395⟩,⟨Z2223,(R Z6088 u70 70),Z2223,Z2223⟩,⟨(R Z2839 u103 103),(R Z7006 u70 70),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3722,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1502 29),Z5342,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),Z6440,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2994,Z7217,Z2994,Z2994⟩⟩,⟨⟨(R u88 Z1028 88),Z3880,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1756,(R (R Z5543 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z6712 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3086,Z7549,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3323,Z7782,(R u1 Z99 1)⟩,⟨Z1318,(R (R Z4980 u12 12) u76 76),Z1318,Z1318⟩,⟨(R (R Z2052 u8 8) u39 39),Z5809,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2749,(R Z6854 u68 68),Z2749,Z2749⟩⟩,⟨⟨(R Z511 u76 76),Z3540,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1417,(R (R Z5050 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2243,Z6192,Z2243,Z2243⟩,⟨Z2877,(R Z7084 u71 71),Z2877,Z2877⟩⟩,⟨⟨Z926,Z3765,Z926,Z926⟩,⟨(R u93 Z1536 93),Z5379,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),Z6544,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3018,Z7318,Z3018,Z3018⟩⟩,⟨⟨(R Z1091 u81 81),(R (R Z4914 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5615,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2578 49),(R (R (R Z6740 u68 68) u71 71) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3102,Z7586,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3357,(R (R Z7814 u64 64) u104 104),(R u1 Z195 1)⟩,⟨Z1344,(R (R Z4998 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2147,(R (R Z5960 u68 68) u71 71),Z2147,Z2147⟩,⟨Z2776,(R Z6876 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R Z559 u76 76),Z3615,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1448,Z5144,Z1448,Z1448⟩,⟨Z2276,Z6268,Z2276,Z2276⟩,⟨Z2947,(R (R Z7127 u64 64) u71 71),Z2947,Z2947⟩⟩,⟨⟨Z968,Z3820,Z968,Z968⟩,⟨(R u93 Z1591 93),Z5401,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z6604 u104 104),Z2435,Z2435⟩,⟨Z3043,Z7494,Z3043,Z3043⟩⟩,⟨⟨Z1161,(R (R Z4931 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1829,Z5679,Z1829,Z1829⟩,⟨(R u113 Z2615 113),(R Z6766 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3196,Z7618,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,Z7714,(R u65 Z19 65)⟩,⟨(R u88 Z1238 88),(R (R Z4951 u12 12) u76 76),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,⟨Z2660,(R (R Z6810 u68 68) u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z408 1),Z3452,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,(R (R Z5019 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2189,(R Z6036 u70 70),Z2189,Z2189⟩,⟨Z2815,(R Z6954 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R Z748 u16 16),Z3665,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),Z5256,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6392,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2982,(R Z7168 u71 71),Z2982,Z2982⟩⟩,⟨⟨Z1003,Z3860,Z1003,Z1003⟩,⟨Z1723,(R (R Z5484 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6676,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3073 u64 64),Z7535,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3308,(R (R Z7747 u64 64) u104 104),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z5777,Z1967,Z1967⟩,⟨(R u49 Z2693 49),(R (R Z6838 u64 64) u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3498,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1402,(R (R (R (R Z5035 u12 12) u39 39) u76 76) u103 103),Z1402,Z1402⟩,⟨Z2230,(R Z6116 u71 71),Z2230,Z2230⟩,⟨Z2846,(R (R Z7021 u64 64) u70 70),Z2846,Z2846⟩⟩,⟨⟨Z900,Z3733,Z900,Z900⟩,⟨(R u29 Z1506 29),Z5353,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z6500,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2998,(R Z7247 u64 64),Z2998,Z2998⟩⟩,⟨⟨Z1042,Z3885,Z1042,Z1042⟩,⟨(R Z1761 u97 97),(R (R Z5562 u39 39) u103 103),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2550 113),(R (R Z6718 u68 68) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3090,Z7553,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3327,Z7789,(R u1 Z103 1)⟩,⟨Z1324,(R (R Z4984 u12 12) u76 76),Z1324,Z1324⟩,⟨(R u45 Z2084 45),(R (R Z5822 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2754,(R (R Z6859 u68 68) u104 104),Z2754,Z2754⟩⟩,⟨⟨Z530,Z3575,Z530,Z530⟩,⟨Z1424,(R (R Z5054 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2253,Z6212,Z2253,Z2253⟩,⟨(R Z2887 u104 104),(R Z7089 u71 71),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z931 u81 81),Z3774,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1555 29),Z5384,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z6560,Z2382,Z2382⟩,⟨Z3026,Z7349,Z3026,Z3026⟩⟩,⟨⟨Z1114,(R (R Z4918 u12 12) u76 76),Z1114,Z1114⟩,⟨(R (R Z1817 u97 97) u103 103),Z5635,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z6745 u68 68) u71 71),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7597 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z256,Z3375,(R Z7822 u64 64),Z256⟩,⟨Z1348,(R (R Z5002 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2156,(R Z5976 u68 68),Z2156,Z2156⟩,⟨Z2780,(R (R Z6882 u64 64) u68 68),Z2780,Z2780⟩⟩,⟨⟨(R Z563 u76 76),Z3619,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1460 u76 76),Z5158,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2285,Z6284,Z2285,Z2285⟩,⟨Z2958,(R (R Z7137 u71 71) u104 104),Z2958,Z2958⟩⟩,⟨⟨Z979,Z3826,Z979,Z979⟩,⟨(R u93 Z1595 93),Z5412,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6620 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3047,(R Z7500 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z4935 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1833,Z5689,Z1833,Z1833⟩,⟨Z2628,(R Z6776 u68 68),Z2628,Z2628⟩,⟨Z3206,Z7625,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R Z7722 u64 64),(R u65 Z25 65)⟩,⟨(R u88 Z1242 88),(R (R Z4955 u12 12) u76 76),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z1906 109),Z5759,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2668,(R Z6814 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z434 65),Z3458,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R (R Z5023 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2198,(R Z6060 u70 70),Z2198,Z2198⟩,⟨Z2822,(R (R Z6963 u70 70) u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z3689,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1494 93),Z5302,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6412,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2986,Z7205,Z2986,Z2986⟩⟩,⟨⟨(R Z1011 u24 24),Z3868,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1735 u33 33),Z5499,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2522,Z6683,Z2522,Z2522⟩,⟨(R Z3078 u64 64),(R Z7540 u104 104),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3314,Z7761,(R u65 Z70 65)⟩,⟨(R u93 Z1299 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5787,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u113 Z2720 113),(R Z6842 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z502,Z3505,Z502,Z502⟩,⟨Z1407,(R (R Z5040 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2235,(R Z6136 u71 71),Z2235,Z2235⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7039 u71 71),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z906 u17 17),Z3756,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1510 29),Z5363,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6516,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3003,Z7274,Z3003,Z3003⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5598,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2554 113),(R (R Z6726 u68 68) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3094,(R Z7563 u64 64),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3333,(R Z7801 u104 104),(R u65 Z130 65)⟩,⟨Z1330,(R (R Z4989 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R (R Z5832 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2763,(R Z6863 u68 68),Z2763,Z2763⟩⟩,⟨⟨(R Z536 u12 12),Z3586,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1434 u12 12),(R (R Z5080 u39 39) u103 103),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R Z2266 u12 12),Z6228,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2916,(R Z7097 u71 71),Z2916,Z2916⟩⟩,⟨⟨Z936,Z3795,Z936,Z936⟩,⟨(R u29 Z1565 29),Z5389,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z6576,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3031,(R Z7374 u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u88 Z1122 88),(R (R Z4922 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1821,Z5648,Z1821,Z1821⟩,⟨Z2600,(R Z6753 u68 68),Z2600,Z2600⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7605 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3384,(R Z7831 u64 64),(R Z268 u8 8)⟩,⟨Z1353,(R (R Z5006 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2176,(R Z5992 u68 68),Z2176,Z2176⟩,⟨Z2784,(R (R (R Z6893 u70 70) u71 71) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3635,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1464 u76 76),(R (R Z5166 u39 39) u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R Z2293 u76 76),Z6352,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2964,(R Z7143 u71 71),Z2964,Z2964⟩⟩,⟨⟨(R Z983 u81 81),Z3833,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5454,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u80 Z2468 80),Z6632,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3051,Z7515,Z3051,Z3051⟩⟩,⟨⟨(R u88 Z1179 88),(R (R Z4939 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1837,Z5698,Z1837,Z1837⟩,⟨Z2644,(R Z6796 u68 68),Z2644,Z2644⟩,⟨Z3211,(R Z7696 u64 64),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3298,(R Z7729 u64 64),(R u1 Z36 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R (R Z4959 u12 12) u76 76),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z1934,(R (R Z5765 u39 39) u103 103),Z1934,Z1934⟩,⟨Z2675,(R Z6829 u68 68),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z447 65),Z3464,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R (R Z5027 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2212,(R Z6074 u70 70),Z2212,Z2212⟩,⟨Z2835,(R Z6994 u70 70),Z2835,Z2835⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z3708,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1498 93),Z5322,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2990,Z7211,Z2990,Z2990⟩⟩,⟨⟨(R u88 Z1020 88),Z3876,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1750,(R (R Z5524 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z6696,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3082,(R Z7544 u104 104),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3318,(R Z7770 u104 104),(R u1 Z89 1)⟩,⟨Z1311,(R (R Z4976 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2042,Z5798,Z2042,Z2042⟩,⟨Z2737,(R Z6849 u68 68),Z2737,Z2737⟩⟩,⟨⟨(R Z506 u76 76),Z3528,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1411,(R (R Z5045 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2239,(R (R Z6168 u64 64) u71 71),Z2239,Z2239⟩,⟨(R u88 Z2870 88),(R (R Z7060 u71 71) u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z922,Z3761,Z922,Z922⟩,⟨(R u93 Z1532 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R Z6530 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3011,Z7288,Z3011,Z3011⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5611,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z6735 u68 68) u71 71),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3098,Z7579,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3351,(R Z7805 u104 104),(R Z164 u8 8)⟩,⟨Z1337,(R (R Z4993 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2136,Z5864,Z2136,Z2136⟩,⟨Z2771,(R Z6869 u68 68),Z2771,Z2771⟩⟩,⟨⟨Z555,Z3595,Z555,Z555⟩,⟨Z1440,Z5100,Z1440,Z1440⟩,⟨Z2270,Z6252,Z2270,Z2270⟩,⟨(R u113 Z2934 113),(R Z7103 u71 71),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z959 u17 17),Z3801,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1569 29),(R (R Z5395 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z6588,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3035,Z7490,Z3035,Z3035⟩⟩,⟨⟨(R u88 Z1136 88),(R (R Z4927 u12 12) u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1825,Z5669,Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R Z6760 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3180 u64 64),(R (R Z7611 u64 64) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R Z273 u8 8),Z3417,(R Z7839 u64 64),(R Z273 u8 8)⟩,⟨Z1357,(R (R Z5010 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2181,(R Z6006 u68 68),Z2181,Z2181⟩,⟨Z2789,(R Z6908 u70 70),Z2789,Z2789⟩⟩,⟨⟨Z688,Z3642,Z688,Z688⟩,⟨(R u29 Z1474 29),(R (R Z5171 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2300 45),Z6368,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2969,(R (R Z7150 u71 71) u104 104),Z2969,Z2969⟩⟩,⟨⟨(R Z988 u81 81),Z3848,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5465 u39 39) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z6648,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3056,(R Z7521 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u88 Z1229 88),(R (R Z4943 u12 12) u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1852,(R (R Z5709 u39 39) u103 103),Z1852,Z1852⟩,⟨Z2648,(R Z6800 u68 68),Z2648,Z2648⟩,⟨(R Z3235 u64 64),Z7702,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3259,(R Z7707 u104 104),(R u1 Z8 1)⟩,⟨(R u88 Z1234 88),(R (R Z4948 u12 12) u76 76),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R Z1868 u68 68),(R (R Z5728 u39 39) u103 103),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2653,(R Z6807 u68 68),Z2653,Z2653⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3428,(R Z7848 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨Z1368,(R (R Z5015 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2186,(R Z6024 u68 68),Z2186,Z2186⟩,⟨Z2802,(R (R Z6951 u70 70) u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z722 u70 70),Z3651,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u93 Z1486 93),(R (R Z5200 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),Z6380,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2976,(R Z7161 u71 71),Z2976,Z2976⟩⟩,⟨⟨Z997,Z3856,Z997,Z997⟩,⟨(R u80 Z1651 80),Z5476,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2506 113),Z6664,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3067,(R Z7531 u104 104),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3304,(R Z7740 u64 64),(R u1 Z41 1)⟩,⟨(R u29 Z1260 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1943,Z5773,Z1943,Z1943⟩,⟨Z2680,(R Z6834 u68 68),Z2680,Z2680⟩⟩,⟨⟨Z476,Z3493,Z476,Z476⟩,⟨Z1396,(R (R (R (R Z5032 u12 12) u39 39) u76 76) u103 103),Z1396,Z1396⟩,⟨Z2224,(R Z6092 u70 70),Z2224,Z2224⟩,⟨Z2840,(R (R Z7009 u70 70) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z883,Z3726,Z883,Z883⟩,⟨(R u29 Z1503 29),Z5343,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),Z6444,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2995,Z7239,Z2995,Z2995⟩⟩,⟨⟨Z1030,Z3881,Z1030,Z1030⟩,⟨Z1757,Z5550,Z1757,Z1757⟩,⟨(R u49 Z2531 49),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3087,Z7550,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3324,Z7783,(R u1 Z100 1)⟩,⟨Z1321,(R (R Z4981 u12 12) u76 76),Z1321,Z1321⟩,⟨(R (R Z2053 u8 8) u39 39),Z5815,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2750,(R (R Z6855 u64 64) u68 68),Z2750,Z2750⟩⟩,⟨⟨Z512,Z3564,Z512,Z512⟩,⟨Z1418,(R (R Z5051 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2245,Z6200,Z2245,Z2245⟩,⟨(R u88 Z2879 88),(R Z7085 u71 71),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z927,Z3767,Z927,Z927⟩,⟨Z1552,Z5380,Z1552,Z1552⟩,⟨(R u109 Z2363 109),Z6548,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3020,Z7323,Z3020,Z3020⟩⟩,⟨⟨Z1095,(R (R Z4915 u12 12) u76 76),Z1095,Z1095⟩,⟨(R (R Z1813 u97 97) u103 103),Z5616,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z6741 u68 68) u71 71),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3103,(R Z7587 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3359,(R Z7815 u104 104),(R u1 Z207 1)⟩,⟨Z1345,(R (R Z4999 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2150,(R Z5964 u68 68),Z2150,Z2150⟩,⟨Z2777,(R (R Z6877 u64 64) u68 68),Z2777,Z2777⟩⟩,⟨⟨(R Z560 u76 76),Z3616,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1452,Z5146,Z1452,Z1452⟩,⟨Z2279,Z6272,Z2279,Z2279⟩,⟨Z2950,(R Z7128 u71 71),Z2950,Z2950⟩⟩,⟨⟨Z970,Z3823,Z970,Z970⟩,⟨(R u93 Z1592 93),Z5404,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2446,(R Z6608 u104 104),Z2446,Z2446⟩,⟨Z3044,Z7495,Z3044,Z3044⟩⟩,⟨⟨Z1165,(R (R Z4932 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1830,(R (R Z5683 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R Z6768 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3197,Z7619,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3291,(R Z7717 u64 64),(R u65 Z20 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z4952 u12 12) u76 76),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u45 Z1879 45),(R (R Z5753 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2662,(R Z6811 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z414 1),Z3454,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5020 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2192,(R Z6046 u70 70),Z2192,Z2192⟩,⟨Z2817,(R Z6955 u70 70),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z756 80),Z3668,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1491 93),Z5295,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6396,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2983,(R Z7180 u104 104),Z2983,Z2983⟩⟩,⟨⟨Z1004,Z3861,Z1004,Z1004⟩,⟨Z1727,(R (R Z5486 u39 39) u103 103),Z1727,Z1727⟩,⟨(R u113 Z2512 113),Z6680,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3074 u64 64),Z7536,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3311,Z7748,(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1971 u104 104),Z5783,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2705,(R Z6839 u68 68),Z2705,Z2705⟩⟩,⟨⟨Z491,Z3500,Z491,Z491⟩,⟨Z1403,(R (R Z5036 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2231,(R Z6120 u71 71),Z2231,Z2231⟩,⟨Z2852,(R Z7023 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z901,Z3735,Z901,Z901⟩,⟨(R u29 Z1507 29),Z5357,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),(R Z6504 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2999,(R Z7265 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u29 Z1044 29),Z3886,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1762 u97 97),Z5588,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2551 113),(R (R Z6722 u68 68) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3091,(R Z7556 u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3328,(R Z7793 u64 64),(R u1 Z104 1)⟩,⟨Z1327,(R (R Z4985 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u109 Z2110 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2757,(R (R Z6860 u68 68) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z531,Z3581,Z531,Z531⟩,⟨Z1426,(R (R Z5055 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2254,Z6216,Z2254,Z2254⟩,⟨Z2893,(R Z7091 u71 71),Z2893,Z2893⟩⟩,⟨⟨(R Z932 u81 81),Z3787,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1556 29),Z5386,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z6564,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3028,(R Z7352 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4919 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1818,Z5636,Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7599,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z264,Z3378,Z7825,Z264⟩,⟨Z1349,(R (R Z5003 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2157,(R Z5978 u68 68),Z2157,Z2157⟩,⟨Z2781,(R (R Z6887 u70 70) u71 71),Z2781,Z2781⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3620,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1461,Z5160,Z1461,Z1461⟩,⟨(R Z2290 u76 76),Z6288,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2959,(R Z7138 u71 71),Z2959,Z2959⟩⟩,⟨⟨Z980,Z3827,Z980,Z980⟩,⟨Z1604,Z5417,Z1604,Z1604⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6624 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3048,Z7512,Z3048,Z3048⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z4936 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1834,Z5695,Z1834,Z1834⟩,⟨Z2633,(R (R Z6778 u64 64) u68 68),Z2633,Z2633⟩,⟨Z3207,Z7628,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3295,Z7725,(R u65 Z28 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R (R Z4956 u12 12) u76 76),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z1924,Z5760,Z1924,Z1924⟩,⟨Z2669,(R Z6815 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z440 65),Z3460,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R (R Z5024 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2199,(R Z6064 u70 70),Z2199,Z2199⟩,⟨Z2828,(R Z6965 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z806 80),Z3690,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1495 93),Z5317,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z6416,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2987,Z7206,Z2987,Z2987⟩⟩,⟨⟨(R Z1015 u24 24),Z3873,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1736 u33 33),Z5501,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2523 49),Z6684,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3079,(R Z7541 u104 104),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3315,(R Z7762 u64 64),(R u65 Z71 65)⟩,⟨(R Z1304 u81 81),(R (R Z4973 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z1975 u70 70),Z5788,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2731,(R Z6845 u68 68),Z2731,Z2731⟩⟩,⟨⟨Z503,Z3506,Z503,Z503⟩,⟨Z1408,(R (R Z5041 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2236,(R (R Z6140 u71 71) u104 104),Z2236,Z2236⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7040 u71 71),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z907 u17 17),Z3758,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1527 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6520,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3005,(R Z7277 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5604,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2555 113),(R (R (R Z6730 u64 64) u68 68) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3095,Z7564,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3335,(R (R Z7802 u64 64) u104 104),(R (R Z139 u68 68) u71 71)⟩,⟨Z1333,(R (R Z4990 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2768,(R Z6865 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z550,Z3589,Z550,Z550⟩,⟨(R Z1437 u12 12),Z5084,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2267 u12 12),(R Z6232 u64 64),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u113 Z2921 113),(R Z7098 u71 71),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z941,Z3797,Z941,Z941⟩,⟨(R u29 Z1566 29),(R (R Z5391 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z6578,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3032,(R (R Z7376 u64 64) u104 104),Z3032,Z3032⟩⟩,⟨⟨(R u88 Z1125 88),(R (R Z4923 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1822,Z5649,Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R Z6754 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7606 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3385,(R Z7832 u64 64),(R Z269 u8 8)⟩,⟨Z1354,(R (R Z5007 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2177,(R Z5996 u68 68),Z2177,Z2177⟩,⟨Z2785,(R (R Z6895 u70 70) u71 71),Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3637,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1465 u76 76),(R (R Z5168 u39 39) u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R Z2294 u76 76),Z6360,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2965,(R (R Z7144 u64 64) u71 71),Z2965,Z2965⟩⟩,⟨⟨(R Z984 u81 81),Z3842,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5460,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2471 80),Z6636,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3052,Z7516,Z3052,Z3052⟩⟩,⟨⟨(R u88 Z1181 88),(R (R Z4940 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1838,Z5702,Z1838,Z1838⟩,⟨Z2645,(R Z6797 u68 68),Z2645,Z2645⟩,⟨(R Z3232 u64 64),Z7698,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3299,(R Z7731 u64 64),(R u1 Z37 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R Z4960 u12 12) u76 76),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z1936,(R (R Z5766 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2676,(R Z6830 u68 68),Z2676,Z2676⟩⟩,⟨⟨Z455,Z3465,Z455,Z455⟩,⟨Z1389,(R (R Z5028 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2217,(R Z6076 u70 70),Z2217,Z2217⟩,⟨(R Z2836 u103 103),(R (R Z7001 u70 70) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z3710,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1499 93),Z5323,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6428,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2991,Z7212,Z2991,Z2991⟩⟩,⟨⟨(R u88 Z1022 88),Z3877,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1751,Z5526,Z1751,Z1751⟩,⟨(R u49 Z2527 49),(R Z6700 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3083,(R (R Z7545 u64 64) u104 104),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3319,(R (R Z7775 u64 64) u104 104),(R u1 Z90 1)⟩,⟨Z1315,(R (R Z4977 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2044,Z5799,Z2044,Z2044⟩,⟨Z2743,(R Z6850 u68 68),Z2743,Z2743⟩⟩,⟨⟨(R Z507 u76 76),Z3531,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1412,(R (R Z5046 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2240,Z6172,Z2240,Z2240⟩,⟨Z2871,(R Z7062 u71 71),Z2871,Z2871⟩⟩,⟨⟨Z923,Z3762,Z923,Z923⟩,⟨(R u93 Z1533 93),Z5375,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),(R Z6532 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3012,(R Z7312 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z5612,Z1799,Z1799⟩,⟨Z2575,(R (R Z6737 u68 68) u71 71),Z2575,Z2575⟩,⟨Z3099,(R Z7580 u104 104),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3352,(R Z7806 u104 104),(R Z165 u12 12)⟩,⟨Z1341,(R (R (R (R Z4994 u12 12) u39 39) u76 76) u103 103),Z1341,Z1341⟩,⟨Z2138,Z5938,Z2138,Z2138⟩,⟨Z2772,(R Z6870 u68 68),Z2772,Z2772⟩⟩,⟨⟨Z556,Z3596,Z556,Z556⟩,⟨Z1441,Z5138,Z1441,Z1441⟩,⟨Z2271,Z6256,Z2271,Z2271⟩,⟨(R u113 Z2939 113),(R Z7104 u71 71),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z960 u17 17),Z3811,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1580 93),(R (R Z5396 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),Z6592,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3037,Z7491,Z3037,Z3037⟩⟩,⟨⟨(R Z1146 u70 70),(R (R Z4928 u12 12) u76 76),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1826,Z5670,Z1826,Z1826⟩,⟨(R u113 Z2612 113),(R Z6761 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3181 u64 64),Z7612,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z314,Z3420,Z7844,Z314⟩,⟨Z1358,(R (R Z5011 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2182,(R Z6008 u68 68),Z2182,Z2182⟩,⟨Z2791,(R Z6946 u70 70),Z2791,Z2791⟩⟩,⟨⟨(R Z692 u16 16),Z3644,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1477 29),Z5172,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),(R Z6370 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2970,(R (R (R Z7151 u64 64) u71 71) u104 104),Z2970,Z2970⟩⟩,⟨⟨Z989,Z3849,Z989,Z989⟩,⟨(R u88 Z1643 88),Z5469,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2492 49),(R Z6650 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3060,(R Z7523 u104 104),Z3060,Z3060⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R (R (R Z4944 u12 12) u39 39) u76 76) u103 103),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1858,Z5713,Z1858,Z1858⟩,⟨Z2649,(R Z6801 u68 68),Z2649,Z2649⟩,⟨Z3237,Z7703,Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37985 ok37985)
