import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s37325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 7969822193439333613606) (lf 57349)) (node (lf 48932092846089) (lf 900827139132686376) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772813353) (lf 7084369465202851627036) (lf 31339772813353) (lf 31339772813353)) (node (lf 14094467220) (lf 1071947981182058534) (lf 14094467220) (lf 14094467220))) (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 963877535526600768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 7895990182247599030312) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 7231871349203642138632) (lf 1728667) (lf 1728667))) (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716168319113) (lf 7895981161854204739600) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 8265060175009817395246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 9445669792535699652622) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004497941) (lf 783715955561054232) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362444817) (lf 8264916047727113371672) (lf 4362444817) (lf 4362444817)) (node (lf 100344827939109294114947084) (lf 1153006726154289164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 130853024677926) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1204359) (lf 3293449) (lf 9076734924254977064998) (lf 1204359)) (node (lf 972861642219094152) (lf 864785690951942188) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719529) (lf 7084306415907579953182) (lf 106115288719529) (lf 106115288719529)) (node (lf 122610110881991) (lf 107762542346308) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 92918464454791) (lf 3178821) (lf 92918464454791) (lf 92918464454791)) (node (lf 1368103) (lf 5756068777307456864272) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 7896125290236420390952) (lf 12953575583) (lf 12953575583)) (node (lf 1827031) (lf 9445561702846107680776) (lf 1827031) (lf 1827031))) (node (node (lf 9961448981879765196806) (lf 3441023) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11745452171) (lf 7379517363785671557136) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 7379562420672666271798) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 9445624759837960749076) (lf 7047274567) (lf 7047274567))) (node (node (lf 10537312389) (lf 711654507528044572) (lf 10537312389) (lf 10537312389)) (node (lf 16308936883) (lf 7896026202248525037592) (lf 16308936883) (lf 16308936883)) (node (lf 16040730823) (lf 747682760227078164) (lf 16040730823) (lf 16040730823)) (node (lf 204517015437412) (lf 135253084520516) (lf 204517015437412) (lf 204517015437412)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 9076689898154307928120) (lf 4630618117)) (node (lf 10478164998020038606860) (lf 900815587817930787) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516157) (lf 7527055295275178770462) (lf 516157) (lf 516157)) (node (lf 53332287348761) (lf 1153035864219058256) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7379382255801213173892) (lf 3457357) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 6641530507245635469328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 7084369473998944649260) (lf 614467) (lf 614467)) (node (lf 1153045214564909264) (lf 7231862344203410636812) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11745353871) (lf 774698305241579536) (lf 11745353871) (lf 11745353871)) (node (lf 1062944631225090188) (lf 6346382606463792283672) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502125705) (lf 698134917183275016) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 8560027923010472411158) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301523) (lf 864776894858919964) (lf 87421443301523) (lf 87421443301523)) (node (lf 846777897163571364) (lf 7084261378811794538524) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1712209) (lf 1044920335768289302) (lf 1712209) (lf 1712209)) (node (lf 17249001705) (lf 135255500439656) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 9445669823322025230406) (lf 1543577607)) (node (lf 999903581552459926) (lf 1008905279020490804) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1400987) (lf 8265006123018195828766) (lf 1400987) (lf 1400987)) (node (lf 1843417) (lf 6789068426640514777096) (lf 1843417) (lf 1843417))) (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825541157) (lf 8264852992934283558928) (lf 3825541157) (lf 3825541157)) (node (lf 13758931077) (lf 7379508373079091216430) (lf 13758931077) (lf 13758931077)) (node (lf 1990885) (lf 90169483231246) (lf 1990885) (lf 1990885))) (node (node (lf 114908697043081) (lf 918813493921603600) (lf 114908697043081) (lf 114908697043081)) (node (lf 1071952929991475342) (lf 8264852997332330070040) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8560262142083443769480) (lf 1153006725885853704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 101166076067876) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 878307491057238046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 7084324429206577840156) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912724066449) (lf 747687708499165220) (lf 114912724066449) (lf 114912724066449)) (node (lf 1933500) (lf 7305739405685070168100) (lf 1933500) (lf 1933500))))) (node (node (node (node (lf 90119) (lf 3260675) (lf 9076626837863919976486) (lf 90119)) (node (lf 10330573028832560988168) (lf 1008898686447255592) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772715033) (lf 7379562406379015110684) (lf 31339772715033) (lf 31339772715033)) (node (lf 52232775720983) (lf 882806692436803640) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 1122313) (lf 3277113) (lf 1122313) (lf 1122313)) (node (lf 95119098552453) (lf 1008913531800387648) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592311) (lf 8264952085320225423400) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 8781397851398063046664) (lf 6510321693) (lf 6510321693))) (node (node (lf 112711552966797) (lf 3277173) (lf 112711552966797) (lf 112711552966797)) (node (lf 828755251310133384) (lf 7084333429808762830864) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 7527091336166825705524) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 90169885884436) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 819738699561877528) (lf 99516071190675) (lf 99516071190675)) (node (lf 532521) (lf 7379481339386699038744) (lf 532521) (lf 532521)) (node (lf 130305886871749) (lf 738675560569667598) (lf 130305886871749) (lf 130305886871749)) (node (lf 1056879) (lf 108863999754296) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335435) (lf 3244301) (lf 972868786762481702) (lf 1335435)) (node (lf 972878684850651272) (lf 918828892922937388) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416639145) (lf 6420241643651337650206) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 972886381565771846) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110512261111943) (lf 3293509) (lf 110512261111943) (lf 110512261111943)) (node (lf 88859811084653856798556166) (lf 6420151563962208682000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 6715398563727063498796) (lf 1581121) (lf 1581121)) (node (lf 70925010313305) (lf 9445705818034183798792) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 87420906365063) (lf 734170311808974864) (lf 87420906365063) (lf 87420906365063)) (node (lf 3020251173) (lf 7379562399781945344016) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874249) (lf 7896107283534492270646) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 90170020102166) (lf 7449927719) (lf 7449927719))) (node (node (lf 1237015) (lf 774708756574732316) (lf 1237015) (lf 1237015)) (node (lf 8929043885775664726162) (lf 7896071238244798824472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040681671) (lf 936833944576983060) (lf 16040681671) (lf 16040681671)) (node (lf 204517015322676) (lf 127556637229126) (lf 204517015322676) (lf 204517015322676)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 9076734934150581715000) (lf 9463472261)) (node (lf 103364630364308) (lf 918829992434565166) (lf 103364630364308) (lf 103364630364308)) (node (lf 516123) (lf 7084360459103108497438) (lf 516123) (lf 516123)) (node (lf 1549287205854838808) (lf 1153040260453302299) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 7379454317793767399556) (lf 3408215) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8486322024707295297670) (lf 7526974222785304559632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 8264961094718503436332) (lf 1663171) (lf 1663171)) (node (lf 140752589619408) (lf 7305658327697637818380) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1140973581) (lf 878297594512916496) (lf 1140973581) (lf 1140973581)) (node (lf 7449468971) (lf 7084252369413516525592) (lf 7449468971) (lf 7449468971)) (node (lf 114912455598217) (lf 738675560167014408) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 8781397859094644441110) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615985504407) (lf 918820090991370268) (lf 100615985504407) (lf 100615985504407)) (node (lf 846777897163456660) (lf 8264852999531353325596) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53331750395921) (lf 11141341222) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577798329) (lf 135255903092846) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 9445804936808404729936) (lf 2617368583)) (node (lf 319523) (lf 878307492667850806) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 8265105202209998159902) (lf 4362575917) (lf 4362575917)) (node (lf 1777817) (lf 101164197019656) (lf 1777817) (lf 1777817))) (node (node (lf 42334217805837) (lf 3473761) (lf 42334217805837) (lf 42334217805837)) (node (lf 57728185999397) (lf 6715371526736136437776) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736542807803314182) (lf 7084369475098456277038) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990887) (lf 140747018862606) (lf 1990887) (lf 1990887))) (node (node (lf 114358941237388) (lf 1008895936393117712) (lf 114358941237388) (lf 114358941237388)) (node (lf 4362461229) (lf 7084306412609045069848) (lf 4362461229) (lf 4362461229)) (node (lf 1679563) (lf 10403020812) (lf 1679563) (lf 1679563)) (node (lf 15906726061) (lf 118758262374436) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026205551489900678) (lf 918841536971112478) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 8264916049926136627228) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990867) (lf 972867689868099620) (lf 1990867) (lf 1990867)) (node (lf 1720445433782452286) (lf 9076626836764408348708) (lf 1720445433782452286) (lf 1720445433782452286))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 9445615762534310641702) (lf 548883)) (node (lf 101715094462601) (lf 783720904101576748) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953443865) (lf 7527172387765978988572) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426781003847) (lf 1044936279022436408) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 40134926082057) (lf 3522875) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413499013) (lf 1008916274136809539) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 8264961092519480180776) (lf 4228309039) (lf 4228309039)) (node (lf 794719) (lf 7231952413996934955016) (lf 794719) (lf 794719))) (node (node (lf 7527046286980976582794) (lf 3342711) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044936279962468488) (lf 8264925050528321617936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453641) (lf 7527136372163099492404) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 127553281785876) (lf 15638241445) (lf 15638241445))) (node (node (lf 12147925139) (lf 900809545872900120) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 6715425574329711493144) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 891797947900542990) (lf 130305886822541) (lf 130305886822541)) (node (lf 893009) (lf 12348981304) (lf 893009) (lf 893009)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 7305793459875714990136) (lf 7158066364012550996100)) (node (lf 1286299) (lf 1008900880973979692) (lf 1286299) (lf 1286299)) (node (lf 12953526453) (lf 7379472335485979164702) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061571270) (lf 1107994370387132486) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 92919001325701) (lf 3227975) (lf 92919001325701) (lf 92919001325701)) (node (lf 96218610196615) (lf 7379382255796850196496) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115624304824) (lf 7895990184446622285868) (lf 106115624304824) (lf 106115624304824)) (node (lf 12987084341976450695256) (lf 9445372553860781031436) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 10671497359) (lf 702640711203520528) (lf 10671497359) (lf 10671497359)) (node (lf 7315234829) (lf 7527172381168909221904) (lf 7315234829) (lf 7315234829)) (node (lf 99135754527527676485861384) (lf 7527172407557188288576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 118757322850326) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832447000599) (lf 783712101566103580) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638464533) (lf 7896125281440327368728) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040648847) (lf 10066550806) (lf 16040648847) (lf 16040648847)) (node (lf 7986667575) (lf 118761215164496) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 9076770962947600744504) (lf 10000375941)) (node (lf 10551960965571011592206) (lf 1008901980485607470) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 7084369466302363254814) (lf 1548467) (lf 1548467)) (node (lf 14564384969) (lf 130852286529646) (lf 14564384969) (lf 14564384969))) (node (node (lf 9597722763) (lf 3211609) (lf 9597722763) (lf 9597722763)) (node (lf 22542605918217) (lf 6346391609265000529936) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953832472922519257092) (lf 8265006130714777223212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 942183) (lf 9445624755439914237964) (lf 942183) (lf 942183))) (node (node (lf 5435957263) (lf 878301992559493136) (lf 5435957263) (lf 5435957263)) (node (lf 61026049777679) (lf 6346391613663047041048) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668971721) (lf 891797947497889800) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638012073) (lf 8781478923887937257494) (lf 15638012073) (lf 15638012073))) (node (node (lf 118209782161559) (lf 1008892084880957468) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 6715371533333206204444) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436416017) (lf 13959913552) (lf 5436416017) (lf 5436416017)) (node (lf 15638143161) (lf 6789149506826970382372) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 4765048839) (lf 4765048839)) (node (lf 1368227) (lf 1008906378532012067) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 7379472340983537303592) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 127552476479496) (lf 761939) (lf 761939))) (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (node (lf 7046766601) (lf 7895963147455695224848) (lf 7046766601) (lf 7046766601)) (node (lf 15503794375) (lf 8264961095818015064110) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 7305649321597894688782) (lf 1925315) (lf 1925315))) (node (node (lf 1543675923) (lf 702645109250031640) (lf 1543675923) (lf 1543675923)) (node (lf 3154452497) (lf 8264898033328603856920) (lf 3154452497) (lf 3154452497)) (node (lf 1663115) (lf 882790748511567884) (lf 1663115) (lf 1663115)) (node (lf 15906480301) (lf 11006804004) (lf 15906480301) (lf 15906480301))) (node (node (lf 31337759301653) (lf 774711497837576227) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 7527055294175667142684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309182611) (lf 1107975678689460260) (lf 16309182611) (lf 16309182611)) (node (lf 1056833) (lf 8560181053094384680996) (lf 1056833) (lf 1056833))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 891803993469665318) (lf 1204357)) (node (lf 119307280490633) (lf 819749693805658147) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719541) (lf 6346436652957855711262) (lf 106115288719541) (lf 106115288719541)) (node (lf 103366625961301253300994070) (lf 936856485035114564) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412526040113757855906) (lf 1008918473160097859) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516143) (lf 8265006128515753967656) (lf 516143) (lf 516143)) (node (lf 778271) (lf 8707691939896383438856) (lf 778271) (lf 778271))) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 90068884478223274941366282) (lf 7527082309176361648144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 7896107282434980642868) (lf 48933703852101) (lf 48933703852101)) (node (lf 1062977070777794724) (lf 6125057704176870785044) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 99516071190661) (lf 963853888912908312) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691405331) (lf 7896017195049270280216) (lf 3691405331) (lf 3691405331)) (node (lf 1062962225558880396) (lf 1071941932995690510) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986913395) (lf 114362363281476) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2483101701) (lf 3162391) (lf 7969885253729721565240) (lf 2483101701)) (node (lf 1286173) (lf 864786790262095907) (lf 1286173) (lf 1286173)) (node (lf 106115288604825) (lf 6641611579735509680158) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002144061472918) (lf 1044949473161969744) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 110511187435657) (lf 3424585) (lf 110511187435657) (lf 110511187435657)) (node (lf 127004935774343) (lf 5829873768000938803216) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441922744) (lf 7379508371979579588652) (lf 140750441922744) (lf 140750441922744)) (node (lf 123710025179345) (lf 9445408582657800060940) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11745222795) (lf 878288798419763216) (lf 11745222795) (lf 11745222795)) (node (lf 130304812884133) (lf 8265060158517142978576) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013063) (lf 8265060184905422045248) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577847527) (lf 135249997512726) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830836371463) (lf 819744752848519196) (lf 47830836371463) (lf 47830836371463)) (node (lf 64324987297813) (lf 6346391615862070296604) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071971074081079438) (lf 882790749182656534) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16577781975) (lf 127557845188696) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 9445624786226239815748) (lf 13221666949)) (node (lf 86441664369572064459407374) (lf 864790095440904244) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 8264961087021922041886) (lf 1564843) (lf 1564843)) (node (lf 123709622509721) (lf 6124949611188743929864) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 7084261372214724771856) (lf 7046766631) (lf 7046766631)) (node (lf 13758963909) (lf 8265060173910305767468) (lf 13758963909) (lf 13758963909)) (node (lf 942147) (lf 1152998479011676172) (lf 942147) (lf 942147))) (node (node (lf 5435957257) (lf 900809545336029200) (lf 5435957257) (lf 5435957257)) (node (lf 131404458746023) (lf 7084261376612771282968) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443769540) (lf 1071941932593037320) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 9445669796933746163734) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985488007) (lf 878296495940796446) (lf 100615985488007) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 8264898035527627112476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206733) (lf 15973179502) (lf 15101206733) (lf 15101206733)) (node (lf 2097388) (lf 8560036937906308562980) (lf 2097388) (lf 2097388)))) (node (node (node (lf 13355786375) (lf 3244337) (lf 13355786375) (lf 13355786375)) (node (lf 29140078370853) (lf 900827140743299136) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581245) (lf 6641611585233067819048) (lf 1581245) (lf 1581245)) (node (lf 1827027) (lf 6789140484234552836104) (lf 1827027) (lf 1827027))) (node (node (lf 86321394720901) (lf 3211625) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104447402149) (lf 6715389541134645952528) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503909063) (lf 8265006131814288850990) (lf 15503909063) (lf 15503909063)) (node (lf 8929278100447367282850) (lf 738668411999256590) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161207443) (lf 774702701744513048) (lf 14161207443) (lf 14161207443)) (node (lf 385041) (lf 7084324427007554584600) (lf 385041) (lf 385041)) (node (lf 44535388872717) (lf 1044920335097200652) (lf 44535388872717) (lf 44535388872717)) (node (lf 909415) (lf 107763280150566) (lf 909415) (lf 909415))) (node (node (lf 48932092846103) (lf 810740302842593320) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 7084360458003596869660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564237461) (lf 891803996086911014) (lf 14564237461) (lf 14564237461)) (node (lf 2105537) (lf 9445705833427346587684) (lf 2105537) (lf 2105537)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 8707691956389057855526) (lf 90117)) (node (lf 10330428896601853558792) (lf 918826693899681832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 7527091322972686172188) (lf 31339772813337) (lf 31339772813337)) (node (lf 14497120404) (lf 91269867929638) (lf 14497120404) (lf 14497120404))) (node (node (lf 13355901063) (lf 3506487) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414891845003001860) (lf 1008911876090232867) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548461) (lf 8264925063722461151272) (lf 1548461) (lf 1548461)) (node (lf 1663131) (lf 7674593206973476683784) (lf 1663131) (lf 1663131))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 128105521160357) (lf 8264916043329066860560) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 8265105211006091182126) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 9445705821332718682126) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004465157) (lf 810737553325326360) (lf 29139004465157) (lf 29139004465157)) (node (lf 532525) (lf 6641611576436974796824) (lf 532525) (lf 532525)) (node (lf 100344827939107644646129676) (lf 698139315632504846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909421) (lf 135251071254566) (lf 909421) (lf 909421)))) (node (node (node (lf 1335431) (lf 3326217) (lf 9445669805729839185958) (lf 1335431)) (node (lf 972878684850667668) (lf 878307491996762156) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719513) (lf 7379454321087469649950) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415303) (lf 1107993270875504708) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 110510650499207) (lf 3195205) (lf 110510650499207) (lf 110510650499207)) (node (lf 30239724216359) (lf 5829855753602429288464) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 8265060171711282511912) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 9445615746041636225032) (lf 14967038111) (lf 14967038111))) (node (node (lf 87420906365067) (lf 3473791) (lf 87420906365067) (lf 87420906365067)) (node (lf 15772016811) (lf 7527091316375616405520) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 7527136373262611120182) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 9445669795834234535956) (lf 7047274535) (lf 7047274535))) (node (node (lf 12147990677) (lf 878288799225069596) (lf 12147990677) (lf 12147990677)) (node (lf 12282388627) (lf 8264961083723387158552) (lf 12282388627) (lf 12282388627)) (node (lf 14027382927) (lf 828747553519894548) (lf 14027382927) (lf 14027382927)) (node (lf 204517015437364) (lf 140750642741316) (lf 204517015437364) (lf 204517015437364)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 9445624779629170049080) (lf 2483200005)) (node (lf 85837127663780156267462668) (lf 900815593925050414) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499763) (lf 7895990176750040891422) (lf 499763) (lf 499763)) (node (lf 48934106505241) (lf 1044953871208480856) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7379454313395251101828) (lf 3539277) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707362447522) (lf 6715317483540607893520) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 7379517379178834346028) (lf 680003) (lf 680003)) (node (lf 123709958062288) (lf 7674584201973245181964) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 6420178585566483398790) (lf 878296495001272336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062952877763674252) (lf 6420169582758764707864) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147913) (lf 698136016694919176) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 8781388851895389683734) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615582834835) (lf 878307490923020316) (lf 100615582834835) (lf 100615582834835)) (node (lf 846777897163571348) (lf 7379409283991684235292) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53331750395977) (lf 1071941933532561430) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249001689) (lf 140753058660456) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 9445705852119044259910) (lf 2617319431)) (node (lf 999903581552459918) (lf 1008913530995081268) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 855787295240175770) (lf 7896107270340352737310) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101272217) (lf 9445399573259522048008) (lf 15101272217) (lf 15101272217))) (node (node (lf 42334217707533) (lf 3375457) (lf 42334217707533) (lf 42334217707533)) (node (lf 2751766537) (lf 6346436645261274316816) (lf 2751766537) (lf 2751766537)) (node (lf 8412634141899923931268) (lf 7527082325669036064814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 114358739402766) (lf 1876163) (lf 1876163))) (node (node (lf 79724123619464) (lf 918841536031588368) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664260750) (lf 6346436649659320827928) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8560262142083443753096) (lf 698136016963354636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693645) (lf 107763145932836) (lf 7315693645) (lf 7315693645))) (node (node (lf 7895918115861830975622) (lf 900809546275553310) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 7379472334386467536924) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229187940496) (lf 828752501791981604) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8658018415) (lf 7969822192339821985828) (lf 8658018415) (lf 8658018415))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 9445561719338782097446) (lf 155655)) (node (lf 10330573028832560971784) (lf 1008898681950724136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542185) (lf 7527136358968959959068) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254343) (lf 891813891691561016) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 40133315338247) (lf 3359035) (lf 40133315338247) (lf 40133315338247)) (node (lf 125905692598437) (lf 918844288233209928) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592303) (lf 7379517376979811090472) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 747672312719130632) (lf 6241755165) (lf 6241755165))) (node (node (lf 6346382602072256233604) (lf 3309941) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936279962468516) (lf 7379481334988652527632) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 7896026217641687826484) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304034852) (lf 101165002326036) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 10268876947) (lf 864780748853870616) (lf 10268876947) (lf 10268876947)) (node (lf 335889) (lf 7527055291976643887128) (lf 335889) (lf 335889)) (node (lf 130306155323589) (lf 747682759824424974) (lf 130306155323589) (lf 130306155323589)) (node (lf 909393) (lf 114361557975096) (lf 909393) (lf 909393)))) (node (node (node (lf 1597579) (lf 3293453) (lf 9076770953051996094502) (lf 1597579)) (node (lf 1269787) (lf 918841537910636588) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 6641602572536254922782) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 1044943975603830854) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 84122371432581) (lf 3342661) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811120682653817520134) (lf 6641512492847125954576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575929) (lf 7084333445201925619756) (lf 4362575929) (lf 4362575929)) (node (lf 70925010280529) (lf 9445795890026731372552) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 96216999387271) (lf 684626312694005776) (lf 96216999387271) (lf 96216999387271)) (node (lf 3020251149) (lf 7527136352371890192400) (lf 3020251149) (lf 3020251149)) (node (lf 57730333745161) (lf 7896125297933001785398) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 101165136543766) (lf 7986798663) (lf 7986798663))) (node (node (lf 17044108140563) (lf 774704902311346204) (lf 17044108140563) (lf 17044108140563)) (node (lf 1482805) (lf 8265006119719660945432) (lf 1482805) (lf 1482805)) (node (lf 13624729743) (lf 972862741596012564) (lf 13624729743) (lf 13624729743)) (node (lf 2023543) (lf 13288505414) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 8707836081472738623544) (lf 10000343173)) (node (lf 103364630364300) (lf 963865983540813870) (lf 103364630364300) (lf 103364630364300)) (node (lf 417819) (lf 7527082316872943042590) (lf 417819) (lf 417819)) (node (lf 12691792317210438467608) (lf 1153040262265569368) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 1384489) (lf 7895909104260166680592) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 7379562415175108132908) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 9445480640251838119948) (lf 843877) (lf 843877))) (node (node (lf 44531361898509) (lf 810727101253836816) (lf 44531361898509) (lf 44531361898509)) (node (lf 3154436111) (lf 7526974227183351070744) (lf 3154436111) (lf 3154436111)) (node (lf 128107668906181) (lf 747682759421771784) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257833) (lf 9076545764274534137878) (lf 15638257833) (lf 15638257833))) (node (node (lf 118208171548823) (lf 918841536836894748) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 6346436651858344083484) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 12349300792) (lf 5436448785) (lf 5436448785)) (node (lf 17248887001) (lf 16509747316) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 1153035862407020624) (lf 4764852231)) (node (lf 352291) (lf 900819991971561526) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 6420241649148895789096) (lf 4362575901) (lf 4362575901)) (node (lf 15101272217) (lf 107761266884616) (lf 15101272217) (lf 15101272217))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 7084306408210998558736) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 7379517380278345973806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 6125057700878335901710) (lf 1892547) (lf 1892547))) (node (node (lf 114358941237384) (lf 1008885487811190800) (lf 114358941237384) (lf 114358941237384)) (node (lf 3154485265) (lf 7379454317788934766616) (lf 3154485265) (lf 3154485265)) (node (lf 15772262603) (lf 738675560435449868) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 127554355527716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026205551422750854) (lf 963857187447791646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 6641611578635998052380) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 1044925283906158628) (lf 1728659) (lf 1728659)) (node (lf 1720439936224313406) (lf 7969876235535350530084) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 7674737338654227218470) (lf 77978150488493595035746308)) (node (lf 119307280507017) (lf 878297596391964716) (lf 119307280507017) (lf 119307280507017)) (node (lf 11511025036863824265240) (lf 7896125283639350624284) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 65426781003799) (lf 1071957876786708536) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229502117) (lf 1008916280780783688) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 7379562412976084877352) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 7305739390291907379208) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044936279962452104) (lf 6715425569931664982032) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745223) (lf 7896071253637961613364) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 9933062164) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321931657349) (lf 900803493190197272) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 7084360455804573614104) (lf 3691421747) (lf 3691421747)) (node (lf 1062963875027697860) (lf 936833944174329870) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 860241) (lf 135252279214136) (lf 860241) (lf 860241)))) (node (node (node (lf 1089541) (lf 3293455) (lf 7969876246530466807864) (lf 1089541)) (node (lf 1302683) (lf 1008913530458210348) (lf 1302683) (lf 1302683)) (node (lf 101716973658265) (lf 7527046288075924013086) (lf 101716973658265) (lf 101716973658265)) (node (lf 8191327264458147414166) (lf 1153030364848504859) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 110511187370117) (lf 3260743) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005338443943) (lf 7526956208386795044880) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231151800) (lf 8264925065921484406828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12987084341976450695248) (lf 81373255860236) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 11745239183) (lf 878287698908119056) (lf 11745239183) (lf 11745239183)) (node (lf 59926403915789) (lf 7896107262643771342864) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 7896107289032050409536) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 127553416003606) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650327059) (lf 810737553593761820) (lf 30238650327059) (lf 30238650327059)) (node (lf 64325255864357) (lf 8265060162915189489688) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040845455) (lf 10403102742) (lf 16040845455) (lf 16040845455)) (node (lf 13798700558169410289718) (lf 127557308317776) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 1071957874169462840) (lf 11074117765)) (node (lf 10551960982613777399830) (lf 1008913530592428078) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 7379517371482252951582) (lf 1548459) (lf 1548459)) (node (lf 1777879) (lf 1108016360619688046) (lf 1777879) (lf 1777879))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 57727112241189) (lf 6420178585559972954128) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 7527172396562072010796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 9445669791436188024844) (lf 843843) (lf 843843))) (node (node (lf 1140957193) (lf 864780748316999696) (lf 1140957193) (lf 1140957193)) (node (lf 91277957943849737030778894) (lf 6420178589958019465240) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311039013001) (lf 936833943771676680) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 9076626829067826954262) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615985488019) (lf 1008913529384468508) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508503) (lf 7084306414808068325404) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223377) (lf 14496784472) (lf 6510223377) (lf 6510223377)) (node (lf 140753998905528) (lf 7231871364596804927524) (lf 140753998905528) (lf 140753998905528)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 9597689991) (lf 9597689991)) (node (lf 1400995) (lf 1008906378532118582) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 7527046293573482151976) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 135249057988616) (lf 761931) (lf 761931))) (node (node (lf 112709673787531) (lf 3195235) (lf 112709673787531) (lf 112709673787531)) (node (lf 57728185999369) (lf 8264898028930557345808) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 7379562416274619760686) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 7969732108252646506510) (lf 1925283) (lf 1925283))) (node (node (lf 10134659219) (lf 878287699444989976) (lf 10134659219) (lf 10134659219)) (node (lf 385065) (lf 6420241640352802766872) (lf 385065) (lf 385065)) (node (lf 1679437) (lf 891797947766325260) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 135250937036836) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48929945346069) (lf 774711505823563816) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 7895990175650529263644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564352197) (lf 1153011674963247140) (lf 14564352197) (lf 14564352197)) (node (lf 8657838145) (lf 9445624768634053771300) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 9076689888258703278118) (lf 1335429)) (node (lf 119309428007061) (lf 819749701120606252) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974313) (lf 6420223629252828135454) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151126) (lf 972885282054144068) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 79791760605869320014209030) (lf 3506497) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8412490009117514285188) (lf 1008918479804039244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516127) (lf 7527172394363048755240) (lf 516127) (lf 516127)) (node (lf 15101321431) (lf 8781478916191355863048) (lf 15101321431) (lf 15101321431))) (node (node (lf 25840603750411) (lf 3359103) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745468587) (lf 7896017190651223769104) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 7896125296833490157620) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 7969732111551181389844) (lf 1892455) (lf 1892455))) (node (node (lf 10268876933) (lf 1008889885857701912) (lf 10268876933) (lf 10268876933)) (node (lf 7717969971) (lf 8264952076524132401176) (lf 7717969971) (lf 7717969971)) (node (lf 1062963875027648652) (lf 1153006726288506894) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577880275) (lf 118760409858116) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630585349) (lf 3277079) (lf 8707755016679445807160) (lf 4630585349)) (node (lf 10478020865789331144716) (lf 864786796906020910) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953526441) (lf 6715398556030482104350) (lf 12953526441) (lf 12953526441)) (node (lf 9076798001593970114710) (lf 1071971070926241872) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110512261177481) (lf 3457353) (lf 110512261177481) (lf 110512261177481)) (node (lf 100617059360903) (lf 6198808649475800924176) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906360) (lf 7527082324569524437036) (lf 140750441906360) (lf 140750441906360)) (node (lf 141302345490649) (lf 90169349013516) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 96217938911367) (lf 756694357259911184) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739076749) (lf 8265105194513416765456) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 8265105220901695832128) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 6125057705276382412822) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832447049751) (lf 819740898585133084) (lf 47832447049751) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 6420178592157042720796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071978771065159822) (lf 891797948437413910) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577781943) (lf 14496464984) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 9445669822222513602628) (lf 13221798021)) (node (lf 122606218043535) (lf 900827139937992756) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564827) (lf 7379562407478526738462) (lf 1564827) (lf 1564827)) (node (lf 14564384969) (lf 9445363544462503018504) (lf 14564384969) (lf 14564384969))) (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 31338833174537) (lf 7379409277394614468624) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 8265105209906579554348) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 6051198666989325418510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79724190736521) (lf 900827137522073616) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384938639) (lf 7379409281792660979736) (lf 131403384938639) (lf 131403384938639)) (node (lf 7969930299079227113608) (lf 85221278908424) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 9445705825730765193238) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171532423) (lf 810734798842003486) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 6420241642551826022428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432081) (lf 1269876) (lf 14027432081) (lf 14027432081)) (node (lf 17181802684) (lf 747687705881919524) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 55528894275589) (lf 918839888039215168) (lf 55528894275589) (lf 55528894275589)) (node (lf 12685058221) (lf 6715398561528040243240) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 7969732104954111623176) (lf 1827019) (lf 1827019))) (node (node (lf 95117487743109) (lf 3260777) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716168335497) (lf 7084324422609508073488) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430036103) (lf 7527172397661583638574) (lf 14430036103) (lf 14430036103)) (node (lf 7852597349) (lf 9076536752677232869390) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 774708756306296856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362444841) (lf 7379472332187444281368) (lf 4362444841) (lf 4362444841)) (node (lf 59928551661581) (lf 1071941932861472780) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 108862791794726) (lf 909359) (lf 909359))) (node (node (lf 31337759285257) (lf 819747502097350696) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 7527082315773431414812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14497235140) (lf 936839992360697894) (lf 14497235140) (lf 14497235140)) (node (lf 17248821441) (lf 7231952430489609371686) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 8781478932684030279718) (lf 155653)) (node (lf 10330573011789929414664) (lf 918841537642201128) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558569) (lf 7896026204447548293148) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 1107976778201088038) (lf 1761367) (lf 1761367))) (node (node (lf 13356032135) (lf 3178809) (lf 13356032135) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 1008911880586788928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548445) (lf 7379508369780556333096) (lf 1548445) (lf 1548445)) (node (lf 122059885199514) (lf 7969741112153366380552) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 95118293049477) (lf 3506545) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104447385737) (lf 6641611572038928285712) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453701) (lf 7084369478396991160372) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 1152999578523303950) (lf 7852564549) (lf 7852564549))) (node (node (lf 10182836929063844724740) (lf 819738698689306648) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 368657) (lf 6715398552731947221016) (lf 368657) (lf 368657)) (node (lf 100344827939109294114897932) (lf 698140415144149006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449944145) (lf 140748629475366) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 1597575) (lf 3178765) (lf 8707836071577133973542) (lf 1597575)) (node (lf 7969822186296669536392) (lf 900814494413422636) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526455) (lf 7527028273677414498334) (lf 12953526455) (lf 12953526455)) (node (lf 119311441649815) (lf 1153029267149291588) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 92919001325703) (lf 3227973) (lf 92919001325703) (lf 92919001325703)) (node (lf 88858040197222780681601030) (lf 6198790635077291409424) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 8265105207707556298792) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 9445624753240890982408) (lf 1826975) (lf 1826975))) (node (node (lf 96216999387275) (lf 3506559) (lf 96216999387275) (lf 96216999387275)) (node (lf 8633859947400709554314) (lf 7896026197850478526480) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 7896071254737473241142) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 9445705824631253565460) (lf 7986864231) (lf 7986864231))) (node (node (lf 12147925125) (lf 756694358065217564) (lf 12147925125) (lf 12147925125)) (node (lf 16308953267) (lf 7379562404179991855128) (lf 16308953267) (lf 16308953267)) (node (lf 16040845521) (lf 882790749048438804) (lf 16040845521) (lf 16040845521)) (node (lf 1675403390463279156) (lf 114362497499206) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 7969930289725995352120) (lf 4630683653)) (node (lf 103914386137229) (lf 900815587818102830) (lf 103914386137229) (lf 103914386137229)) (node (lf 499755) (lf 8264925058224903012382) (lf 499755) (lf 499755)) (node (lf 53332287234073) (lf 1071975468972752984) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 7379454317793297612932) (lf 3244369) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8486285992611741450374) (lf 7084252365015470014480) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 7527091331768779194412) (lf 1614019) (lf 1614019)) (node (lf 140752589668568) (lf 8560027917512914272268) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1187857) (lf 783705503086960656) (lf 1187857) (lf 1187857)) (node (lf 1062952877763625100) (lf 6641530511643681980440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311039013061) (lf 698140414741495816) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 7674593214670058078230) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 900805692213452828) (lf 118207768879251) (lf 118207768879251)) (node (lf 828761849185206420) (lf 7526983236581629083676) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5436448841) (lf 1153006726825377814) (lf 5436448841) (lf 5436448841)) (node (lf 17249001657) (lf 135255768875116) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 1153030364848881734) (lf 4764803079)) (node (lf 8191210140077751713934) (lf 864791194952532022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 7896125284738862252062) (lf 1548349) (lf 1548349)) (node (lf 1777865) (lf 9445408580458776805384) (lf 1777865) (lf 1777865))) (node (node (lf 24740957888517) (lf 3408225) (lf 24740957888517) (lf 24740957888517)) (node (lf 7046766629) (lf 6420223621556246741008) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 7896017207143898185774) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 130851414065166) (lf 1876131) (lf 1876131))) (node (node (lf 936828446616682632) (lf 963849490866397200) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071961176664227982) (lf 6420223625954293252120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1663051) (lf 698139315498287116) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 108862657576996) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026205551489900690) (lf 900827138461597726) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 7527046286976412385308) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 882795697320525860) (lf 1728595) (lf 1728595)) (node (lf 1720445434319454302) (lf 8560118002699601379364) (lf 1720445434319454302) (lf 1720445434319454302))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 7305793449980110340134) (lf 548871)) (node (lf 84122774184073) (lf 1008913530189774888) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 7896071240443822080028) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106488855) (lf 936849887965347896) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 22541666230281) (lf 3391803) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517145063557) (lf 963880277192015939) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592287) (lf 7527091329569755938856) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 9076545756577952743432) (lf 1826911) (lf 1826911))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044928033423917192) (lf 7527055287578597376016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852103) (lf 8264961099116549947444) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709733) (lf 114359142055956) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626131) (lf 864774695835664408) (lf 99516339626131) (lf 99516339626131)) (node (lf 532497) (lf 7895990173451506008088) (lf 532497) (lf 532497)) (node (lf 114912724033677) (lf 828747553117241358) (lf 114912724033677) (lf 114912724033677)) (node (lf 893033) (lf 118759604551736) (lf 893033) (lf 893033)))) (node (node (node (lf 1335443) (lf 3162383) (lf 9445705834526858215462) (lf 1335443)) (node (lf 237595) (lf 963877534184423468) (lf 237595) (lf 237595)) (node (lf 106115288703145) (lf 6715389548831227346974) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804653068487) (lf 1071965573368102982) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 92918464454789) (lf 3162439) (lf 92918464454789) (lf 92918464454789)) (node (lf 88859811120685952352403462) (lf 6715299469142098378768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657575993) (lf 7379481350381815316524) (lf 8657575993) (lf 8657575993)) (node (lf 106390194929471084095537232) (lf 9445804897225986129928) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9731956871) (lf 878285499884830736) (lf 9731956871) (lf 9731956871)) (node (lf 3020201997) (lf 7896071233846752313360) (lf 3020201997) (lf 3020201997)) (node (lf 99135164195684672269221896) (lf 8265060179407863906358) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 107762206408726) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650343447) (lf 783712100156727324) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579221) (lf 7527172385566955733016) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040845511) (lf 1044920335634071572) (lf 16040845511) (lf 16040845511)) (node (lf 7986896983) (lf 135253218738246) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 8781623057767711047736) (lf 11074084997)) (node (lf 846763051944411276) (lf 1008901980485435427) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11584834534455200006170) (lf 7896017198347805163550) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1549291054346862616) (lf 1071984265065775208) (lf 1549291054346862616) (lf 1549291054346862616))) (node (node (lf 1006739467) (lf 3490135) (lf 1006739467) (lf 1006739467)) (node (lf 2751782949) (lf 8264843985735028801552) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 7527136367765052981292) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 7305739392490930634764) (lf 942181) (lf 942181))) (node (node (lf 1140973577) (lf 810737552788455440) (lf 1140973577) (lf 1140973577)) (node (lf 7449468967) (lf 7895909108658213191704) (lf 7449468967) (lf 7449468967)) (node (lf 119310502109321) (lf 828747552714588168) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 7674674279463350894614) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615582834823) (lf 963856087936163868) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508531) (lf 6420223628153316507676) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510223433) (lf 13154607172) (lf 6510223433) (lf 6510223433)) (node (lf 17248886969) (lf 17180917876) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 9445804941206451241048) (lf 2617434119)) (node (lf 417827) (lf 918834384642531382) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 6641602578033813061672) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 108860778528776) (lf 14564270233) (lf 14564270233))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825541129) (lf 7379454313390888255504) (lf 3825541129) (lf 3825541129)) (node (lf 12027736550504384708614) (lf 7527091332868290822190) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892515) (lf 6789140487533087719438) (lf 1892515) (lf 1892515))) (node (node (lf 114358941221000) (lf 1008913528579162128) (lf 114358941221000) (lf 114358941221000)) (node (lf 385069) (lf 7527028270378879615000) (lf 385069) (lf 385069)) (node (lf 13758980235) (lf 747682759690207244) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 129753378816036) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 1008893184392585246) (lf 1253401) (lf 1253401)) (node (lf 135801968418967) (lf 6715398554930970476572) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 1071946881670430756) (lf 16309215443) (lf 16309215443)) (node (lf 2105473) (lf 9445615761434799013924) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 8707755006783841157158) (lf 1106053)) (node (lf 119309428007063) (lf 810742494416699427) (lf 119309428007063) (lf 119309428007063)) (node (lf 11511056563710617518104) (lf 8265060165114212745244) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 65426780905495) (lf 1107986673805738040) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 963882476215304259) (lf 125905692565637) (lf 125905692565637)) (node (lf 516151) (lf 7527136365566029725736) (lf 516151) (lf 516151)) (node (lf 778327) (lf 7674674271766769500168) (lf 778327) (lf 778327))) (node (node (lf 7527046286980976582788) (lf 3187075) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1400875) (lf 7084360451406527102992) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 8265006135112823734324) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 135249863294996) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339658901) (lf 900827138058944536) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 7379508360984463310872) (lf 3557187603) (lf 3557187603)) (node (lf 936861435992506508) (lf 972862741193359374) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1056849) (lf 140749837434936) (lf 1056849) (lf 1056849)))) (node (node (node (lf 872488965) (lf 3195157) (lf 9445615772429915291704) (lf 872488965)) (node (lf 1269907) (lf 810743593928343587) (lf 1269907) (lf 1269907)) (node (lf 12416622761) (lf 7895981169550786134046) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 1153030366660919366) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 110512261111941) (lf 3293511) (lf 110512261111941) (lf 110512261111941)) (node (lf 100616656707719) (lf 7895891089861657165840) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231151800) (lf 6715425585324827770924) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12987084341976450662480) (lf 9445399575458545303564) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 96217938911371) (lf 734173610343907344) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739125925) (lf 8265042144118633463824) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 8265042170506912530496) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 130851950936086) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830836371475) (lf 810733699330375708) (lf 47830836371475) (lf 47830836371475)) (node (lf 64325255864341) (lf 8265105198911463276568) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065159878) (lf 738675561106538518) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577880279) (lf 135253889826896) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 9076870042139403075640) (lf 13221601413)) (node (lf 10551960982613777399822) (lf 819754099167117364) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 7527091324072197799966) (lf 1548443) (lf 1548443)) (node (lf 14564384921) (lf 140747891277940) (lf 14564384921) (lf 14564384921))) (node (node (lf 13624254603) (lf 3342681) (lf 13624254603) (lf 13624254603)) (node (lf 3825541159) (lf 6641539514444890226704) (lf 3825541159) (lf 3825541159)) (node (lf 11953940559313576148996) (lf 7896107278036934131756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843811) (lf 9445705820233207054348) (lf 843811) (lf 843811))) (node (node (lf 44531361882121) (lf 864770297789153296) (lf 44531361882121) (lf 44531361882121)) (node (lf 96218744414351) (lf 6641539518842936737816) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 972862740790706184) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 9445615753738217619478) (lf 1925227) (lf 1925227))) (node (node (lf 118208171532435) (lf 878294296917508126) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633258007) (lf 7527028272577902870556) (lf 65424633258007) (lf 65424633258007)) (node (lf 12396644407632368042000) (lf 15570526312) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 135255501242552) (lf 7305658340891777351716) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 10134560903) (lf 3309867) (lf 10134560903) (lf 10134560903)) (node (lf 1466531) (lf 1008913531129298998) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 7895981175048344272936) (lf 12953559213) (lf 12953559213)) (node (lf 778315) (lf 140746616209416) (lf 778315) (lf 778315))) (node (node (lf 95118293049483) (lf 3457381) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716168335525) (lf 6420241635954756255760) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023060679) (lf 7527136368864564609070) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 8560027918612425900046) (lf 1990851) (lf 1990851))) (node (node (lf 12013707411) (lf 711652308504789016) (lf 12013707411) (lf 12013707411)) (node (lf 4362461201) (lf 6641602569237720039448) (lf 4362461201) (lf 4362461201)) (node (lf 42336231399437) (lf 936833944040112140) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 140748495257636) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 878296496611885096) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 8264925057125391384604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564352149) (lf 828753601303609382) (lf 14564352149) (lf 14564352149)) (node (lf 8657838145) (lf 8560262117887677497380) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 9445624769733565399078) (lf 1597573)) (node (lf 119309428007049) (lf 864785690750451747) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 6641584558137745408030) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038389123694614) (lf 1044942876092203076) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 79791760605869320014209028) (lf 3522881) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8412526037914533249156) (lf 1008923970718318659) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 7896107275837910876200) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 828737106011947016) (lf 1843423) (lf 1843423))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11611234443) (lf 8264952072126085890064) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 8265060178308352278580) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 7969741118750436147220) (lf 7449944167) (lf 7449944167))) (node (node (lf 12147957909) (lf 1008913529116033048) (lf 12147957909) (lf 12147957909)) (node (lf 12282405043) (lf 7084369463003828371480) (lf 12282405043) (lf 12282405043)) (node (lf 14027415751) (lf 10403086356) (lf 14027415751) (lf 14027415751)) (node (lf 16577880243) (lf 127556503011396) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 3326231) (lf 8781541992974418231352) (lf 1409392645)) (node (lf 10478164980977407000588) (lf 864786790463569966) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526425) (lf 7084333437505344225310) (lf 12953526425) (lf 12953526425)) (node (lf 1777753) (lf 114359612112976) (lf 1777753) (lf 1777753))) (node (node (lf 110512261243017) (lf 3375437) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875364007) (lf 6346382602065745772560) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 7896017206044386557996) (lf 565315) (lf 565315)) (node (lf 141302345490641) (lf 135249326424076) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10671480967) (lf 878294295977984016) (lf 10671480967) (lf 10671480967)) (node (lf 846771849111306380) (lf 5829873772398985314328) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455614601) (lf 8265105225299742343240) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 6789140491931134230550) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546404981246148614) (lf 878301993364799516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 6641539521041959993372) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065127054) (lf 936833944711200790) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577650871) (lf 135254426697816) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1105927) (lf 3227941) (lf 9445705851019532632132) (lf 1105927)) (node (lf 855771350710796430) (lf 918833285130903604) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466539) (lf 7527136360068471586846) (lf 1466539) (lf 1466539)) (node (lf 119311441666201) (lf 9445372551661757775880) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 42333143932939) (lf 3490139) (lf 42333143932939) (lf 42333143932939)) (node (lf 57728185999399) (lf 7526983229984559317008) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495621) (lf 6715425586424339398702) (lf 13490495621) (lf 13490495621)) (node (lf 1892581) (lf 6051207674188580175886) (lf 1892581) (lf 1892581))) (node (node (lf 114908697059469) (lf 918813493921341456) (lf 114908697059469) (lf 114908697059469)) (node (lf 855780147877691534) (lf 7526983234382605828120) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8560226109437932765320) (lf 1107970729612066824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 1153003976569815062) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782210711) (lf 864780749256523806) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730988573316399126) (lf 6641602571436743295004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14027399313) (lf 16510050422) (lf 14027399313) (lf 14027399313)) (node (lf 2097340) (lf 9076545771971115532324) (lf 2097340) (lf 2097340)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 88253503491431971867082756) (lf 918839882200670272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058205) (lf 7379481348182792060968) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 9445471630853560107016) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787525) (lf 3309929) (lf 112709673787525) (lf 112709673787525)) (node (lf 128105521160359) (lf 7379472327789397770256) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503777927) (lf 7896107279136445759534) (lf 15503777927) (lf 15503777927)) (node (lf 7047258181) (lf 828740404546830350) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 774702703288090648) (lf 1220629) (lf 1220629)) (node (lf 3020234769) (lf 7527046284777389129752) (lf 3020234769) (lf 3020234769)) (node (lf 100344827939109294114947140) (lf 85221547343884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943791) (lf 118758396592166) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945329673) (lf 864783498371137576) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515577) (lf 7896017197248293535772) (lf 1515577) (lf 1515577)) (node (lf 118761350267028) (lf 972868789379727398) (lf 118761350267028) (lf 118761350267028)) (node (lf 17248821441) (lf 7305739406784581795878) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 548869) (lf 3227907) (lf 828753598686363686) (lf 548869)) (node (lf 10330573028832560988180) (lf 963877533915988008) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558553) (lf 8264961085922410414108) (lf 35737953558553) (lf 35737953558553)) (node (lf 52232775721031) (lf 1153012774474874918) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 7305658333200028598407) (lf 3211577) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 1008911876090257472) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 7527082322370501181480) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 8707610875103090622472) (lf 6510321741) (lf 6510321741))) (node (node (lf 112710479093893) (lf 3195253) (lf 112710479093893) (lf 112710479093893)) (node (lf 128105521160329) (lf 6715398548333900709904) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964805) (lf 7379517383576880857140) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564517) (lf 82473304375316) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321931657363) (lf 819744752580083736) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362412049) (lf 7084333434206809341976) (lf 4362412049) (lf 4362412049)) (node (lf 114912724082885) (lf 10403037198) (lf 114912724082885) (lf 114912724082885)) (node (lf 909417) (lf 107764488110136) (lf 909417) (lf 909417)))) (node (node (node (lf 1204363) (lf 3195149) (lf 8781623047872106397734) (lf 1204363)) (node (lf 972878684850667656) (lf 900827139401121836) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107875993) (lf 8264898036627138740254) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804250415255) (lf 936857584546742342) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 110511187370119) (lf 3260741) (lf 110511187370119) (lf 110511187370119)) (node (lf 88859811120685952419553314) (lf 6346364587667236257808) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819226783) (lf 6641611587432091074604) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 9445669789237164769288) (lf 1843297) (lf 1843297))) (node (node (lf 9731956875) (lf 3539327) (lf 9731956875) (lf 9731956875)) (node (lf 1417261) (lf 8264961079325340647440) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 8265006136212335362102) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 1153002877058187284) (lf 7449927751) (lf 7449927751))) (node (node (lf 6641530511650192507012) (lf 756690503801831452) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308920467) (lf 7527136356769936703512) (lf 16308920467) (lf 16308920467)) (node (lf 16040730767) (lf 891797948303196180) (lf 16040730767) (lf 16040730767)) (node (lf 1675403390463279156) (lf 118760544075846) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 936849885348102200) (lf 4630814725)) (node (lf 86321998758028) (lf 900827139535339566) (lf 86321998758028) (lf 86321998758028)) (node (lf 499739) (lf 6715425577628246376478) (lf 499739) (lf 499739)) (node (lf 1549291054346977352) (lf 1108004265991782488) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 7379454317793767399558) (lf 3359063) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8486322021408760414342) (lf 7379400270195359711248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 7896026213243641315372) (lf 1630403) (lf 1630403)) (node (lf 140752589668560) (lf 9445471633052583362572) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9346855575561) (lf 783715955024183312) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 6715317487938654404632) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 10402988040) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 7969741119849947774998) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87421443301511) (lf 900827138327379996) (lf 87421443301511) (lf 87421443301511)) (node (lf 846776247694688404) (lf 7895918118056491204636) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510223437) (lf 11007123492) (lf 6510223437) (lf 6510223437)) (node (lf 16577798361) (lf 140753327095916) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 9445705857616602398800) (lf 1543626759)) (node (lf 303139) (lf 864791188510081078) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 8265060166213724373022) (lf 4362575925) (lf 4362575925)) (node (lf 14564270233) (lf 91268592222216) (lf 14564270233) (lf 14564270233))) (node (node (lf 42333143932933) (lf 3440993) (lf 42333143932933) (lf 42333143932933)) (node (lf 31338833158153) (lf 6641584550441164013584) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027664485213765386246) (lf 8264952088618760306734) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925351) (lf 135249460641806) (lf 1925351) (lf 1925351))) (node (node (lf 936828446616682632) (lf 963877532305375248) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781505959233624260750) (lf 6641584554839210524696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5167996939) (lf 698140415009931276) (lf 5167996939) (lf 5167996939)) (node (lf 15906726093) (lf 114360215797796) (lf 15906726093) (lf 15906726093))) (node (node (lf 7896026202252887867526) (lf 918821190502998046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 7895981168451274506268) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761491) (lf 891802896575283236) (lf 1761491) (lf 1761491)) (node (lf 1720445434319323198) (lf 828752499174735908) (lf 1720445434319323198) (lf 1720445434319323198))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 7969876236634862157862) (lf 155659)) (node (lf 101715094462613) (lf 783720896249823267) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638497305) (lf 8265006121918684200988) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426915254295) (lf 972878684984377400) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 40133852274697) (lf 3506491) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229469349) (lf 963880284506996808) (lf 125906229469349) (lf 125906229469349)) (node (lf 532543) (lf 7896026211044618059816) (lf 532543) (lf 532543)) (node (lf 6510338135) (lf 9445480638052814864392) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046280383705464964) (lf 3277175) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8560118005452542083208) (lf 7895990169053459496976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874311) (lf 7379562419573154644020) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 118757188632596) (lf 15638241477) (lf 15638241477))) (node (node (lf 10537312403) (lf 878307490654584856) (lf 10537312403) (lf 10537312403)) (node (lf 11215908652483279650832) (lf 8264925054926368129048) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 130306155323533) (lf 882790748645785614) (lf 130306155323533) (lf 130306155323533)) (node (lf 1056877) (lf 127555697705016) (lf 1056877) (lf 1056877)))) (node (node (node (lf 1597587) (lf 3211535) (lf 9076870032243798425638) (lf 1597587)) (node (lf 253979) (lf 1008900885470511148) (lf 253979) (lf 253979)) (node (lf 106115288703129) (lf 7084324430306089467934) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116066455) (lf 108862053974086) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110510650499205) (lf 3211591) (lf 110510650499205) (lf 110510650499205)) (node (lf 100617059377319) (lf 7084234350616960499728) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806492703664705601592) (lf 7527055302971760164908) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12986944728738600517712) (lf 1152996279988420616) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938927759) (lf 734172510832263184) (lf 96217938927759) (lf 96217938927759)) (node (lf 7315234853) (lf 8265006115321614434320) (lf 7315234853) (lf 7315234853)) (node (lf 99135754527527676485877768) (lf 8265105215404137693238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 108861718052886) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836387863) (lf 783715955829489692) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864371) (lf 7896107267041817853976) (lf 64325255864371) (lf 64325255864371)) (node (lf 14966907023) (lf 1071941933398343700) (lf 14966907023) (lf 14966907023)) (node (lf 7986798679) (lf 140750776959046) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 972878682367131704) (lf 13221568645)) (node (lf 1302559) (lf 1008901984982138926) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 8264952079822667284510) (lf 1564861) (lf 1564861)) (node (lf 15101272279) (lf 127553751646312) (lf 15101272279) (lf 15101272279))) (node (node (lf 2885804043) (lf 3539287) (lf 2885804043) (lf 2885804043)) (node (lf 31338833174565) (lf 6198817656675055681552) (lf 31338833174565) (lf 31338833174565)) (node (lf 55530505150469) (lf 7896071249239915102252) (lf 55530505150469) (lf 55530505150469)) (node (lf 827427) (lf 828739305035202572) (lf 827427) (lf 827427))) (node (node (lf 44531361898505) (lf 819734301515366416) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449468943) (lf 8264843990133075312664) (lf 7449468943) (lf 7449468943)) (node (lf 128106595131529) (lf 882790748243132424) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241449) (lf 7969822184643240591382) (lf 15638241449) (lf 15638241449))) (node (node (lf 118207768879239) (lf 963877533110681628) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 6641584557038233780252) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750363153) (lf 13288824902) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248755897) (lf 140753998184566) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 1153040260453531736) (lf 4764917767)) (node (lf 1351843) (lf 963870381587324982) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 7084324435803647606824) (lf 4094074909) (lf 4094074909)) (node (lf 778333) (lf 118756383326216) (lf 778333) (lf 778333))) (node (node (lf 86321394720907) (lf 3539297) (lf 86321394720907) (lf 86321394720907)) (node (lf 7046897705) (lf 7527028265980833103888) (lf 7046897705) (lf 7046897705)) (node (lf 14430052551) (lf 7896026214343152943150) (lf 14430052551) (lf 14430052551)) (node (lf 1990891) (lf 7231862345302922264590) (lf 1990891) (lf 1990891))) (node (node (lf 1204243) (lf 734172511369134104) (lf 1204243) (lf 1204243)) (node (lf 4362461225) (lf 7895963151853741735960) (lf 4362461225) (lf 4362461225)) (node (lf 1925323) (lf 828747552983023628) (lf 1925323) (lf 1925323)) (node (lf 15906676909) (lf 130852890460196) (lf 15906676909) (lf 15906676909))) (node (node (lf 13745439023113) (lf 1008913529518686238) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 7084333436405832597532) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 90170356301860) (lf 14430134419) (lf 14430134419)) (node (lf 1056865) (lf 7969885242734605287460) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8781541983078813581350) (lf 1138821)) (node (lf 101715094446217) (lf 810742501865848876) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511056563710483300376) (lf 8265105201110486532124) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 103367511432038939215151174) (lf 891820488761327684) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6641602578041397330052) (lf 1008918477656555596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 7896071247040891846696) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 7969822176946659196936) (lf 6376054815) (lf 6376054815))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 3154485291) (lf 7379508356586416799760) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7527172400960118521908) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 140747421515796) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537345173) (lf 918817891968114712) (lf 10537345173) (lf 10537345173)) (node (lf 7717953587) (lf 7527082313574408159256) (lf 7717953587) (lf 7717953587)) (node (lf 1062963875027697804) (lf 1044920335231418382) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577380159482921549904) (lf 108864805060676) (lf 13577380159482921549904) (lf 13577380159482921549904)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 7674737348549831868472) (lf 1409359877)) (node (lf 1269899) (lf 810743601377476654) (lf 1269899) (lf 1269899)) (node (lf 12416622745) (lf 8264916051025648255006) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 972891879123910736) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 92919001391241) (lf 3342663) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875314855) (lf 8264825971336519286800) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750441922748) (lf 7084360466799689891884) (lf 140750441922748) (lf 140750441922748)) (node (lf 12987084341976316444752) (lf 82472767504396) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 10671480971) (lf 711647910458277904) (lf 10671480971) (lf 10671480971)) (node (lf 130303739125901) (lf 7896125277042280857616) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 7896125303430559924288) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 10067279894) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650327047) (lf 819740897712562204) (lf 30238650327047) (lf 30238650327047)) (node (lf 64325524299813) (lf 6198817663272125448220) (lf 64325524299813) (lf 64325524299813)) (node (lf 999913480043151502) (lf 747682760361295894) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577880247) (lf 140751448047696) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 9445804923614265196600) (lf 11074183301)) (node (lf 10551960982613777367054) (lf 819754092724666420) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564851) (lf 7896026205547059920926) (lf 1564851) (lf 1564851)) (node (lf 15101272279) (lf 1153056754939986038) (lf 15101272279) (lf 15101272279))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 2751782921) (lf 6715326490739862650896) (lf 2751782921) (lf 2751782921)) (node (lf 11953940561512599404548) (lf 7896125292435443646508) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 942187) (lf 9445795892225754628108) (lf 942187) (lf 942187))) (node (node (lf 5435957261) (lf 878307490117713936) (lf 5435957261) (lf 5435957261)) (node (lf 131403384971431) (lf 6715326495137909162008) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906121) (lf 1044920334828765192) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 9445624760937472376854) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145171) (lf 774708756708950046) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424633159703) (lf 7895963154052764991516) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 15838961772) (lf 14027432137) (lf 14027432137)) (node (lf 17248919741) (lf 7969741127546529169444) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 900825483422752832) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 8264916056523206393896) (lf 12953559197) (lf 12953559197)) (node (lf 12765570287955020955674) (lf 6125057697579801018376) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 112710479093899) (lf 3178857) (lf 112710479093899) (lf 112710479093899)) (node (lf 92919941079177) (lf 6641602564839673528336) (lf 92919941079177) (lf 92919941079177)) (node (lf 118210990497927) (lf 7896071250339426730030) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 8781388847497343172622) (lf 1990819) (lf 1990819))) (node (node (lf 12013723795) (lf 878294296514854936) (lf 12013723795) (lf 12013723795)) (node (lf 532527) (lf 6715389545532692463640) (lf 532527) (lf 532527)) (node (lf 59928820162629) (lf 972862741059141644) (lf 59928820162629) (lf 59928820162629)) (node (lf 909419) (lf 101166210285606) (lf 909419) (lf 909419))) (node (node (lf 48929945346057) (lf 783718705078321192) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 6715425576528734748700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14161584277) (lf 882796796832153638) (lf 14161584277) (lf 14161584277)) (node (lf 2105569) (lf 9076770951952484466724) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 7969930279830390702118) (lf 1138823)) (node (lf 828746454143238280) (lf 864785697394393132) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639157) (lf 6715371534432717832222) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 1071964473856475204) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113556504708) (lf 1008923977362178134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 8265042157312772997160) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 9076626821371245559816) (lf 15101321375) (lf 15101321375))) (node (node (lf 9961448974183116652550) (lf 3408255) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 15772000427) (lf 7084369458605781860368) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 8265105214304626065460) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 7969822183543728963604) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339626117) (lf 734173611149213724) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 7527091320773662916632) (lf 12148170899) (lf 12148170899)) (node (lf 14966988999) (lf 738675560972320788) (lf 14966988999) (lf 14966988999)) (node (lf 135256239390898) (lf 13154287684) (lf 135256239390898) (lf 135256239390898)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 891813889074315320) (lf 2483134469)) (node (lf 10478164998020038606868) (lf 878307492130979886) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12416524441) (lf 7379481342685233922078) (lf 12416524441) (lf 12416524441)) (node (lf 53332287348809) (lf 1107999867945271376) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 6198790635083801870468) (lf 3391821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427527) (lf 6420169578360718196752) (lf 127005338427527) (lf 127005338427527)) (node (lf 581699) (lf 8264952087519248678956) (lf 581699) (lf 581699)) (node (lf 141302345441489) (lf 140746884644876) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11745222791) (lf 774708755769425936) (lf 11745222791) (lf 11745222791)) (node (lf 1062952877763674276) (lf 6198808653873847435288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906183) (lf 8265105227498765598796) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 7305649325995941199894) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517546408279781031942) (lf 864780749122306076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6936804533563976614036) (lf 6715326497336932417564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978770662473870) (lf 972862741730230294) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1112522164304265398) (lf 140751984918616) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1153029265337253956) (lf 1006706695)) (node (lf 999886538786652302) (lf 963869282075697204) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466523) (lf 7896071241543333707806) (lf 1466523) (lf 1466523)) (node (lf 14564384921) (lf 6124985639985762959368) (lf 14564384921) (lf 14564384921))) (node (node (lf 24740957921293) (lf 3539291) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727112241161) (lf 7895918111459421437968) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369609413) (lf 7084360467899201519662) (lf 15369609413) (lf 15369609413)) (node (lf 1925349) (lf 9445408583757311688718) (lf 1925349) (lf 1925349))) (node (node (lf 114908697059465) (lf 918823943845543952) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071961176664260774) (lf 7895918115857467949080) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8560262138234951729288) (lf 1152996279987691528) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1071986469458493610) (lf 91270471270436) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118209782145159) (lf 864777994370547742) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 6715389547731715719196) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206673) (lf 17181139072) (lf 15101206673) (lf 15101206673)) (node (lf 17181802684) (lf 7231952429390097743908) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044227608610) (lf 963875879145463872) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548469) (lf 7527055300772736909352) (lf 1548469) (lf 1548469)) (node (lf 1728715) (lf 6789149491433807593480) (lf 1728715) (lf 1728715))) (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447402121) (lf 7527046280379342618640) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023044231) (lf 7896125293534955274286) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 9445615749340171108366) (lf 7047258149) (lf 7047258149))) (node (node (lf 29139004465171) (lf 783709901133471768) (lf 29139004465171) (lf 29139004465171)) (node (lf 368681) (lf 7895981166252251250712) (lf 368681) (lf 368681)) (node (lf 100344827885064449117683724) (lf 1107970729880502284) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 127554489745446) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846101) (lf 900812295390167080) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558581) (lf 8264952078723155656732) (lf 35737953558581) (lf 35737953558581)) (node (lf 14497235092) (lf 1044926383417786406) (lf 14497235092) (lf 14497235092)) (node (lf 3162371) (lf 7674674288259443916838) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p37325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42d28e3c65f044547163de83f6a387083406251c1876a2aaa8dfc7b70df146468c8886e91ab05c40de8649107a224c46a51bd8f7a18da8c5d18b0c7146268c484eaa37713a48dcc11f106222c2451c67f0cf618c204ec8a3122e01c404e51b7808a05c426a81bd114220e648a88388d9f1b3c36583cf055546b633f86308c4f131402a91ac87d3189c1f481e4a327464c04c51b58ad216ea8b8c735098e14fc8b851b38dd61bb401851b1897e0f5c8bd91972313462445a51af898e1c3402a8535235b164427150f5898e1ccc29f90f4a3571c9c27451a980ca13a28d3c065231d4696365911e91e714d43a946db922e23cc36d48a984e20b1a406c80d115102764579136800b00140de409b8eae1dca000c09b000202728d1c3e7058d43ae10790eaa3431cbc88f519f908a21428cec32308c5466e2b7875ea247448c4515199807618e28cbc2690e5e0aaa87cc73721f144ae13481f5079e44ac04d519586960aa28c9c8232323224c45b9136a31f12fc395860b09d5463647e8746a31742dc457518991c221b28c3c6ef0f0146163a3911511ed460e1a682a88c7312f438284d48c6f18dc33c8638a30319548bfc5e70c6945f625e806f0a1218548bd917d03793b0e01c80351d8545f641d88b2a2f71cac30a84eaa2f3458403288fd22ef0264410c8e1104145d6109807501890fe639f80790a010fde1fb845707f145ce4348831921a20c28b8c6250a0145be00c801503c145b600a81e2a2d706f4435883b91fe20ea1e4c3070aae031a1e2c3c908a20f128b4c22f0d22126c3f3907904a5459e35084ef0c6142d604290b483d3065c2ff41e583d200840f2516584de014c14b4f0f8ad216da783cf071e1e3e340f88f309e0f459478581f91e0d45960ff81f31e55458e0b981a6a2c31c843a3515f8e2e0a7a8aec5f70d09456e3ab8780a2b304dc018515789460fc237bc6f7006145560b981e290031c8c0388747100223da140c267007e0ccc140515381a2050a8a8c6a10d09453e068810ea12b08cc84a8684a29b063c83a42c98e820b228a5c49f217d452621d80c8a28f249c448c44d113e22428a2c3db22872484440c9131101098e2538262849708c41255141887612c289fc2370462043289ec5e90f3d1e863d088f9120f245c483513b84e60c74018511f80ca447a89cc49f096122b640c8801900222b427451378e5e13a625f84e8a26b12fc03884ea8f4f1c1c14287a72267217c484c8ff121144c61ce8462a25f1154230833ca25b09c439e86f8a2570aac894c8651031449e17d873d00ee0b12892c09710b7216c891c917103521e64868878a243219447b511f897e13a488ec097223722b448a88188f371be43cd8684a23311ac25744d3897a134a88bc859222b24544565113a2263dfc1668f6aa2270b9416c8f5ea2231a0c2ca510f801203b2886c2670501442e03a80c0a21301cc03c85b6a20f12f437e851b09a54416414885ca10b15a42ca41158d3a1b0a088c6fd0a3e1d1a00bc111002e0452402c4a5210919ce26c85948b0b08bc24981ad04a515fe47588ed113509861198260897715fc33985848973204442940c98976113c25c40c78192005406348038026201440151038d6644063f490ff9236238a87ec20b11ce21064898840a1b7003400090daa1f71c4417c8752a1f309c41f282fd058d43de37f8280a1bb131c86e50f58c461402879c3a508c543c6263853b0e6a1402877c39d07e543b686f888691a711fc241829e9017202c4698648a1d705cc0f3488991fe2222485c4c504de016c01848d1801600044684835922e20d2406c80d121543a62ce859f0c561a12873cd990d09439686f88f8a1c71c5c02d84e2a1c3238445448d1830a234432450df922e216a86ec6250a721402431c17508c5203e407886281b308dc06c50db8c9242bc26a50d991fe234a864c5a30b420d8a427d0c9109d435e3ba8362a1ab1c543b950d38e820b1a868c2710591433e0bb81e0a19b05cc0f050cb82820d8a864c91d11c5431e0d0818f006143160c5819b0061430e144833ca183050485fc31b06c5098e35282330282098a85ec2710e860b22414c90d105142ee33686b6a16708c485950b9830a229c41bc8ff106d23464688834a16f245c45150b58e860b1a463c91d118d233642288e4919723b446648119022232a441c8cd11da220a855c231215542ce23b824aa16322a44708860a15f228c468c91711a142b6451891711f142ae242824a92030c6c1af41a5834a1384301481390262402854c4750961429e21c84b0885f10bc23950a587f6428e22e8366820f041c12550a184e609d4231509f86360d0a84ec48321371dc43f05099912e211648c884490e320044388318a12f0a1c23d833ca12b05e413050938992132c342495992b625640185091873a423e18d847b08c542361c1838d15f9422e23e819520e942262138226a10f0674114508584660724130489d90b2219648a8864902f205c44e48f1900223c436d4877920621da841c173006142061198262a0ff179c2ff507d912a41ee48e884ea0f3249442ac8ed10a9246e48e891a885b10b4239c473096141de48d891d1129212e11881090902092a40ac815109509261188197049141d61188248a0e708b4344846b047d41c61178693091a094a35bc0bd04511ad635b866f0d69) (ReplayFast.packedGroup 6 0x19a490b8079241e3d9a90bc6692432485c7b352199ece486490e52358ada0362913cde70d0948667b383f9243208748b950a58946429290cc6690fa945ae352825e9fdf0f5c7f44fe58af2134a3c7c78f1fc93b1638687528f1f01d4917891d0f1e012c0278ec49ddf3bc42828eee9fcb01d43c7801922d53b161098ec49fb33b840a58eba9d8b48942fe4ec19d8a146c760478f8f1e01d491a8fd90f1e0c1c7b04fd98f1e01d47b38fef042645d40608145244e48647ec82fb0f263f927ecc2cb1ece3f643c98ef4a2f301a41a5872305513f667f887931fb21cbc0909179232148e639d8500a44f01d47f7821322d605e40b98027018245d43c78f6702d2486491382fb1fca143c7f05227a44e0c2a91bcef50a1e3bc2913c42903ca180435290810c4e3c3c2278459067e41d40895219a2d605e40b9850121ee1b7439d921906153f4e7ec851b1fa5486621481e50d4a16ec2b492269fdf1e3c03a9219246a3d9c7f782cb1ec20bec9195235818a08447b0521980ea140439d8f6b0f0e3dba8b9cf6b0a4a3da2090c06906960aa48b98120a20f15e4883478f80ea1e3c0629175041a48bc48e85b9244a1cc43a9870f0bf91e3e03a82cb0f1e48bc17f891d24653bce90c8ef323ba3f5a919cee11eca3d7c918c06b23b946568ca90faa45f48847b3522d8e26138a910c7931ed5486e90d8f6aa3d305cc8b5478f80ea48848f482130f1e0302915c74f0f8e48a63cf86f8a44f138c30052258cf219fc2db522389460fca3c7c91d1ece05a47b285051ec61f2c3138f750f1e3db2910cf6700ea0ff4185921fa1ee48767b5850f1ec9486e3c28f6ea3d30ff403a8f6723d2485e48e920f9ed214347b251e9861643dc7f751e381de00c28eed0fb0e5e0d2c8ca51db8d3e42028e6c4a5210144ae08f917305513fbe8958fef0a1e3fd28dbc4c5006215c42db91b18cf217fa8d5d0fb0e5e0d2c16a9195916e21bc154518985de0b547ec517b8e7a0b127f8c7931fe145e612783cb03c945ae0f181e7094a1a94840512b8a4a14347f850f78e86140248ec7350a0124660f991b6922f13148ee48d583e6235248ac51722f1244e16d912a8f4f099c3d3490f8a96476a486c07122d5240e038918891ff131490b48f58a26478a476c05f23d123ae03191948d9f01b436748e180e246c246fc4bf22f5237603891cc91b7099c87b423f845a08fa12ac22f04a909fe133827e850b099c142427d84ce09f2141c267050509061168240848708b4121423b845a08ea11ec22d0479134625e84d089af12f426b4259845e0962129c22f04a509461178250855b09a415642a584d20a92275c4bf09d50aa613482a8854f09a415344ed897e13b244fc51f241d215e44f8856909b227c426488d91da2232449c8ed11d5208e4498822916b238445a483391c220ca415c8e110551c2e481870a9183240c46048bb920622ea45cc913117121ee489887a90eb246443a4873923221ca45fc919117d223e48e888e90fb247443e48d991fe243a462c90d1189202648b8808904f245c41347ff922a1ffa385c8f50e1519de46f867691af236c33b488f91ae19da446c8dd0ced21d646c8676889b223c2264873911a113218cc875063120264398318802720240094807900e004a3ffc7ff0025469e03591aa879308741e4519780e2465a1fcc4c707f1457e28a91a6a26f09bc8af42818e060a0287dc071226d42a624f90a891a709bc46950dd8106437239fc73721f505ee11a817a864b09cc19242c584e20b12161c2710585091e1188246849b08c4126429f84de0a7a14ec26f05390a661378298853709bc14d42c184e20b02280c4c70a010ea613a83a8852f09bc14b425f8466097a132c23304c90976119825c89c7131427143ef81020fba317c73f0c5d43e604090f8a17b021485e50e3898a438a90cc06b00e23baa90bc58d09c5485622e845907e5480e0e08030a15f048c01843458a3e480a155c72304d2434c15543418682114c1a2464d8c7242bc32652138a3e1352908c0cd023d483e02284d4a41b04cc0b451278a82131c31183f88c4f1c4c3135091894642421abc17703cd0b1e17d807704e2449c39e835706b20b1a905c07705f6468a437c89310dd0b1e163920987be118a903c5690b2d45f60b8917ca40b0ed45b35203808a0444856d0ad09a9434e890874687df09c41f790d2a40319fc31d51ff8d4218d28fec27107ce1d0416151fb8ad216d28d1c271234547e61d5818489ab12f437e84d4a3d712fc8f551f7897a13528fac269055547ce0a380968593020413883ef059147c639084e8a16b09c485a51ef806e07f404c51ed827200c28f5c60d09d5460e1349182a16b0f9485a51e98e4646528f3c0d50d0947960a98096a3c71bec8b051a38e82468a8f0d1230131475e10b91d6a3bf44a40495171810645c22fac5f50d0916be2d786848c5f131c041862f0a01477602c85bd09c5440e34891028b7b15a434245b98b7219ec2de51db809e19a4062482d8e0a1e921f4c9151059085610a83e8a2d70f5c30a916b232d476610c91d7809603128eac0cb023d474e09980c691172474445844ca32b09a416b9194a31318348c4483d912620f28e8c70d0135473e4118893116e139e25f84e6a31312fc16d872f231247361e79196a3971d44060519180e246448cb51c984e2)) (q (ReplayFast.packedGroup 6 0x43b687684129fd73fac0c252498e520aa2923c09722520aa2922c08122f5490629a84e2a47f1d0c162523b80be469c88d8094a46f01dc062510b904a03b2109c213221548ce2bc8c9aa45f01a49075221807e0cb4886521f808a48761d88282a2eb155c026830522e9485e03683cf23e9483e06681491d813fd67fa88f88c8f191c061520b873a128c1fa5205833a41fa8ffc1c502f547ae16c834b18f947a6182804d00ee45ea8eec49f085947062f39150a37f179c8ff51b7808e1c248fb83b1235722ac4078282a3130cb48be51859112105a8bec709221a42c48fb517b8e6e1c448b9c8a9058a0a74848829a835706ac3ff510796662ac40d78adaa15f1c5c14d4ff79e761834405c80b11653fd686f82829fe301e42a180c29fdf1a941304feb906e217a7ecc04f0a9e030a647c3fd07ee0f3c6474fd3808e47da7b8c72305be0aa27b5c72f00e20d348ca4f63808a13427a1c74302660b127a0c35b0e7a434279fc173215e455279ec35b22f53cee03791ea9dc31e6431c87b311b2229a090c1211dc10cde066872b23750c9623183370eb60c92794c6b11e3721d44724efb80d6469c1a791b89df30e741df4ef1874a44f2777c3230df1086633c867f0b7504867b3812104323da42ab92209ddb19f434185b68c8f19b405f42199dde01ac7b384e51de201dc09085030c7a3bd477c8efb099a156439b82c511520d1c1e58eed0432482c87c8f73247e463c79e88b321b2191a776c1511ecd08660908ef11dde13947b38ef51df201dc31e8efb099a156439b88a9058a01ac13885031ec23cfc10c8f7307de3cec79480b903f23c6a10ccf610c7a3bb40f681f9043247a47944f3f80ee1cdc45483cb058a0d1c28186ab1eea3cf43e08f729e7b01ac395918f0c1622bc45888b3216e20c446c811f0f66000c36685c709a53c6e2dc81150efa267478d4f3b8b7204543be896d1e371d348df4efb9dea04847b1854f1ed53be617f8f6a9def13942dc432581a60c9277ac7931ecd3bce25084b69de33b847af8f6702a23bbc09085031de2153c7b1806b21f60d2c4588831023e000c45790b70c723dc2778c1210a063bbc91882d91ed53bbe090922f0a863d92776d18f0c164772775c84520e53b76229824a9db705d41fd4c5391ee2d9e88a90fa96b71c8427486fd230921be342875d0f0108667848f6103fe3da2090c12100ee086477d922e8f1f1bec3a342ad8082441a090cee11ebe2d9c10c878f02423ca487d88b710de1cbc0358b5b22d6314c1e582ac96b72ebc5ad81bb055b0d2c1564b6796ce48647b24c5398a6318c0d68d2898a706c40d78c529a7b21948fa4b679dc21e3c09092491e7e086469e911316cd34f69248121059648ca5add16b16b52d9e5b3925518472dac64e81af18452d9e5b58c9d0362322a486c4a504c90f7e1a582a8824308647b3812107be3bac03b90f71dde48dc02782ff01890f7e0908d3d1ece3bcc3e883df02423d9c10c8d3d0f1e3b7477992191dde17e476d8ef91dda0f140f883b505aa2d9a1efc78f02423b747b38d3d1de6486477785f91db605c477882cb060e3bb40f8890d07bd3bce91b8ef500f248e477b41218432048477980771df70bfc062804902d2031a779c12100ee487c7b344eda496047a090cef31a7a1f4409043f9809e1c3c27141219ec23bec1fc8d3d04321e3c7b28f5f1ece3ca4063814505aa1cbc03388dd10da494445a85f9024213b47b883c51e1206bc9024efb9ece1e3c1fc8ef3043234f40a88efb02d2494431387911ed93bee794830724a217e41e28f611e123dc40f891c09de73d9c1fc921c9d830d2c89543f99ece1e3c10c83f900f2247469e8f67249a086402780c102d2189c3e787d887f301e4280871b247224741fc8ef300ce0c2c06280c7009e01240a28fd31d8203341a5811f106221a415482ad23123fba779cf410f0a3d0a69ecf67241e01e448e917287bf1f1c77d421987be087410c9247242e1e3c9178f65078a3ca47848f711a7a0ed47b04d3d9a3218543e38f7287bf3b841ef9247242e1e3c69e80b71de61cdc7b387530f221c347b64ef38f1e485c9238d3d016e3bcc10b923a9de73d9478d8fe31fae0b547794f1b9eca3c6c3068c9d1ebe0b547b04f1b80d63cf48d58f3a87bf3fc43c79217248e01dc69e80b71fb24904905821704e201240f685b9244a1cf445483cb07be108c794817b236e3d949228f1b1fea3fdc8be8feaa4833d847948f651ed2183464e82ef1ed53fc67f88ee0a3bb22cc86c864a9fe3491c90b878f1ece34f405b91dd1fe13cfe79f8f3aa3bb3d7c79f91dd1fea0b6477951dd8c1a444c64e4f3f80d23cfc7a082d923b934f67b38115248248fc2e98d3ca4ab129412e5191879e464277bc7851ded491e03c9239123a491a927c2ff00ee030a91dd2250bfd3f6675d8f672476493c7b185791ece3f6484281691661494e36584d2a49f493c928cf650a0a3d8a927c079123a49367b1851b1ed5492e4188806a49301e491c9247a4363d9a921c42b07ed48ee90b92472476485c7b38fd92432490a91dd2172476491e10c821d1ece3f640b483c5162e3d8478483b51ee149163068c9d071234ca91dcf671fb248ec90b924382d21e3c920cb33247f3d947b4860d1e5148f63899206a47719a403c83f9009e1f540b4843f0185486603c891ca42f) (q (ReplayFast.packedGroup 6 0x38f2a07c757225950362ee816ca8171a042fd54098e26500aa03c235046618940f146f78e3e1d1a37ac235046e1bd437b54058e261514a01c58b09c54ffe03282e727fd500616d93ff840202628d9c235046e46ca9fec5d70ea54fee341867d0e621cd42da53f980360074386845f0d021d5c9158752a7ef11543e587dca7eb216c04953dda7ba0a029f9c1570af22bfa9f8c2f1275d4fbe20f88a8a7db01840f78092a7d7217441493e90b4e350a9f4c0cd029203b29f3cdcf0a1237529f2c0ad15fe055c6e853e3809e012c3408600a7c305642d38d74a7bf14a42d88e2aa7bb2184410929ca7b74f6c71385271c514f6e28885151c6d4f6626993d7a246025a9eac45f0d02468c3cf53d388c2116c6a08d5102ae43246a953d1809a371a8b7c3e522dd4f3e2d18e3aa79b08d411981ed03f607bc6f18db527970f940f053c98d264dea9e3c0591b3d4ec611b823327614f1639b82c4a7874f0c1a7834b1c014f0e341867d0d02362c1a690e6a78308dc11985db02854efe6fb834b1b1d4ef61bc893ea77308d411b93b8a77744a404b53b9853609bc3718030945712342574a29846a08dc5148a2b00614ede9d9854f276b4ed416682e31a954ed66f082d71a914ece9d982e505b237829d9cdeb059a37fa9d8c15f02854ebe390911ea75b11543f053ab8f0e35ea509c235046e284c5088030a753026495980651ac6168c6b953a788fe1f72405c60b1016463a93fc743010a49fa9d2c0e904814e8e157842706214e860ce843304494e7e38985faa73b1a8c3de81dd0c694e6e24483d9095e220444c539984e609c41ae53978d124b729cad0ab00a24d4a9c9c1d503b600c29c8c691045a1a2443a538f898a13242c9538d894a1a8c0ee8260a71712940e4825ca7131a8c0e5825ea70f1a8c0e58260a70b12940ec825ca7071a249b888cd0d614e063449371119a1aca9bfc84f0d694df633f867b0c694dee12a9379909e1ac29bbc91b20f6126c9a482550eea045c2df52018d4248042df53758bce1a84277865122ce18cc9b9c7ab035245a29b8c47101be09029b7c7f726d14db609684fb0b714dae06d811702d14da624287dca6cf10fc1b25365832a0f12982c453089e0ac4982436585620c221b0c36508b20d829b1c6a1038a197c31a534588fa4d129b0c2af07ed4d7e0d4811704b14d76157935ba42a0d7a9acc1cf044d4d5e49087e6a6ab04048555353890a41d29a8c5ef02f54d3e3fc84b4a69b11e43ef534b8ef64d2624d86990fd14d1e2b880d8a68b06541265343893e10ba8c3c6e9230d4d061f280812199435e08b90d6a67f1c5414c533d8bb605a299dc7150fc14ce608090b2a66f11e499ac7f925994cce24287dea6631fdc362532f890a0922996c4fd0b714cae0d4861aa63715c498d53298576455a993c48f0fcd4c96099835ca647232c30d53218ff24bc298ec0fb26394c7e3bd87e8a63b03c4018531b824e036298cc28706114c5e3d581a907ed4c5615a83f09107220c1ed531389064c463fb87dca61f0f6c8a1d1430fcd4c3633592e78fee4b9a985c19d0bfd4c264408852a60f17ac0bd530582560d72981c43d09614c0638a829ca5ff1fe406452fd850e0f0297dc47525994be62f38632a5ef03fc85552f589f21be2979c0ff04994bc621e80c8a5df1a6c32c86c4822b196408a52ed833a0f0a975c07d00614ba633592e78d3a1b12363c69d0bbe1b1a972c10306851ff621880c8896f1ff425b52cf8f620e4c9674425884a12d2971c4792599476e25391daa5c3126c3f392dfa0f2095296ec181047d4b6e22e833ea5b3179c2fd52d78cea160296ac1a320e94b4e46587eaa5a3223449252cfa28e1faa966c49f096d4b2e3d887e6a593198436251db825e476a21cc43901914b1e09783629197232c49252c58bf611ce02c922c8833127420c8472852f015c14b52c383521eac1fa52c1855e0d7295fc71105314826251920906cd446e03185150e5e026488d84eaa57b1c2491052bb841a455295cc711009a0a6a95bc2e124414ad690c854303a2031290cc543243123ce38788f2a1db49441d990eca567017c0a68092a56307ec90f885b00014abe0239251216218e248bc70f122d420e03d9082a55b056400052ab8e5e0aa2954d22102a64492953c6cb05514a96410800082eb05d41d452a380fa3d02950c03902a6449493a529f84024a760a98000a5371cc494cc7110ea54a5e01d820123c3478431c4f3d80fa3cf294ac7230e8d4a4e06682a525230474947c1b310054a3601b852123ed4a2e1d8827ca5130b8c38383b901264a1e42d8282a4bf015c92f4fd38e123f4a942c2f905394a0e0b58016882f12b420b5281903e2224209527f8e2e016c8b9527d81020f94454527b9042024a93cc8c90c2d49de0a6911ea4eb1bfc910527390e6225c2575271806a447a8f9c03500be47ca937c2f5216949b62ce861f8c42187c3424feb9fd60a0a8c6c821231949ae29988fea4d31c248fb52678e12134c8868573064e453a932c70f0a8e23fa931c05b22f523fe02a88fe91af160446088d6a4c31c1c910517b85f245ea2d7c70f248116ae2d585aea3071ca48c1525f86061c4492ec3bd0539496e39488eaa4a30ecc92852598ae6495e38484d2a4a31c1c1414fe58e123f92926c727006a055488f475f8ad61d7a925c39d07e9) (ReplayFast.packedGroup 6 0x1d523d3d25f0c011d561538d4b069a09bc22a86810fba1d5402b86008eab08d411b803114260e0c3fc8a3e871f115422f92bf2772015c1e142a788aa117c39b82f9257e4ee445480570533107c1e142679ab21c3422a8d49053215cc3b9875504ce0a9c17093ea854f352495b832d00820e3c6a6839b054e356c1d987a687371e246b0438f8cfa1a0417e91a324fa1f446ae8d450c6a35543078c74854f356c3cc87c11ab9099e6a48709065a099c25e8d5908c208ac118845b0466352c1af93b5069a1ca495e8c2918d62f6c42c885d0612038406e878910ca23c443c83fd071e21c4153839b091a11ac93952b79a921c6c39b87351a964ed46a8834d00e24af444e82a885331c2422a8299256e4fae6a692758f9a1f7214cc709065a010442e8861105243849f484d31a86168c6a893f70a0e35520d5d3ad0eae06ac94f92750e1a026c2b9942105324ff416594131a8235246a7832d257a00fc9f55413a75a168494f9413285b4fdca15d42b0a2a142c70d542b9c2e14847145429807200d46b55413a75a1c3404d85d728254ff639893fca8274eb43ab870d01365084138873108aa117c34087dd0f821e7c37c85a70bb6504c4ad42998e620be414c54218e623b0a9eac2e3257949d60048dd4a45716c46cb429984de115422f93b90532007402b86f907864f5476141ab801206ac6ea511d80ca44748af43378c0a0f9a0d5cd4700124eb43ab845508c20cf438a81ab245638d42d093ad0eae1cc43c08ec30b4e0d1c39f94130aa235dc7148e471b2a019419b522b8d0218f411b823508aa118419e890b0bf53b0e230845b0f02169c1ae4e3588aa38c63e087dc835708dc11a890b04de115422d845f0d02140c2d089411aa2353c6ab85070e621d4c39f8d5506061f2c3e3922b1a9635341f984b31ac206ac6ae49418a0609bc22a845b08be1a044a0850b0a4238ac71487310ea61cfc18187cb0f8e48ac6fc8e0b07e612cc71a81ab1c612506281826f08aa116c22f86811c2e387428a87310ea61cfc70d83030f961f1c9158df71c120fcc2598e251c4606ae1e884ad14d100269d68461046a115411b800923ee06ac311890b067a4a7a311c5a10c46148c28b8f3a8c4735442848d4e83574eb48fb87570012140c230823508aa117c3408237280e1314389890b067a06ac6a08d491aa60cb4287852502ae35446aa873b0b6248e40b38623127e48a20d5c45508c208dc11a8009280e242c19e91f70a0608cc29582f10a52145ca0e8e371aea3b0c7b38e2704ce0cb493a85b12472216443081671b261894410894115a2033402f8dbd03564acaa03d4070a4614a470c54079aa6146c6a753e182da050a8fbc7871bb13d063c38e1e8013351c17894211e824f8401a815323ee00249d79418801347dc6a3800928423d049f08237046a09bc263803100ae054c178846108b6168c86494071032219441c94250a721e1c6cc805f11da38043a190f721ba1814a13cd991b5e370c476817103de38040de83cb21a150963c38e44a847017c0308d9521ba3612a03c035253a47cc04b81ed1b2a0184a038d84a8331e1c71651f79a8e50847a093e1006a08dc11a890b05e2506479d86fd0b4e16846c891f323ee206aa0ccd4728423d049f0815328314f8611b8235121635c43c393e11af54fc688e83e6a7c300ec9f04f41a842351c3c38f411ad635ec01c93e18b4235cc9f093f0a53f1c4c94f53e1a7c2504a7a0c7872842351c178803502a63d042d08dd8a8431e4c6e8541fa80e36e27a0d3af05e21d14341867d0d02489c950878700c6017c0308e2d1bf236446dd8f3d1e820f94189541d82b2054c6ba541b82a635a2a0cc03527e1504e0a681531ac55046341867d0b693bee06681491df54ea62d88166a37701ac8dd411185ca49d2004c235046e04440048d411a9e242c6a482e524ea1e1c86f8d5911f208dc11a890b1a920b9437f9161282500260048dcc9e77168470b400985e24eb4230823508aa08c411b890b067a00246b586ff00724ea447c88fd21be20841418f3b075607b40fb81fd1ace35949e5c05922c54ea611b8235121635ac37f878722c21e4c6bd8d730b4235d2004c713001208dc11a890b0e261e1c3c98ded1ece4a7e2c5809aa1cb00d411a8233253a025c0f6820103ee018c6f18db52796378237bd0e50ded3cee9d484d48013054c01a82f1065a49d4950878710ba218400480651052208407685730f261dcca0d87571c591356000929d02b235d21f3c06509d5044679d82f107ce206c41090b711fa504408843e79e760bc494f86fd09aa42dc47c878702221bdc8b087930e465064a0d8d731c5a38c46fc91f307ce4a8c6c8541ba83635d471d91f30b62364aa0dc5a10b4635ec8f98d98a833384c70585a11c19135601d84d49e774a7c6a08d4d0082506416582d91a963cec31c8d5a9e77468c6ae871f114244543c387931ab2354c39e927d1a8a3cec2d08d50a833506438f87231aba352c8d182f51a9249d443090e12821506602086fd0e8e23e48fbd0b723ed4a7e37e82ef253e1d1c47c88fd216e2084a0a8d41282f01048fb529f85de1c74390941710364a7ca0a94139aa21e4ca095417a16e5042a0ac03b0402000494e8159275235d294fcd59253e35eaa08c7210e3a1e4ca088d591aa2504e2d08d52a82346647178e510b42)))) (q (q (ReplayFast.packedGroup 6 0x43dc2dd93e1283a23cc6a18d7d077e08ac317822504ae0ca45cac32d1ece1e2c6f6422ba20a447422a845f077e43dc33e86810c6a06a411590bd0796074412b8329065a37a48728d9f1bc6207c9e6888917120da420a432984622f8c65c8b7b030236ac1008da284af115422f83bf1ad635946b781fb07622e52115c233022e08ac1188133055e2b6c5638afd162e2c84237839309361a641948256a23b48fc868c13315d935f633e868105fa42d43e486349a8708dc11a84c704e200c402c853512161f4411981170e8608ac22a823108be0efc69e90d102662b6c5638afd162e2c84237839309361a6412a832990a221cc194832b1ad523ce0d5872d08aa118411b823512160cf49f0941d098e09c40188059006623cc6ba8d6b1aca149c6bb91711ace01840f792891af923ce33e86830a6a16ec87b8237046a131c138803100b2242c019845508be23cc7b38da9065a447471b81fd1a8643e41df8e0d07622bdc5ba813303a242f26a1d11d1c6e07f46de80611a8544768b88dbd00c207bc6a1d2891c7923ce29a90f7046e08d4263827100620164485845508be149c47990bd247e0bf41df8d3d1bd236ac707832d03f60ec45ba81d1044934f622d845f21ea45c41fa48f38a6a43dc11b8235121604cc3c58ded28363914196865f154d23c63f18d5c8e5b06ac3968d531a7a350c281872d1a8206ac6a9815711e21cd4263911d11e644426a1c1ab11e21cd42638683046a1a0411b94311a8609bc48580310b2a015c88e853f0bf9350e9d688f128621d5c3968d410356354c0ab870d0d06118422a833d1a8650ce2ca8772a8631cb4a17c1ab27c3354c69ec78b1ab11e9e386845f0d021d5c37c87c90f3d1cb647882350d0208dc39682d705da4ed46fa890b0f4d1cb60d5941d0e5a35b40318d3d27c21d546b880972827206c85b86391af94f8669e872d1ada018c0d5941d046a08dc48588f3285235ec728c0972252460a69ec72d1ada06ac6ba941d11e208d411b851d0a4e35c46bb890b11e617e48b894291af635946b381ef23bd1cb60d5941d11e21cd42638235046e00d4728941312161cb46fd8de10a4e37f42fc91711b4236dc03081ef2512380a396c1ab283a394426388f10e6a504c479803500c64f8471d85271c8a506c87a91710126394c6e188190e5a0f5c69e48f388aa118411b823512160cf447887350356116c2d888f302ce0d74184843b256d506e72285f922e236bc0f78dc2a7c3118411b81ab0d0619f422d82330eea4f82a09c50303561a0c230867d08b608dc1198595223a4f861af93e10b754ff63c58e18a78337ec28e8df6a3bf018c8ef9182a75338ec28e8e1ea23b4eb43868461046a115411b87570ee61d4c19e828904de00c2728c1ab283a23c439a93ad0e1a131c341846108aa117c340911d0b2a39443ab8773067a09bc37c91899c621e7a728c0352312018c04b881b103242dc43291831c3e18e4728522ba1623f9288ec1ab283a23c4230823508aa08dc485833d1a8644740319188a3531f8c703511da23a46266fd878b1c01447601a80971032219411b82351216460c6f692a90e0e39426a1c5350e6a16c44798167061210ec84648f183560024230823508aa08dc6bc8d571c7237fc0a982d70f1639344788e1d12160cf46f5830d065a4ea457148f18f16393403182d702a600d42bc851d012e206c40c90b710ca134c36588eb245521e60b18ae4873700d41719188843708d41188057077a086c0d3438f85da3842133d16f1b8106ae0048dd503564eb4230823508aa116c11b870d04ce0cf4137890b071e35046ac8d4f223a21e46a891a905120be40188d4b06be0d341cd88f10a0e1f2c6aa48f19df6291c4788d42a35335643938237046a242c6a7804108c2116c3a985030aa23bec6aa8d4311e20d7c45483cb235235743e0839aa3531d4c281860b1dc2356a88ecd59046e08d448591b300ae44743e5839aa23b1a042fe438f871e06ac341867d223a1cd42df511d871e11840d5845504ce0cf49d6870d10f250c26edcd6d1c0237e477d8d8a90f309bc11a8237098e14ec01882890ea50e3e11b823508aa1184133833d1216168ca16838e8eab00d401d8d70871f08dc11a845508c2099c19e890b035637341c788af216e46646ed438f9bb2168c6e787272351099e9d6875504ce506c0d593ad0eaa099c1c785d70e1a118422d93c106be0d8c39b873f0b461d4ca1482cb05fa4ff443c9413223a371c6b48ddf065a12b466554139b9a142c6e7508da11a2ca243cc7cb0f8221e29fec45508b612c29e0c1ab071e504ca1793c108aa116c9fe845508b62bd41bf914115c950c6341867d0b7d50be1c793c102c5504e1c793c102c64ade95b837706da2bea95bd2b715e94ff69e18737058a0bf4258438f88aa1f743e6838ea56f0e0c584438fa75a1d5413392b705960e3c88253eb995a0e0c67952b7a75a1d5434092b70aa217ea95bc455275a1d5411b82350e1a1dcc37886f300621f74019826727ee1f043fc87f710f2058c2f152738e4e447a88ed1051ade382c7048de300ca1c24954510585c60bb46f148f1846e08cc2ee814290f3168ca158879211a332c1c28b2890f305146ee8dcf223a374a3aac6810b16151c23993f70bfd099e0d58d4104ce4eb2153d10501d9099e6a78d5908c2116c13382a706be) (ReplayFast.packedGroup 6 0x16d42db875723a20cf44858941118a23c42bc8e171bee28a616b91a091e335cc6b6872f11e123ce11a82372852242c3aa48f180ca447c27482d705c60bb445b8d6d1ad635bc411925f21f202546b281ef1acd175610a8573001206ac1158267275a1a0c230823508aa19f411b8d410af2353c485833d1aad085600481ab0456099c34182350cfa08dc10a8d411aa217546a4890b1a9e010428294110b6e356c38284d31142445487d8d4b118b0be479e45d5845606ac341867d0b6a11542308277067a4eb400481ab0456099c38686830eae1cc48e891111c2219cc268c4550ea649d41844215801206ac1158267042a0f9e9fb93da842b06aca0e80090456099c11a8237042a35cc26882d705c60bb46b68d6b07ce35ba268c065046a08dc2688d6b12161d546b88097103642dc8d284d289a301949d6870d0072025c40d8819216e445492b8d710f1635ec3ab8e1121f635b210ac009035608ac13393ad0d06118422a8035042a09dc17184d5067a13442ca8e1723a2493470f44d191e2085422a846104ee0cf42688a2909ba334a268c4c508aa118413b833d0356507411a823709c200c40b6893e842b23c401a81ab283a00241158267275a1a0c230823508aa19f43408237042a0cf4913806509a20b2c17693b5220a378c13890f9234622dc6da863b1be2208c30a8095145a335c9e68031278e4442268c065006a5074386924d012e37b440c875723a24454712421591e200d40d5941d001208ac1338683046a08dc4858595042a385c26882cb05f237e40318097103642dc47944d1846e08d4485826f046213446398c9b17aa28142ad803100ae0a446d38c870302199c5b644d1846e08d448582d705da37e46a18e0a842b06ac01a941d001208ac1338065042a22dc411809705960b5c17687950d0619f42da85b71e7a37d43e68e06842b01940d58237046a242c4788035283a00241158267042a0bb404b881b216e134417c88c489a31a0c0d5859504562bbc0b386830cfa43ec27486cb0b6a134c79e8df6842b019411b8235121600d468b84d1042a1754462d0fb09d2494c6fb45d5846e08d41f3c90b1a85085692f80651156208c04b809505ae17540f68235046636840f781fd1b6e37f410a81e31c0a181439583e68bab01944558823012a22944628d17234617526a1c73f0fa2156a2eac5d509d2139c3ca86410e56395c3e78e4689a3019401a8d5505ae37d426888a510524fa46c68f3d1a85134611b8235121613447044d55846e08d44858e091aaa025a68bc2f9060643ec6fa48f183564eb4004822b04ce0cb44788819222a345c6ac8de38d0619f434092271bc6019471182fd21f2468c6da88df1be1345e4788819222a206c1968327006a06ac9d680090456099c38682ed1a2e49346ac8ded0eae4744712d1111c22388e87d8de09c23131422a845f0d0246248964d59864e1a0c11a867d046e242c2ca8d57a3a216d268bd0b7065a08d411b8de71216385c479c4d30e0a38ba478c32d064e06aca0e80090456099c478806500c601846fc8de71b760be49dc90f900ae382c6d382ed03f60002478c035035650741bf80968abb37b4709925f1b5d099e3418235046e08cc6bc8d571c7238ac01a941d0a22019447988f1065a37ac137890b0b2a157470e8a8b0062015c6d68d171036025c04a82d705da07b40f78dff04ce384268bd0b709a123c66bc8d571c7238aca0e88f300ca144401a8683046a08c411b88f11bd609bc48585950aba38746088cd3151600c402b82911b5a345c0c080951aab448c26848f180ca144401a88f091e701942888035046a08dc2bc8e1d121637ac478c2e30e5b4694954422b801208ac6ea44d58a3a48ac9ea422b846e08d4263872d04e200c40d593ad08c2115422f86810e1a08ac3ab912d07360be419e87732222136c87b87b50f3d0e6e38684c70eae44b422f868123921edc3cf432984e21e9a115c72d09ca06ac34184610cfa116c340822b0b2a0ca417e90b5247e47243e891a306c618d47a188f1283a0e6c71b8dbd1c7e183c0fb842b15690e6e479867d0d0218d426a839b0f16394a1cdcd550af20e6a6aacb370c1e1e2c6e148f18cfa1a0431a86830b2a35046a98d4f1a8a4f4c6aa8d5d0af2183c59b4329845606ac19488f10f96368c6aa8d530a32353a478c22b065206ac7118d531ab2353c6b085191aaa43d44784e23a752368c87a8e230a3a39043f18e3e9c4738943f18e229b47368c70d851d1c6d368e29085271c31350e3c58e1287371e2c6bd4329a85e0ca429f822b046e08d4263872d04e200c4019839b1ade35c46bb82ed282650521cdd42f065214fc1158237046a131c3968271006200cc0d5839b1c32383471b82ed282a206c85b86391c790e6ea1783290a7e08ac11b8235098e1cb41388031073623ce3c58e1e87370e6c26ac78b1c890e6e2bc80330f16384c1769415103642dc7f28f631bda015c6d7432983564f840d5867d0d0616ec396941d06520be488e82ed1b950ca60d5872d21ee08ac2308455067a441419491711ad21354479839b172b38241008e1a91e7378c1008de889ab135440d90df1b9a4f546e34329a83a19f434185bb06522e546b4432988b6117c57e8133217a095e3de83f4845708dc11a84c70e5a09c401881ab0d06118422a867d08be242c29a8059067a)) (q (ReplayFast.packedGroup 6 0x95c1cd8df70b4e483c6c74a05898e37fc715872f00e228142d3920f1b2d2816263868308c219f422d82569277131c230845b12760d7c9d893c3148e1424a0c493b898e118422d85a706ba24ec2848df91b221c8c9174a0180d23b0249dc45508b6291c1bb84b114f1242e9d6846108aa09bc379822a87371c4c02785492805099e13380af0012118422a845b073609bc138833d276627cc485832d12764ec42d3835e927709c46b6845b2732358c1a589f6921708c44d2826f1ad603a406f8a030bb624ea1cdca0108aa1184004890b009a0cf4019839b04ce02bc9e88d691b9a0cb4088886121c2484c6e9855318e24f9c2d091f694030024485804d07360b946e3490b8736002411a82370062280417782e505b2242c05f86e31409242e1cd8237046a00c450082d905de1b8c8d980af00124eb42308455140e242c19e829d1b964fbc6e44a0785b20b9417780c5140b46cc6e38dc91b960a7420e88a89403131c13380af001225dc50089d5a7ce37324bbc6810aa617ea485c6f10dc617843b948c58a0e390a1cdcdd504cf02bc00493ad0d06118433e845b0e1a15543a987310e6e1cd412bc35f276216fa057c009275a02bc12b890b04ce38e417f839a84cf00240578271145a242c70c8d7504ae1cf49d68235046e1d145028f3d1152364c0a482670e2a013414e8031098e389c28488c505de107c70648c5898e08d411989d5127a280405c855912ee19440f18a07035e36f2133c90b015e28140048271145a118422a8681067a23147b382e504ce012c3004a05801202bc1388a2d121635d49d682570eae1a0c2ca8461046a115411b82fb05ee0cf44628a0500621b8c3b94a059ece383422a823108be012c0568da9077e4f941d88bdd01c22bda485c683001202bc1388a2d0b2a118411a84550462117c11b8d6902ae242c16582ff05f60bdc19e8de3098e00c402580ad016a02c41df8a051c22146c2568da5157a2a9c0c08af69c2338746f5832d27e5378e3c98e1d1bd638ac2bc8041065a1c2488685051b4342c42694d418a1e146c70b490b815e002413882571e7a08d411b8eed098e4f8c018439b9e7a1a0c33e839b0b6d23c601884c70b6d095e12b88f1275635e2478c009015e09c4516825711e20bdc485845508c20cf434185950cfa16d40ab82f704e228b411a8231046e131c01880ad016a28146f193f30a363502478c25711e2242e71d87871c7123c600480af04e21a0c11a867d046e23c40268da091e30024057825711e21a0c1388a2d0b2a118422a845b067a504491f83631216378c09993f29bc74ff470f4da1806235c626385b491e30c9c6ac88f11189356602693b89aaf35e46a0c32d1bd523c6485832d2435095e3418009015e118433e845b05fe1cdc16288a906c6095c2da48c59aea0cb47b344ad91e235c212bc45b08be48642a191d30856074412b43c79bbe12b46e542ad9b8e0b846e540af80124eb4230845508b608dc11988c5067a02bc6a082ad06be50440a183c705964ecc38693fb1427150c3a943c7828a0f1c4a0c9411ad10f1e68b8a12855b02bc1e382ac9aab1a0c33e86811ae60cb49134d41815e0f1c15688f39b920d346ec42ad8b62373a057c461118a374400493ad08b60d7447980af278635046a18d4b022221848708d55055a4efa6aac04f2366456a6a5cd97069637fa6a1cde1069636226a0c75713eb1cc43c040af88b611841ae86830cfa02bc37686f30f0216ea396cde1276645e46f540af9ba223cc0ab845b08c20d741e38455118a0cf400493ad0d0608d411b8a2d0b2a02bc396803113ea4ecc68b832d1bca146c6f54d1795ea02b463549f58d0619f44fa4a2d846a08dc262804f006102be6e888f302ae116c230835d078e1154462833d00124eb43418235046219f411b85950e5a00c405793b313eb47442dd40af815e28140568c7c91e711841e38455118a0cf46e88009275a1a0c11a867d046e35cc26385bb11e600c4027859523a2242e3c98d7891e7374422d846106ba35b46b18151069605a44a343c791e6139422a8461118a0cf46e880090d0635a40ab941112160f1c2ca89f50a1e141470e49f5a766055c11889f5015e281405692331b9928165988ac701d22bf2057c0b5015e2aec57780e915c527d69d98157046a08dc4fa8030878f4ecc0ab8235046e013c01883c713eb27d46e3832d04ce02ec49f49f5944a25061968dc6878f115422f850f0a1a37ac72185f9065a393c6d683c70772285a485d3ad08aa1184462833d1ba2002411a823108be1a0411b870d27f64744888804f0a9e00c49fb8753060e17fc1e087dd034e1fe43fb80b7211a17344b448f388aa1184462833d275a1a0c26286e30de250ca478c32d1bc923166e88237046a242c341859504de002402680310e5a35a411b823504de0134018890b1b9a055c34085790a0a258c54580bb140a372416c82d51baa372c2ab925f0bf91cb62638dce8bab09bc026803087cf118422d82370466050c2d8835e84cf08d411b89f313ea00c2115c33d0ee50856272941083574fd49454009835608546a9822b1c4e0194479941d1aea002413386830cfa16d42db83e7145237ec79e88c505961cb47b343e7835608ac10a8d5300120f9c1334215a75a00240d5822b04ce1c343418461046a115433e8237042a15cc2ea941d11e6) (q (ReplayFast.packedGroup 6 0x1fc3c988799b2636f46ba8dfb085a00d4066834b1c7910b68f98d68871f1d5c39d8780855b162c8714257801201fc04280ad011202bc12b8d4b27860ab403f84f30b42059c57642ada78614a42d082679bf60d2c6c9425788b6002403f8461010a0d74056808910f102be6eb82cb015e0ab42168267018e002404282cb015e0ab413380c7001210b403e825684cf0bc41718dea84af0ab4341867d0b7e1d5c05782cb08be1a04216873d04ae49f417882e31c56365c6e08deb097e01940a68715018e00246bc8025002a00d4066912d053a0a6c1de83271b5a1e7c0f7817123fa0d1c08f882f1062209c40188b1103a4fa436a8e11012a15cc70e850321c5095e178838e815f1154718826711be0b2c0638009002a1c3414e80af1a8e242c17682d71c2a381412b8737083e3512133c0af0596237c0638d470012020413382570012020c341867d00f616fa485ca2d015e351c39b82670e62242c3e6893a945b237c16580c700120054386829d015e351c51687cd04ae107c6a2890b12771f8c49d4d4588c2116c03e8363058528b6165870d11be031c0048025015e351c137846108b6117c34083f504ce01f416183630eae48a2133c2d704cd031e02980c691bf02bc9da8737145a35241708d4d21f202bc1708d4d1a8a1f246ad8d5d015e0b2c1708d4d0f9a358476288df0f2a354a46fc5030a76151c6a88d4f00de237c023918a945b02bc9da873705961a0c33e868105c6441487c8db500c21f343e887c91bd237c40fb8ec50a0628b429d880b244d28b66f987951ecd25de2628de90a5609c434182350cfa1a0411b80591b4200c491380810e4236d40fb8ff691ab203441642ad815e351a10bc1d10445084610680be818f1c5419d829a815f031c6e48077015e0b2c0048d590559031e05782d51b9502be165867d0d0202bc0f6821d0422031c4bb8271234628b431a8f63042e43dc28f8db31b9e374c6ee806f1015085e1388211043a085c11a82370a0602cc8d980311152131c1e58db31b9e36740378dd30c1a23527f5c58f227d3d8e39b842b11513d0e0ad800889631dc408540c780e601dc03c84b10cfa1a0c0634d5986763562063c2570b7d02be9f180c71e8602ba760c0731dd902be7b18ec1018e0b2c06280bf015e056c7f593b30aae502a7f5c683046a19f411b827111e13d8e76080c705963d0c0628a2d04e24eda7a1c6830cfa4422760c0c705961a0c33e871505360cec7604ec38d0619f4760d1090011031e0638161001201dc4bbc45524ea12c2063c39b059625dc0634e57a24647ba729c70707723faa723c03523e6033471ec11d1031389616b834b03ea0f3c95991290549388e2308455046208dc086801700a60cfa708c50b09d137d611882370216176c0894de382c201240614da1846a08dc1388085006135ae38480471a2f44948864a5b8d0608c411b8017021601542c94a2785a2025a2eac235046e1752134c3510e5244aa08ec26907d2219415482a5023a1b4c0d987fe940f0d2c5864a058d3209524acc51127bd250671d91831bf524ee16b8e0692170b5c7004903a0fa12ba462c5230a56386a3b5c085247d1bd632181af1b7d12c66ea82d91b9110b616b82f11bfd0aae341867d0b75099e1768df484af008c01287310f4d08ae28a8902816b07dc306911a815b00246b4814902a6361c0398d46801302d400480af015a15546b482570292169c6c340b5a75a0024057839b04ce02b405d80b508c208d422a8237045600c4137833d128224fa115c0af001202b429e93ad0736099c05e80bb0aaa140c165846108aa08c449689331ad237346ea8dcf0dfa08ac19e88c501d2250a115c2cb08aa116c17b83011b9212c46e5807112ae101c15540ada75a0024057839b04ce118422a845b015a08ac19e828b05120a1c3b5826f060a0c048d986f50df2131c21684b113aa08d411b895914b629e46e580b7081a2652216d3ad001202bc1cd826708aa1184115833d051246cc145826f0dea02b43b586f9098e0c04182845b096227541c68a7884574eb400480af0736099c11a845b046e08ac1378715009a0bdc182829f0062131c485842d13aa29e41c08a269217131c1cd8235046e242c4ea89589217118422d815f1b0e0d7421689d51b920d2c9f5422ba75a0024057839b1b9a002405793ad0736099c16580ad1ad2242c2b9846108b601046e3832d257a217441493e90455242e2b988c59b8e373436fc0470e12368495e422b9b0e4ec42d385a306be0bfc9f340ad815e4eb422a8461001208ac026833d015a026c1cd82670596116c6b48dd90dbe0d7c17f82568dbf01346e3832d2762361c0a4834f1a2d095e8fb8dd4815b4eb438686df0dba115423080090456013419e80af0736099c05685e30fba1fec6b480ad00960134165846108b6095c8648a0512163b0a28fc93b118a142428f8e28940b012c02682cb08c2116c1af890b85f6242a49dce171c3a144c70d48c5918a38aa485cdd51b8e373c6ce8dcd1b9614248db4257a7624adc0a48d86845708d411b822b0dc61b94018422ba75a0024057839b04ce118411a8455046e242c01886f104ae0c141154257846e08d448580310de24eb43b98d69046e08d44858031098e4eb400480af0736099c165868308c2115433e845b067a0bdc1808a051276385c6fb872100e2) (ReplayFast.packedGroup 6 0x386a311c0150012014c02a8de500a236940438503123a00cc057846108b6188c6d18d7d0b4643247048d8f217a0ec495983cb2501188e8b88db900c210b69448e20810f02246eb8087085a140c3138dd50a46501c3118f40895b07b40f7941e885b375404380891bae08c411b842d098e1e4c3a18033007600e401b8da111c212b408988c512151d0e3c9842d010e1d0c45688ed098e13946d080551e763862456c087085a1d0c26388ad1b4201547a04d518b46363a462c71324d51d0e3a18793085a2314476c5a11bf6018c05785a10b62364c0a693bb11d923163a188ad8f2610b40578d51278622b402f88c51a9b053404b48c5903221947b888c48e871e4c21687431a9a05344564d4d8b6216846a4c14d1b2525de8be8d88913f05346c14743810e10b42638da100a21e4c3a18da90f0e16846d74743815e10b42638da1010e014c3c980891bae08c46a6881b103242dc86f88651072352444f87430b6216847b388db064e4a0a3a1c4c71b42014c028808908c2116c6a883630ed642f418983e50e8625dc0428787284a38eca1385390c0a43da6a8c117115935363a180970002017c0fe89770b6222b63c388ac92ef017ca118d92915b1a0c33e8681279e439a407c6391bdd1cb60318dc8895b37946d28715018e0cec14f83bd062110b604380891bae22b44078033007600e401b842d095a170439689598b223732396c231046e044c19d8de51b3e189c2fc8560895b02bc6eb8231046e2384256811306763d9c6f28d9f280a37a44bb8def0e5a448447a480f815e375c11882371a9a1e4c4ac8145021a3fac0858d49064e0cec455880f1ecd25663c98d4d12b235426a4c5731a9223826a8c0af1bae08c411b8e270b1e3fac0ae81131b220c9c19d805f1bce025c42d88da9a9b375c00a8d531a9a15cc07e8d51216e35243c988e09aa7014c00a80af064e03ec6a890df11b6371a6a8cd4f115e47c46e74d4f846e08cc032806300be37e46c8835b02853536029805100aa02bc1188233002e05146a6881b012e0004032806300c207b470b8da71bce37e46dd86fd256245bc7054d4d815e437c6a68da51bca1bfc14183b91c41353685b89590c7238ba407c80f11b522b604388ad028a02bc6eb823102b2506403287210f0e38ec2c78feb002e00cc02983271bda236c88b84e8915b021c456941912b302bc9d7493b864e044a256c8e1046208dc256810d02260574485c33b1ecd23862c785911c3122b66eb8033007600e43c388ac885b1a0c118867d0d0208dc913842d1c2d22b611882371c3e10b46f644ad846208dc6c78d89085b164410dc33b0225021e004808700fa22b446280af0012021c03e88ad1bae086c21684ad11c200d49d548e18012017405680af012e20644328f71069a02bc39180ad223e38b2256c00900ba02b46bc8dff1c9a00d4728442d80120054485842d095a38aa216c517085922b604385a70012021c03e821b015a24ec4568e2b1af237fc01a8a28915b02bc10d8087127622b46eb800900f601f405689590e42447c01a88e10e72456a4acc21b0f26389a456c00900fa01741a389591c5637e44568f7092b3002402e80ad12b235e46ff80350e5e491a4acc00900ba02b43c98958915b002402e80ad10da2084456809692b335d46fd803527763dc249dc9591c72145c71348e19af2359c6b68d7f0a2e2382456c0351ad1021e10d800900ba009405680af1bae24ec38a80871c5636446b980cd085a47cc40c886507d245e46fc811f068e0d3c7168757230e44b2216c5291c4e140c29182ad1c2d021e004805d015a02bc04385170e4249c43908517015e358c456842c9a931bf426940878012017400a80ad015e375c6bc8d97006a12b404b881910ca021c6e080811bfe28b639788ea810f375c6cb8d79001200542568efb1c9a02b410d80890352021c39e8a2d1a8b0d1c8ad4a2d9bae0054256805d015e00d404b881907d2484249dc21b0012017405680af1bae50a448580971036437c49d8e2b1aaa236c6f3493b815a02bca148dd70436242c9d7800900ba02bca148dd70436242c6f58d7925521c1c727490ba25e002400a890b0a2e12b625685111c71242e71585290a46389c70b929f283112b628b85150a16390ca028e1c84af36248d38dec843702b40048089015e118422d808500fe0d7410d912f061a095c0b38ae506da2b8a12bc0890012021410d830d08b601fc230835d00ba00540578dd70b42237c12b8dff1bc235b42568df691bf14cca0442578012017412b8e4d1bda35ec70f84ad8a464a8212bd429225e002402e80ad230621b4410809712760d4463584ad0a46355a10dc00900fe0214041805d015a022412b831111be1684057821b121636643c38d96921710b440c8865118a23b492d8e4c918b37fc3c38e00843702bc6eb8503055a1d5449d890b0a4623146fb8db9043623b46d2886d10424fb2485c93b0eaa35e46e08dff1a9638740668521121524ee6cb85231b1d237e0448009010a095c188807f0106017405688df1276365c2948d9292770224057893b0a52501c2958dbd1aea37ec71b8035019a0d2c2fc811d1b5220649f6493b9af237046ff8d4b1c7200d4066852712170474721881904364fb46d648df80fe020c042805d015e237c6bc8dc11b2e37fc6a58e4691bf02bc02e80850106))))) (q (q (q (ReplayFast.packedGroup 6 0x358c7128d6e8963117c22d83f1046612c46fb8db71b1612f42bc80cd12ba2b749478b2289631b542588db90c463612155c009004600946eb87a705551b567048d8d0c4715e450344b188b6117c1fe83cf1c4a0fc46c7857916450b0e02e80251c4e3684041807f10f1095e0048025015a022c6eb80870112118422d82c304ae1cd46d0807f06ba059c585915b2785095e0048215010e375c47082568587444410a80871bae14d436a82578f1638b210ac08b010e02bc6eb84e500ca085401a80370436095c00480ad0eaa50a46b28d750bf2497c6bb8d6f0402000440c9115231e35fc399878b0c4635ea12bc2150072371c6eb808b042a00ec118823706762564089421b807200ec1188237085a1d546f2858f04350856032808b010e02bc6eb8231046e0b0c2588215085a163c7f5815d02260514193833b012e206488a82571ad6363c8d38e1e842b12c410a493b85f2031a485c23704660d6c03e814291e705646a448ed9b9a35ac6e344b181160b0c6eb80870e6212c403280af028a025c40d90df1bae1d5c27286830cfa1e04099911f0b6e1b2c6fa8327067644346e344b1846208dc258810c8587375c04382c30dab0024011870d0e6200943ab86f908be1a0471a879e8abb033494842c380ca02bc0568097103e222440c911510ca206c00484bf0116375c043870d0d06118433e845b0d0223b41b188f30e6e020488f86cb0daa1c9c6bd90e71b864aa4066825710060be4942817105860eac2ae83cb03ea104a476c0ad001201f447648f389ca376c9e192aa91db28a488f87271c012386386846108b61d5c39887530f0212b42d382b106b912b6341867d095a1e0244fc4d321624432311c6830cfa456c256c13f0b6d10b62a39408865315cc49d409b868e195a045c0150012014c02880550066021c057846108b6022c216873701360ca42568363058a0bf4311806511c2227c0fd88ed0132198c40c911504ad23b670f8d8f029a48ea44fc015001201440198daf113e49ca470ce131b1a203e39392768cc722b40fd917710c1188e70b8da71bce36447058709029a4ac2256c231002a002402a808b0136375c0438329095a1a0c33e85b50b1e005c1938053006602bc6e3917d1b9912b6341867d02ba16d2194c01500120154a16409b810e10b439b808b002a002402a8dd70d0619f48ad835b0b6e188ca158dd7010e10b439b867d0d060054004915b06b6022c00e870d0b6e188c2c7809b01f6353c193832900a6014402a8033015e238440d90df095a36946f2928b1c1112b66eb8087085a1cdc33e8683002a00248ad835b01161c342db858f013603ec6a7832700a6015401980af095a05344bb44ad815e12b46b58de68c4715449fc44ad815e025c88f881b0d9642dc86f910d101e3792216c4ad01160054004805300aa00cc6eb8087015e1184118845b1bee37846fc80650a1610b4398866322b637ec1ae813302b2025c6b5881b064e42dc92c8016885b005400480551bee37e428580331c0210b439392771b1512b604580150012015404380af1bae0a840318623285612b4331842d2786238440c886523060aa43978e2c91c3005400480510066025c04c814d113e07f46ca46638eae5082256c01500120154045862328560a840298dd7010e1c3404480af095a156c39884d08caf1cbc8ca4623a7ee021a256c2a10066005421684ad1b223dac6cc44ad80c6053404b881910ca44548c190fb1c5910b6230845b06be002411b8233282205740a1408b802a002402a80870112375c230845b0e6a022c1508623085a43d48b8853f27f20d7c2568dd10a3a3732256c45f08b60a841fd88f31bba36cc1eb8cea885b018c39a805300a2015401980151bae02bc6d1842d095a367c6d48159012e35ac40d8819064e42dc4329257230615cc8e88dae895b01546d1806300a600cc0578dd7095a206c40c90b710ca460c32b81590cc64a342698de91c8a15cc6b5832723a1198e02980af1bae1b2c38482a91a8a37b232bd2691ecd12b604b91ef02b238da216c0631b4a379470c84ad02b210b2045c0870e6a0054004805100aa375c230845b0d023724045853b21923b1485e82fd1a7a17f2045cdd7010e005400480db00a2014c0458dc90cae198a462c709256122b6384921e8cc71a0400a800900aa01442fe46578e6a005434184550cfa117c87a91710a7e4fe43e885bb077e34f408b90bd0266195c0ac8da91ece38fc6de8e0d07620f4c6834657846608c45638adb162e1a6424d846f04aa2144422824104761a240c08b350cc62ac2311c735002a002402982350cfa1a04119853b21e23b14184843f0f9210a43e881e10c69022e0438735002a0024029805100aa02246eb85030c46148404586571bfa3b143a1c7d10611195e2908087002a140c48e87350012014c02880550066375c057846108aa116c22f86570b42168c8648ec5217a0bf43de83bf1a7a0fd46ca8de91b56391470781d1069e0ec40fd8b828caf14746d18da91ece45c43e887091b7a38349f6885b243d022e290851d0a0624746eb80af028a053432b808b1b51195e2d1858f0bc6195c6ca408b8116023c28e8503123a18146d18f6721ea45c43848e3f1b7a05c43e88e0d243e0f4c42c88390379188e00a800900a201546d28df7095a188c0ac814d1aa23862256c1fd095a) (ReplayFast.packedGroup 6 0x290c1a58dc885574f8c34182350cfa08dc05d88f108b609c49cc89f71b920d2c6c3425788c219f422d8681046601e4051807700ea028404f835d0c6631f4611865682434f8c0578dd7046a08c411b83c70a060484004821b227e042c3a185730b220c9c15582710062131c22f875505fe095c49e42aba7c608dc11881210012042c1938dd7227e16442b98743078e140c05782330556454c1f383470aba0fec26842ab824200249f18dd70e860f1c281913f0b2208dc118810b064e15cc10d80af08c208d422d835d04ae0aac6a18947129200c2155c0af078e140c6eb93e30242002410d913f0ae6164411b823102160c9c25683fb0a86188c70e425785860fec1554121878e140c9f1809b015e375c33e868100f201dc05480a700e601d431984b1015a095c89f87430b2212b409044b188b611841ae823315ca2a945678af1035e195a1e3c0af01360f1c00480ad08b601dc230807306ba150425880790cfa1a0403a86331bae08cc6a585d50cae2bb405291068caf36dc1a58d848bab147c1cd82670a1e1494714454180f219f434080750c6608cc5858ae5161e2b4c05286f5155112c61e3800900f2375c045c8e100f2022a256c2370462042c193913f0ae602bc1fd86d488bf44fc6eb82370462042c19385730e86026c057851f0cae37ac70e83fb8e1212c21e3cdd70c4e026ca0543298e12011c256409b815e0ca404d80790a82131c9f18da1046e08d401885d50012375c313821b23661404312912708be116c1fd83c700124f8c3a2854d02b637346e882330e5a02dc28d89e314d626440d68db28e5b116c230835d13fe27dc28d82668a9b0304061821d0615026e0438d47078e026c6eb93e30a9a1cb400486270f4e1e2400480af1bae1a0c33e85b702661d0c32b47a784661a0c33e82370b6e3d0c0a147899a82389c2848e188e5b3b042a6d3e3078e026c9fb8dd708c2116c1cd821b04ae002403b807306ba15340398d868a9b01dc4ea8dc923d60d2c0508b0a878f4fdc6ea409ba7ee02bc341867d0a060ca42a6855327c60f1c715872d013637fc2db87558d0619f47a1890b0b69026e3968237046601c49188d971e86026c0a1472d80ee01cc6ff92311b2d0f1e39683c70ea91d0e11882370e850f1e05183c700111d566eb8231046e3b0c3a1c33b02151cb67618503015e0f1c32b46d59c2e37dc9188d8e8caf08c411b810d0ae6042c19386230dfa12c477a46238f263862268ce1709a237da2aec6830cfa1a049138de109a301c432b44b1808e227a1e3c6830cfa0f1a256c639077246aa1e3c15b0b6d0ca60438d46858738640a88d8e85573d9c0a88d88843705847f54215808e1c24886408b8d0619f403985be810f375c043808b042a086c9fb942b085a4f6a12bc1451fd602b210dc08b010e375c34184610cfa116c2638da104ae002403f835d096216ec263808b1b42095c004807f1bae021c22d846106ba12c410a842d043637dc70085211bfa1f1c3e591a91c09086e0578087042a131c0458da104ae02b4004808300fe375c22d846106ba12c4216821b0e1a1cd428182ab0ea64f0c02e808905860ca418184d086530ca42908e1f172a477a194cdbf1c4a383a161c0ad0112115422d87cb0fa212cc0b183c716110aae6c78d8b1b32361429091df03ea36543e88d8c84af08542818dd70c4e131c0458da1010e02240578461046a116c11b82570b4601fc2d893c11b464ea4018835f069a09bc3a189f684af375c263808b1b42021c39a846108b60d748ad86830cfa16ec10a85031bae189c263808b1b42021c39a870d011208c411b858f0ea6044c19d83090fa21f346e685211c8a1e2472542158116375c04380af08c208d4118845b046e095c216821b042a131c6d0853b0b460d742d093c3148600c402e80830556163c7f58113028a0c9c19d88ec8557116c230835d27862904522845f015a025c40d881910ca0fa415591830f1235b46c58db71c0e15743e683f119d50aae341867d0d0235ec70090e72526370a12bc257042b08546e7425784ae022c04380af1bae131c6d091af095a0ca41f381450e5a37342638da1046e08d4018826f055600ec04b881910ca460c2d882c285570aac6fb4329898e022c6d0832900c6017c6c5432988b6131c0458da108c20d744798237046a12b40188257010e375c8d780af0c46363c6fb834b0652290a311c26f010e375c8d784c701163684057803b012e206c40c90b710ca0aac311857324ae134c6a192a68c4702bc04584c71b42021c6eb826f08b611841ae87350e1a0224118823702260c9c2688d6b1a860ca63a889f6855708c411b8de105560ca46b544ad84ae021c6eb91af098e022c6d080af08c208c422d823700ba020c03f88f306ba12c49e184ad018e0cec18181130ae61b5401d80971036206485b88650c451b566dc8df71c3e382439489128c4700ec26986cb0e0a0aa470144b18e6a456a256c8f305861e2c70c894100764eea161c231046e37b470f80391ad6025c193881b022642dc92c42ab9bc237dc01c93d724ad095e12b80af042a0024056805d1bae021c6b98035012e20644328eed00fa37e48c18e2d0eae1cc42564257815e022c10a8009015a0b0c12b805d004a375c043870d0112118422d87351b42020c03f924106ba059c3aa809710360aac2588d6d1ace)) (q (ReplayFast.packedGroup 6 0x160433a82630b0a318288ed08d02fa10d41e2510988f61f82883c457086a356a882d099095d43de2f18fb6a1eb0c6c19f50e7a17a10cc1438e16a1cb071c8b550e184c6318286bc77f11520d7285ed08f215f0e341c58c989b8307349944db59b6a3702847c43125fd38e623d82911c7112d625084b49c0b1eac0d48e04a11b038411e50798cf63fae07a80d89d030b547404fe58bda1ed46c94e0389361a6470193489fa73e141e88f949ee3197c31b4e3f893638fa7b1c39d07e13d0e130807b21013d0648d89409e7737d412e4ef58ad216fa777c4ef0d4216d2761c697093625040dd8e028e83125c72145d583921d042ea4e138d4a098470990808e830fd43a082c500fa09720cfc47b0522067c1df4ec183ea3aa2728c1a91c9f197c1134e3f86360d7448081170eea38fc5024e4d80ee22a2723d30907b9391628187469c871dec6dd8e3fa0f24d2271ec1d9262938ee4ce8411141938e6082833c83bb1ef40ee83f49c6f06a41304e358d321612717d2250c652dc65b88411080e32425b8cba3080a2dc2716c2a106c138ae23f8e278fda1f72712c46b08d22fa2710c457073e387e6fa90809c3b1a546b74e198d42308a70bc19d078938563d587750fd5384e0e08df49c231dfc0188ded2659383e3d5932a9c1b11ac2584e0b990604646134da79b4e249a704c4ef0b7113de0e784f70c6d23b622b845d11d938164bb8e03a0f2094a700c9772586094a6ffd34921ae28126fec1cb121d37ee18f8462852711ec14983c09b771a646dd4df9838e480a6fbc073018537d609e91589be319542f381e89bdf125c12a4ded827e47b26f5c235073e423a6eac13b1ba937a614881990789379e18580770625379604082c49bc306340cf80309b8f07244874d858cb63612187c45d08a611846e340a9856202a41874ddb976a06ec5b04dd788ba114c1e04dd5826a00c26e4c5610b16157a697cba31a5e06bc62c4d9387421e7a46ac8d51a950a6e1e083c300ae0a6a52dc47b211e42841d086f88d0713646c985fa8b2f1a0c52d85969b8f428477784629b870dd41c08cb29b7f122c6df4dc199320dc467c4dbf891233c26dec3a108c536ee08c82549ae313246b84db9994612c45ec4db7920616126dac38706ea320a6d9cfb70b1e092a6d7c4d90b2536b626c86670c0536ae0d1824c9b5317a42fd4d8b8cca362a6d3c817095d369644e91f49b4721142584da18bae19ca6cfc48102120d0a6cec4a508c536660d482229b2f11f496a4d9583761a5c1294d938cfe164a6c8c47b034604241264d8f833a180a6c6c6650346362e26c86029b130e746ad47bb8f6e1eec37c4d878d4216ea6c2c4ef0c6d360e17192a89aff010c94443fb80860fea090c555024135f616b91de9af7018c7124d7980c650026bbc51527fd35d617292a09ae70be49224b5b8a122d6a489c063122535be24c931e91e315a447842579a86095a04dc7070135135601c84d49adb17bc9b14d6788f24c0a6b2c03727d9358e34c92e09abb11bc96e4d5b88f64bf26acc0432515355e01f8fe487bf01a41ef431984d60c62438c26b10e120261358808948b11c452249778d3225da4a0c4951281355623f87da9aa7011c92b4d5180e24aaa6a7c5212331352e02286389a93083c9a04d4780ea4aea6a2c2d922f1041e1188106849311dc124490f8d4a243a256c7150959350e2638da09a83016c8574d3d860a4ae21fcc54f07f1308e04290f6972b016c89b4ac7893641ec48d8ac6962f12849c34ac78d3225dc12987ab035218d2535c6870b8e1aca522c68b2749290e34584af21324e92520d0e30c4e0cf2503c24b272a043a4ffd0750496034486349e3834209324c8c39d03460a624bbc49b0fcd257623f92ec92b30abc8ab49418d2a4b2a48ac69920f6246c12983d30fcd12c634584b0921f129c0a0826492171fcc479c6910d6123c691e859491db0e7c2a048e181fe4d1244fc68f0d121ac243cc1dd24a91e9e34b81af04a51e2609881648eab190435a47438d261fbc359910311c61dd483d914b022e0952396c6a50deb04c484046d58d621b0e87f87e68caf128c96046238afe1aca2eac1c9094a0fc22c4c4790abb1284981454186be0d8c06892ea8a3f11ec21a828725b64bf2268c7710fbd12c60708240895b014c19d829e88bf1624342445b80721bfc48a43fb877206121f3c0631ee10f1e38a833905350b0e85b8fd284d301dc17f890e84cf4864350854307f2179c2de42578e1e14d49208085123a086e2b491c082431cdc17f8752815f01d40b9820d03cd026e1dc8282811713642b14087810e351c090808b00e63d0a045c09b1bae095c281821b00f202bc266808b0a3d02be6eb809b04ae086c03c86830cfa02bc70d839b0b6d02be6eb809b0242095c10d8077014201d403c8145015e0e6c15540af8cfa1a0404d863308b611841ae8503015e375c161862704d2389c1338dbd0c1a3202134c05d0a0602bc6eb850d0a4a36446b98df91c56033447082691c59086e28193e3046a19f411b80090436189c36182c3098e36840188dd11b9a116c230835d0a3236546fe834b0b9a293a161c2c31c52389c28c8e1685870b0c70d850d1c310b0e28385051c6d0aae6e68dd30a0e373a12bc12127c6026c0578dd70d0608d433e823704ae002410d82ab11e2361c22d82712732) (q (ReplayFast.packedGroup 6 0x4ae66a0933f22ca166a914c669218a08a26b3c2bd0efe0d8224ec49d1acd0eee1c9846f030238d491483ba9e6b1dec79a46f58d4a128437a52b1855e4c92955c1cd05760fda697c19704990ade15b831098d331a469750b1a16222b2331c03b0cc542f604c885b2219376e21482af242a195a1f6c3ed08c5050e0a190bc98d331a46ed5227a44e324464483ff19314a86082879d832609321f6c3ed0f39050e013802102851e6e849879a8f3b05dc3ce83a8a457124c915529f827e0d82929c43f044d483e9a98187241e4e2a90fc22d045e2f228acc1c324a538de3528e36a15f06ec92649e3890204144f1437186e2456485747eb892a1faa8acd15925f60dc490f51df894648fa14bd33f22ca2e5414b91dea24b125434c81ad224a094a8acc37122b14a0623c8425893a10921b8c2cb06e1496e3508ac692b30e8c4ac520fa72a37528d5cce707fe33c289bc7b50bda18c2872cdf521ca00c284dc31708da21ca4acc42912b142562b787729f1f1a849078d8686e34da41b84ef3890a3bca70fc11724b5381625182af09361a644ac8e0507e5372e35282312142041c2b490951c3d134624184d09b77120c2314db9a33e3572423c46f0302211c6ae491580a2069a1b8cdbb122a42bc1318c2706e2172c6448bd908de0c6c24f909d1b72210c72187ed25f524566dd837108764a042e5929f25220e3495084830b96303c6308d2708de126c7618d3b1f1e46ac21f8dcb122a210c258909b1a713e3e24180db01c2427c3b88d389b9711bc6e58f8f108612c489b4f8fa0f6246c5029349022e05343ba878706c239a417f8f8ea5434a9c95051d38936474a954c3a507e54a9e15784a31c7d4a861c68c60a53f0e3468a529389061f72948c4831c4d4a3e3f88a88a5170abc2518900a333123c8cc45f18be21e7a8a2c4950fd61ec40d89144a5130e4c9444ed39da6055c0ac8e5aa397472c1844ed39da6054c753528987fe4e6a940c2631b75439e01380190219390e83d891b1bfd382e3ba87e481171d44332808a9b77439c6dd8c83093236d45ec85cb191211bc6138e0b140a21444228db919060dc423a84d10fda390a6ddcdbb17ea10ec1ba8c0e9b77172c6dd837919cd36ee1b890e71b7610ec9444dbb893210ec1ba846f18c236ec42888450962427469c443b88764bfa3f5c6950fd5439e94090e6a5130e3467c5285881a44146ae5283851202c4189430b84de09c41855281a502487a212c7f908494a069408370a14f12848535281894211d48a0527583624932938c3a307e9496683d891b140a4d2408b9258817b02f411251ab98c234546938bab1c6a060442888450475117e22f85fa86e30dc48d5525b83521eac3ba90a4a4b31dd41b343718ff24b8c1b88385186e32cc24b8e430fda1fc46688dc388f21f7225ac76d0fb10dc66e1837108761fe423c84b49c2b0abc85244b380a2458a210c49b0d32127c157842124b2496c42a87ed124a12cc228845307e638541af526b8ea20c42934c6690bf5496e25182af0842496442a892512ee4d243d5877526b54966210849b0d32281412981170352495e32b845d12b1494e1d189589bcf25046f3524d892a1ec48a28940a48f0aec1ae43eb87d60d72922c3a308c54906388829ca47f41ec48d8e0108ba37fa91ed1a30cfe19ca8c0c1d10d42460238cc4df0e3148ee24484ae9bff126c6ff4d95892636523e9c6690fa548ce4a08d1e90f7211411f4847908e21ec1dd522b83761a5c1ed930904a548a643d8852a44f489c686840b1a4d489e20084051a29487e1bc838b1905486e26584c50bf544760298051077d442688e88948b97172c8d591090f53127c3d1c47f08624d3a366c7a90d9a1e8a909c49f1acd48463529092a41f16fc27785e2a40711fc89387e0a3fb0f0c02b83c0a3ef007c00a810e8fb7449c3ed402b8056007408551f3892a245442151ef8d32126c12951ed88fe1f828f5c49b1229281624d8a04a3bf166433f8600a3a712bc83e8e3496e32dc46938bab081232628d9c32101ee48d28d7c9411a7538be3508e2ea3570e348d4c38519a131a60d881ad18d146963ba811706c1468e26c85fca3430a840d483d8a333369c3f4519586424d1a8c5c27304e20d7a3f5c7b10fd51df63be877f0df146262f38651230f13642fd517d8eea4d228bcc1d903a600c28bbc141121e45be86b915b81020d721eac4950d3225dc1ea8252a2b30e2c1c28c76a1af435c1b148cb9196185a8abc5ef0d09387e35290931c3d44de10d8d38a25f214c4208206953716ec2dc856f25e9077625281dc952f2a5c54d80309c031a6424d907b12363802896c7ab0c7538863528e20a243020c0f34e3d894a38f26cec39d1b39370e6e1912119f144ae0d18e38a24f0f0438a829aa24b214c4208202a2430dd41b58cd0a23b246c4bb50bd80f6078271cc65320fd379e10d8cda91db1a8c13248158d4a20121bec81512490dc61be836b06e231da1becc8306fa32ca2e5d0bd086a11ec88490bd0b961f843b4876f211e356c4768a5b871a2a22476c39f08ae09d418d8e3908f60a1c19e82311bce23b43988a5aa213423c873c38d0ce9379e07a8de7006119d61bc8cf88b97423c2e5838d181d172e1c691090ec2427484790e7217a0a1c5d58d390d1603842e5837919f2021c8488d27223a210c424907b1182) (ReplayFast.packedGroup 6 0x149c1338e648593502411285cd173503262b5915c80170b2400585a30a0618bc93294050f8e1f040648dc51b3612ac12b8e070c52358403c80088c5300d46bd44ab8d0201642ff40c98a06002c2cf87330192005428083f18c52167434240c984ae0322164c00b0b46140c3179265280a1f1c3e08ed51db2360475c8eb104ce07e40338e5b05923b2c39f82571d8e01640a68d7f1d690b2693287c70f823b54a028503001618bc75c81f91b023b64a0882cb05420f3c064803300b643b476340c98b3e18bc9ff87c90e661f1c271842d0b0e457471c90f1004616841f8400ba4ca5044165940527fe1f243e387c100160b24182839b068212ac76c8ed11d8e3b5c76583b30e0e1cbc197827f10b221946a883df1d62057c064837706f22bea36bcf0303f23b7a255c2c928220c143e084ab007e3dd2255c2c928221f04a0282cb095644cc7e644aba8220c143e08f7485930b243e087c71f7e14547d743fb9e06169c8364399908608fa164c7c11ce9003e1ef93e9105221a2005d2650596140c17f873f1fe6504c005805909c610b42b9800f1cea08047df400f801e00e4928885d10c220a441082c90a2a019476a815301250b2601c8ed102a60cb48878092801f396c7558281065a00fc42e90ed10520f2c9f48e5d25461e0c756400ba8123c9c164800b1cc6396c01e809b21da217c0079184801700e4005925085933aa48318f251daa0194a05400f8912217c484883710b21c1c15087ab0016357c7318e5b09560fec19687a5001e05c41cc86d71cca0f74164887f068e21c4439400b90c2208442f88371aee3c8476883fb02a6002c6bf5413a0de3abc28a9064a823140c9ff87330ea5502e0a98d7ea0c3502c83090630a22419a830c5150a4e4182a05cea91d4e14347525409a8123aa40ff8e62a81308040fd8f249fe739f47fc85151fe51efe3df906120b214648314f2787620ecc79354038a4200ec8168d7b1eb54fce82c852120c5416e78185211dfd27ee4fd8ea31d52146475349fb93f6149c290905a93f7417428e906693f327e4754850b20b927e628385151d451efe3df905d0a0a419a3dfc4e50a1a500a3cdd3f31ff11d7e4fd89fd07fe27e21f8c5ff1c7219e42f4879b0ebe117422c83f10f7d479601a82d723c9289e01c8a26a80f018c16b8096a26b1cbc89a54058f821f247ca5403a0b6141c8305035a06a417c7f68f55202207e41e783b30825485e3d286d1242d50061978214a2670ecc3669250850744cc14153ff8e1a1f043ec5309a6124c9a9fec2cf1d054fee34987ef0d6643fc4bb53f98cfe17ea361c6910d852cc62e685d316613a8675082010a4240d2750cea31d42141c0fc8ea50c5e39929fbc50b03ea418c3178f5a8d9b44cc36653f58bf619e436253f39fe6141c7f653ef835a124c996507f8ff61f72327c64f20fd467e6ae919f0f4d49d61c99274896f11e425b53ed873a1074976534d8ff24d329b2c68926ca4f8c562909d27d70e0c55e53e78afe1ad29f2c23304354f8e3fc8dc2a5734ae413c8f668ab319943a48558a7c31d9c3af53df8eda1f828a3c317228e35ba9cbc46f047d4b2e03e93c4a11b1a2c84650c1894e430222dc2eb08b535de01c8d76a2b3124c9654991884e456223ec47d1321026e021809aa32b11bc9cb45f1827246521d3c3a70be14f6e23080870ec211541a1526780723d9a3a1c49b0e85462e02392668a83462c2a0411d80ce04729bbc69926ed4b3e24a92ce991f06a46474f3f80f63cfa48cc4bd12314f5e24a8ce8a20b11ac88251018d22440435853bb8c4a4eea9eac47104814f4e42293b086fb0df483953d1928231429e7c66d0cbe140270bc4371c2d4f3600f801502254f1e5228cc0a20b441412051ff831247fa7fdcc031d862f12748c6890d0e2f52740ce811ff60b5c7484e8185da3a029e1c48d0f4d4f060be821ea233123488c4def99d23b0c67b4119823237ba9dfc6a10c654b7633c92dca777020c2805341a6821aca9dcc6931086211483d88e504aa054435953aba7562ac43208b3287df0fbc3184e939d2214247495309a6122492361c6c30d6546b622b844f078116fe8d685bea76f009c00c810ea75f09bc9d753b5891e440a9d5c645275536ae23e8daaa6cb1a243438ac89b3b08cc6ce4a4388e2290a19dc33b26c94ece06d93b188d609029d7c273067d4eb60328b5aa75718fc55a531f8ec2021a8ffc5ef23fd0dae1b58be106ea2f6a1b5c38106d62fba975d31f25d62bb298ad31516550a3614680590789450e24a914307b93d3e7a7905107ae400236ac6910da94ea60d4932ca74b4e94568534f84de4d3a9d2cab9148a2b729cdcc2f148a2f029bdc0fd006147fe1cf91fea6f333d45f784b116114d8e4228240a69f09c41845345908a29129a0c84f04a54cb6349937904a54cae0268df6a65306640c48df4a63f173c2e18aee9ec701ec03e8f62a62b2c341b48afe9f03179c8e0859d0c650d3e1a7834b1f014c2644986b2a60701ec0398224a5ff040412552fd8d26123497dc6b3109e095297ac90304a94bae2e48c9aa5c31a4c246937aa5bb19fc2df452d8c8a023c2e7852c8c2f1a3c30b4dff923641ec18d84a31bfd0ade21580b70e960ada96dc13127114b56098938aa5971a5c0dd8258a58702dc0b552c1894a1cb295dc4970f4d0fb611983ed04c9)))) (q (q (ReplayFast.packedGroup 6 0x360652288cd0d692a4e2828a930b8e2a2a4b1c5d312c535c608b82509a2f1264880489d9f763e341d98f6890d726f44a089ce8ea7172435946298d2218a2395d0ff0d591af6182829c8d774d2449c4009804a007489f80088c5f0c143a945258e0618ba255c1331bb5124e349849326810f468c88f9285571a746b84283898e131414183d10556373c28286b887a30f4426484cb0956149435d86848a4b131c00285248957132426586bd0d090f4614184c71f5e21ac28386b91f7d0a0e68b84c7098a3e8c7cb8dcd0a1a36047cd40058a061bac37184c709560f447d78753059600143e587cd1f563eb47d38f890f32148473683051eca0ecc14143d18956140c37586e30a16141c1e88fbf1cea00143e88fcf1f9a1d4c7ca82cb060a0bfc7ba8f851fa6011c8cb889d24a10f4625585070a16140c37586e3000a1f2c3e68e6f1f763ef47c6872b0ea60b2c18282ff1ed23df4023807107a2369492844ab8a061bac37184c7098a3e8c7cb8753059600143e587cd1f3e3e847cd8f870f321cac28a8e6b05fe3de403883d1095647d246cc4c7098a23647cb850f1f392366282851b1f5121ae26384c51f4614147d744ab90d623642554d9b84d609b443946b98d7237446c08fb69ac317746b04d179b36345c26286bd1b9a424a6cdc4c51f31360635d90929ac3131c26486a5026216da6afc48f095d1afe4b685cb14c51ae635f8ddf0d72424a68bc4c51f45032638180c88dcf011438482e12162135a36ec6dd0dce1dca141c707008e0a0c4164c7d80ee475a0a3c147012514a602f814f0a52025a4fcc06113f127ee03280391a2d27e601c81f505ce026248bcd4b076a42e234fc69f0d891b7e2bc86de8a4b14947dc8fb10a1e3e9a489c9131e5e183c7d649138c1a182c79c48858e062212484c6690c05234687181031a8114962928fb30a263e92292c5250a1a3ea2443c72f0a2205644894885865e0b84886487180b6350c93f421d843a0312108c075042121a603591f090bf07fc30588d11015217630590db101520e60fc8ff68f8f0f2c30280ae8f7f019401b81fb0131027604e8d4a8f4b057c995479b80ae497236bc77b18f90fc63cc83f08da3473c04c4155806a055404b46cf8f7218c2340c72f059a0f7c44e82148c9f11e483f462f865e4432316c077009a0bdc06146298fe64c9a2d6c6fd0a124582255c60b0e561eca1fdc7310ea50fc61da88d487d711741f542c98ef6440a152c47f26210a360d68585080644ba142c0430e0e0a12064c32f05c642f2005c0750096470a002c7c12822001400582ff1f09002e0058503280a1f243e387c101923a8482e93f71d5103263e087c7001603244fc93f31d490326a0887c1280a140c00580050f8e27e44fd80c90596168c73a85030076148482d906f205a4acc39f881b1ff2437c92840c98596417c8088ea320b21cfc2d18fed1dfe00e4959806d90b64942002c7c100163e8c3e087c7280a504400587c9000a0324281850700da18bc7d7406d8f821f1ca02941100161f2400280c90a4201b414683051ce901b63e087c7280a504400587c9000a0324283852105420b2c832906b1eba3abc2d183cf00da07e490c8f050b421ef41a58361054a2e1443580b711122c1c1c68414851b1f043e394052822002c3e480050192141c165828d0f363d5c1d985ac851b1f043e394052822002c3e4800501921c1429082cb051a011c1d992510b5a216442f8f5910ca24242d187a51dbe1b441ef428d8f821f1ca02941100161f240028df31ece39f42cf83f124310326150850320ba41bc83380c913f23aa4831862f0b46500c82d40c985960c147fc804724a2216443280c90c5e418c397807107be460c1fd40c9a4a221644328f5b11ba0f3c036906321da0a942d1834b0dad001616585030b8227ec3df830505fe486431786050192001482e906f1ff23d6c02383cf00da494442c886523060a94836834b0b623c0a002c51920be3fb481a8f55110a0f3c03681f91072001487640c9a0221464816400ba822140ca0287c90f8e1f0400580c90c520a34837902d05fe1cfc8308ea91ff218bc255825703ea056403080591afe3c92146c6290a06143429382c90d0218b4317828c8c5b0c1417c8e8e8593418417f901c851b0a3417f8e0704cd0a3629385031d1e39f4611825707660a3402c864f059118a6165850320ce41ac81182ff0e7e418475392671ece18bc12b820124a212ac02a886100c23b4c93d40c980161f040648fb68b5b07e42b540c98f821f1c7df87c1019214347d740c9801650443e387c10d0218a40648e411c9637cc29383051ac103263e087c700161a04281862f09565044165940504ce0324754906703ea15ac1da8f250bee245c2d6878b20d903263e087c700161a0431485030c5e12aca0882cb280a4ffc39981f90c5a149c7b3826f21c615ac1da8f230bee0324280807f122e16b47809069029a35ec39480031401032626280c88c5b099c3e087c700161a04281862f0956504416594051d4e15ac1da8e630bee1b3a064c7b50c5a032437c46cf84ce245c2d6878b1d5915ae1e78413110a15ac43286ce8d0341bc8358e550a4e099c7574629a80a1f043e3800b0a0618bc25583cf28220b2c1d987071c621154133856b082607e4760456b910e22144838865242d12ae7ac8f5b1b8a) (ReplayFast.packedGroup 6 0xc88f44c7803245b2262c4c51ce20b5c7bf44c585e20b6473342ab883a482a00ec8451465001690d866900090026097938a800b007400286bf24361ae400286bf00120aaa002c9d90d1a4f8c0028957098a270c6e785d30d6a238c83d86a10d4a131a346c38d000a1314499892d0d2200246e7837707060e244a48943127a1a3494586b512a2238c83d891b0b0a250449c86a312cd1a362e08e5b12c516d63bd91008aff1a24485857f1abd132e2e986b4898b16d434484c50996486c31e860111e605f4311ceeb11c916d635393e3000a08e44ab869112da486c73287cb0c7a29e459893830bc6427451145a5825e129c85f428388ce0a0a264c4af0d0e188a263d3e3131e27844e38a8085071034257402f883e3802015c4a7258d009640b84a314560ff491f4005800a00763f693690d19001690d8653000a42ac08085a4800b007401586bf004a486c31e93e31386273c4b980050f9e1f0c3e58e6b11b226f435a88e320f64f0c96089a2803b00ac35f8025243618f426384c5099608e434486530d221a3400286b10f96238c47289d51236211400e907302fa180200ec23927c600bc00e84c509962a04300817d034e250411f8e1d14d211c451f9091144500ae01282830fda1b1a012c0250d7e198490d4025a7c600ac53c8d6127c627844c78009005e009426485dd1dde078c5408641035e1994798402ba7c6131c2648e630d2239944ca802b13ca16d42e085db15161a1c5358a5311c62a3c35093768b6b27944ca8009098e00bc01284c90b6a16e4350813303c62a3c52381af1e693996332921a855717041554d5f88d6357a331c2e70cc5398e119921085931fbc1644e4b8936381e3d3864126fd377e3fc8ef29b471a2454fc7ef153d35a63f7874096b71a446b74a9f89320b22549c49f12010d467c18fc906a23b9a4f4c1ad09251d4e348875293b318f490d49cb8ff235524e3c49b0f4d256e24c914690d711e48a044398ff210e2378c13306c11bae3b0934c8dc73f4416b8e788d7704bc43c4423884642a2346c7ed12d9177e24a910280571fcc53c4009801200ac43585df0d7e174c0a280090dd61bc43c0802b1c96486c31e8775099213143f786b511c6246c9a48da31cb60e144ec45df80121bac37887810056392c90d863d0eea131c26484c50d7604cc2db85950d1a1a7406d81010d7e19a42ef86bf0d1219944b689c70f962cc22efc7ef2202177c35884410dc6268a2efc7ef0bbd1aee3ba921b0de21bac3c0802b0012392c49c849b10d61afc3f786bb124a215444986690c7a24b435a87a712b6196c4b3486b8d3a4e3c3b0808721251b8e9b188e48bbf126c88045b3817205aa22ac17d01b608f2004c0090d3a1afc015921b0fde115426384c51f6e3e8c7d786651525115637886eb00121a7435f921b0d4211542d289cb0f021fbc2d9802b1c9618f40b4816b01b623cc3e187cf1c0e238c472817d1cc6351c48d8845047a482c43545a58de21b8c24292f70ee61f8222ac0090d3a1afc3f785b30056486c4b18fb7098e13147718f991f4a1f2c3e7806b1f663e2c1778b5a80131bac37887810056131c26485b702660022015c5a508aa00ac2ec80098012424a015c6eb0de21e0413186bf08aa16942e0921b0c7a1dd426384c50fde1ad4471891b0d76177c2eb89e90f96373c849909d13aa00ac73289c701be35a24f4c7ef1bbe424a2efc7ef08aa16946e789e888ab1bc437585a50b821e0490d87750bbe1afc2ed826308aa1fbc31e8a9f0d6a238c26384c922064ddc24789e09cdf1fbc9da4455a4361bc437587811cfa11547374e7d8b4a424a737d2cd0f9e44e2732c4c709924ddc4ec4e5b8992131408485949c97131c26486a5028216da212c4770849368e6d187710b25368e26484c5005616524f4c9630de21bac3c082630eea272c34891030d66110424d88e51272268c6d189e892c7171c4b14e3ba78641f45154d8f88524d82598c8d9098e13147cc8fa50a123eca54fcdcf1395001626280051f45256e2e985cd12b52a262e38b3092db00bc00e84c5099625b253ac8c111d1294e3208a532785298e2bf84ae94b74d1447246af8d5e23348ca4a53909e1aba423c40904f20e4c4234a3381b64f524e5c6890d0e272a506c7f926d1274e3348d8e92db4e9c0d386008d7f25b435f89d3141a4ce437886e325ee1dcc9a64a0d8d7e274c544896d25ee28ca4f7c1011b552676251842b247d25b64b683710ff2296c4b646bfa7c62a2450686bf13de26745318e5a93df131426586690bf91afe11c8e63033a08e49f18a891cc60eac35f8a0d133a4e9c90d87c30c7a194c54f8e6b14ea0e744f78e3b1ab628ce1c18a3293df4f8c544848f1cca11ac72584af112a226483d891b10821e9c70e820713de294c0d4812f24a939ae01780250796101c3d881b103ce3d4a506c239141a398c9d387cf243539969f1928e9cc700bc00e84c5099649a40d34a63880e103453a8a631cbb0e747204e5b941a392c7854a0da7c62a2472d84351419396e1fe8a631cb610fc214899d14ea4f8c54487f124ea38e454f4e5ba7c62a24506c3891419395625087a29c9705f4703424d82020932720c47f078538c674985170a4640c2703c4c5099618026f9c5db0b25373e11890929b8b426411f4005898e3ebc00285091f85369621a82870789)) (q (ReplayFast.packedGroup 6 0x26bc4cf84a3026626e41b087752692380c49381ad102e25bc2578f3f0866119c4d9495393fa0ddc4fb4947949224fe3459104926b044c138826f126a09bc138893f0f9a444a49fc27104de3c0417082d51ebd24d67c282cd1ee9044e3f787f10fda3cbc54292e32292293c1b98a08821b0434089893f126a3cbc4b4493582263c8424f89470fde2d6c49288931e0a24d434c8f63109629ac4af493f822609c44a98a17126a3cbc4b487f5145e251c49f884b12be171c34392fd234a4ed2517c11306ee254a50bc11312a63c842538377128d044e7978a171cd63cbc9f1838d150a3c840a28e7513ba1a4c49f884b14f629ac471838d27c628bc4ee8271022539d62538a2e9cd70514086d3e30219295633f85a90c6128be1bc8a3a942f1fb43f78370935321144728a6a92f711bc258494d89de39aa086c01b0052253449f8f59021919663bd8a3a822b196408a81cb2712168c31b494d84e609bc9f1893f09060cf2164c5d3059124be24582c8925311ac345823e8def18fc44f46e7a63e4eba186c41b1de50c2e138827314224c9449f41e1912a044e83d891b1eed042e9f1810b087e3cfc49f410b859609c400d8023005a09bc0148ebb02263cd40858435034e07843e287cd061a0304281830b1e263c447848f151d661c1c37b9260861726a41c08929129a060449741e1805a006c0d3826f1eea3c5c7938ebe82273aec1658271003600b41378029028a28bc0d381e11eea3e1478b89a900860cb41978ebf1f8e044c2c785910ae63edc7d187091cc61b9c26b8e751f2a2284183815b10ca3f0c6a28ee883c33aec517827104de0784185830d085202ec4bd41e194aa0782366c3b90d9a026a4bdd3e31e5e285c1c1897a930721148ca41e1a7c6261c016801b034e008c13787cd0f9628447ad81e11e163c1c7b08f910772260a52ad3e308520c2c3e08f55142128be21a8a1b88fe3c8a4bdc97b14aa286c5174ebb9efa4f8c49f4a2586620cbc75d4a1b9436289491d8f7f8c8a17349f34f7d8de61b9424287e125fe1dca7bcc6930b093dde50291a526913db62e081669ecb095408b81669eb709c413984a71eb5285e2338469142d296634887e881bf037c11d493f94b20e341c1893e94b3254c1c28a1e930f29644c34a55943e25ec2038a1a930f2954532840d130d28467b28a11070628ea7b2c36d06ee287a7b1c36d27790d2648d888b06921fa208cc69302311bae3fc86eb089e1f727aec69912b51bae139827508f2118c37580869eb704bc1ae4f598ee2120c9d74f578fe24932782c23309423c122dfd0e90b7d3d56138827524453d0e21f8f3f816e4d3a79dc7b124553cd6138801b004609bc8e5830a9e6310a43a887d49e5f19849734f27865a26a2792c46f250918ce31886330f5606a49874a5994b2100c1ff898a94b3260c2038a589e4709d413783c09e4309d41398231090a118a4d4ca1712f606044d44f0588f24282781c331065a3db2780c27104de3d841668f769dff1fc471f40b181620a241844ef3855e43ba775c01f002a0432771c4a1096d240e48182529dbf274c8718e168d5f1a4c34486450d5d3b661ce841d0785367e3b88d9e9dab0c8c9f04ed38bb6481a768c63f0b9e1ad2765c1af0c824cb2763c13122d53b06253812f04b938be71785b903521dd47014eb98fee1b1a34dc69b26613ad632086b09d631a948408f4313f53abe2f781d50c693ab6320889e9d57036c84b4ea9a7be08cc35285bd0bd215a42dd8f0f1c221f82083c485020d372e2508dca9d4f1fcc1414e718fe639c2752c4ef277d1a3618d90bf06ba427c346833c82730c6c07a8139268d3a8e3b087e09b8b11ac6e28d5e9d4317fc9e585fa9d2741ec8384e8f94ea15f273ec48d1cf344bc1294e71891e1b5219cc51d02a90cd619a833908c502ce01c81590a224fc2053c0b3014e00c2735d22522cd399e3de81d11ee1399616b91829cc700ec28e806327b103b619880ec9cb7034402880049caf4204227824a8fb711fc3ed4e218e623b126a6c05f1a99384e6a29129256538463ab873b0df1051e02f8035028d37e6247869525a618726fbcfb51dce053c739459b8b362e547b34df5a59219848d84ded8386073435f4de18fea4cb26eac15d229d373e28892ac800b00148414d61800a4ca2598c00524512a6e0028de0951f00148bc4a8b800a4392540c0051bf129e6002920e8efb00143be4a69800a2a6a529c0051e75291e0028e12947f00147104a33800a37b2513c0051be9288e0028e1093ff00146ea430f800a0c3a4fdc00513fd150600285408f7700143dd49e5800a4e4a4f0c0052189276600290c693ab001498e49cf800a3cfa4e1c00522751be600286f88063001401849bd8e46018c37f82e7007226f48fa89c30132100c7fa929493871bfc8c649bd8e461bfc17390d29347057c6fb4995809e01e429b85010436138a4c7c14f223d25ce02b917a8d7b013435e496d9cae4a324b3c151023d11ce2c5847292c701448c5495787fe48ea4a8c40723a5252603b82ff23b105566ab912302a9250e0318a26927b0bec10e49398a2227ea499c48d08d61a249dc8240925b103471d48f3800a128c18d839d212237ac11b93db223a00c47b1924691b313e490043bf88ba114c1df46bf800a03cc9bd46b9800a03e48f1468d800a1c54a074003a376) (q (ReplayFast.packedGroup 6 0x3e4c7e58f15008605c40f88e52807f143c1fc85730e5e01c41668277073649947e28ebd144a0a0401f800f10b23b9c4329183069b169c7e4427f8a1e1cbc03882cd04ee144c739827f1f6a057c2aa834d1f420e6c9328fc506823af4512828115fa2164432837905510d3628785131ce609fc7da855502be1394166834d07a1144e01c854d1f6a144c75e81531451153601c81591451144e01c850f059a49947d0870916ce206442c88a11a9a44346a98ee7064e15cc511450f9f8220047e0872f059a09dc15085030a2e143c28485131ce63ed47d08fbd02be1634027854d022201cc42c8ee710ca0f7a2c6cfc104ee0a8475e88010a06145c28485131ce63e847de815f009216342a68eeb23ee12042fc907491b700e437f881910b2025c1c2910c90031bfc166880084ff09fc340c7931f8109fe16692311dce01cc3408ebd00922d9c0ad88591142462c7d0854f0c4e3f647e283070e060cbc7c9827f07663f2a340c2cd16ce3f2c42c926082bf1cbc166816102be3af4773832d007e0f7c007868110ce15cc7d090df07f2236c7e0434d869a3c543e3c3291f950d3639780710586219c45791f50f8e44d2060c2cd069a0f4403a80c301820c1c1068a371f250f467d682cd07a20c1c1e48fbd147718dc4898c9c87a33ce416683d0869b0b3415080791fe203041838f9314763ce41fb83cf16420d347e485a10b623ed40a88ee6869b0a843ba834d0f1633ac7da85a306c128ee1068a37a36e3c52517c1591287250c89489ae944737540ae9395002d1e163c28fc88cc70b0c47c415582aa198c75e8e5b1e29287e0fe81f71e2a396c79c4a178bd216f22f9c4850fc1161e27185870be61a12508c03b0a424782504c521252d280e00c801503cd06f60b883d303e206f24fec04d246d27de11a89d527b515be25193990add237e8ca88cd1d591a36547890e8cdf128c22883a3074a2754346456f89460c6c1ae82bb090615bc4ea8235248915be24184a306364f6c280d0f30d1907ce2358895112e41ec422907103e608fa08cc5011d2212143f085010d0e3a449978b6d0cde123434981190b824d4c0d181a1190e119c141840d125a226c4818ca1112606a40d685e70d6a323431e91bd11be17ea08cc5010d0e3a4408c8aef265e2db41188a030cde12342b78c7301fe36ac1238c87050624b444a8ca1123647042b889d922fa4db22b7c5010d0e3a443378327090a41d411881a3032e321c5b6892d1942179c8e0856f0ee6194c9cf4501895214024f9c67b14a9277632a9204925b119c49644d7808a135a1f5c45707d5275e03191e4937f100c93a49b989464ac24d9c7ef16b526be0318e648423012c10849a58d463aba4a4c5571291267e23f93ec90d30bec63e43b98a1e21a2142c3b90509094634c8250861f116418746bd8e221af24c5c6a114d1260634a92ce92df0a8464743bb88060eea4b4c4672511257e25391768ddb1bb451148c5807e360a372c2e711891966334930a8b2310dc976427584ea28fa280c501090a12343378119213a1b942c888950cb20a0c1c18ae318da068c12645918a021b9424287e112be179c32985fb0b2242aa372c6690dc9257e246907b213a19641c187a718e91406344909d0a01251e2ed821b1dda08dc11a84fb0d7e00c427091108ebf15a42ed8d868cdf1a243f693e30fba12143af411982324f8c33746e78ca61f842c885fa8cdf0e341c2909d18dd046637381450d121a1c3378bd512be251c9758c9b0c8a1ad447188ef20f6246c40b811918fe25a424d8485046209543d38117194247042b893490eea452c5034969992a12341418d97190d257e343868917aa254e2428e26928f1a1c3448bd50dce19bc4a393e31929251e2468d97190e10342338903125a06a465089358bce194475247818462086a379c5d30de51d7e3fa8bd28dcf1a1c3738b6d0d0e1a245ea8249071a3252379c4851b664cca373c68927c6427437986690dcd1bce9f1909d0cb11b9e28086e5890a065c3f08dad0c06189c123465996d20e0c5b1450197960e0c5e9434f9c2e35044e942a794c61ac2139c4830ee24b92085c10b03c3120c373827304ea006c6dd410ba7c6287c085838913e5044e0f08a2a82174f8c0858a1e821b06a41c9924c805b00fc153910c805314042dc4023872642ba00dc935089e1bac089810d00363d6c2528029005a008c243844f04e609bc5088f59067a036c1bb8946805b1bcc376810d1eb61e043758271147619641a781311dc900a60868f5b0dd600b401489be805b04347ad802d06ee26ba016c10d1eb61bac014d2f71421008e13a826f07fa008c1e0875e80470ff413a810b1e7e356c4c3401b890e1bac08986f30dda09c400d83470f020d3c1bb89dd0d324b7c9a5401b926a1bac089810d04e2006c4ee8a3b13fa128c0998a6506c21dd470181ad1e86262a00dc9350226006c7ac8022803724d4089810d00364bdc011c10b070627ca00dc935090e1bac089810d04ea006c1fe80231422254c4d78a491e7e356c34589811e4a28da011c3fd126a113c375810d04ea09bc25183c10ebe3cfc4c3401b926a121c22786eb0226043437986e504e209cc137895f08d612bc44a907b1236006c06d833d0ee628447818f7713ad006e24381130036008c0168029220a24fc3448f2f152d257e2438271134a) (ReplayFast.packedGroup 6 0xdc02f808504ae0c1c02a8f731d7a0b8c19680cd016a047c1a3876b05fa3e4c0348d5910b64aca05ac0cd006e20bc418882721be2074075827d0302051a007c05d1dce1c3c78a80b51f6a49942a38ebd007a003c7c1815107f2138c8718e73002a3dcc08e81ab1f7905460078f8324ca3af406681490a8e1c3c2b9858b1f8a03b441588610f063f241fd82cb05f20a047b9400fa4ca3af42a3870f0e5e00fc7b982ad21c63f142b98331001e0b2c1fd80c38f063f2205ac05d1dce01ac3878f150b820544061873104d2057c05a8f83007e18bc7b940b587f2013c05a415f9e2a0174773806b02a209a42e08e7302d600dc2888a291f0609dc3e88f9305da01a43df80931562206c365821f21be37740af427780ba17040b58e731dce054478a8ddd1f7a07f41ef8ab11ee6088402d8d7284d313946ee85030a9e152c7398fbd006e28a40fe8f83012a206c40c90df222a13a427386cb1226057e04090f924c63e4c7b982e12439030e02e85c11ded02d6134924f02d20bfc92780770e6e09c472680c5085637b411140938a22263a02ecf15018601ec039807f00fa3ce47398fad1f0600dc02e82d7016a3ef47e583e7006e0b5c05a8fbd076a221c0498fb481873c546ee80c31ee6498c7c183071f5a09dc0388fbd1f96057c1658305060639cc7c9803700d20ed40498fb5065e373a049c06924ca3af40a98093065f207c44487cb082e3f3a0afc0c31ee6016c13b8fbd065e3f240af8fb5085a143e3c18fc4865f152c38783fa843b08747c942779bba030c7b9830704ee3eb2183c05b0a6a247410d85ae84ef030c7b982771ce637749318f8305ae3c540fe803700c614548c942779bba498c7c1805b060a099c2a780c50d7a268c7d68fb50a1a10dc6ee82671f5a153c3878f9305aa3dac1fd8fc881873c5401f8f8301863ed493285a30a8e3af47d6811d1f7a06ac73982ff009e268a0d5c153065d0476196804304d239cc171815300ca0c1c17e8f9300d206aa061cf15007e3e0c021811d01863ef41348e7305c6056418382fd1f2601a478a8f93076239cc13b8fcb078a35fc5558065043e45c47d6430784d239cc39b88a90fa20f2c7e58f9300d243b2061cf15007e3e0c08e830707be39cc17f804f01850f7e31e808905c6056429381fd15da2ac417e8228860f18f478a811d0086140c2a785351ce63eb4171815903fa373c939881b1f92437c79e835b05fa1adc7c98aa906da356208ec145023a3ef4183854f0a6a39cc7d6832f83fa01946bf8fca860f04747de83071ce60bfc09992ca860f05142e0804301120b8c29381fd02da0004313881b1f8a437c292411d828a17042a582691ce605b417180550c4e095c7e28fad0e060cbc49c41118a263e4a034c20103f63ef42fc8f14807f377401f8fad022239cc0348fa104ce143c7e0410f8f263ed2085c5a101831e1c7e4406980d203047da406980d23b9c01f8fad0f1616c47e440c180d23b9c01f85a31f5901a601f8fad059a01a406081511f6a16847e4918310ce437c1c2821481830444739811d1d7a0124034834b008e00fc7d68079059a043c7da87931f820f7c060821510b20fa44b380cb0f221e547e2810b0e1a38441d38030818300fc7d681111ce6150c2d492190d4201241508ddd065e3f143868e21060e187c3428f931f7a17b431585191c220fdc06086eb14363d0c4c343df9f6a057e3c58fc8821f0444739811d1d7a0124034803f1f5a0b342d081611f921ca48c1886721be149410a8fc5064e163c08780cb140104760348709007e3eb4166832d257a05240668859005a21942bc918302bd044601f8fad007204447d0850f1f821cd429185210a3a3ef47da90dd0b463ce477383df029a047475e45238a1e3f040888fa10e1200e4031803f1f5a0b344628ebd07be3b9c2d18fb502b228bc7318d6b1f9215cc2bb832723a23f121efc14d07bd143e01f8fad04ff1e1c3c9815f84fe3f22088c063007e3eb4166815f1f8204448c18d451f9216c477341118072219c43290df11b60444292850305533af43138fc482bf00e4031803f1f5a0b3429a815f0a1e3b9c1a58d4d1036206486f88650a4a0aa47e286cb0c4e488475e450f807e3eb42d185b11f6a28bc7e4415f807e3eb429a873500c60b340af8ee70b4616c47da8fc902b2149c8c18fbd10da17e49dd88211e2a359479c415f8a1e3ef4293815f1f69143e01f8fad0a6a1cd401c93bb1e7235ec1f3c7d11f250f7e1a5803f1f5a0b3438483df0a4a08547e283270a1e0f9c7e091d10a9a3f247da851d12850f9e03182cd0a460f9c43288da8a9b022401f8fad04ee0a8439a91d10a763f24762894306121484289c7d11f79143e2b9858f1cc63ed21efc06310b221844328821230635347e4851d04ff16847da411d808e0d2c16692bd019a047442c415f807e3eb42d18ee7059a499475e815f042716847e4415f8e5248ba01fc2770a1e09fc281803f1ce600e4288850b0a2a3ed47d08fbd24ca1c3c2fc8ebd1e2a054c3e88e7305423e4c18481fb07f635f47e4403f84fe143c3978071059a00fc7d080470a0a141c7da8fbd02be0f247c9821310ce0f4686f92511f95084e8c183df1f92169c773403f84fe0b3401f815f1f6a14347de85f91f961b3478a403f8a1e09fc281804f059a00fc7da850d1f7a084c1e485f91e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e4c0008fa11bba0bb4002807d1e7a25cc7e48f730e4e1c2427580b3118a22bc7da8ebd216e437c0ae8962800b3e4c0018e7305da140c00280031ce6019428180011f4215447de84e7115e42dc010cd4f1f950016739806500023e8401d8df7239e025a001c27100ee012c9e283470006002c0b982110a06150c0188145024a3eb40658ee700d646e4273400380ee4f141a387371c9a128c6ee91e91ee625247de804b1f2609c40008fa11e72482c1fa81f9074600c406580030a0615542a18fb51f5a01bc0028ee701a23af417086de800b00047d084e7115e22c445990b7106243646a9811f0b92192a001c04b04e201dc39b8e4d074600c49e28ddd23d23dcc4a48fbd00023e8492780c5024a19bc0018fad23024862001c4e50a0e18dc64e8d1904f23352000cddd000601640008e73000a3eb40108fc10e1e17e42a78fbd1f9600e47c1873723d20484434807705fe0b147268f731f6a3e4c062800b0556399c1d9850d1226346201cc005000600847e085f91f7a0004739854f0072002c48986371e7200fc7b9925f1f260b544b7403980423f040008e73006f0c140614035a2c23eb2010c09b0002010a002c0011ce63774133853701363f02000cddd00023f0401b8f7300423ce40028fad01060c1a002c00300023f0401b8f7324be3e4c6ee805900423ce46b98f8305b605cc2fc8fbd040209bc28a80391dce01ec72d80051d7a035c01a929d223620643028865232e0f2c0f5825b22b900e601b8f7300023f046ee800300b2008479c8d731f0617e47de851524be3e4c16d8201145a0534952886c8043000c0008fc10bf23ef401b8f7324be3e4c10080890352089c0108fad0c6e244c1158f8305f20bb45b74021800600047e085f9006e3dcc92f80890352089c7de8f93040201646ee830704ae16bc0108f831f960b6c2b583ab172a212c0d34037800601640008fc1006e3eb412b80ea806f0b8c00185f91f7a145403284e5007200dc79c891303ee1b4201bc03f1f06000c0008fc10bf23ef487c8f931f961c1c01c8d7707660b9c94340018006026c28180011f0602d47d687211f96043c2a28fbd006e3dcc175845b11ea08040fb88f71f263ce488a808107ca0cdc8754037800203247c140018002208447e82df0136140c7e586fb25290006061809b0a06275c75e800300020ef425680368003026c2818f9305e6000475e81471f061c8c0a889d6828f026c28180b51f5a01946ba80c91ee5000604d8503028e02d400041478e8a02247c98f83062226f47b9811d818e00da049cf391cb63b9a000c0c91f5a3e4c3c38fc90e420bcc04d874501123dcc18980391e7a3b9c0a6809300023ed42a28fbc81930bc405a8fad0e4209c404d850300061c5c0a38f9301923af401a8153223d03267d687210136140c08e8f39019220e47de411d85e2000c72d8ee7029a0474000cfad0e42026c28182010002054641088fd0f1e3f2a0a3c2f50f3503b672d8ebc816b02d404d40c98bf2000a04dc0030bf2026a061c03f1ee5026e04d83fd0e8a1f5204dc09b00063f2c37d8f9301923dcc13780c30bf20c0417a8fbd1ce63e0c29592950f0e23dc47d88fd1f92219486c88211a8a275c7738ebd0b62396c50f89130c9103267c98003007e3e0c2fc80ed05f639cc01c8147000637747de81511e7201840fb8d7501920aa20a8c27100b205cc6a4820f01020f940f380310d4615c48ae414781da03ac00182fb1ce614ac08ec5f91f7903b601f8f8301da39cc00181470bf2026c0018fbd023a3ce485a8d4924fa02041f290eb0d4617dc367414783da116c21591c91f59047629581f716d503b6001886901d700fc7c1409b80060b2c04d8f9301863dcc17582d31ce621a47c140c38e2e1e6a04dc2cb0006016417982e905ba39cc7b98f8313fa1c5c0ce829c80d30b2c177821c801f43ec7c1400380063b9c007805b9f821e4c7da87870699000e0078fc100b6000c021ce730a92043a001c05b0a06000c7b9800f1f820b9478a80431a9a206c86f809b1f9501763c68fc080b7000c7b9800f1f82016c739805f0f1a3f143138ebd1aea1e4c3c385171f6a3f242d08fac80b7013c02e805b1d79017617286ff02920334196802d0f1a15cc9168fc480b7189c01bc78d1f89000e0078fc11e2a1c5c001803d006e3af4739805b1f06351443688b500ba3eb41dc8fb50a9223fa02dc71700b6377417b8077018e45cc7e2873d0185000e38b805b022e37740018e7300d20bdc03b887122e63eb439e8fc901d6140c77d8ebd018e143a075c2f721c618b4468933c80d3000c7398717001e3f047c18d4510ce21b441388b500ba3eb41dc8fb50a920e6c87188ff1f8a15cc75e8149019a03b202ec00f1f821c5c6ee89950e760302001c71700b6003c7e08f151bba0534178805d03f607bc0fe8f931e723ef40018f831a8a21b44108529280e3ed428185170b0e167c7d6400387ca0bd49378081058222a47d683470e36145c001405d80ba01a47d680b58a66043a034c05d0a060bc49598819222a017c8f8405d85e24acc40c91151c263e0c6ee90e300aa3eb43c683b91f8a162c7da40558436308a007cf151bba0174773800f1f5a099c7398037029a01547c1803f05ae3dcc02d830701063ce40f781711af635947c9881b060620d48fc924080ab37741338e73029a) (ReplayFast.packedGroup 6 0x147d680031f0616c44d78fc8800b00847b9826f00063e0c16d806300023e8401d88dd1aa2465c79c83470796003c45b8823000a026404b8f1503da051402b81730086289c0a14043829a3b9a007c003001d00fe87d8fac805b3e0c7e4835124910086075800380023e8400182cb05fe0be417e8e731ee63e4c01d80210a16148428e8fad1f7a3ed48b885a31e723b9c0fa803f256500860108f1500023e8400182f91ee61c2417f8e7300760bf47c982cb04e200b47d68065118a3af4024881b216e437c6a98885042a010c2b98fc5064e01448e892731f9101260008fa1007635344fc8092808700047d0800305f23dcc38482ff1ce600b47d68065118a3af401d82fd1f260b2c44282151f8a0c9c2c791d114463f244078ee6805b00047d0800305fe39cc01d82fd1f260be47b982cb005a00fe1e8881a805b008478a80011f42000c17f8e7300760bf47c982f91ee60b2c1388d4d13f23b9c79c85a31cb63ed436f8ebc804300047d0800305fe39cc01d82fd1f260be47b982cb03f600b4430882125663b9c0028fad0b463ed4028851d0dc9001628587be8007010c7b98021007e001473980011f42000c78a814d05c63b9c2d18fad0a161f1a021c021000a39cc6ee8153029a3af4773805300fa45ea016c2e71159008601680051ce600047d080031e2a01140218ee700be0084455882325660254176852102210086021803f005a001473980031e2a1cdc0008fa100923f1476280210a0615447c982290dca0bb45528f731276058a024c0051ce6010c773805f005a000c78a80011f4237743808fcb09ae352c6bf857b0a163dcc75e8fad00a602148bd4043807e00b40028e7300023e840018f15008a168c7d6850b00ca010a01fc02d000a39cc0008fa100063c540228ddd1f6a147402880491f261b947b982ed00c201f479e92cb22f63f2401f805324e605b47d68aa50a7e08a2030cfb5000a01440248f931ce60bb400180011f421474016816b15da2a94336822880a33ed40ac8e728093001473990f91e7201840008fa10a3a00b40018f15008a010e04a881b007342dc6a58fca805b001473980031e2a07ec0f78f9321f23ce2002c0011f42000c78a80450e6e37748f48f73000a3af401c8ee700863b9c75e8fb5029600047d08579019a1c2419693e902d200b441482e1114a3e4c6ab83c90a323ef2021c5551d8a3f1419980011f4215ec02293e9105621841428fca80731cdc79e8fc90f163ed42aa8ec50a1d00160008fa11bba47a47b9870900ee4f1439b8e4d09460f2c0018f15009200e40028f3d06aa056c2a08ff1249e02fc7d685030aae070c7de8f3900de010a01cc5551bc50016773804900ee1cdc72680031f6a00e40028fad2432150c062842b238d001679c806700023e846ee91e91ee61c2439b8e4d079601dc0018f1509ca14140218fbd0aae24f4002404392262462002cddd23d23dcc0018f151f2600147e54039809200047d08ddd23d23dcc39b8e4d00ee000c78a90f91f264ad47d6850500023e8417091b6800b00047d0850505c20ca2001c73704e200040018605000a39cc4a480771c9a012c90c8fbd278a128c489820d0422351c4e790810cf217ea002c0391f6a00047d08ddd011200ec28e80431e7201840028f7324be25cc7c9807d1f9607d46fb8705012a206c85b84d30aee15e47e2893b1d7900160218f3900723ed402880051f2501460008fa10a3a00ec0368fca808700e47da873704e200047d08ddd02e643e40408de51f2625cc1a382ed1ee6010c7d691711f7a08040288ee71cb6135475e405180023e8428e803b00be053c19c80991d7a206402883e923aa00c2021cddd010225cc7b990f91f260bb40008fa100723ed428e803b011209c403281551bee025c161881a8073000c0008fa1008639cc01c85510a763ef47d6891300ca43e47c982ed14123f2a01cc0431ce6000c302873700023e846ee8ec518463f147d6850b00723ef47e5809b1e7202cc7b9925f12e63e4c03e82ed00d63b9a059c0011f4200ec1f3806d93f20b9c036409b8e6e00e47de8fcb008639cc0008fa1000618146118fad0a163b146ee90f901021f2c7c9897305da3dcc1d98d55190900e60218e7300023e84001860518463eb428587371d8a3f141388ddd122643e40408f9312e600e417682011ee63b9c9ee80ec8087000c30289490aaa48647de800b1225000e0018043013639cc2aa8868813700047d090f91e72008445390d90fa23ef429081f70c9100860008fa10fa200847de404380023e84001925f1ee6011c87c8f39008639cc43485030a863eb403784e7115e42dc31c8fca8087000c92f8f731f6a00160008fa10a3a011c87c8f390f9a1f447e78fbd0d563f2c0fb864c800700047d08f93000639cc002804301363ed46fb851d05da05ac576409b80863b9c00280031ce600e67c980011f423774176809b1f5a021470c89730b3a3dcc01c85210bea3ef204dc7371d8a3f14035c0011f42142c01d8d4d1036206486f91152802469c7b9929b1f91010e00280031ce63e4c39b80011f42377403e8f3d259625cc7e482ed1ee600fc7da85a31d8a3eb47e2850b00ca1c9ca00911709d500fe0008fa10a3a05648684005800639cc7c98ddd0a0600147d6808512e60bb47b9803980023e849578fca800b000c73980650a06)) (q (ReplayFast.packedGroup 6 0x22bc15690b71a9e3a020d5c00b009618dc4d1836119f90196802902f204e3a2403282011015057e0af8e9705a23f8a0afc2cf05b639ea0aecfd705ce40020adc05724810566240824a82a71cdc39a8f7b02a61f340a787351f120b6c736415588ae428a0a9c7cd029e1d2c39987370e621cd40aa8ffd2032405c80d82e10f321e2c3c18fd52026405435e839b018e0eac80681531d91055616a82cd207a40fc8208fe10f161e0c3cc86bd206e40ec1d5839b018e40c476681538e0a20b44069416829f1d2c3a4814f27c6324a0a7c1590e961d243f887370e621cd43a2815b0fee0a9434e814f190a326c0ae81550b821b043e8866b02a610345b5415d8ec21d943ef848318e1056e3a5874902b60e0c638415b8e961d2464f81590e961d243f887370e621d1484e8c9b0b8e1a1c737878302a905663a587490fe2056c64f869102b1056e3a5874907064c4c63841558f2e055436b4159920a224c5358383193642746384155871a1bc45764153a0ae410c7b5900a82a319ac34f414d8e921d2c645814d071234820a7c69d0bb247ea0a6c7490e6e1cc40a78a93029a33aa0a7c7490e621ccc3fc8cc30e96322c9d38d07257e09e40008f6f0fc63dd20a6c7490e960dcc645414b87ae34a430786152071051e18287a482870bdc4fe40358eb2018a00dc01b0069008600d80208277006c7584135803627da090c01b0d19047600d89468223006c72d410f80363aa2053c01b014d042e00d8e1081db006c47940eb80361ae206bc01b0d7d032e00d8d608193006c59840c380362a6a060c01b151d02fe00d8a8a816b006c54040b3803629e2057c01b0ef9027600d898a8137006c52940998036291a04ac01b1465024e00d8a26810b006c4ff407d803627ea03cc01b0f7501be00d89e480db006c4f0406b80362762034c01b13a9018e00d86f88063006c018406188ce254200dc6eb03c2006c185405f886e1f6a02ec1010d4a04c472b405b92364d2a028c4990591012648d89b28087246c83d86990086094a023c1a92259011683d891b23de010e98b8976807f129c6dd403b851643d201cc5e70ca61a8427c86ce806f0ac494f403593b238e2016d1c907dd008609d813500622a3c4ac400f82e2019c3ff400380ce0334276400180063f040008fa1001e146c7da850902163eb2007c0031f821e1c7e487931f6a169c0018fc1006a3ef401087931f6a14e47d6872100023e840168e730076003c93b8ee6806b000c7e087871f92000c000802d004218f42b185a10abd00b6007802100063f040168fb50aa614f47de8fad006a23d47e54035804200b47da853d1f5a00d46298f82806b003c0008fa100063f0437e80370f0e1e4c7e48fb50b4200d40008fa1000642b47e0403780023e840018fc100823af40238f7305ee0472007c0031f82003c7e280c10596000c7e08ddd05e20b6417282ef1ce63e0c7b98f93009a0f1c1634021804239cc01b800305e23f0201bc0031f8200e401b810e8073010c7d680011f420084739803b00063f0447e8821007200fc7da403980023e840108e73007623f4410804300723eb2021c0011f4200847398003275a3f0201fc5291dce16c43c2403780023e840018fc10dfa45843a380371f5900e62d18d4d1dcd00de0018fc10e3a084a010c043006e3e0c03b804523b23c5401f80211f5a000c7e080011f4216b401c88f8808b00fc0018fc100423eb401b8f83000201147d04043807e000c7e080211f5a00dc7c180011f42010c022c2f71ee6198c2d640439f7a00fc0018fc100423eb439080011f4228ec00583451e2900fe0018fc1007e0b947b9403f806e3e0c03b80031f82000402682ef00d23e4c4348602806f000c7e082d900423eb401b92311dcd00de001805a805b000c3404021800609fc7e0400f80060172002c6ef0ee5000e0018f83018600847de87d1000a39cc0108fbd22ea3ce40168f1502e200047d08045001e3e4c0f889171f9500b60028e7300423ef48ba8f390aae003c01680031f06497c7c983f7079e0b546454021800a39cc01680211f5a34f4137800f00063e0c0008fa10c7a00fc78a925f006e3f2c30286370e0a44d403a8173042222bc4ea90b7008500fe0028e73005a00847d6800f00063e0c000803f1f41010ea0b8ebc807f02747e540379f26000c7c180051ce600b40108fad0e5e34f435e847b001e20e479c80af1a8e48546ce40218e221cd4509400f805a00047d08503001e3ef42838fad0e6a008494c8f72805b00147398003006e3e0a007c503000a39cc0108f73009a003c7d680790e6a4f3c062400f80063e0c3e88f9300423dcc28180011f4214147da82d500060014739804d13461c441fd83511f063e4c8ba8f39079e0fdc1b08c7a800b000c7c182d700023e840018f83001e001478a81fd00c628447e54005800a3e4c0018f8324be030a007c111000b000c7c1806300023e8401d82db001e00144368821116a35e404c8fbd03ea3ce48b8803e801f00047d0803b00063e0c28585210a3a3eb47de8fb522e2168c79c8d7b1dcd00160018f8300023e8401d800f1dce00146bd8f38800b000c7c1806305b600047d0803b001e02240028fad005a16846fb809710320fa47da8ee700423dcc8b880831f7a010c78a896d0d9623aa021c26f00063e0c02b81730062032c1a58966801f) (q (ReplayFast.packedGroup 6 0x130479440c585c2078406289c104ae16244d0425785c203144e082d303c208bc12b81bb093a26ea062c2d31e5e0b844e8868f018a0b063f982d8818b0b4c79782e113a2031444d88931215031617089a105a63cbc4e881e10fe6123c06282ed0f5626ec0e4842b094a492c4da8467058224c4156840b06ea269c6c789b0858326844dd81c9028a0b02169c2e127c6270479782d313a10bc69f189c085df1fd426542ed8d2a130c25f87b111962502174d353215603bc9ca8268825304a417442eba7160b7c174c12300610b96253808504b90b8e1c18a3085c34cbc0f0cf2f03c2266c4b882e10d0e265c9f1909d131a25f49aa838112550b86797899b05c21fbc06242e185c23cbc4cd868f0f6226249b487f9131a0b644ba92c1071a24aa170cf2f0fde266a032c2df094a097484081d30cf603ac03282c885bf04a49c242d989861304166c22f1e51031634784c3097e185c062881108924d5a0f0c2cd035e07844d081b11376129471b42d58986130435882d911c6111c44741e183c20b340d781b127c60b844a981af03620b8c34782dd0d0e0b544f39355071a24da16ac1a905be0b5412e42df8d1e06bc0d882e305ba1a1c2528a6d26aa0b7a171cd970352276c52b82d524a90b860d489df14ce12947f742d5890a4d4c16a807c85bf08c40d881a9071a253c4b084a5020e1a9412e82db85b616f216ec467081a0b6626184c1054e112479442d580fe12f425f8f970bf23e9a166c2cd03c2254c16a42cd83c20b5416682d9097e130c34786191022239c35a86b10d0e0b7434784bf0986186440889211bbe26cc1318a3c85bb279c4ef93390ba624da16dc5eb01250b660f0868f097e130c30c881111ce1ad449082d7891e1e2c3f442d5897e130c34786191022239c9f189c112160b4e34389c9059f42741c189aa859b12fc261868f0c32233c42b91ee83c33cbc0f089d0859301ac123409b82fa06840c782070352026a0f0cf2f059227b40f093e3150d0b267978d9714c2085453982c7890a129409d42158d2a12543d881b1042a100c1c98882858b1f3c3ee42c3883e3972160c9a1126226ec352813112190ab63f984ae8557130c2608695111d031626184bf0189083e34a849b041e1e9a12bc69504ad0aa6461884d14890a8e116822f053b24c44e086f51341095e26184bf04ad0a06140821a853315a48e085e7046e08d414281cf09f64be2142c06d006213842fe4281846a08dc25e84bf1c52386c27d827f89c200c2137c9cd0f6209ba13ec21304ef183c4bb42718f7a031a062c0c524f109be96089ba83c31a5c0f084b9278509a60c380be84cf130c260869525a2250212dc48f1e4907761ce81dc84af031446486188457036c859410b89b236bc3b68da90215087625e84c10f061e2c2be4215898612fc3d8861c842708bc26184c10cee215c129421189de228c777420f90a620440f0408b8176022a106d187139108060be822882cb02e40b241fd817208920fac4ef1c5d07be53e895526aa27020f0c4c3097e06bc30c41ab8d464be20adc08d081e082a0a9c39d0531053e25182af06be044c22e83fd1c0905360358600829715a424293df020e08c43428a17015e3b542f58063012a46cc77a84fd0061051e01988cd12f5006e118801a818f1a8411886530bce18c400dc4fb238215c400d40c58982130c43a407389464d72038d3f90bf6164c2f4876700c501960758edd01b1013e0c380ea808311dc6e540338d0e1d4a005c00b02a61f343e5814f0e921d2c39987370e621cd40198041200a1e2c3c18fff2006180c1cd82ad1cfe0b8c7e8404186e60e2402782e105da01c40328e8b0082397a038d02720523c747eb878b0f060fc480f9025055a403a032c60b00e6019478c80411fb5019635e8d3d009a11ec06283c308ae24042178cf2809f40bc804878b0f060b848108fc5009e3f72019c00b0f9a1f2c0a787490e661cc401982d5059a41547f4878b0f0641247e2804f855a180a019c15300e2002c3e687cb029e1d243a587330e6e1cc439a806505ae0b340198f1f1d2e41347f1904f0f161e0c35e8799208a412c1d588d5055a40ca019c373231e22bc85b80330dc63a6c74e8e610f161e0c6a58e951d320ab474040338c1601cc01990531fce1e2c82381471bc63bf477d8ece8067463c45790b7006603140f6880a806700cc31c804e80e701cc03a83610c6e33f2027c04d009e3f7a032c2d5029d01061da885e8017053c02082d500ca054c02087cd0f96053c3a4874b0e6e1cc4005807105ae0b3474b8e9b1d3a1b8c8c7878b0f061e640ad88af1d2a3a641d58907055a20b4740400b80ca01040a987cd0f96053c3a4874b0e661cdc398873500160fdc31b814d02960a8c7a78f510c161e2c0d58f4c80cb01040a987cd0f96053c3a4874b0e661cdc398873505aa414482a837305ae1e2c74f9049001606ac3068f528083054c3e687cb029e1d243a587330e6e1cc439a8041205640bc804878b06e60bb48108e8d0356002c3068f4a8083054c3e687cb029e1d243a587330e6e1cc439a871b03c2010400583f7029a0f4c1b98f491e8e1e2c30581ab1e89010603282ed1d0a3a2c30582e10f161e0c73b8e831d0e0ab40638e811cb21c140208ee1081221720f0d001200e40141b9860b0f161e0c7ff9003035639fc171915f1fa2) (ReplayFast.packedGroup 6 0x31c54c93e305822a1a109c6a50262176c8da40c7818e08cc79793e3150e001c10e899b08d6123c34587f11e4a298410984af07060ddc2038a3114a2424453942139e5e4f8c54380070d1611ac1168895112e0aac4228a9d047e083e0be8e38818f3cbc0638a9d0d4208744cd93e3150e27b434c86530bce38e40be820f25f218d427787bd152229cc2039125035a39f42958f2b0f923cca107c5e71e5e08749f18a87000e1a642478239097a06a475082130b961a2c122896a818f3cbc10e899b27c62a1c00389ed0d3208e424784bd018e083c0d7868b0c7a190c54c8a910ad208ac2eb84d90ce6362c23f84b31e59087679793e3150e087454c82c1a13a0b8a151c5e724b5087679793e3150e001c15184c1098608b4345888f0582123c44689250fd222f410e42c19e5e4f8c3f88a8685473cbc34c869513da2a7496d8dfd12d6294479793e306ea2a1a14ec17d1cb909f62b48da084df1dbc3f042658caa0a62122c27f153106ae35084f90d9e18dc9af92dc802309140d08011022201f403f81aa84bf030412e42158d4601bc13240c7835e084a003cf2f018e2744003863d090a4f8c3ee8a870fda00d454e825f133609bc0c781a103462984496821513da29cc3528093239909be79780c726a6274212fc0c71e5e4cbc4e8420d8bae36ba063c20d018e1a1c4e493e3059e2702106c7ef018e09f44e6868f04de268412f85d3041a1acc471891b136625044d88dc7137509f6063826f1342097c2e9820d1bfa2c5c4d8892f138109be12f85d30986130411786931e361aca12fc0c71262130c25f825f139a09f44d0829d04c609bc4d88ec70ef606a46fc427d818e001c12f89cd0d22031212fc691018e083426184c125b62684117849b10ea247c47287e91ade26c40f08a6b13910836063897104be031c498827d0d22001c32089cd0bce19144e2863d0986130435084ef0bba459c3de89bb092a025c48f820d0d0e21d422582a3080e18ca12fc0c712e209f434880070c8227342f38645138a18f412f89a1273a26ec24a91670f561f9c49288930066083213ec0c70fe60bc212fc0c7000e19044e68645138a126c348863d0d4213bc9ba92f90d5206a4109424da6fa361a0a6c4fb277d031e0038691018e18f401a84850fc21d843ee87ed265e266431f8993045605344cb422b89b24f7c2eb821180e213c42ac414d897a130434385c71d1e29aa063c6410c8a07b424287dd0fda4f8c31e8211006a053453f86a505a6123c3488467081a0a0c8cc889b0ef6224c5258a6b02962a5201ac4850fc208c42f380c7007247049cf87b50069084624287e12156036c108862725b22a32108c22f090a1f843b087dd0fda1a4426184c126ea084452f8d8d152a1a1c2e388d684234f8c3ee87ed26ea29fc24d822f0d22130c2608467081a0a0c4a889032332225453781a90eea1dec83d891b111e292c50286290d0e045c3d58a95214a13649ef85d7057a01c20f7c5fb273e138a0eec4d90bc24fe42ca41bf818e006c9b993be829b25d432089ea818b130c260822f25a2126c13e40978fce1fa43d587750421004635185e70462097c72b91e700dd003624092f2800f0b140ee80c505c2001c4cc8485002227ac24d800d152a1fbc04b8965267209340808a7f0346297c753889b11261ad42e085690ce61734546400d8d221a1c00682c114fd025e4cc89eb0d2212f425f87ef0ba61d0435a8a4b11c623a40a5907b123622ec33c91ef140a16144bb93490a5a06a408b8a6f0f561dd454690a52366136415d814c8023031400382c503ba1fbc1798a950d220044471891b1ade098c52540118022010453f401185de01744b24007a7c6001a006c22f0d2212f426184c10d0e0b3444787ed117a4ccc3b0822b0b05001e17082c503ba031417681ef0f02123c3f98691097a1304003800d0d0e1ab447288bf0afa1d842f9400d932e1ad4477912b102e0a0c52e4007891e05f41188007132e179c8958a5d081a3a9c44a88991236210431482070f5606a435091c10c7615c427d806a800f1fcc34886870b92170c16c800712560b744ba40078d221fcc16c86d90022003400386d30d6239c416a88e7080e104442087b31222208c41e8097037e08120f7c2c503ba07bc53e82f38d0e121434884bd09821fbc2e386ad11ca22fc751857c83df0774855857303ba07bc084838514410bb69a981dc85c34cbc0ee42c583ba031416242dd8d4603ba162cf2f153a0b146f8899b1e5e0ff416e8a61141a2a1c203841114e6282c1ce8d5b05c50b76797840d08062a1c9408a72858b42ac9a984bf058a006c7d342c5848a17e425e82c51f0d03be098825f1cae4e54077806e85a7365c52f42cd8986130411786931e510a062f387e10ca6117a0eec1dd1e5e1fbc4e841dd818a273479789d1097a12fc0ee868713920b3414086510caa27144b885cf0a5a1ad445c88e6859b24c479789d103ba1a1c4e480c5139a12f413fc21b023a08dc11a8dcd025a09fa12bc133023907863ba81330ebd07760ee81e11381077679789d10d220b044d080c5139a130c2608e711e520b541fe825712e20b7420389b503ba26ea12bc6a3039620146d883d31375078679789d10d22130c26081e109420b344d041e18ff203144e684bf03c208bc7198e4913421884312826083c33cbc4e886910986)))) (q (q (ReplayFast.packedGroup 6 0x179c10e84df0bf50e6e18585f286cb17b43cf4363a5ba4efa1aac433050e02941b2435188ce255a00dc5e700364efa0acc1cf02b1041607a8104869b0e8c6dd41bf8ca6179c0df434b83ea34c21a2c4fb1ee100d632980348677197427b433989f618da068c0310cbe13dc3e280d082b3071401840d18cba00c40539358802312043298159002241d203fc65f02a64e240e58f71134a01fc01880d102b10cde3d58e0b06c10c0e1438dd7212d05d63fc8036800b05d42f986e100090c069f1803685cb12b42f942e18fb21f4c166c76700f105ee3768062806f033c01b93130605055e53a84ba806f033c01b82cc820b041401840bd84c633da01bc0cf0ba60e343f78037019e30343489381199e02f484e8d36817b1a443f78037181a1a2435988e5108a033c9c08ccf05c2055c0a384b1211a344c220817d22061dd418d8483086e37a41e18457073e02541b14037819e0c0c01b838d019d00de0ab8301010a1a44167831b019e174c62f8d3709361a1c535910311c604e43ba907b1236094c12a81a9022e0b947218f77087e00dc22b82b321560414018818702f64b749e780bd184506560ca843723da0cec12343018602033a134d353032609a4855432f9076004a0abc0cf02ae0c0a194d1b30181099e242823104cd05e60bc912082af033c0ab82cd871a34ea0abc0cf071a033c172830117521a442e987ef059a3034131868918be1acc0ab88e2859b1fbc06785d317520c0418d82cf1a6e00cc471887d059a317c118831b094e36ec1c88d370d0e2ea41948d13065e0cc469243338d121a1c60943318272278c0904209811a103c104432f8fde129c24a85df08061dd40a0890f23420d9a194c7ef094e0c6c8488d250bbe1dd40a0890f06330d9c0f3c08103cd0c2e3b7876900c5063620d8287073a06346ce430788523622182c687153d06361df8e3d033e0c740c6803086070e1418142e5871a0e2c64b4085894e0c6c2408153060a0b9404280b520f24202182c18720e90c0e1c68cce86030de41c68cf685ff11bc12042fd919a383203ac07503d50bee23a90a682a7120495040cb887a42a200bc47b2716032c0a9400f802e3afa003c007001d000e003800285f3001c4034013800e004a17bc0070ffd0bd600386da85e7001c40142f18b0a3012176c2190bd6025209dc48102750b8e2b88fea83cf37ac84881e685c3014467b42d9880e36da16bc361198e0abc63a42cda0f6390c71a84a31a49055e83d891b1c6a3ddc1578d24829324cc0a4815725f905463fb815082234d4c08890aa84d303d413440cf819e1fb49498b01059a2cb43f880ce859b11e406787ed06da4b34587426785b6043a0d2c47f034a024c08740cf819e2b7c166869104cd0b360678adf059a099e59d8ee3165a0ddc13342d582ee0b52169d353030e42ac9ca82e501ee02d2166c0cf15be0b4c1668b3685ab02040f342d385a6427458042d385a60e0c59642d38ff20b4c2688b37019e2b7c166ca6b059a238a169cb01019e2b7c1b68266859b246c6b7826784c62c3a0dbc49b045e41ec48d83d51115033e0678b0f036e0ddc59641b7819e2c3c3bd8e030ff24a049788b25035a2ad2067c0cf16020e0c1bf8b2d05a62bc2067c0cf1636099c16b849f059a12dc59d40cf84ce033c5808383141a2cb2067c267046242443d48b25165a033c1c4840715e206dc55a42c1873a106c702426785822cb416a826716360b0416bcb2d019e0e241ff8af1254e2c92133c2c1165a099c16ac3831601099e1608b2d1596099c1c48af085832b2c1698af125c61fec59d82c106fe2c02169c49f10d50b3e18d8d9e859b127c34c831b1b3e390c59b82c591c629aa160c6890e8617042e385cd166e2ccc3b885691b5d0aae52d8a6a84cf11ec18d92a7050e425c59290f501b61dc459b810923ba2cb2084c68b093624fc8f993b0819f0d1c246838907062bc458092a706362c940678b1b050e425c06d810908f643d4565893f0ee22cda084c38316020c6c1c48af1068e4a9c59280cf1636425c34c81b702122ad459b858520f6238c1338a6b167506de143819508660f12067c699091a08bc2338393233228ac4818777112a06dc83d888b019e2812133c377161e0e2457892a7164a254423382a51635033e067811f10660c62126c4591c01091605b816683fb02dc11240c789061f82062c66703f9025e31e824c800f4f8c0638691048a001c34484c309824e4447286b30b8208b4794863d123e099c06282ab131a3ab43228a7f14ee179c9ce8a67092a025a133c267018b0aac0638691048a001c34484c309824e4447286b30b8208b4794863d10a2247c4ef9349018a28148f789770eea29fc08b81a90f560932133c2672582031c3488245000e1a2426184c12722239435982ab0ba62552155c0c70d2209140038689098613049c888e50d66247c16b42678556031c3488245000e1a2426184c127222394359891f05ae031c3488245000e1a2426184c12722239435985c1045a3ca431e891f14ce255424a82670b9e29fc04b8a768557031c3488245000e1a2426184c12722239435985c10556213448f86a51d8e04c439684870fd21dd42dd8571016a02ac3c480db01f64ec49ea8a208557001c0638689045a130c26086910ced09163f780c684730e943cf421d8f721ed403140c79e5e) (ReplayFast.packedGroup 6 0x145c26a88e5108a083c28cc3831771145e9cd8513919a1352285c693005e29ac273c48d0d26238c47288ef20f6211440b858520e20a0c0d484e70a26142c286c38317bd142e3de8517241500be3498a6b0d26238c472907b108a161426184a30f7a00bc50281171bb6142a017c8e30a1a0e74017451787fa107c515846917b907e60fc84d58d2229aa0fcc8ef102e238c48d81f900f6145c247828309aa2ef434887e902660e243ba90bf220e2eda28bc8e5108a07e4283868707ea0b7228ac41f013907e6283807b0d26145c53541f388d614540f98a2b108607e474945178d260c6c47188e511de41ec48d8845102e161428b848d20e2095414181a909ce045c2b78bf71c863f947bb897706b21eac02388d923920c2c28f45178d26238c83d858511ca21143438517180235741fa8d048a2f37fc4714515a0e611ac0f981ff1455144e24682830a1f0e0c5ee450d91de205c472884511c641ec34384cb09ce41c2285cbe106fe2f4a284c351177d0fc609983f08a0f4cdc03d4505826615ba281c6910e561f9227ccce31aba2fc21a0c4ef008d0c7e22b9126852b01a4185834306820c7c4e1829500c501ee9f1807a808f246c83d86a126ee47bc4bb867f008d122e2458abe83e307c431144f78b9a3042168c05905a1105e4e18416875300541d443e58fe60f9200dc65300350636240818c874b194c1d2422b8cca08aa156c48f055907ce34481f2820b120408244f584624702278c43f217513b63f9857e89bf07bc18042398f6e08e225bc31b0cad0c36251830c815b051405643bf8d4216fa0dec6a11f0103be246890281db12346f0409d88f603b203dc1bd01de027403d85cd06ee33ea03dc035013a170432d84b709be179c49a91671d4201ec3de847f077e4e9a26fc1bd01de04c40f784de89d70ddc5c544e98b9a2eb226fc38d262910be83981ff1abd0a3e344846b054d025e349891f10a223944bb934923de281435887ab0eea06a408b809681df027407781bd18ba1fbc2e693751a6106f62e3809c81df1a8c2e985c10b8e2cac2e68d31026213bc2178e090b6e1ce432889f2813b1fbc07781bf013a03bc2468693051e181419786b325fa238c47288ef022e41ec422881704a606a40de8e6f07ca38d414184e70eea1eac5f584df17d90cbe344868717e106f62468693171625fc5a1868707ca1acc97e88e311ca23bc83d8845102e094c83993b11abe05c403381bd007a037419740ef813a0a3c0778c4116a61a1c24786910d6623944778845102e0a0c61c820f22562eea04ec28f170e03bc61e849b0d2233d434386b311c641ec129858519d2239442281a909361a1c36187ab22061dd40ef8117240213bc04e8cdf232a00d45f7428f86ee0a3a273c46b20e607c451544df9b0a0272147c0ef153e1a243438c5d037e302a04ed2011fca11fc20f839d238a47f41e0876b1a861cfc14787d524da027226bc0351695134e1c18ca8899305c400144c1974e161469144b3906e004a1f8c5dd1c110b765e08d5d189103be16e87f309a60b74077848f0d224e340f784b3160e2bd45868aa9080e11a426440ef8d4604c40778879091e1a4426084d717e22fb4343840707e22f6c359846914c50fc609888790d4603bc53588ef102e0fc425f44d78d221a2435984d591ca211410744c18d222d0c5c58b850d1211ac35988e511de211440b84c1276248ec1a880db07fa10145c1830316c9134e1bb82dc89a31a1c1c18be4860b101c6af42dd8fde0c1467a86870d221acc472884503de32ac5228bef05ba12cc584430589a212cc1828b2a89a31a8c0778da3060a302a265ca451aba32da261d3c71801083e107907289832dcc5228b42897f2fb41a88bea897b01a484b44b98bba12de21787b9129912ce0f7849d871a1272258c77b161912761bc83851955122e5228af48187030c1234489853e015c0298246877f433486783be88bf1f143e78634842b021c10a93da88b72b94577844b8d0e0fea224c77b1a2d111e2e68a9e885f13bc776842e8883438c520833e885f13bc3508e09244a21ba204c15908110ea600c8289075102b604380ad042b1d84711406f84ba075410a857100dd0b9e4d98b64820b453408242d1a45a1f82132c6a104c9057e7b3815f1d2a0b447ff415f85ce4ff20aec42f02be057221ec23510c510be0af8e84885b2a7c60d4339a2a601ec19c441b86861c5419e44178062041406c42e3863a0b8a204c65d1d490fee2e38a9e87ef12242458b0683df07bc1fac6a107e3194c7f285e723da0fa418584f50d9d0fbe1e987d485ef0bdc41241498d1205221f4c6530bce120c71c87e1213a4b121f3cc3903022d4a1f2c691261100fe18d803e87af1a9c1eb43df8ae201b42ff42999de20c2a0f7c0390ca61a840f784ef226e0f920f7c6a100720f9c32985e7006a0f7c14c8e3909061f840cd81ee87cf194c8bf87b507cb0c2c06343df8ca6179c75043d7951243da1eac23522ad09be241826e87a7120c3a4830b0fc10f462408031020a1e720efc69325f5075e0ef81d700610ece3dc83b287530ea437488a8879f123c47188ef23d6205c15643c9891e3a9a1e3c31b06790f0e3e783c2877f1f141e143bd891e12649eb406f83b601bc4e180d88127024c2f785ab277d0ee63a4874d00c50ed627c87b90c6d0ece3da839a874b)) (q (ReplayFast.packedGroup 6 0x239448d88451282148c2e4807b069642340be852705862a7c1f745278b920d2c0a38687153e098c66f434b8d0e2a7c1a5407b804a02f49f180370d0e1a4432086b111c6246c4a088e5108a01bc03d82dd18a20a76846841f0539148e3438ac515b22c7c6ae82330b8e2a7c58a90911611142e3d893228a0f26cc583442584c62a7c583435f8cca3cc20f3ccb1148a2fca05ec1e70d0e0094348842506be13042e380bd0c821ab4471891b136625041f740bd817a0db497b8cce89831a4434385c70982190403786ad18a213a67a088e28983317c4f48d2486bf10940f3802525821a4434385c70982190403786ad11c6246c4d98c3d0266083c617835f066f0abc19b8dda89af0aec05083088983171c348868718be126c9fd8a6b153e077c88187ab11c633dc08b877520f637fc8f78ccf0352385422ac37f192d10960f386f50d221a1c21285c714d62a7c471907b123611540378941266e30ea22ac5c70d0e2a7c3488025266e33bc2c28c42878b0a1c181845507890ea620f829323fa01e4060924a83cf079c1d486f50c821a3c34386b111c6246c4a092c113660fbe1318ce883cf0ea41198687004a1a441f78c0d0b8e0aac3598a9f199e239467b8845094e04bc760831b1aba0d740f38d1287df1bd41d4c0250d221a1c1d4864100de0fbc03d86b10556171c54f88e3185e30f448d8133128215bc62843ef8d0e01bc32086b111c6239448d884512824a040618d5d0b8e2a7c62387a918750ea6348868727c601ec62f82ab0b8e29ac54f8ccf11c633dc83d8dff0b0a34921a5c26317dd07d6097916f1d81028e09680a2818701bc4a08bbe80f730345e0806f89363b2a017c4971d9500960178507004a2e9c3f9802f0a0e00945d3806f03de2acc1c08b7c80df00bc012806f0d12135a037c025005e141c5d3807b026601bc234846b08ce2df45a58b9701fe142c09c80c323d901be03d8025005e141c5d3813306962e7c0fa8b5d00de07c20fac025005e141c5d38691079e242c359863d0b8207d4274434b80f60094017850703e72e9c099856f03e30e0c5be4025806a00920edc5cd0d690756208840d190d00960ea8025005e076c56481ef07022f920edc1d50fe600bc01281d500f6058413181ef15ba0e0461941d58a0e00940f7802f00f62cac66687ef18161a249b8884504c631743498097270100963f7802f00f600940978879069607c425388ed035207540ed83a918060c6c034835d21ae0a8484b896917f507c61a5846b0d12009403d84a7025e23b40ed81d510f200bc348848f1e4a14a41d4416188d61a24349848d03e61ac415381f1265900961a5807b005e1a442478025178a0fbc6018585080e25440d688530712110c23385231c0622045ea8bfb06361e2c1ec9097086a3e2c150816126310fbe017834b07de01ea249c4a30636120c28a843d034d0fbe3de84ab07330e245ea4025869601ec01780250732124c34486910a0e00bc0f984c112150e6624786891e4a0e641fa8c4a8733123c3448f2508d607cc4a886d509da34243d583fd1fca194c1f783e8804b123c3448f2507320094249c38318650096235868903e6009448543998d1214542b78c4b022e07cc970434b80f600bc2838c0b06963174253812f10f223b40ea81db0a4e0ea21a5cc0b0d1204cc35083990ade348c0d693ef092618f432285c106950e666058689199a11c42f386531c722b1c0be83988a5b3574688452b8b9a34c2294c31b217e01a486b8775212e46642038d088a4f348c24a8691063642fc03490d70eea425c3f48d111306247a012c8e3004a23ba291c46908d62f92260c8e320f613041c185228a4b174c9c040978b82025a291cc330b0a331224fcac91aba2c62037c4a7025e23b40ed81d510f20c6c034806f0906430c4af43f188d2119c57b402f80f6098c01743a98d4608cc2f386530d0a3a842fd91ed0e2642520dfc8ed03aa076c03488790466120c6dd833d075201ba017c02f037e141c5ac83f103de2a8c1c08b5087e306fc017807b0a0e171c5ac86871cde1dd41f8838307d22d421f9c50516ad028e051816a83f33a848bf41bf8fde00bc0fc850700f60fcc0df849e8a430dfc5b4451f87122d8a24fc8ef102e239442288e3093e2de45a0846b1abe0f3c273c3fd23be2dda24fca4507062d221f9c1f911c6246c4bb87ab26921dd483d8a05022e01ec6ff90bf06c2115c227836500770c6c48d89770f564d243ba907b140a045c8f781a9008e23648e4830b233600ec03143d785fe4e5c0c1817f000507e63498a6a81ab11ac1e7402f8fde171c01781f903de01ec06a83d7070a0e3461743d780f607e40f780d5070a01ec0fc81ef01aa127c43581ef0716306206ac6870d221acc4728845274a2b4406a838315b103562429334805f171c34386930d66238c48d93490eea41ec502811703f207bc03d86a707ae00bc855939523ee4edc06a8030805f139c01743d783f21a1c34986b311c61fe41a083d687d70abc9b083f3035235c41f540d581aa3e3a28ec4a32261146e3d583e483f300d40fc4517870630aa061cfe5018602bc18582bf06c1142e240831b01fe106a280c30d24050d7e1bf8c20864747443b9832306bd06860d0818f024a04ac018420f894608c4240831b01fe140205dc429055e02ec93541f98fde141c03d81f90a16) (q (ReplayFast.packedGroup 6 0x34dc01b80c125823192060c07b004a030423e8d1a8183123c348807b004a0f2444a837720f6246c67f825525ee045c66b833706fe328203ec3a927c601ec0608233094a0d7c25286410d2201ec075868918162fec1e48467081a226c1bb838d2332224c1978ac90eea1ad409785c109ee097410c807c81d7190418788e311ca23bc48d8845102e03ac1e48e7117f61eac6af89b303aa0e3427c84ab093d0306320869104b60b0c0be80c10d122f1460581af093639e470184110ef60464160832e81830304037830f0c46317212dc25b0d122f14605892d17f5096e060806f18ba096c62543a9a7c601ec01287ef1a6e0ccc609848f02c23c946328d1b046612941afc47f073a367420f8335a3da1d6c1e0833521a90d5e037830f09d231521a5c68900dd0cc61318cec8593098c67f41b1928206c428540f9864200c2075c52d181503060378bc480fb1994750407b8fde01ea032c2df00ca048c03e82c900d6114407c80eb01824c1a18fc31f13950c663ba8072861f1a3c75a430d893a4ada178c38318510a0e2e3828305550b1e029854081a7034c28e429d9b2a3302141c76525ad06361ae808106ae36ea0bbc3210a39056e2478282818704bc03240bd873a12941198dbb063a11ec6fd83a880f701ec1c6817700f61a1c05e80c30c8239c43d8815b031a11f41c18af8831b1a1c320890b11ca211473887b1031a2be45228ac2831b1a1c320890b11ca211473887ab031a0da4522848b06f60c3455d418d8d0e190448588ef102e39c43d584a9157a357c2088ae3061a4ada0adc07b018602f40ad83830d0e190473887b100de30b40c682631951056e03d838302b5079e14e91ec82b705dc1ce807b017a030c34386411ce21eac037818d02b64b04614418d8d0e0b1a061c0bd00f60094061844b031a0e0c3488cc714d6238c131907b0b0a30d2061c17700f60094061847d02ed056e186841f2405030e348815b0896030c289842f07062f9a0c6c3831961030e3438e7112161eac472884503ce0c340618be706f62f5a061cd5f148a104463a40bd82ee01ec2478687004a02f40c6864100de39c448591010f62238c3ba891b01864bdc28382dda1822b5a149c287078d030e343818d0c8239c43d8806f01862b5c2e3842481871a1c3208e710f62242c472884511c6246c24791010eea01bc16e838905260c6c01580c3183e11ac755824085272fb41498c7a85bb1a1c32082c7921601244714293886a0f120c6c0cf25ee1a440ad818c83f708642ff418d8d221a1c2e38a6b1cde2a7c4718775031a41ec2d281fb05e22f1a0fdc1611abe101c62b418d99de0c145f940bd82ee01ec3438025017a01bc0fd823121220a4c97b818d0712116a149c6870712171c183842c83f71a1c05e86411216239442288e312360e7423d838913660c1c20f82c323fa05f44948493179902f60fd8691136602f449241fb87120c1c28a8c8082ef01ec1c6807b091e1a1c01281770526190473891010f621dd40fd8b13058e171c54f8389160a4a2c57342c7891e44043ba8e710f561a4457b83f106d20a9c582837b07fa01cc57341fb8d0e190473887b100de07ec28b82c708d24b0465a42c78d0e123c88087751ce21eac34882a707fa10441c18687196a31b42e38a9f00e6329a0fdd2f70d0e190473887b10f5607ec2358bf70b8e2a7c1c48beb09562f3a0fdc48f0d0e190488087751ce21ec434882a7082207ec5fb8bcf2516171c54f8bea83f71a443438641091e0a9c2088e710f6244043ba890b11d222ec472884511c6246c0378929048207ec16382dd0b4a1ec44d98cdd0eea1eac320928b06be33842e387870a6214bc2ba861127210b7634385c7153e430463c42c78d0e311c60e85c7153e4a2c1f3429382ee1a4434380cf0b8e2a7c5358e6f19ca238c3ba813320f60e0c65e856f0636342c0158585189905de34883c902b7226c05ec89314d501ee01280bd27c600dc343806f02b605dc149803311c6246c4a0807b058e0e1466042c78be611fc3438025006e01bc14e8385185d0a766ce841f0eb643546eb407b804a02f49f1803702b605dc343806f052600cc471891b1282239442285c900f6130c14e834a82ef056c01280bd27c600dc3488687058e172401988e5108a132c0bb8385090a00cc471891b1282239c42088c70b921a1c0378641198230bc65b8a9f094a32ac3528141121e06a41048c6f1bb6067e3d587b707da186c2f2819e858f1a1c037829395f62b641b682631611067e3f087dd0dba1f0c9cf830e82ef2114343806f06960b720adc687004a02f49f1803700de190434883ef0462120419885c90066238c48d894102b605dc2608a9f19d20c6c2538141121e36f40cf826f015d067e18d831882ef1204118841f073a42440cf829302ee12946fd807921de492c04081d3138636720bbca9f1879056e01280bd27c600dc34886410d0e01bc1f783310066238c48d89410b9208c40ad84c1153e33a418d84a70282243c09c8dbb140605dc8ad803082b702f49f18025006e1a44320868700de0fbc19882c70066239c42085c9090208c4343803700de19046248a9f187a0c6c251935321e609bc0be80af02b64a2c61043318d0e2b642e386ad11c6246c4a089b3163e0cc4584413b894a04ea1f7c687004a02f49f1803700de190434886b111c6) (ReplayFast.packedGroup 6 0x14c69382e5123e214443f80d30fda0c8c69d865f044e08a40d4817d04b2090c08b8849258623042e085810aca4702191c49b03761ec43f591590eea045c1b082a107ba0e4c9d38d1481a702dc172891f01a646ba172c43f0d16211422d40d3887e1a6424d868b010e02dc32f8227045206a40be8243108641ec48d8259269225dc08b87750f560efc9614053816e128c15793a30e9e0c8c02987ed0fb1014e05b835719a21d9417280870946109c157899127460c2438883231dae4f340298031053e234c06940b186da334204ec00f01620e541ba826308ca0ff425d8c27085e102c04e8c4e89771fc428292270712324476189dd19491196131846509270e246134465868e4bdc0a2834d06c70e245ec402da3924b7432f86a1005a0d8a1afc5dd0b650d566f480b58e5a3b1c22c81c1038e02d4034931a869b08bc1cb42f9887e02dc32f8227039e0714034846485cb02dc9d187c1095507460e88e4e8163003c05882e525ee0be41318bc90d161fc4212826318b24bdc5e4848f004e313c1ff910501b604cc1f642f98fe208bc21292f7064e0d1c05b8145087e009c1a6868b08d60e5c17c8ec306aa47ac68f88430cbe080411f42f9845e0d1c0a28a711a1a04cc17c80db07d90d3634c8c0717fe3b0c23383ff182e394407742e585ca098c24942e58fe2013c099848b07da0d3425d835e809f42ac9a9908b05ca0f9c02740b1801e02c419880b706ee311425bcec7026207040e3806902c502c600787f106624bdc25b843f06ee02c4183830319e212ee06d81088163051411780b706ee0e5c21f8ce7235612ec15b82b5016112ee5268327045e051417c80db063a032225bc37717e90f1e1bf8cd0876b197c2f8815907690e5e23587f1091e357c44b8d9b096d0e561c1838918ed0d563f8846b091e0d441ff8393112e12dc1358872804f0d541e380271b490be634c846b0d161fc424782411086212483d891b118247bc12a934900ce1de43bb87830f1612ec2c08567023e20bc418880911160e5c1ca82f5099e0be225bc69908d61a2c2478d5f220a03bc6e2889501ce05c483d800304a9044e8ff83c680771a84241848f022612bc44a8ac70bda00ea24fc1331c59009e013818889270e0c61b448b884e26e422e8e04849b117412640b1887e0a2c241926b0162138c33481b10fc10cc61bb8331196511960b1812501910a2e3a7828b0625116e121817d0cd208a20facec10012129c09781c1038e07d403483ec884b0abc4c884b7084e1092217cc27080a3162216c38306ee32ca212c12b024a02c4018441b9dbe19a421b83f18172421a1e3c31b078d0fbe42289288147177405143ed816e058a1f5c38902c602dc63b43e7813e4d9a0c4c189033200c20b2c5dd02c90f1e1aa84bc8753109c92b437587120ddc641431d863a4c6a1afc38319910d5e66880e9181d0d361c18be884db09ac136888a86630db41c18cf8862f0c5c4c04291852200c2187c37706da2de2177cb850f622e32164c4a3055e10a403c92a8854b2cfc2058b4482d3114c1908a0682870e4c79d40c19b4e4c9a007d3e3001e2eac060838d156d03060078bab0182098c1bb8b8e8183003c5d58bb307062e045b087f106ee2e3c18d92f7169e120c099856f1746042476180db176a05a40b1833d0836427c2ee81430ed20d8471f821d015e115c1b2400f8c9e4c4c00780c105272de41b68b868183003c3fb838316e60dd43638aa6801f003c5bc8eb9070a2aba007c1f10fe203043fb936f001d03063f880c084b70ffc5a340c1a6de0e0c1c48b4116c60a945ba91db16a21fdc0608d5f06a20ff45bb8e0508a21f72104c68b276103062358895112e41ec422868b148a24a4120803d0181038e1c1838d154d003e071800e83f70a8498c41e78bda0a520eac42907d506c66d4830a833f0c6c251834c8283158c39a855a81d703ac5b28389170d046608c8b87071a2aa208cc37701ff0de455740eb86ee0dcc5b440c192f205141a391db01822d42071c0eb01c603845a040eb954203a455340c1a3de1324502409b8ba62c3203ed3e30fde01f403d8025013603040618d2306ee0cc2061c6410d2212543d881b10ce21b52060c07b06ae03ac3448ffb0182365c6258ec31a1103064df892d18a9026e69b8d2b006e026c63283770591026e247869102c20b641bb8c1308ca11a4233838919fe335c68d8ca101fe0a4a03ed3e30fde01f424280c10232026c05e81e681374f8c03d87ef00fa030408c84a501864b0404d838d1631026e32086910792119c206889911360e348cc8841112612c43ba87550b822a2404d81410cca07ea061c1190c821a4403d8d11018619c40328b2b0ba60de435a8cf511c6239c4638841121e383c0ea40c380f6046418788e3123626cc67a80c316560c3c471891b136633d44738841118e34442528641090a1a443528141121e04ec0ea81a9033d07560a0890f1bb606a41048c94823301ec075847d0c8201ec08c81d518962c644e3884f05dd0756496838d15b9046603d8119189606bc8b48e030f561dec671838307124bdc2558c72823301ec49683c9112a0ddc48d8c410c524bdc3d58c3309560dfc61240eb8c821a4462e81af138e01bc701885320f619c43ba877b1022238c30c8cf50d6a13942e085d30b7204cc59540c180f64f8c3f7807d004a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c11d800f2642008a12ec0b9281909369c491ff0251090e003910a8477040c3b88ed2840b4bdc0294043a0f609340218a05056a045c06b9235006108061d1818b260d07ee32a82a282f344246af416f8ad237ca0a1c201048503762188479063e1e8a069c0b72111017e21484d680a70374029805f0dea334202fc0530dea017a043c4a7025e08cc352890f0ad2176c0fd817880bf014c131814280af19940ee405381ba08ec02980dd00ae017c63093430409017e02b805303da037402f93430046021c21b93a723da480c3f687670eda115c22e839d0742349c0318ec31a76197c10e87d50e6e1cc40998366810f07b49a1802301ba10cc9d391ed0fda1d9c3b680d31a4e3b0c69d8fe50cbe0a2a02fc05300ae422c90f80dd086e021c0b787f90f46115c02f416f81ba33e46078471274e480c3f683911eb9021e21c825c80af037402b93e318c1015e02982cb2642037404380dd03da008c68a82af1a4e0a140b78b9505921fb425a829f00ae24220b7d305072602dc21f849b06260c243a7874b054205bc3e987d90f561d9c1d28d3b0376391c6ca416f88a611443f687c11d8634ec1b280631daa38e41ad816e850b03740f68023055e349c1428b951c4e0b267618d3b0cbe4b62142c0b7087e07b401183e706261d3c3a587e10fba1d9c3f687c10f96018c76183a71a760d942f6845d1c720a14092816e855f02dc21f82af27460adc184874f172a0a7c07e82c91daa1d5c3ae859885930b2403142cb81ba4f8c12e42818bc2199c341405380a6037411dd3e319a108161b68c4480a74f8c06e8bab18c2014c1028d271c6a2144422823b181e09745228d39274e1fb476182571a7508ee9d387ed1d8644ac69d420580a60374630825d08fe1f743f680d28287037412e405381ba31845d58d1508da014c6938e3510a221140a18c0f03020eec196823a8287100c0a180351a75014e06e820504ba1ef42558052840b34542368c610d32126c5d58d3b138e21444298845108220441408c0f0302467c522823b0ce234e406d81af1a2a176c13e90851a6a2e543218e79040a18641fe8511113a17e47864281890a2eac69d89c710aa249434c849b0fba1fb43f3934b06fe1eac67c84ab193109761b68cf883c31a8c14041638656222a06ec0dd02c60e0c66c8be9085a097466481e104661fc41658b81060a225448d8de6859704bc76081c70382035c1f541e187060974664842d01ba33640b18e25186e1fc434c89511d862e0466d81e123320ff41ff8405197e31dc8f6865f1fca1d9c3b6828b80c608743a587d484bb10b406e838319b2048421680dd0706336461b87f104ba034c65f425d8fe209745c0892d04ae336a12ec7f109160e520ecd1ed03a704c435285db236a0e3c7874121825e21e4352890f0ad2176c2dd81d903a63c3c06b92390be2421426d812083eb107c0fa425989c21652128cb95267e16620b6c56902d907ee342862b1e1d05e635282330ad204c412e85db0d0a05e491241f5873a01e4280416d87aa1a842ed875f1e1e0e3c27d816c83a310ac25a82e0838b481c47882cc82df062c03680d7246905b606b920682c70374242838325fe3362091c76d23d90376254857300460e0c06e8be90d161fc42478f25197e048c0b18cc9080e0c146e2889502fa246c71c894119b5058e119847f0ae60e746ce841f094a0cd2091c3830ae612a401180dd17d21a2c24787f11e4a32fc61b833102460e541608cc881bb0e0c2548573004603746648123186e098c2164123880e123c3f88951035a38d41bb84431c06214c65987751102127c1ec40dd870612a42b9802301ba4b0461b40dd8fe21a641bb8cb301a632fc2068467125a03bc66d801b8352006a069c39d083e0b0490140d186ee340a063c4852676122204fc0b5015612da01dc123016e062410f4023804634e4007803b18ce027c04e83771a01027e1c18cd88077008c69c800f0fe2027c6968ec31a7e0e0c66c92f7182a11ac1bb803b1a01027e1c18cd906ee1414680403b813e197c01d409f87fe101468e8113194500ee3f88d2d1d8634fc1bb803b1a01027618d81f4809f04b40184023801e027402780530162098c63092910a0a0c6c24180231a76027c71c80c707d2062c0cd9301067a03c40689292813f197c24184371fca47fc6f4809f213e0ed4185409f81e201a40ac809f044d008e3348023086e0fc476f40239a4e34549138022816332641b98cf8810f0dfc64c4053878e3262027c09d001e013c2418053084a098c6938c61004e0be469d92910f6206ec68a8393087e1a6405b89772286249415088550612456408b83ed095a1f82029c09d001e013c05b8053096e3182029c09d19f2003c0279291001e10fc34c8499016e4d2c492885500a6349c7618d3b0cbe089c0d481cf038a0964034811702c5014e9a5892510aa248c4098877123e211424c800f087e1dec97b8c0f0d16120c05b83cb060e07440298d151a7611bc7518d350b8a003c05b843f05160b2c54182e50f2e036c06e80e70e8a0c740b1816d2506045c09685a30062138c1288e3102de06e420a80139112004a029c427016e1774029816b088a11bc08b835303f63452029c5dd014605b406d80690486070c9e0404f816233e48708cd1016233e40278c0f08e21a2c1ab8765010e02dc24d8699087e) (ReplayFast.packedGroup 6 0x23bc83d8845102e0e248389073095e31e40d4817d07fa07f20c8d2f7014301d40508cdf2642010a050c0a100eb010c99080748137171c04d41658ba6076206ec43b01b901d6021801700ea06440b2419985ee4fa20c8c8e108f610dc84e87ef0322067433485911dbe0e841e980c526e61f520c8d09d065e10dc61e8bbb18821a44535838911ca068c60d416580ea010c00b866913a6385c6a080b7274206a4845819d086e27749d3899f12ba1a443f6839f03d64c0c0cc8def20e2214483d884511c601ec34493b10d66036c7b64075808610dc00b830d08f607bc0ce86690b223b641cf822300ea421a075c69320f647ac8388255220a37140d9816480874f8c0218b8300fa337c1c1909d194d010e8478e2b0086005c5a98b87007642740128b8d1d862e1418380ea82cb00f40014043802e059403e909d03fe066405a868902c2010c320864519ee462467940b580f62fba021c47f0fba47b484e93ef016a0e7420f819123fa010a0b2c07d13de0592021c693213a4fbc35888e3016a0e7420f91270936010a0ccc2f118790596425830c816b134c67440b18b9a30fa03dc38317b500ee1c18b72802f02c405a807b002e059437a81990076422c5f78ce919ee1a240f180ff8d1e1fbc07f872b1281078e0cc8cf7086e18f431f83f119e503fe2e381bf19e9005e05a80b100f6005c2c48cde802f162407f8b0919ea1a1c2e481e303de005c01b8ce9077a1ec43f786c283c71a4458480ff19ea1724655908b17de07663f7938081ff16248458b0917de1a4484e8e2b0a4a32aa03dc0b1016a03fc03d81658dea337a03dc1d90dea01ea07fd3e3016a02c407f8cde80f72e1c03d8cf481ff2e1c03e87ef0d222c2407d80370c8203fc5f79383213a32aa07fc7ef01f600dc061847d19d103ee0f7830c816b078c37a81e301fe02c43f789b30d222494449820506da32dc97b8bf90d120a1468885c725b604c405a86ad1a2603ec31f81651a1d0a160f181bf040b03fc0588b9300fa26cc49288930fde078c9aa8bf91d5a081468941e3816203fc9f183791629068e42283c481ff03fc0d1843706aa078a13ac36d199d09361b68be0834703fc2c480ff061a11ec21b8de904ea164207fc0b1034603fc37a824d1b2e2d2207fc0b11caa03fc0ffc07d213a0c320d1c7ef034602c41268e550d2211fc4d98925112607fc5358ba6849b076403e41a592822e720d1c7ef034601f43448051153e171c55941a3a7ca068c24c868908fe4e9c84e81750b6a190431f822b16f5068e24c86910d1216d435282330b7a17ac31e81a50b82175c9c093aa817b1a2402840b1817a0ddc05881a3049a02c40d18377017a1a2496d92d5037e339466e8ce304a31ec42e383e483470ddc05e80b1170601f40d1935517d5068e24787f5016211ac0d18775042509361748bea842f0da45ba42058d4604c40b640bd86ee02c4102841b017a01f46cb8b42817b085c03e8b8b171a1a3c34487f3091e171c15586c316e602f4177421783320092102c1d9016100ee252839d271610740e485d505be00ea0ffc1d30fc106462f58191078617fa0dfd2db02621a9476381c1038e06fa0f1c43713a6385c3349087016e35020ccc65f049a066412681cb015608820dfc5db1e1e035c8da81652471068e34486912202466452c81ff06f902c605881a309be0e341bb8b05032a427405e9365161a0fdc58387f30b8e04d20d1c4a9061904d63d886c2816302c425481188257112c55940d183463692058c07d071a0ddc84e838315e902861c18ca68107195410b4053a2ca0942026cf67267e166a01fc1c324e10066334842b0449005600c801503d500ae04181e280470864300401b80a608ec02984830036008c119803f063600ac09784a71b7a0d7439e830b23d900fe01186f5007d008e011801b0ffa1fe4011c01b274e00fc026801b004607b402980b101422dc2058c01b009a00fc102921f0fda014c05080b109263182058c05300360d1c01181450162349c76183f51a7502c60588c07072e34b2058c95108d60d8a050c31b09060a1c21a8da5235a10f4050403f807e006c02984351ab60e7c050d1ed0606356c03483a101420c2c15c9318809b006c02985150832014c00d8307007f0dd4058401ba7c6008c029801b063600fc68a8d39040a303c345804d0ade349c201839301a200ac253877506ba45140df8d3a81a3303c6308db91c6901366078117025e31846dc8a04807f006c0118205009a0344203803f1a3a2ffc3f8868b060a371444a817d123638e4919403f80460814029801b009a0c6c0f6812b046604bc253803f06ba06fc16a8ec082571fc423380d1091e254414540d1891e1fc4068404d80a60c6c241856f094604bc092812b026a067c879806900620a5419e804d057a0a244808731098a3bfc61340d19a1a301c1428d2c8037006c0688d39040a349c67c80231a2a100c1c9877b228a34ec607868b030211bc029823f108641ec71a8c6107d2196c09884b881a3081400d87f11b7e0344011428b98ce0a145e4401b80360a7c0118205091e0a2a00dc02300a6006c67c8d151a720814607868b1aba210c48d92912695006e011801b09360a2e3f880d186ee0a2a00dc0230d321fc41bb8ce708ce103449680ef0036034214fd2c118c10a2e6808bf519ce0a163458f248047)) (q (ReplayFast.packedGroup 6 0x98c00b810f028e1a242928051195d043e13180170d4a20140878bdf050e0b0a087c36d0706034a07fc6a5013200241318805002e03fc116846f021e098c00b86a5100a00240948af9050e4f8c57d41298d1e0aaa087caff09622c3418b8b2281ff2af41b68abe81ab1a242928051071a32aa05fc7e10b16043a04cc5690d4a08cc34280b50bd60b6c04c80bf01aa113c08740d5a102113c22c87e10b1e48d2069d3e317dd02d60cd84e1121100263348009016a034c9f18cc104c60ddc65440d3816a19a4004838304c60db49f18ce88013002406940b5837e02d406a80ff27c64b6c66740ff81fe1a4406e83ff06a204a444d8893054103fe17492db17cd03560df80b50d2203741c9846d01fe08b406a826312b64b6c0a0d3e319ed035634484950d220ffc0948369220a290c0b180db19fe1acc09780d51ed903fe05a82e901fe4f8c96d8c0c81ff02d4131836905d24b6c5f940b5837e0ba405a8347002e1ec44a08927102e03fc0a083510dea1a24666877b0b8e140c31f8ccb017204c42ee816a82834f8c1438be081ff0ba405a8491068e005c1c98941123e426c11683690dea093205ac26301ba25044938817016a4f8c1a88caa816b098c0df832f016a2504493881701ba0d44236826307262484440891f108a1ec424a8669037e3b1c37a81a919ea03fc1ed80e901720ff40a140b5a7c602d2069c42b01a503fe679863f01fd02ce334807181720a0426c85e102821db4038400585a6129c1199353016612145038321000a118a161c58917c1058e247846b045a238c47288ef1236211440b86290482357c1e681628443250460040d3894a034a094c691270e121c22b81cb27121a246e2828f02fa18f49a8812904410a1e4a0907706a104a6055812881a7072406982270baa02ac1d182ea80f70ddc03d42298c8a18fc5d440dd84c6005a052c3ab014a423c06e8017014201d20cec4f115f9037606e80390cd20eac0528075092e03ec3478039069e06740d4828704a5037605280dd0619067605b93a0814b00e413189dd133e067421b86690cb20d3c2f59087044602940f5421f8452087c31e93a885830e3456842a194d6335a14eca19000509ae2e38d80836f10dc23f8123058503ae3448149091a03ac13581b6850b0ee43ea4237853a333a001d1ef000628120fecac506f62aea0e3c38707022f2a0e0c38d158505de0dd80ee82470e746e0818901f308dc0bb40d59d82071c0e08009025e129c05580b701f100e63f780390756096428a803907560964145831b04e60b0414d82851b2e009406a81fd040a0a84761812283fb03541708b5d16b22d5c2e3848f02690356012869103fa2ec40d98ba1169a035453542c187561ea412c428b8fde00e41d582590a2a0a6c14582850756096401c87a909be07bc6cb82b90d1e0b8416086b3040a0a84471907b1b2a048a160cb59071a2a8a14dc07d0517427401c427fa2021b549e48e1f265907d65ae8b3d05562d42092c5cd0d6500e63f783ab04b20a143d48039024a07d4348807d051609fa0fac5f3046211fc251839d083e0f048ce871503e90a2e03e80250542081453588e312360e0c1658b7e840b01f4012828b03fd049614283ab04b21ea401c807d04fe0b5423f8125073a107c10282c1053508161d58259050a1ea401c82d500fa09fc092839d08fe107c1e0871523d9049603e802505160a8416c8123930a004c5a34039824a048c1d5825908fe1f843b381f5211e0a1413f80390542081416ccec305990a861578ba884ff2d640d6c38316a104966cb81230756096423f87e10ece07d48478285024a1a4c01c81e504fe0584286848d035a0b64203846907123cac21a8bca84ff09fc692834b180109fe13f8ec3181909fe7bc907b11c61a2475693ef0c8a08ac699412582460eac12c847f0fc21d9c0fa908f050a00e413f812505de3ab415042ef978e1a2448586450456318a092c8e31236049213fc27f18bd04961c18c35128230b201cc12308fe1f843b38fe50072018a06cc321024a15b407980d8841b15a410642e59ba6086a170c6890d0e2d2a16fc87b11c9078611981e085ab01f401281b3059b0e0c5bf42cb92822dda07cc0f921ad0b262388689047d07c60f88ba68573171c2e98ab2810f048404342858756098c12cd08f0509035e2b4812d024e035c12c8030855f3b0c5ce428580860a141578377213a112c5d342af850a427403e42a181862efa142c043050a0c3a14fc855124a3872145cec3173d0a160218285092e03ec3d3828790aa24944d942858086005c050427f81863142104cb9d040b0e0c5bb40fba11e03ea0ffc07d1761078e06d827c81f703ec02181e306ee07fc19983fb1a6d07fe8458377036507f603e8b5e83c703ec0218377213a09d207dc0fb13ba009207dc0fb03b3179c32985fb099a09fa0d9c07d1751068e2f386a109de177405c855b09ba10242b881270b6d05b6350816c8323171c29540a186ee0db461740438fde010c03a80a12642337a050c075036606445f581a3002e30e40508a35008607b4009823b19c5004e2358689091a1a4c53585c711c6239447792fd20f6211440b838920e2365410484af00ce06d420980cd01ce004a0d9c075071a2c120d1c0750142137c0c88beb08d6010c672865f002e30e424686930476338c53588e311ca) (q (ReplayFast.packedGroup 6 0x2b64348852481db00740038be101d70e14562401d871a03b400e8007014a0e0c57b837701d62bd457c838915c6109c17540ed8012001c1c18ad0803b0e3400e40b38fae08aa038c381177100769f5800780e20074076800701330be404c8ccd089632aa04cc69305560db467a40718132001c0598099003a03b4003811b0c7a01c4132812480e3176c03841258d1205140cc8d33088e04920ccc63f06da33ca08dc01d000e0a0a04cc573003a03b400381450132066434986890d62239442280a5143a32dc65582ff272e125c01e93c9265a046c121419981da026434986890d62239442282c902fa4f5406d801d0bb63b4c05a816a81fb1a4c34486b10892039205ac219071e489204cc01d000e0be200ec19901fa03b4003801d0c7a1a243498099199a171c53593fb11c641ec15191ef0c1e333a04cc63d0d120d1c349814505560394359819126ea34dc7618d2305ee10ac05c868905924f540be80db018a043c2f88099038600c200ec199000e0074059c265199e18fc0598cca803b066407e80ed000e03643448347028a02cc1328125034602d43d589770bb6247c00e81c4824b1a243498d3301ca04920d1c63f1d8634820ccc0fd0d1203b434986b111ca2114471907b068e001c0a280a523de28140728a1d07ae32da072c8e320f647bc47288450d1211c416493d501ca05c40a6416b8cd217fa0a6d07b045e000e24d826d0005043e21581cd044903f6076800701fa05340878c0a829b18f434986870b8e29ac9fd88e320f60a8c8f7860f1819043e12b8c0d0c7e02cc60440fd800e03b434980fd181629ac471891b0cd20a8c606899d044103f606c8007021e17042e68c090ad202e426c866701f9043e076800709361a4c05286b511c641ec48d82530352176c12b82d3181a0ea411040f3821e073c0a640ed800e00245e08c2f0d1203b40798c5d055203a2079c0f3187a1a244d98a9f123e17344228c5b0217078c9ea40f381b218f434885db0ad203cc2e68c5b0172136407ec27d0ab603f4140810b05d903ce34486b311ca21149ea825701b6317c13e863f18b503b60048007178209ac0048c2f014a312434486910d62239442293d501b6176c13e908518b62e542e68f6704f2091461040b5816a04a2038c0b909b209f4106855b01e60e3c10c8280800f05ac076800700f60e0c03881858d121a4c31e81850b8e29ac1bb88e320f64fec15190710c1e32c20c2c377195d01c60388377023a32c2038c63d0c7e01c41bb8cac82f30ddc5f8416b81da001c0f6819905de1a241c1818502f20e0c31e824d0172068c2ee816b19ad09361a3863d01d609342e685c719a50936344848d0d261acc881838911c61dd415182d682f30e0c31f846b0d26051412680b90bba05ac7618cc5017631cc20580ef0c1e05e20b5c6890d2629ac0b588e4849b0d1c3498cd314d60d3476188e307fa477c66141858d26029465d85c714d64bf447188e520f621140c29070833303b40038199068e0e0c0528257049a32f40758cc70d12036414780b50b9a146c094424d868e029431f824d01d60a3e2ed868901b202cc66180b502521eac0e2862901b64f4c48f424d816632e20ccc0070706095c5f3863f060d03b600482d9000e0024076816305b60e0c0048c33033230d471c82e902fa0fbc472419980121a3c31f8a6b1862239405c85dd02d721149d9816681db001c1c1800901da095c61a40ed8c7e02cc6184007800e03b40cc816b06ee0cba0b5c48d0d2605ac358932d051e23940d4838306ee0e241fe884518d641cc05b93c08333002416c40ed800e03b434484d082d70a840b540ed81da1a4c35888ef102e2394422848d265a238c97081ed0706061423382a106a20a9c83993b107fa060c0bf907b068e05148ef829c81db002407681638d121a1c5e240ed814a002428b82db070630cc2e386b511de205c1a88c2d091e440436a84ed07121dd43d583fd00e63062066c6550345001e003824d0ae60334344807a819b1a4c0f692e101da1ac403388e5108a0e0c0c282a120e64ec41bb818302fe03345078198800f0934003868902d60e0c0b186b50b9a0c1e0598be28503468c279806c800f15cc34986b111de205c4728845091a4cb40d492e103da0e0c0c282a106a20e2483993b1030603349f48825000e28641d489f0830b019c052850f142a41cc9d8803d02e2061406684b2849b0024183824d0d1202cc5e1424d85020932183c5cd049b002412686890a31093635a88ef102e23944228009014a176c126851908ce41cc9d880db210a2e547b383b105590c16617836d18790be65f0828386da2fba074cc2f18ba03a414142f790860bc683d891b04ef09dc8f742d397c20b4c5fc40eb88d60d44075889482ef0ffc0bb42ef8d2605ac1c18be514d6058e47188ef20f6205c1c4907106a2058a175ce0508ba195a0b1c1a902c50ba626a8c3285b7002428c42d981420bc2135cbc1185e09ac62e42d586561132169d2b917a50b0e2248002854312343498467265a0a9c0d483ff0816058a140c48f0f164402126c0a50a2d05ae052850e82c701ec0b183a90a19058e1c18bca8287036c17f412988564aac251803f0061026633384dd0c0500262c482330132002401b86550bce072c0a6810f8bce19541ef91c081ff0e4c1ff924c81334cbc07f80990d1e) (ReplayFast.packedGroup 6 0xbfc0da818301d100560038015010600b4003813301e2009c344803d017217740b380c901b64ec4421907b123641c40d480c500da13cc8be85b8807b027c0034015800e08ec0418007007a170403486690192005405b818b0145005600384830fc21da43b786690b82093c03885eb0bd202d40228063022e02ac0cd8d63044a044c3d580150faa485415b92ca807b009c23586930d12051435988e311ca41ec4229071276241cc0b8803d06ee0532034c48d0d26009c00384830fc238e41f4876f0ed205f40c580b9043a41cc19d884300d241ec7b240c9891a009c23586930d120ff497a936b220902de24187e10c0617fc26e85eb008a02d2041c007010600b4041813306be001c041809f826603c4334831b0906044c3f0844100da01c40d884fd0efe4b7204eca6b1895020e003823b000e027c04e8c3d18ba001c04f80f1004e1a2424186911ade171c49288930d5a18f46b7892310261dec3f0876106e61e5c6108745016e10fc18880830102032204ec027000e027c344809d0d2205dc42288e5021505de2ee80b90cd21a249d8907301b605f40b389090bfe13742f58044813b001c04f848f004e1a2476f809d0d22055c085c6b306ee042a0abc00708d608b447188e511de211440b9073095e05f41d68113062a222a089c4830882242204ec09d008503360668d368217171c620409d821601d61bb8c4880e317fc16885fa809f12641a4404581e2013a013d321000e4bdc01380451782001c0388bef089608ec6054071800e120c24d8693063609cc60586870b8e29ac9fd910303be238c3d58775022e41ec72181c323de115c60681a9008e236427d8112808b009c003809d17de112c0df8c0a804f009c0388045000e01d4343823b02f101d6003831b04e61a1c34984670a0a300c0bb8351066607ec44a4045800e120c246869308ce0eac0ab814500ea08ec0bc85c714d64bf41bb88e311ca23a44778389135a41ec40b8bcd27f639bc1298a2b097e109c3d587250eee1e1c3c181a9056e011403382b517e6197c3508d6d03ce18d203ac00709061234349846702ae05141a3831b04e6141403a85c714d64bf447188e511d223bc1c4907b1236205c1298a2b06a226dc5e893fb1cde390c7bb82b305621eac39287770f0e1e0c22b8067180a044e6b681850529019e033822f0c2606d43d688750ace047c417880905ea0bcc43984cf04f60ebc38540758d26119c601817706a2049460988950d660d0427b4071804e01c40038377013e2eea038c007013a0c6c1398bc50d2229ac477850500e100b608185db2419009e0168075004e112c0214027805a1a4c03a8a6b11c61a1c2e392fd022e009c83d80070ade2fdc6ca81fb17f9009e34385c70d2629ac471800725fa045c2b7831b123641ec21b80271cde4fec7218f770eea1eac22b91c91c8203c496e818923da364c15f830a80eb001c11d8bfb00ea03ec761899f180501d6003851518063b0c6098113073100b6003810b177a00b403a80070476112c5e2402d800e0c6c1398515178a058c5df85c707ca177c3d8877502662f1c1b080270059028e12e80a300d1070e471891b0a0a0882091c41d0245021e0df808683671fbc22441ab804a06ca0d1c4a326b5049e3528126801f0ae4007419f804a07fa0cec07d05c1066611a819e830b1ed41b2416b8086339a0abc327000d053e0f6829a82930eac12c40fb875603ea03ac3ab00e903c6078831c80fb07b403e412d8f7206aa049c2330125049e0838266824b1fcc1e7410b813a005a076c845021503ae5698525177503a634986890d62238c83d82c2800f4c8400340d78d260b7c358404d8bb60132014c5e3005102a60cb86690fc2091c301876101b6133404cc5c702ae29aa003d32f000d020e05b925280f71a4424782a6803b1d4421f80a8800f001c004801d00f6020c074813301320c12041c07b0d12007400381170012020c61780eb15f6174c24d81de8167176c06b408380f6001c08b838504ca15a4344801d0012020c07580371d86126c07e8b1f03be18fc2e080b3165103ae09681270bb601b4076408395b204cc182407b803a2f84075801d000e2f840998282803b0e0c00e814f0d26001c08b848d04aa41ec44a911907fa2144422907302fa238c0a4807b014a2bdc1a8840b15f22b8c04181250339053e03d838300120b02092c6f7006d01ee00e8007022e01ec092813307061a240c292e0824b1a4c08b848d04aa2144422868925fa41cc0be85c101db035c2f5816a81cb070c100407b800e002409982d880e3205c284401d800e045c052807b00e21a4c246825520f6215444a892501ca2af45ee846706a22f7c1b5801d038d0396234838103fa0da45158ac1157e0ffc00e8ac280e3002403d8071157101ee003813300f500769a48775029d001e0048007003a03b407280e9814a03a46178afb199a32dc34989a912f503a607486930a4a0aac59540e98d1203a456c88c3109a4dc208dc91f10a2239413b86b081cb03b4344801d0012001c05280e5185e2bec65b869308de174c35988e311ca41ec422823f02fa09940048c2f046e47bc334842b1b310396076801d000e046c349852501c902ce6d780b303a1039634980fd0c7a0494471804901c904962b486890d6617042e68b291b5e13643b68210823703b400e8009000e)))) (q (q (ReplayFast.packedGroup 6 0xda49f18b488167086c0b682350165061604c83770fde08c4011818504361fbc01180c5109609d20c2c1850fde008c080869300de4aec0d7818d0c8219c44298e030b8220443ba861909ca091c2dc818f016506163f78023018a0054425830e826b0a7c95d411b8fde2d6446f8c4881f71fbc5e28bbf0b9204d2075c6930fde046a073c21b01e103563f7807d00862e2c0a38b4281331a4407d84df01aa02643f780e706f203ac61440e781f6061407340fb81aa026407d837916a61fbc02185d30c821ad447788170317056c9f18c3c81f705e4073c0d501320de43f7807d00862d4c6208147071a2eec1248c3c81ab02643f7869115a6112c6b78add124a224c06a8ad5014a00e407d8d9115721bdc4e984d915b5035604c869115a61fbc6b78927102e112c56e81791546056c9f18ad88133064426f80e703161a4c1c6809927c6035204cc191030a026206ac7ef01aa2fba0c8c0e70ba6063404c817927c604620c6c7ef1c95062e6b480e6831313d418041858462044a0bcc7ef02f1039e04c80e70fde061426f80071552033c021821b26ea08c45858abf0b9a1aba0c2c0430fde06149b2810b155224b49f18b08830b1fbc0378aa902f3427400340e78132039c06781790f024d920bcc7ef0ef6380c0d484df019e2a7c0d985c10c7a047c33e859725f20e3c6ec411f8436033a073c0990fde1dec70181af213a001c553836927c62aba04cc0991ad201f40738b8b26420e3467a40e781e20c043f7809b09361a1c36187ab00fa039c1c693e30105039e1c693210fde3b0c01988e320f647bc0d488e5108a010c674812f0856065c33487d512120fe400c409981e2033c3f7807d0d2608bc0bc8aa9128a2c3404d849b000e120c535868703be1b0c88188e30f5a1ebc3bb907b05e247bc0dc81b50c263ca42b3811f105e0bcc17a8763099e026406d80e71a5e2afa0bcc37727c605da095c07d025505de595844b1611048e3448c0a81f311ec20e80f902460e7477c8dc1052105c624687ef1c0d05be3f78b7502c22f7204ec7ef177a312c17e809c824b1fbc496812482cf1fbc0a6c269000d042e3f7810a825f2fbc2379378825b30044bd8d22824b0e3455c40458fde0112089c21b0601042e425800682071fbc0038b5081ff2d244bd8ba681e31fbc01281ef000d03a63f7800716f24e0c5a4400d801a068410740cd981a4f945e040c989be001a062c7ef2672008a05fc28b155502e642282fe816f2f845fc827917a502d69aa807c8157021c01140a3804604c4131872d03a605bc22780be80cf190434786b111de205c46f806f07922f02027c40d00f501169aa8022807b0174011d3e3008a0054011869300fa126c01e8ba703561a1c7618b9d0b8e29ac36188e30f5637fc255852116f100f60118045002a01f401e81f3040900f60118045002a00e4012807d007a2e647618b910a0a0e0c5ba403d80461a4c00a802500fa119c01e8a6b0706238c0928b7f1bfe2e8201ec4670d0e008c03e8015007a4bdc02780230d260b12027cec305e201ec1c184e6807b0054099807d007a02ac04f403d80463b0c233868709360d1c349807d002a05141938505168e261401e40458046126c00a807d010613ac2258687002a013c011869300fa0514021897f08ce171c535838303be440c36188e311ca23a43c187770ef21e1c83d82f120e2019c03d403d8b8e29ac1a681df22061b0c47188e511d21e1c3c187770ef241ec0339070804f00e410b80428047005403e802716ba00945af868f14d6238c48d802312824a045ab40278dea008e00a807d004e008c5ac92f70359008e131801500fa008c01e8027802a00e4012807d004e2d745af8b5916aa1a3c1bb8b5303ea29ac477881706a20fca013c045025e005403e8027174e06ac5a4868f14d60aac4718b790ade246c0d24027802a009403e8027059a005401380a3025e01f40f880ab8d1e005403e8a6b11c6239448d8845148a0b2c19b851e814701f404fc3831681009e253812f046600540128027121d011603e801500460114149801500fa027c0228691061e2e2c1558b72813f0ddc5a1404580fa0054027804501072e9c2258b86809f009403e8b8d0896067a022c01500fa020c0ce84830d1e03c4098807d002a01142e384ea808b123c233822d004a01f435988e311ca23bc48d8845102e090411f82ad01b6102c1d682e71122013c18a8045067a1294144825e81072d2c2258b4280e30a1c5a34045971a2e1c1438b84807b005497b804500ca009403e8ec703520e0c01e404580fa0a4a01ecb7f16f203fc5bb4027863615bc0c640238292005c5aa4015a642001c01e85050266011405c85dd02ce040c00a80830d2601c45358083004e00540228007007a141409980b90bba059c081807109061f843b080db06361a4c34488e311ca41ec48d8e43108a3ddc11e8359013205f42668022808b001c01e802d000e027c01ec007047600f4022800680e30334034cec31a4501162ee80f10cda02e424187e10ed202dc0cd818b00da011427985b913ea158201ec0830936005434980270d12001c24181910d661b0c881803d11c61eac3ba865f0d42011c563907b1ada04b427d81e6807b00540418693004e1a240a286b311c641ec8f786930d121acc472884511c6246c9a593fb008628e467b860f272e) (q (ReplayFast.packedGroup 6 0x1734026404f8f02033a010c01d00fa1fbc4df802126aa2c7a010c01d00fa00240278065059e2bec242810727be1f843b3807900420dfc575404f803a190403e814f00121fbc03680d90202003402780c7048e05f4035805f1842103c02b8c5b0b9a024487e86b4809f007403e80090fde06bc8b48e030f561dd4027406d803a01f456c818d090a17341158b288053128c0ea401d803a0e34004801d01320b3c014806d1bbe020a036c06d013202843fc87ef0de60072050c029003a051411887ef012e044a010c42900420ca49b0409b8d4a052a04cc00900da098c04c405d8fde069402e8ba6813300740a280f1060200a43f78a0d012f0abc5ac406d80da4a0400e802901070e145bc406d8012128c2428231063643cc8558105027e359c1cd405b84c60022014c01d00520e3402d40678fde31749e8805da1fe00ca02dc10b00121fbc003808500ce174c02d805c80cf1a1c1248c5c80bb005c34780090fde001c04286b311c6246c06593d08053042c00e805b002e1fbc76180290d0e09241c68d2280530e34014405b80b60022014c0170fde3b0c00380090052174c3a18d23002e1a3c3f78007090202a2014c01709361fbc3478009000e0c6c0a281ef0d4e128c2e986b303be1b0c88188e3022e1eac3ba907b24b247bc15d82bd035210ac09c8029007e04a433680a70326089202dc7ef000e00f6137803c809f12143f087670202091c0c781a127be041c06c85db029609f42dc86ed1c32018c022c15522790076022801c80931fbc01180150c7a18fc0ee838316f5007600e804188ee00ee99a8008803b0074557803b09be010201dc01d0fde2abc05f8287155a00ec00e804187062a9a01dc01d155e00241678ab3001e1a1c73783890eea4a2c552401d80121fbc003801d010a005c137819515aa3b0c01e8b12803b0eac00487ef000e120400b826f059e00ec14381971a5e19a44f187e1121203d40f48769095a48b42f585e900c60ee405383d1003a0afc087911315d100f609c831b090208c4251819921e636ec1e880af057604fc0aa403b8fde001c0049321059e021400b8b2b15b21a1c76185c727f62c7c3d58199085604e495583d0804f1994142401988ce013a00bc7ef000e005426f4009a7c60064004807d0076009c00b82330fde086c02088df007a0e345f740418fde33dc5f9848f00cd00f600b87ef11be028c55f4019804e002403e80410032212c24e4019804e002403e8041007a00ec00b82330fde2c241e4889b1126039c02480ce80131a44013803b00b6006402e800900da427406a406d804e006401d869100b6017400484750ab900263f7800916e614945a1405d804e1bd425086a50076005c3f78aa900ba001c17d881515ca098458384010219006602d803b004e0064036909d0fde00245b98381170d01b601d832f028a1a4401d8027002e1fbc04d86b311ca21141c6812e8033016c348803b004e005c3f7806d01462afc5548b09000e123c143909d160e2c3400c815714d501b601d80270fde017400a8023026205b45c6405d80761fbc0648aa880b7009c6ef802702ce00f408c403b86f200ea021d189181100ee021807d004e08cc01d80410dea047c9b2805a8077010c013801700760174013804300fa126400b824f0fde01b410981d30eea296449289271126205c1e480cd041a19040ed8c0880db0ddc562405d804e010c03e805d061a010c028d09d00f9010e9f18377008601b402880bd16910146036804300a101d60e4924280a305e41bb80510896048a036c06d004e0ddc3f780a3155d01b60bc807480334e2c0e480e5027a04dc03680a7003101d63f7801506ee05da021c0271bbe020c0138075028a08cc0898083004e01d41bb81670fde049c2eb89b3174a010c4924083804e059c1bb808280eb009c6ef802700ea00f63f7803c80eb009c03a810b06ee2aba03ac7ef029a04aa033c6891e4901263aa85c1024d010e4498ed0804f1fbc04c8015004e01240218b5300ce2eec8ca8845112e062a033c02700921fbc04c801516a6010c01180c5020230f40ad889b11261fbc00a8b530046076413e8c4301621d52024c0270fde026400a814900924f8c03a404986ee02643f78023004e025c0ec80490d124f8c5e04049812e012401393e30fde019c62f4097804e02643f78023018a08ec050403b8076465202dc6410365012601380990fde00541bb93e316b100ee0248842804f009c02186930fde00ec02d868902c2237c8ca884511ca1acc04b814080b70264013803b00861fbc01181d900b62fcc49680d280b71fbc04c802303b200ec0138043018a040413e805b19ee33f47bf815a80b7010c3f7892d031a1734679403b804e02643f7801500762d0c3448043004605142ed823b03b22dcc5c680eb108a03f49cb82ff0c7a18fc0be80db247a2e2201dc7ef002a03145c38023047600ea017c1d91699009e04c8135005e009c3f78161002a052401180b300b64f8c689402f804e1a243f78023002a02cc11d8b7f13662a7c2e6891f01da2eba013c6890fde00bc00a8149004608ec0c2802727c62e4a0c2c7ef00461a240758845005e005417f80db04fa061431f93e306ee2e920c2c6890365016e3f7919500b6210a09ac185013204d404c87ef004607641bb93e3181904d63f781350fde0054011823b1682) (ReplayFast.packedGroup 6 0xc3f780070856005c31f84830c7a002a00cc003001a00243f78019002a008c012802708ce00bc32283c9081a225401480410d7646245e140418fde0034011800902422f1a013c041181900960018641004d006600484a3000618f40068019002e00dc01280438f7a179c71c91890bf63a8402c917f237a069c33e80551db501060128b490c8a010a00cc003001a190400c8b49071a2a8200cc0030c7e18f43f780070856120c005d2930fc209bc3b480791de21f54005830a80074f8c00186890d221fbc35888e5108a4e5c0be919511de205c471891b0082006400a804512820d4471c8ba8808b00243f78023005a005410440038006010400c80450fde011c061803b009f1fbc0118009001a021c5e340478fde008c0068009010e2efa001c019028a011c349822f00120d1c3f7868908de035c358818302fe238c47280030171011e9f180190082014c3f7802309361a4c00a800d00ba017c0238467009e4bd408b811c80bf01746028061181901764df892d1801014e3f78015001a2d1c3f78015001a3b0c01d8b4c80831fbc0048347003205143488041045a1a2423786b111c6239442282ff272e060c0bf8003232a008c01692810fde00540518b5900a30e0c0814003a0f6000a022c7ef002a00340518b3c80834f8c3f780190046002409087ef0032008c0228041001a011c23383c9081a22540288029923618a43d58ef100121fbc011869123321dd476a907b091e00b425192f501de00a408b81a9052e429415e8063096a4f7c3b6871908a21f34700405183b22f1a023c7ef004600340ec8c0c808b1fbc00c80230012048400c87ef00460114004802d001a14645e040458fde00640208023001200b4348800d125a06344e385cd10aa04cc2b48c09124a0cdc0298665016e3da2020c027003100ee3f781d90045009e00687ef002a0024011802d1682028c59e8027169210841bf8b3e804f1fbc00a800d0012008c016809e8043003402782ac80334f8c0108691001a1fbc01380190d121ac447188e511de246c4228817232a00ec9c18147008203a41a88b7680831fbc26f8941213a2e7a01dcaaf06a22ab200cc021004e006401d8045008200dc012865305c901063f789bf0081011600681c118010106348800d0fde2d1c14380e8803300343f7936515420064562403b89be00ec84e800d0fde01f4038805c807700340288aa0804f00343f78007002e009c01d889f11c6239448d8845128242741c6812c8077009c00b87ef001a174c35a88e312360e3411040278fde001c24180170d2200349b286b111c6239448d884512822b0c58f9397091e13b4738817d07fa1eac84e86690fc217fc3ea876902ae17a41dc4021a7c60084348800d0fde00ec01386890d622394422919500820e3407440418d121a443f786b111ca21149cb82ff232a224c237822d154e2abc24784ed075a0b52013c0210082009c01d805f006e179c1c6938d0012128c00687ef1782174c35a88e3008a011c23090c91ba1017e004805f04c6003409283811681017e348800d001203a42e9818d04c62f0201dc0210d2200343f7909d00fa067402086b111ca211401d838d01fd00ee03e800f001a067455784ed1ce239bc1c483fd0f561dd401d4041801a01f40ce80411691009e006936500822b12010c02100121fbc0038689002e227c4728845272e05f4471831b0906128c84e805f028e1f84484842b0cd209bc3b485ff00f217a43ea830b004e1cdc3a583f921c601d492c815d1849017e3f7800700121a2400b889f11ca211484e939702fa238c18d848309461a9c3f0842b0cd209bc48487690bfe01e42f487d50616009c39b874b07f22a242f190e300ea49640af8ace804300243f7800708461fbc003909d00420e343f78007090600340048c0b0d0e17246e38bc109364fec13f805b8f560af414c87e080431fbc003800d00124d94562909d091e39c421591010f561dd4010404f881a096a026c7ef050e00340e04041891e119c00680090fde39c403d91010f560ff42068319054900fe20583fd0fde01f4006800900e600841528b6d028e2a9201dc07d001201cc010838d154900860d182bd09461fbc003803f09060c6c10a90f306160d0c163833e803b11e401d400d803a02d402d801d00fa008485580f7090a45349ef8107008200340a780090fde15a40a581890cf2030c3f087670b1e1bb40318239188e174c0b84041803a01f4010884b001a053c0204021803a01f41188113003a1fbc06193e3001a00740a780211a0901162b4915080830e0c57b400d803a01f49aa801d00fa08c410d80090fde0034180868f003a103423391990eea01f476a848527be041c1e4889b11261d542e0889512364c9c3d5824b229a03dc04a86ed045616e40318c2300890036020800d0042007403e80090136051400e87ef009a0c044df8c510ba60632026c4850bce007403e86e721550086242801d00fa4f7c0838009229a42ac07b87e10ece163c03c8ef102f5003600e807d004200349aa807d019e12140f0400d801a008400e807d009e007403e81010462091c0be821b0d2201f462f8d25051a191402b8d32801b008400e807d029e0024027800d0202036424280c7020e4f7c12387e100d6015c3b3805f00f23bc4031804d0ca6075c27f91bc809b333c64b8d3304f2))) (q (ReplayFast.packedGroup 6 0x10340294007809601941318007071a012e005804b0fda017c6e1805680bf1fc4025c00b006a008c025801d00de00f411993e300ae0604206805e80e71fc402b407184c6016a037c00b1caa098c006805706ee016a02fcdc50d16086c02a404ba712017c0e5865f0446089c025809280bf4b6c6fe8b17087e01bc08a807100be015c1b7805a80bf2c5c6fe843f00de045402f407180be0082037c7c525de1f1421f8dfd25b62c5c004805700b60dbc01040078016001a036c379003501ae1bb834c80d3123c060406784c6011a032c7f90011018e00e805d137e00f2030c5f3090a0c948554003800631a202fc0031b6901760018b2680b7000c588405780062cba02ac0031671014e0018d0c80a3000c693404f800634ea026c003189d01260018c60808f000c570404580062eaa021c0031a7101060018d34807f000c65f403d80062c7201dc003173500e60018d148067000c5d1403180062c0a017c00319a100b60018c888053000c613402780063262012c003181d008e0018acc8043000c579401d80062ada00dc00319f100660018b34802f11c406f401588be3e2a007c003165e2c9c1ff8b1c801b000c2e5400b8006006a002c00d0016000c00283010cbe1a6c007400d871a0014180865f00161a6c00191a88017001418083b3000a0c040058153027235b40ac83450061002e002830107660014180807f0016197c19c90aa8017001418081530cbe120417181591ee24df483a84fb0326061c20b400980060dc2002d08b000a4ba43fb80058006001458e800906e21fb4131800d00163432006c003000a2c741b887f90019002e0018ec3189d00160029213001100160058009001a005c0028014802f0024005800d010a00561c6800315c22c9c1c983ff03763d5a006c00b001a0e34009c003001f0e0c581400d807a0022005c0090016000c0068d2718c22cbc1b887ed1d8500360048003007a33441c28b2e8017021400240098012002c9868003071a2c42005c37700134f8c9868007800619d459740038012098c0038003014a002c84e800f0d1200341c687ef000600e400a800f001a005c56b825115b900360018039002e1fbc00a80092686019c56c400b8006029484e800f000e002c34480030072005c24d80eb0fde3b0c1168015029e0eac235838d1b36004c591400b800600e400b868901d6211424d87ef1d8602940049343002a003c0f780271a4642342e9843702fa440c0ef8e41043e1dd408b839f02aa01dc0f58018800f000c01c80170fde00540528009268600340058bc11572001c84e848f02c603ea005c009001a000c3f780a50072005c761800b002a003c0e040198fde000c05280391bd200540048e411b4a087c111815500ee191a007c00300720294003800880174d0c6008007833203e2001c0070012000c3f780aa80074f8c00187ef000e008c004800f0016312401685168017002c34487ef000e008c001816100de0764689400f80061fbc0038015004600340048b9316aa00b41c1816e8017000c006800900164cdc5fc400b8006003400487ef000e008c016850e800f4f8c0078003000e007401080250d220592003c00f000e005c34787ef0d12000c2e986b311c6246c00c89410015001e00b80090fde001c18d81ed001e1a24001894b162a427458c85c7002639bc56a8775094e432a012d09d071a32da010c07d071a2e4a00ec0030fde02fc58a816101ba2b5200cc0170d1e1fbc0038009213a00646e38003001a0274624401989060024251891b06361fbc4bb805b24b1003e9f1800d00062fe41c68ac0801734141c68b128007007400180090fde002c0078023005a00640108025007600fa012c0030016003c00c80210fde008c00a800d005e076400687ef00be013a010c0090fde008c0168015001a19041438029168d006600487ef001e008c01680150016000c00680190042076434487ef004600545d48d25045234cc66788470bc2022c64b40218fde005432080a3012d003e00580030fde003c24780250066137c01086891e4a038a010c00f0016000c01284670042225448d86290f56003401980370c7a179c75091be806700943f78641050e0e3455640258fde001c00b804d0d1242741c687ef050e1a440048b2314d6171c4718e6f05e21dd416e400f80161a4400187ef001e00cc02084df006e06ac8c480250c8a332c2928b28808300243f7864104c6025a019c0030016003c00487ef000e005c84e82630fde009c0a3806900cd009e58f8ec315b1003e0068ac5001e00665a48641004d003e00687ef000e005c1108925213a224c0198c0a8017000c00487ef0032002c011802d001e0104014c6890fde123c79280a300a21a243f7848f1e4a0bc401480488083076401fc6890fde123c79280150599003e00487ef0016008c01680190006003c46f864503b234cc66780bb08a9003e3f78023002a003c3f78023002a1a2400180a30c7e046c5d282f100ae00a64218142801f07645d4400b80321a243f7800b0052123c79280e30032002c01486890fde123c792846f0d22120c84e826f0fc2003c3b48e6f0d6601e43ba88ef102e00fc15640298016006400484a30d22000c31e800d0052010401b80430355010632080248053000c00c800b0fde137c84e8641174e051c55740258fde2abc2928b788017) (q (ReplayFast.packedGroup 5 0x514018800702ea00740008203041606bc3078609009a0124233806880030514018800702ea05f40108065000a02340018001040e06bc0054001811a02240fb81450062001c0ba863d03da01940028025001a007424290ab000205cc8aa87e10056007c04084ad00523e241848f911ec2182c3038027005a0edc0344029890a08c400e814500621f3421483e107c6372401480611c7e281a000c0010079000e0a28031000e05d40be802103da001400181e51e5600063e287cd00023ccc79b871f0f3200ca010c0210076082a019c6fb0f423912012c065004a42740254025800e00340f68065028a00c400280330022004c0ba801d00aa002c49681af0086038475b400b871a0122003c007001a07b435082710f7a179c32981f8800f003401a81ed000d00169f1800b000a098c02040158026060400840138016004c02780248027002c02340078012001c3fc800e800f00749f18013071a001a009c0090bce38e43298ea10bf601640d38235126a1a840de80130029013e1c68004808f0194002400f801e01442018038806f01041c68037008e012400e838b00964a9c0134037803a05140278037071a011c0288ec30091013e2f386690096427405680f280970e141c6802e808f0544131932100830e34036403d9cd23e340fb8f2a80271744009403b8c86004a019c4c722c5003e025800e806300240024021811e004a00ec7ed001200660058004802300243fc800d071a00e2007c03307fe00ea003c03900a6013a002c00700de00c402b8005001e03441c48020800f28340074005800a4f8c0394005a7c6015c01e800f000a00740038047125a00dc01a800e800f001c9f18057001e001400c8063002200da00cc0070276003a003d3e300ae00f40078005003a10342338019000e033c71d8066800f001c9f18057007a003c002801d081a119c2478019095e225448d907b018e12140188231008e25dc9a48951140a47bc3d5877500ba045c0d48e15008200840b4827924123d82020c781001d006601893e300ae0da402d401380324f8c009804080ab439c48a40198026002c1c680188047008c208840f0071008e013840d0059004e3fb86610fb237d49fa84730d91003e00793e300ae0ddc038400f80be4c84023801300aa017c01180570fe201ac1bb838307fa016c018800f036e0174084840501b60c0c010401380be4c84009406f8706015a007c03d00ae102c037800e80bf017c02a93e30027015c84e801280bf008c023801d00be015c009846b0fe20ddc035895100b6104402e806fa54e008202fc68b2502017471a8851108a3574847803c80a726fc028404b880e) (ReplayFast.packedGroup 3 0xa000400380028003198400040078d3a0002002c7f70001000e3628001803201941c68001006e0112000c009003a0514003800302ea00044968010800300340328039028a000c004800702ea00049a98013002a271c24d8851233e2114345801700864274017400380ca0e3400280488003019400680050002000c026840d0091000e0328001001a008c0f6800f003a000c20683810e8200fc953816a80070514018800702ea019400089c710aa2494006802303da003c012801d0e8225dc00d87ab1b1e04446ed4001828a01940028031000e05d4000883f20f60e344e38048800300140be8065001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37325 : (runProg 6 (evenMask 217) (s37325,get4 s37325 0) p37325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h63 h80 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u122 := (R u126 (R u124 (R u106 Z2984 106) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s37325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z7581,(R u1 Z3 1)⟩,⟨Z585,Z4276,Z585,Z585⟩,⟨Z1415,Z5127,Z1415,Z1415⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6434,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z906,Z4532,Z906,Z906⟩,⟨(R u93 Z1534 93),Z5334,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),Z6808,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z288,Z3829,Z288,Z288⟩,⟨Z1029,Z4807,Z1029,Z1029⟩,⟨Z1815,Z5554,Z1815,Z1815⟩,⟨(R u49 Z2528 49),Z7151,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z471,Z4066,Z471,Z471⟩,⟨(R u24 Z1215 24),Z4961,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1948,Z6098,Z1948,Z1948⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7419 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3357,Z7610,(R u65 Z25 65)⟩,⟨(R Z613 u80 80),Z4327,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1444,Z5197,Z1444,Z1444⟩,⟨Z2220,(R Z6558 u122 122),Z2220,Z2220⟩⟩,⟨⟨Z173,Z3632,Z173,Z173⟩,⟨Z936,Z4733,Z936,Z936⟩,⟨(R u93 Z1582 93),Z5384,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6838,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3883,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1082 93),Z4839,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,Z5653,Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z7264,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u106 Z503 106),Z4123,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1287 93),Z4996,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2009 103),Z6182,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R Z7451 u16 16) u80 80),(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R (R Z2967 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,Z7703,(R u1 Z42 1)⟩,⟨(R Z695 u16 16),Z4381,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),Z5226,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2249,Z6626,Z2249,Z2249⟩⟩,⟨⟨Z189,Z3675,Z189,Z189⟩,⟨Z983,Z4755,Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5443,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u110 110),Z6949,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨(R u103 Z346 103),Z3991,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1144 u88 88),Z4906,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1853,Z5954,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7314,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z539,Z4147,Z539,Z539⟩,⟨(R Z1355 u122 122),Z5062,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2030,Z6270,Z2030,Z2030⟩,⟨(R u124 Z3083 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,Z7775,(R u1 Z90 1)⟩,⟨(R Z773 u80 80),Z4451,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1496 93),Z5263,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6753,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩⟩,⟨⟨Z262,Z3756,Z262,Z262⟩,⟨(R u24 Z1000 24),Z4779,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u106 Z1756 106),Z5511,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2508 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z392,Z4015,Z392,Z392⟩,⟨(R Z1197 u88 88),Z4932,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1869,Z6026,Z1869,Z1869⟩,⟨Z2734,(R (R Z7400 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z559,Z4212,Z559,Z559⟩,⟨Z1389,Z5091,Z1389,Z1389⟩,⟨Z2069,Z6350,Z2069,Z2069⟩,⟨(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),Z7513,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3323,Z7586,(R u1 Z8 1)⟩,⟨(R Z590 u16 16),Z4294,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1421,Z5138,Z1421,Z1421⟩,⟨Z2196,Z6494,Z2196,Z2196⟩⟩,⟨⟨Z141,Z3585,Z141,Z141⟩,⟨Z921,Z4536,Z921,Z921⟩,⟨(R u29 Z1554 29),Z5347,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z6814,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z293,Z3847,Z293,Z293⟩,⟨(R Z1036 u88 88),Z4815,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,Z5589,Z1821,Z1821⟩,⟨(R u49 Z2532 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z4075,Z488,Z488⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4969,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1956,Z6114,Z1956,Z1956⟩,⟨(R u56 (R u24 Z2849 24) 56),(R (R Z7435 u16 16) u80 80),(R u56 (R u24 Z2849 24) 56),(R u56 (R u24 Z2849 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R Z7615 u122 122),(R u65 Z29 65)⟩,⟨(R Z617 u80 80),Z4334,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 Z1448 124),Z5208,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2229,Z6574,Z2229,Z2229⟩⟩,⟨⟨Z177,Z3639,Z177,Z177⟩,⟨Z959,Z4737,Z959,Z959⟩,⟨Z1606,Z5419,Z1606,Z1606⟩,⟨Z2447,Z6868,Z2447,Z2447⟩⟩,⟨⟨Z331,Z3974,Z331,Z331⟩,⟨(R u24 Z1096 24),Z4849,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1837,Z5666,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,⟨Z1304,Z5006,Z1304,Z1304⟩,⟨(R u103 Z2015 103),Z6202,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R Z7455 u16 16) u80 80),(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R (R Z2972 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,Z7710,(R u65 Z62 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4386,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1475 29),Z5236,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6649,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩⟩,⟨⟨Z193,Z3718,Z193,Z193⟩,⟨Z988,Z4759,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5449,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6962,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨(R u24 Z356 24),Z3996,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1152 24),Z4910,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1857,Z5974,Z1857,Z1857⟩,⟨(R u124 Z2662 124),Z7328,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z544,Z4155,Z544,Z544⟩,⟨(R Z1359 u122 122),Z5068,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2045,(R (R Z6298 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u124 Z3087 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,Z7814,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4472,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z5298,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R Z6782 u16 16) u80 80),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩⟩,⟨⟨Z267,Z3761,Z267,Z267⟩,⟨Z1004,Z4787,Z1004,Z1004⟩,⟨(R Z1788 u39 39),Z5521,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2512 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4030,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u24 Z1203 24),Z4941,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6042 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u126 Z2769 126),(R (R Z7404 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z563,Z4220,Z563,Z563⟩,⟨Z1396,Z5097,Z1396,Z1396⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6374,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u63 (R Z3235 u61 61) 63),Z7520,(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3333,Z7596,(R u1 Z16 1)⟩,⟨Z599,Z4314,Z599,Z599⟩,⟨Z1430,Z5148,Z1430,Z1430⟩,⟨Z2203,Z6510,Z2203,Z2203⟩⟩,⟨⟨Z161,Z3596,Z161,Z161⟩,⟨Z926,Z4571,Z926,Z926⟩,⟨(R u29 Z1564 29),Z5358,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6829,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z297,Z3857,Z297,Z297⟩,⟨(R Z1040 u88 88),Z4821,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1825,Z5599,Z1825,Z1825⟩,⟨(R u113 Z2552 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4082,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1254,Z4979,Z1254,Z1254⟩,⟨Z1969,Z6134,Z1969,Z1969⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R (R Z7441 u16 16) u80 80) u122 122),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,Z7688,(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4351,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1452 124),Z5212,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2236,Z6594,Z2236,Z2236⟩⟩,⟨⟨Z181,Z3645,Z181,Z181⟩,⟨Z968,Z4741,Z968,Z968⟩,⟨(R (R Z1653 u80 80) u88 88),Z5425,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2458 u16 16),Z6900,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u103 Z335 103),Z3979,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1111 24),Z4859,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1844,Z5708,Z1844,Z1844⟩,⟨(R u113 Z2602 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,⟨Z1321,Z5023,Z1321,Z1321⟩,⟨(R u103 Z2022 103),(R (R Z6233 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 Z3018 63),(R (R Z7461 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,Z7716,(R u65 Z66 65)⟩,⟨(R Z746 u16 16),Z4403,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),Z5247,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2270 106),(R Z6690 u122 122),(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z992,Z4769,Z992,Z992⟩,⟨(R Z1734 u42 42),Z5459,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2496 49),Z7008,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u24 Z363 24),Z4004,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1167,Z4922,Z1167,Z1167⟩,⟨Z1861,Z5994,Z1861,Z1861⟩,⟨(R u124 Z2674 124),Z7349,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z548,Z4171,Z548,Z548⟩,⟨Z1369,Z5076,Z1369,Z1369⟩,⟨(R u56 Z2049 56),(R (R Z6318 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3098 124),Z7490,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4493,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z5317,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z276,Z3765,Z276,Z276⟩,⟨(R u24 Z1008 24),Z4793,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z1797 103),Z5527,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2516 113),Z7086,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1207 24),Z4947,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6062,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u126 Z2780 126),(R (R (R Z7408 u16 16) u80 80) u122 122),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z568,Z4253,Z568,Z568⟩,⟨Z1407,Z5106,Z1407,Z1407⟩,⟨(R u109 Z2128 109),Z6394,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 (R u56 Z3273 56) 63),Z7533,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R Z7602 u122 122),(R u65 Z21 65)⟩,⟨Z606,Z4321,Z606,Z606⟩,⟨Z1440,Z5193,Z1440,Z1440⟩,⟨Z2211,Z6538,Z2211,Z2211⟩⟩,⟨⟨Z165,Z3616,Z165,Z165⟩,⟨Z931,Z4603,Z931,Z931⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5368,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6834,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z308,Z3875,Z308,Z308⟩,⟨Z1065,Z4829,Z1065,Z1065⟩,⟨Z1829,Z5611,Z1829,Z1829⟩,⟨(R Z2574 u122 122),Z7202,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,⟨(R u29 Z1266 29),Z4985,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z1975 u110 110),Z6154,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u49 Z2895 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3422,Z7698,(R u1 Z38 1)⟩,⟨Z671,Z4377,Z671,Z671⟩,⟨Z1456,Z5222,Z1456,Z1456⟩,⟨Z2240,Z6606,Z2240,Z2240⟩⟩,⟨⟨Z185,Z3654,Z185,Z185⟩,⟨Z972,Z4751,Z972,Z972⟩,⟨(R (R Z1657 u80 80) u88 88),Z5433,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2466,Z6931,Z2466,Z2466⟩⟩,⟨⟨(R u103 Z342 103),Z3984,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1139,Z4871,Z1139,Z1139⟩,⟨Z1849,Z5720,Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z530,Z4142,Z530,Z530⟩,⟨Z1327,Z5058,Z1327,Z1327⟩,⟨(R u103 Z2026 103),Z6254,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3033 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,Z7740,(R u65 Z70 65)⟩,⟨Z750,Z4426,Z750,Z750⟩,⟨(R u93 Z1490 93),Z5253,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2275,Z6718,Z2275,Z2275⟩⟩,⟨⟨Z244,Z3735,Z244,Z244⟩,⟨(R u24 Z996 24),Z4773,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u106 Z1749 106),Z5476,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2502 49),(R Z7035 u122 122),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u24 Z372 24),Z4010,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1192,Z4926,Z1192,Z1192⟩,⟨Z1865,Z6014,Z1865,Z1865⟩,⟨(R u113 Z2713 113),Z7376,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z555,Z4196,Z555,Z555⟩,⟨Z1381,Z5083,Z1381,Z1381⟩,⟨(R u103 Z2058 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),Z7495,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z894,Z4516,Z894,Z894⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5327,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2318 109),Z6795,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z284,Z3794,Z284,Z284⟩,⟨Z1019,Z4801,Z1019,Z1019⟩,⟨(R u103 Z1808 103),Z5537,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2521 113),(R Z7092 u122 122),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4061,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4955,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z7413 u16 16) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z575,Z4262,Z575,Z575⟩,⟨Z1411,Z5116,Z1411,Z1411⟩,⟨(R u106 Z2177 106),Z6414,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 (R u124 Z3303 124) 126),Z7551,(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,Z7583,(R u1 Z4 1)⟩,⟨(R Z586 u16 16),Z4278,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1416,Z5129,Z1416,Z1416⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6438 u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z129 65),Z3578,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z907,Z4533,Z907,Z907⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5335,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2326 109),Z6810,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨Z1030,Z4808,Z1030,Z1030⟩,⟨Z1818,Z5572,Z1818,Z1818⟩,⟨(R u49 Z2529 49),Z7157,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z476,Z4070,Z476,Z476⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4966,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1949,Z6102,Z1949,Z1949⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7421 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3359,Z7611,(R u65 Z26 65)⟩,⟨(R Z614 u80 80),Z4328,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1445,Z5198,Z1445,Z1445⟩,⟨Z2223,Z6562,Z2223,Z2223⟩⟩,⟨⟨Z174,Z3633,Z174,Z174⟩,⟨Z941,Z4734,Z941,Z941⟩,⟨(R u93 Z1590 93),Z5385,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z6847,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z328,Z3884,Z328,Z328⟩,⟨(R u93 Z1083 93),Z4840,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z5654,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z7271,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u106 Z504 106),Z4124,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1292 93),Z4997,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2010 103),Z6190,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R Z7452 u16 16) u80 80),(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R (R Z2969 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,Z7704,(R u1 Z43 1)⟩,⟨Z696,Z4382,Z696,Z696⟩,⟨(R u29 Z1469 29),Z5229,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2251,Z6630,Z2251,Z2251⟩⟩,⟨⟨Z190,Z3679,Z190,Z190⟩,⟨Z984,Z4756,Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5444,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6951,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z347,Z3992,Z347,Z347⟩,⟨(R Z1145 u88 88),Z4907,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1854,Z5958,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z7316,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,⟨(R Z1356 u122 122),Z5063,(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨Z2041,Z6278,Z2041,Z2041⟩,⟨(R u124 Z3084 124),(R (R Z7478 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,Z7781,(R u1 Z91 1)⟩,⟨(R Z774 u80 80),Z4452,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5271,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u106 Z2281 106),Z6763,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z263,Z3758,Z263,Z263⟩,⟨(R u24 Z1001 24),Z4784,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1761,Z5512,Z1761,Z1761⟩,⟨(R u113 Z2509 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4016,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1198 u88 88),Z4937,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1870,Z6030,Z1870,Z1870⟩,⟨(R u56 Z2746 56),(R (R Z7401 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z560,Z4214,Z560,Z560⟩,⟨Z1392,Z5092,Z1392,Z1392⟩,⟨(R Z2082 u120 120),Z6358,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 Z3216 63),Z7515,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3324,Z7587,(R u1 Z9 1)⟩,⟨(R Z591 u16 16),Z4295,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1424,Z5139,Z1424,Z1424⟩,⟨Z2197,Z6498,Z2197,Z2197⟩⟩,⟨⟨Z148,Z3589,Z148,Z148⟩,⟨Z922,Z4556,Z922,Z922⟩,⟨(R u29 Z1555 29),Z5353,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),(R Z6815 u122 122),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z294,Z3848,Z294,Z294⟩,⟨(R Z1037 u88 88),Z4816,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,Z5592,Z1822,Z1822⟩,⟨Z2548,(R (R Z7191 u16 16) u80 80),Z2548,Z2548⟩⟩,⟨⟨(R u106 Z489 106),Z4078,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4970,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1962,Z6118,Z1962,Z1962⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7436 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,Z7616,(R u65 Z30 65)⟩,⟨Z618,Z4336,Z618,Z618⟩,⟨(R u124 Z1449 124),Z5209,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2230,Z6578,Z2230,Z2230⟩⟩,⟨⟨Z178,Z3641,Z178,Z178⟩,⟨Z960,Z4738,Z960,Z960⟩,⟨(R u24 Z1617 24),Z5420,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2452,Z6877,Z2452,Z2452⟩⟩,⟨⟨Z332,Z3975,Z332,Z332⟩,⟨(R u24 Z1098 24),Z4850,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1838,Z5674,Z1838,Z1838⟩,⟨(R u49 Z2589 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z513,Z4131,Z513,Z513⟩,⟨Z1307,Z5007,Z1307,Z1307⟩,⟨(R u103 Z2016 103),Z6206,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2999,(R (R (R Z7458 u16 16) u80 80) u122 122),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,Z7713,(R u65 Z63 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4399,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1478 29),Z5238,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2267 u60 60),Z6650,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z194,Z3719,Z194,Z194⟩,⟨Z989,Z4762,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z6970,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z357,Z3997,Z357,Z357⟩,⟨(R u24 Z1154 24),Z4912,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1858,Z5978,Z1858,Z1858⟩,⟨(R u124 Z2663 124),Z7330,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z545,Z4156,Z545,Z545⟩,⟨Z1360,Z5073,Z1360,Z1360⟩,⟨(R u56 Z2046 56),(R (R Z6306 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3095 124),(R (R (R Z7486 u16 16) u80 80) u122 122),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,(R Z7816 u122 122),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4474,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),Z5313,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 Z2287 124),(R (R Z6783 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z268,Z3762,Z268,Z268⟩,⟨Z1005,Z4788,Z1005,Z1005⟩,⟨Z1789,Z5522,Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z7082,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4031,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u24 Z1204 24),Z4942,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z1905 109),Z6046,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R (R Z7405 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z564,Z4231,Z564,Z564⟩,⟨Z1400,Z5102,Z1400,Z1400⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6378,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7524,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z7597,(R u1 Z18 1)⟩,⟨Z600,Z4316,Z600,Z600⟩,⟨(R Z1437 u60 60),Z5159,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2205,Z6518,Z2205,Z2205⟩⟩,⟨⟨Z162,Z3613,Z162,Z162⟩,⟨Z927,Z4572,Z927,Z927⟩,⟨(R u29 Z1565 29),Z5363,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z6830,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z298,Z3861,Z298,Z298⟩,⟨(R Z1041 u88 88),Z4826,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1826,Z5602,Z1826,Z1826⟩,⟨(R u113 Z2554 113),(R (R (R Z7199 u16 16) u80 80) u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z496,Z4083,Z496,Z496⟩,⟨(R u29 Z1255 29),Z4980,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1971 u110 110),Z6138,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7442 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩⟩,⟨⟨⟨Z35,Z3388,Z7690,Z35⟩,⟨(R u109 (R u93 Z660 93) 109),Z4352,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1453,Z5213,Z1453,Z1453⟩,⟨Z2237,Z6597,Z2237,Z2237⟩⟩,⟨⟨Z182,Z3647,Z182,Z182⟩,⟨Z969,Z4742,Z969,Z969⟩,⟨(R Z1654 u88 88),Z5426,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2459 u16 16),(R (R Z6902 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u103 Z336 103),Z3980,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1114,Z4862,Z1114,Z1114⟩,⟨Z1845,Z5711,Z1845,Z1845⟩,⟨(R u113 Z2603 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z524,Z4138,Z524,Z524⟩,⟨Z1322,Z5024,Z1322,Z1322⟩,⟨(R u103 Z2023 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z3023 u60 60),(R (R Z7462 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R Z7727 u122 122),(R u65 Z67 65)⟩,⟨(R Z747 u16 16),Z4404,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),Z5248,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6694,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z993,Z4770,Z993,Z993⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z7015,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4006,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1174,Z4923,Z1174,Z1174⟩,⟨Z1862,Z5998,Z1862,Z1862⟩,⟨(R Z2677 u120 120),Z7351,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z550,Z4172,Z550,Z550⟩,⟨Z1370,Z5077,Z1370,Z1370⟩,⟨(R u56 Z2050 56),(R (R Z6322 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7491,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4495,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5318,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z277,Z3767,Z277,Z277⟩,⟨Z1009,Z4794,Z1009,Z1009⟩,⟨(R u103 Z1798 103),Z5532,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2517 113),Z7088,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4052,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4952,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨(R Z2783 u120 120),(R (R Z7409 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z569,Z4254,Z569,Z569⟩,⟨Z1408,Z5109,Z1408,Z1408⟩,⟨(R u106 Z2164 106),Z6398,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3274 63),Z7538,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7603,(R u65 Z22 65)⟩,⟨Z607,Z4322,Z607,Z607⟩,⟨Z1441,Z5194,Z1441,Z1441⟩,⟨Z2212,Z6542,Z2212,Z2212⟩⟩,⟨⟨Z166,Z3618,Z166,Z166⟩,⟨Z932,Z4604,Z932,Z932⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5373,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2409 109),Z6835,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z314,Z3880,Z314,Z314⟩,⟨(R u93 Z1070 93),Z4832,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5619,Z1830,Z1830⟩,⟨Z2575,Z7208,Z2575,Z2575⟩⟩,⟨⟨(R u106 Z500 106),Z4103,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1267 29),Z4986,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1976 u110 110),Z6166,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2933 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3427,Z7700,(R u1 Z39 1)⟩,⟨(R Z692 u16 16),Z4378,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u124 Z1457 124),Z5223,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2241,Z6614,Z2241,Z2241⟩⟩,⟨⟨Z186,Z3656,Z186,Z186⟩,⟨Z979,Z4752,Z979,Z979⟩,⟨(R (R Z1658 u80 80) u88 88),Z5434,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2467,(R (R Z6932 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z343,Z3986,Z343,Z343⟩,⟨Z1140,Z4889,Z1140,Z1140⟩,⟨Z1850,Z5738,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7307,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z531,Z4143,Z531,Z531⟩,⟨Z1328,Z5059,Z1328,Z1328⟩,⟨(R u103 Z2027 103),Z6258,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3034 124),(R (R (R Z7471 u16 16) u80 80) u122 122),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,Z7747,(R u65 Z71 65)⟩,⟨Z768,Z4432,Z768,Z768⟩,⟨(R u93 Z1491 93),Z5258,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2276 124),Z6730,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z247,Z3738,Z247,Z247⟩,⟨Z997,Z4774,Z997,Z997⟩,⟨Z1751,Z5494,Z1751,Z1751⟩,⟨(R u49 Z2505 49),Z7039,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z380,Z4012,Z380,Z380⟩,⟨Z1193,Z4927,Z1193,Z1193⟩,⟨Z1866,(R Z6018 u122 122),Z1866,Z1866⟩,⟨(R u113 Z2714 113),Z7382,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z556,Z4203,Z556,Z556⟩,⟨Z1383,Z5088,Z1383,Z1383⟩,⟨(R u103 Z2060 103),(R (R (R Z6338 u16 16) u80 80) u122 122),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u126 (R (R Z3206 u122 122) u125 125) 126),(R Z7498 u122 122),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z903,Z4518,Z903,Z903⟩,⟨(R u93 Z1531 93),Z5328,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z6799,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z285,Z3797,Z285,Z285⟩,⟨Z1023,Z4802,Z1023,Z1023⟩,⟨(R u103 Z1809 103),Z5542,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2524 49),Z7093,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z4062,Z455,Z455⟩,⟨(R u24 Z1212 24),Z4956,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1943,Z6086,Z1943,Z1943⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7414 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z579,Z4266,Z579,Z579⟩,⟨Z1412,Z5118,Z1412,Z1412⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6418,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),Z7578,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,Z7584,(R u1 Z5 1)⟩,⟨(R Z587 u16 16),Z4280,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1418,Z5132,Z1418,Z1418⟩,⟨Z2189,Z6442,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z130 65),Z3581,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z908,Z4534,Z908,Z908⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5342,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z6811,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩⟩,⟨⟨Z290,Z3831,Z290,Z290⟩,⟨Z1031,Z4813,Z1031,Z1031⟩,⟨Z1819,Z5587,Z1819,Z1819⟩,⟨(R u49 Z2530 49),(R Z7171 u122 122),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z483 u42 42),Z4073,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4967,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1950,Z6106,Z1950,Z1950⟩,⟨(R u56 Z2846 56),(R (R Z7422 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3372,Z7613,(R u65 Z27 65)⟩,⟨Z615,Z4330,Z615,Z615⟩,⟨(R u124 Z1446 124),Z5199,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2224,Z6566,Z2224,Z2224⟩⟩,⟨⟨Z175,Z3635,Z175,Z175⟩,⟨Z957,Z4735,Z957,Z957⟩,⟨(R u93 Z1591 93),Z5403,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6855,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z329,Z3885,Z329,Z329⟩,⟨Z1091,Z4843,Z1091,Z1091⟩,⟨Z1835,Z5657,Z1835,Z1835⟩,⟨(R u49 Z2586 49),Z7277,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u106 Z505 106),Z4126,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1293 93),Z5002,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2011 103),Z6194,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7453 u16 16) u80 80),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,Z7705,(R u1 Z44 1)⟩,⟨Z714,Z4383,Z714,Z714⟩,⟨(R u29 Z1470 29),Z5230,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2260,Z6638,Z2260,Z2260⟩⟩,⟨⟨Z191,Z3691,Z191,Z191⟩,⟨Z985,Z4757,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5445,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6953,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z353,Z3993,Z353,Z353⟩,⟨(R Z1147 u88 88),Z4908,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1855,Z5966,Z1855,Z1855⟩,⟨Z2628,Z7324,Z2628,Z2628⟩⟩,⟨⟨Z542,Z4151,Z542,Z542⟩,⟨(R Z1357 u122 122),Z5064,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R u56 Z2042 56),Z6290,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3085 124),(R (R Z7481 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,(R Z7795 u122 122),(R u1 Z92 1)⟩,⟨Z776,Z4470,Z776,Z776⟩,⟨Z1500,Z5279,Z1500,Z1500⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6778,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩⟩,⟨⟨Z264,Z3759,Z264,Z264⟩,⟨(R u24 Z1002 24),Z4785,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1765,Z5515,Z1765,Z1765⟩,⟨(R u113 Z2510 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4027,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1199 u88 88),Z4938,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨(R u56 Z2750 56),(R (R Z7402 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z561,Z4216,Z561,Z561⟩,⟨Z1394,Z5093,Z1394,Z1394⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨(R u63 (R Z3232 u61 61) 63),Z7516,(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3326,Z7588,(R u1 Z11 1)⟩,⟨Z593,Z4296,Z593,Z593⟩,⟨Z1425,Z5142,Z1425,Z1425⟩,⟨Z2198,Z6502,Z2198,Z2198⟩⟩,⟨⟨Z158,Z3591,Z158,Z158⟩,⟨Z923,Z4567,Z923,Z923⟩,⟨(R u29 Z1556 29),Z5354,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z6816,Z2382,Z2382⟩⟩,⟨⟨Z295,Z3854,Z295,Z295⟩,⟨(R Z1038 u88 88),Z4817,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1823,Z5593,Z1823,Z1823⟩,⟨(R u113 Z2549 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z491,Z4079,Z491,Z491⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4973,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1963,Z6126,Z1963,Z1963⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7437 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,Z7617,(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4348,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,Z5210,Z1450,Z1450⟩,⟨Z2232,Z6586,Z2232,Z2232⟩⟩,⟨⟨Z179,Z3642,Z179,Z179⟩,⟨Z962,Z4739,Z962,Z962⟩,⟨(R u24 Z1624 24),Z5421,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2456,Z6880,Z2456,Z2456⟩⟩,⟨⟨(R u103 Z333 103),Z3976,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1107 24),Z4853,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1840,Z5675,Z1840,Z1840⟩,⟨(R u49 Z2590 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z518,Z4133,Z518,Z518⟩,⟨Z1310,Z5012,Z1310,Z1310⟩,⟨(R u103 Z2020 103),Z6210,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u63 Z3011 63),(R (R Z7459 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z7714,(R u65 Z64 65)⟩,⟨(R Z722 u110 110),Z4401,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5241,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2268 u42 42) u60 60),Z6658,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3722,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z990 24),Z4763,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1712,Z5455,Z1712,Z1712⟩,⟨(R u49 Z2492 49),Z6983,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3998,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1155 24),Z4915,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1859,Z5986,Z1859,Z1859⟩,⟨(R u124 Z2668 124),Z7345,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z546,Z4167,Z546,Z546⟩,⟨Z1364,Z5074,Z1364,Z1364⟩,⟨(R u56 Z2047 56),(R (R Z6310 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3096 124),(R (R (R Z7487 u16 16) u80 80) u122 122),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,Z7829,(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4479,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),Z5314,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 Z2288 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨(R u24 Z1006 24),Z4789,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1791 u39 39),Z5523,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2514 113),Z7084,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4032,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4943,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z1906 109),Z6050,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 Z2777 126),(R (R Z7406 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z565,Z4235,Z565,Z565⟩,⟨Z1402,Z5103,Z1402,Z1402⟩,⟨(R u109 Z2121 109),Z6386,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3264,Z7530,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7600,(R u65 Z19 65)⟩,⟨Z601,Z4317,Z601,Z601⟩,⟨(R Z1438 u60 60),Z5160,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2209,Z6526,Z2209,Z2209⟩⟩,⟨⟨Z163,Z3614,Z163,Z163⟩,⟨Z928,Z4599,Z928,Z928⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5364,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6831,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z299,Z3866,Z299,Z299⟩,⟨Z1042,Z4827,Z1042,Z1042⟩,⟨Z1827,Z5603,Z1827,Z1827⟩,⟨(R u113 Z2555 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,⟨(R u29 Z1260 29),Z4981,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1972 u110 110),Z6142,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u56 (R u24 Z2860 24) 56),(R (R Z7443 u16 16) u80 80),(R u56 (R u24 Z2860 24) 56),(R u56 (R u24 Z2860 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,Z7696,(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4369,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1454 124),Z5216,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2238,Z6598,Z2238,Z2238⟩⟩,⟨⟨Z183,Z3649,Z183,Z183⟩,⟨Z970,Z4745,Z970,Z970⟩,⟨(R Z1655 u80 80),Z5431,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2460 u16 16),Z6916,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z340,Z3982,Z340,Z340⟩,⟨Z1128,Z4863,Z1128,Z1128⟩,⟨Z1847,Z5712,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z525,Z4139,Z525,Z525⟩,⟨Z1323,Z5042,Z1323,Z1323⟩,⟨(R u103 Z2024 103),Z6238,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z3028 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,Z7728,(R u65 Z68 65)⟩,⟨(R Z748 u16 16),Z4422,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),Z5249,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2272 106),(R Z6706 u122 122),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R u65 Z227 65),Z3732,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z994 24),Z4771,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1736 u42 42),Z5467,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2498 49),Z7021,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z366,Z4007,Z366,Z366⟩,⟨Z1186,Z4924,Z1186,Z1186⟩,⟨Z1863,Z6002,Z1863,Z1863⟩,⟨Z2681,Z7361,Z2681,Z2681⟩⟩,⟨⟨Z551,Z4192,Z551,Z551⟩,⟨Z1376,Z5079,Z1376,Z1376⟩,⟨(R Z2052 u39 39),(R (R Z6326 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7492,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4496,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),Z5321,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2303 45),(R (R Z6792 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z281,Z3780,Z281,Z281⟩,⟨Z1017,Z4799,Z1017,Z1017⟩,⟨Z1799,Z5533,Z1799,Z1799⟩,⟨(R u113 Z2518 113),Z7089,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4055,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1209 24),Z4953,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1931,Z6070,Z1931,Z1931⟩,⟨Z2787,(R (R Z7410 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z573,Z4256,Z573,Z573⟩,⟨Z1409,Z5110,Z1409,Z1409⟩,⟨(R u106 Z2166 106),Z6406,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u56 Z3284 56),Z7546,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,Z7604,(R u65 Z23 65)⟩,⟨Z611,Z4325,Z611,Z611⟩,⟨Z1442,Z5195,Z1442,Z1442⟩,⟨Z2215,Z6546,Z2215,Z2215⟩⟩,⟨⟨Z167,Z3619,Z167,Z167⟩,⟨Z933,Z4675,Z933,Z933⟩,⟨(R u93 Z1580 93),Z5376,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6836 u122 122),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z321,Z3881,Z321,Z321⟩,⟨(R u93 Z1076 93),Z4833,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5620,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z7220,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u106 Z501 106),Z4104,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1281 93),Z4991,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2004 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2934 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3430,Z7701,(R u1 Z40 1)⟩,⟨(R Z693 u16 16),Z4379,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u124 Z1458 124),Z5224,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2242,(R Z6618 u122 122),Z2242,Z2242⟩⟩,⟨⟨Z187,Z3671,Z187,Z187⟩,⟨Z980,Z4753,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5437,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2469,(R (R Z6944 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u103 Z344 103),Z3988,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1142 u88 88),Z4904,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1851,Z5774,Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z7309,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z536,Z4144,Z536,Z536⟩,⟨Z1347,Z5060,Z1347,Z1347⟩,⟨(R u103 Z2028 103),Z6262,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3035 124),(R (R Z7472 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z7753,Z88⟩,⟨(R Z771 u80 80),Z4435,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),Z5259,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2277,Z6747,Z2277,Z2277⟩⟩,⟨⟨Z256,Z3739,Z256,Z256⟩,⟨Z998,Z4775,Z998,Z998⟩,⟨(R u106 Z1753 106),Z5509,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2506 113),Z7054,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z383,Z4013,Z383,Z383⟩,⟨(R Z1195 u88 88),Z4928,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1867,Z6022,Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R Z7396 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z557,Z4210,Z557,Z557⟩,⟨Z1386,Z5089,Z1386,Z1386⟩,⟨(R u103 Z2063 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),Z7499,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z904,Z4519,Z904,Z904⟩,⟨(R u93 Z1532 93),Z5330,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),Z6805,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z286,Z3799,Z286,Z286⟩,⟨Z1024,Z4803,Z1024,Z1024⟩,⟨(R u103 Z1810 103),Z5545,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2525 49),(R Z7125 u122 122),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z4063,Z459,Z459⟩,⟨(R u24 Z1213 24),Z4957,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1945,(R Z6090 u122 122),Z1945,Z1945⟩,⟨(R u103 Z2829 103),(R (R Z7416 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z580,Z4270,Z580,Z580⟩,⟨Z1413,Z5121,Z1413,Z1413⟩,⟨(R (R u106 Z2184 106) u110 110),Z6422,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u124 Z3309 124),Z7579,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3321,(R Z7585 u122 122),(R u1 Z7 1)⟩,⟨(R Z588 u16 16),Z4292,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1419,Z5133,Z1419,Z1419⟩,⟨Z2194,Z6446,Z2194,Z2194⟩⟩,⟨⟨Z139,Z3582,Z139,Z139⟩,⟨Z920,Z4535,Z920,Z920⟩,⟨Z1553,Z5343,Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z6813,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z291,Z3843,Z291,Z291⟩,⟨Z1035,Z4814,Z1035,Z1035⟩,⟨Z1820,Z5588,Z1820,Z1820⟩,⟨(R u49 Z2531 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z486,Z4074,Z486,Z486⟩,⟨(R u24 Z1218 24),Z4968,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1951,(R (R Z6110 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7434 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z7614,(R u65 Z28 65)⟩,⟨(R Z616 u80 80),Z4332,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1447,Z5203,Z1447,Z1447⟩,⟨Z2225,Z6570,Z2225,Z2225⟩⟩,⟨⟨Z176,Z3637,Z176,Z176⟩,⟨Z958,Z4736,Z958,Z958⟩,⟨(R u93 Z1593 93),Z5418,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6862,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z330 103),Z3886,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1095,Z4844,Z1095,Z1095⟩,⟨Z1836,Z5658,Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R Z7291 u122 122),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z506,Z4127,Z506,Z506⟩,⟨(R u93 Z1299 93),Z5003,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2013 103),Z6198,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2971 u42 42) u62 62),(R (R Z7454 u16 16) u80 80),(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R Z7709 u122 122),(R u1 Z45 1)⟩,⟨(R (R Z719 u80 80) u110 110),Z4384,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1471 29),Z5235,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2263 u42 42) u60 60),Z6646,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩⟩,⟨⟨Z192,Z3716,Z192,Z192⟩,⟨Z986,Z4758,Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5448,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6958,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z354,Z3994,Z354,Z354⟩,⟨Z1148,Z4909,Z1148,Z1148⟩,⟨Z1856,(R (R Z5970 u16 16) u80 80),Z1856,Z1856⟩,⟨(R Z2652 u60 60),Z7325,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z543,Z4152,Z543,Z543⟩,⟨(R Z1358 u122 122),Z5067,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u56 Z2044 56),(R (R Z6294 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3086 124),(R (R Z7482 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,Z7802,(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4471,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5280,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2283 106),(R (R Z6780 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z265,Z3760,Z265,Z265⟩,⟨Z1003,Z4786,Z1003,Z1003⟩,⟨(R Z1787 u39 39),Z5516,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2511 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4028,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1200,Z4939,Z1200,Z1200⟩,⟨(R u45 Z1880 45),Z6038,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u126 Z2768 126),(R (R Z7403 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z562,Z4219,Z562,Z562⟩,⟨Z1395,Z5096,Z1395,Z1395⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6366,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u63 (R Z3234 u61 61) 63),(R Z7519 u122 122),(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3328,Z7590,(R u1 Z12 1)⟩,⟨Z594,Z4313,Z594,Z594⟩,⟨Z1427,Z5143,Z1427,Z1427⟩,⟨Z2199,Z6506,Z2199,Z2199⟩⟩,⟨⟨Z159,Z3595,Z159,Z159⟩,⟨Z924,Z4568,Z924,Z924⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5357,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2383 45),Z6817,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z296,Z3855,Z296,Z296⟩,⟨Z1039,Z4820,Z1039,Z1039⟩,⟨Z1824,Z5598,Z1824,Z1824⟩,⟨(R u113 Z2551 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4080,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u24 Z1222 24),Z4974,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z1966,Z6130,Z1966,Z1966⟩,⟨(R u56 (R u24 Z2855 24) 56),(R (R Z7438 u16 16) u80 80),(R u56 (R u24 Z2855 24) 56),(R u56 (R u24 Z2855 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z7628,(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4350,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1451,Z5211,Z1451,Z1451⟩,⟨Z2235,(R Z6590 u122 122),Z2235,Z2235⟩⟩,⟨⟨Z180,Z3644,Z180,Z180⟩,⟨Z967,Z4740,Z967,Z967⟩,⟨(R Z1629 u16 16),Z5422,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2457 u16 16),(R Z6882 u122 122),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z334,Z3978,Z334,Z334⟩,⟨(R u24 Z1108 24),Z4854,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1843,Z5693,Z1843,Z1843⟩,⟨(R u49 Z2591 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z519,Z4134,Z519,Z519⟩,⟨Z1311,Z5015,Z1311,Z1311⟩,⟨(R u103 Z2021 103),Z6218,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 Z3016 63),(R (R Z7460 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R Z7715 u122 122),(R u65 Z65 65)⟩,⟨Z724,Z4402,Z724,Z724⟩,⟨(R u93 Z1484 93),Z5242,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2269 106),(R Z6662 u122 122),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R u1 Z206 1),Z3724,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z991,Z4768,Z991,Z991⟩,⟨Z1731,Z5458,Z1731,Z1731⟩,⟨(R u49 Z2494 49),(R Z6989 u122 122),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z360,Z4003,Z360,Z360⟩,⟨(R u24 Z1158 24),Z4916,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1860,Z5990,Z1860,Z1860⟩,⟨(R u124 Z2669 124),Z7346,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z547,Z4168,Z547,Z547⟩,⟨Z1368,Z5075,Z1368,Z1368⟩,⟨Z2048,(R (R Z6314 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u124 Z3097 124),(R (R Z7488 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R Z7831 u122 122),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4491,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z5316,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2297 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z275,Z3764,Z275,Z275⟩,⟨(R u24 Z1007 24),Z4790,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z1796 103),Z5526,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2515 113),Z7085,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z406,Z4050,Z406,Z406⟩,⟨(R u24 Z1206 24),Z4946,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6058,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u126 Z2778 126),(R (R Z7407 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z567,Z4236,Z567,Z567⟩,⟨Z1406,Z5104,Z1406,Z1406⟩,⟨(R u109 Z2122 109),(R Z6390 u122 122),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u56 Z3272 56) 63),Z7532,(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7601,(R u65 Z20 65)⟩,⟨Z605,Z4318,Z605,Z605⟩,⟨(R Z1439 u60 60),Z5178,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2210,Z6534,Z2210,Z2210⟩⟩,⟨⟨Z164,Z3615,Z164,Z164⟩,⟨Z930,Z4602,Z930,Z930⟩,⟨(R u29 Z1567 29),Z5367,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6832,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R u29 Z1044 29),Z4828,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5608,Z1828,Z1828⟩,⟨(R u113 Z2558 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4087,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u29 Z1261 29),Z4982,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1974 u110 110),Z6146,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u56 Z2861 56),(R (R Z7444 u16 16) u80 80),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,Z7697,(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4370,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1455 124),Z5217,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2239,Z6602,Z2239,Z2239⟩⟩,⟨⟨Z184,Z3651,Z184,Z184⟩,⟨Z971,Z4746,Z971,Z971⟩,⟨(R (R Z1656 u80 80) u88 88),Z5432,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2461 u16 16),(R (R Z6917 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u103 Z341 103),Z3983,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1131,Z4870,Z1131,Z1131⟩,⟨Z1848,Z5719,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R (R (R Z7304 u16 16) u80 80) u122 122),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,⟨Z1325,Z5057,Z1325,Z1325⟩,⟨(R u103 Z2025 103),Z6242,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3029 124),(R (R Z7467 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,Z7729,(R u65 Z69 65)⟩,⟨(R Z749 u16 16),Z4423,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1489 93),Z5252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2274 124),Z6710,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z995 24),Z4772,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1737 u42 42),Z5475,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2499 49),Z7030,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u24 Z369 24),Z4008,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1187,Z4925,Z1187,Z1187⟩,⟨Z1864,Z6006,Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z7369,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z554,Z4194,Z554,Z554⟩,⟨Z1380,Z5082,Z1380,Z1380⟩,⟨(R u103 Z2057 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u126 Z3199 126),Z7494,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z883,Z4515,Z883,Z883⟩,⟨(R u93 Z1529 93),Z5322,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6793,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z282,Z3793,Z282,Z282⟩,⟨Z1018,Z4800,Z1018,Z1018⟩,⟨Z1800,Z5536,Z1800,Z1800⟩,⟨(R u113 Z2519 113),Z7091,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4060,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4954,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1936,Z6074,Z1936,Z1936⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7412 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z574,Z4258,Z574,Z574⟩,⟨Z1410,Z5115,Z1410,Z1410⟩,⟨(R u106 Z2171 106),Z6410,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 (R u124 Z3302 124) 126),Z7550,(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,Z7605,(R u65 Z24 65)⟩,⟨(R Z612 u80 80),Z4326,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1443 124),Z5196,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2217,Z6554,Z2217,Z2217⟩⟩,⟨⟨Z172,Z3620,Z172,Z172⟩,⟨Z934,Z4676,Z934,Z934⟩,⟨(R u93 Z1581 93),Z5377,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),Z6837,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3882,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1077 93),Z4838,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,Z5638,Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z7241,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z502,Z4122,Z502,Z502⟩,⟨(R u93 Z1286 93),Z4993,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2008 103),Z6178,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2942 u122 122) u125 125),(R (R (R Z7450 u16 16) u80 80) u122 122),(R (R Z2942 u122 122) u125 125),(R (R Z2942 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,(R Z7702 u122 122),(R u1 Z41 1)⟩,⟨(R Z694 u16 16),Z4380,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1459 124),Z5225,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2247,Z6622,Z2247,Z2247⟩⟩,⟨⟨Z188,Z3672,Z188,Z188⟩,⟨Z981,Z4754,Z981,Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5438,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,(R (R Z6945 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u103 Z345 103),Z3990,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1143 u88 88),Z4905,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1852,Z5802,Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z7311,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z538,Z4146,Z538,Z538⟩,⟨Z1354,Z5061,Z1354,Z1354⟩,⟨(R u103 Z2029 103),Z6266,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3051 u127 127),(R (R Z7473 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R Z7767 u122 122),(R u1 Z89 1)⟩,⟨(R Z772 u80 80),Z4447,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1494 93),Z5262,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2278 124),Z6751,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z261,Z3741,Z261,Z261⟩,⟨Z999,Z4778,Z999,Z999⟩,⟨(R u106 Z1755 106),Z5510,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2507 113),Z7067,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z386,Z4014,Z386,Z386⟩,⟨(R Z1196 u88 88),Z4931,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1868,Z6025,Z1868,Z1868⟩,⟨(R Z2731 u125 125),(R (R Z7398 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z558,Z4211,Z558,Z558⟩,⟨Z1388,Z5090,Z1388,Z1388⟩,⟨(R u103 Z2065 103),(R (R Z6346 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),Z7512,(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z905,Z4531,Z905,Z905⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5331,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2322 109),Z6807,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z287,Z3823,Z287,Z287⟩,⟨Z1025,Z4804,Z1025,Z1025⟩,⟨Z1811,Z5553,Z1811,Z1811⟩,⟨(R u49 Z2526 49),Z7136,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z465,Z4065,Z465,Z465⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4960,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1947,Z6094,Z1947,Z1947⟩,⟨(R u103 Z2832 103),(R (R Z7417 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z581,Z4274,Z581,Z581⟩,⟨Z1414,Z5122,Z1414,Z1414⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6426,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3317,Z7580,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37325 ok37325)
