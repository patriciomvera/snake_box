import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s34672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 819750799357165614) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 105564659515436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 882796796832153638) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722763) (lf 1179715) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 7822176177757792567324) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 8265006136212335362102) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 1044949473161969744) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29139004465171) (lf 810742495423397932) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094074909) (lf 9371702681051725103134) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 10402054152) (lf 1827031) (lf 1827031)) (node (lf 9445881521099197104318) (lf 1062958370958917640) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517413499013) (lf 1135019264605519907) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 8264916056523206393896) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 1044920335231418382) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 140751447654456) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674276) (lf 918834389206007862) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1071978771065159878) (lf 9372080991117006307372) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13503584176538450182190) (lf 140748629696550) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 95118293049483) (lf 10940022812) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772698647) (lf 7084333436405832597532) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745097) (lf 112163071557696) (lf 1745097) (lf 1745097)) (node (lf 13798700558169410289718) (lf 1108013062084804712) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1302683) (lf 900827139535339566) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 7822203200455068467230) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 138004279394312) (lf 15101305041) (lf 15101305041)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163))) (node (node (lf 127005338443943) (lf 17047249022) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503777927) (lf 9297969753449839362088) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 138002668584980) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 1153056757691367492) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971407) (lf 1135019265948090444) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712329) (lf 7822338317239982850094) (lf 1712329) (lf 1712329)) (node (lf 17248936173) (lf 17180876856) (lf 17248936173) (lf 17248936173))) (node (node (lf 7527046286980775231620) (lf 1008895937332641822) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737953558569) (lf 7822284264148849655836) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 123158724870216) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 1108016360619688046) (lf 1040507) (lf 1040507))) (node (node (lf 1302685) (lf 1144013272338382900) (lf 1302685) (lf 1302685)) (node (lf 12819226783) (lf 9297978755151535980574) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 85221546573836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211535) (lf 1108015258624950294) (lf 3211535) (lf 3211535))) (node (node (lf 57727112241189) (lf 774706006990356510) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399367) (lf 7822338313941447966760) (lf 14027399367) (lf 14027399367)) (node (lf 1621353597059530792) (lf 138004279394326) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3162439))) (node (node (node (lf 4764917767) (lf 98965710602275) (lf 4764917767) (lf 4764917767)) (node (lf 167130062749736) (lf 6641539521041959993372) (lf 167130062749736) (lf 167130062749736)) (node (lf 8929188018558074372242) (lf 7896071253637961613364) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 140750642962500) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480971) (lf 954870334661230632) (lf 10671480971) (lf 10671480971)) (node (lf 1564843) (lf 9298122869240100470812) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 139652204838996) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345131196) (lf 91263223513096) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 417827) (lf 1135012667535654947) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 9371900839435329765406) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1098963530625744908) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 9076734923155465437220) (lf 3522845) (lf 3522845))) (node (node (lf 57728185999369) (lf 900812294115098664) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 7084333445201925619756) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 936838887815544859) (lf 1941613) (lf 1941613)) (lf 3408215)))) (node (node (node (node (lf 548871) (lf 3228009) (lf 548871) (lf 548871)) (node (lf 59926403964941) (lf 954858788178526254) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966988999) (lf 7822338316140471222316) (lf 14966988999) (lf 14966988999)) (node (lf 15906480301) (lf 936839992360697894) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624270987) (lf 139648916652158) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 9297915703657241051164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134471) (lf 109963377180726) (lf 14430134471) (lf 14430134471)) (node (lf 1135041812513980628) (lf 1071971070926241872) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46732801187861) (lf 900814488306475052) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 7379472335485979164702) (lf 8389107741) (lf 8389107741)) (node (lf 1826975) (lf 91269867290632) (lf 1826975) (lf 1826975)) (node (lf 17249067233) (lf 140751447654408) (lf 17249067233) (lf 17249067233))) (node (node (lf 8412526040113757855906) (lf 14228414548) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 7084333443002902364200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1071941932995690510) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 140753863868472) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3211639) (lf 1597579) (lf 1597579)) (node (lf 1062952877763625100) (lf 918839886764146752) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978771065127054) (lf 7379517380278345973806) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718439) (lf 138001997414456) (lf 17114718439) (lf 17114718439))) (node (node (lf 112709673787525) (lf 1144003926019784732) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424633159703) (lf 7084360458003596869660) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 9298113881832055013440) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310323415) (lf 1071986464089030764) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 33537050976269) (lf 1008901980485435427) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309023) (lf 9371729702649489375262) (lf 4228309023) (lf 4228309023)) (node (lf 17248821457) (lf 138004682096648) (lf 17248821457) (lf 17248821457)) (node (lf 3547567) (lf 7674584203072756809742) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 774704907478728732) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 7896026211044618059816) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 138004547862548) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 9076861042636729712710) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260774) (lf 1144030863249358932) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712273) (lf 116559910174766) (lf 1712273) (lf 1712273)) (node (lf 17248936145) (lf 936856485035114564) (lf 17248936145) (lf 17248936145))) (node (node (lf 25840603750407) (lf 1134996726899245086) (lf 25840603750407) (lf 25840603750407)) (node (lf 516157) (lf 9371810766343270563868) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 116561923440716) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 140754334679156) (lf 2056427) (lf 2056427))) (node (node (lf 1843359) (lf 900827140072210486) (lf 1843359) (lf 1843359)) (node (lf 1581121) (lf 7896071241543333707806) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1130494775330652172) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 8560036937906308562980) (lf 3195157) (lf 3195157))) (node (node (lf 31338833174537) (lf 864777999537930270) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012101) (lf 9371864816135868874792) (lf 15638012101) (lf 15638012101)) (node (lf 15638241481) (lf 138004682096662) (lf 15638241481) (lf 15638241481)) (lf 3342663))) (node (node (node (lf 13356032135) (lf 107214598701110) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 7526983236581629083676) (lf 12282405043) (lf 12282405043)) (node (lf 64327672045589) (lf 9371810779537410097204) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880275) (lf 1130517868967493702) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 11275624488) (lf 11745222791) (lf 11745222791)) (node (lf 1466523) (lf 139648446742556) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 139652339056726) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 108856349229064) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 1144021520621748288) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 123155906297886) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 85221680775182) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 1044926379994841126) (lf 3473695) (lf 3473695))) (node (node (lf 127554691580068) (lf 1134999474738790440) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947084) (lf 7084360466799689891884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 1044925283906158628) (lf 68726792429613) (lf 68726792429613)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3178861) (lf 548883) (lf 548883)) (node (lf 59926403915789) (lf 1144009972528431150) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730767) (lf 116559775957036) (lf 16040730767) (lf 16040730767)) (node (lf 139104127393965) (lf 1062940781927301158) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42333143932939) (lf 756694358065217564) (lf 42333143932939) (lf 42333143932939)) (node (lf 1098981675319574692) (lf 6715389547731715719196) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116164807) (lf 123157516910646) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041811574325428) (lf 140751448268880) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47830836371463) (lf 918841537910636588) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685058221) (lf 8264916051025648255006) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 107762541953032) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157564759124213952) (lf 1108015258624950280) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1368103) (lf 1144031966183538774) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 8264925063722461151272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 140754333843470) (lf 7047274567) (lf 7047274567)) (node (lf 3277107) (lf 8781541999571487998020) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 1144019868133081152) (lf 7449468971) (lf 7449468971)) (node (lf 184723389907016) (lf 9371765740242601426990) (lf 184723389907016) (lf 184723389907016)) (node (lf 17114718383) (lf 138004279394360) (lf 17114718383) (lf 17114718383))) (node (node (lf 95118293049477) (lf 774708756708950046) (lf 95118293049477) (lf 95118293049477)) (node (lf 104465887019174) (lf 9297969746852769595420) (lf 104465887019174) (lf 104465887019174)) (node (lf 2056413) (lf 9371909865326282195008) (lf 2056413) (lf 2056413)) (node (lf 1144050111280365782) (lf 1108015258624950299) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14832345229) (lf 1135014320159031342) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 8264952079822667284510) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 138005219033096) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 9076861011850404134926) (lf 3227913) (lf 3227913))) (node (node (lf 8486322024707362447522) (lf 900805697045331996) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259986953) (lf 8265006128515753967656) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 90170355646486) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 1153056758496673872) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 89620802043934) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 15033565280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 9298167915131978907694) (lf 5839167571) (lf 5839167571)) (node (lf 17248886993) (lf 1062957274601717828) (lf 17248886993) (lf 17248886993))) (node (node (lf 1215997190170861574) (lf 1144021518340046878) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1007679) (lf 8265060165114212745244) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 9371909871923351961676) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 891789696731021320) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1843357) (lf 1144014371850010678) (lf 1843357) (lf 1843357)) (node (lf 140750441922748) (lf 9371810767442782191646) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 1130512367516958732) (lf 1892547) (lf 1892547)) (node (lf 3277079) (lf 1044925280483213348) (lf 3277079) (lf 3277079))) (node (node (lf 2751766537) (lf 10604380190) (lf 2751766537) (lf 2751766537)) (node (lf 12175328511995280900106) (lf 9298122875837170237480) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449976939) (lf 747687708499165220) (lf 7449976939) (lf 7449976939)) (lf 3391821))) (node (node (node (lf 9740205152082650513412) (lf 109964250185800) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308953267) (lf 86871887822876) (lf 16308953267) (lf 16308953267)) (node (lf 16443416787) (lf 116560312827956) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 1130533262130511942) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 1134999476013858856) (lf 114908697059469) (lf 114908697059469)) (node (lf 2056347) (lf 6641584558137745408030) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 16844546056) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 17180327944) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274378863047984037892) (lf 13423370312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 9372080983420424912926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1130494775464869902) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 7674728331454972461094) (lf 3195173) (lf 3195173))) (node (node (lf 1400875) (lf 819749699845537836) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 9297969755648862617644) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845393964) (lf 1071946881670430756) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 12080775220) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845511) (lf 9298167914032467279916) (lf 16040845511) (lf 16040845511)) (node (lf 69826438291503) (lf 1098969578946330662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887797112474035109892) (lf 878297595318222876) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134153036538020) (lf 7822194192156302082076) (lf 134153036538020) (lf 134153036538020)) (node (lf 1761493) (lf 9372080996614564446262) (lf 1761493) (lf 1761493)) (node (lf 69826975162455) (lf 1071984265065775208) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269787) (lf 1144008874291871788) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 6715398556030482104350) (lf 16980091053) (lf 16980091053)) (node (lf 193520556802128) (lf 138001997414408) (lf 193520556802128) (lf 193520556802128)) (node (lf 3219847) (lf 7674584201973245181964) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 16912449603) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 7527082322370501181480) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 16844783636) (lf 7449927719) (lf 7449927719)) (node (lf 3178809) (lf 8781587035567761784900) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810447) (lf 1135017066924834888) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432137) (lf 105564793733166) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452463) (lf 138004682096696) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6346382602072256233604) (lf 819744752982736926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135252682399910) (lf 7822239228152575868956) (lf 135252682399910) (lf 135252682399910)) (node (lf 2056415) (lf 138551351017536) (lf 2056415) (lf 2056415)) (node (lf 1144050110474928310) (lf 140753327317100) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10551960982613777399830) (lf 864790095440904244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 7084369466302363254814) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 698136016963354636) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 140753863868436) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 10470162460) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 8265042157312772997160) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 138001863180310) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3227973) (lf 9076897092324469669996) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543626759) (lf 94568939913260) (lf 1543626759) (lf 1543626759)) (node (lf 4362444841) (lf 1144052853481914492) (lf 4362444841) (lf 4362444841)) (node (lf 14295916691) (lf 7379517383576880857140) (lf 14295916691) (lf 14295916691)) (node (lf 140753462198480) (lf 1130537660042870852) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 96217938927759) (lf 819747502097350696) (lf 96217938927759) (lf 96217938927759)) (node (lf 1548459) (lf 116558702215196) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 9372081008709192351820) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719085) (lf 90163711868936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1008911880251736208) (lf 1008913531800387648) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 680003) (lf 112160789856286) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1062934733606715404) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 8560226089090658467876) (lf 3391773) (lf 3391773))) (node (node (lf 57727112224777) (lf 783718703803252776) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925323) (lf 138549740404776) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 882795697320525860) (lf 15906726091) (lf 15906726091)) (lf 3342673))) (node (node (node (lf 1006739467) (lf 117660831580246) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 6420223628153316507676) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443416773) (lf 139650057355316) (lf 16443416773) (lf 16443416773)) (node (lf 13724904574675183108148) (lf 1130538759688732742) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1204243) (lf 783720896249823267) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 7895963155152276619294) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 85221680726024) (lf 8523604055) (lf 8523604055)) (node (lf 141304358953151) (lf 1062957271447273480) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 125905692598437) (lf 1008918479804039244) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713432342661) (lf 7084324435803647606824) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 891797947900542990) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 936856480001851448) (lf 3162407) (lf 3162407))) (node (node (lf 11611234443) (lf 11543904300) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 9297978762848117375020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 140748495216676) (lf 139104127639757) (lf 139104127639757)) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 864786795630952494) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 9298023798844391161900) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 1130511269750145062) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 1597584) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 7895963154052764991516) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 105565330604086) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 1130531063778312272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190509587) (lf 819749701120606252) (lf 46731190509587) (lf 46731190509587)) (node (lf 8389107765) (lf 6420241643651337650206) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 16844505096) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 1071965570347876360) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 1135019269370642508) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 9371720700947792756776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1130531059349127182) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 140753058463800) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 12214992950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 999913480043151502) (lf 7527082325669036064814) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718443) (lf 140754334040102) (lf 17114718443) (lf 17114718443))) (node (node (lf 112710479093899) (lf 10469531676) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 7527055294175667142684) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843401) (lf 9371864829330008408128) (lf 1843401) (lf 1843401)) (node (lf 140204310421719) (lf 1130538761970434152) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269907) (lf 918829986595848227) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 8264925058224903012382) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 129752774836232) (lf 17248821469) (lf 17248821469)) (node (lf 3326211) (lf 7674728317161321299980) (lf 3326211) (lf 3326211))) (node (node (lf 100616656707719) (lf 1144052854756982908) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466154191170060422) (lf 9371756729744811786280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 127553751547924) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 8560226107782356140102) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 105015105872015) (lf 1144026465202847820) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027399313) (lf 8265060175009817395246) (lf 14027399313) (lf 14027399313)) (node (lf 16040960209) (lf 17181925432) (lf 16040960209) (lf 16040960209))) (node (node (lf 7527046286980976582788) (lf 1008913529518686238) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737953542185) (lf 8265006121918684200988) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056395) (lf 138551887888456) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 1130538762373087342) (lf 2072827) (lf 2072827))) (node (node (lf 12953313437) (lf 864791188308672547) (lf 12953313437) (lf 12953313437)) (node (lf 17114325167) (lf 7379562407478526738462) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 738675560435449868) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 140753863868438) (lf 3244303) (lf 3244303))) (node (node (lf 3825541159) (lf 783713206245113886) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 8265060171711282511912) (lf 15638012103) (lf 15638012103)) (node (lf 1621353596925313064) (lf 129752774836246) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 107214464483380) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 6715326497336932417564) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8265006135112823734324) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 140750642700356) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 963862690173468712) (lf 11745222795) (lf 11745222795)) (node (lf 1564827) (lf 9371909845535072895004) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 9372081013107238862932) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345000124) (lf 891803990382395400) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351843) (lf 1135012670153392192) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 117658348077086) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1130537656284774412) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 1153035864822644772) (lf 3359007) (lf 3359007))) (node (node (lf 128104447402149) (lf 918826692624613416) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 7527055302971760164908) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 936838892849070116) (lf 68726792478797) (lf 68726792478797)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3260777) (lf 155659) (lf 155659)) (node (lf 3020201997) (lf 963865987433283630) (lf 3020201997) (lf 3020201997)) (node (lf 16040730823) (lf 8265060173910305767468) (lf 16040730823) (lf 16040730823)) (node (lf 139104127590605) (lf 1130517866820010022) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7453250302387237781643) (lf 139651064135806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 9371702679952213475356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650899) (lf 9371864823832450269238) (lf 16577650899) (lf 16577650899)) (node (lf 1135041812513980596) (lf 1130534362313244752) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10182981059645083369476) (lf 900827139401121836) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559221) (lf 7527046288075924013086) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 137999849668616) (lf 17114587295) (lf 17114587295)) (node (lf 17249067201) (lf 1099005860212703240) (lf 17249067201) (lf 17249067201))) (node (node (lf 8412490009117514285188) (lf 14227767363) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 7379481348182792060968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1130534357884059662) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 7674737355146901635140) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 954868683783176256) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 7527091332868290822190) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958119) (lf 114359611818040) (lf 1958119) (lf 1958119))) (node (node (lf 95118293082253) (lf 1144021518205829148) (lf 95118293082253) (lf 95118293082253)) (node (lf 93694038668630720082395158) (lf 7527082315773431414812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 9371900858127027437632) (lf 1827037) (lf 1827037)) (node (lf 140204310323383) (lf 1130534364192292972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 51129237020685) (lf 11677319203) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341879) (lf 6715425577628246376478) (lf 8523341879) (lf 8523341879)) (node (lf 1843409) (lf 134150821412872) (lf 1843409) (lf 1843409)) (node (lf 3383707) (lf 7674593210272011567118) (lf 3383707) (lf 3383707))) (node (node (lf 127005875364007) (lf 783712106733486108) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 8264961092519480180776) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 130852286480404) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 1153056757825585222) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 1071952929991475342) (lf 14362476630) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432137) (lf 8265105211006091182126) (lf 14027432137) (lf 14027432137)) (node (lf 17248919785) (lf 1130517868833275972) (lf 17248919785) (lf 17248919785))) (node (node (lf 9961448981879698046982) (lf 1135014319085289502) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 499739) (lf 7527172387765978988572) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 9298113888429124780108) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 140753998143606) (lf 2072701) (lf 2072701))) (node (node (lf 12953313425) (lf 12215148598) (lf 12953313425) (lf 12953313425)) (node (lf 4362592313) (lf 8265006123018195828766) (lf 4362592313) (lf 4362592313)) (node (lf 1876131) (lf 85221546852364) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 8781397866791225835556) (lf 3277077) (lf 3277077))) (node (node (lf 57728185999399) (lf 900806796556959774) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638077641) (lf 116559507521576) (lf 15638077641) (lf 15638077641)) (node (lf 15638241449) (lf 135250333057046) (lf 15638241449) (lf 15638241449)) (lf 3162443))) (node (node (node (lf 108862792384647) (lf 105564056191040) (lf 108862792384647) (lf 108862792384647)) (node (lf 12148170899) (lf 7822131141761518780444) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 7527172400960118521908) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1044943975603830854) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745353871) (lf 11274838056) (lf 11745353871) (lf 11745353871)) (node (lf 2056371) (lf 9372080982320913285148) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 138553498501216) (lf 14832738461) (lf 14832738461)) (node (lf 69826975227999) (lf 114354578456584) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1351717) (lf 918844280247222307) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 9371954882630858309662) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 85221680791566) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 1107976775717552166) (lf 3490079) (lf 3490079))) (node (node (lf 127554691580068) (lf 1144006673993547816) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912724082885) (lf 7379508371979579588652) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 1130531060825522212) (lf 68726792233005) (lf 68726792233005)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 819754097892048948) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040681671) (lf 9298113870836938735660) (lf 16040681671) (lf 16040681671)) (node (lf 9298226494919463764140) (lf 1130533259983028262) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 24740957888517) (lf 774708756574732316) (lf 24740957888517) (lf 24740957888517)) (node (lf 134153036538034) (lf 7084324429206577840156) (lf 134153036538034) (lf 134153036538034)) (node (lf 1108007568553951430) (lf 9371954895824997842998) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 140754334384208) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 11543085091) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 94568603549726) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818524) (lf 138001863180296) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162371) (lf 140753863868424) (lf 3162371) (lf 3162371))) (node (node (lf 25841275035655) (lf 15033172035) (lf 25841275035655) (lf 25841275035655)) (node (lf 98531217821732469624815622) (lf 95668786282536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 90170355646484) (lf 7047274535) (lf 7047274535)) (node (lf 3391797) (lf 1153030369411907652) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 3154436111) (lf 954873081829687368) (lf 3154436111) (lf 3154436111)) (node (lf 184724396580940) (lf 7527136368864564609070) (lf 184724396580940) (lf 184724396580940)) (node (lf 1958063) (lf 129752774836280) (lf 1958063) (lf 1958063))) (node (node (lf 112710479093893) (lf 878296495940796446) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974220161190) (lf 9371756723147742019612) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 123158187999296) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365750) (lf 1108015261108060268) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 990895282651873420) (lf 1144021519413788718) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 98966650126366) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 17181138952) (lf 876645) (lf 876645)) (node (lf 3260681) (lf 1153052356020912142) (lf 3260681) (lf 3260681))) (node (node (lf 8486285992611741450374) (lf 918820095554846748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874309) (lf 9371810772940340330536) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 91269867290646) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 9076861061328427384936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 107212988088350) (lf 1543577607) (lf 1543577607)) (node (lf 3154485289) (lf 1135030261064368224) (lf 3154485289) (lf 3154485289)) (node (lf 5704933395) (lf 9371954891426951331886) (lf 5704933395) (lf 5704933395)) (node (lf 1153052362330144976) (lf 1130533261996294212) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 96216999387275) (lf 774711505823563816) (lf 96216999387275) (lf 96216999387275)) (node (lf 94905178124558540946620442) (lf 112160655638556) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 123158993305676) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 891790796242665480) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12953297041) (lf 918841539252813888) (lf 12953297041) (lf 12953297041)) (node (lf 565315) (lf 109961766567966) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 936833944040112140) (lf 1892515) (lf 1892515)) (node (lf 3293463) (lf 140748494667812) (lf 3293463) (lf 3293463))) (node (node (lf 7046766629) (lf 1134993977180651550) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 123156577386536) (lf 1679563) (lf 1679563)) (node (lf 7315742795) (lf 1130494776941264932) (lf 7315742795) (lf 7315742795)) (lf 3178833))) (node (node (node (lf 9740205152082650513412) (lf 112163273441356) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308920467) (lf 9297870667660967264284) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 117659824472116) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415253) (lf 1071965573368102982) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14026940559) (lf 1144006672784883747) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150015983770) (lf 7084306415907579953182) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 10402881544) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544365527102) (lf 891820483057057800) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274414891845003001860) (lf 1144024269602144328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 6420241649148895789096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 137998239203342) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 8781587019075087368230) (lf 3227941) (lf 3227941))) (node (node (lf 3154485291) (lf 864785696119324716) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 9371756731943835041836) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484331) (lf 1130537657895387172) (lf 16980484331) (lf 16980484331)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3260783) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 1144013271063314484) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 9371954890327439704108) (lf 14966907023) (lf 14966907023)) (node (lf 1648378493627318318) (lf 1130537658029604902) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9887797121270128132100) (lf 864780749122306076) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 94568469331996) (lf 1499191) (lf 1499191)) (node (lf 1843415) (lf 109964048269376) (lf 1843415) (lf 1843415)) (node (lf 69826975031351) (lf 1130534363923857512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 237595) (lf 1144021519279570988) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 7084333437505344225310) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 114359611817992) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 1153011673955860492) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120685952352403462) (lf 16913031292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512007) (lf 7822230227550390878248) (lf 13490512007) (lf 13490512007)) (node (lf 7986798663) (lf 107762541953044) (lf 7986798663) (lf 7986798663)) (node (lf 3211577) (lf 1153035866970128452) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 1144024266179592264) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206733) (lf 9298023799943902789678) (lf 15101206733) (lf 15101206733)) (node (lf 16040911023) (lf 138005084799032) (lf 16040911023) (lf 16040911023))) (node (node (lf 7526974222789667537028) (lf 864780749256523806) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107989974220161190) (lf 100066027552796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 139650862661696) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 140754334613612) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960982613777399822) (lf 12080930868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 7822239229252087496734) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 1130481581190922252) (lf 843843) (lf 843843)) (node (lf 3195149) (lf 936838887815544854) (lf 3195149) (lf 3195149))) (node (node (lf 2751782949) (lf 1134992877669023772) (lf 2751782949) (lf 2751782949)) (node (lf 114912455614661) (lf 109962437656616) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760168) (lf 138001997414422) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3260741) (lf 1153056760375722092) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617368583) (lf 107213927612460) (lf 2617368583) (lf 2617368583)) (node (lf 1369129474180087848) (lf 6198817663272125448220) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16309215443) (lf 100067638165556) (lf 16309215443) (lf 16309215443)) (node (lf 140753462165712) (lf 1107993270875504708) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10671497359) (lf 864783498371137576) (lf 10671497359) (lf 10671497359)) (node (lf 1548443) (lf 9298113862040845713436) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 123159530176596) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719069) (lf 891802890870751240) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 303139) (lf 12886237248) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 9371864810638310735902) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1130533258238197772) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 8707800041680603316260) (lf 3440925) (lf 3440925))) (node (node (lf 3825541129) (lf 810740301567524904) (lf 3825541129) (lf 3825541129)) (node (lf 1663115) (lf 139649252048936) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 1130511269615927332) (lf 15906726059) (lf 15906726059)) (lf 3391829))) (node (node (node (lf 5033271307) (lf 123158389719136) (lf 5033271307) (lf 5033271307)) (node (lf 31339638579221) (lf 6641584557038233780252) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 9372080995515052818484) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 140750777180230) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 8264898036627138740254) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 137998238859272) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099734106334) (lf 140750642249736) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517145063557) (lf 13691543628) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111478853765) (lf 7379472340983537303592) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1130512367651176462) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 140750642249784) (lf 3227943) (lf 3227943))) (node (node (lf 15772000427) (lf 1135001673762045996) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 7822284272944942678060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 140754334023716) (lf 139104127639725) (lf 139104127639725)) (lf 3195235))))) (node (node (node (node (node (lf 548869) (lf 3178857) (lf 548869) (lf 548869)) (node (lf 3020251149) (lf 900815592649981998) (lf 3020251149) (lf 3020251149)) (node (lf 14027415751) (lf 9371810775139363586092) (lf 14027415751) (lf 14027415751)) (node (lf 16980484301) (lf 891803996086911014) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624254603) (lf 138549405024380) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 8264898035527627112476) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672326) (lf 9371810780636921724982) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664330421) (lf 1062963871671484496) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29139004465157) (lf 864785697394393132) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094009373) (lf 6641602572536254922782) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 90170355646472) (lf 14967038111) (lf 14967038111)) (node (lf 17249067261) (lf 140750776483848) (lf 17249067261) (lf 17249067261))) (node (node (lf 125906229436549) (lf 1144026466477916236) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 6641611585233067819048) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 1062934733740933134) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 1108015258624950328) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597575) (lf 3195253) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674252) (lf 1135007171320184886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071971074081079438) (lf 98967723868206) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958123) (lf 107762541953080) (lf 1958123) (lf 1958123))) (node (node (lf 112711552835723) (lf 13087506460) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508503) (lf 95667980976156) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159665344712) (lf 8265096213702441074752) (lf 123159665344712) (lf 123159665344712)) (node (lf 140204310421687) (lf 140753058881640) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269899) (lf 918829986596020270) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 95668115193886) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 138004547862536) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 9076861010750892507148) (lf 3416479) (lf 3416479))) (node (node (lf 127005875314855) (lf 1144052856904466556) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 7379517376979811090472) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 138004279394324) (lf 15638257863) (lf 15638257863)) (node (lf 3506491) (lf 1153035867104346182) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 14228258900) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843409) (lf 112161863598126) (lf 1843409) (lf 1843409)) (node (lf 17248936169) (lf 891820488761327684) (lf 17248936169) (lf 17248936169))) (node (node (lf 1171471) (lf 10603749406) (lf 1171471) (lf 1171471)) (node (lf 1405158271937331252) (lf 105563585773596) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1663131) (lf 139651399532616) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 140754334629998) (lf 2089211) (lf 2089211))) (node (node (lf 1302673) (lf 864791194952532022) (lf 1302673) (lf 1302673)) (node (lf 17114325151) (lf 7527136360068471586846) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1130493675819008012) (lf 1925349) (lf 1925349)) (node (lf 3326223) (lf 747687701855387684) (lf 3326223) (lf 3326223))) (node (node (lf 2751782921) (lf 810734804009386014) (lf 2751782921) (lf 2751782921)) (node (lf 14027399365) (lf 112161460944936) (lf 14027399365) (lf 14027399365)) (node (lf 15638257865) (lf 138004547862550) (lf 15638257865) (lf 15638257865)) (lf 3260743))) (node (node (node (lf 11208351879) (lf 100065222246435) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 7084261378811794538524) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 105565196386356) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 140754334285892) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911367) (lf 1008898681950502947) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056383) (lf 123155772080156) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 123159664394326) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 1044926379994693640) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368227) (lf 1135014321366990912) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 9298122870339612098590) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1107970729880502284) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 1153049058962374692) (lf 3408159) (lf 3408159))) (node (node (lf 11342758052) (lf 963862688898400296) (lf 11342758052) (lf 11342758052)) (node (lf 59928820162573) (lf 8264925065921484406828) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 936838890701586468) (lf 68726792478765) (lf 68726792478765)) (lf 3539287)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 7315234853) (lf 11678122030) (lf 7315234853) (lf 7315234853)) (node (lf 14027382927) (lf 112161729380396) (lf 14027382927) (lf 14027382927)) (node (lf 139104127590573) (lf 1044926383417786406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 734173611149213724) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 6420241642551826022428) (lf 134702322573477) (lf 134702322573477)) (node (lf 14967038151) (lf 116560447045686) (lf 14967038151) (lf 14967038151)) (node (lf 1135041812513849524) (lf 1130537660848177232) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 30238650327059) (lf 918828887084204067) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559213) (lf 7822194193255813709854) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 10402332680) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 1108013059601661960) (lf 17249050817) (lf 17249050817))) (node (node (lf 8412526037914533249156) (lf 14362632278) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 7527055300772736909352) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1130538755930636302) (lf 7449944167) (lf 7449944167)) (node (lf 3309873) (lf 8560181070686570725444) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3277175) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 12886081600) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 8264961095818015064110) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 138002668585016) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 756694358199435294) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968418983) (lf 7822230220953321111580) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 8265105220901695832128) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 1099008061853302892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020038606868) (lf 11678277678) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 7084360459103108497438) (lf 4228243487) (lf 4228243487)) (node (lf 2105569) (lf 138005084798984) (lf 2105569) (lf 2105569)) (node (lf 3178761) (lf 1153012773601722382) (lf 3178761) (lf 3178761))) (node (node (lf 127005875298439) (lf 819740903752515612) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874311) (lf 100066832859176) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 138005084798996) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 1153049061915164752) (lf 3408193) (lf 3408193)))) (node (node (node (lf 107763146522757) (lf 107212853870620) (lf 107763146522757) (lf 107763146522757)) (node (lf 1071961176664260750) (lf 1135024763506229334) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027432081) (lf 117659421818926) (lf 14027432081) (lf 14027432081)) (node (lf 15906709713) (lf 1044942876092203076) (lf 15906709713) (lf 15906709713))) (node (node (lf 1215997189164187654) (lf 1144003926154002462) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1007677) (lf 109961632350236) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 9371900864724097204300) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366109) (lf 140754334695542) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286289) (lf 12214362166) (lf 1286289) (lf 1286289)) (node (lf 1441187619047702584) (lf 105563719991326) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 882790748511567884) (lf 1925351) (lf 1925351)) (node (lf 3162391) (lf 1153012775078117412) (lf 3162391) (lf 3162391))) (node (node (lf 57727112241161) (lf 918821195066474526) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747652) (lf 9298113868637915480104) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638012073) (lf 138005219033110) (lf 15638012073) (lf 15638012073)) (lf 3244363))) (node (node (node (lf 1188972292462395396) (lf 107215269789760) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16308936883) (lf 7895918118056491204636) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879364) (lf 109963242962996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16309182643) (lf 1130531063107223622) (lf 16309182643) (lf 16309182643))) (node (node (lf 6420178585566483398790) (lf 13087604776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1400987) (lf 6346436652957855711262) (lf 1400987) (lf 1400987)) (node (lf 16980353181) (lf 139653010145376) (lf 16980353181) (lf 16980353181)) (node (lf 69826975227967) (lf 127550328602632) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 29140078370853) (lf 918844288233209928) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 138549069316126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 738675560569667598) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 140748628885542) (lf 3522847) (lf 3522847))) (node (node (lf 15570641062) (lf 783720902826508332) (lf 15570641062) (lf 15570641062)) (node (lf 114912724082829) (lf 7527082324569524437036) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788191944845590604) (lf 1062939682415673380) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 864790094165835828) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624729743) (lf 117659287601196) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 1071947981182058534) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 878296495806578716) (lf 42334217805837) (lf 42334217805837)) (node (lf 134152566751396) (lf 7379472334386467536924) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101255893) (lf 138550679928886) (lf 15101255893) (lf 15101255893)) (node (lf 69826975260759) (lf 1062977065811017832) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10256632915856606773254) (lf 13087637548) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980091061) (lf 9297933719155262193694) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 108862053597192) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 140753998102536) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 15033983072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504384708614) (lf 9371729708147047514152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 137999715434516) (lf 7986864231) (lf 7986864231)) (node (lf 3424565) (lf 8560226106682844512324) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 1008916277358231624) (lf 7449468967) (lf 7449468967)) (node (lf 184724396580936) (lf 7822284274044454305838) (lf 184724396580936) (lf 184724396580936)) (node (lf 17114718443) (lf 138004547862584) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552835717) (lf 783713199668355102) (lf 112711552835717) (lf 112711552835717)) (node (lf 135252682399922) (lf 7084369465202851627036) (lf 135252682399922) (lf 135252682399922)) (node (lf 1827027) (lf 9298167925027583557696) (lf 1827027) (lf 1827027)) (node (lf 1144050111280234678) (lf 1108015258960576620) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1302559) (lf 819754099167117364) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 9297969747952281223198) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 17180876808) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 936838887815544852) (lf 3293449) (lf 3293449))) (node (node (lf 8486322021408760414342) (lf 963856091828633628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120437257) (lf 7527172394363048755240) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 16844783638) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 1153056760107286632) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 92369916657704) (lf 2617319431) (lf 2617319431)) (node (lf 4362461229) (lf 16912613500) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 138550143057966) (lf 14430150867) (lf 14430150867)) (node (lf 140753462198504) (lf 1071964473856475204) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9731956875) (lf 783718705078321192) (lf 9731956875) (lf 9731956875)) (node (lf 1564861) (lf 9298077833243826683932) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 138552156323916) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050138345532) (lf 127550328307720) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1581201) (lf 963875879145439267) (lf 1581201) (lf 1581201)) (node (lf 581699) (lf 7822338308443889827870) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1044920335097200652) (lf 1990891) (lf 1990891)) (node (lf 3326231) (lf 7674728330355460833316) (lf 3326231) (lf 3326231))) (node (node (lf 31338833158153) (lf 1144001176435408926) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 9298167911833444024360) (lf 15772262603) (lf 15772262603)) (node (lf 7449960523) (lf 90170355810340) (lf 7449960523) (lf 7449960523)) (lf 3211601))) (node (node (node (lf 1188989886728839174) (lf 116557896908835) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 8929043885775664726162) (lf 9371657643955939688476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832804037) (lf 123157382692916) (lf 14832804037) (lf 14832804037)) (node (lf 68727329169461) (lf 1130534361642156102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14026940557) (lf 1144006675268616232) (lf 14026940557) (lf 14026940557)) (node (lf 1548349) (lf 7379454321087469649950) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 85221546491912) (lf 8523620447) (lf 8523620447)) (node (lf 115457101795695841518534718) (lf 936856480001851400) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413531813) (lf 954875284275494988) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 6641602578033813061672) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 882790748645785614) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 9076861025044543668262) (lf 3260709) (lf 3260709))) (node (node (lf 7181033515) (lf 900814493138354220) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323533) (lf 7084369473998944649260) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 1130538757407031332) (lf 15906726093) (lf 15906726093)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 130304812884109) (lf 864791193677463606) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040648847) (lf 138550008840236) (lf 16040648847) (lf 16040648847)) (node (lf 1648386740300103726) (lf 1107976778201088038) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 95117487743115) (lf 918841536836894748) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772796951) (lf 9297933718055750565916) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761481) (lf 7822338327135587500096) (lf 1761481) (lf 1761481)) (node (lf 13798732086116386390070) (lf 1099005862830047336) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 253979) (lf 864786796906020910) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 7379481342685233922078) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 138002668584968) (lf 15101321425) (lf 15101321425)) (node (lf 3260675) (lf 1107962482066391052) (lf 3260675) (lf 3260675))) (node (node (lf 100617059377319) (lf 17046986878) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503909063) (lf 8264952085320225423400) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 138001863180308) (lf 7986798631) (lf 7986798631)) (node (lf 3277113) (lf 1153049061109858372) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943849737030778894) (lf 954875280852942924) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712333) (lf 9371810776238875213870) (lf 1712333) (lf 1712333)) (node (lf 17114718383) (lf 138005219033144) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046280383705464964) (lf 918823944785068062) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737953558581) (lf 9297978754052024352796) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 112163608428616) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 1099009161364930670) (lf 2056315) (lf 2056315))) (node (node (lf 12819095695) (lf 12080144436) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 8264961087021922041886) (lf 12819292319) (lf 12819292319)) (node (lf 843811) (lf 85221546557452) (lf 843811) (lf 843811)) (node (lf 3244301) (lf 140751447654422) (lf 3244301) (lf 3244301))) (node (node (lf 31338833174565) (lf 1144000076923781148) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512069) (lf 9298059825442386935848) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 114359611818006) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293509))) (node (node (node (lf 4764852231) (lf 95668451541038) (lf 4764852231) (lf 4764852231)) (node (lf 167128854790184) (lf 6346391615862070296604) (lf 167128854790184) (lf 167128854790184)) (node (lf 14430134419) (lf 7527136372163099492404) (lf 14430134419) (lf 14430134419)) (node (lf 140753327947984) (lf 1130538759554515012) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 11745239183) (lf 900827139132686376) (lf 11745239183) (lf 11745239183)) (node (lf 2056381) (lf 9371900838335818137628) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 9371954912317672259668) (lf 15101305037) (lf 15101305037)) (node (lf 141304224653533) (lf 936838887815544840) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 319523) (lf 12885450816) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 116558836432926) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1071941932861472780) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 8781587017975575740452) (lf 3473693) (lf 3473693))) (node (node (lf 7046897705) (lf 819747500822282280) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 9372080988917983051816) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 891802896575283236) (lf 16040943787) (lf 16040943787)) (lf 3424597))) (node (node (node (lf 2885804043) (lf 1179683) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864371) (lf 6715371533333206204444) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364932) (lf 7527136373262611120182) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576181) (lf 140750776918086) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 783720897659125804) (lf 3422724115) (lf 3422724115)) (node (lf 8389140541) (lf 92369580261406) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 10402037768) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106302) (lf 936857579513495560) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229469349) (lf 13690830915) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907571875973) (lf 7527046293573482151976) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 936833944174329870) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 1062963868517138488) (lf 3309863) (lf 3309863))) (node (node (lf 11745452171) (lf 1144008873016803372) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 7896071249239915102252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 91269867438118) (lf 130307900154029) (lf 130307900154029)) (lf 3228003))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 7315234859) (lf 918829991159496750) (lf 7315234859) (lf 7315234859)) (node (lf 14027415695) (lf 7527172396562072010796) (lf 14027415695) (lf 14027415695)) (node (lf 16980484269) (lf 1130512369261789222) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476787339) (lf 138551552508028) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 92369446043676) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996332616565440534) (lf 7896107283534492270646) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 134705544077493) (lf 1130533262801600592) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190509573) (lf 878307491996762156) (lf 46731190509573) (lf 46731190509573)) (node (lf 8389107757) (lf 7084324430306089467934) (lf 8389107757) (lf 8389107757)) (node (lf 2089183) (lf 137999715434504) (lf 2089183) (lf 2089183)) (node (lf 141304359002305) (lf 1044949469739221000) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6641602578041397330052) (lf 1144026468625399884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 6715398561528040243240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 1130533258372415502) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 1108016358136594488) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 1144014370574942262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065159822) (lf 7084369475098456277038) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943791) (lf 138001863180344) (lf 16040943791) (lf 16040943791))) (node (node (lf 95117487743109) (lf 1135014318951071772) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424633258007) (lf 6715425576528734748700) (lf 65424633258007) (lf 65424633258007)) (node (lf 778333) (lf 116561118134336) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 140754334580840) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286173) (lf 918841538044854318) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 9297942726354516951070) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 130852286480392) (lf 17248821469) (lf 17248821469)) (node (lf 3514795) (lf 6125057700878335901710) (lf 3514795) (lf 3514795))) (node (node (lf 127004935774343) (lf 711654512695427100) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120453701) (lf 7527091329569755938856) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 129752774836244) (lf 15638257831) (lf 15638257831)) (node (lf 3522875) (lf 1153049061244076102) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 855780147877691534) (lf 1135023663994601556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206673) (lf 8265096203806836424750) (lf 15101206673) (lf 15101206673)) (node (lf 16040927441) (lf 1130512371275055172) (lf 16040927441) (lf 16040927441))) (node (node (lf 25840603750411) (lf 13087522846) (lf 25840603750411) (lf 25840603750411)) (node (lf 1405154423445291048) (lf 9298023790048298139676) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9224371956932425629850) (lf 8265096220299510841420) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 1130538762775740532) (lf 2056435) (lf 2056435))) (node (node (lf 1581215) (lf 878307492667850806) (lf 1581215) (lf 1581215)) (node (lf 9371810785588483047582) (lf 7822284265248361283614) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990885) (lf 747682759690207244) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 7674593222366639472676) (lf 3178773) (lf 3178773))) (node (node (lf 7046766631) (lf 819742003264143390) (lf 7046766631) (lf 7046766631)) (node (lf 128107132035269) (lf 9298077839840896450600) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257833) (lf 130852286480406) (lf 15638257833) (lf 15638257833)) (lf 3293511))) (node (node (node (lf 13355835527) (lf 100066498052150) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 7379409283991684235292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 9298023803242437673012) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 936857584546742342) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671480967) (lf 1008913530189774888) (lf 10671480967) (lf 10671480967)) (node (lf 1466539) (lf 138548935098396) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 138552827412566) (lf 14832803997) (lf 14832803997)) (node (lf 9335178535360133824700) (lf 140748628738056) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400995) (lf 1144019869408149568) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 9371909846634584522782) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 1130538755796418572) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 9076861023945032040484) (lf 3440927) (lf 3440927))) (node (node (lf 127554691580068) (lf 11275468840) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928551661581) (lf 95669054717996) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429645) (lf 1130517866685792292) (lf 68726792429645) (lf 68726792429645)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 7315234829) (lf 1135002773273673774) (lf 7315234829) (lf 7315234829)) (node (lf 14966988943) (lf 9371864818334892130348) (lf 14966988943) (lf 14966988943)) (node (lf 130307497500845) (lf 1130531060959739942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 24740957888523) (lf 878288799225069596) (lf 24740957888523) (lf 24740957888523)) (node (lf 103366241173668) (lf 6641602571436743295004) (lf 103366241173668) (lf 103366241173668)) (node (lf 16577650887) (lf 9298113876334496874550) (lf 16577650887) (lf 16577650887)) (node (lf 1103514964915290292) (lf 1130538760359821392) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47830836371475) (lf 918828892922937388) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980123837) (lf 7895981169550786134046) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 16844783624) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17248821441) (lf 140753058463752) (lf 17248821441) (lf 17248821441))) (node (node (lf 8412526040113556504708) (lf 14362001475) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664485213765386246) (lf 7895990182247599030312) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986815079) (lf 140747891392526) (lf 7986815079) (lf 7986815079)) (node (lf 3195187) (lf 8707755023276515573828) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7158066364012550996100) (lf 3342711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468879) (lf 1135012668878323776) (lf 3154468879) (lf 3154468879)) (node (lf 53331750395977) (lf 100067235512366) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089199) (lf 127553751547960) (lf 2089199) (lf 2089199))) (node (node (lf 112711552868493) (lf 878294296917508126) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322663) (lf 98966515908636) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 117660629778496) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 1130537662727225452) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606860) (lf 1135002774548742190) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 7527082316872943042590) (lf 8523341871) (lf 8523341871)) (node (lf 17248821457) (lf 135250333057032) (lf 17248821457) (lf 17248821457)) (node (lf 3211529) (lf 8781587005880947834894) (lf 3211529) (lf 3211529))) (node (node (lf 6715398561535624495238) (lf 864776900026302492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 9297978760649094119464) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 17181925396) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 9076861048134287851600) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 86871082557470) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 1144031962760986710) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027399313) (lf 123156980039726) (lf 14027399313) (lf 14027399313)) (node (lf 17248919761) (lf 1130531062973005892) (lf 17248919761) (lf 17248919761))) (node (node (lf 1215997190170861578) (lf 1144001175226966046) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 516123) (lf 7822338307344378200092) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 117661435084876) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366077) (lf 882782497342062600) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1581213) (lf 13087719478) (lf 1581213) (lf 1581213)) (node (lf 17248559295) (lf 9298023791147809767454) (lf 17248559295) (lf 17248559295)) (node (lf 1990887) (lf 891797947766325260) (lf 1990887) (lf 1990887)) (node (lf 3211543) (lf 936838887815708708) (lf 3211543) (lf 3211543))) (node (node (lf 3825541157) (lf 954849992085504030) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 117659019165736) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 17181925398) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293515))) (node (node (node (lf 1188989884648439812) (lf 109960827043875) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282388627) (lf 8264852999531353325596) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 112162266251316) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056519836713138) (lf 1062958374113345606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956877) (lf 1134999473395925027) (lf 9731956877) (lf 9731956877)) (node (lf 2056363) (lf 6420223629252828135454) (lf 2056363) (lf 2056363)) (node (lf 9298167940976408625308) (lf 139654889193596) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14093884496544902529118) (lf 135247849521160) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88253503491431971867082756) (lf 963880284506996808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 139648580960286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 747682759824424974) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 7305793449980110340134) (lf 3178789) (lf 3178789))) (node (node (lf 15570641060) (lf 810742500590780460) (lf 15570641060) (lf 15570641060)) (node (lf 121510062301381) (lf 98967589650476) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 1130533259848810532) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 900818891184865332) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681615) (lf 123156845821996) (lf 16040681615) (lf 16040681615)) (node (lf 69826438324271) (lf 1130534359494672422) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887652997285959254020) (lf 783712100156727324) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1098981675319574692) (lf 7527046286976412385308) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430150857) (lf 139650191573046) (lf 14430150857) (lf 14430150857)) (node (lf 65428660084791) (lf 1130533264412213352) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10256777044238822162438) (lf 1135001672419213347) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12684992669) (lf 9371720695450234617886) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818512) (lf 108859906113544) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195139) (lf 140746883760140) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 16912769148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430052551) (lf 7379508369780556333096) (lf 14430052551) (lf 14430052551)) (node (lf 7449927751) (lf 91269867290644) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 8707800059272789360708) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 7449468943) (lf 13422952520) (lf 7449468943) (lf 7449468943)) (node (lf 1513262256791060552) (lf 8265006131814288850990) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718439) (lf 130852286480440) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552966797) (lf 878297595452440606) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252212596902) (lf 7527091322972686172188) (lf 135252212596902) (lf 135252212596902)) (node (lf 1827019) (lf 9371954901322555981888) (lf 1827019) (lf 1827019)) (node (lf 1112522164304265398) (lf 1130538762238869612) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 34636696838159) (lf 864790088797028387) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575583) (lf 9371756724247253647390) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 17181925384) (lf 827459) (lf 827459)) (node (lf 3326217) (lf 1108015258624950292) (lf 3326217) (lf 3326217))) (node (node (lf 8486322024707295297670) (lf 1008892088102420508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 7822320299542938452008) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 107762541953046) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 9076870070726705397868) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 107213659177000) (lf 4764803079) (lf 4764803079)) (node (lf 4362461225) (lf 17046831230) (lf 4362461225) (lf 4362461225)) (node (lf 16309199059) (lf 139649654702126) (lf 16309199059) (lf 16309199059)) (node (lf 130857723298000) (lf 1130534361507938372) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9731956871) (lf 810740302842593320) (lf 9731956871) (lf 9731956871)) (node (lf 1548467) (lf 9371864809538799108124) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 139651667968076) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 108856348950536) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1843345) (lf 1008911876090232867) (lf 1843345) (lf 1843345)) (node (lf 614467) (lf 8265060166213724373022) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1130531059214909452) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 7674737337554715590692) (lf 3375389) (lf 3375389))) (node (node (lf 57728185999397) (lf 774711504548495400) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 9371954888128416448552) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 137999715598372) (lf 16040960235) (lf 16040960235)) (lf 3244369))) (node (node (node (lf 1188989886728839172) (lf 116561319952468) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1482805) (lf 6346436651858344083484) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 138550545711156) (lf 16443482325) (lf 16443482325)) (node (lf 13724936101522781798452) (lf 1130537660177088582) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 114358941237388) (lf 1144021519011135528) (lf 114358941237388) (lf 114358941237388)) (node (lf 4362575925) (lf 7822176178857304195102) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 137998104625160) (lf 6510338079) (lf 6510338079)) (node (lf 141304358953199) (lf 1044942872669356040) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 95119098552453) (lf 1008918477656555596) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840344261) (lf 6715389554328785485864) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 1130511268139532302) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 1153052357631524902) (lf 3309861) (lf 3309861))) (node (node (lf 11745468587) (lf 918828891647868972) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 100067101294636) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 140748495478820) (lf 15906726061) (lf 15906726061)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 900819990696493110) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845455) (lf 139649520484396) (lf 16040845455) (lf 16040845455)) (node (lf 1648386740300070958) (lf 1130538757541249062) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 112709673787531) (lf 954870333855924252) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424767508531) (lf 9371720694350722990108) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843413) (lf 8265060184905422045248) (lf 1843413) (lf 1843413)) (node (lf 13798732086116386258998) (lf 1130537662458789992) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1286299) (lf 878307492130979886) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 7527055295275178770462) (lf 4362592311) (lf 4362592311)) (node (lf 17248821471) (lf 127553751547912) (lf 17248821471) (lf 17248821471)) (node (lf 3293443) (lf 140746884055052) (lf 3293443) (lf 3293443))) (node (node (lf 96218610196615) (lf 17046683715) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430036103) (lf 98967321215016) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 114359611818004) (lf 6912794663) (lf 6912794663)) (node (lf 3309881) (lf 9076861041537218084932) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 13691387980) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 109962840309806) (lf 14027432081) (lf 14027432081)) (node (lf 16040960233) (lf 17181139000) (lf 16040960233) (lf 16040960233))) (node (node (lf 7527046286980976582794) (lf 918841536971112478) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339772813353) (lf 9371765730346996776988) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 116561655005256) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 1130537662861443182) (lf 1024123) (lf 1024123))) (node (node (lf 999903581552459918) (lf 1135006073083625524) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325175) (lf 100066161770526) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 137998104690700) (lf 942147) (lf 942147)) (node (lf 3162383) (lf 140753058463766) (lf 3162383) (lf 3162383))) (node (node (lf 22542605918217) (lf 756691608480841758) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 9371846801737359360040) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 127553751547926) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342661))) (node (node (node (lf 2617434119) (lf 107214061830190) (lf 2617434119) (lf 2617434119)) (node (lf 167130062766120) (lf 6420178592157042720796) (lf 167130062766120) (lf 167130062766120)) (node (lf 16309182611) (lf 7822284277342989189172) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 140750642249755) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911371) (lf 918841537642201128) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564851) (lf 117658213859356) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 138552693194836) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 140748494503944) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 352291) (lf 13087801408) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 9298113863140357341214) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1130534357749841932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 9002947946860493013028) (lf 3490077) (lf 3490077))) (node (node (lf 7046766601) (lf 864783497096069160) (lf 7046766601) (lf 7046766601)) (node (lf 59928551710733) (lf 6641611587432091074604) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 1130512369127571492) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359063))) (node (node (node (lf 5033287691) (lf 1335440) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412517) (lf 7527028272577902870556) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 7822284278442500816950) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 140754334302278) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 115460667555987) (lf 878297596391964716) (lf 115460667555987) (lf 115460667555987)) (node (lf 4094074925) (lf 9297915704756752678942) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 16844488712) (lf 1843423) (lf 1843423)) (node (lf 9445881521099733975230) (lf 1044943972181000200) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905424130181) (lf 13691805772) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377247941) (lf 7895981175048344272936) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1130517865209397262) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 1107999865461932088) (lf 3326247) (lf 3326247))) (node (node (lf 15772016811) (lf 810743600102408238) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 8265006130714777223212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 137999849816102) (lf 16980484325) (lf 16980484325)) (lf 3260771))))))
set_option maxRecDepth 524288 in
private def p34672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43a4037509d82ba015403bc59d213901d603a800100ed440e1a9803906e143d633190f4a20311ac79a50ff8cc61b6434450f98c963d8a879cf5921f243ca87ec7590ec943ee0ff82f2a10b42143db50f99e76014c03a872d10661d342d2835d07860e8c2478f611e7643e41528f4ea1f316941ae83c307463cec029847f022e03ec79a50f39eae43cc7ac50f58d1e118c23c90f4a1ef05742cf81988d3f1a7c7ae50f586e23d52879d0f30b2e43be8778f5ca1e7427c878c0351e6942360ae82a1211a01d2877c6451ec543b61198196a1d7015c03a90e98e6e1ea43e49098a1af435c3bf50c585420a143cc90c4a1cf0054012858508f20e22872c72d00e5438e3f6877ca1c316fc84b90dfa0da201286ec235032d31c62aa86888f3f1cdc3d487c9212d1d4e142810a8d3f1bdc7b1446986aa0e3a162cf3b1ec20a9423f8edd00a605941ae8de71bc6140486e80311e6a03ec24484990936045c3a887550ea620743d487ed0e6620bc3cf82c50b0a0e0c1e984c709d21a34865828f05aa0ad480081b900d90b1679a8de51ebe0a54330828518e231d4350869f058a11a42ca84f5064a413a86ecf3b1ec20a9423f8edd06ba12641c485610b0a15ec7af8f590cc2163c0f086a1105a207440585baa1b7198c2c2855e8f8b434c3e28116a1b300e403950d78f52203c2dd50d5806e00cc78c47c5a1861f12869c59b09060e4a85fd0bf00ae4346406807305731fb439a42b7856e0b7c15c50cf8af2173a866c05900f2004a830c15b20c1432e344826d0d1943160ae90c4a193057415181cb033241f42e050c78ef61d0e4158742a18b164c02f8198a18720743a8429982f60a5614c82d705294006034900098cf141c31786fa97e32fc4633830717d12fc617e82f705f22fc2411c4b109560cfc37f418782c6011c0c3469187a6108a346c6910a8e1a323c1c8230f0543062148421011203b285fc5910b7d42f62c4818ea177020405c50b9867a0d040db50b786760ac285ac7a9101d084641987c1212d05c60ad803d042205c2855c663215542ce04080eca163020405e46b98d8a1b0c38846b58d6a153c35c50af82ca16c40db50ad866a403a3d3c2d30f661e9a3cbc8310f2d42ae2d486f70d6542a6110822903f202ea853c08101754296092811f0175115e22b866e904b20d441250a382ce07e401750a1a12e41d403a509f80ae41e284ec2a30331426e011855ea133167c84bc355072142561aa80630725424e13482f2a1230b6c176821ea11f05942d6855ea11b0664845c7b10e5942260b1855ea10f01c43b8c771210b20d4397508390121e2e415878aa10316f483fc19720fb1ec4402507b90661e1a83cc355072241de03890758f8220cc3964dad87720eb468c483d9c760a046d647dd88da20f441887dc9073157c3638669098d1b4626d86d10e4b20e439290738fe2144a368c4db0da141c617d834ca0df133c368436f86a60dba836c8330f8141ae25984c507f541a61518ba4a0cf056c0b846d18d7e1b42831c6c720c541961a9856707660dba831c665098d41861408569008205ca3ccc2c70ef220cc3cc505f83ee021c076505d8d0a1b8a82dc505027d030e28583450e0102fe05f801701854166271837507f5415e340867b0abd415618385eb0da9414e3f987f50f5d414619c87008dcb13a437247198d861b8c37286630afe157a1f6c0130e321c5a042c08507da02f2827c5150de6413642187eea0970d0c38150498af60e0a823c58d0b8141162b48170a0870cfc37e5041891e0e8a239c47308f6131a81fc50d02b140f6043823f01d940ee13882f2a073138c1ff503784d20aca3cdd0230f351c0e36287028f3b20743ce503386b640ca81ac35b02c6012c0175033871610e41c45031a05216fa817c8350e9140b630d8805103320cc40c482786160562390c721104d40ae6c58d89098d40a68118806a04f16240258386a04b1fb43de5023906a1dc2045c125011540862d585b30491406e0bb802ea027103480d4763a0261d8a80fc6150499407632783508e571d8c39587ef0a29406e205824ca0331b140db85ad0b621c0a80bc165036d4056075824ca02721143f7501181d6403e0fb824ca01b05942d981b6a0171ee439ec82b0e791d2e3a5810aa01320743a5481590562052803c6630d11401636186e4a00720d43db50018b6606d27ffc009000215b42f7836f102a20ac3dc47df908a1f7a7fec7590fe11e0641d87809ff33fe45a8814f14e93fe60a38ff89ff713a42004795861a3f923adc79510621d6a7fcc14115911bf636286fc9fef16fc7fac7b7106a201a7f9c795106220f27f8c1f704913fbe2a186b29fdb1c9c41f4feb811a17847f24fe9908620da7f3c16702d20bca7f2c1f704493f8e36183190c221b9a7e8c6bf1fa13f867e9834c9fbf1eb43acc83b0eb13f760ba8311043d1e4e41d87929fb70d7c1b084c69fb309a47ebc1f706220bca7eac11b09b604b27e9cfcf0f593f4626d86d28ff31dbc3d8c8330ef11ca639487b08e2b1c543fc85408f0b208c3c24fcf907620e27e6c7ab1f9721143b14fc990921dae3fa876a908721144214fc7811a08927e2c31104411d7e42188450f551c9e393875e9f8727e404a8a3e9f83046c26882fb0259146608e84f7064604e228bc519094e145a7dfc5df05da131a7dec3d90841) (ReplayFast.packedGroup 6 0x119c1db8f55074a0e443e081df1e6a3d3c1ae8f3b0e6a0e8c2d785b31ec20adc1528bac8e6b026403490e71e8e43147af44679dba1f041c88f350132077c7ad8f3b006a02640ef805300e61cdc3d4880f08ce3d843a98bba88cf00d404c81df00a601cc39688330e9a1cfc39b87a9101e1cbc41a87b701f60e346f28de10d2616bc39a8f591e8e3ca40b29001177601a40d9829b077a08ac08b81151eaa13ec1a9856706e20334228846700fe121425487e310621faa3a9c09903be378a39ac0990b26077c39b87350f521fb4407877d1eb21d4a7adc49d17753d66033835d01320e8c1de841d1eaa3d747abc5671bcf16342de4753a1da3ca21c8cf571dba015c04c83b10b220d543a983909bc702641de8f550ace0e942c785bc90371cdc85a85bc8f8302642db81ee8f3342d439b47798c7a412a3a9c0990762077c3e088330e5a44423a4c06d041e1c5e39a825d0fda1e3234fc77910661886396806c871f106c26341b78016033204cc1b71e8e3d3c76e805501323d643a98067071e15e47af86211ec21c5c79a46219eb215dc7ad85471e9e3cec0db8f4705423ca40e480550132169424786b10dd21a7c0ae8599047617440cc87c50c410e3e04c81b71eb216941c783a50e911d4e0db8f471e9e3b747ac80990b4a0d741c783a5074611fc89187531ebe1e648208f608f33072402a859d22151d4e04c838f074a3d642d281b70af21d260f285ce8a4713d482741b79dba3d6479d80531e9e43c40ed81b700da1cbc41a87490ea63cd2007c595001d06de7ac809900d241047b081b70b2a43ba0dbc38f074a3d6404c85a51e9e076c0348f3b00a641047b082a521e20d741d1847f036e3ca4036872d10661cfc3a681170016033411b90ee836f0e3c1d28f59013216947a780691e7641047b082a506ba0e8c24490f10a0211fc6f38de3082a10742638f5d21f206dc7af86610d4220b440e881b0f32186a0dbc1651bce378c87a81b7048608fc8258f6308ee148c36d868d21961c4418582f2a1f33d3c0ed8f3b00a63d841528165045606dc87a8f5f0cc21a84416881d0e6601b287ac4771ec6148c36d90cb056a0ccc19f87108133026476e48138ba2186a3cccf630c8a192c8894717850a1e621c4c835102502667a78f570712013c38b80651e7643e404c8f6088530f4c2634425884a12dc21450f38ae211ac33c479983920a8c3cc8076a19b033478cc8330e7d21d6107856d07ce4482430d07b04b90e261c48f568ff7186c3e2c77f0f5220823aac20f07ce026a3a9c5791ebe15ec7aa87c500861d4a1c4c3891dba1c5e7a38f4f00c60e3c1d28f59075607947aa857b0b9e168c7b090f91e750e261c480571db90e267a78f3b0eaa3cec3fd8edd01333ca47ac85a702ca3d3c1aa838f074a0eac87881db1eaa01b41ad857b0e5e20d438b873b0e9243cc1c4904900920f7479a8f1901ee03ec03c90cd0136026443a820f02123d6c43085f521b60a523d0c8450f420b4a3fdcf4f1e7643d43aacf6121f23b72007c5d10d4220a441788350f521fec3aa8541001e045a87cc2a5090643c40ed8f3501f6045c03687518ea2207439950f59e763d642d381651e9e0e3c1d28edd075643c40ed8f5506b615ec2e7806d0e5e1cd439688350fda20cc3a4878d0e9a43cc1c4801700923c6487a829b036e08ac87c912d04b943d679d8f3501f63d3c7ac85a7071e0e9408b811508fe04d425290f51ebe0a540ab82851426067407650f388c611e479a8f5f0ea703ec3a9438f9eb243cc1c780671e523b740348f47009e071403a87350fda1df4876859921dd0e3e879838f1eb1444e7ae85d11eb543b60ae81c521d9440633186b08f8b15ec2bc91131ea91eee29890968e971cdc3d487c908d10e3e76e8f571e760e3c7a7804f21e20f2424e84a11eaa44048788f4f06aa013c2d38f3501f61d2c7b08483054a1f123a5cf351e9e44c487a87bb1ebe2074142846b0e9544c679a90f51ebe15c42358370a1eb15e4331868f0d121adc1348315051d0e3e76e8f4f1eae0e3c87a51019e8e072426ec0732116137287ac04f1e7643d47a385a706aa43c4867806f1ebe1cbc41a87b70b9e15842bd8f5522020dc287ac1c90b3e423226ec2a121ed0e3e0278f3b06aa06e476e90f100e61cdc3d487c921a63d8439a87ed0efa1cbc41a87490f6e3d3c01180251e6a03ec26e810b08c60e3c0dc804f08fe12940a481571396044c50f90f703463d1a26ec5a321e20d5413b82851ebe15e433190f50d16157c2f984dca1e743cc76e512f82ca4002885c0770cc21a84885877ea25b083c7ad512b86b60e22894c0cd0e861f0a83dd07b0ef1449e419874ca22f0d6c0249116a24b0f4c213407782ba01da891c2a11e7544862e885eea23f03ec08b511d8aa600ba871c3550552434c87b90e30f8d446e02b8072a233166c84b511787ee0e1a88ac501098d41de83b9098a22711ac7af504186ba168c1e19040a22343c4039510f8b2e425a886c057212d0ab615682af05e54416298909e89bb3d6c2b68f550ad63d7c2b085370a62015c1ad90f1079211e4038838920921cdc00d80490f521f241c9847f094a13741ff83d521b63d848698f3aa1e74414879510b8f5220ba3dec8350ff615020dac16503691c8639087bca2131cbc03751078b4a0efc2bd85cea20b076c7a750e980ae)) (q (ReplayFast.packedGroup 6 0x211c42487810f1e1dac1098279027205cc14e853504cd187630e85390c3d46967888fb7046e01448c4803300f243348d1c06d1e2146562cc8033232946862b98172a33f165c8cec3ab212d466e2cb8033213d46661ea85dea32f09a415a479b8f360b1a3bac775021545ce7889173075601247cf51958476464e038908b032d46461f18430a19b4334396518f877e0e1a8c6c5b30365462e2cb8057006641d683a9096a2e73c441d283af075645ca8c4cf8503b63c4283ad07500dd461e1d685bc9fef3fdc1b75185807a082c833518380860a040b947e380be0a843f151818b0e06328bfc26906760ad2841c25d2106170a8bec3111fc945ee05783fca2f315f40c5517788aa44528bac4e31e6944ce89985bca2e73ebc7cf857b100145c62d3857d22df06d40d9818d1e9e062a8b6c589031945ae1708224a2d316240c54775a0121dd283ec59320f9459e2c981cd032d100e1d283b91f7e3eca1fec3fd095e100a83fc59f00c608d483f51658b6603740d951638c12195a8b0d0f707a612ac210515f848a16b480b505d848a4172871d0e3217d457619e82b4822b03ec08a515b8fde144a8a1c5db228545661998350a2af00fc1f187baa2ab144c3d287f08f7710c43ea87d3200641b43dd45338a664522894c05d20c208dc894480b84d20a3a3f3c5b103651a8635087e71015454e1388456a2a307fc2af514f849a0b9c0fe802f01fe414625a84bd084d03468289144819f034400380cea29b03fc017514b897613142115149846e186a8a3c56721c14516284813ea287020c1005141a17e0f8c87a500b8ada01e401f820f0136402c1b7513f87c2419287ad0f5086144f61e983f8a2770cfc17951398ac616e289bc581071541f683e90d2a26b198c3db5133900a41b482451318bae1ff2896c5650b7d42fe01f90bea24715c41b851178f621f8a889c56710694446284833d027d443e11981968e371c6c066510b8af60e1a840c2332101437e84b90df0b8543fe2d191009ea305940174f499e923d440e38f44a1f314c41b7471b8e861c6a87bc3d307f543d63eb87b88b87170c29885c0a1e3142c09f50ef87ae022a876cddd1bbe131a3ddc7bb06dd438e7fa90c8a0fb41f486450dda192159c021880720060dc286dc3db084d434e02d82330b26065a864c5670b79431e2d583a2a18b081413d878ea17f0f8c83250bd80ba423283fd07f209142e62b285c2a16b0cec159509987b600ba846d0490b3e08cc83f5081819a431c0cb507f8f921dfc0cb4f4983ba070c7a4505d8b5a06ca79dc4ab1e75415627f8690a08b402400950198b660e8a7dfc5a507453d7e06383ec9e7712bc2114f2989a2144a76ec593219121161d890be9077072484648358b263ca2419c5631e8d20b62c98f3a9057164c76e481d82ca4062401c6c91f7d20061ad8f5e8fff015487647fd86b6436a3fac06321c51fce1aa90d28fdb056c82247e98d7e41523d9c6c320b904b608d812c8277047409d46d78d7e1b5a0b7c15b02dd05ce0ad8172825f046c097436b86a60daa1b6c35306d90dce1a983728273047409c419b82ba066a0cac15d03290e4e1aa8392832f05740cb46f58d821bd2378c6c10de11bbe36086ee8da71afc369439586aa0e5236ac6bf0da91bce36086f28edb1ecc3b647618f661d823d4c7f50fe51c8e3d487228e8b1ea43a247378f521cda3c8c7ed0f211c7e3f6871e8f8f1fb43e347a590761e923c7c83b0f1d1f4641d87d089532114254471d903a1c723f3c81d10590f4641583d08faf20ac3eb4267906a099a39dc8350e751e8e41987a28e2720cc3894541900615023e7c8010a811f363ff85408f971ff42a044a98fce12a23d2c7e909510f463e683d08f471f2c1e847918f9e0f42169c7a505a51e3e3d182d284cf1e3c133471d8f22099a009c71d00251c6e38d80128e271c4c009471f8e3e004a391c7230025418602e910ea0b7018c87b505182ca42e2827c1632179115e363845682e315bc0b84c678d8a319a824c063213140f6090905a8dcb1b0c37241d783ae4182813c6c520a140361ad9048a003019481e40ff824603fa337c6c70cdd08060b382008df71b1437d46ff8d8a1bfa380c6c50e0106ce0b281b2836305940d84133823e04ca0c7c163031d06360b1818c8313058c0c4418b82c6062a0d7c165035d0e161ad838487170d6c1c545df8d92177a371c6c30dc51b8636186e08dbf1b0c36f43a386ba0e8a13ac16904e911861b08460827f048409f46e78d861b9a7e8c3091fa10e1e1ad838687070d6c1c14fe38a0e1de2061c6c501853f66034900c9ec70d6c8134f6189d23f8a7afc3f3070d3d7617382e1056508a6299861a8333164c0ae8de50331088e11182d904513d6e25784269eb318cc32b4f29838e3ca27aac581222d3d3e19d8fd88eff1ea43bf4f4783ba16f279dc1c702ba411c11a907e9e6b0f4c1ff47b78b521eda794c15d046a420276ec1cb00ee379683e85be9bc712f42494de18a1220c61e98420901f11b43f887db90761f6a3f5c50902b10dc61a983708fc705740cc47c18b221e7a3dbc6f70d611d4e2bf90fe8e9b164484b473f800601c239ac03500e5119e071802e8723059431981b2858b057486e40999dba026423383b71eaa0e941c887c103be3d3c39a848f1ec23cec1528bad058a0ada39acedd0132) (ReplayFast.packedGroup 6 0x479a907d0cb051d093e0cf81e48497093c170824aa35b0374319824c8fd313348d687e8a41b18141fc520ba0c61182900c6312401482635682b4a40f31b415e8c88a40b3d741245203867e1ada900c3430e0147fe2d881b0a3fb117407f51fb873e1a428fcc30f200947de03281aea3eb44bc21251f3866213f437951f18b06062a8f7c66908c1407e062901ea3db160c0c451eb891e0e8a8f4c1890b0e160c37351e7863640128f2c4d70fd13ece33a8fb2a3c7112431980dd084d0e861d0842481170f6c06a808aa3c306a485b51df8d4a1aac8eec6030bee157a8edc3250de1476618186750da5475e0ba826b051d473e05391cea3ab07dc06e91d18c7a47428e9c1f723a30d0c12651cf813a00ba8e6c17503c9472e1348292a393160489551c78d260ada7d9c3031f661b4a8e2c1b11fb218dc21251c38b5a06c28e0c63106860924032824ca37f210c37951bd88b203fa8ddc21f0b0606328dcc30909b6178436a51b782ea0a428dac39d0abd46ce3388292a363019401751af8c0e40128d6c83f23571ea428751a98c1202bc11251a7865e0cc458e518986621bc48b8cfc902753fce04685e104493ece7f9828a9f5f0b9c1104fa985c208827c2c471098d09fe34d86f0842709fc1094f758d260ad27b3c19d048d3cde2ba91849e23073c8c2479b801a0a0c3cd479f80a201b21c8d18300fb1dc403a400b9e2201f43cf800b072210747d48f1108223ebc1d78fb3231201c23cfc00b072210747d48f1108223ebc1d78fb30f3e45c48c4872f0e5a408c8369049212e3dd429881e31ece3e1401b817305023cda8d2d08723093ece00583911f663c423cfc39100163c443cf8fb380ae46923cfc39100164694788807d1e223ecc1d885910f3e469a8afc06522bd469e8c480731e21468601b90871f7545c61c8800b1e22468420e8fa907620ebc8b88fb2a343002c1c891a1234b10747d451a3901a16f28d0cf111e6e00d4005839120ba3dd402a918920ed448e2359122908b00e442245358b120f1429a505d80ca41728b9c73700e9206e40d848c9ebf102c1ff4f31808e062a08ac72d224e1ec4397815d0fc60a8407d853b032a3d7c08a4f25850205ba1c8cf371e4a0e447d944098b1210221c8c3911eea3c440e680351e62014434f90d2a2e3191c7d74f259e4a002a850c1d10ae60a1c036877102e53e7e0f1818c8f0306cc7a781b488eb0ae403643919e220e440dc8f9f0f023ea41d884748f031e040dc84759e8206e423a478180161e047884fbb8ad246127dcc58900960e2a7dbcf4100e13e7e7cf800a87233cc400583911f3f3ecc792c6451f750e46788800b0b5a077c79283909e830ae440685c29e4b3c4402880691f520ec42c890a09d6f16441d880370ad20faa75ac20105e517762ee82008f030ee42058fae8b8315542a2868e8a6715a42c6903123091236019805100e10e1602a82668017123415c880d070a3edc0058fb30b1a46242e0448d870a462423ac0751e211026025912a87df00cc2c683eb903601c21c2c00b1f663d041f58f670ad20e121f5cf11074a002c7d983b91f5e0ec47d483b71f3e3adc75985891ec6012c1f583ef225611bc20484c6870b0e147928f1100664624029806d1e22002c7d983b71f3e0ec47d483b91f5e0e941c28f250066462475b8eb30e5e1cb481187b102e612342998475080a122223ac3ef08ea0e0c2c28f37050e3ee2246c00b1f663edc788806900ce1232299cf1100163ecc1d88fa907723ebc1d28fb720321034246cf7521c23cc2244c48d0912131a1c2c00b1f6646247888533074a0ee41d883b71f5e3ea47cf804907e63ad47b183850ac216147b384631f7200dc79b8f41050e03ec3bac77502e518761ee836e8a671e048c48f110c3a3cc402880730c3a3cc47db800b1f6616348c4872d0572206440685330b79187630e8fa90016103432b50e18476459a75ac3bb0a693ac640682b900e91e0603e8f108c3b3c4403e861c8c3f1634870461d80163ecc78880571f6e16348c4907888f708443b7438f8af60f1c29a400b801646247db8f111d6e3acc1c78fa900ae11ec8b983ab1e4a3e7c0198f370c3e1cbc39690230f62099c7ba80650c3a3d9c105816f05023e1230fcf111e4a00cc036447b9f6e0e3c7d4918908f641fc7ba447b88f63e7c7db838f1f52165c788800b23123adc75980650c3a3d9c01b909e8c3b012c16245358092200223dcfb7071e3ea42cb8f112312100e01c909e871f3c441c780531e810e3e7db800b081a3ebc03385a523123c4475b8eb31e6e00d4036872d0e621ec4893878b04ce3dd41c783a508060ed423f8f9f091215ec7a0827901f6045c23a829b2256405c024804b04563c947b3820b04b90e3e7db91891e223cdc01a806d0e5a1ec41338f750e621f5c3979023001610347d780671d6e3acc1c78f9f23223c9423d8f67008e0b1223dc57523063e121c7c7310fae1cbc811840d1f5e019c75b8eb30af60efc7df841508620f748068f63231e45dc7b3804908f63c947dc857323090b160f1917084f310541c742678b320b12005cf3100163e1212fc431019f1f5c398400b9e22002c03ec0351e6d003614191a080173edc75a8eb1231208dc78891a500a2468c397872d10321cc43c58f19019e0334006800b00fa408c12e825f0c3a0be41a584fd0de2))) (q (q (ReplayFast.packedGroup 6 0x16344878eb11065243e17182e9074a0ec47228fd9203223fe24782b4908b083c08f83e70ada21d45f18a9717da205c11a902506de0dcc0848d9719fa078c1db8da28ff706e42e88125024640d40188d4d19ea15b41088d4703c6352c6aa83b70b1a48fc4198d53100e400c89f4211846a166402a87fb032d05fe16d82ed044a131409182e3096604940bf821102c605ac81a9257005e10041ae88ff121e083c4228d5d1a9a353c6a39245049208d46aa85cd19ea0eac490490f86ba12cc262840105da047c1718d591d523944737890f0492384411a8927012a2262487c597007e06e40f18d231d2a0eac02b80710f32432247fc2db05da089410881250246058c01784b3098a40d4200817f05c6243c7a88d591d5239441f1885b1d0a3d7c47f80f304993d7e11b80f31b093d4616d82ed044a12cc26281250246084481a8401121e058c017816b02fe0b8c42282491ea23d7a108c17f05b60bb4112812305c604941088d6f121e4234126824902ca00bc1ad924724a603cc42d52479ab237b492381d11a4542366b7890f0246049447f8f5f1ea23aa46f682351c2205940178551036606e49234f5191fe243c2628123097604941f2924f211a3a24210823506ba3d44704524f898a048c25d812512160594017924386ba10aa846c125024240c622480ec9ebf23fc0918125024235646ae8235046e351c69c816501da00bc1ad844924a535be6b792431ab108460bf82db05da0894262812305c612cc09283ff08020d6c01781650492084448588ff1ade3d7c6ac4d6f8416083c6f6490b921608dc1198e149217131425d84b3098235bc2acc235205508460928121087e03b20bfc2db05da0894262812305c612cc092890b206205fc12382110ab2058c81a802f08020d749278d471a7235346a7805b211a0eac67a524f841e493c47f455985c60b6c1768225121605fc1239031098a048c25981251ebe083c2ac88ff005e0d6c200924f921e0f9c70082331ae93d7e6a38d391a8608cc10688fe8ab30b6c17682252062083c2ac820f089221622acc2db05da0894818817f12160844469854b098a12ec25983ff0846243c7af92528423242c26284b30372156492b924f0c8e0ffc10852578246049492b4559837215620bfd03105b60bb4112890b098a12cc20883ff02fe06e410885599a8e06ec0e38d4322f23552108c123024a083c487925307ca40d470481bb013105fe20e8411024604940bf820f121e494c1f2835b206a3824733802f0132167c031854b02e20e1c3b783a5042105fe2088123024a496c6a1820d121e494c1ad802f0aba152c2a9855911a605fc1c3525b883a353c2088d53024604940b19035005e353492983a711be25b492cc5cd0799495e0c581630a9200ba92ac3230699243e0918125121e24440175253a4a60f941f08d4ca4a7354c1f38e48a4a349440dd81d11a1149466e881c51a09493e92781d3038e3742927cde903763832818c2db05da08944858123024a35647089031005e058c2a58ded041606ec469924f1ca23d7c737859f1ab2058c6f6803d0a9649441c383a5213e348a928cd5902c637b410584c509660ffc21f88589ebf131425992511ebe0e1a928c3bf03d1493e16d82ed044a38440b18ded0376356410584c509660d8c79b84010ede243c3d883e31d0a493c2058e6ea49f167c031924ea0630b6c1768225121638446ac84c509660d6c1ae84011ca239bc01f859f00c640c46f6820b0aea06ec488906707c61dbc74287b1249f443c2088d84a06338441ae8e6f0b3e0d6c728803f0a92062c0dc8d230756427a485c4c5024612cc0928165005e0d6c1ae85490802242c6ac8e511cde00fc8188ded031606e40f18d231d2a0edc926c591213d40c61ad8e51007e082c48883e31d0a40c4925c6471d29491e1ad8e510aea00fc1ae8e6f1a460eac923503186ba39bc1ad8e510752074c3f687770572446c691490b896613141ad840106ba2114106856f1222242c6a68d4f008a492c6aa85910752074c81887eca49712cc262835b08020834488890b1a9a0f84924c6471aa5242e1ad83e707ca242c724524780ae4692485c35b0c923982422c54906ba0d6c422820f12220f9c1f28e491bb2391442d818b03c6344472683b1089e242a422cd4d1a9e350c2b6818b0372078c67a88451aa949166ae8d590ac60b6c176822502460b8c0928d47049208d447f820d1a86058c81a802f1a9a0d746a78063075220d247fc123024a23fc47d802ea48708346a15241a482077c67a5241824a048c81a8d4d0b1a059491f802f06ba353c1d4910d19e948fe0928123206a35340188cf5076e16f440682b900e61e7c02b8d39081a353a3d9c4e5062a1eca91ec095025d48ee0ce81ec82ff17340f48163005e05fc2af52398bea18042af523782ce0594123523589ea1b0408d84d10f4948ce0fe824ca4630d6c1af83f8a45f17fc2f9855ea45b19f4341855ea457153c2a1868ea4531814200522787a6488c1fc4ffd9ffa144a912cffd0a29488e2c2912b016604ca910c13b0ec71d8c289521f90863f2c19891f302761854062842aa43b14046f1842aa43710f48924b5189ea13dc5a84f079f2a3c1c1d58fa29dd30e9c1da8ee8a4330ed41d98f0ea42f3e6c77d83b91f3948560ce824aa427035c1cf8424a423184c32b51e789da) (ReplayFast.packedGroup 6 0x494c2b683b507d743d41b7437b80fa0e146a7821102fe00c46a1856f03a20dec3bb82b9083a2fca1c2c07d042205fc01883851a720fac6aa85a108ea1d241d792488e9300c41f58d5500ae01c4397872d2006408c3d887550e92078c6a3859f221d1d566a1856f06f51d260188123024a40d46a68d3d0ada0dbc89192530eaa358223ac1db1a950e1601883eb1aaa10446a983af070a06e40e2905d1a8d0e1602b8071213e1cbc298859f2046351c82e81e306f735bc8338d4280fb08440bf8031070a01f41bd847507d610446c043eb80ae158c0ef83b10b220faa23ac05700621d243c68e4d009637a40e8817108ea1dda3c6c3ab04c11d262b181df0762164440d437b8062102c73581df06f61cbc208879f1af10dee2b184c5024612ec25984c1024a400c811817121da40d472283e7076e0dba03ec385042205fc018837b00fa0f949298e811cce012c0ef809908673eec3bb82b9083a1e7c6be407d86f6131425983ff070a083c108817f05b60bb411289f701ee10cc1078749180e01f420e83cc8e930ee420e8e6a80fb012c20e8ddd1cd6074403e8fba86f7131425983ff070a083c108817f05b60bb4112811f02420e343a48a97161627dc07b80c50f1a0ebc603865d079a0dec2968c091816135427b9221065a0cc45f18631181d1e3602b838d0246049474081df1d6e0ec404c8c07206a0f323a4c05707ca494c740804b03be3adc04c4385842205fc01883850ade07448c287770572200c3c681d10ade46143bb82b90ee61cf4107803100da001c028809b07ca1d22401c64704211e3602b806c8e9335f4219c41d1ccd0e16108820f05b60bb411284c5024612cc0928385206a10042198c0c8cbf421403844338c8e494a1c2c6451bed09861f3900a842309843a481db1a9638dc25984c502fe12ec260880305da0b8c108824904c21d240e881df03b61e34200824d0062006c00e82db044a197c21983e7070910ce10784328cbf197c726856d10ea0f9c1d58817902e40941b7465f8b2e0d5410785d10b4e3754712857d0ada21d41f3855f1022243432f87148f1b012c6ea474984c205fc3a4836307de073c686474999ea083c16d82ed044a0b8c108824d098a12cc2008d1107ce10ce06e89f684c30844115817f04c2349c2198cf48be3408c3c44433841e09743c48389204621d40b883ef9a22012c682426185da0b8c108824d045605fc01883ef1ade09842b790670ee61e2c12e43ef85da0b8c1088249049a05fc16d8225098a048c2598125206a10040928123206a08ac01883ef0be21e343a48d4d075610ca3c6c125024640d4038872f0e5a1cc4801906d0f1609741078d4d1a7a15b4891836f1ac2494c9208d5503c6169c3aac3cb219d17c61158d5d1caa083c1f38b7d03c63a641db908287df04940919035000e0fbc03a872f0e7617c46ae87551ca917c602985d11a8236dc10783e71ffd0fbe02b800708660fbc72a8e73076a103474444339a9a353c1da840d1aa50fbe107825d0f120e2439d887501360e16722840d24a5098601884c5097612cc2608d6f1a8609743c4878d0e760ae4036800700ae026c87683e5081a0262108c211108a36241c28d0505b60bb4112817f07de17446b784c5096604940908d8f0e5e1cc41c4878b0fae1fec130825d1ada0c8407680f307fe02641f28433161617c42678db189ee48826c7c03100da014c6d84d899a0a06e492881df0366169c6f44845842221140dc925103a2074c0d985a71a3d21162b7838505b60bb4112817f04220fbc2e88d6f024a04840b88773102a1e2c2f787fb07ca211468d903119f121161c282db05da08940bf821107de17446b7856f02e21dcc40a85ef07ca1e2c3fd877704c205fc018884512030ae403680531b792116092812120620d2408f8121089205642978d8e870b0b6c176822502fe08441f78d6f096612ec26284c1100600c46a18cf50ade0744833876f0f62211448083851a8d24062e88d430ade00c40e890670ee620542f79023100e1ddc15c876f224e056c00d801d1b1235542d390171202353492983531ebe1c5432f85cb0abd3d7e2cb8d4f081a2fce3cf8d389203352c6a1815b0036007416d82e90af634f4147855f0502197c4808bdf0e2a165430c8d650d4a2fca6c4c58d0b7a0e941d88d4f20323f6469e8d4108fe0a6c490c053223d211616d82ed044a0494090884516e6351c11b81b31a72169c49080ec8ff708dc12e43ef9ade37c469387fb1aba00c40e889d702e21dcc3bb873d05720fbc079879f1b110fbe1f78d5c8ff7357401881b902e21dcc3bb873d0572349c30f83ef9d120f941f7461f8372131425d84b309821e7c036902b00ae103473943ef8136001c036421185b60bb411284c5024612cc09290350802084472a8d5d07ce083c6064211896613140928123206a10040bf803105b60bb411285d10ff60fbc6a68cf50ada08446a381b30b66169c6a78d550756015c0ef861e8423071410843ef841e0fbc1f3856d10ea2f8c40b8235204a27dc1b78f5f1a120ed42248e089ebf06cc2d389218892195a1f7c20f1a22211470081b30b66169c7228e4d00ae0ec42b181df07dd211611a81c516e51fee0928123206a00c40dc817b0ff6083c4228d11124238047a8c2350b32015412e907b032d24860dc8125024640d40f18e251c9a)) (q (ReplayFast.packedGroup 6 0x1f5a3cec0330b2e1d243ce87d71c120ed470047d780aa1a7c133479d9d120ed472a47498c7e01f2398c163005d097e2cb861f00fa1d2431f803304be0154038872d0e621ec43eb82671d12464472a425f9c1238041f1825f00e91d262cb861f00fa0bb409182db024a40d41df821f0c7e1d2402a879c8e931d243cec64b1c411d2601980710e621f5c39687b10e5e408c0928123206a047c0ae82671be2082c0b78909152a36ac08083ed012210c4744461f8b2e025c176812305b604946aa8d1f1d0238340e287491d32187c7269035043e37a40f4820b0f3a275a30fc7491d3201540e2803307c60ed4038872f0e5a400c3d8836f0a621ffc30f474980aa07140198123024a08d4133877b0efa1e2c15c825d00e2082c1da8de9206a39322cbc097124a347c2cb82ed0e920b8c206824d103635546c080791d3208dc0288033019a1d0c398879e903706e40e2918d1c19165e04b89251a3e35543a4807d02460494735881b1d3239ac2cb8d1f006639341d58bde97e7076c7174bdf80ae41d240dc581206a0fc45ef83c510352f7e6d18de900ae00cc8508e9c924b193403e4923806600e46a6490f898a12ec21549018b2e427a47ec1d103b637523fdc7f9032d1d26321807c8e7b00dc0198d4282e30eac0b8461f883a36020b8c40b1cd5025e03e80970c8605c2299c40b08660edc1d88748886734541d48d1082e301f404b85d70a660e94176812305b60ba426081250f1a0d6c2c09035043e10cc67a8d051a36082c01e81d31f760eb43b98d150e7a16ac20e90c719f203dc247817110b20f742af83830c2619ec3374433824a048c299878d206a025c0ef83b90762354c86a80990866399a04bc5330246049404b861f206a1e363c683b7077239223c6cd1b0766344230fc0970a6616dc30f8cf51a4e341468d820b03a63eec1d687731a2a1e2c12e822b046a34242d981ef0365187e0ef83b91aa6435404c8fbb12021dda04bc533074a01f417682db121e087c60583b70762025c6a18d4d1a9e00dc2c083f10706103469e84791a72358402890a0812f077c16d82e90066362404b8df11caa082c7dd858107e20e0c3bb8dab08f20ae475e82970c3e17c61438b74812f10340ef80971bb217c46ba4097881a077c16d82e90b020fc41c18479052e025c6c98d690be3082c7dd85f10ff5025e17682e3081a093401981df023e025c1058d6d00f2014411b88f9012a308c3c68bf291f311244d5478d812a0404491892507d9025e01981df1ad61cec811878d1ada01e40288237012e23e447e8bdf02020fb26b5c0330e5e1e2422987fb1ad536260ef84c5097612cc26090ed1ce615a47dd858d204635e640385ba981701f43278d32921f14cc176812305c6049481a890f19ea349c68883a91a2a103467c824d046e302c0dc81c7231a3422605c1250246058c1ae802f023e112421e89d91356281c0bb809513d9243e0928123206a0bb417181df076e0ec46a68e551c8a1634206824d1aea01e40289081121e38025f9c72f00d9206e23c83828a67206c2994be39d62411a422c5550c25206e0ef87329007015c75b453380fa0bb417188031a4e206c2998be3078233e4126823708922812299c5331a2233d48a08d1a9037200c6938cf500fa345440d8cf9108a2f8e32782db023e0b8c09080f30a5624361a88158908b131425d8420903701e489448038eaa01f23cec41d01ed1e360e98fba8a6733d403e8123024a40d468281d30a66349c3aac6411a651d262058e448e673d0403a45d38ba616b42d48e1c8ba73b042d88e1487df175c84741898b0206221bdc181043d0dce2c083c503130fc41c3417f8a9a184a03ec07d1a4601f416d82ed044a05fc1b98e511ab200c40c48e9503be0edc1f785d31cde1074754858d21c60dea2e9c3b703be49321f7c07d05b60bb4112817f06e639440188d5903123a541db81df1b0a1234397872d0572400c3d8880d217e434c7428e111eae3aa41f7840b213e39ba1f7c58f0b223acc737848f078240620c4ce51058e06241d583b51cde3a14205840d1d5236146e18079046e01448668452858f076c71941899ca20fbc6f6857d0ba61cb439987b120da1e743a487551cde412470881e30b4e06240da82771c660a6c16347558afa16941e190410b9e002c0f18e1100ee38ca3a4c0531b850fbe0e88f370eee0ae403a879f07560ed41f743738062012c6b78ded1a46369c0e883730ba7370c229c05300d90fbe6c28e6f06f71034742437383a21cbc8118f251c6508461d2807482e301e404d407d85b60bb4112817f042201f467a820f00621314259837307fe346c1f289f701ee0dec1f78d1102e2301c20e8d15075a347c1c2c6451a6505c62b783c9077a347c68a81d30b22461c814817086f7083c1f2856d06f60e941f5437b980e10741d38d1486e701f416d82ed044a05fc1088cf319ea083c01884c50232047c2598121085a0dec1b183530ada0f9c200890d152e2c2c2958411181633e427b84d10a2201e43f7809b0e721cf420587b91a2a0dcc3a4871308a612a42e987a286f705fc108807d19ea00c41f7815b070a102c68a83550e92104467c807906f51d2602e841119f111d60e986471a3d0e162b78f111a190dee67e876f0e2603ec680407d842201f41c28d4f02fe00c409181250816354c1bd90351a9a) (q (ReplayFast.packedGroup 6 0x114c08a8e32925315f416d82e90526063245ac1191ab2011c0b18123024a40d4017835d1ca20e9c7374897885a131425d889700ca22d2486c1e100e9225e08c8d59008e058c21684c5024612ec092802f06ba108c08c8d59024a011c21684b3098a048c81a83f901de429208cc08d112e36144868d23112e3614216808d00fa01540c8806702312436708806500dd225e69180c5085a131404684bb112e01bc45ac0690845225e70881c5011a225c21684c509660ffc1d783b9076a39bc74a8e510af6463c00a807c912f01e40288e111b8600cc246872d0466032e0ae8f190f62065c0ca80cb0a760434389486189fa04ea2dcc5b91fea42fa427c4db06121b523fec1c51c411fd6089869b1b951f0e7e6834c8ef701a48c64755823e04840ac47418e82190416d811f05c604844864743898a12ec213474180de190431f80150946127c4f091c90f1a3a922f8c34902b10e1606b80f682b70ebc8cd41199c22370c7378e331d0a167c1d7883a807b01bc027801505da0b6c67a803d19f2019408c85f1044a348c10783851a120bb41718d27049208d40ad81b9026d17c611481188a5f131425d84758c7e0e563268420826f08d44308266823301bc01e8cf900ce34540328d090b3e340467a80231a3e071c08c82351a4e04dc68d83ad0fea438c6978d110b520e542eb87fd1a561594899439580de00f467c8d1f026e346c0328d09038e33d426282ed05b612cc1128d2307fe083c1f281ed16f904de037803d19f201946848cf5023208d44b6411999f2019468f81ed023104a608f8121025104660328d09038e013c0338d150b3e065c3bd878b0232348c00a813704b904a62978158807b01bc01e8d1500d20b8c06282ed048e342411981291a02342417182e91a1a0ac40e182a1170d0986822810a82b745e49288b72825301bc01e8d1500d2342411982e3018a0bb41238cf505b604a40ad82251a46083c4f680f70ca234ca0adc129018a131425d863f0c9a109a094c1b900de00f468a80691a1233d403c804f1a3e164c8404119841e097201ec0c5098a12ec1c6842302522b2c08c82371a4e0d5467a807900de005417682db05d200f40f18d1f02b616241b983c521ce0894149818e82b70e34688843304c204ae3aa8d22807b01bc6808cf5009e341467e803d0416056c0dc80fb0e261dbc7928d0c82530e3406284c50976108c08c82371a4e0e3467a839519ea01bc00a82ed05b60ba41b983c521ce08946918cfd1a56083c8b48d05052e11d42f8411980de33d45658d01023206a4027812b02510e5668886430c8e348c68f843304c104de10189ee82570bb417191ac82530d5403c812119fa03ec01d80cd0e821d0c1f687c30a7a213c4328113072904661c680c5098a12ec211842d00de34041aa8cf500f233cc027852b19fa03ec01d871b0232047c090815f02c2225c49488b5025204ac27b8511026e2f7e3d087ee95970e34062806b00dd27be10591f11a0925b62088d2692d7016c84049258b224322484c35d084523f61ae8420903735541058de886db0db46a6400787c6001a3cecd810466383239dc4c5097618fc21345978c6609221b6c20b1bb1097e17682e3024a0484076841d049105be1418b74800f0e9c01f843122ae1f54003873b0135040e06e80f6812f01c43979003220a0dba037c59700fa025c0b7806f098a12ec31f842080df1314091811f096604946aa8d1f1d0239ac01983af06aa015c3ce806f041637a481a83fb079a3934565896b011e368c884900307da040c1b6406f9aaa347c7408e6b0f3a015c1d78033098a048c08f84b3024a097c6f48163206a0fec1e68e4d1596301c4b6802f0302368c635810900de42141b6425f80ae0ebc019825e8f3b015c1d78033024604941f18e4d206a37a412fc1d1220a46920b7c09702de097c68f879d1aaa049409190351bd2082c0e8835d02ca00bc6d180311b7e114c39790231e4a38ba3cec0970b2e097c7408d1f1aaa0494091835d02de059401780311c9a0ed41f1879d1b7d097e03e863f04bd1e760298431019e01ba12fc16f04be078c3a4912e84bf05bc12f812502460d740b2804d005d1e2627e918884bf165c03e816f05b60bb40928123206a087c11483bf203211fc1ae8165005e00c412f8d431a7a07448208d651a82014c07d84530e5a449c08b82a51a95097e25d84c5084e097c7ec874985c60ba430fd0410569097e06e8125024640d412f820b0577192c6fb425f8c96097c47e89d684bf0b6c17182e9033a0a3c1a889f113de27cc15e8e3e8453192c699416f8b2e0bb409182e3024a187c0b78cf51a12097c3a482491a4e08d42cc82bb206a341401e820b04ba1e243c39023103208a483342bb9a12346c67a84c505c612cc17483fb1a220f8c8208d2f057634041548c2a84bf05bc68481c31a1905be0b781c503b637f20b7c61f00fa05bc6a3805504be1e7449180710e5a1ec4133863f1ab91e7612f816f1a8e01540918125206a1d2439e8d5d0b3b01c4845826684bf05bc6a385971aa6048c09283b51a9a40d43a4873d0fae35720b7c61f00fa15dc09181250066097c1d2879d206a16746e8820b1b2e36cc029845321421cbc70c902308f205bc1c182770c0a1a322cec61f0e9200cc02a881b208201b47608dc70e5a167415491168e931d2430f481b8066) (ReplayFast.packedGroup 6 0x36041db8d7484a30fc47b1409180de019c03481c101221e74485825100ce0e6c20580f713c1094648583b9081638241198d7c81230b8c037806705da01a4123804f023e04844ec8aef14f203dc221843f088e10b47b18b8d1722248c26c84f70a221fc43ac84f709b22764036872d02aa3c645c482fb064604bc91080910199070603e8251038206e401e8d1f022a074c6824251838208a60ef8bf28383192c0e081b9022a00f411485a70ff908a60dc8577098a12ec31f85cf0c9a0f0c2104115808e04520e0c22903a20aea0dbd22d052506560db811682331c8487941158b06086c0c540cb87ea429203ec1151d0a01f406583cb1d29032e691807d022a3a1406583c11cdd032e0ef859100ae032c728803900fa0e9487280570196094472840cb822a3a140658d5901ea225a065c1151d0a01f469183c71d2a077c08a8e8500fa348c01983bb1cde015c1e38e950b220e9483c407d822a3a1403e8015023239440e081951c22032c6c280671cde348c6e183b11d2a0e3c2bd90e71ab244ac6d38ead058e00cc23180fb1bda06fc2b982870ee9032e0658dc2858f0e3c17682db05d20894149904e81970464728807d002a045474280cb1a4600dc0198ded1ab2162440040cb858e06e40ca8e110232394403e804f002a04547428d23070e356403c8233019618821c3c38f100216240f442c79a4603140ca8e110232394403e8015022a3a1417682db05c6091c0e2823313b203d411291691ade2dca0cac1c10232394403e804f002a045474282db05d201a47378d2307623a541c7857b21ce35641c38da71d5a00cc1638e33052611340ca828513b50b1e0f190a11bd9070608c8e5100fa005408a8e8505da0b6c09082c71a46070403280691b0a39bc6e183bf01ea08946ac8033091a01e4397872d20da13740cf8403163a2c2412a8155168513765bd91691add100e1aa804f08060fb429e909e8807043c23443bf80fa07040348e6f06aa370c0328d851a460b1c08c8e51009e04547428121112e3564019848d00f2272c43789e10e5e068c1f6810d143d070669181191ca201f408a8e85077e36140798067112e370c6ac803303810efe6e180c51c22348c163807d009e0454742806b077e03d46ac82330066123403c80cb0e590efe69182c70232394403e804f022a3a1444b8d59232a102c75442c79a46077c74a81191ca201f400a81151d0a0e3c0cac1b905da0b6c11281d122f237b208ccd23058e01f40ca8d23007201946c280691cde046402781151d0a01c4396906d20c23aa41df859124950efe03e819500d239bc08c84031a45065608c807d1a4600e40ca8dc3038338446918e6f038a013c26e8e32832b384469181c50072046403e804f022a3a1417682e300ce36141238dc3046601c4502872d01ea032c03c8d588233348c1d580391cde01f46e18025002a2b2c70880671b0a013c71981c504660a843cf908b032901f603e81151d0a03d408c8e95022a3a1444b8e510ace0efc737840b1d52070401880471a4637b41db81d90ff60dbc1ee87768ff7045474288971ca2400c4038f568383046474a81151d0a0efc737840b1d5216341ae88971ca2159c091811f024a02e4565802f081a080c70881631b0a37b402d823b008a07043fd489780920fcc85243bf82323a5408a8e850eee0fcc72883a9022a3a143bb83f31ca20f7408c8e951a46159c2c88039077e0dba3bbc2ed05b6047c09280bb017e011c11043bf80ae1ed4128d06d2339046669181151d0a01f41c78e5100720efc3bb8e11038a046470881c5022a3a14176812305b60b8c174812506ba103420585a51b0a3aa4128823b11aa00bc02390cf1bda369c7568297050e2e123bbc3bf022a3a1417682e30b4e06cc80983bf02ca0454742807d071e394473783ab01ea0b1c176812305b6047c09288dd005e011c110843d017d0efe08a8e8500fa0e3c72880390372369c1df8ded0aea38cc8c1876f0eee41b415c879f1b0a10342088e6f1d52015c8cf43bf83720454742838f1ca200e4091812502c6011c0f1802f1c220d7408cc0551cde0eac83b4115912e36146918051022a37b401b81d116fa01c4397872d1c66408c836800d1d5a0464737909f20c211a42cd8ea908fe3acc89a8eb8823304546f68d23006e074444b8d8500a22df4038872d0f6204646ac82ed13de01241ad82e31596384412381e521a608cc5c583bf1d292df644b8d8500a204546f68037023235644f78049074a0ee474a857b2256369c23c90a11d592b2e091812502ca01a401749ef822a37b472885751a460ed44f78da7072238ca4f7c11503a237b24b6c575008a24a684390668ff71fec8334897822a04646ac842d05da0b6c11080ef0e2f131408f84b3024a02fc05c804907f1045608c8d59024604940b18047112e384408a8717206a00bc728835d1cde348c01c90e88e2f348c44b8e110e2e39bc08a81c521d522d606284228e2f013c08a88971c2204646ac8047085a131408f84b3024a019c6918d85116a39441fc80390182080c11981c50e2e01c245ac0671a46013c6e18115112e384445a8e950b2620ec71948b59b86361470882ed05c60ba41df82471c660ac411982a11851045644b8e110232356402383a5116a013c69183af07720ed47378e951ca2370c03390e71b0a369c01a89290372))))) (q (q (q (ReplayFast.packedGroup 6 0x33f40238d050256349c7ab88072046075a095c0310255017e1de8d110786347c2b383a51a1241f467c841d1a120e94693883500be340203ec03102e200f4077807c81970ad47ec407d806201f40b880cb1a3e0aec39d40cb806205c401e807d1eaa032c07a878c82e3032c018803d00fa3d5402081711a3e06243c64171807a05c401e8015008e41046978d0519fa340416d82e91a1a1d2414782a50502284a065c031007a010403e82db05d2091468f8d0106da019c077904104be34bc1288d0d0e92341467e828f01950db601e81890e750916018807d007a3d54688804106ba07041b68acb048a3424077907d19f10db62b3801506da201c7ab85bd1a4e163c863848f1a5d0916018803d02e201f20c4c2db023e0b8c0908188808300c403e82db023e0b8c090803d0082062629580f5203a0562020c0310082062403e803d1eaa10cc68885671a2a16440e084c50976346c8c3880520da1084211904901de0914684436da046011c67e8d0503af075c6864189831200c468f42bb81ea00f2020c3a5031200c403e8041007a345468f8d0900c60aec22788970c8634448898d26857701040188d090312345401e83a5038201f41e68049217a05c40778cf880830e940c48031038201f408f803d1a2a347c2c88041089e225c1fa81711a2202fc02390c90406341440390230575010668f8d150b2205941d281c100fa048c08f8125079a0d6c02483f7005e03040278203043633f4682804106d90e1e07780b8857701142ba9066831314bc03e4171823e049405c806d8c1202ea018c07d098a12ec036847500da01f426284bb006201bc033863f02e2109a048c06704bd00c61ae8031159606240338090831301f4036863f098a12ec213807d00620622128c1e3022909160928121048a01940764173804a426a0b8c07d0c9a01b204bd08702e100c603e806d0062025c26284bb0729025e03e863f00d900c600a806f00da01f426284bb00620644326863f084e0246077825e806301b403e864d00fa01b400a806f011a011c0488097006105c62ba9182812f005426282db09760b8c1749041078618fc3818427051e1d240628fd901ba025a065c281054a316204bc121023e28ec4d889cb142e13f4198830102761d943ac812f09a2135451a849f146500c6048806d002a01bc02380490062070403e84c5023e12ec7008d971ba215d432680750e5e400c811837102e604241e1863f136203bc2134091812201b400a806f008e00c403e81c10c9a0ed46cf80990aea36f471584530ee2460a048c01500de01246cd806d074a00c40e08fbf08fe410472d8db700a6114c07d872d224e045c1528e2480db070403e82ed023e0b8c0488097074a3d540b883b107720edc3c682bb1c8a032c00a8031008e14cc6cd8dd91caa103412685691aea014411b88f900da1f5c397872d1c02408c89390191fb205cc23f829b0202045c6db40cb86ba070403e811f024a2b2c06580c11c0203c4101821b0b2635d46ec87ff006e1fe43f64171812e024403e83a51eaa070472683b51d0205c40c4c0f5019505c61da8e81075639ac01c83a505da0b8c00a81711b463a642068d81049a014403687d70e5a383489390191fb211fc14d911f1b7d025e0e083bf012e38341c38e6b0312167c1284189877e025c7068055012201f41f881891bd10e1e1df80971c1a015404883871c9a00e40e0807d023e04941c8801500ce0fc46c080711bd21cbc396821b20061ec4060910f07ba43e21c8c35d077e02440918125072237a4201c163008e00ba1c8c091077e100a04bc3bf01220e1c726809706ba2b2c02383911bd1025e1c38e4d0072070403e811f024a39ac02b84031bd2086c02380c107ba025a201c3871c9a0e466d1857503820e4471743f1870e39342ba80390382047c092807112da1cbc10190030c3a03021c3c1c100fa048c08f812506b6160402483f707160304101821b1bd200dc1f88e0d02ca2b2c0178e6b009e01940388d811b7e1cbc396902320da419c83087f30ae63a6475085d3070d0fc601b805500e21cbc81190670ae611e474e43c780aa20d21dfc1c11d6207042e143bb8ace164c2de436d88f61fb215dc3f507ee3922128c031213d06260f681148123070403e806f0122062403283bb04a20aec6a38e052336385215dc1c100de062403283bb00fa024412882bb06da00cc01a8d3c86db01bc02781c100e21cb43d89167046a01bc02785931b8e20ec71b42bb80de013c6aa8e0d1d3200cc2ce425180de00541b68251057639aa128c3b104a10eee03e864100de06240328091009e39ec1dd80331aaa35046a383b10b2220ec6a543bb80de02440c4806500fa190473d801507760aec8748e0c84a30ee473383a5076e094472243bb8b220ec40e0909e871f159c1b74387a2623a721b6c06f002a0db41d882bb85760ebc740436d9cd6353c1dc8e670c86362215dc3b107560dcc72641898122243c048914b0c8601f2048c06f038201f40348067012207a40c480f70e821d0a0c4c06f00d202440f482e300ce0bb4123804f002a070403e840b03120aec7068dd11a8e0db470041898776062215dc06f009e0aec74c8df11aba39541b6c3b723410aee39e909100de013c133877d057201c415d823b16e60db41db881a812301bc03481ed01210b1e1dd82508577) (ReplayFast.packedGroup 6 0x1092843d1dd210735d42af508182b20c447064d1f84da1aca2b9c4fb0ae5343678781d31dbd08a61148d1f03ba343283ec63d1fc616c46b0507b87523bf27e4c3311f9141e613482b0877f0c2426d83be8daf210436b406d80da087a83bcd0f03ba348283ac4ab095e10aa827c6510c8a1092813c311204d41363448290a097130c21550458b8e157a819c5a30e0540c682f90b3044940ae1cb8501084140a614782e7043d409e0c185790521408e7218ea703c234da80fc5b100ca06ca80ec5a30d65406623084c69ccf13ec198827f0226399a80ac5091b3e04fa808cf6d1dce07547a6500b83020a3a7fdc0b11ff538961848e249f9307dc1238ff1018a18547e488609fff169c1244ffb862202846b7828e9fe70cd4319900e9f9b38ac1a84fc99f9247ca7ddc1f71d7128ee3018a3a9d730d0475c4f9f89ce04ca356c501067e1ab47924f7989ae0f9436a4f75816e13ac79a4f678a160d146cd4f5f85ce0a5a79bc2fd0da53c9631787029e2306842e381ec9d8309a43a14ebd8d261e2275cc633202939ce30a8e729d6f181c23d4eb3898a177a37ac6930c2a1bd25bec31116fa0a3a756c175044533ce30482228c770f4c2008cf308110e8631d802f08ce0e82754c6e7245a3a960ff8d749d430f6431a85de9d3b1b6c7ed922c9d333f6c38c4e958b620922744c17b051d18e61a18639049216c46954e85a20e0ff2704c62f1c113a06283921a98530c540ba860718511b9630286e49ce7031490d4e6f8a0e18bc1284e6b9a12212a321c2df05ce190a6dbc631087a36da733cfc90271396e7ba87749c9b14243198e4c9cab48cc0174e5184d646f2726c0eb243538fe0b48d6e9c6f47cc80f88609c671cec0ac4e2f87ce3de26c0c63d1b0138ae16f828e9c4b3f3c3ac831109b61dc41fa86d505ce3fca710c6c903f60bca70ec5012435386616f8e1585aa0a4a708c73d1a11383605b83909c13141c3804d9f81ce367a702c17503cd1cae90d83d301ce1caa700c4db0da937f6196813a88cf03a42334df7824609ac7eb4de989b60c246f4812c81cb09b4331890a81bf039406f4df183020a526f6d1f7238937a67f68fd09bcb12dc6114ddd97a60b046484dd98896458a6eac181214d372e85980152161371e8ee8dab0abd370e1888dbf842a0a3a6dec689052536de08f850707a613ac6ac84209b670dd41fe4dab8b92195a6d3c46b21b9368e19083231645367e070802e9b37207403281d69b2f0b9c16c82ed1aa9364e17382d90521037e06f802e9b1f0d7c9214d8985ce0b641494d8584da19ba08cc11910352b4626b84db15a136061a190109afb0c44273813304360a526bac3d90bbd35be135802e9adb09b42af4d6b906e3f2c09d4d698266045414b4d278d56349a6b2c6690d6d35861248d53049935762d786b69ab31b1482584c70b5e19a424886b68e2f12cc262871707fd35567f3915105e52cf6191831f1679352e1908d4a9aa701940da4d4f8ff60a5a6a6c62f0a0e0cfc8ef87029a970c7c6164d4784da0bca6a1c5470a861ada3b9c8150ee535061798fe703f6157a47ec35f11f934f6024838a9a7319a42af4d33810e0802697c181044534ae28583450e05349e352855e9a470b141114d1b83f6466221cc43907f9344618f8fe09a131ca41a64d058c6234062e6865699fb13ec09d4cf9864604ea67ac43920b133ce21c8f3498d70c5c05b8fe498b30cf41794c2b82ea30a623d828e984707ec2ef4c0b8b9a2c22603c11309f604e25f9c17d03dd2e260be855e96fb0b9c1134b738c4a18ac2af4b4384d24572584c17503dd2b2e280842694770c440c18a3583ee0882519c6270c5a157a50bc3a722ad148e3608522942716448c34a058766438a3a0c5850e8127be2c6913893b7015c8ce49cb867e48224b6c03508a5248e2749228921f0c4c149490b862246da47cc3af231523560349164912f0154870471d82c21c721e8c35707a11e461ab87908f470d5c3d1486f860a1f5a3bac4fd0ee909fe195827e87eb0c241fa483b89a6476240dc043224520062be8f9e8fff071c86947f380c21fca39dc5090e751ff61ae8aca8ff7012c8b447f980d240623f6c04b209d1f5e26c923c8f3f13641a68fdf24791e7627e88371f96210c09d878d846e47ca3bac3310de11dc67e791b31fa11d2618a868505251d0e0ce90b684ff13e413f4741870613ac911473d89fa3f2c4218139054a1bc239dc34101d604fa395c421098e16bc24883a28e4313d4289464384d611d2310c1a10c5a3fc230ec28f0c9611ea2e9c70b204d16762798f288b1f0b842bac2d50441098603c803b04c115ce062813a8a7b0f4c2748f610c223fec1ff82230b0a012c8198685031914ce289904d0de114be19d8f668a23142c1a286fe89bb0cf4158448d8c5e030a23dc2e705ae05d411044758492093404091b0888f0c44219cfaf0521100e18881751f5e46da1fac4db025d0fc63048224877f04bc3b088410da90e5603290ae84a30944213439189d604ca1b6c6110dc90aee395813a84bf10f479a4251a166019c2104245868618c437e41d7868a43c20e0c57f07dd066602a91668313138c1e9917682e3168c2e7412b82460494201407d891e1ad202fc5af23d501066f28196807b0a840cc40318062070403e83a500820ef468883c31a3e0d7402f8acb007a)) (q (ReplayFast.packedGroup 6 0xc8c15d4d4f938209644df49d985822cfa459c14d1165251e1968db0916718bc28383130d8a047c7f380c501060504382870b1a9e0b9c135826d1ebe27646db8467199623f4216919f0fe23f3c45984f724424ac41948946a33f145427b88c6916722fc45991e5119527661c8870519961c2c062919f256e287458d84f713b14ade66592b11385467e8cf8a1d252f0c9c6d889c8a33f4ac45bcc2551625277e4ef8b78a0fb11048158d5d08410e46894839093bf094c4ef4f5f8c5e141c3818017003a0054076824920fa16c40bd8f5f03dd353e31785070e060c4c38292aa9997133c26684cb19952766194922081070504189811f0c5e141c3628269067e0bcc7f387030d4a1aac95c8f9f252e020c71089d88107141c317921b06263e7c0418427256e11248cf4083823e141c36284e71fb60c4c19f826905e63e7c041862f0e063f9c25e83d91a4e080434392151a9d4a5e13480ef252e0ac295cc62f0a0e0cfc381870504d20c4c95552b78c5e141c19f87030d561ab4215842708820e8a95ac4fb065a4882959d2b115df4acc577825515d94ace12b825916054ac627b832324414abe25e842aa55b071409b52ab8526198c4f64dbd9ca2367a4f6d1311b792766189811f1f3e139c10a8fdb052e1a1c2af49d793ae27b412c89d89ebf1c1431785cb0c96157c34483d91ebe177a954ca55147e47944fc52a789e61212952c04703dd4a8e3858a2c93af095412b89d6a543156c2a886b6a3db094c4f94e3790863f2c0fb833b1c6d43f691f90fd180d40e61e980af087e40e25b5c32506462daa0c3c7fb23da061c1fe529f873a124a93fc43f21ed380618487591f9e0fd4700808d24fd4a760ce80dd048d3fa67f486d4a53706940f652998b0e1a2a04bc039012d4a5e80082aca5234a0c948855e826304c41fc90b0a52b06747ae852e9a733f6c69c84c6a5270b0c659529182e600a4076528f82f60792946c66b04e929be08d811d14dd383618b8e0ca517139c18b80b10265491619d924485170994145528985fa1b52155c22d055520e62d7883886db0c641b6528786320bca942c5cb20890a2e180828b247d4a0e013802301d91bde37b8d1b1a4d4a061868350a4ff1784111527d8a0e157c69386370e0549ee7f587ac8cdb19b422e8274a4f30af491452778c0e47ac3705243866a0c3492152639966498c648527584e20aca144c26505113d6e2558f5aa4e7067419d8ff09cd70c94735527188be03fa937c84b0de546de8db8c9084e71b1c13982f2a4db3f2c4218e36a4d748fc7f6883a90970c24425526982ee07ba869d0d30bdd212e423884b1a131c8c684526782c605940f3525f8882497a145c1090515499613782b4a4c70af463a492386b60d7c8cd8922a4c3112c92fc5cd0cb9497633186b2a4b716942af525789d2181412f50f389d218141e990f2a4a71c14246524f90c203147ea50f984920b9c3a14fd58c664852391c3091fa9090604690f8820b09bc3a140878482021a080c101020a1c8a925c1a9048d492613782f2a48f011c2be818ca48b3f2c4218e5b05ce38da921c1f71fd6211c3b28e36a48315f41114db3889636ca91fc30109aa04240964fb389b604247d9523d8f5a48a618f834c9fd70c2426d87591f9e3faa71bc3311c6d488e0fb9222980f0ca46035223a0fa18f47f84feb87ea3fac36a52098eb204b28b6c04b22d93f563ac8fcf1faa0a147e851f58af21a2a3adc33506a10a2e3ad828a8daf136c18486d707e947ae1128221008e46028efc027003602ea7a4cf4923be074c0e88eeca3bf073c7a451d9808e0a3a8e2cc9119da46de34d8ce4a36b1a148d09190a20b44143d546439466190a8d8c6d9245e09b448751a584d23cc28d0c1150529467e00f80150179467600e9166a33700a400e80b88e7b0cac39e8756a32b13f41988138a3230c5434284e50dcd463e198873c90c30cc4430518d888217141cc83cca317138c20084bd08f94626319921a9a9f0c4c6a7847ca30f15f42bc8294a30b1854062824a8aab47d4125454d8aaa153435b51838b621ada735ce6b0de545d60b38165049145c61898f311f3d45a68f9833109fa45c28b3c28f2262062a8b2c1a1049543ee36490faa2bb455c85d42a7865613f43ba82a70271351e3638d46a2af011c14a45dd849a091c2d681b4810f021c2ee472b9a56142c362872a9fdf198c7f78688a2a30c4c7445141852644c48318688a273058c0b48290a267109c21283d9236925de4bb8979005d3cc68988f31051d396e4218e5aa2630a3c2c38292a253141c31783d3087a0942891c6930925447e2848425084204f40444c5984d231625c4c90f052a09b45c450ed87a643b288bc76b05a5444e104878ea21f0454147510989d21814373510590861dd287cc5e1087a45d287ac5a7202d43ce79a83f9009242ea878d0b3002a42ea7e9cfd31fa143ae27183f89d6b16c435946d78ec21b5a19cc33921d50226261808907b23ad2876c58507f143ae3858e08a1d305d414a50e58c0e28d2819c5a12065438e7ef834ca1c342cc00a90a6a1ab171432b50d3902a2022866c39d210d42fe2848fdaa14b0b9c1468220a1430c440994fa98e1a181c7d48350a1370cd438683508dff141c38086ff0c6a349a848c3110d0618343704f6983b6077c0e28f68a11b0c247ea508b8732) (ReplayFast.packedGroup 6 0x141c37c866920f241f2230c50d09de058c95f91790032118413690630cd23854381519f9b62467a95fc311044a0b840fd88390e050396385808301ca4af60eb903e880b1014244839f0eee01ba95bd13b225d4a8e0c089de82530c447568175146a4382072c0e5080e14340418705087a13bc220870b0c5e141c3628159025234ac95184c6a54b056407589dea547122c252529785f60be417e8a9c8da317ac368524182261d8a072c0e50a1a020c38581d702b144ee35687f88ec713dc3b181389ebf273404a89a69b8f1b14134913a9b37350c80349e3885e278a072c70b0106039481f46f79ebe272226ec62f0a0e1ab419f83a30d561c0a072c62f0a0e03941e984210e0a34ac2d784dd072e1a8c37b91630c12357434484030b9d35760c18579088d1bde04183450a0e18bc07283d3084234ac26e80eb0d5a366c35183970b5e038447e86f7251e02e4503865724ce48e2503c64b0b9644ac1fe46f781d64af226ec62f0a0e03941e984211a5616bc1a2812100ce23f436283a30c02137418886091fce356437b86b71aba09b43318215052d137631780e50a0e0f4c21080671a5616bc1d180eb068a23f404187050e1613746cd8a070c9636ae0f689de940f281c32b44dd8c0234ac2d786a509b918063008daa89bb09a4344915d1ab248e40b284dc9ab3195c1fe85cd220d0396385808301ca40fa6a7c0670b5e01bc71083a28c3b157c8ba92908867024413c40e58a1a020c38284ef0a0e18bc47e86c502420d146958dc706223f9c07286a90d4638848ee8fbd0cae157c2be8579086503961a286c50242371c1888fe71a9e141c30e80e701c218bc695850d01061c1427788fd0a9a350c6ac8421097a0d14362812106223f9c69580e50cae1d4c6f89177805e453613580fe81cb350c81986b701ca173a6e3cd4f0a0e1874075862f1a56039c07081210a1a020c38284ef11fa1b146e386a90d4638847de8e95230e195c3a9858305293a562af868902c60a52710c49104f1371e1a28d9b1a5615346a186130cae40cc2e786b70aba09b4334928f2299353e3178d2b068a048430e850711fa1b146a783111fce38841cb86a90d463ef46e34e21868a1b1409083111fce18bc69587050a0e23f46a18311255609ac8658df12029356620a88389a9f127430e80eb0c5e34ac2a687051a86184c32b870b140f17344ef461d8e16020c30e903e93cb019483c49bfa562353a30ec62f0a0e0cfc38186ab0d4a09a447e80830242187405f90a723be0c44710818123ba349c95b82968c3b04843178507067e1c0c35586a504d223f4362861d062238847f391dd1a4e490432b461d81d64a5a238c25513f10e46503825513ed020e0a685070c5e3a5408f86c50722139c7ed83131f3e020c0a087050e16187421686511ab24a2c8e98471097a101424c873100d62c2428b87f11f9e1fbc7e591ff0e060b7c4878671137e28b44f28257141e38162678f3693cb277460389e48e6302841898e0505be0a3c07f87309c0b0284189811f1fce4afc10a8ffa88e30c4c08f85070d8a139c2638e0508e2243a6acc08307223a54189870b0c3a19443178f9f22ee356495280849ab318bc04183911d2a141c273811f0856356494bd2a3244327e412a8a0ca2ef45c416f82e7049a277a702c2e705be141c36291771aba10aa30ec5070c5e486c1898f9f084e10941ed9221017a474c7ec92971c0a05d430e52978a0e18bc1898f9f023e126494b86570436086610c828f05be3572910c3131f3e047c8ec849905be0b9c6ae4e95823e141c362839109ce3f6c1898f9f01060504382870b0c5e03bc74a84c72582116421e92c7251648841a192c4a58f42c423891569d2b0c4c7cf80ef023e141c36284e71fb60f4c74a928b24420d0c6fb92c59fce119a910c0c5216601948e692209d2b0f4c8588dcb093247641a18fe305ce09b474a86b6a4434884961c4cf099a2902960c5070842141c20a8d5904a135763818d471ab90e460a68390a57f0c4c08f8d6f9fce280e6b782f287230c4c3828a03072205d414a828f08f6180c8654391872218bc50191d30e1628b4506825713cd4a5e2d283c30b9e433c2be8294940718bc1c883130e0a280c8f6c3431fc64a5c1264a03a57e1944283862f0722020c95e831303de07b40bd8fd9085612bc042813293bf275c50191ed13bd4afe283862f0722486c1898705084e12bc1ed8133257202f295ec9d725454aee16f8702a57347648ab90cb0afe4ade2bc8656a09b153c2a186889387058c0b4904c87230e4470689c2a44712bc21049c38722020c08f87050d8a270c1a192231fae28ec0ba92b3a1960a524e1c14d13854a5e17392aa93871c146658391018a020c0a083130e16270c327903100ca4734910c9bf1cdf4a5c6d849c3a4420c740a0870b0e0a332c1c880c50c5e141c6d88e6f218201944e14e6f818a1c146659221063a36c41c882e102821c2c20a8e6f1fba26fa910c70519960e4491081410e16020c31785070e060e548e680c5137e4a5e958832d0652309a910c7050722332c0a0862f0a0e1c0c04183950e1603146d889c3a39a26fe4e189c904ae26fa826c55d0a9641328cfd2b311672bcc58d8253160d0e460a688b306860c74041814106261c143858391199603146d88f5f143a4a5c58d4f5f938209544e14db789ee))) (q (q (ReplayFast.packedGroup 6 0x216c8f2888689bb13740eb80e501061c2c317850d02b2141c47e81211a5603ac07084991ca2242c6cf928f053242247b387f90b621a1c7de8d4e9217058c4855089898a40a623c82989f0b3d8c14a4f7d934e21bc4e64d938bc2195a5a2c42f147d13160bd804c8433217412a8858842f476406041d783ae085c0728705094211243178507084a109c25e84af168a195c95b83d9098a486c24c8d9301ee3d5408a847d0d0e184c1888218968b169488390cf08f9236e45692b111b5115e5a28b0710de299210bc1d701aa035c283862f089223f407286c509ba3e1432b85e10062085c1e984e30312108426383a31efa11642a980a9815200ba10bc0830e0a2b540eb84490c5e3e1432b85e10062137406e83e901aa035c06d80c50a0e23f4072870b01de12646c98aef0622422481486c502c6085c22b86f90b69422628386c5082a0e8c23b85af25760a4a7c2c4dd0c5e075c22480dd01b6141c07280830e0a1c2c3258f8507a643ac88384209f0b2b5406280ef230e05c438182d505c20c74112919e9a9f1b14134833f0e061a94693839b1a9d3df6271818921ee09e41d1838108b244720bfc54302fd37b63ac8e2a88af058c22b867f23b9115e2f080310d8a058c10b91dd05be1be422b41d781061c2c28681d702b13566111822121520b9c8ec4a0b9402301c5054d418d0e0a4256ac4cf09a2133456a48d58cfe115a1f4c0651bd903b630984e31071005e00b801501d9075e0eb862f1a560fa439d83450242039438585070d8a101c23b80e70fce126483c82952542235223bc4771f0923560b192a31b790fa60eb862f0a0e1c1407284dd1a8210841e98fbd11aa039c0758ded11fa34ac1a281210d8a39441f48f631ab20c447f390151d2b01248144e8585ce0a3a6acd2110fa3160432b43e99ca210841e984af097a0f3c7de88fd08fa19c4343867f093241e435b8553202a48440c08f49009a023432b85e113c2278c28b87f10fa23f3c8378bc7099a0fa26a0c62f01ce017c6954c338daa27a246ac0e70a0e34ac1a290330b9e1a1c2bd9041084212f4257847c89bb1284072439b86223502072c0e50a0e18bc1cd921b01ae0f4c8f184490842235455080ef09ba4a3c50381ec89bb0394283862f0736486c07780d708920f4c21088d509ba478c382808308c2036c062870b15b618245774adb9d0a195a46ac62f01ca1124283839b07a610841cc87050106118490d80d501ae478c47e870b01de18046ac864b0bea23540f781ed24ce05ec7ec802f0abe09a493848d58c5e1124283921b07a610840778d590c12036c06291e311aa364c5774461899e13442658ada87370394041870508c20e6c619862f0a0e112421383db084a03dc334806915420d0c8d682d923d938be7178f7c9c573284600886f1589364e19f9078986711841cd862f01ca11242128507084e0f6c1ec84c511fa020c38280f71866195c08a8e950622364c71587029b27180c38286f90b5e364a74ac62f0cae184c060857f22ad30ce32585a50b9e15f42bc8e948ea72b342178ad2873718bc28380e50892118421383d90e0a0e6c2e6865716122fcc309439b8c5e141c1cd870305aa0b7c072844908c2109407b83c3221e195a1cdc6f901ca18bc2248461084a0e6c283842707b60f6426288fd0e0a1b141e186570ea6359414a4aa189ba3f62334d28f239a0302230c66901ca1434041870509de141c31784490d8a118438182e3094a385440ecde30841118633480e508c2035c06e85070c5e112447e850d0df21294356848f0d521a8c40e8fbd03da07942e59088921705940f2466981ca118406b80dd0c5e141c485833f0cd21c0a485c5cd03de07b47dc918d202d19a60728461089218bc2e686570bc200c406a80d70a0e23f438286c50df219a47de8d6503dd19a607284490c5e11842e686570ea603742f0803101b6031428680830e0a13bc665870b0d8a19a4134890b18664b0427b92b11b62144c19687f117c22a84962c75910dd4b065a692bf962609545924e2194be095452e4c339c424ac46d8832d186538865858b1f04aa2d126f6c5071bda1f9c19f87029c2b10545014d6582c6160c10b86129a9f006c0604a0389121292334c2790b5e38846b2446181ca112431784610cae19a483e80d501ae141c47e80830e0a14340778d4f08423ef425e8a030c260c4425289c309261a8c35491dc9407152c2c1804d22ed085e18882170302280a6c9c3110d8a1c0c7f3900723ba351c10b8d929a9f143431786570bc200c427785070d8a10546a78e14a0fb16041c1466981ca1184041850d0cd134f62c08d3c8cd31124317865701ba1c1427785070cd23ef41e68fb90b02184c14a8311241d19a631786570bc200c438285070d8a10543bd82790cd2385638182df05aa4502230c70508c2385274ad157088e030270ac507230e173c2a790330d123862230c64b01ca1c1431784490e1617142e484611c2927665a689d915f938562838421097a3ef406e80d70366035406d80c5199623f4077907d0446385474a507d8366332c0b1855f04da03fc01781811c2b3854577ce6f11672bbc4594e15867e1a9493a4461872e105407280dd01ae17140d985c90c96036c062850d01061c142778ccb0a0e18bc22488fd0e161b14077806f04f2118411186690e060c748cf46698c5e) (ReplayFast.packedGroup 6 0x272470ac3311b611fae3f5870d0a1a38549524de39bc6173c2d286009c2b0c540a084ed02663cc48d290b11b960b7c17391570492358436c85a70cad354e10680988fd7143402f871106160d3c0a387eb0cae05fc514829305ce09a46a98d61002e47c47a489e6903b129470a850110391fae286805f0e2202240a784ef06161fac17482eb1bc53b960e781d11dd5378e2528e150a02461c21081711bc5278e4f189e098e3117c4f643839ec60e0c611c58505292dde18a84e921e644243029226968b09a483c82b503c6401c1484acfa57242ea514c57f18e2184a3f5c6d10b9e0a4c2a786888da315e42be829087230e4451445f5968a28da26ec64b07f208fe2bd912a811302242e68b09047d115626784cb1951106e34d8cae847f02242e684410cae1784018805f047e0f341ad841b0e1a07b40f7806502f63ee41e98421205612e427885092002053c230830b018a0d3c2898d6f0fde038c7e58e8510c2274220dc4410112173411f83cd0cae017c28687110122137220ac9fd14220954518423f8112173422086570bc200c4286835d082a106c1cc86d106161c3448581ed08aa17d491c87eb1a8e08fc69947eb86660cd47ec4455872e0c2c22a814f09dd1b46286805f088202242e68657082a106c1cb85e100621c4418a86dd0db2308a1bec4d1099a132c567409182f607ba044c09108820224368837d079a195c8b1913686fb1fac38686d101121104048805f0c962ddc300814706fa118418880c5214e08948be82e7093a3a564dc8e8509ea144c3f787f11f961dc443089d29d0b293c4ea92b514212dde0a787ea96032e544a38b00963313d42998789065e0cac58c47eb8da20c4404484410122180402f850d0e22181c373868316ee0f341c583d31eea1fac2104b778a1a017c38883110c0e110430086e70cfa1a0c35c85c51a562ddc7428e95010244f405d4e95862208948be82e105da07ec1cd90bf25213a16188835b07160f4c21084bb07360b841108163210d2dde18886010dce34ac8508f75018a05045bb4d2b862242925bbc11f0622370c1478d7505e6058c18e922d16ee1334265897496ef36c446347d186223d3c15b806520611b4604484410122017c28686d11a560f343e88b769a570224368844100be14342e48b7696ff09a48b34b7796ee0c2c386818a96ef1c440ac83150a12038407391670e5723f471f46d181121104048805f0a1a1b441e68441029e1c4426e86568da3192c044844101220c4c300813321620df61e983c907f10226048844101120c440c0837d1d2a0f321bec08903020c4432580ed9d0a0882044c50d00be02442208089079a0df402580ec8c7727549588a3081db18ec185870d01d918ee38882950db2195a044c4410122143402f864b0b8a172404486011d4a2bb4388830b0e56118400e801b0abe09b407580c505260a3c95c86710c7626e419b84f50a261fbc3f88fcb0eb221847b3433793aa29644fe8a4309ee1b42044c01b003a180400b81210a1210847de855f04da2bb4388830b066e0222576c01b003a238e18a88d9a45a1b9a395c01b003a1104300811f062604cc0588049231a0f3432585c90e563aa495c472b8036007400b8509223e3ef46b646018956488a23bcb7717062dfc7338aec83af13d4299413191ea238c4568e6711b10246098839708361054220850d08ee34ac185870d01221cac325845509de3764300818b8316075a395c0910e1a0e5c033841b082a0d742208657220e1caa048c7fd01211cae185834f028e115425884ef07fa020485d90b31c7e3f5a22ac455228111de09883970732019c20d841506ba11042868d2b06161c3495c806f08ee195c39589ed00ce01bc185834f028e351c00b823f1ad3279c6a7cf691a9e071c0ee8ee09a9f3da477281c31dd911de32584769a570e5c20d84150882017c2868711062a0f0c32b85e10dba1b640188c2388aa0a4a550c4e907f111561358454908b151c422472b803600641368455247213ba26ec5ff0c0a0e2a23bc01925722b6c277914108ab0bac136901882630e5c1cc841b082a110402f850d06260d740a781310cae1154388846f89da181c30290b1026511560a7801b0e220c4c91784ed0db209b46b4413186260d74325910701ca0064098443389d60fe20ebd2b322cd04c6189871101ca13b4373802b026648b4611813081db483c14a40e5823e1c4404184ed24161b9a041c11f0e221ae427684c680bf020c07281d700be03b431785070892109c1ed83d9084a363c90d80f7094210cc334890b0a0e18bc6c780690ff22a8422a914d06863952076c08300be1c2c95e405f81ca075c02f84a10a0e18bc22488fd01aa035c06e8499121603b42108fbd097a45dc219c90b02f60a640f786870cfe4112076caa11f7e07b202fc1d701ca020c382862f0a0e13741e9843d0842019c23b80ed0866017c7f144338c5e10f428383d30842019c27186c504a22a8487b846f086503b6283862f087a23f41e984210b9a41643008dd90cae44a42f085f506863f8c8ba803101d911de317843d0a0e0f4c210806709c61b140908d2b0e5611dc82090591bb2457226ec1d701ca020c382870b09ba10b43278651080e353a7b3cf7d1381353e81f85070d8a048407580e101ce11dc0f784031ca2058c0bd802f10da145c3f88fcf0722)) (q (ReplayFast.packedGroup 6 0x458c87582210b4e0dd426e45f7811203ac28683a10722017c388825101d20cd43eb81f7062203146e185e10c9617dc5848781052a087c338808d13a213dc3f547818bc200c40fb824901c603a424c84a10ff21d0c3c085511ac91f5e8ba81f7049228ec188811f027a4a2c6a387d70c96086c5848ffb051e154456d47d78cae08842d382c5210e0d743a1425187421434044839100be1c44128864b1612178430480eb018a0d3c3eb84a113c6353c0328eea93c72b544f18b010a2e1fbc3f88fcb1f9e26fc4308c3306122bfa3ebc50d01120e841c8805f0e220d3c128864b161218242f080eb250604f46be90b30ce219fc012806700ca27948ee8d4f0b6a1ad424b89e30a2e1fc47e7906f17b109461d080890722017c18880eb2062019c30087d707a63dd412f82510a02031466547d78a1a0e4402f8711062203140a790e115aa089417384991d291d0e25c84c308410e86075808900be0e8421e84410c9e4644062850d0e22053c521461d899e13345e3446f818a1f5c09e8a42874303ac04480c500be143430e86570bc211bc07480e31b7a0564185870d069e128424c8a4307a6138c3a18dcb05ce09ac12487f9084212d41d081ef051a40d423e43a187a6108427884b509c645d46b0855107420e0487b847d011a19c43f5cd750a261fac4e887ef0dae49b452c4dcb89c60a4c23c90f723b242ea3a1c2690e860a3c79887fb07f536f632b813d168a1a1430287d688df143402f80890c3a03ac062846f02b21c3424c8ccb999635d626784d11375332e4e88e151d0911be00b8657062611bc5a2c14f0e211876286805f0112192c8c887110c3a0f4c271825f21d60e040a790ba949b133c4e6c9d3149a28947338a588c3b143402f80890c964644388834f061603ac06289cd1d4a18745219175027a461c3eb90b10cfe00748ec855f05ce3ffa30ec5c50b92340456d82930cfe467430e4adb85ce09a46b049cd80be0224325919101d603146e5813d139a1734521cad51485273604480eb0a1a372c09e91870c96464456a801700be1c4418580c522f2459c173826d1aea4a442e289e7139a3b9404c47d18612300a09ec3131f3d03ae044805f0a1a2d1409e80e701d6022456d850911fa1f447758d6898b3058c0b3821e968b193c4e147d192161f440f74adb8112017c286864b138746444d9c1470e21235605d81811f5e47623e8c17b1b791e7e26884cd13651cae13688d4881f048462c4407860a1e7a1c8c607232104a683b81db03be38c2044c39101121f44094843d0c12458c3868311069e101c6ae840f03ee3fc411085a709bb05d42e7440f887a458c30483d3002e40c426e80670c01101e21e916307a60c4428480eb01c2039c47e8421080e05d42e581e5168a3f62203d1630b4a18241888adb0b9e4ae471f902682531f44386839106221434803814f09de04a4207864f080e370c870822502e30b9c176914082531f440a7808907220c44386834f0a1a04a407480e303ee3df410f806f0302351c25289ed0a021caa094d0070fa2053c870850d0e1a13bc1c8831113860d3c6658089018a017c25285010252195c2f08603006205c4033806513ca10848e684bd09261a4c58ccb191a9e2c020b8c50111fa0c4482f90c11a8e4332094c3110c963574094822502e20bb4177881c939b27342178a36a00f051c3e84f7da57202ea3e8c3910622022402f850d0e22181c3e883d3087a13a48848aa107fe1a0c75bc04922553ab627a85149b870c4407181f722fa088402380ba8fa30e44286805f0e22181c35c831101123ab40ac811f09da1b9c0998d2b0162129428089b11b860a3c7ed8d7505e6058c233922d068e1abc3e84ead8722143402f87110c0e1ae418880890242142407080e7028204f42528eb70cae103480089f5017642a42a485511efa3ab48b79078a0030c440c08df11a560a3a7bec3610ab615447b4c6b309253ade25289b10622048409e8fe70a12181c3288d5d11fa378c75b90149e230bec0974eb79d6e3a22754c16704412dde26684cb19392b3e2c18612940f10241fe47d7a2ae42c231dc1ed0cae05fc80b43918112017c286863b07221f5c388830b028e1f5c21e834f029e2b3c7548a0716ee195c2f080309d5305ec7448299009a16148654b77921610f4503865703da472480091611a8e0d745bb49f582b2048409e8fe7202a12944d8c45d22990e467b4870d0a1a18ec754815901d60df4044805f1362145c3f8875913ea0e4443789f893eb26bc4d48255135526c64d889f5082a13d428987f10eb221bc1c849f593ee10bc4fa49b1936610bc4d84ea9862a050427681332162372c788801d00360a6436c8ea89ed3143402f8711028e0224062814f1ddb332c521c7eb139a28e44e08e1513f928e643787590ec21fc4420851723ca10bc51c49cd939a385452147eb937a38544d3463b8a1a017c044863b0fae1c4421e830b029e2b3c3f585e10062192c0a3834f1386279c21e83d31a9e129480085011a8e23f42108b778b6648e23f5c43d07a60ffc56d86008faf10f45bb463b8fd610b4062805f0a1a1f5c386863b25493bae8fb87e7232d18ee0a0863b147b13342658a3c8faf03142868711028e053c66585170fde1fc47e587590fad26fe545886114b51f5e7b38db110c20b2452189fd0fae26f231dc63b137e) (q (ReplayFast.packedGroup 6 0x363c4d98337243a465c7ec4337a55616c41bb41b1893212843fc842520ea1064216843d11b2145c14684130fe101ae0688089010e017c51c842d087a110432785170fde1fc47e5806b06161c341a7814f080a12640d883371ad111be5c78b951cce2e1a19bc9df1ec6145c3f887f920ea106423e8d2b08dd06c66b487f920ea106446c86710d0e19fc0d885b1232e0cdc12682e7082726e420989f8866f06bc00a916704c627444dc89f91416047419b830503e60cbc360878e83631ac48cb81b503623a940b9440580d60d3c386830b147211042868089010e017c2528d690a02101420c8493255616c41348d1e880b0e74580406b947210b428b87ef1086193c220843d0a1a0344044808700be056438886b90626464427684a502661e0428084050d0619f46c784190926275c20780b10fd61cc42d8806a93af1a4c286815909da1e0434180ed05be0b9c1bb824d0b62353c4eb877513d5275e4eb8af2947314340688089010e017c2128f5b0cae2904185870d069e053c5a2804d09321fe46b4404d947217840188fe7084a0d747ad84a5140626c41cf83d907b60f4c4e18f7d1aca41f40264b45810e143402f80d11eb6022432b8a4106160d3c3868425073212846b48b018ef644bc56d8a43a5560ad2520c1590e220c4c09986d92341169648585ce8113021c82783c30b4a0d7432890511eb6192c068805f0a1a461c1bb85cf01fe242c044830b0e1a053c149828f1d1205d44e184a51f7e11e433f913d02e62b541ec842709e2144c3f88fcf2551270e1ae8acb073e4262044c651209e0f0c7ad864b02b2270c3888313026602248c885010949270e18886510c96413c7ad8a39081e0d742d287111386238c1768eb2947312e42618426938719443228f5b0b4a192c1ae89c31bca238a4fac31113c7058c0b4828e883312d4957441394721dc452040e58832104c07249b3833e395226ec5b30abd11be52a8771137103b618980ec86ef05a41bb43f787ee34f21bbc2e704da420a068c4dd01a21904312862b0c921914284808700be1434584846f1e76051c1bb446f8622190420786250c560d74223922d1365111e188840f088e0a4c0c1846e8fd7157c0fd908689bb021c068805f0a1a1fac284921b09ba10ac21283db0c9e26cc1888391094a050481e88d522d513760a385092436048435c87110722181c4e184a50cae101436d84dc93bf0c446ac49c38c0e0c4432885a5084e103c25783d902e11fae04385092436034402f850d0882422c21384af09860f641ed81470622142409087110c0e05c45768c59028202ea068c05f0a1a03443f58641138526fe25e84af11b11fae0a380870a12486c3f580d100be143438891910d0a13943278427097a23667c2847c8fd70344043805f0a1a051c3f5485782c60a3a3f5c4410a121c448c8868509ca19042138425097a0ef423e40d1810e017c28680d1028e1c4436c84dc8faf0c140964781862a1b9a38bd1ab109118768df87ee8bef13d48ed44dd9c324512237c26d16e503460a3846f01a219440f6890b0c9211042848121010e017c28687110d721cec26e842b094a12bc1ec81710b62487226ed1111fb111be0a3873b13bd03b6798813281a3021c02f850d01da242c23786450c5618940f681470a12048438886b902e23cec03480d088df03b448585090242021c02f850d084e109432b84af09860f642d289b302e30c540b840ed828e03b21bbc50d0e220c5435c81211fb61b9c341867d1d3a423c6a788e881db03b431989de81cb1c4418a808300560392076c509010e109c2128657095e130c1ec81470b4a1424090805f0a1a1c4418a80ec86eb0c54312862b07a613a48848aa121da2bb489541719d3a1b9a076c6e71d3a059c75c89de8113486c3288427084a0f641ed85a515da02f2043c0890c8218cc3158625010e0c44076817106ee111c0c1929104da0a4a0b8c1470a1a017c044864101da464438840ed8112017c32086450c9218cc3158625010e11bc3868b0920ba353c0a784610622103c20f841d082e03141a7814702e20dd407683110306102494883f907fa12cc26e437586ea09b4580829309ea19c428987ef0fe23f2c90f8fcf137e3f4457f4171862214341bf84ef02e1137610a8d4688df143402f80890c82105c3158625083e021c188840f01061ae43888645161241746a7841d0c9205640908e9d221237c41d0885713e9103e0b18ea886ff0c441108dd50449020e041871084a313b4373408784a20224312862b0c661924320805f2322021c20b850d0e220c2c1a7814706ee1284237871721d60dfc20743778d0e19fc94842518112021c312862b083a18cc32486450c82017c128830b0e1a0d3c1bb814f21e2137438b83fd1a8e4a442c48c2289bb005c06283a11dd9103e6a3929087430f347dc8c2307150dde0a3825086eb0f341ad83770abd0946044841f0c4a18ac20b86330c82017c2868711062a094494181590107020c276836111b10946286805f0e220c5435c8089010e18cc322840f22be36aa075c3250a45022604483a104a210f432780eb1b860e4402f850d168903ae1d082510ca22c24327843d085a02241c8831101d6017c81880651a9e187406285170fde3f2c580886115f9094604483a107220c4402f850d0e2209440fb8a3b066a09242fb83d30c12) (ReplayFast.packedGroup 6 0x16b40f4479d874e0f842b6909700020dba08cc285023101062c980408f031c8482992288dbb1ea479446d9841a0744494466985d20b8c15841bda02207240de8ede832f08dc0e18599032e1f148a4464380aa0714038461d8b3e4252300c3e7007e205c43a45f984da190a29ec30f0e1a1b92299c3430df912d62e3865688ef13444dc44758bf24662237c60b0d021b9a223c3010259107e19781d683b30764401424385f6090a1d0c4cf15a10bb617680310bc20b6c1124375a2ea11d21a7c4fd243d0d1e1d387ba86570cac61340d185f60342139c12304e50cde19788b6836f0c843ce41b389ea18742894185864a0c8418f8c3081cb0c1c3694087860a04ba041c0870c4a18ac3228641009a112402f850d0366035c06a8417083e039493381ed161207bc8af817b04d20554041413185aa0ad2041c7110d720c540418131066e0302098c31500de3a7414940e58366021c82e841f009a035406b80db0c4a18ac31986450c82017c286813102aa1c448c880e5015e14f2072cd4f0a1a1ae407287108263021c0d9905d0c8a353c20f8417009a035406b80db0c4a18ac31986410892017c28681550e221ae418a919101ca2a84274910906ea0d6c576849d245a2dfc09840e581de0c54062814d00de0df446d8e9d052a0394149801d030a35b20d9c087009a11240a6815501ee189431586330c8a190402f850d0e2206cc93381ed161207bc0bd81b701820f4c19bcaa109d20d6c47141b7862a007c0149017245a472a0d9c50d009a021c224815500be1c4418a80f70c4a18ac32081b307a62a8488480af06b63cc40b4922c8367021c02684490c8a18cc31586250a1a055402f87110366353c3209191062a05140a6861506fa0cdc28081b7081e0d3c1af8908836f22cc27b85130fde1fc4421875923e62f24545886f170506ce18a8165238606cc1348025036d0cde026808708920534320850d02aa017c388919106fa0c540a280f70c4a18ac31986450c2a129419b8d4f068e103c05383a106ba0d3e9168446868f02e428987ef10863cc413488b308ee11bc8f9825517650cde0d9877b002a0e82121c3050fa105c607783fc81cb031414982df04d238fc7758e6f1a9e22ba068d0e3025d02f612b8a86810f143402f80d10e220c5435c804d0892039405e808704d244c4147829302c63ee436c867d0cae05c42809213093a26c447e913301aa03bc017806f1d12378a0b8c4a521fe46342e683c3056e465c8278065048606ca05ec3d30c0a2a84274825f0cae02f42bd8eb6810f03940268145029a143402f80d10e220c5435c844906fa05c42809213093a26c447e8337068e021c32b85e10dba1b642ff803122720a4c1369133018a035440e802f0d260e5414c8b18810f12741c1850111fa26c4909814d230e021c06a80ef00de3f9c6f184c5005d021e24e842501ee021c5658fd90b9e0f6c33443378892140447e80dd049615540d091e3084a05941ec89c3245a0a620b8c37d0a1a017c3888315009a112425286b502e20d3c32591870786171419b840f209e180406287811cde19f446387ea869f0c5432b86d922720a4c14a826d1f7246341e6835d245d0cde2e683c3209e031457741718892037412585550342109482881651a020d7436c833681cb01340a2814d0a1a017c0688711089246443a4868509420e44272864b0c0a05a416f82e704d209b44df88d9235a0d8425a9051245e108406285b31a9e07b457784d1099a29fa068c155009902f61e9865707920f0c30083f8817313d427b84f316cd021e212908b073a1292035c4b908450136026805f0a1a01ac04383130c4a18ac32486410e2213b43c0813315da1a0c33e81730172028c9188e3f10ae238a05cc62b0c821c4431284ed15da0c4c09986b9023e192432280b90a0205c401389f5017902e638884ed15da464425280e50741021e0a7806b809a18ac31986490c8a1904043805f0a1a01ac05c80d10a021a44388839f1366405c6a781ed13cd0346068850d069e056205cc3d30c4a18ac18a9191154213a41ba835b06f20ffc4718027081e02e21a7c04d0c661904068805f06161c34299834e882711e4149434f8e62104c1a789cd0236134435f830913a2144c3f787f11f961d64202877114160fd44fc8263065a444a035c0d10a1a01ac0ac473189ea13dc4ea406b809a18cc32280d10e1a1cc403589b389320c2c134879f8666290a035c06b1612470c6b447318e1a013432080d100be1cc4299c30b066614ca398cad51372273403589d1080a18ee27b90728a6709a415a91350525104e526841288333fb48f24413869e273418486d5107e1ea4289859d09ea293a202c75907ea0234188822505ce1dc21bbc77107ea0b9c7e3434f936a26f44d68e67134d0cde6c2922e80d71e7c4e8806b09ee3ff2044c32320e1021627b83310a6501ae4fc89b910de28fa026c50d0112021c02f806b24ce2c240f781ed02f6013408f8313029e1c4435c84ed02660cdc04284250cae0d742d991b0810b110404284a514061404215433789324644250864f03631fe4212404d80d6022428680d103de05ec0f68bf31612499c043815906161c341a781b1066e109432b835d0b6601a43fe804d229e0ddc7ad83bd07a648e41fd91431a8d0dde32b8b091452472c31d43378882193c25285011362)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa470146bb83360e341d285630d76392c39fce530c9e399235dc40908f21cfa154c2a317590a860cd85e5074a01cc6908d130ff63d8c15085630c123492150c1630336344c2c484dd1a1612e41ae84b10d92130c17888391a62179469083a50812118c401858b00e645b413b84791a5a198433c8825100e071c2dd419b82c61b1c364835d0336157c2c584dd05420ecc1db85671a3a342c2068cfb038e435c3ff423b9a52342c17782e50492071c1b9419b85420ecc1db83a51a3a161c2c1856706a60b94175840d0d76013c0348d031a1634946968cfb0b26102c69485d10476066c69882b106d5066e0ae8661055215043bf819a8d77150c1d1847f081610342c385830ace0d4c6928d2d19f634a42478d031a620164330800f054a343a150c5e5054234822f2c1630afa275a1b9c235170d0a861d28e3100e60b941758dc10196383c15882a1039201cc5d6436b8d8e1b142d786ba819744bc47f87f880e70bbc17282eb10ea078c1b583a500e616cc3fc880306e6179469083b501963a0a2f2c3a50ff20bbc17282eb076e0ecc0658d1c86e70e943fc82ef05ca0bac6898e4f0772392c065d013091e032a039c36b00e621d40f18d191cda0ee41db8e6906e6391a1f5c6491cfd0dae1f5807310ea0dac0f18e6d0bca06e42e1880d05721f1e6dd846980a624221f5c8750bca0fac1b581e303721f1c23481b910ea078c1b585e50b660d7401c8dc100a601c43979003103a3692234c4691b6a014c53f8f57081638e23e3ce8308d238b22f2c5e506d621d40f181b90a611cb62068d768bcb0fac039887502c6162426e83731cd10fae1b5807310ea078c0dc816307d6161c26e87331cd90fae1b5887503c6058c1f585e50e5a16cc40184dd0ac206e43e3843100ea0f8415c91a31c9d1f1e8b987d88233198408c472d8bca17841f5836b00e621d40f181b91c521cb473645ed807244fa2f2c3eb06d601cc43a81b902c617942f6858909ba39dc758912c8bdb17941f5836b037217b42c18e350e5b3ac43e845ed8bca0fac1b5807310ea06e436486c302c6137473b8e47225a00e450288071aa2400c83283dd0fda39c226ec6c90d8e0d7426e45e580e621d40f186c90d8e058c7368e9706ba16cc2f643eb86d601cc43a81e30d921b1c0b1858b10060fac2f28e6d1d2e0d742f6c5830abd17960dc887503c601cc1b5858b1006058c1f586c90d8e16342f285830abe0d7473a86411cfd17962348e3487d706e41f585319c4e393c234c5c3101a0ae448643eb8a620e3e01c83e107d50dae039887503c606e436484c30d8e12c40b18d211a320d742d988030abe344c2b085830b0e05e40be8d251a5a170c40388050712400c40c838f1a52102c68e83f907c20dac23485ed0cea31ba234c6c319aa19d42f28bec871f348469286150b1a174432b840d229233ea039c46910ea078c0398d210b22343c3968d13071e34743e487c7101a20cc692864f1a6d1f260398d0308d221d40f180731a4201843a6438f90ea078c0398d210ace11a42c881b914262814403880519ee400c836879d071e160c692438f8b221b24361874d0f3a0004692838f04362bb2396c875071a1b2426186c709720d6c2c4908f08420dce16e82eb078a0dca234c87503c601cc690838d05ba0bac1d283a91b5a344c68e837386e61022039c38d10ea078c16e82eb15a201cc1d283af0f761024741837388f20a4c1b9407390ea078c568805708d21f2439b8073006a3692234c4691006162c886446990ea078c56880571c9e00e42348073837201ca234c0570e5a41b423491191d4511a602b8a4d08fe11a23a5c74b00e52bb61ee861295a30ec42c880570372437a53fc03921a1293e02b9146949b1b1c36285b10d61290e1d4881a92d7159c1db91028fdb086c30947998ffe099c3cc437386e61fb23ccce8b1cd210746bf437380960bbc16e83728e7f158c2b28eaf1d1a0b1c73b45358b7a1e64321441180aa1044736840b081a3a6c6c1859904ce1df44b582b90e7d104683f90bd08223a6a1b9c53506e60892520d07f1d3528e640185ab1d36080c7a844118822360a514c8af1cfd282e1da8e691407194473f49df8ca234da4ebc6c90d8e0d7492d49cd8d92130c17884b90962397472389c386ba20e24dfc033006a34fa4dad0d7213926ce209840892df11e4344494f881a361a4a4ce0b1c06381c1638e12905701544154929881634a2484c3b721b100f602a835d0d921b1c36281631006157c2b0890912521aec01e8dcc92531b1c362892892131b1c362890912531aec75149098d8e1b141db8e5d0d77123c35d48db87620edc72348d9a0da1d32459c5630b7521d60f685c710e922be73283ab1a6d21d60b182eb05ca0ac40f6857d10ae1b2436388030abe07b41ae82eb05ca0ac42e68875115e22cc6988e7907563972459c94f05460aa46da48af9a16381c1d58e0290eb12e425f835d09260bac17282b10d8a25244b789730d3638f470f82a11b99215e36386c52039207636486c702c6200c2af8e4f0b0e206c74f48038d921b1c0b1835b0b12157a1ddc8031bfe0eec713480386ba1b2436381631006157c2c585ab2192411c72b48179d563d5c72948038b06161c3e885932172386a3e8c833225a3aba3e2c6411cc91eee7368e4f07563482020c05b038e08cc02045ad8b42) (ReplayFast.packedGroup 6 0x187434b869b0e2a2f742f18bc88087001c0308042839316843a14043871a39943228742800f01842098073000e143c164857d000e15b40e4804300c2066c03981630796112c23183710f7e1cdc88d8d1c88971b1c361868887971b2436384b1097e11f47468bbb08d6238422542c9800e072402180610826066c03984b1097e0b242c3847d079616442b28da71d19159689f8ff512490f2e7418e9f07c211ac5e042c9800e15b40e4804300c2066c36386c3079616442de90dd100e118c2359003227e0b221e5c00700c2104c1c6819b00e63a0c1f083cd1769001e0e4806103361b1c36180071d0e160c1e58e830b224374231846b05931a24746400783920184209819b00e6001c2df865f0cf215942b8846b176e238435d82c91d2d1aee03986c90d8e058c08a85830896355a33cc07307c62f042358eaf04b618fc74f465f8b2228140e480070b7e16440cd8da70ac916fe36386c30b0e1a22003c1c900c2104c0cd84b1097e11f42df84b909860e34210816309721b1c26186c900e6066c1c685870cbe108c82e807305ca1b141758007179e2f6c349869b05662eb232fc49711ba157c31584208c9b423c3a140078b0e066c03986c90d86193408a86130406197c0038d668cbf1b1c36290ff149a1ac470785a9148119363628e9721fe002a2dfc4630b2243722b2c0731d5e04546b142c9833601cc16481151a4a015c01c865f2205143e1f08bc4889717142af43f18b8a23b42af43cb8c963a4a1c9d07f1d550b260cd8cf71ab600e431f89011abd096e1c68742839301846d081c9082601cc5e241c980e60f841f18da9022a34fa030c0610726066c0e4825b1a6e1644896880520da1af4732425b83920f2c81141c983920e4c03083f10796066c03985290aca10b435c844b069204a42c885bd10121e2c36186c517a62f145ed8bd9099e13d43f4841f04b5072603083f1085a066c36186c5039214a46608cc51986164426784f50a1e1fbc3f888431f9e1bc437782c9065e1b542e8902d13dd07261e5902300c20e4c2b285910ce2066c2df880720061932030c3f107963a8c72786c70d8a07242a186b108fe37046908061033600e4094874a83930fc41e58ea3072638c4727867100e61b2436382dd09620bac25f8163052611f46d2818d050a11ac00e8b9b0abe34842d881c91c1d0e4e1f883cb072638c474f8ea30cf21aec70781c91a411aee36185870d8e1aea33cc39307963a7c36185870d8e0fc475186890cf23a5c94c80731c9e066c2318da5008615b41b887b90f161ed483682dd05d63a9c29486b90c920d2474d860120c2355c6c18f310406096c1158235203e383a33cc64f1d4d0e4e1c985670ac61cfa1c9c679100e2014406900320da0ae41c98e591a5a1af62c889da872741b40cd83930d7a367468980570e691b3683686c90d8e23742af85b12092380a35ec58703361b1c361868908c60dc4000874c8cf316440cd86790b7a0e4e2c3859107e2066c36386c30d7a38f47138d9900861a2423183710f6a41b43668a4d1b6a11fc03083928d9b37fc0e68d0e8d7b07840e58d0b0b0e1b1c3618d310d771a2424c8a4c8cf3066c7a38e3a8b372ef45db8675172d0fc61f883cb00e6166c7188693071a12e417282eb097e370424982b509060a945d4459b879604a21f8c679079604a40cd80730d8a0fc42208bbe87e3066c2cd90c9100a41b41f889db1a6d0fc62cd819b2192201483687f30d761bac21683550c9e14a4366819b2192201c2b380730d8e0b7435e86c30d8a0bac6788d250c020fc467b8d2d008e161c0c68cff13da118c86e46cd8b36293a35dcdcf0c92372233cce271cca0f2c727859b0336193c7298833100a41b43f98db887e3174433087bd02be058447988e511de1bb41f8464d9d9239945218dae87e31b343678bdf0a1d0f2e1e583f08803072484e43f193be0fc432680730afa191c0cd86c905de1b1c17281630ca219e446e855f0b4e09242008e228cf3194433c85a70d43071471146798afa066c36486c702c621c42af464d8c8e194476243f181e60fc2200c23517150fc625c838d0c8e412a0cdc3a50cf20fc47b1819b08021944457440188020ebc1d58e4a880334741d38d1283370e941f88f63033619e468c8a0b1c8d0fc633c819b074a0fc42048401082701cc26184b107f604541fc43f18cf201cc16e82eb07e2491c209867900e60fc408a819b098612c41fc84018ca228a21f8c073098612c41f887fb07f6193420043f185de0b741f846798cf2066c1d2807305ba0bac3dd89b322d919e60cd83a500e60b1c8b68409058e0b741758412858f236c68c83a91a250a866d68d1d076239a20cdc2a1033617941638e4f0b7717940b1858909ba383c03987fb038a28e2163c19b074a0ee435d81df06ba0e3403986c909860bc425c84b102c61a843fd858922da200c7b184090406137441c82770b1616ac1ee84630e5a0b1c76184791d7e198433c88251af10b1e401858b0b7601547b183dd00e61fec1018807100a0e243d8889722420e343cc82c7129d1cb64a48e170ba2434c45946a180e6392c3bf8e590e5a380c89787f90536102c23f848f1cae39742c685bb0cc21a82396c5930816395c2dd88050f62225c396477f86ba0e3403986c909860bc425c82e509620bac0b1858709ba20e44e682b31c4e)) (q (ReplayFast.packedGroup 6 0x34a40e3907e806700e4039819b00ae077c01e8f4100e200cc01f8115072500fe83f8d5e807b00e40398e131c2e04540ad8d48806b00e4039819b007a015c0ef80351c2604544df8fb6806b00e401a8057033600fc321403580e600d44df81151b5100fe0cd87c0807b000c40185a90336342c69880631dba343a01cc5e1085a000c40180390bca16ac32b4039800610b440181c9000610b42c4835b0d8e058c5b98656800f0154956400382c6000c01c84dd0ac2001c2f28061007a066c01f838f1c9d00fe0038061007a066c01f85ed0f7e1cdc0ef8074807f000c2f280610336077c2984039800e000c2f28061007a066c01c8563007e380c02080551aee20d420e8e56807f00f4003819b00c2000c2f280390bda400c40381df077500e67278e0f007215b41f0805d06dd001e00185e500c2066c0038e531d2e00e42b3803f1c2607342c98534807f001c0b186c70d92000c1ae803f1d5616ac2af85871d5e01847298039033601cc82e815d1b0e0144038872f2006206c6d4403f800e000c2f2803e800f066400185e506ba018401e842d0826066c03986c702c604542c1800723ba13742d580f107c6355c6af8d490ace0f1a078c1630006160c26e85e500c2066c72780f11c0601544164199800600f4216841300e60bbc17281630332394c07885830c2a13740ae82491c0608d45c64199800617941ae8061007a10b4209819b0d8e058c01c81991d2e160c00391dd09ba162c2d58e0f1d3608d41a3419980c200e4001803d0336159c83287bf20061cdc403815d0396379c0cc41cb82ba072c030415d800617941ae8061007a10b420986c702c6077c0e28e971c1e001c2d991dc8007018401e842d0826000c0cd80731c8e057473683cd03c239c408a8d5107c6077c5da41e18006391c0ae8e6d007a10b403083cd0826066c03984c309720f842f68bb5200607344038e07059227bc73a415d80c2000c7238039007a066c0ae8e710ada0f841b787b9102a0ae4101912103c239d215cc0031c8e00f40ae8e7107c2018401c819b0ada0dbc3da87b10afa01cc36486c702c645e400e855f0b46169c73c8e07080238a2030c03d085a000c03085e50e8607863228e7e82bb000c2f2864b1cfd01860018d19007a01cc0b180611a42349468981150b06066467b84dd0b1a0574685419986ba00f403986c90d8e058c08a858309ba157c2c585ab1abe385c0aec1c7140903c61ae86c90d8e058c7298e570b0616ac2af4061807a10b420980731a260f840948bc480870f941079120807f185401e842d0cad00f6001803d007e34842f28d18807f00f40218003007e39b40018a02807f179401e8043033601cc17782e5007e01842088e0e807f17940e2815d1c1d00f60788043007a000c494803e807b03c4021803d000600fe1f58e74807b03c4021803f0ac6102c1e085b7033601cc17282eb1c7207840cc80cb0562372470b8ba5054a00f20ccc5b30b5e385c4158ec281e3010c1b8858d007e158c0cd807305de0b940788d1303be16f440287b1033201847014199846a0662078c043007e066c2b1860106e216dc03981291eae201440c80f1057208ac11a877b1a910ae62c68813007d03c60cd85b702523d5c402881900860dc42c6803f0ba201cc078861b045608d43bd8d0a81e301cc0cd80431eae00e430a8371101a0ae4078844113c103c617782e501e2190c038824d00a21dec6b843718006066c72383711eae203415c87c71a310dc600181dd1c5100fe001803f1ce2193c73f405da10a190a01fc19b00e61b24363816306ba179402e8e4f1d2e04542c18d5709ba157c01f8e0f0b1616ac74d82351a420d1e0e2805523250176205807305de0b9402e806104b7071c23e41cb88d2371202ec19b02c6017440b858309ba0eea02ec8050f62058c02e8eab0b06137470b87ff081a362a02ec8050f6201740aec07300d70bbc1728061a0261dea02ec05d0c9e384c11a81991a4901767118235033234da021c0031cd217947418e2d03ba010c7468e4b0336170c403900310363682021c0031cd21794741835d1c961b2426186c705e212e425881630b0e137441c855f0b163a3c70585671c5a072c4da8d1c800f1b243618ace8007000c03080431d06001c0ef8d1c808701841c68743000601843228e92800701ac0038061033601cc0ae805d0c7e191402183e10006364482e86a11a6d010e021905d1c260714692405d80d601cc02e83e107c6143c74b81151aad01760ae806100e6096c02e81151aae0dc42258d3a80bb05740358007033601cc2878e970796000e2b6805d08620d1c3ea87d300060e24801906d1e321e74066853904a617ba287c15d00c20e3426184b90846112e003807320ba112c23ec1df1a15112e0e3800686e30e3426184b91169096e035815d000e066c039825b06e20f2e6c1905d1c1e070c71843718b22159c2dc425b80ba285a035c06b02bb0e34030874280d701ac039905d1c06001c0e28d1280d70184021c38d098601aa003c061000e010c72987c504b5010e03080070826066c03986c90d8e1b0c36281630bc2010c72785910ac616f4402837111ba2ef45da85eb16f6195c1e586cd211e39740ae8e028797066c03984b10d8612fc2c3818308fa166c72c4371808601841c683cc85934174211415da0da1ec41aa815d20b6) (ReplayFast.packedGroup 6 0x21ba208c305041e04ba031c0631349102e4b280eb1349101600182ef05ba0882200c3930a460cc442943f1a44a48fa1e5c4d10996227a1e0c35d06b60f0478383a9078f0ec477a43c186ba0d6c7c5815b1f4507361af835b0c8e18fc2194061879607341e586c500c2141c1e043c58c624852030c3c5079601840a088c680c30f1c1ae835f0a0e18bc215806107d703142168db687cf414c1a643e380be38221c3c38706da248a1e5c15d0e0a0f1c1a4850d091a0f2c0ac43bb8776223a1f0cfcb180d0f2e2248060878f141c31785d312bd0f1626784cd13050f0608f84eb1fb50eee01688ca80c30d741af850700c10e4e26884cd11390e3e18c86070dc10e2618c91ae870f1134038c4e900e10dc616a8e08815b0d7c1ad84eb089a02b41fd41cd8a0e07321b7c5490ab61a2c347834789ca0bc6386860723f10b2638687b2857313ac056813284770c6c09941e18c5e1962078c44f01e10736361811f09da3f6a0e5cfdf0259071e13483330561066e19781b2832f0c940eb418d8fe23f3c41d415d914a00b44cd407186be0d6c9064063805a22aa02dc98723ca246a021c2651f65010619a8ff0806713fc47e402d80820074012c02506ba0d7c1b080630a5a146c29283a71cf639fc263402586b614b428d85251cca39847ed401d833606e4020812706ba00b401983b500e20e9c1d98f051dfe19143258f031e0215b400e8edb008a08348338773224100762b685d106ba0ed41d983a71dfe346468a81b9004a00741628ee31dd2166402d8ed3008620443d887e31dad010e1ae801d0052010c8908ed104060e1a02dc05b032d00ce016815d006626520adc3b720f500ce1ad85170fe21d647e7818d02b500b60cd81b902ba01041ae8025003a0d6c0168f8b1f36392c72481c71dea015c1d88f950c8a192c7cc8f97132a145c3f8875907ea0234019820f1ee2348c42d41c782ba0d6c0168f9b06ba3e2c02081c701de3bd41d8904f1f29071e1ad815d005a39247258f9b06ba3e2c0cd81b90082009400e8f231dea015c1d88f950c8a192c7cc8f970066083c7b882c504462452016c04106ba0d6c01681c71f1a07261dc8ef2838f0d741ad802d1f26057426d86451de6192c7c881cb011a0fd43ac87f10392071c43d41c982ba00b41ad835d1f263bcc32586451f22072c07781c883970d6c1ae8f8f1c8a391c012801d1e420ff41f2820f000e24446918f6e839300b41ae835b209e3e4a016c04106b60ebc77d8041075a0ebc1ad8ef7008205741d784db0c8a192c016808d07ea1d643f88995038f144c27888fc805b0d6c77c802d004a007401483fd1d9e0f94439897701ee01d406e80c5117e251c493419b82ba01040cd83a50aa215241ae835b03923bd477e83a9038d07261d285510a920d740e483a70766173c77f41c9874a15442a4835d06b63bcc1d685cf1ded066e0ae8041074a15442a4835d06b6072c0cd87f10a2e0ed41d783b90b9e3e320cdc30909b60d6c3ac8fcf03920fd4427808d0bc20ff446f8873028a055445f895309ee066c3d787a90a25072e0ae830906b6239c43d814502aa230c4ac819b0f5a1d647e783f5109e17840e4808d07fa25e20e4c041074a15442a4835d06b601cc0c68f8b0762071e2e78f068337076c92a4199883221ba0aec449110501760af81610f1d0106020899500ba018e295852d0a3614947488e931fb5010602e85170082018c4b8835b0fe21d647e783f5109e02342f08438808301040ae87f1031b1d647e783f507ce213a0aec05d0a2d018e02e8517008225c43f8806301b712844ba404180ba01044ca80db07ea1d643f8851681b70d7402e835b01b63e6c046818d02ba25fa0c6c05d01b601044ca897109b6152400e8095110624540788075118e13dc28a87f11f9e3804427818d0bc210120aec3fd0c824582078c35d06b6496206dc44112e10106020835b1f36392c72480f080bb25c4251805d132901d61ae835f0a12036a02ec4db00ba01cc3f8849d00e9036e06d842280bb05743f8805c82bb1d647e7842d06b6056e1fa808d109e17841fe897e80bb128c21684db06ba26544bf851309ee13d4463805d134101d603a8512826f0c941a640f18a3e149c7ed407589ea13cc278842d06ba0d7c030899080e70c243ac8fcf1ef20fd2038c3e307c20efa031c7591f9e42342358fd080c318bc210405d8c5e3782020c5290a420102028c5e1011a0efa020c35b1cc2399428e8fda807f15bc36c403d8d0a472a019c20f026d000e039800322da0b741758033078a26ca019c033007e00f4746403f8006162436386c312dd00f6001807322da0b7417591b2806b0c247f0884e806700cc00188030b120d6c03986c909860bc425c82e509620bac0b180351a32343c2f284dd107216ac6908d0b056600e669882a3047500d60198003100616241ad819b0d921b1c01a85a70b66423c0948e6d17c639d201ac03300e6000c3fd8203100600d42dd8e6d1c52381c2d081db00aa04dc73a40358b6e04a40cd873280670e3421686c900060d6c36385890c9a066c0018803006600d401c858b00e600f42d08e971c1e04540e289bf213d00f601c8073007a384c70b811511f2352201ec0390006162403987fb03361b243638163038a41fc7558e9b07e218247b14035871a10b40e48d208067066c01a80331a16))) (q (q (ReplayFast.packedGroup 6 0xc17782dd043e3d540224173a3c61dea029c20f1a89013e32286510e8500fe69b803f009e3a9c0298361000607646fd40539d9a013c753803f1a6e000c6fd81d91cfe014c0f7912e80a7390c0018dfb1a6e075471181eb0551013e01f804f10ae3b32027ce4306ba00fc00182dd05d60d6c1488c5b054a373a01fcd37009e3a9c0b98165034e39fc26e80031bf6390c01b81d505361e6c76485851cca0edc2bf8ebb1b9e014c01f404f834e39fc02782e505d6187a0d3c00102e6059472180031bf61b2417786c705ba0bac0d38ea70b4e157c2bc857b0aee1b4476488af1d760884141820d17d5069e0018dfb03b234da0b9c2e505d60ac2027c2e505d6013c158804f1c86000c6fd8d3703aa00dc36486c7034601a40d68e7f02e6069c75383b12499069e72180031bf634dc0ea82dd05d615e42bd86d11d9222bc1418b96809f390c0018dfb1a6e075436486c7097212fc02780691cfe373c1af8ecd09260a942418ba9190e069c45783b102e615ec753435f8d8e1b1475a404f809e3b341af836186d639fa1afce231c86000c6fd8d3703aa167c1af877d06c10d7e711859f009e3b3472180031bf634dc0ea8037204a0d7c764800d0ede1ec41b0c7e31b9d0d7e36186c51fde439c42b84631cca25ac753404f9c86000c6fd8d3703aa00dc711804f0d3e01da1adc0030d8e0b7436182eb06b50d760018dfb0d8e1b0c13b828323ea3b221adc28f23e90cde2a186b083a70b941758693056641a2040c001044a0884040901a839b000419d81f704d23d3c6fb812505da476401789e5249502a617382d9051d027e000809f015101be000858307dd00b6000812b00dd00a691f8b0c803b0bdc15e878080030004463801d132a00a4441802d256213440a688a4805b00b4441415d8996144a016c0c500590006000814102b9000600081210d86139485f4001828205144268145000221dc43c8141028a05240e68995079600a419281d70e421fbc421827f0fe21d64349923f10d22d0c4314001828205244ca83cb028a00a41ae83610a0a124c34980010fde210c2fb81cd83a62652014c02912bd0006000835d06be144c28b84f1085a10820e4c4d10e42414c038419ba56203c611b81b280e30bec09b405b8666465a016c00106ba016a014c071005a00a40a786070a7a1c341c7836f061a055446a80f0815702ac10f40f1a2d60d4202dc449084900b600e899502aa053c23b8155029e051c02d842d003a26544268853005a13dc443884d10b6248c209887281b70374125405b82aa00041ad805b06ba053c8cd916080eb133c70a405b82aa0d740008425018a0d7c21085090a0e13c42ab85510a92156c9488853029e00744ca839300ea1c3402d40758002155c2a486590eb60c3c309405b9b62144c19887f1134a3f3c02d4071829e0572031c7250da901860018d52808b0bbc2254033875a072200ec0010a5600ca000c01d0002055c4ca40259e8a071476c401d8002265401284a310e1000630a800100c2018c022807110e60074436407180c60184000861500e1011600080db008a01d4319806300c213d430a871723e60cdc3794063808a03c403a80f100c2000430a8063117e0cc40d980db829a0e4a031c0630c66018430a84cd085e469c0d9406380c2000430a863301b622fc03188b681b701840008615066206cc26684cb01b503c630a8061000221cc319885f00c70cbc26681b280c30184078896900c61c340cd4063839a018407889690002261c2668045111618cc03a893311a20cb41c3863f00ea23440318153818a36c2031c35d1e76054c8fc8062870f0d741ad83cc83a7018444541cd808a01844b98001130e10bc1ae835b078219147cd81cd1f4903c60308001130e01140e98645070e0184078888a870f25cc21783c083a70184000898703a610bc445897301e318cc078893304ae23da0e9c633008a0d747d2835b1f3601844998257111623dc0788973039b0eac784419b829e018a022c06113421854000842d008a01c60a38155029e1002022c001085a018430a897f12be268400ec4cd01d5000600e83dd06ba0d7c1ad8071039a13ac21e843307f619047cd8fa51f5a10e42c88567008a026408a81b921923fdc402800111b101c60cd80710c920e1a0cdc01d00c2185403188a509a200b4291840b0662051c1dd40ad9df60ea478240458ace01140e98ff6803b0d7c1ad842d00e200741fc84330159052e0629168815b018403184c90c2a02b4016863303362262056c6150c66066c498401d8296007430485e1085a01c403086150a1e02b444588870a3a211c7e784cf0daa0c1c42d451d89ea18548f986f3065e18cc45b450f9156229c44a888f099e0c1c7f491f2829710b403a842d00e21784304801d0296050c28e8887099e143c36a451d885a01c42f08609003a052c0a18061106e210c28e891b12d2095472689328a3b185427a86f3064a0cbc319891e8a1f0bf418389068297018430a88ab114e225427a84cf060e18cc36a8899106e0cbc8df401d885a01c4286850f003a018430a89a509a206cc443832502962592287c4d1085a01c403086150a1e269446583310365143e286801c88fb03bc03743a987523c3a234c0c5089f023407b444b8006088221cc35d06b63e6c7d283a91f5910c690c921688330b1c3dd4413a44a) (ReplayFast.packedGroup 6 0x340c443bb86860eb60b281670b2d08ee276823a87534414038439b90861e8411886f28727242c456438b846e08d4796438782aa21fa1bfc4f30a29036606c824680db0c3400d816702c6009c036840e85d705940b490b485d30af4700923c85cb0c8c19288cc857f0afc1618944851723241a0892e845305940b392670c7e092210dc5f304361c0425584b7200a0b642ef421b85aa0b8480284af0bbd050e0c8904282571aa417240e3857a0a2a026c19d206d000600082ed05d60cd46fb81f706160ba48ec816f06a20a4c14781750c8a04ac1c38163039a08a4898863d2156047c25d84c1024201345ed90ab02422bf425d84c12486124c0a187f501c62eba0a1cbd101c719f404c404d9516296c53e8e6709262a0a000c2eb066a07dc1858fe71fae038c000837f01c60cd40fb830b1a8e0d4410d82950afe050c077804c828709340a1824680033f140c1804700010dfe071808d066a07dc1858d4705d63f9c6fb83510e1a1c3c51d8099215a05bc07780b1016a455c1bf8a53136e19c42f086d681c70bac7a783351fae07dc1858fdd043e06041c5825b01c617721c5c30b03ee087c19a82eb22fa160c6a38fe7013242b40328040870f019c034824685d70c2c1758003051d02ee126917501bd011613481cd0d8e000c02280f30521007e00f801501750dd63e1813883ff07fc23a4373887e3cd21b7c4f302b90d8635486a3007d0d7e268872086bb1844635435b89ea132c392883a80df07dc80782471fca01bc10f41cb85f6072c03842e58a061bea163c5e100ad0ace31b8635007d0aa60fb85751fe10986846826107e90a8e28383d90c6a109a150c6b71b8e1ac2024c04907ee0e2c2c286e6800300042fc428780020e6a142c0010fd5099e00088e284b7000471f420f800235ba106c00124f9082e0008b8883d700045b941e7800240520ecc0010dfd074e0008466838300046cf40df8002037a0d7c0011aa906b60008d96832300046934173800235320b7c00106e904ae000812a828700041f740f380020702065c00123b902660008a32812f0004917407d800248e203bc001245901d600091ce80c7000485140618002423a029c00120ad013e0008718807f00042af402f800200ba01cc30b1f99003617586c505ca013c01c803f00c2003412d85b70006079c1508dad00a60b1a01fc2b100f900e601f8061001a013c03a80630b26096c00182a1083a00e41dc8e2d01323a3c2b489b48073000c2db81e705d60b9415980391a1d01d6027800d00c200fc03a8d0b076210347034075809e0034030803f05d60b94159807700ea343c1d8840d1c5101de00680611a620ec42068e7880eb000c2db81e704b60aa2031ce0b0772342a01fc061009e00342db803f00060bbc36382e503ce091c031807500ee35c411b8e170c921edc247820e80ef1b1c11981d90c921edc247835a80eb0034027825b1725018e17782e5048e000c2db81e704b6018c1af8075172608cc0ec8d770c920ecc6bf407585de0b9412380030b6e079c12d86c30d8a35c42968b9317b22f6c5e9832f00e9018e17582e505660bbc12380030b6e079c12d82dd05222e4c5cf8bad00c637fc6e982831c35018e00182eb05ba0a4411980631ae501d611b84cf0365018e00182a31bea3b1c6c6828304662e12030c04f001a16dc00181eb001a013c12d8bba80af133c27a8062809f00342db800303de018401f8057098612e417282eb009e019421586490845014e0d3803f0a52000c16e86c30d8a0bac1af864f052200dc5d08ba316ea2e7402984f507e61fa45cc4061807e003402b85b700060bbc16e82e505d604a40f780750542106429486490c9e0d7c0d386b9049a0a4406280f3006e1b0c3628b7500c2014c0a183f3017d01d601f800d0b6e000c0f7812905de0b9436186c5177a2efc29686b91772133c27a85130fde49b40a38af480c32e845d18af100ea2e7202bc5b700060b9417581ef0195013e3f382b5035d0036006803f00061b2417786c705ba1b0c02791f50ca2192c110806b00aa015c01b800305de0b741108b9716ea01841da83af00ee08346ed91071bbd01de72991071ce101ae000890b2509015e02a80031a1e341c0d6816f1a59015600180551a1e073c6834055800607440ed8dd6809f0b7417586d100aa275c02740558aa6169201bc003006e375c6f982851b2900de41e8283050e3662006c03f000637ac71881cf05ba0bac69081ef006e015c1488e9f050600345cb876f0f62015403b8e4f08320ed40358e8280ef000c6f581a716ea0834105836080ab34840018deb1c62073c707805500ee099c7518e9b06d619241ae4057800607bc6908deb1c62073c02b81911d060dbc4f080971c1e0dac0e98ea2812f130c25c817280af000c6f58d211c62073c736837300ae0d7c72780971b49064600181ef05ca0bac0c8806b06d60aca0c8c00303de38c4897836b1c1e3a8c151819086e70d7c20c4191800607bc6f58e31039e0bbc17281910c923a6c124837286df0ed41af8e4e86d71b1c17286c505d616bc15886b286c3355c7aa8e9686bf1b1c361858512dd0d761508e831a420ebc736435b9afe0eb46bd420f9c1e381c1d68e0a83b3130c25c84b1097e08cc2ac41ad8006341c1068d2480c301847434053800606b40298dee835b08341058d5a834f)) (q (ReplayFast.packedGroup 6 0x479a1b0c43b20a9019e0338fbe857f31d466d867519d50ace27a84f716c10aa63048794850b181c04191e684cf18bc22486070cb102ae27f843b1061006e00d80aa8463006c11841438036050a106c01b0565082e00d8360839b006c0e640818036020204fc01b013d07ae00d828483cf006c13341d9803634e20e9c01b1385070600d820c837f006c10541bd803607aa0c8c01b03cd05ce00d81d882cf006c0e941658036070206fc01b01bd058e00d81908197006c1544099803605ca04bc01b019501f600d809880ef006c04b4075803601f202ac01b00ed014e00d8074809f006c029403f8036013a017c01b007d0096017801b803606fc0aa81bd02ce10ac0b2816324a2009402a8fe7057e0cec21841bd93c6059e16a838702ca10ac0b18f49037a059c3228249086106fe1c3886a837b10ac0b28163037a10ac0b28163037d006e00d842a886310ac218801b84b2006a218c42b123a094c00d440f80be1232205c2e309761c021f3d21708623eb41db8f08837f3db47a981bf1de10f063178e808777210c8e38774876705e451a43ad8cb6175c32e439380b201e438d434b84de47f217ac06905890bbe0c487f884a30c6c12842dd8af215dc36f412981f60a9408b40f394e620ec53540ab824601d4176406f864a13d49374045a2da0ff201bc4050d920cec80781f7048e1b1c030857702520b7419d86c700de0234202900f03ee091c07985e1000602ac91b804505de14bc01b8ba1077e29ea177c33b03ee091c0d486c306320bbc03a812324910bbe18c86c3067607dc176903b00dd01161888044839f073c0a689e682b70ecc0ad42eb86764a72162c0030589086e382821a807b0c5401e42e989d211ba0d6c2e103590b962fe8d1a85531b0c74c428b86263cc2142c1eb05090a1e16f8ada850715dc6ae420d867e0832140c3191f51076619f81d8835b0bbc0d64231887e06248a5812502460e7c04f802f070241aa116c3d3087e2b2a114c5012311087618d82198e0a1b920e7c4d1150d05a69228a7881b3133c06c89e88297125c1e040d9899e13440a68a8880db0f9c289402b815e33ca00dc4b10056006a013c38b1e6608cc7bb401b804e12c40b3816300da103c1118fc505ea0c6418b895b127602344508219125a0c8412b887f015e006c06c811b011a05940b186bf07ea1d5c3b088411fa209f414187a1045a08bc0778f2680db009c258895b00da0b540b38163043e02342f0860710fe059c0b180ab11420efc497825701b102de361928680db1784303806d125a181c0b181670156095c05b80d9921623c205bc32111420bec08d85e102ca058c35f884f006a20dc41f872713ea423449d827b05021e8411682311e9a19047a5406d8062154c2a5816502ce15740b4816300da0bcc14383171276228444282290562219a036c00d10ba095c42a85cd24cd009e258802700da21ac06c88bb02ca059c0b1814b016e087a0a5c16302ce02ac44d814b0bc2023410e83bf21ca258a0a5c0d91176059420780b785aa3f241dd896680db12c4015c155029e01b2013c4b102ca058c0a580b701b2009c24a83bb05ca242c47888ad086623d4225884b07f1009e0b181670156102a011c34305e5006e00d80230056009c06881bb09a225da05bc0b7039d08a617d82e8839f05940b181cf0c1218cc15441cf82c6059c8ef821f05aa0eb205bc163062e02dc17e82f7092a278c49f40b782ce058c18b821f016e103c2f0814b092a0eec0e783ad067608a44f184748453059492a84190f5a26144d18fcf0451073e1dd85e102ce073c175832505160d3425387ad1f9e4a2475c88c885d70504466428b845605940b38325069a1eac3d688431f9e1bcc30a824906820a2c45e822989ae4a220e7c3bb0bc208ac1a5839309720bac4238fcf039e23c4145822889730eec1c984f50972054446044b982ce3ae21c9c8f5119a0d0411442eb82ca059c379861504920d041c941cfa512135c4bd414b82ce058c0e784950776221444482fd02963ae442841cf82ce058c05581cf05f622820e7c16302ce02ac06c81cf111a12541dd88c904320b944668e011182211c3d684f523b610e434982eb1171073e0b18167015647540a58163039e22a492a84950f5a38044d140ab862e02aa0e7c16502c60b040e181cf058625446e98dd11e9e25020a5c16502c6052c20c82d50386073c2078f490c963d32258c165070e241448588d304ae216447d80d9077622c448c84b10296106419d82c11205106620c925489630534258414b82ca059c12482470c2a052a25bc78d10c112c617c82fb112506ee26c80d0804b05940b180250376074477044958632439215fc2bf12720b0449a447592960af449d446785f61364096443986120b041a6442389aa072a10cc219084622844cb8495131249ac49d442388461c2421c444b9c021d9221cc5530aba319c9018e088867235c4fa88d28433278c16a831102ae0eb410c44238aa61574358842302ca0ada211c8a1133a10cc03887ab1086108a219c94b058210ae48588e88847263413f894a88331eac7e5884307f1104e17e8d110da5102e485889088033f4c1a643f385f60fca1fcc861230a47ca1f9c4f709a20d3406887ab0f5e02347e587a902761454062842d01ed0fbe267851281b305940b3834101b10f2e27a86f28783) (q (ReplayFast.packedGroup 6 0x1844253456989d2079a1a2c34507c6089a2b3c4cf09a22b1a2b2c4d109962b022b1ccab18d248fc56440b786320d0405b84950a72157c81e456198f6338c91f8aea8abb31e42ae8ce08a831c8c3f8442187a610f421042278932089a1b2c5cb0cad089e113800f06ca0d642a0455f808e429a2aed23f15d10d96007849d06ca17d428b455b8fe21fdc394852a82cb059452445599f96210c2abc8611ce647ca2a0c9b9148a286429dd26b14a90d963f8875906ca2912209c9af247e28521b2c9b9247e2862113c50d001e05620b2c9bd143649ac52c40a582ca0292021c2bd008502962a080a5004904ae20491c9044d003e24c800f0d5a04aa15dca1f06ca2882011c6c503ee008a095c00f02820e1c317812b0a920aec27b85130fe23f3c2a98a5481430c5c05081328577272420989d2850b13dc15d412b87c6017c1708c6702561a8c04b81eb03063f1213acc65197219d4653400f94ae1264007401d84ea153c0da400f9c1a28f4516800f0e421fbc0a08285003a288c29d8a0d0856274200ec7210536007450c82f70aa10a16142800e8aa30c943f78e110fed104e4e789c708262712007ce0d258611fc0a087310aa2144c3f787f10fee3f2c7e7872913a2295c8ca8059108647cc516800f14a9154e50c883b1489154639885130fde3f2c4e892b110c228c22a5ca5514320d6c52245418a8200922a4c4cf0996291a1e3c9ed2556116c24943b19e0e056c1e38f8a86570c94197832a81bf0d0406f40ad876202b22a0c06321dd093e0ba824e8a7f13342658cc881630bdc93c401d9666007459f40a1814202c229dc317023e07dc19d85210c0e125412885870d1d14e63038fe4801f210c3ba8fcb0a323814944844b0cc215ac8c7800e88270af433a841285cb296441d8a1a8243058c12240bb833a49d205bcf61092a161c18c86051fca011c0fb812101760d048c080b70c42199c03e82e5005d0dc63828371043102c605880248a6f059c1264535a186004a298c60d0bf600ba295c2fd0e464952156c2ad0cd6460a1c9c56b072514a639180708a4f0c04097439387264482253c60f0d1111d623a84a686ef1d641bb45218d8e40ea284c1751f8903fe07f802489ff060c0174393902a12c2002c005072509860028260820300140804013800a004a25bc0050e25003e002800e896300143e544a7800a1f3a246c0050a8111f600287cc88eb001438f43ed800a0fb2202c0671f7902ee1a081210c120c440fb8a3b22fa351c20280b500fa37dc05d4473867e1c24704446d8c1236ca229c1f706820484362850b0ef218c431c82f31fe219ac15686b68543351c150443389a22b821decfeb0fe10e8e1348770873349143f742f189da0bc2155c7650ece1e3c3cb82aa86b3181c28486c302423d84274925707a610f455090630b0a11cc05a81bd03d644ac1cc8de086af0e3c30390910cfa06f40f585c50ca50d567fe886e854f0cc4360811d1f96210c15387a086a707dc19d8f4f1f92351c20281ab012d0b46187909a859f136c3ab88370822213a165c4d9066206ec39e8f1083ab0b8472d4189908e1dd4349805a800b0b2c00284a708ea134408d835906ae06244c784f322aa1afc92989988313129c0ea895d05f6001416583450d8a048423a84d124a60f8c3568999127a253416782bd063e262c1a680d103121eb43d7897d1f9e1ea47bc8516859b1d5c3f7883707ea3de428a4005800a23120eac339000a148423e4011889a03da002c005094e11d426884b70d7e2662002c00509320042002c0050e0a0b2a004c49d08110016008847f08ea13dc25384d106aa12dc289848d09620b441668e7d0fe23b2c3b183bd0eb210240968df9001200147208d35025207543a88452859714844cf4011931e0d4c23184a708ea134425b82cd09ee144c3f88759025a0b443b187ef0fbe148429f8011000a0d6429d835508664a9c349869d105220bc81787370216267c4a684ff12ba0b2c16182b711d6114c0d181a51a2e12841d14353894e11d426884b7059a13dc28987f10eb204b43ed87ef0fbe1b2c290853f06b214ec1aa898f08664a9c34e8829205e20941a9923f13150d4e253847509a214fc1a98011000a0d6429b810b0cee11b227fc4e506a61c1c27f84791cc5148623a84f5094e13441ac83570d82046c8aa451f89ca013c36f451d887e4492287c671239513fe18787070dc5137617d811309f60dd226bc3d319e9117619f86a50e05032e362870108160b5406584c70bb2401210dc62304350fde18d874107ee08ea059c6c3023e13b41e984c708ba0e7c11d80a3814602cc01243f787ee0942269c27909251306314812a89730d0c1f144b786b20d5c08e84f722a912c62478e7c894f228c0a68880890f1fc41f742cf89a6121a165c35906ae144c16787ef059a0b2c254448d86a60d641ab8e631cbe4552167c35906ae01b416782d122a9012618d84ed009208ea23ac475132511f60a388ce8463062411880d708f910c627d8430890f0d4c1ac883b0cea1f7223ac157110111be13489ca88970bf492a443b8eca2182219c35906aa10c608984870fca1db460341798a0e3c9209fc1790b9607ba06fc0df027d04f609e83131b7e45c21dbc33b033a43e21d8c3b11f3a0eac7d343b1876e0ec47c940f381e62982215cfcb108612da1c3c6070e0a) (ReplayFast.packedGroup 6 0x170430385788b2309dc09f868f0cc6208c67642cb82c611f416583688b172c8c233c25715f50b2e18c8607059610ee360832302360bdc2c58c4f0b0a1364233808d04f6112411280f703e203143c7843a8b170c8c09a81bb0b0e02343d581d504490b2e3828cec82c7305c0b1858b06d211f404a8591059632422c8c47d10de1d5c7e58591180e33b425e8ce48b2321bc3ab8fcb0646324c382859104b22eaa2c8d20109e204ec06284d323a20b6401fc21b048a4804255803e8b17058c2c5858d982e11f40a28b6910de09643ab8bd31f96493a2c5c12119d911f60a68ae486d305145b44163989e095460b40cb8e0a11242838c6720a23d6c21285af0195013e10d87050a3e013c2ff816300ed082e38284c10415010610d870508fa208c3558040803f0da400f4589811a103a0eac2e703a907ee0fd8ea0849f4a4c5e9401f83ee093c00f41f983f2022a2c3d255069a0c84591416382c6454a284cc750212336a074c0e9021505860af81610f41004e38e8012889749ec225435386220d4a028c40f00a21422207c175081d1616215875682db05b478d457fa0fa403432e456f861a426a090c7050241136626c8f1084c303ec1304023823e0c5c0114511899e4a2223ec7050436087c0a1c54302850106352816300ee01020a1c62902850dde5518255152d0b76360832f083e1e9c34a869908f9030e06186290c461444303838f0ade147c33183770d1d048610d86312402048425585ff05ba19522bcc82306ee058a2bac6131a0905be023816e86ef161c2bc83768ae3301c5fa456f8e0a0e3c10d8511018616a402a437b8d8a0d0c6fb81f7062247448e080d30036014c1bd820e8adb0cfc1f144c383fa130a2afc6711c0911f638e847c85d707dc1754555a3ca289220dc41b1905152e13f8b3e8a73196c32b86070e21141613f8a628a073f2c16642f581ba18cc2128f5905ea092a14bc055052d13762e5861289a718b48b244c38676424a220c0dd088112fe54891e5157912f638280a483030604564447581ba3f52220c4490aa9105e06e86330aa90b3618484cd0599100616c91ac872f11240de865884270c1c2f586bf10de02543ab875d0dae1e843c1821287070e5c1a74377844603d432e423583de3d8c0564233846608dc11a8f2a869f210c280834f0eea12f4891437580aa3612119cf7304663cba1abc44106ad0db619484dc86cb180c1b240bb867602ea1b4c31123ad04f6173813c84cf1c141334367863214e21a8c00f14950bd63fe82f4809b0cec026434585f61002179c32306e9073618881cc85cb0c6430386e6858b0c841918b2485770c84192832316510aa600789f684e7133c139428188561fba105c7050436082a139c2fd00d9082e18a821f00aa12b437085ff00ee082c6c2422789a20bec036421f862a0154371418190de30120b3c36906ce11d205ac0c5046e02d2074d009002502d6797842504663f647b94041862a1a0c370401f80a63f7200cd29703022fc2007c00f061a007c19a8351001e007c00c830d03ee182411082a9016a18cc21e8ff302ce010432b80e902460b1200cc00f003e0cd40fb830d006200640a78521094e025c1c18ff28033003c00f850d00621c343858633215a053c00c838283a307444e74031806212fc176401f8932007a0e2c7f100733f3c10f401f801e0c341799159003e279c15d81c2803f003c179801f02ea00e200fc273001e051c18682f305ca0d441709277061a45641788a570c0e00741b68731038a4a0492f828105c217d40bb8225214e007c80b8227141227fc07389aa85cb09cc00781470e62071452285130fe23f3c2a582e485e7020c007814f0e1a09cc2a5816484e70ce400741c5829e11da0e1c1c31eda071477841c383b6070a10fd1b906ed07464e2923f134d06460ef81d11ec906163049260803b401437084e524550066327814f066a07dc186818505e6006424c84ee8033053c186800103ee0cd40c8850104f2131c20b8041003a429c00c928d09a50076074850100020cd40fb830d043e00740b3834504e606847b444a78356129a00ec01902ee00721c1c1f7061a0e0a25fc5e10eed0fa682e83e8894f1abc15b4439a2be07b2207c0a91fb90fc617381fb056a1a9c01743c78a9e405a1c5c64503d90206031808083d307a42d6901687071e542af8220868b07dc18691bb0f290d067e587ef1e51089e197822685773f648fb91c323fe4872113c38b0a45070e0e18ee6832312fc33682f2830b130c815800c83030c0c1808ac681cf13441f8400f801e28b2070c50d1c6502de36e8848814b140c900400f844e003c28680b7093205640528083044d02961b689b10a0a0c44070903d05be0f1c147839f0302029205bc4990a1a003c0ac8227136214143aa831101ce07dc51d834101be02dc6a386891be1039e286800f02b2141423b8227032210b420780e70106061452b81d70d260d1452a82bb05fa015c2f0833c868b42441c783890cfa12b494f81ea8577145c3fb872914aa26e4511843913cd0646007847705761a4c0cb819114ad0aee007850d093a089c1c1815908ee06445a181850bea291452b81d701063cf47c08f9b054a0aea19ec31118550646286800f068a0562073c31104d20cf48fe900b0321038607080e7062226c40128181016a37c41478b7d04da))))) (q (q (q (ReplayFast.packedGroup 6 0x2804194878e870b03340b58b2518720bf419184f7023a133c35f851304e61fc43d487591f9e38142888671070a2a941b9841117cd0e16189890f2396098c61782d30582081c5c990e917cd0dce18884f704c3133c0e2851282530164130812c819b03340aa8a0c821b13dc7e5918f0a3204ec06881cb021a0dca066c16b02522c940668c5481d300ec07440cd9872313406684cd099631141388c48819b0c8c27b811d25621d8c02c8113185e010401e8c5718921b040eb81b308a21a648aa807f0baa186c4108745019904a60b58b2518aa13dc23f8499041624ac61c8c4918ae0c8c26581d70a264ac43b187f100b21d64506814d154a089c7e08f1101f604a408380790a690dce01d800486b30c54372432b8fe20dba17ac7050f650bb60be8d4082d705140b5814714590b7618883a2856b13d426885130fe23f3c0d986c102360c2402b86d300ba0e4a07ec32f0d8207cc18284d1023616740d9841f00ae1fbc3f887f70c2e1a6c2f487a10eb2017416e80fd025905ae0a2816a855f02bc3048a07005509c618a8270852f05d401542718d0a44220b5ca0d143205ac238814106b2181c18a8257200242a40ba89e684a313442668ad283770c5404186e4830f13442658ad882d7050452a847106220d440b589b882ef0c440b5c039026b1fc42ce4045889a02bc30480450055038e226818680cb019421240c3879a128489b40a78ef60fa42124081814e34ba004c60d0d020942003c0090c0e05ac0aa80090c0e00740038cb280c7018c035c4490709011e22486071362014c06b839f24263cec312862b03cd001e0038297028a0024614858a800f00243038007003b12541b3804708920bd2003c145003a32cc00381351886095c5e1401d9696038c5ab400b805e01ac94d40078012001c1c784490c0e19742e58319003a02942e0802f0cce198c0618389095a19640a681770656002c04680808017498c07b841d06e646dc669800b1efe0f9478e417782ee029c157858f056905de111822502ee20047ae40e381c62cc2052c60709ca08541728681034902069318080800f029493180c306560024224814d0c0e04fc0d28215000e0234040ccb315ca06ec06884d5198d001e0048607089204fc0d2854f014a498c0a280c30dd20c6410186c305da088c11280f702ee0b9c06280d70102405c22f838b04e21b6c92e827906e646dc7778f87000e3daa1b9c501092509c606184190cdd029622480090c0e04fc0d280a5042b139433d82e4834b07ac0de84b4814b002418c8607089204fc21180ef034a085413880a7028a0294347866307e218541b940a5814a2d2a1b9c14d018647cc4238759052e0dca1f8c657055f200415b42718dce12b42598f5b037a191413885210cde0abc0f641a5827e08842c781e503de06942e6904f07e21fe2211c009028a112430380c30632089407b82e705c2031415a84198d261e245b44373994a318c91f8ac28187030c1b98155196d0dce133800882d702bc0b540c380120754676834900121c141c484ab2402030c14bc13519a5030e00487050185086e057837283ab02bc308816b89d20dca052c34900122d5c071816a8013305c0a2821b0a7a32cc23e842316d2002414b8305014a095462740a5814a0c5410d91090cfa1a0c302844d00fa07fc32b85690b8e169c6ee84188013029410d8605232207540048255188d0026052821b03aa0a5c18a86052322113426a80090b21075618a91090cfa1a0c302807d094e07fc2b4400984d226c474481d50eae3c4404683fd00120a3a0eacfcb03aa0eec43081a3018a027c877802488470a5c5b48423236e1dd4424876b0875108e0528255189e3b042cb4297814a0c5410d821919d9086e0aa859282c70c541438296828700fc2d8824a819718bc06540db8c66036a052cc1718ea05540a28cb30286498c052814d02c611340c78ae516d233b41d48499236d063e30287050436086428f82d50c521bf42d1865282870514052804f05fe13940a18cb316d2313c676858d19a61814226818f08ce10640d4812107ad09be0699232831f11340ce8105247607941eb85cb002a063a090c26f237902960aa8c75028a32cc052812124c605345728cdb19da142421140a582861c14090847d19222da466d8c4f014a43f4672412198ea05140a1814d024232cc6768ae516d2336c627850909fa135422387570b0e165e12c8bd28243048462745939966058e0b18cd282870954659404f8e0a086c0a1804e8b23096412a8b908b0f0cc47e5884310c2031490a86f525290f5e04f83d68af308143d043fb87020fea1ebc3fd07fe0e041eb80248a3b03ec083800488cf0d2412742898a0e0374144443b9922301c672424f849e31d2165c60b0ad10a2631e851c82d7181c0a28b3116460cf4233413582c6038c23e8267189e31d4676858509b2095c046840f17a5038e13b81630596498c09a847d01c60da2061c0c316d1038e1c786710712139417b86070892099c32c861501c613f473540e39926038c66e413584ee0b2c9318163029a0da43828d4b05ee0c64303813515ca06ec2c3808d0f561eb411182250eb21e4c0b581f1247e0a241538c908513324c66e828909ca19c417242cb82c611f4165814516d20e24272838f0c0e0c642bc843b0b22314c12b8bd68af30e242728277071e) (ReplayFast.packedGroup 6 0x474416c92aa836b1fc47e783070daa1d6420841918e1608e20c5cc071d822fda0bfc59d06de2a6209ec4cf09a22a72092c4991495046639d8b12822b3f440728a5c810b31fc64284cb0836021206cc24b07d6196a056d167015a0a4a05cc1250985012639d850d08520124041875a815b413400a81b48093143439d8159017208ec145826d05ce0b7c8da8049093a0fdc04191e70bfe01dc08a807d204209242d38191015a2eea024c50d094a020c1ac91e70092463403b40b98a1a1cec0ac8429035e12e405c9171027a126425082ed05be09b406c91870b9e01f47ff40d98d6a0b7c286871101b22eec0c881dd051a046206cc0ad20260f9a05cc50d0e7610a40d784b901b2461c0c58015017212742e7854f209a18b42d389ed1b120b7c12440b98a1a1c4452586b5094a02e41e181be81b312e428687110e7610a4319865b0caa10f4422817f050e27b205cca4b0172036428987ef10860b820d7c33b04d245fc8f090b70356472c40591310cc6000c01681ae88530c4c41342ed88f20bb20eecef103be3e0a0e1cc8f04fe338a0dfc1c3036a169c0df81dd03be3bc20c0c1811945105613f8a228817132c1b78451101d0fee371864f0dcd0f4625f8ab686eb047428987ef1f961fc419881b303ae21848ca805d0ba2165434a84810962455403f83d0841f18cc22041ef956a0f2c5fa409183da07bc0cf802d012207b4012825b041e068487d81ad08be0dd21f8c09f07f90b2e2a18545059504660ee81db1dee3c2c76a81191e190bb63fd8294848f48243f841bf9f6a3e9c2418f3e83230644686406189a60c4c0ff8247049a189c0308687037d07fe17382ed0359079e18a8605221213a4341867d00fa07fc32b85c703cd0f2e18284d102590b864ee827f13d509e60d5910084730c2c3ad4055889a0c5430291090d0619f403e81ff0496195c2d380548313138c1e980d701aa027c1fd802482a71b142838428814702bc23640278102009c0aa8a4a8103009c040815502d6098c0318153029e0ce4007832d09ee06244fd89a913fa0c241668fcb108604ec3ba83cb04721a4c15380a2831326e40cc8a5482a7003c031814f0e1a082c04ac3dd017e295c4dc809513f1028e02d89f0812b02544378f1f0eae1d648c781891445020601381550102009c19c8a3f0932053c29e84610a0213dc28987ef0ab2295a040c02702d6018e0aa89d080a318bc32d4027804e292c131816b00c602045b184f702a60534205805115be339c166842b19d101460a983e305c22b7c67380510145054e2058c290147095c5e74081804e32ba031c0270146333a01cc42b0599009e040827904c613dc0b5850d004e133401c806302a60d4422480970e220fc420a82cd038a095c215851517b610bc6058cc4882b33bc2c2825709b216245ec43f1899a0cb45738ae9036e14442f086590c2a148c217849d15990f9619683e506e6066c67743e5865a066c5744153a07e054c22484cd08de017c3178c67242642bc21d406393620c541f2806306a10f96105847102a711240a9439388562a7a0a9c4f7099a144c12a87f10eb20cb46d880c503362a7c22784d8808f13dc28987ef0856105201cc393029a11c2013c08104f2098c05183e5008e098c013815306222b5419684f70a26066c3f88ad7007233620a9cad50831009e51f83f108de13dc1318a3f065a112402f862f18ce484c8578153004e04ea21dc32d055336c4013c0c5004d011e4d882a9008e10e612a8c0c88330cb40cd8255181d0aa612a82a887cb053451f4279893209e21c2c309070909e60518263010213dc13c83e519422b140cc82cd145a30042248097085632ea1f2c27916ee26c465c8315145a18ec3ac80631c550d5e0418356872705341a84279829a28b2040c16b04c6020413c41c586220712040c3e501020e4c20c8b788867302c211c25715f9106653882610892025c27a8b6e87e3112404bc05f0c5e319c26086590d46025a14bc2551615020614b8b6c808f181c040804703f20e2e0358024852f0e4c18a89b116f2018e30380470102018c112427982d62d32120c7591f9e0fd4120884e8147028c14b826304f2292c0dd814d07160fc2205c25518290fc61968db1033603141e08ce884f3028c65741338872196a051c29704c604cc0dd8279014612641f88461065a0fa60cd82b984aa307a051c1bb065a047c0a582b90a92028a13cc501065a13dc362805f078218bc63383e3018a102c210849107d204ec13c84eb02a713dc7e587ef04aa3ca454d413384c60a5c24c81bb065a106428084f708aa144c3f78fcb1086155c65d40a3936210f4280831309d604cc051839f02a61a4220cc20b00be0f0431780c50816052c22a8db087d30b8416a91a906a10a5e0b5826307d2292c5a4825704aa2be414b8b0e87d312641f483f1887a0d4424e82ae87d32de45a643e5829a0e4e00786f6871f13442658a6a8717133c21942b986260ae21c2c4f70ec60e146d843898a0210fc8fd438582521d642434263819a3092130c31104c10826268832309ee1fbc3f88fcb0eb2146409d8fc10a3a3c42066c385019a05ac59281550616053c552820917ce0d4427b84cf04c6144a104c30b0411098e3f787f11f961dc46038269185d082618384f7023a133c35f85130fe21d647e78771025e1b5413182690412)) (q (ReplayFast.packedGroup 6 0xc27b80d3009904a627283150d0a0fec20b41058eb2018206cc003029a0554562804d000605540248c0109ee134403c80911972034e2898199060a055423182770fde1fc47e587591f9e04bc09686d30daa024c04786710bc202dc6c48331065231f464284e3089a470472883d68123012436183150f66464417a87490c82192c2ff86b505be09bc04840b9827a13dc13b84630a2604f494b832309ee1fbc3f88fcb0eb2146409d8c1d122604a205bc13b0272016407d810b0e8e12dc4a1811312a901867e586bf023a04ec0b08128809309a40ce810523c24a3c01280d303fa14ba001c0b7000601242678a54809313dc289400382860c8c06c8079149601340248003062602dc27b87ef0fe23f2c7e78c070276031426980b923a21ad4395806105be243c3388e051449050e06c814f016e13dc0a18513099e32e20a1c0d900f2292c0248003029e1fbc7e58c071905036639d850d0be21cec2868159016e01e452580490322036426784d115d63b047338abc81b3064419a830b016e01e4525815f01b2012427b804d0a2a10b40a1883714aa039418386710daa0a541498d890bc205f4136807d0cae078c12441439f96050c7608c07192d057e06c80490fde1fc47e58fcf00f2292c6038ec11906012405b804d0322050c0af8049016e013418581910286296407286712396289a0afc4cf14b1050e19a830b10863f2c93683f9034202e206cc0b709ee04f428980490fde3f2c03c818b149501e624c804c80070c4c03c8003101502e60ff867f1b1102de026868500920a643a482951b120b7c136826b02fa01f429b408596822dc413f8b6480f30c4c1348105017247848a88024809b01340a6819f009a05340248079099e132c29f814319bd01e625c8079009a292c04280b709ee0c4c28987ef108606bc20a8a26816f0c8c9204085809a01240a78079149613dc28987ef1f96301c25c8ec1010901e603c84cb148901e60248079016e13dc02685132562031406c87f11f9e012476082f90c6612e470e81170aaa288208bc55114ad02de026814f145901e608b804900f212e405b84f7183e144c7608c1d05fa15445fb4143887a079a08bc117099613340dd8c08822f013402480792562031406cc4d3010613b48f385f3043d02de26784cb182501e6026814f1801013605b8119016e013454d803f85a213dc18a84d10a261fbc7e580790c621c1425e8041007e09142d185b101b206fa03cc4f709a2144c168831500f230040af814317ed01e627b84d10a261fc43ac87ef1f960b4423f8c01256214647e08f1102be016407d803b00f2045c3a7891307d9057e17d8551183d02de05b815f0e7629c20afc0b7009a1cec25c81bb16de0d7c3f8875910de2d62031c0631699045627b8513032e1fbc57183e1157d02de05b8ad9016e045417c84f7009a0c54265815d25621fbc062810d15d215449228aba822b01341688ac4816f045405b815f191a3b0412c8bca82bf02dc08a804d062a13440af816319c1057e31887050a6600fc2d885a301b1015626884f70a264ac40cb87ef0fe203147e5875910de01546038cd0822b02dc026822b02be04520b1c6c106460c1426882d109ee04741158551015a14543ab87ab085a021c92a808d040a038407b80c50f12218414f911682bf1b04191830509a213dc08e85130fe20174104411589a213dc18a851325621fc4062875910de043408a414384d20cec8e5917f04f20ac202aca2700aa322a08aca5700aa335a086c6310e0a050c29940b7809a02dc1688ca6816f02dc026833109a20b4427b85131b621fc40628759145a015471540b7809a02dc26882d109ee0c542898a310fe21d640438181021a023430282cb089a13a488480c507fa079c1ff86710cfa36c41b187fb07aa01f4194840b02c6321465886af22fd04365188055030102de26884f7062a08640c885130fe21d644378ca0815b1344191810d02be0a9a026c73b08c201340568b15161a29744e08155160e12e458b84f5064a02dc37991db0b2a13d452e80b70de60c2428980570fe217443ac8fcf025a04bc08a84650ce648d41ef82b4815b013423081dd015a26a454f815515264a5c39087ef0aa2491454840ad815a0134230822b04ee06d44fc815518010776056804d08c22a6c13b8191045606d460041bf8ae22ff20dac32306121afc27b811d0a264ac43b187f10eb201741048128815b01342308a9d13f6055460182430972308427b85130fde15449228bf8809b1cec0568a71015a118439d804d033206fc25c81b50e422d6c0ee83ee81ff03fc3f841dd89e20f4c8f141bf815a067e39d89d0809b0c1408d80ad08c21cec4e98155169e12e45b886c10e42065c0e483250fde1fc434982590eb22bfc043804d040a2d0414f87a081ff1d647e780fe815b11840568ae7033e055456284f70a261fc47e783070daa1afc3f78fcb023a0c8c95882730a32096410380c5150e1e847ea829d1575067e4dc80ad88c213dc28987f11f9e1d6418280ad01ff104436a401389ee144c3f887ef023a1d8c6d8805d0f42016400940ad88c229540ee84f70a260c143f783232562096406280ad01fe32549228fd517b903fe2a88cee815b0d0c31881bf23a209bc12582e705b2362405480ad033e27b4332817b01fd07760aa8cb8837f09a46d880c522fe) (q (ReplayFast.packedGroup 6 0x3f2c2b28003165a317c5548be9126e47cc43091950796021c182861501f6041c002822d03e63184153801281b3016c21680df01fa13dc06c805b085a037c07e818701a70c8c27b82f70006144c03687ef0fe20af43ac8ae903362aec0698aa481fb024c1c780e916de1c843f88759247e2d72074c09314e1037e049809109ee03a426880de81d30c8c27b8003155a2a3c55984cb02ba0be42a8819b01fe1fba048c00314c20e3c5828b370e420c9412a809101d206ca06cc4d10a261fc43ac80d881bf144c3f887590229016e22685170fe21d6407e805b0aca0364562405b8a2e1fc43ac844d00b6134406cc44f0a4d016e17b85170fee1ca406c925505861fbc058805b01be2a9412a839281bf3f5455d405b9516016c0b48a7c81b3145c3fb872901621fc4049838f01be036452e8a6304aa3f5452f40fd8006145c3f88759089a03f42b28aa917d2113c04340fd8a2e1fc43ac809301fa042c2688115889e3c42085c5170fde000c5478ab305f209542a880ff84c6491455340fd8a2e000c530838f160a2cdc12a809101d603a612c82631656185490a8af081cb299491f8b4681bf1d6408d923f0a4e111c586809516c1036652e825914b5034e922855c819b0e0406f40c9958a02e60308aba816f090409a409585fe1b0419290c5026d024e0a28147145a051439d922081230c9436082fb02361fbc3f887f710861d6439485f7025e01c414f8578811f2b2413f8ab480c309fc3af80b080b7095412b8a76808f0bd410584a48083048c22c8152807b1fc43ac825508ad00ee02b85e906e9004e1968763021e36c406386c10026107a001c03b04ee000c0b580cd007a27440aa8255169900f613b80470077010401e82770006033401d84cf00b605344fd8255145d016e01d8041007a09dc00180cd0ace095409e403b808200f413b8003019a0cb401384f30a261d8c3f881131f9e00ec189814d00b609545178a1d0a1e039202dc9f113e627ec2af91ca807709dc001802709e6144c3f88759019a0cb43b1810f0fde36c406480c7008200f401d846300b60954562824300c21f5c043896101d1016e19682771536090c030812d025e245c0744041829e01040aa84768083055413b8003004e0334185803b029e00f4231847f0082472c02d81c70b620ce48804041865a1d8c0898a25008221941c2403d807a09dc048814d011e000c06684d1158a018e12a8a9a807b09dc01d8091029a023c01e8003019a0cb4231802709e611fc6d885130ec6031c3f787f102263f2c3ac806304aa2ad40f78087012602da031c03b0122053401e806315210246047827700060244066408f859200ee13b8003007602540a6808f019a02e412a8ac4817300ec04a814d1535025613b8003019a023c048c9f904aa28b2047c155007601360a789b880830cb43b18113135900ee13b800302d600ec066804d04aa02445a6403b811e09dc00180cd00820cb401d84d1004e1d8c089825502aa320c04a856d1975025612a80fd197102460aa803a8083024414d808f060a09dc00180cd03e60cb401d84d1024e009c6d8859d0ec6031c3f8810f0eb2021c12a808d0126055402080950d82075c009c6950025025692b81808123023c13b8003019a0cb401d84d1004e36c42ce8763018a1fc4089875910de021c12a808d02aa004463e408f84ee000c066832d00761344093802702fe36c43f880c50eb2055460080799e221124227406384ee000c01380cd065a13443b1811317ed00ee13b800302d600ec4e8404d84ee011e001816b162500ee01d82770006009c066804704d227e412a8a2d06161e7a023c32d09a200fe3b18113144500ee13b800302d6274401d804109a209dc00180cd008e09dc0018027007601041348333007d00ee18a812704ee000c013816b007616743f787f110861d642a589d504323d9a01dc4d104ee000c01380cd065a00ec02687630226095450e404d8e1a14f419c82770006033419684d1024e009c04a87630226288201fc59d0fde396c52b403b865a1d8c08989f08007000c39d803f029a29c401d804d00c60bec26880030e7601e45b68b6301fe1672026c03f00c60d24001804d0e7600f424c8b13167e0c7c048827113b2101c5ac406380061cec031403f8006067a01dc1190007000c0a680d3007600fc047804904b22a1a047c08f01a600ec191804d0006053424c8ae7099e2b7c9208aba811f034c01f803b000601340a6849904e20bd4048825105f20c8c27b806d0ec6045412c82a514f900fe001814d153600ee069832304ee013408e846309a20bec01f808f000600ec024804d007a00fc06c80d280ab1fc43ac886f04b22f1a01dc03f00f2034c17d84d10646000c13b804d023a118c01d8055011e036202ac04d0006034c03c803f007609c417a84d1064613dc28982270ec601543f88259054a1d644378ba680770bec2688323023a118c13b80910076023e35f82cf02c20e1201dc27708c6134419184f70a264ac43b187f1018a01643ac8fc11e2221bc07d803b011a023c08580f70e8e11344c084b6807f034c0268003029a00fc05c40d984b22f62069c003029a0554562804d000605340aa80d3007a159c27b80d90a26000c134833b0fe210043b840d982aa00f465c40d3800605340aa8ac501b2000c0aa804d00f230040948cb909a2) (ReplayFast.packedGroup 6 0x1b8c8fc867b00ee171c0f685b30469013604a804d000900f604a803c80330064072c09513f1037e18080548127031475e4019812a2914002814f01ca00140a78093012a006417f80de8127025404989a70032001429e8f5f017e1c340848f168033024c07480050a7a000c00c40e980062712072c0950126000c4dc830501ca015450c40e58a76271206fc9b900ab132c084805481a73fe41ad8a7281673fe42828a6c812b0554002405589ee091c2894019955e0064637404fa4da456a00cc4f7099a0d52002c005003228b2002c019000a27e2014c4f50051001602a84cd000a0254027405580aa006451f4095829a13dc9588513018a09643fb87290129015600c8055145902462ea861b0f22207a03cc4f307dd015602a801913f101560488055009e13dc00c807907de145c216818f14a9024602a804f0032001403c84f70a2608742a44079864613dc3f787f71f961ca409d80c504b2025202ac04f003200140018055023e01e40a584f70aa620fc3d483ee80f313dc525809107dd0156002811f00f2052c02a4095800628644f380b10129015602784f70032292c0488a5704b2144c0e780551cce0c8c27b813b018a02565118fd52441024604887ee80ab1dac424841500aa488203cc04f05f20064002809501a61fbc08b8a57069e14040598a250a9201e2069c4f702ba291204aca4b012a024612a8090812b1fbc1b78a448123210c52b8415248a283203cc32303361c841cc8a0e80c706341b7404f803200f604989d080530c940364019829a001604a801900c6001406280dd00f213dc014803d1bda2f843b28dfc8053034c00280c500c6024400c80dd00f200a427b804f01e63002069c005018a018c04880dd00f21344069402989ee000c01487571f9604ec1968c388033024c81f809109a2018c00280c501ba01e400c84e301b20104069401989ee037426880c5000603a465d83710032037c13a80e5197230d4369832d1ad503a606280e880f3018c03c40f389a236c428983290fe24b1463e40e989a23852072d23f24d61d5c61d8fcb1bf9037e27b8263068237f206cc43f0311034e6d880cb86620cb461e4095812640fa048cac500c7024c286815900c6134400280c52562024404992be812303740024063812640fc00280dd00c5021e55e883b157101568f98615076d0016049850d02b2015400283c10196300401ecac519720664650400580aa001406f803d158a13440438ca1180221bc3ab8fcb108621848f982371871021e0498b511ffa060201ec09316a22c1c58d8091007a144a002c09300aa2d4400280951802134428987f10eb20904043808d24ae32e204ac055158900ee360803a80ab034c06f809501b213dc02a84d101d203cc12a80cb01fa039428940fd80062fba079cbe70332032c62a40e98872311202ac0d901be034c1bb84cd154a095402a40d9812a037c0498e2101d22de4581819901b103a604980d301be03a204ac0050942112406f80d3012a03cc07e80ff057213342c2811481ff2f9c62b886f0eb21fc41af40fd954a09542668a9f152a03ee21780eb9b6e08dc07540f386ee134420c8c44812b037c04980d3012203cc07d8b7904c62ca45818b1d09ea10bc04a40fb8122299c52e8a5f14ea10bc01e8eac81e7024c074c297163d03963f8855b0eb221bc60e40df800a1284002844901b618cc21284990ff1025628a87f10fee1ca43ac8f111f82046c437809516b5034e1e0800501a6037c07284a109a2024c15d83e90932024c15d844d18ae3134131805b001a1344617859d0fde06cc2ac861509760eec177842481cb034c03140df81264afc069c005089a036c3198229084a12843fc409189a21334534407981262d32009c2fb09a20c8c27b923f02121d5c3ac858503963f2c05687f10586146409d836f04ba0164009878680b70bec05880ad0f5501560018a8f05ee0c8c27b806d0a260af416187ef0fe22a4453b8fcf1faa01e41c98a8c80273c648938194800b024c001800506fa004c02a8b4d09ee144c3f88759005101560098ac4805300a45fd923f17d100a643783cb193a042462e4013800a0df400984f70646144c3f887f70eb23f3c394802905ee02c403682c300b601e491f852b00aa304412a886f1881015631880e50496304c02a819d191d01e603c806380c62a9203cc0e507a23f54543405b80520c8c1be84f705ee01b428987f10eb21ea408e805b247e04b4097827b182221bc1028ccd0d820b4a02dc02906fa034a014c37d09ee144c3f88fcf0eb200a403c800315562a3c8f282551562039413140298892037a009c00506fa024c04880e9002600a428984f100b62c345aa819901962d7a02dc09324d6016c5bc80d981962c9a02dd2010e0a2db2014c7f100b61d640144013800a024c04880e9000629ac53480d90a2e0dbc217801281b329743f8803d1f9e297c8e880d901e503a61be809301d203ec1598b550a261fdc3b0886f161903ee91f87590fe20d7c5b7409180062c145978a61012209540cc8263166a03968e880d985b20432002c3c10009016e3f887f70eb21ca491f80b104b2095459d8af7078a2c82009ca6d093a299a002c0930006016c21680d90aca2d4428987ef0fe2210c3ac8563000a03948f98615158a0c0491f8527011a0f4c7ad925707fe0b1c65440059086)))) (q (q (ReplayFast.packedGroup 6 0x1600980190016110c01c84f700be001413380471972320c9358ca7092e028c6578ca10a06301a002c013003200140058443007213dc02f8cbb003a00f465c842b01460b34650401d860201546534013803200e4002832d0016110c02f83f300260074133862f008e01a462d804b058231bc5cf85cd1bb101a631784d10032302c04180a70875012e01c84f700be002c63b8c5b059a3f2c603849d18e500760098019000a002c22180950a1a01a40368609005602bc0ea825f22f601ac38884ad009600948a6801c80db00646378c0b04ae2f12034c019000a002c02f803909a2049c03483e505f6134463c8c7701d616140db8f791e2101a6268835700ee31e2009c05f001600e400c8005065a0fcc22184f709a2011416182bd0026099c3178047192a2eb442785cd1b25004e009805f00720bec034805519c101a602f803901e60012009c4a10015001600281551871001600c82630016110c04a805f0072001419183f305860af45c98c2f0b9a011c0f6926918ae068c00980250242312201cc155028a2c9401c8019001605142198b4c807305145928b4d064201bc01c805f05f600640058443028a1344133804716da2cfc02d804301620af45ae87ad01a2125c0518fcf16c62d647bc837e807301bc0a28b25028a2d345b784f50071016e18087f11a121fda01cc32100be0c04268811b0a2601b43f787f10eb2111c13d80e90071011e3178507013211740fd86570b920702022c837107e3f2c393813b08d2149a01ec60709ca0854172868103d606f486a401d830a0112005c019003a4754023805f007a007400c8c3f04ce330c005837318d9002e01e8019003a017c1338cc302aa326c17d832d09ee09dc072842d0a0e18bc0658cbd00e61d943d68257027649545dd80c50016481a029c1050f59011e01e814516a500f600e801923aa055400e805f0032143401e8027028a13cc2ce87ef0fe23f2c0238053180e38942b68c9480a709845b6403d803a006402f84d1007a30e40a28b4d065a112431780cb194210bc0348284807b007400c805f09a2016c02982630892141c31780cb18de10bc6db8257018a00f45cf800b8546002a029c01d00b6014c19184f700be0bec00c84d12562144c03684490a0e18bc062855b05860af41518bd9192a002e09f845d0015016e00e805300b601be0a28b3280b7017c0a282c516da49ac5ae849916c613cc2ce854104e5014e1338018809f13d4268804e807305145b7401d82aa014c01c801d198a00640a281f70456017c27a8b531936330c17d806f1912016c0568c6d059a0c448d48cbc80df00640a28b5309ea017c1758e37017e0b3465e401d803200e4303801c807305540298cc500a60514037805f003213d40658b53187e330c01c8cbc80df014c6628053028a006402f844916a630fc64d82571776161461480a51f8231b40848cbe80a70064224805302aa0064065814500be1344040806f017a2dbc6778cd718f213dc04b40bd84c613d405e80fb018502f627a8b6d04c22cca037c0810032032c224814500be01bc5b78cbb18ae33bc66b842f01c901be286871109ea02f405a806f1872030e6508039197101be268806f0c2a19642f080c3085e335462281b72511030e27a84d101d614542ad8c5480df13440378523085e335205ec4f509a22d6421785150fe21fdc39480bc810300640a286070186098c04080e718f230a412b8bda81cf017c07d80e68103143463280812322129207dc26301e7134403b40e784c600645a68b331852108a061c019019611240a2805f01862dbc65d8c5719ae13dc21780e719c2095c0528bda818700640a284490196017c26880c3016a18ec360805f06020064303831901961124268811b0eb2149c223808d044a088c0f88f630f1e09ec0798ca1085e38ba079c3f300bd030e27a8b4d164a2d6421780e716ba095c0528afc817b2d342948b6c812f10bc0e2851480bf05340aa805f158901a6062803d084a44ec119405f80d200648ea805f0c5e112404b85cd0cae376404c81ed24d23f640614097803201a48ea80bd1549017e034862f0032099c8ea8449019603f455280fb01e60f8c02f8097239a0cfc63387f9072a1092079cae701e62aba07dcaa506462b5431780a701f6017c15440fb95ce03fc079c75301c901a60aa8ac5003203cc0aa850d00d2042c07d8ae88217112431980dd201e0cec20b85cd0a7103ce26480f304a103ee07d80fc81ff095c53d40fb80ee2a92034cae90032032c128844901f6014e0fb863301b603748d6842505be01a43fc80f723fa014a07dc0fd0032032c5668ad301f62a9207ec14514e103ce304821a8197182481c80ca81d30cbc360839a817f182401580bf015e45f2072c4cf0d7e0c8c27b811d05ee36dc28a822f0fe21fdc3c78fcf0e523cdc13e925481c70cec902403b949a00ea065c44d055d02fe02280e28083138c02040b58646032a040c47f0101027606b8388800b080c002402784ee009a04ac09d03f101de190819a809b0c9c155403d845602d201dc2e70559006607280058032128404a8a37007a013404a8019000a01dc19c819909ee0c142688a570076049203bc095017e01dc52a40bf812a29540268095000a00640a78003061e1c3429e84e523d202fc50c89e71f8605b203bc00500320c3c386853d09ca) (ReplayFast.packedGroup 6 0x9a009c0090046118401884f50a261fc43ac8055247e0c040058019007e004c19280290366016c161861524e62f3201fc00b003207dc004846109ea144c3f8833b061a013c7f5814716bd004e00c80090046118401884f50a261fc43ac8055004e48fc1808fcf0d82002c14d801307ba32a402b8fd10ad60dd439d803e80ab00c4011800908c2002c00c802700aa0bdc192802903660b0c30a927300ed0156004846109ea144c3f7800b00aa2b04922814714d50156004800b003a0d6c5639245028e034a018c0230012007401880270b3a1fc43ac855c8063002400e8add15d6018c0134023802600c401180270012002c02a806909a2017c1af406980c200240058ab909960dbc02fc7f10eb2020a02ac00b00aa134402f859d0fde1fc4421875904fe149c63f808d00da006202ac06900aa1fba034c00906de14f45604055801600640fb847f00120074421808f066a49b40a380b28047009c005801308fe008c03c403b801240fa018c055001201a427985130fe21d6400e855c80470c3c00e801903ee3d84308922b23d60ecc88080bb0d1d004e004800b00760df40188a4b09e6144c3f787f110861d647e7806f04fe006401182f7064a00a40d982c30c2a02149398013010d021603b805f00b62f3203bc0091502018c5444023801600c4004837d0076292c27985130fe21d64037801903ee1fbc421827f1f9e0074011833500ee0c34043926d1fd602060a380848047002401140778eb201bc004800b248a051c0e8406f8012007403b8560806300241be800b00de13d428987f10eb2009c0408325032e06cc34986150062020e00c8367011a149c05c40318016038c0d5833b0032499418c81f700621484298822502de0882040c019001615bc516407980120384005406f801201bc013407387a64452036c6110f29013630a805c801300140048027001600640a0811f00f2274450c8e6706a6288a004c009001600640a0802713a201e47338a23067601342738121014206a47e4404d948a018c52a4009800a0024361811f00160064013835d00f201343f7806d07222862036ca3d0e4101360058843082a3d3c50c4009800a01b413b800b003a00ec00c8633063613b430382e5042a00240fb805d03d647ac0d286b509a6171c0d0804c80db0014013807904ee29141b787ef1086002c319831b09da006420a805d8c0e0b940fb927323d5002e002800b1419009e0028054801701b402e800500e6009c0b58477145a13d44dc835f02360bdc19787ef0fe21fdc3ac8729088e002c1a64077803a0014365816480e7001403c406f803a29244de805f80be48fa036c147004d01760a08027800a009a01fc03f14ca0b7459c403f965a018c5a3402793a22834013806d007e01e452a847700320d4423189b910fa017405b8a3e80bb0c24360832d09ee04741668fcb1086465443086f30de2167402b83850222031c30c86170d2a1fc42f3805d091901b65068019029e00fc70692c3010601e201fc03f141901661a38018807f006401f8027068e01e423b8082807f283403c806d00de053c041402780b200fc01382631412283c93589aa804f00fc02c802708c20202013c4f7003a059452489bd14b2000c188802706820dbc60387f10746289a02cc03f0076292c02c8077029e01ca03bc2631412018c50740738a9201cc03b8a2a80e700ec0398a4a810701dc51640598076292c2a4801d1492284452c801900c60dbc196831714361fc43b18fcf0226289c0a791cb0abe28c201fc50d007e14f402c815880d3007426884cb15b90166036803f807e0164034826280b30df402c8081865a03c46d84059865a0064303831906a2007452489bd01be1d8c50d8113144e0cf44f5825714621c348ac403f8076292c276801905e20b943388079003a02d451e8db10ec6075c0d98a0d147e291443e8059021e1a6434a8617018e00fa03cc01d14ad01ce140836e80bb1d64180844700ba0402034ca0901be26aa01fc1670815007600e807300060c44002800f007e114c0b5403f80e612e40398003067214340029081003a098c034832100f200144e88073000600141a8806f007d01e62b68073800a007450c406f899a28fa02fc7590655007602f92530039017e0028019003a0e1c02f406d9c1a006202fc339207d00ee00780188047104c515401d80320014007806d003a0c5c011811f068600ea00ec06d000a01a400e801903ee017c0078a4b09e628fc4dc82cd1f9647440628cf91b02274200ec06900da017c0028019001e292c0318303099e26e4522801d13a2142c03c87f100b61d647e7831f025e1b543698a23011a17843388121019a462a00ec063003901b6036814100d2017c0028019001e292c27984cf13722834190805b0a2501b6034805f000a00640078a4b00da38340028063148a274450680e5094217d2036c06900be001400c800f1496018c4e889b9003b21f400e406986720014516405f800a295201dcfe30c7a00ec7f8405586a20062026c40d0b69012e06e8228808f0b5c098403d8c66036c06e81b08073301c089811d05ee0af4132804c803b0c8c268859d0ab60e12009c7f10fee016c3ac8729247e02c4647400b84f603a2002c155003200148ea8019000a002c286810a800b055400c800b00be004c0028c65004e0d5c65c81770031)) (q (ReplayFast.packedGroup 6 0x6e002814500aa09a48f0804906f6006c1a980568093001402480710083096400c403b813202240cc807e806f0104026402780ea0fc200fc57b0b021972008c0bf0006013c01d801880030534027814500224754013800100b60c4417d801f10821ca41a680371016060c0294037a3aa016c18880cd02ea47345848fd90506169c80b80d7081e0a3c07a826d041a109200fc0070026004402d8037004e0bec0a291d500023f4442786710bc2100c066801f069900de008805b000e09a419f81790d4a1aac01b801280a70cfc0bc86ab0d4a07aa01bc3111fa2213c33885e1052207ec27f402782aa000a008c1550006001c009814500aa004402b401f9c4a1eb2008c011028a053402d804f003e0e8417d80e102aa001c388831104ee13f401b82e704d2009c066834d068a03440e583a900a61eac338846b011a002c23183831be204ac7bd402784d20b9c58491cd1fba11ec2d380f50c7e009a01bc771108e1d948f98861046e007200fc05b0622037400f844b019a00dc0e6405b82aa000c0798155029a00e423f81450022001c1d082fd01e2038c3468f3710821ca402d829b0d5a1c440118f1303b63ce47a1806592da1d44490405b81a6036c1a6405984ae02e2015c6570cba18bc388401181960044057814d087e12740aa80f7007200aa008c0e9012a02bc00880cb0942035c188800706f2096c0128c71229900ae05781450056138c26b80d924fe069c0908041046202dc02c80648057035c0a680dd028a037c05280d5018a03a401580b3000e016c0a6807f0612136c034832d0d7e080c1ee80a3081240d424e80f9015a011427d845119fa05d43b2876901061d643d28785025a04bc03d810701361ce43d184b70baa07d40c9823c81e7001c00940f1829a055424c803881d711240f040e9815e182422683fc800300046d140e78002119a072c0010b21001e000800681c7000415f40e180022daa06fc00114dd036e000926281a7000459e40cd80023772064c00117c9031e0008b228187000462840bf8002334a05ec001086d02ee00084348173000461640b78002320205ac001192102ce0008ca48163000466d40ad800232b2053c00119c902960008b4a814700044ab40a1800232d204cc001193d025e0008c628123000460c408f80022c42044c00117fd021e0008b80810b000457d408380022ec2040c00117a901fe0008ac280fb00045eb407980022a1203bc001178501c60008bd280df0004621406d8002312a034c001186d01960008cb680c7000462940618002306a02fc65b0cb20f6426e405d80fa06b4126405b8002055c65a405980022d2c7338cac805f1b1c364802e80af0004676405580022da2027c00115c9013606c83c0808b00e4001403f89f21b0408d84db059e06647e58843232a21843ba91f30d321204254807f012100e6000803902ae2b9400083690002339401f800719d631d40228cd304aa0a24627404580020c8c08d886f042609543ab81f1189e47447e58572807f000467684f9000e1c441b48001064a001c6758c750332212c66991f3089a1854022403b8332095462a403980020154000804f009a00ec0ab8ae5182e33b40008369000233ac1918039189e18c48e980c519fa1d947e587ab0a5500e60008ceb0d7e00e4648844900020cfc67581790c5e026435286ab0cae07ac2be83651c0200c401f404f8002013a029c32309b60bec04482f300a61eaa02ac15719c9013e0ab8c74809b0004374803b02ae1c440078ae519d60da40008ce509f20c9442591f30c2a1124022c4db0cb21784022884e807f1eb4044403b8002055c00340238002008a018c001049d00a60008cc0804f3f64032901680470afc3468f88803b000462740198002305a009c00119d5003e0008c74801700048e2400982a200160008a50800732cc000c00b0012000c7dd8009000a000c0058001007500260028a19000a004c011800b003a0064013800f03ee00242ce87ef108600a401f8335006249b4040403f804e00242ce87ef108600a413f87f1007e1c8c0e48c82807f009c004859d0fde210c014827f192900a600480270b3a1fbc4218fcb0032003c00e802900623264603808080530024013859d0fee1ca400e8c97016232ea004c02709e6002c00c81f7001200fc02683350052133c28987ef108649b413f814714c5013601f802709e6002402684cf0a261fbc421827f157501365638061157900fe01384f30012007455f8aeb099e144c3f787f71f961ca460380b11ff100c60058351061a0ef42ce402380f2002c19d80130032009c0fb830d028e008c2ce87f11fd600c402789d28063007452c40238016051c01384f30012008c01484cf0a261fbc9228a70805300244dd402380120074574401380260164011803100160064013803f09a200a201fc02700120322018c0310032004c1a380190632004c272800b007e3d84174867b00fa017201fc0190046004c272803f064a0c64004800b04a201340d9403f80122b12011c0230063002c00c84d1004e00a62ce87f10eb2149c04683668047002400e89bc80270024005801d00461184009803109ea144c3f787f10fee210c3ac872900520c040138527247e09fc04681c30032015c39185e100e21e5463f40298012008c230803109ea144c3f88fcf0fde210c009808704fe) (q (ReplayFast.packedGroup 6 0x15fc00b80128003001432d8015000200ba002c01d001e0044010800d001201340018005000e292c3fc838d148a27444dc845109aa047427d843114460adc334869306d6006c8f7848502e6131c3f08a57079e1b043d2401d8006003c7df90c70cb5006e03c801b1a85005e319801680030224000401b88e6000200ac0ab0001004e1b080008023127c000400f89360002006c1570001002e2518000800f149400040058a360002001c52d000302540018005000201040038057000a0344318834304de1124008800b00f60034041805b0072004c814800e80270014009817b098a02a407791d0802700142248631068609bc007c0c10205003600284990021002e00680d1000e0d24002800b00fa0182006c005006e0042003c04900aa001c1a4807b0dd2002c002800d0036020c01f8038801b13f41a486e900fe0bf403d8711064a00142248e6b0c2a19642f080350039001e1a486e900161274003400b800a00040098005000201ec388800b0a0201fc007800d000a112403d863300be478a006c49d000a1124000807b001a00ac32d83ad0c26007c2c18033073e07a2006c499201a00bc7ec8005005e0e7c006807b0102079406d802d02f626c40a6802509de0f6c244400f800a1124025814d013a126400789b1013e03dc06a8133004a43d4947400b80f61c44002800100161ad42248fb1002606e400a8f1507ba053401180bd1f6a01142e585c7094a1cac03a83968027004c002401583723c540118029014202e47d08fb51f563efc00a910a804702ec06782108027083c0344007800a05540068499009a11fc14d808302b201740008007007a004c0118269004e01bc021803b09164aac16d807280471a3401180e300623d0c78981b900c9010e023800d04d2009c8cb89ed00de0b8c22d80730075004e041800702aa004c03780028027013c0298012807b001c0088710805f01dc042401988921114002401180b201fc19c86cb0002014400c817905aa0b7c28387790c5e112401786570b9a0264033814d002100be19c807f00da01242f0802f029a010a017c01918ce192c2f0807f0d9601440bc833f05aa0b7c2838779029a013c1df808d13da01ac1e381ec803301fc365800100a218bc2838449003200bc02c8071023e0c4c01e80630cad00f63178507089240cc2e682a1007a021c20282a280e3016403f86cb00020ce4224801900ba15346a18071051215d401e407180fe1b2c0008019067201746a1854d00b200bc704862f0a0e1124038864b0c2607b41ca912480e3016403f86cb0002014419c801900ba366c14c862f0a0e112432b85cd047e0044033c171224901660368339003201240a6804f00ba01c402a80cd041e01641b680a680c7019c6e380630bb6021e1008d3321b5019e2a68d430c260f4c21084eb03a5010e027805d01a6021a017c07f0d960004036862f0a0e112400c82e3063a0cfc37c854d1a86010c07586130b46178489283d3084200bc03384eb0b9a013c043c0cd006901b619c800280a3053419c804f0032012402e8039016e029405980ad21fa025a021c44900a1006603f8019003b01b402740198672010c00284490c5e484c00089b10006007400c809f033202fa00ec0010032112408182550039010e19c804301060172021c083001f013c00780030162010c05a4085815e3e6a040cef11ef600a47c0407780ee028c05c8efa80ef3c140148f92804f126c002802700ee11bc0aa8711136209a42578449073a0e7c040865b0cb22b2c2bb80d50b9e0094744848f05aa465a040c027073e112403b89b10102107424c84ef013e03da013c15500ee11bc38889b1010212ac25684930d5e1a9c24c84ef089a01d41cb809d003e009a040c4e100db05340024069810e01a2031c44904d2037423a86331eb603b201fc04f00ba035c024808100de018c01f808f019216140db83f51fa2023433880050892472c14a8d8905aa022c07b809324c900fe027825500da00fc0634063800a018403e825500c501f623a825900f901be002808100ba0124027809104aa0964037806308ea01f2037c2cf04b201bc23a924501090246002804f0102012406b80910eae20dc1fa8fd1011a19c41a58d89052a472c16a808b811646b4043817b0715024602e8061011e140400282691f96210c43091f3018a18541168449084e0f6c0658e5b05aa085a037c50103320b3c12a80c70ab201ba040c0d70122030c76082590101030e12a80c281af0004002405d80060014000805d0512034600e8255003101760028003000e1ab401c833f02f21aac3528001002209a406e91ad00ba0b6489840af9e1202bc7d240bd83be028410880cf0179032e07b8004817b0e9405e40bb874a02ea014c3b5005102e61d78028815f0eac01440a3874e00a2050c3b9005102261e480a080730d2401c403d889200f2041c14d001100be01781d880d3020c03482530111021e07280c904ae021a050c49f201901de03b84df0009026e00f912a80670f340198029946e055c014409988120a3a04ac155000900ee01d80a080ff004c03dc007000901e62a3833680ef137c003405b8102021c03c819900ed014e36580e31bd101360a48049828a0012011c711004500ce02483b102b600ca024c3b100920ed41d38efe80933bdc1d78f8c8037001400d847501cd) (ReplayFast.packedGroup 0 0xb00320034001804d00220014000802f0136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34672 : (runProg 6 (evenMask 217) (s34672,get4 s34672 0) p34672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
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
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s34672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,(R Z4814 u8 8),Z1091,Z1091⟩,⟨Z1975,(R (R Z5461 u60 60) u124 124),Z1975,Z1975⟩,⟨(R u120 Z2772 120),Z6410,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4039 u8 8) u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5081,Z1321,Z1321⟩,⟨Z2205,Z5658,Z2205,Z2205⟩,⟨Z2989,Z6606,Z2989,Z2989⟩⟩,⟨⟨Z465,Z4319,Z465,Z465⟩,⟨(R u29 Z1506 29),Z5207,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5966 u68 68) u75 75),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3261,(R Z6851 u68 68),Z3261,Z3261⟩⟩,⟨⟨Z926,Z4613,Z926,Z926⟩,⟨Z1756,Z5322,Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6146,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3528,(R (R Z7711 u64 64) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),(R Z4840 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2024 103),Z5508,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2813 u39 39),(R Z6446 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z281,(R (R Z4178 u60 60) u124 124),Z281,Z281⟩,⟨Z1368,Z5104,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z5722 u60 60) u124 124),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R Z3023 u60 60),Z6666,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4384,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5228,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2472 108),(R Z6008 u68 68),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3326,Z6992,Z3326,Z3326⟩⟩,⟨⟨Z969,(R (R Z4728 u60 60) u124 124),Z969,Z969⟩,⟨(R u103 Z1810 103),Z5350,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2602 113),(R Z6204 u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3589,(R Z7768 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1190,(R Z4874 u8 8),Z1190,Z1190⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5552,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2868 120),(R (R Z6531 u64 64) u92 92),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z298,Z4234,Z298,Z298⟩,⟨Z1418,Z5141,Z1418,Z1418⟩,⟨(R u109 Z2324 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6694,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4466,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1593 93),Z5256,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R Z6038 u75 75),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3384,(R Z7390 u75 75),Z3384,Z3384⟩⟩,⟨⟨Z993,(R Z4769 u8 8),Z993,Z993⟩,⟨(R u108 Z1849 108),Z5383,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6272 u75 75),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3997 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5060,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2133,Z5602,Z2133,Z2133⟩,⟨(R u49 Z2895 49),(R Z6566 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4288,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1490 93),Z5181,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3206,(R (R Z6807 u68 68) u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4545,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5297,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6090,Z2522,Z2522⟩,⟨Z3458,Z7544,Z3458,Z3458⟩⟩,⟨⟨Z1009,(R Z4789 u8 8),Z1009,Z1009⟩,⟨Z1936,Z5420,Z1936,Z1936⟩,⟨Z2734,Z6369,Z2734,Z2734⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3795,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1105,(R Z4819 u8 8),Z1105,Z1105⟩,⟨(R u103 Z2008 103),Z5474,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2776 120),Z6418,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4046 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,Z5086,Z1329,Z1329⟩,⟨(R u108 Z2217 108),(R (R Z5669 u60 60) u124 124),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2993 u124 124),Z6614,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z478,Z4331,Z478,Z478⟩,⟨(R u29 Z1510 29),Z5212,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5978 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u120 Z3298 120),(R (R Z6862 u64 64) u68 68),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z931,(R (R Z4662 u60 60) u124 124),Z931,Z931⟩,⟨Z1762,Z5329,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z6154,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3546,(R (R Z7731 u64 64) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3852,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),(R Z4850 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2028 103),Z5522,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2818 120),(R Z6500 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z286,Z4186,Z286,Z286⟩,⟨Z1380,Z5116,Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z5736,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3042,Z6674,Z3042,Z3042⟩⟩,⟨⟨Z688,Z4401,Z688,Z688⟩,⟨(R u29 Z1565 29),Z5234,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2478 108),(R Z6016 u68 68),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3339,Z7087,Z3339,Z3339⟩⟩,⟨⟨Z979,(R Z4753 u8 8),Z979,Z979⟩,⟨Z1821,Z5357,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R Z6216 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3613,Z7789,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1196 u88 88),(R Z4888 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z5569 u60 60) u124 124),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 Z2874 120),Z6538,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z317,Z4246,Z317,Z317⟩,⟨(R u29 Z1468 29),Z5147,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R (R Z5799 u60 60) u124 124),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6708 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4476,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6052,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3413,Z7495,Z3413,Z3413⟩⟩,⟨⟨Z997,(R Z4773 u8 8),Z997,Z997⟩,⟨(R u108 Z1858 108),Z5389,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2666 120),(R Z6280 u75 75),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4004 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),Z5064,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2155,Z5607,Z2155,Z2155⟩,⟨(R u113 Z2933 113),Z6572,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4302 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1494 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,(R (R Z6830 u68 68) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4552,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1730,(R (R Z5304 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2526 49),(R Z6102 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3464,(R Z7582 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4797 u8 8),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1948,Z5432,Z1948,Z1948⟩,⟨Z2752,Z6378,Z2752,Z2752⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3810,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,(R Z4825 u8 8),Z1114,Z1114⟩,⟨(R u103 Z2013 103),(R (R Z5491 u60 60) u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2780,Z6430,Z2780,Z2780⟩⟩,⟨⟨Z256,Z4126,Z256,Z256⟩,⟨(R Z1355 u92 92),Z5090,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2229,(R (R Z5699 u60 60) u124 124),Z2229,Z2229⟩,⟨(R Z2998 u124 124),(R Z6626 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z530,Z4336,Z530,Z530⟩,⟨(R u93 Z1531 93),Z5217,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5990 u68 68),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3313 u124 124),(R Z6876 u68 68),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z936,Z4692,Z936,Z936⟩,⟨(R Z1788 u39 39),Z5335,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6168 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3559,Z7737,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u24 Z1152 24),(R Z4858 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5531,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u120 Z2822 120),(R Z6512 u92 92),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z290,Z4194,Z290,Z290⟩,⟨(R (R Z1407 u75 75) u92 92),Z5125,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2316 109),Z5742,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3046 u124 124),Z6681,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4416,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1569 29),Z5242,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R Z6024 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,Z7165,Z3353,Z3353⟩⟩,⟨⟨Z984,(R Z4758 u8 8),Z984,Z984⟩,⟨Z1828,Z5368,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z6238 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3619,(R Z7817 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3982 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z5579,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2883 120),Z6550,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4252,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1476 29),Z5160,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),Z5806,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3179 u64 64),(R Z6722 u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4510,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5267,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2513 113),Z6068,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3427,(R Z7516 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1894 u39 39),Z5406,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2682 49),Z6350,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3672⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4012 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2165 108),(R (R Z5635 u60 60) u124 124),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2946,Z6584,Z2946,Z2946⟩⟩,⟨⟨Z383,Z4306,Z383,Z383⟩,⟨(R u93 Z1498 93),Z5195,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,(R Z5874 u68 68),Z2382,Z2382⟩,⟨(R Z3234 u64 64),(R (R (R Z6838 u64 64) u68 68) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z906,(R (R Z4580 u60 60) u124 124),Z906,Z906⟩,⟨Z1736,Z5312,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6120,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3489,Z7589,Z3489,Z3489⟩⟩,⟨⟨Z1042,(R Z4801 u8 8),Z1042,Z1042⟩,⟨Z1962,Z5441,Z1962,Z1962⟩,⟨(R Z2758 u56 56),Z6386,(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1131,Z1131⟩,⟨(R u103 Z2020 103),Z5501,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2805,Z6438,Z2805,Z2805⟩⟩,⟨⟨(R Z269 u8 8),Z4136,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5095,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5707,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3016,Z6658,Z3016,Z3016⟩⟩,⟨⟨Z618,Z4366,Z618,Z618⟩,⟨(R u93 Z1535 93),Z5223,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5996 u68 68),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3320,Z6951,Z3320,Z3320⟩⟩,⟨⟨Z960,(R (R Z4723 u60 60) u124 124),Z960,Z960⟩,⟨(R u103 Z1797 103),Z5343,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2588 49),(R (R Z6192 u74 74) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3581,Z7744,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1164,(R Z4866 u8 8),Z1164,Z1164⟩,⟨(R u103 Z2057 103),(R (R Z5539 u60 60) u124 124),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2831,(R Z6520 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z294,Z4206,Z294,Z294⟩,⟨(R (R Z1411 u75 75) u92 92),Z5131,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2320 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3050 u124 124),(R Z6686 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4426,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),Z5247,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2495 49),Z6030,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3372,(R (R Z7291 u64 64) u74 74),Z3372,Z3372⟩⟩,⟨⟨Z989,(R (R (R Z4765 u8 8) u60 60) u124 124),Z989,Z989⟩,⟨Z1837,Z5377,Z1837,Z1837⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6256 u75 75),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3635,Z7846,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3990 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1212 24),(R Z4903 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2116 109),Z5588,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6560,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z334,Z4266,Z334,Z334⟩,⟨(R u93 Z1486 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z5816,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3195,(R (R Z6795 u68 68) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z827 80),Z4536,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5282 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6082,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3452,Z7540,Z3452,Z3452⟩⟩,⟨⟨Z1005,(R Z4785 u8 8),Z1005,Z1005⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5415 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),Z6362,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4028 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,Z5074,Z1309,Z1309⟩,⟨(R u108 Z2176 108),(R (R Z5651 u60 60) u124 124),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2970 u60 60),Z6596,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z406,Z4313,Z406,Z406⟩,⟨(R u29 Z1502 29),Z5202,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),(R Z5958 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3244,(R Z6843 u68 68),Z3244,Z3244⟩⟩,⟨⟨Z922,Z4604,Z922,Z922⟩,⟨Z1751,Z5316,Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6134,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,(R Z7689 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4810 u8 8) u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1971,Z5452,Z1971,Z1971⟩,⟨Z2768,(R Z6399 u64 64),Z2768,Z2768⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,(R Z4815 u8 8),Z1095,Z1095⟩,⟨Z1976,Z5462,Z1976,Z1976⟩,⟨(R u120 Z2773 120),Z6412,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4040 u8 8) u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,Z5082,Z1322,Z1322⟩,⟨Z2209,(R (R Z5660 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2990,Z6608,Z2990,Z2990⟩⟩,⟨⟨Z466,Z4322,Z466,Z466⟩,⟨(R u29 Z1507 29),Z5208,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),(R (R Z5968 u68 68) u75 75),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,(R Z6852 u68 68),Z3263,Z3263⟩⟩,⟨⟨Z927,Z4616,Z927,Z927⟩,⟨Z1759,Z5326,Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z6148,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,(R (R Z7722 u64 64) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z4846 u8 8) u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2025 103),Z5512,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2815 120),(R Z6448 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z282,(R (R Z4179 u60 60) u124 124),Z282,Z282⟩,⟨Z1369,Z5106,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5724,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3037,Z6668,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4385,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z5230,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2473 108),(R Z6010 u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3327,Z6993,Z3327,Z3327⟩⟩,⟨⟨Z970,Z4730,Z970,Z970⟩,⟨Z1815,Z5351,Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z6210 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3591,Z7770,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1191,(R Z4875 u8 8),Z1191,Z1191⟩,⟨(R u103 Z2063 103),Z5554,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 Z2869 120),(R (R Z6532 u64 64) u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z299,Z4236,Z299,Z299⟩,⟨Z1424,Z5143,Z1424,Z1424⟩,⟨(R u109 Z2325 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6696,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z806 80),Z4469,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1594 93),Z5258,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6046,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,(R (R Z7396 u64 64) u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u24 Z994 24),(R Z4770 u8 8),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u108 Z1852 108),Z5385,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6274 u75 75),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4000 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z5061,Z1254,Z1254⟩,⟨Z2136,Z5603,Z2136,Z2136⟩,⟨(R u113 Z2921 113),(R Z6567 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4290,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1491 93),Z5182,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z5852,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3207,(R Z6809 u68 68),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4546,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R (R Z5300 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6092,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,(R Z7545 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1019,(R Z4790 u8 8),Z1019,Z1019⟩,⟨Z1937,Z5422,Z1937,Z1937⟩,⟨Z2742,Z6370,Z2742,Z2742⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1107 24),(R Z4820 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2009 103),Z5476,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2777,Z6420,Z2777,Z2777⟩⟩,⟨⟨Z244,(R Z4048 u8 8),Z244,Z244⟩,⟨Z1330,Z5087,Z1330,Z1330⟩,⟨(R u108 Z2218 108),Z5679,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2994 u124 124),Z6616,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4332,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1527 93),Z5213,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),(R Z5980 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u120 Z3299 120),(R Z6871 u68 68),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z932,(R (R Z4663 u60 60) u124 124),Z932,Z932⟩,⟨Z1763,Z5330,Z1763,Z1763⟩,⟨Z2575,Z6156,Z2575,Z2575⟩,⟨Z3547,Z7733,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R Z4852 u8 8),Z1148,Z1148⟩,⟨(R u103 Z2029 103),Z5523,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6502 u92 92),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z287,Z4188,Z287,Z287⟩,⟨Z1381,Z5118,Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z5737,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3043,Z6676,Z3043,Z3043⟩⟩,⟨⟨Z689,(R (R Z4409 u60 60) u124 124),Z689,Z689⟩,⟨(R u29 Z1566 29),Z5235,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6018 u68 68),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3341,Z7099,Z3341,Z3341⟩⟩,⟨⟨Z980,(R Z4754 u8 8),Z980,Z980⟩,⟨Z1822,Z5358,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R Z6218 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3614,(R Z7796 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z4891 u8 8) u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2068 120),Z5572,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2877 120),Z6540,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4248,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1471 29),Z5148,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z5800,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,(R Z6711 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4502 u60 60) u124 124),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u24 Z1611 24),Z5263,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2510 113),(R Z6058 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3417,Z7497,Z3417,Z3417⟩⟩,⟨⟨Z998,(R Z4774 u8 8),Z998,Z998⟩,⟨(R u108 Z1861 108),(R (R Z5400 u60 60) u124 124),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u120 Z2667 120),(R Z6286 u75 75),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4006 u8 8),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1286 93),Z5066,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5608,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z6578,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4303 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1495 93),Z5192,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3228,(R (R Z6831 u68 68) u92 92),Z3228,Z3228⟩⟩,⟨⟨Z883,Z4553,Z883,Z883⟩,⟨Z1733,Z5306,Z1733,Z1733⟩,⟨(R u49 Z2527 49),(R Z6106 u75 75),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3465,(R Z7586 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4798 u8 8),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1951,Z5433,Z1951,Z1951⟩,⟨Z2754,Z6380,Z2754,Z2754⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1120,(R Z4826 u8 8),Z1120,Z1120⟩,⟨(R u103 Z2015 103),Z5492,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2785,Z6432,Z2785,Z2785⟩⟩,⟨⟨Z264,Z4130,Z264,Z264⟩,⟨(R (R Z1356 u74 74) u92 92),Z5091,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R Z2241 u75 75),Z5701,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2999,(R Z6628 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z531,(R (R Z4357 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1532 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5992 u68 68),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3317,(R (R Z6882 u64 64) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z942,(R (R Z4699 u60 60) u124 124),Z942,Z942⟩,⟨Z1789,(R (R Z5337 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R Z6178 u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3564,(R Z7740 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1154 24),(R Z4861 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5533,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6514 u92 92),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z291,Z4196,Z291,Z291⟩,⟨(R Z1408 u92 92),Z5126,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3047 u124 124),Z6682,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z722 u74 74),Z4420,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u93 Z1580 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),(R (R Z6026 u64 64) u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3355,(R Z7169 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z985,(R Z4759 u8 8),Z985,Z985⟩,⟨Z1830,Z5372,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z6242 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3620,Z7835,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3984 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1202 24),(R Z4896 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2090 45),Z5580,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2887 120),Z6552,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z329,Z4254,Z329,Z329⟩,⟨(R u29 Z1483 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),(R Z6739 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z817 80),Z4520,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5274 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6070,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3428,(R (R Z7521 u64 64) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4782 u8 8),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5409 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2687 49),Z6352,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3689⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4016 u8 8),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1299 93),Z5071,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,(R (R Z5640 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2952,Z6586,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z388 80),Z4309,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1499 93),Z5197,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),(R Z5875 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3235 u64 64),(R Z6839 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z907,Z4588,Z907,Z907⟩,⟨Z1737,Z5313,Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R Z6128 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3491,Z7608,Z3491,Z3491⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4802 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1963,Z5442,Z1963,Z1963⟩,⟨(R u120 Z2762 120),Z6392,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3822,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,(R Z4837 u8 8),Z1140,Z1140⟩,⟨(R u103 Z2021 103),Z5502,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6440,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4146,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1360,(R (R Z5099 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5714 u60 60) u124 124),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4368,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),Z5224,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5998 u68 68),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3321,(R Z6958 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z962,(R (R Z4724 u60 60) u124 124),Z962,Z962⟩,⟨(R u103 Z1798 103),Z5345,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2589 49),(R Z6194 u74 74),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3582,(R Z7747 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R Z4867 u8 8),Z1167,Z1167⟩,⟨(R u103 Z2058 103),Z5540,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2832 103),(R Z6524 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z295,Z4210,Z295,Z295⟩,⟨(R Z1412 u75 75),(R (R Z5135 u60 60) u124 124),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2321 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,(R Z6688 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4458 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),Z5251,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),Z6032,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3373,(R Z7312 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u24 Z990 24),(R Z4766 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1845,(R (R Z5379 u60 60) u124 124),Z1845,Z1845⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6260 u75 75),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3637,(R Z7848 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3992 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5057,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u109 Z2121 109),(R (R Z5595 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6562,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4270,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1487 93),Z5176,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3196,(R Z6797 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4542 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5284,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6084,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3454,Z7541,Z3454,Z3454⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4786 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5416 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),Z6364,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4032 u8 8),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1310,Z5075,Z1310,Z1310⟩,⟨Z2179,Z5652,Z2179,Z2179⟩,⟨Z2978,(R Z6598 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),Z4314,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1503 29),Z5203,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),(R Z5960 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3258,(R (R Z6847 u64 64) u68 68),Z3258,Z3258⟩⟩,⟨⟨Z923,(R (R Z4610 u60 60) u124 124),Z923,Z923⟩,⟨Z1753,Z5317,Z1753,Z1753⟩,⟨(R u113 Z2551 113),Z6136,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3501,(R (R Z7696 u64 64) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4811 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1972,Z5457,Z1972,Z1972⟩,⟨Z2769,(R Z6400 u64 64),Z2769,Z2769⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1098 24),(R Z4816 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 Z2004 103),Z5463,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2774 120),Z6414,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4042 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,Z5083,Z1323,Z1323⟩,⟨(R Z2210 u44 44),Z5662,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2991,Z6610,Z2991,Z2991⟩⟩,⟨⟨Z476,Z4326,Z476,Z476⟩,⟨(R u29 Z1508 29),Z5209,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),(R Z5974 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u120 Z3292 120),(R (R Z6855 u64 64) u68 68),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z929,Z4618,Z929,Z929⟩,⟨Z1760,Z5327,Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z6150,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3540,(R Z7725 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3843,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),(R Z4847 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2026 103),(R (R Z5518 u60 60) u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6494 u92 92),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z283,(R (R Z4180 u60 60) u124 124),Z283,Z283⟩,⟨Z1370,(R (R Z5112 u60 60) u124 124),Z1370,Z1370⟩,⟨(R (R u108 Z2289 108) u124 124),Z5733,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3038,(R Z6670 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4387,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6012 u68 68),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3331,Z7029,Z3331,Z3331⟩⟩,⟨⟨Z971,Z4732,Z971,Z971⟩,⟨Z1818,Z5353,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z6212 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3595,(R Z7775 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1193,Z1193⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z5556 u60 60) u124 124),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2871 120),Z6534,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z300,(R (R Z4243 u60 60) u124 124),Z300,Z300⟩,⟨(R (R Z1436 u12 12) u60 60),(R (R Z5145 u60 60) u124 124),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u109 Z2326 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6700 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4470,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1595 93),Z5259,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z6048,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3390,(R Z7490 u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u24 Z995 24),(R Z4771 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u108 Z1855 108),(R (R Z5387 u60 60) u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2660 120),(R Z6276 u75 75),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4001 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),Z5062,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2146,(R (R Z5605 u60 60) u124 124),Z2146,Z2146⟩,⟨(R u113 Z2927 113),(R Z6568 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z343,Z4293,Z343,Z343⟩,⟨(R u93 Z1492 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3208,(R Z6812 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4548,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,Z5301,Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z6094,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R Z7556 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4793 u8 8),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1940,Z5426,Z1940,Z1940⟩,⟨Z2743,Z6371,Z2743,Z2743⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u24 Z1108 24),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2010 103),(R (R Z5478 u60 60) u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2778,Z6426,Z2778,Z2778⟩⟩,⟨⟨Z247,Z4122,Z247,Z247⟩,⟨Z1342,Z5088,Z1342,Z1342⟩,⟨(R u108 Z2220 108),(R (R Z5690 u60 60) u124 124),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2995 u124 124),Z6620,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z524,Z4333,Z524,Z524⟩,⟨(R u93 Z1528 93),Z5215,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,(R (R Z5986 u68 68) u92 92),Z2435,Z2435⟩,⟨(R u120 Z3305 120),(R Z6872 u68 68),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z933,(R (R Z4682 u60 60) u124 124),Z933,Z933⟩,⟨Z1765,Z5331,Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6164,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3550,Z7735,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1149 24),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2030,Z5527,Z2030,Z2030⟩,⟨(R u120 Z2820 120),(R Z6504 u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z288,Z4190,Z288,Z288⟩,⟨Z1401,Z5120,Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z5738,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,Z6678,Z3044,Z3044⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4410 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z5236,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6020 u68 68),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3351,(R Z7106 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z982,(R Z4756 u8 8),Z982,Z982⟩,⟨Z1824,(R (R Z5360 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R Z6224 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3615,(R Z7807 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z3980 u8 8),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1198 u88 88),(R Z4892 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2072 120),(R (R Z5574 u60 60) u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2878 120),Z6546,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4250,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1472 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z5801,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3175,(R Z6712 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z4503 u60 60) u124 124),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5265 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6062,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3422,(R Z7500 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z999,(R Z4775 u8 8),Z999,Z999⟩,⟨(R Z1867 u68 68),Z5401,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u120 Z2673 120),(R Z6288 u75 75),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4008 u8 8),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u93 Z1287 93),Z5067,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2157 u44 44),(R (R Z5614 u60 60) u124 124),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2939 113),Z6580,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z347,(R (R Z4304 u60 60) u124 124),Z347,Z347⟩,⟨(R u93 Z1496 93),Z5193,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2365 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3229,(R (R Z6833 u68 68) u92 92),Z3229,Z3229⟩⟩,⟨⟨Z894,Z4556,Z894,Z894⟩,⟨Z1734,(R (R Z5310 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z6114,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3467,(R (R Z7587 u64 64) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z4799 u8 8),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1954,Z5434,Z1954,Z1954⟩,⟨(R Z2755 u56 56),Z6382,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,(R Z4827 u8 8),Z1127,Z1127⟩,⟨(R u103 Z2016 103),(R (R Z5496 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z6434,Z2787,Z2787⟩⟩,⟨⟨Z267,Z4132,Z267,Z267⟩,⟨(R (R Z1357 u74 74) u92 92),Z5092,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2269 108),(R (R Z5705 u60 60) u124 124),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3011,Z6654,Z3011,Z3011⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4360 u60 60) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1533 93),Z5220,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5994 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3318,(R (R Z6883 u64 64) u68 68),Z3318,Z3318⟩⟩,⟨⟨Z957,(R (R Z4700 u60 60) u124 124),Z957,Z957⟩,⟨(R Z1791 u39 39),Z5339,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6180 u74 74),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3566,Z7742,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1155 24),(R Z4863 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5535,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u103 Z2827 103),(R Z6516 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z292,Z4197,Z292,Z292⟩,⟨(R (R Z1409 u75 75) u92 92),Z5127,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2318 109),Z5745,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3048 u124 124),Z6683,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z724,Z4422,Z724,Z724⟩,⟨(R u93 Z1581 93),Z5245,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),(R (R Z6027 u64 64) u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3357,(R Z7207 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z986,(R Z4762 u8 8),Z986,Z986⟩,⟨Z1831,Z5373,Z1831,Z1831⟩,⟨Z2626,(R (R Z6252 u75 75) u92 92),Z2626,Z2626⟩,⟨Z3632,(R Z7842 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3986 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1203 24),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),(R (R Z5584 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6554,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u103 Z330 103),Z4258,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1484 93),Z5163,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3182 u64 64),(R (R Z6758 u68 68) u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4529,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6078,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3430,Z7523,Z3430,Z3430⟩⟩,⟨⟨Z1003,(R Z4783 u8 8),Z1003,Z1003⟩,⟨(R u109 Z1905 109),Z5410,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2693 49),(R Z6358 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4021 u8 8),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1304,Z5072,Z1304,Z1304⟩,⟨(R u108 Z2173 108),(R (R Z5644 u60 60) u124 124),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z394 80),Z4310,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1500,Z5198,Z1500,Z1500⟩,⟨(R u45 Z2385 45),(R Z5954 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3237,(R Z6840 u68 68),Z3237,Z3237⟩⟩,⟨⟨Z920,Z4596,Z920,Z920⟩,⟨Z1749,Z5314,Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6130,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3493,Z7625,Z3493,Z3493⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4803 u8 8),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1966,Z5443,Z1966,Z1966⟩,⟨(R u120 Z2763 120),Z6396,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1141,(R Z4838 u8 8),Z1141,Z1141⟩,⟨(R u103 Z2022 103),(R (R Z5506 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6442,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z276,Z4156,Z276,Z276⟩,⟨Z1363,Z5100,Z1363,Z1363⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5718,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R Z3021 u60 60),Z6662,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4378,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5225,Z1553,Z1553⟩,⟨(R u80 Z2470 80),(R Z6000 u68 68),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3323,(R Z6990 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z967,(R (R Z4726 u60 60) u124 124),Z967,Z967⟩,⟨(R u103 Z1808 103),Z5347,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),(R Z6196 u74 74),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3585,(R Z7758 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1174,(R Z4869 u8 8),Z1174,Z1174⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5541,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u103 Z2833 103),(R Z6528 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z296,Z4218,Z296,Z296⟩,⟨Z1414,Z5136,Z1414,Z1414⟩,⟨(R u109 Z2322 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,Z6690,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4459 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),Z5253,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2498 49),(R Z6034 u74 74),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3375,(R (R Z7376 u64 64) u75 75),Z3375,Z3375⟩⟩,⟨⟨Z991,(R Z4767 u8 8),Z991,Z991⟩,⟨(R u108 Z1846 108),Z5380,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2651 u56 56),(R Z6262 u75 75),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3994 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5058,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u109 Z2122 109),Z5599,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6564,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4276,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1488 93),Z5177,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z5846,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3198,(R Z6798 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4543 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5295 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z6086,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3455,Z7542,Z3455,Z3455⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4787 u8 8),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1924,Z5417,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6366,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4037 u8 8) u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1311,Z5076,Z1311,Z1311⟩,⟨(R Z2187 u74 74),Z5654,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2979,(R Z6599 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z414 1),Z4315,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1504 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),(R (R Z5962 u68 68) u74 74),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3259,(R Z6848 u68 68),Z3259,Z3259⟩⟩,⟨⟨Z924,(R (R Z4611 u60 60) u124 124),Z924,Z924⟩,⟨Z1754,Z5318,Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z6138,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3505,(R Z7707 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4812 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1973,Z5458,Z1973,Z1973⟩,⟨Z2770,(R Z6406 u92 92),Z2770,Z2770⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1099 24),(R Z4817 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2007 103),Z5464,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2775 120),Z6416,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4044 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R (R Z5085 u60 60) u124 124),Z1327,Z1327⟩,⟨(R Z2211 u44 44),Z5666,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2992,Z6612,Z2992,Z2992⟩⟩,⟨⟨Z477,Z4328,Z477,Z477⟩,⟨(R u29 Z1509 29),Z5211,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5976 u68 68),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3294,(R Z6857 u68 68),Z3294,Z3294⟩⟩,⟨⟨Z930,Z4620,Z930,Z930⟩,⟨Z1761,Z5328,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z6152,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3545,(R Z7728 u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,(R Z4848 u8 8),Z1146,Z1146⟩,⟨(R u103 Z2027 103),Z5521,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2817 120),(R Z6496 u92 92),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z285,Z4184,Z285,Z285⟩,⟨Z1376,Z5115,Z1376,Z1376⟩,⟨(R u45 Z2297 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,(R Z6672 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z671,Z4388,Z671,Z671⟩,⟨(R u29 Z1564 29),Z5233,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2477 80),(R Z6014 u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3337,Z7082,Z3337,Z3337⟩⟩,⟨⟨Z972,(R Z4751 u8 8),Z972,Z972⟩,⟨Z1819,Z5354,Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R Z6214 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3596,(R Z7786 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1195 u88 88),(R Z4887 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2065 103),Z5567,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u120 Z2872 120),Z6536,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z314,(R (R Z4244 u60 60) u124 124),Z314,Z314⟩,⟨(R (R Z1437 u12 12) u60 60),Z5146,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2328 109),Z5797,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6704,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4472,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1604,Z5261,Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z6050,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3412,Z7493,Z3412,Z3412⟩⟩,⟨⟨(R u24 Z996 24),(R Z4772 u8 8),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1856,Z5388,Z1856,Z1856⟩,⟨(R u120 Z2661 120),(R Z6278 u75 75),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4002 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1278,Z5063,Z1278,Z1278⟩,⟨Z2154,Z5606,Z2154,Z2154⟩,⟨(R u113 Z2928 113),Z6570,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4296,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1493 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3209,(R (R Z6817 u64 64) u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4550,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1729,Z5302,Z1729,Z1729⟩,⟨(R u49 Z2525 49),Z6096,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3463,Z7559,Z3463,Z3463⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R (R Z4796 u8 8) u60 60) u124 124),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1943,(R (R Z5428 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2751,Z6372,Z2751,Z2751⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1111 24),(R Z4824 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2012 103),Z5480,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2779,Z6428,Z2779,Z2779⟩⟩,⟨⟨Z255,Z4124,Z255,Z255⟩,⟨(R (R Z1354 u74 74) u92 92),Z5089,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2223 108),Z5691,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2996 u124 124),Z6624,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z525,Z4334,Z525,Z525⟩,⟨(R u93 Z1530 93),Z5216,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5988 u68 68) u92 92),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u120 Z3310 120),(R (R Z6873 u64 64) u68 68),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z934,(R (R Z4683 u60 60) u124 124),Z934,Z934⟩,⟨(R Z1787 u39 39),Z5334,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2577 49),(R Z6166 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3555,Z7736,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3857,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1151 24),(R Z4857 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2041,(R (R Z5529 u60 60) u124 124),Z2041,Z2041⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6510 u92 92),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z289,Z4192,Z289,Z289⟩,⟨Z1404,(R (R Z5124 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 Z2315 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,Z6680,Z3045,Z3045⟩⟩,⟨⟨(R Z695 u16 16),Z4414,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),Z5238,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2481 80),(R Z6022 u68 68),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3352,Z7148,Z3352,Z3352⟩⟩,⟨⟨Z983,(R Z4757 u8 8),Z983,Z983⟩,⟨Z1825,Z5361,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3618,Z7810,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,(R Z3981 u8 8),Z88,Z88⟩,⟨(R Z1199 u88 88),(R Z4893 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2075 120),(R (R Z5578 u60 60) u124 124),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2880 120),Z6548,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4251,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1475 29),Z5158,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3176,(R Z6721 u68 68),Z3176,Z3176⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4504 u60 60) u124 124),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u80 Z1642 80),Z5266,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2512 113),Z6066,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3424,(R Z7514 u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4777 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1871,(R (R Z5405 u60 60) u124 124),Z1871,Z1871⟩,⟨(R Z2678 u124 124),(R (R Z6292 u64 64) u75 75),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4009 u8 8),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1292 93),Z5068,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2164 108),(R (R Z5622 u60 60) u124 124),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2942,Z6582,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z381 80),Z4305,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1497 93),Z5194,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2381,(R (R Z5872 u60 60) u124 124),Z2381,Z2381⟩,⟨(R Z3232 u64 64),(R (R Z6837 u68 68) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z904,Z4568,Z904,Z904⟩,⟨Z1735,(R (R Z5311 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6118,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3488,Z7588,Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4800 u8 8),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1961,(R (R Z5440 u60 60) u124 124),Z1961,Z1961⟩,⟨(R Z2757 u56 56),Z6384,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R Z4828 u8 8),Z1128,Z1128⟩,⟨(R u103 Z2019 103),(R (R Z5500 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2802,Z6436,Z2802,Z2802⟩⟩,⟨⟨(R Z268 u8 8),Z4133,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1358 u74 74),Z5093,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2270 108),(R (R Z5706 u60 60) u124 124),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3015,Z6656,Z3015,Z3015⟩⟩,⟨⟨(R Z536 u12 12),Z4361,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1534 93),Z5221,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5995 u68 68),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3319,(R (R Z6916 u64 64) u74 74),Z3319,Z3319⟩⟩,⟨⟨Z959,(R (R Z4722 u60 60) u124 124),Z959,Z959⟩,⟨(R u103 Z1796 103),Z5342,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2587 49),(R Z6182 u74 74),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3575,Z7743,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1158 24),(R (R (R Z4865 u8 8) u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5537,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u103 Z2830 103),(R Z6518 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z293,Z4200,Z293,Z293⟩,⟨(R (R Z1410 u75 75) u92 92),Z5129,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2319 109),Z5746,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3049 u124 124),Z6684,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z741,Z4425,Z741,Z741⟩,⟨(R u93 Z1582 93),Z5246,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),(R (R Z6028 u64 64) u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3359,(R Z7285 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z988,(R Z4763 u8 8),Z988,Z988⟩,⟨Z1834,Z5375,Z1834,Z1834⟩,⟨Z2628,(R Z6254 u75 75),Z2628,Z2628⟩,⟨Z3633,Z7844,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3988 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1206 24),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2115 109),(R (R Z5585 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6556,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4262,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1485 93),Z5164,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,(R (R Z6770 u68 68) u75 75),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4533,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5280,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z6080,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3451,Z7531,Z3451,Z3451⟩⟩,⟨⟨Z1004,(R Z4784 u8 8),Z1004,Z1004⟩,⟨(R u109 Z1906 109),Z5411,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R Z6360 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4024 u8 8),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1307,Z5073,Z1307,Z1307⟩,⟨(R u108 Z2174 108),(R (R Z5650 u60 60) u124 124),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2968 u60 60),Z6592,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4312,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u29 Z1501 29),Z5201,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R Z5956 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3242,(R Z6842 u68 68),Z3242,Z3242⟩⟩,⟨⟨Z921,Z4602,Z921,Z921⟩,⟨Z1750,Z5315,Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z6132,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3495,(R Z7629 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4804 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,(R (R Z5451 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u120 Z2764 120),(R Z6398 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),(R Z4839 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2023 103),(R (R Z5507 u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6444,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z277,Z4164,Z277,Z277⟩,⟨Z1364,Z5101,Z1364,Z1364⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5720,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3022 u60 60),Z6664,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4380,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z5226,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2471 80),(R Z6006 u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3325,(R (R Z6991 u64 64) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z968,(R (R Z4727 u60 60) u124 124),Z968,Z968⟩,⟨(R u103 Z1809 103),(R (R Z5349 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),(R Z6202 u74 74),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3586,Z7761,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1186,(R (R (R Z4873 u8 8) u60 60) u124 124),Z1186,Z1186⟩,⟨(R u103 Z2060 103),(R (R Z5548 u60 60) u124 124),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u120 Z2867 120),(R (R Z6530 u64 64) u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z297,Z4220,Z297,Z297⟩,⟨Z1415,Z5137,Z1415,Z1415⟩,⟨(R u109 Z2323 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6692,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z776 u75 75),Z4462,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1592 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2502 49),(R Z6036 u74 74),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3382,(R (R Z7387 u64 64) u75 75),Z3382,Z3382⟩⟩,⟨⟨Z992,(R Z4768 u8 8),Z992,Z992⟩,⟨Z1847,Z5381,Z1847,Z1847⟩,⟨(R Z2652 u60 60),(R Z6270 u75 75),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3996 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5059,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u109 Z2128 109),Z5601,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R Z6565 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z340,Z4280,Z340,Z340⟩,⟨(R u93 Z1489 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3205,(R (R Z6805 u64 64) u68 68),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4544 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5296,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6088,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3456,Z7543,Z3456,Z3456⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4788 u8 8),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1934,Z5418,Z1934,Z1934⟩,⟨Z2731,Z6368,Z2731,Z2731⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z4038 u8 8) u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1316,Z5079,Z1316,Z1316⟩,⟨Z2189,Z5656,Z2189,Z2189⟩,⟨Z2982,(R Z6600 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4316,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1505 29),Z5206,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5964 u68 68) u74 74),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3260,(R Z6850 u68 68),Z3260,Z3260⟩⟩,⟨⟨Z925,(R (R Z4612 u60 60) u124 124),Z925,Z925⟩,⟨Z1755,Z5321,Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6140,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3506,(R Z7710 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4813 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,Z5459,Z1974,Z1974⟩,⟨(R u120 Z2771 120),(R Z6408 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34672 ok34672)
