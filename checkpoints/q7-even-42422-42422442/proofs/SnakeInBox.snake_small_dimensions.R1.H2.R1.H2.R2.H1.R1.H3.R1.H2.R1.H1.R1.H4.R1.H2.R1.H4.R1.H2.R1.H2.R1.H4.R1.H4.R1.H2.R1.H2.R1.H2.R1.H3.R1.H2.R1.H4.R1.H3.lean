import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s42234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926084202545) (lf 1098975076504469552) (lf 57349)) (node (lf 118208171532423) (lf 3195235) (lf 9445525689442251440164) (lf 118208171532423)) (node (lf 101716973625493) (lf 85772107743256) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 131953475846196) (lf 5839167571) (lf 5839167571))) (node (node (lf 9740205143287027277830) (lf 17114783975) (lf 1108015258624950299) (lf 9740205143287027277830)) (node (lf 6509813777) (lf 783715955561054232) (lf 8707908139066776682552) (lf 6509813777)) (node (lf 417835) (lf 8855446045267516456984) (lf 417835) (lf 417835)) (node (lf 778267) (lf 139653010145376) (lf 778267) (lf 778267))) (node (node (lf 25840603766799) (lf 3187075) (lf 9445795890026731372552) (lf 25840603766799)) (node (lf 15637815461) (lf 12080144436) (lf 15637815461) (lf 15637815461)) (node (lf 9445602264933595545776) (lf 117658213859356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 942181) (lf 1107970729880502284) (lf 942181) (lf 942181))) (node (node (lf 82814444134824463330082835) (lf 3440943) (lf 8560027921910960783380) (lf 82814444134824463330082835)) (node (lf 131403384938639) (lf 8264852992934283558928) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 8855256905078282829868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145191) (lf 1130533258909286422) (lf 16175145191) (lf 16175145191)))) (node (node (node (lf 1204363) (lf 141303419363565) (lf 1130534360702631992) (lf 1204363)) (node (lf 3825410069) (lf 3482023) (lf 9002947946860493013028) (lf 3825410069)) (node (lf 65424633258023) (lf 6715389545532692463640) (lf 65424633258023) (lf 65424633258023)) (node (lf 2007253) (lf 116560447045686) (lf 2007253) (lf 2007253))) (node (node (lf 7379382255801213173892) (lf 2023657) (lf 6789032397843495747592) (lf 7379382255801213173892)) (node (lf 1351843) (lf 711654507528044572) (lf 9003074071839315427408) (lf 1351843)) (node (lf 2056347) (lf 7895981168451274506268) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 792718755695558664) (lf 2056403) (lf 2056403))) (node (node (lf 11745239183) (lf 3326217) (lf 7674674273965792755724) (lf 11745239183)) (node (lf 11745468587) (lf 13690830915) (lf 11745468587) (lf 11745468587)) (node (lf 125358554284164) (lf 8855247890182446678046) (lf 125358554284164) (lf 125358554284164)) (node (lf 1925283) (lf 936833944174329870) (lf 1925283) (lf 1925283))) (node (node (lf 83417800140907063963435012) (lf 3359035) (lf 8707908119275567382548) (lf 83417800140907063963435012)) (node (lf 62125695672337) (lf 7822203192758487072784) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027415695) (lf 7084360467899201519662) (lf 14027415695) (lf 14027415695)) (node (lf 13429734148749317144620) (lf 936838892849070116) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 11074117765) (lf 141303419117745) (lf 1130534361642156102) (lf 11074117765)) (node (lf 221203) (lf 3408255) (lf 8707800042780114944038) (lf 221203)) (node (lf 1515577) (lf 7379508360984463310872) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 7896161332227578953792) (lf 14430134423) (lf 14430134423))) (node (node (lf 24740957921293) (lf 2056435) (lf 8559964864919107715080) (lf 24740957921293)) (node (lf 125906229502117) (lf 810734798842003486) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 7822230220953321111580) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1098963530357309448) (lf 14832803997) (lf 14832803997))) (node (node (lf 44531361898505) (lf 3326231) (lf 9076536752677232869390) (lf 44531361898505)) (node (lf 95119232770189) (lf 6346364587667236257808) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 9371846796239801221150) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007269) (lf 1130494775867523092) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 3260743) (lf 6789194535126662774806) (lf 117108525670533)) (node (lf 12953460909) (lf 8265006115321614434320) (lf 12953460909) (lf 12953460909)) (node (lf 1071978771065127054) (lf 9371810776238875213870) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1080994217999302828) (lf 1130504672680280102) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 9597689991) (lf 13724904574675183108148) (lf 1130538760359821392) (lf 9597689991)) (node (lf 86441664369572064459407374) (lf 900809545336029200) (lf 9445669811227397324848) (lf 86441664369572064459407374)) (node (lf 12416639129) (lf 105563317338136) (lf 12416639129) (lf 12416639129)) (node (lf 1761481) (lf 9371954905720602493000) (lf 1761481) (lf 1761481))) (node (node (lf 95117487743109) (lf 2105473) (lf 8560117987306438590472) (lf 95117487743109)) (node (lf 15503515783) (lf 918828892922937388) (lf 15503515783) (lf 15503515783)) (node (lf 12819292319) (lf 9371810766343270563868) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 828739301008433164) (lf 2089183) (lf 2089183))) (node (node (lf 114908697059469) (lf 3260709) (lf 9445669792535699652622) (lf 114908697059469)) (node (lf 61026184060967) (lf 6715317483540607893520) (lf 61026184060967) (lf 61026184060967)) (node (lf 1646729) (lf 6641611587432091074604) (lf 1646729) (lf 1646729)) (node (lf 15638257863) (lf 1130537656821645332) (lf 15638257863) (lf 15638257863))) (node (node (lf 84023517438318590189256710) (lf 3473749) (lf 9445795897723312766998) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 8855446040869469945872) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 8855256909476329340980) (lf 14027432137) (lf 14027432137)) (node (lf 16175194287) (lf 828759092217905179) (lf 16175194287) (lf 16175194287))))) (node (node (node (node (lf 90119) (lf 62129722695729) (lf 1153018272033013808) (lf 90119)) (node (lf 7896026205551489900690) (lf 3260777) (lf 8707691955289546227748) (lf 7896026205551489900690)) (node (lf 134702322458773) (lf 6641539518842936737816) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 7527136373262611120182) (lf 14295916691) (lf 14295916691))) (node (node (lf 110510650499207) (lf 16577781943) (lf 1153051255569743899) (lf 110510650499207)) (node (lf 6509797401) (lf 864780748853870616) (lf 9445795916415010439224) (lf 6509797401)) (node (lf 1548459) (lf 139648178307096) (lf 1548459) (lf 1548459)) (node (lf 614427) (lf 698134917183275016) (lf 614427) (lf 614427))) (node (node (lf 9961376916589078724614) (lf 3285391) (lf 6051198665889813790732) (lf 9961376916589078724614)) (node (lf 12416589961) (lf 12214362166) (lf 12416589961) (lf 12416589961)) (node (lf 1153027620096901296) (lf 9371954881531346681884) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 942183) (lf 698139315632504846) (lf 942183) (lf 942183))) (node (node (lf 12013723795) (lf 3244337) (lf 6789194534027151147028) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 6420241635954756255760) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480331) (lf 8855301941074556616748) (lf 15906480331) (lf 15906480331)) (node (lf 16175145161) (lf 1130538756467507222) (lf 16175145161) (lf 16175145161)))) (node (node (node (lf 1089541) (lf 132507192074449) (lf 1153022670079524920) (lf 1089541)) (node (lf 101715094462613) (lf 3162487) (lf 8781695104366632828964) (lf 101715094462613)) (node (lf 93696104730988573316399126) (lf 8855211858086892765208) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832803989) (lf 131953610063926) (lf 14832803989) (lf 14832803989))) (node (node (lf 9597722763) (lf 2105589) (lf 8707502788712033533960) (lf 9597722763)) (node (lf 1351717) (lf 819740898585133084) (lf 8781713156148537688168) (lf 1351717)) (node (lf 4362575917) (lf 9371720694350722990108) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 1130504670667014152) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 96217938911367) (lf 3244301) (lf 9445795892225754628108) (lf 96217938911367)) (node (lf 15772016811) (lf 14362632278) (lf 15772016811) (lf 15772016811)) (node (lf 12027736542807803314182) (lf 7527091324072197799966) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315726437) (lf 1062934733740933134) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321931657363) (lf 3506491) (lf 6493992586751244533782) (lf 86321931657363)) (node (lf 11216124835161333678096) (lf 7084360451406527102992) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040730767) (lf 7379517380278345973806) (lf 16040730767) (lf 16040730767)) (node (lf 132507057873101) (lf 1062939682415673380) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 1351813) (lf 9445818464106941382832) (lf 1153030364848504859) (lf 1351813)) (node (lf 1269899) (lf 3539327) (lf 9076861025044543668262) (lf 1269899)) (node (lf 35737953542169) (lf 98966247473176) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430036119) (lf 8855401031261475225664) (lf 14430036119) (lf 14430036119))) (node (node (lf 42334217805837) (lf 115457138711704186634747966) (lf 6493992579054663139336) (lf 42334217805837)) (node (lf 30239724199943) (lf 918821190502998046) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523358271) (lf 7527091322972686172188) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 1153006725885853704) (lf 6510338135) (lf 6510338135))) (node (node (lf 1140957193) (lf 3473693) (lf 7674638246268285353998) (lf 1140957193)) (node (lf 103915728511117) (lf 7084234350616960499728) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646791) (lf 112160789856286) (lf 1646791) (lf 1646791)) (node (lf 7449944167) (lf 891797948303196180) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230220957885309074) (lf 3375437) (lf 9445525681745670045718) (lf 7822230220957885309074)) (node (lf 132504104607917) (lf 7527172381168909221904) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 7896161322331974303790) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291503) (lf 1130517866820010022) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 10134610055) (lf 16443416757) (lf 1071984265065775208) (lf 10134610055)) (node (lf 999886538786652302) (lf 1008895936393117712) (lf 9003074054247129382960) (lf 999886538786652302)) (node (lf 106115288703129) (lf 8265042148516679974936) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101239449) (lf 117661435084876) (lf 15101239449) (lf 15101239449))) (node (node (lf 112711552868493) (lf 70926084087873) (lf 9076689871766028861448) (lf 112711552868493)) (node (lf 11879637157) (lf 819750800632234030) (lf 11879637157) (lf 11879637157)) (node (lf 17114325151) (lf 7822338307344378200092) (lf 17114325151) (lf 17114325151)) (node (lf 6510338129) (lf 891797947766325260) (lf 6510338129) (lf 6510338129))) (node (node (lf 97316510998665) (lf 3211559) (lf 6051207677487115059220) (lf 97316510998665)) (node (lf 34637770711055) (lf 8264843985735028801552) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012041) (lf 8264925065921484406828) (lf 15638012041) (lf 15638012041)) (node (lf 16040911015) (lf 747682760361295894) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834835) (lf 3490135) (lf 7674593222366639472676) (lf 100615582834835)) (node (lf 1482805) (lf 5829873772398985314328) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 7822284277342989189172) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 891809493645049904) (lf 17114718439) (lf 17114718439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926084153393) (lf 1130512370469748792) (lf 77978150488493595035746308)) (node (lf 1253401) (lf 3244397) (lf 8560181053094384680996) (lf 1253401)) (node (lf 9002839869819446395028) (lf 7526983234382605828120) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089988771796639890) (lf 8855301946572114755638) (lf 1089988771796639890) (lf 1089988771796639890))) (node (node (lf 9731907717) (lf 9372058511608756486326) (lf 1108016360619688046) (lf 9731907717)) (node (lf 4362280977) (lf 918817891968114712) (lf 9445669823322025230406) (lf 4362280977)) (node (lf 1564843) (lf 8264852999531353325596) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 698139315229851656) (lf 1810635) (lf 1810635))) (node (node (lf 87420906365067) (lf 3449251) (lf 6789140486433576091660) (lf 87420906365067)) (node (lf 828759099600830600) (lf 1080969474624847936) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295867593) (lf 94568603549726) (lf 14295867593) (lf 14295867593)) (node (lf 1892581) (lf 747682759824424974) (lf 1892581) (lf 1892581))) (node (node (lf 15944596496403) (lf 3408183) (lf 7674674278363839266836) (lf 15944596496403)) (node (lf 35737416622125) (lf 7379472327789397770256) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432077) (lf 109962706092076) (lf 14027432077) (lf 14027432077)) (node (lf 7449976939) (lf 792723704772952100) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1409392645) (lf 132507191877809) (lf 1130517868967493702) (lf 1409392645)) (node (lf 12416393367) (lf 3309943) (lf 8781713118765142343716) (lf 12416393367)) (node (lf 105015642742935) (lf 7379481339386699038744) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672326) (lf 8855337980866691924032) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 13624270987) (lf 2007225) (lf 7674512142180183867400) (lf 13624270987)) (node (lf 10773348927598900822020) (lf 963856087936163868) (lf 9445804952201567518828) (lf 10773348927598900822020)) (node (lf 4094009373) (lf 7895990175650529263644) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 936833943771676680) (lf 6510321693) (lf 6510321693))) (node (node (lf 6420178585566483398790) (lf 3293455) (lf 6125057700878335901710) (lf 6420178585566483398790)) (node (lf 26941055082509) (lf 15033172035) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503794375) (lf 7527136360068471586846) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 1107970730014720014) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670547) (lf 3408193) (lf 8560027923010472411158) (lf 117108525670547)) (node (lf 97318524526737) (lf 7084369458605781860368) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040845511) (lf 8855256906177794457646) (lf 16040845511) (lf 16040845511)) (node (lf 132507057823917) (lf 1098968479434702884) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 2617319431) (lf 16577896691) (lf 1130531063778312272) (lf 2617319431)) (node (lf 121506572181645) (lf 734173610343907344) (lf 8707691961886615994416) (lf 121506572181645)) (node (lf 1405158271937314840) (lf 8855256894083166552088) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804116066455) (lf 123158187999296) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 81000834017453136398098436) (lf 141304358953199) (lf 7305658325498614562824) (lf 81000834017453136398098436)) (node (lf 10847144907794593103878) (lf 10940039198) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228243487) (lf 9371765730346996776988) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 1130484879725854732) (lf 6376054815) (lf 6376054815))) (node (node (lf 5435957261) (lf 3440927) (lf 9076590795872761413646) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 8264825971336519286800) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 8855401012569777553438) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986864231) (lf 1044920335634071572) (lf 7986864231) (lf 7986864231))) (node (node (lf 1237015) (lf 3490125) (lf 9445561710542689075222) (lf 1237015)) (node (lf 16174686353) (lf 8855337954478412857360) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418129) (lf 8855446057362144362542) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584177088541573166) (lf 1130533259983028262) (lf 13503584177088541573166) (lf 13503584177088541573166)))) (node (node (node (lf 13355901063) (lf 69826975031351) (lf 1108013062084804712) (lf 13355901063)) (node (lf 2080612377) (lf 10939924496) (lf 9445831940813982957616) (lf 2080612377)) (node (lf 12416622745) (lf 7822338305145354944536) (lf 12416622745) (lf 12416622745)) (node (lf 15101141145) (lf 123159530176596) (lf 15101141145) (lf 15101141145))) (node (node (lf 112711552966797) (lf 141304358904001) (lf 9076734907762302648328) (lf 112711552966797)) (node (lf 12416589991) (lf 1008901984982138926) (lf 12416589991) (lf 12416589991)) (node (lf 4362543153) (lf 112160655638556) (lf 4362543153) (lf 4362543153)) (node (lf 12987084341976450695248) (lf 1044920335097200652) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 792713258540826760) (lf 3326247) (lf 8559964871516177481748) (lf 792713258540826760)) (node (lf 91277957943850287122169870) (lf 6346391609265000529936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 7527082324569524437036) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 1130504671606538262) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171548823) (lf 3318163) (lf 6789194542823244169252) (lf 118208171548823)) (node (lf 64324987412517) (lf 6715317487938654404632) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206673) (lf 105565196386356) (lf 15101206673) (lf 15101206673)) (node (lf 1974385) (lf 1044931880975925296) (lf 1974385) (lf 1974385))))) (node (node (node (node (lf 1335429) (lf 111225344864161882050265136) (lf 1130531062167699512) (lf 1335429)) (node (lf 1677910025) (lf 3342703) (lf 9445624768634053771300) (lf 1677910025)) (node (lf 31339772796967) (lf 8855148807692109463576) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 8855337975369133785142) (lf 1745107) (lf 1745107))) (node (node (lf 10268844169) (lf 16577896633) (lf 1130538762775740532) (lf 10268844169)) (node (lf 10625612833327407104016) (lf 1080947480969371672) (lf 8707908152260916215888) (lf 10625612833327407104016)) (node (lf 1466523) (lf 6715389547731715719196) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 738675560167014408) (lf 1827019) (lf 1827019))) (node (node (lf 96216999387271) (lf 3211529) (lf 7674638245168773726220) (lf 96216999387271)) (node (lf 1044936280432230536) (lf 13422362691) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15369609349) (lf 6715425577628246376478) (lf 15369609349) (lf 15369609349)) (node (lf 1925351) (lf 828740400520060942) (lf 1925351) (lf 1925351))) (node (node (lf 29139004497941) (lf 3178809) (lf 8560181044298291658772) (lf 29139004497941)) (node (lf 62126769446959) (lf 94567664025616) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480269) (lf 117659287601196) (lf 15906480269) (lf 15906480269)) (node (lf 9224444023324234301610) (lf 891802890870751259) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 10000343173) (lf 141303419347121) (lf 1062958370958917659) (lf 10000343173)) (node (lf 828746454143238280) (lf 3219847) (lf 8707655927592038826022) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 95667712540696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248573974) (lf 7896125303430559924288) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 24740152582155) (lf 1908921) (lf 6124994647185017716744) (lf 24740152582155)) (node (lf 12148056197) (lf 10469531676) (lf 12148056197) (lf 12148056197)) (node (lf 12685058221) (lf 9371729701549977747484) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 1062934733338279944) (lf 15101305045) (lf 15101305045))) (node (node (lf 26939175854093) (lf 3277077) (lf 7674584203072756809742) (lf 26939175854093)) (node (lf 90671650296583557193433100) (lf 17046986878) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575462789254) (lf 105563719991326) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638241445) (lf 1130485979774369812) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525703317) (lf 3547567) (lf 9076536757075279380502) (lf 117108525703317)) (node (lf 16174686383) (lf 100065222246416) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065159878) (lf 7896071250339426730030) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1080994218402152620) (lf 1153011674963247140) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 4764852231) (lf 9224480056519836713138) (lf 1130534362313244752) (lf 4764852231)) (node (lf 990895282651873420) (lf 810737552788455440) (lf 8560226095687728234544) (lf 990895282651873420)) (node (lf 12416639157) (lf 7822284261949826400280) (lf 12416639157) (lf 12416639157)) (node (lf 14430150809) (lf 8855355999663247949896) (lf 14430150809) (lf 14430150809))) (node (node (lf 95118293049483) (lf 9445881521099734106302) (lf 8781442887394336833544) (lf 95118293049483)) (node (lf 11745419399) (lf 783720897659125804) (lf 11745419399) (lf 11745419399)) (node (lf 12953575599) (lf 7896071240443822080028) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 747682759690207244) (lf 15101321375) (lf 15101321375))) (node (node (lf 44533509398537) (lf 3277089) (lf 8560226076996030562318) (lf 44533509398537)) (node (lf 8707709976289488437388) (lf 5829873768000938803216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712329) (lf 123155906297886) (lf 1712329) (lf 1712329)) (node (lf 7986798631) (lf 1130533258775068692) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447000599) (lf 3342673) (lf 8707800033984021921814) (lf 47832447000599)) (node (lf 3691421747) (lf 112159850332176) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632368042000) (lf 139649654702126) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140203907735783) (lf 1130537658029604902) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 40133852274697) (lf 13798732086115580952630) (lf 1130534364192292972) (lf 40133852274697)) (node (lf 2080579601) (lf 734172511369134104) (lf 8707800052675719594040) (lf 2080579601)) (node (lf 1515673) (lf 116558433779736) (lf 1515673) (lf 1515673)) (node (lf 778333) (lf 9371954913417183887446) (lf 778333) (lf 778333))) (node (node (lf 7527046286980976582794) (lf 17248821441) (lf 9076842994153359736840) (lf 7527046286980976582794)) (node (lf 15637880999) (lf 819754099167117364) (lf 15637880999) (lf 15637880999)) (node (lf 96718788228421268288241712) (lf 8855392004271011168284) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17248821457) (lf 1071941932861472780) (lf 17248821457) (lf 17248821457))) (node (node (lf 936845489248256136) (lf 3506477) (lf 6493992585651732906004) (lf 936845489248256136)) (node (lf 131403519221903) (lf 7379409277394614468624) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 98967589650476) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040712) (lf 1130517865746268182) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615985488019) (lf 3490145) (lf 8707655926492527198244) (lf 100615985488019)) (node (lf 64324987297813) (lf 7822122132363240767512) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579089) (lf 112162266251316) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084202601) (lf 1062946277337956400) (lf 70926084202601) (lf 70926084202601)))))) (node (node (node (node (node (lf 90117) (lf 62129856716849) (lf 1130537658700693552) (lf 90117)) (node (lf 118209782210711) (lf 3178857) (lf 7305739405685070168100) (lf 118209782210711)) (node (lf 134702591025317) (lf 9371648634557661675544) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933395) (lf 9372026952319524274228) (lf 5704933395) (lf 5704933395))) (node (node (lf 9740205143287027277828) (lf 17114783959) (lf 1108015261108060268) (lf 9740205143287027277828)) (node (lf 6510092319) (lf 783709902542848024) (lf 8781695115361749106744) (lf 6510092319)) (node (lf 94905178124558540946620442) (lf 123155503644696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 139654083887216) (lf 680011) (lf 680011))) (node (node (lf 25840603750411) (lf 3195139) (lf 9445804897225986129928) (lf 25840603750411)) (node (lf 12416491657) (lf 864791188510081078) (lf 12416491657) (lf 12416491657)) (node (lf 1153027620231151800) (lf 9371909845535072895004) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827459) (lf 1130538755796418572) (lf 827459) (lf 827459))) (node (node (lf 10134659219) (lf 3457327) (lf 8781388850795878055956) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 8855148803294062952464) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285802504204) (lf 7822284272944942678060) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1908967) (lf 1071941933532561430) (lf 1908967) (lf 1908967)))) (node (node (node (lf 1335435) (lf 132507192107217) (lf 1098979474550980664) (lf 1335435)) (node (lf 31337759285257) (lf 3195253) (lf 9076734923155465437220) (lf 31337759285257)) (node (lf 65424633159703) (lf 7084324427007554584600) (lf 65424633159703) (lf 65424633159703)) (node (lf 1745045) (lf 8265105215404137693238) (lf 1745045) (lf 1745045))) (node (node (lf 1138699) (lf 16577798329) (lf 7674476113383164837896) (lf 1138699)) (node (lf 1368227) (lf 774708756574732316) (lf 9076861048134287851600) (lf 1368227)) (node (lf 9224227824150015983770) (lf 8264916049926136627228) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 1130500272620437512) (lf 1728667) (lf 1728667))) (node (node (lf 96217938911371) (lf 3522827) (lf 7674737324360576057356) (lf 96217938911371)) (node (lf 11611234443) (lf 1144026463994478659) (lf 11611234443) (lf 11611234443)) (node (lf 125358554316932) (lf 98966650126366) (lf 125358554316932) (lf 125358554316932)) (node (lf 1990819) (lf 1130517865209397262) (lf 1990819) (lf 1990819))) (node (node (lf 83418980840616371656237074) (lf 3391803) (lf 9076861015148939018260) (lf 83418980840616371656237074)) (node (lf 62126769446929) (lf 8855220860888101011472) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966988999) (lf 7527082325669036064814) (lf 14966988999) (lf 14966988999)) (node (lf 110016382146554406048989228) (lf 1130517866685792292) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 1155205) (lf 9445818464107210014928) (lf 1130537660177088582) (lf 1155205)) (node (lf 1286299) (lf 3441023) (lf 8781587019075087368230) (lf 1286299)) (node (lf 35737953558581) (lf 7896017195049270280216) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038151) (lf 8855392024062220468288) (lf 14967038151) (lf 14967038151))) (node (node (lf 42333143965709) (lf 2056427) (lf 8707538817509052563464) (lf 42333143965709)) (node (lf 125905692565637) (lf 819744752982736926) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592311) (lf 8264952078723155656732) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 1130537656016338952) (lf 14832738461) (lf 14832738461))) (node (node (lf 3288473615) (lf 3375389) (lf 6494001589552452780046) (lf 3288473615)) (node (lf 103915728511141) (lf 6420151563962208682000) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874249) (lf 7822338308443889827870) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 792718756500865044) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136348821) (lf 3293511) (lf 7674638250666331865110) (lf 117110136348821)) (node (lf 11879686289) (lf 8855301925681393827856) (lf 11879686289) (lf 11879686289)) (node (lf 1071978770662473870) (lf 8855337970971087274030) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1957999) (lf 891803996086911014) (lf 1957999) (lf 1957999)))) (node (node (node (lf 10134560903) (lf 16443662549) (lf 1153059507275825232) (lf 10134560903)) (node (lf 105014031999119) (lf 918813493921603600) (lf 8707908134668730171440) (lf 105014031999119)) (node (lf 1515703) (lf 9371810764144247308312) (lf 1515703) (lf 1515703)) (node (lf 14430052505) (lf 131954818023496) (lf 14430052505) (lf 14430052505))) (node (node (lf 112709673787525) (lf 70927023743073) (lf 8707691939896383438856) (lf 112709673787525)) (node (lf 100617059360903) (lf 1080958479508570156) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325175) (lf 8855337961075482624028) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 828747552983023628) (lf 1826975) (lf 1826975))) (node (node (lf 97316511015049) (lf 3309861) (lf 8707908115977032499214) (lf 97316511015049)) (node (lf 61027123601455) (lf 7084252365015470014480) (lf 61027123601455) (lf 61027123601455)) (node (lf 15638012041) (lf 6715398563727063498796) (lf 15638012041) (lf 15638012041)) (node (lf 15638257831) (lf 1130538756333289492) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517546404981246148614) (lf 3359063) (lf 6494001601647080685604) (lf 84023517546404981246148614)) (node (lf 16308953267) (lf 123154966773776) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 100067638165556) (lf 15101206733) (lf 15101206733)) (node (lf 17114718443) (lf 828759098861748272) (lf 17114718443) (lf 17114718443))))) (node (node (node (node (lf 548871) (lf 70926084186161) (lf 1153059505128341552) (lf 548871)) (node (lf 7896026202252887867526) (lf 3309929) (lf 8781478931584518651940) (lf 7896026202252887867526)) (node (lf 6936804533563976614036) (lf 6715326495137909162008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 7822284278442500816950) (lf 16309215443) (lf 16309215443))) (node (node (lf 10268778631) (lf 16577650871) (lf 1153051255569866860) (lf 10268778631)) (node (lf 4362313745) (lf 864774695835664408) (lf 9445804923614265196600) (lf 4362313745)) (node (lf 1548443) (lf 6346391615862070296604) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 1130480481410842632) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9961448974183116652550) (lf 3293443) (lf 7674512144379207122956) (lf 9961448974183116652550)) (node (lf 15637881009) (lf 963875879145463872) (lf 15637881009) (lf 15637881009)) (node (lf 581699) (lf 131951865233436) (lf 581699) (lf 581699)) (node (lf 843843) (lf 698140415144149006) (lf 843843) (lf 843843))) (node (node (lf 14161207443) (lf 3309873) (lf 8707655917696434176020) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 6641602564839673528336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980237) (lf 105564659515436) (lf 13758980237) (lf 13758980237)) (node (lf 1974505) (lf 1153059503383511062) (lf 1974505) (lf 1974505)))) (node (node (node (lf 872488965) (lf 132507192074417) (lf 1153059505665212472) (lf 872488965)) (node (lf 10268893333) (lf 3211639) (lf 9003056033251550101540) (lf 10268893333)) (node (lf 101717107859607) (lf 94568200896536) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443416725) (lf 139650191573046) (lf 16443416725) (lf 16443416725))) (node (node (lf 11476770955) (lf 17248985273) (lf 5534689829625983565832) (lf 11476770955)) (node (lf 10773132750418740527108) (lf 864780749122306076) (lf 9003074085033454960744) (lf 10773132750418740527108)) (node (lf 4362575901) (lf 6715398554930970476572) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 891787497707888648) (lf 1810525) (lf 1810525))) (node (node (lf 10671480967) (lf 3260685) (lf 6051198666989325418510) (lf 10671480967)) (node (lf 8633859947400709554314) (lf 14362001475) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 8264961087021922041886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 1071941932995690510) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516071190675) (lf 3522875) (lf 6789140491931134230550) (lf 99516071190675)) (node (lf 11216124835161333661712) (lf 7527082309176361648144) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040681671) (lf 7822239238048180518958) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873069) (lf 1062939680268189732) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1105927) (lf 9445818463007429755056) (lf 1153030366660919366) (lf 1105927)) (node (lf 1286173) (lf 734170311808974864) (lf 9445795906519405789222) (lf 1286173)) (node (lf 1405158271937331252) (lf 7084369463003828371480) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16577650839) (lf 117660629778496) (lf 16577650839) (lf 16577650839))) (node (node (lf 80999653353768227677749252) (lf 115457138711704186634616894) (lf 7674584199774221926408) (lf 80999653353768227677749252)) (node (lf 56628540203047) (lf 963857187447791646) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 7822239228152575868956) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 1153059502443986952) (lf 8523620447) (lf 8523620447))) (node (node (lf 26939175837705) (lf 3490077) (lf 8560081961807954444302) (lf 26939175837705)) (node (lf 130304007577741) (lf 7379382255796850196496) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012103) (lf 8855392005370522796062) (lf 15638012103) (lf 15638012103)) (node (lf 7986815079) (lf 1130512368053829652) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822230218758660702340) (lf 3391821) (lf 7305739397988488773654) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 7822320286348798918672) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535388905489) (lf 116559910174766) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584177088541573222) (lf 1044926383417786406) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 11208351879) (lf 1103514964915290292) (lf 1130534363923857512) (lf 11208351879)) (node (lf 999903581552459926) (lf 1008885487811190800) (lf 9076861030542101807152) (lf 999903581552459926)) (node (lf 12953526453) (lf 8855337958876459368472) (lf 12953526453) (lf 12953526453)) (node (lf 1745097) (lf 123158993305676) (lf 1745097) (lf 1745097))) (node (node (lf 95118293049477) (lf 17249067249) (lf 8560226073697495678984) (lf 95118293049477)) (node (lf 12416508069) (lf 864786796906020910) (lf 12416508069) (lf 12416508069)) (node (lf 9371810785588483047582) (lf 7896125283639350624284) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510321745) (lf 1130512367516958732) (lf 6510321745) (lf 6510321745))) (node (node (lf 114908697043081) (lf 3227943) (lf 6789077440436839301140) (lf 114908697043081)) (node (lf 61026049777679) (lf 8855139796094808195088) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 8855220876281263800364) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1130494776001740822) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879251) (lf 3359067) (lf 8560036937906308562980) (lf 118207768879251)) (node (lf 31339638579237) (lf 6346382606463792283672) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 7896071253637961613364) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452463) (lf 1130512369932877872) (lf 140203773452463) (lf 140203773452463))))) (node (node (node (node (lf 1106053) (lf 62129454063665) (lf 936849882931986459) (lf 1106053)) (node (lf 1677910037) (lf 3162479) (lf 8707755005684329529380) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 7822131139562495524888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 105565330604086) (lf 1744981) (lf 1744981))) (node (node (lf 110510650499205) (lf 17249001717) (lf 1130538762373087342) (lf 110510650499205)) (node (lf 6509764625) (lf 963853888912908312) (lf 8707908146763358076998) (lf 6509764625)) (node (lf 1564827) (lf 8855148809891132719132) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 1130484879457419272) (lf 2056413) (lf 2056413))) (node (node (lf 96216999387275) (lf 3482023) (lf 7305649320498383061004) (lf 96216999387275)) (node (lf 1044936280432230564) (lf 12886237248) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15369609417) (lf 7895990176750040891422) (lf 15369609417) (lf 15369609417)) (node (lf 1925349) (lf 1130494775464869902) (lf 1925349) (lf 1925349))) (node (node (lf 29139004465171) (lf 3424567) (lf 8560117993903508357140) (lf 29139004465171)) (node (lf 26941189365777) (lf 7527046280379342618640) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323533) (lf 8265060173910305767468) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 1130500274499485732) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 2483134469) (lf 141303419347177) (lf 1044943972181000219) (lf 2483134469)) (node (lf 10268876937) (lf 3342711) (lf 9076861023945032040484) (lf 10268876937)) (node (lf 135801968320663) (lf 7822203197156533583896) (lf 135801968320663) (lf 135801968320663)) (node (lf 12617996332616565440534) (lf 109964048269376) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 7453250302387237781643) (lf 2105577) (lf 8559955857719852957704) (lf 7453250302387237781643)) (node (lf 12148121765) (lf 1008895937198424092) (lf 9076897092324469669996) (lf 12148121765)) (node (lf 12953559221) (lf 8264925057125391384604) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 1130517864806744072) (lf 6241820749) (lf 6241820749))) (node (node (lf 1187857) (lf 3326223) (lf 6493992582353198022670) (lf 1187857)) (node (lf 59926672416805) (lf 1144037459110920259) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512007) (lf 7896071241543333707806) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 1130538755930636302) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283283) (lf 3473729) (lf 8707601875600417259542) (lf 117110136283283)) (node (lf 132503030849709) (lf 7379517363785671557136) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966907023) (lf 100067235512366) (lf 14966907023) (lf 14966907023)) (node (lf 132507057627309) (lf 1130537657895387172) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 4764803079) (lf 16443662547) (lf 1062963871671484496) (lf 4764803079)) (node (lf 846763051944411276) (lf 774708755769425936) (lf 9002839867066505691184) (lf 846763051944411276)) (node (lf 106115288719541) (lf 100065759117336) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 131954281152576) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 86321394720907) (lf 141304358887615) (lf 8707610875103090622472) (lf 86321394720907)) (node (lf 10847144912192639614982) (lf 10603749406) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341871) (lf 7379562406379015110684) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 698140415009931276) (lf 8523603999) (lf 8523603999))) (node (node (lf 44533509398541) (lf 3473695) (lf 9445525677347623534606) (lf 44533509398541)) (node (lf 8707655931444491223180) (lf 8855121781696298680336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012103) (lf 117658348077086) (lf 15638012103) (lf 15638012103)) (node (lf 7449927751) (lf 1130531059751780372) (lf 7449927751) (lf 7449927751))) (node (node (lf 17044108140563) (lf 3539277) (lf 7674737329858134196246) (lf 17044108140563)) (node (lf 132504104607889) (lf 109960827043856) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192777) (lf 123156980039726) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541540398) (lf 1071947981182058534) (lf 13503584177088541540398) (lf 13503584177088541540398)))) (node (node (node (lf 13356032135) (lf 13798732086116386390102) (lf 1130538761970434152) (lf 13356032135)) (node (lf 2080612369) (lf 9664225296) (lf 9445840948013237714992) (lf 2080612369)) (node (lf 12953526425) (lf 112160387203096) (lf 12953526425) (lf 12953526425)) (node (lf 1843353) (lf 131955623329876) (lf 1843353) (lf 1843353))) (node (node (lf 6346382602072256233604) (lf 141304358772929) (lf 9445669789237164769288) (lf 6346382602072256233604)) (node (lf 11879637129) (lf 1080959579020197934) (lf 11879637129) (lf 11879637129)) (node (lf 70922862534705) (lf 9371864809538799108124) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101321425) (lf 1130531059214909452) (lf 15101321425) (lf 15101321425))) (node (node (lf 936828446616682632) (lf 3375405) (lf 8707538824106122330132) (lf 936828446616682632)) (node (lf 97318524510375) (lf 6420178585559972954128) (lf 97318524510375) (lf 97318524510375)) (node (lf 1925323) (lf 7822230229749414133804) (lf 1925323) (lf 1925323)) (node (lf 1908841) (lf 891797948437413910) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834823) (lf 3375457) (lf 7305703376888051138596) (lf 100615582834823)) (node (lf 31339638464533) (lf 7084252369413516525592) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948497) (lf 7896107282434980642868) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946281) (lf 1130531061630828592) (lf 62129856946281) (lf 62129856946281))))) (node (node (node (node (lf 1138823) (lf 111225898279995991998988336) (lf 1062950677531951160) (lf 1138823)) (node (lf 3825410071) (lf 3375473) (lf 8560226089090658467876) (lf 3825410071)) (node (lf 31339772698647) (lf 86871619387416) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416787) (lf 109963377180726) (lf 16443416787) (lf 16443416787))) (node (node (lf 110511187435657) (lf 17249001705) (lf 1153059509691744372) (lf 110511187435657)) (node (lf 10625756948515482959888) (lf 10939990040) (lf 8781695128555888640080) (lf 10625756948515482959888)) (node (lf 2056371) (lf 7379472334386467536924) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 1130493675550572552) (lf 2056415) (lf 2056415))) (node (node (lf 9731956871) (lf 3227913) (lf 8707655913298387664908) (lf 9731956871)) (node (lf 1044936280432214152) (lf 954875276826345539) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 125358554317000) (lf 7084360459103108497438) (lf 125358554317000) (lf 125358554317000)) (node (lf 1990887) (lf 1130504671069667342) (lf 1990887) (lf 1990887))) (node (node (lf 46731190542357) (lf 3211577) (lf 8707754996888236507156) (lf 46731190542357)) (node (lf 62125695688721) (lf 6715398548333900709904) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898132620) (lf 123156845821996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 891802896575283236) (lf 1941613) (lf 1941613)))) (node (node (node (lf 11074084997) (lf 132507057660081) (lf 1062958374113345606) (lf 11074084997)) (node (lf 1269787) (lf 3416479) (lf 9076590809066900946982) (lf 1269787)) (node (lf 9076626847213796245654) (lf 9371729699350954491928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 8855355995265201438784) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 24740957888523) (lf 1153056760913526968) (lf 6789077433839769534472) (lf 24740957888523)) (node (lf 15369412773) (lf 1144000075715338268) (lf 15369412773) (lf 15369412773)) (node (lf 12685058205) (lf 6715425576528734748700) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 1130533257969762312) (lf 15101305037) (lf 15101305037))) (node (node (lf 44531361898509) (lf 3162391) (lf 8560027918612425900046) (lf 44531361898509)) (node (lf 90673421238059478307651620) (lf 17046683715) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 7896107270340352737310) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 738675560972320788) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516071190661) (lf 3162439) (lf 9445471638550141501462) (lf 99516071190661)) (node (lf 106114751783057) (lf 7379562399781945344016) (lf 106114751783057) (lf 106114751783057)) (node (lf 999913480043151502) (lf 8265006131814288850990) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8855504637150434525356) (lf 1153059504323035172) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 2617434119) (lf 2007157) (lf 1098992668690514000) (lf 2617434119)) (node (lf 8117414155484147122316) (lf 819744752043212816) (lf 8707800048277673082928) (lf 8117414155484147122316)) (node (lf 12953526455) (lf 7896071238244798824472) (lf 12953526455) (lf 12953526455)) (node (lf 15101255881) (lf 112163608428616) (lf 15101255881) (lf 15101255881))) (node (node (lf 112710479093899) (lf 9445881521099733975230) (lf 9445525674049088651272) (lf 112710479093899)) (node (lf 15503581351) (lf 810742501865848876) (lf 15503581351) (lf 15503581351)) (node (lf 12953575583) (lf 8265006121918684200988) (lf 12953575583) (lf 12953575583)) (node (lf 1827031) (lf 1130494775330652172) (lf 1827031) (lf 1827031))) (node (node (lf 5436219409) (lf 3178789) (lf 8707800029585975410702) (lf 5436219409)) (node (lf 1433647) (lf 6346382602065745772560) (lf 1433647) (lf 1433647)) (node (lf 15638077641) (lf 9371954882630858309662) (lf 15638077641) (lf 15638077641)) (node (lf 6912794663) (lf 1071941933398343700) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650327059) (lf 3375445) (lf 9445669796933746163734) (lf 30238650327059)) (node (lf 12282405043) (lf 116557896908816) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226405969936) (lf 7084369478396991160372) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194343) (lf 1107976778201088038) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 9739988966106397196292) (lf 17114783987) (lf 1099008061853302892) (lf 9739988966106397196292)) (node (lf 4362330137) (lf 702645109250031640) (lf 8781587028970692018232) (lf 4362330137)) (node (lf 499763) (lf 8265105198911463276568) (lf 499763) (lf 499763)) (node (lf 761931) (lf 131955757547606) (lf 761931) (lf 761931))) (node (node (lf 7527046286980775231620) (lf 141303419248833) (lf 8781713103371979554824) (lf 7527046286980775231620)) (node (lf 15637733513) (lf 900818892459933748) (lf 15637733513) (lf 15637733513)) (node (lf 141300197744817) (lf 116558702215196) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942032) (lf 1130534357749841932) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 936845489248239752) (lf 3522861) (lf 6789140490831622602772) (lf 936845489248239752)) (node (lf 131403384971407) (lf 7526983229984559317008) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285802504266) (lf 9371756731943835041836) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1621353597059760200) (lf 1044920335768289302) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118208171532435) (lf 3514795) (lf 8781442902787499622436) (lf 118208171532435)) (node (lf 93089501971846011145191444) (lf 7895909108658213191704) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353681) (lf 8265096207105371308084) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 1130533260654116912) (lf 62129856913489) (lf 62129856913489)))))) (node (node (node (node (node (lf 155653) (lf 70926084186217) (lf 1107982275759226928) (lf 155653)) (node (lf 6715326495144419672198) (lf 3211625) (lf 7674674287159932289060) (lf 6715326495144419672198)) (node (lf 134702591025301) (lf 6346391613663047041048) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 139650057355316) (lf 14430150867) (lf 14430150867))) (node (node (lf 84122371432583) (lf 17114783927) (lf 1108015258960576620) (lf 84122371432583)) (node (lf 1946361873) (lf 810731500307120152) (lf 8781713129760258621496) (lf 1946361873)) (node (lf 1564861) (lf 131951596797976) (lf 1564861) (lf 1564861)) (node (lf 679963) (lf 129752774959212) (lf 679963) (lf 679963))) (node (node (lf 25840603750407) (lf 3219847) (lf 6051171644292049518604) (lf 25840603750407)) (node (lf 15637880997) (lf 1008906383028650038) (lf 15637880997) (lf 15637880997)) (node (lf 1153027620231151792) (lf 8855446047466539712540) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 827427) (lf 1153006726154289164) (lf 827427) (lf 827427))) (node (node (lf 12013707411) (lf 3178801) (lf 9076536755975767752724) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 86871082516496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432139) (lf 7896071249239915102252) (lf 14027432139) (lf 14027432139)) (node (lf 16175145189) (lf 1130534358420930582) (lf 16175145189) (lf 16175145189)))) (node (node (node (lf 1335443) (lf 132507192107185) (lf 1130537659237564472) (lf 1335443)) (node (lf 3825410057) (lf 3277173) (lf 9445669804630327558180) (lf 3825410057)) (node (lf 93694038668630720082395158) (lf 7379472332187444281368) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443416725) (lf 117659958689846) (lf 16443416725) (lf 16443416725))) (node (node (lf 1006739467) (lf 2023609) (lf 8559919828922833928200) (lf 1006739467)) (node (lf 1400995) (lf 783715955829489692) (lf 9445795929609149972560) (lf 1400995)) (node (lf 1548349) (lf 8855211860285916020764) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 828737101985177608) (lf 2056395) (lf 2056395))) (node (node (lf 10671480971) (lf 3178765) (lf 8707800028486463782924) (lf 10671480971)) (node (lf 15772000427) (lf 14227767363) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 7084369466302363254814) (lf 1630279) (lf 1630279)) (node (lf 1089999768121016482) (lf 1044920335231418382) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 83418980840614172431630340) (lf 3440955) (lf 9445795896623801139220) (lf 83418980840614172431630340)) (node (lf 11215908654132681342992) (lf 95667175669776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040730823) (lf 98967723868206) (lf 16040730823) (lf 16040730823)) (node (lf 13429734148749316948012) (lf 1044925283906158628) (lf 13429734148749316948012) (lf 13429734148749316948012)))) (node (node (node (lf 11074183301) (lf 9445818464107210014896) (lf 1107994370387132486) (lf 11074183301)) (node (lf 1302683) (lf 3473791) (lf 9445669805729839185958) (lf 1302683)) (node (lf 31339772813337) (lf 8264952076524132401176) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038103) (lf 116561118134336) (lf 14967038103) (lf 14967038103))) (node (node (lf 42334217707533) (lf 2089087) (lf 9076473698983914684424) (lf 42334217707533)) (node (lf 8412526040113556504708) (lf 819741998096760862) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 98966515908636) (lf 4362592303) (lf 4362592303)) (node (lf 1008927826794610844) (lf 1107970729612066824) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 5435957263) (lf 3391773) (lf 7674593210272011567118) (lf 5435957263)) (node (lf 97318390243469) (lf 6641512492847125954576) (lf 97318390243469) (lf 97318390243469)) (node (lf 1477224663142154248) (lf 7896125284738862252062) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1876133) (lf 1130500273425743892) (lf 1876133) (lf 1876133))) (node (node (lf 6641530511650192507012) (lf 3342663) (lf 8707655918795945803798) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 105562780467216) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 109962840309806) (lf 1712209) (lf 1712209)) (node (lf 69826572574823) (lf 1130512369261789222) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 11208302727) (lf 16443662517) (lf 1062977065811017832) (lf 11208302727)) (node (lf 122606218043535) (lf 954842291477438480) (lf 8781695110963702595632) (lf 122606218043535)) (node (lf 12416639129) (lf 7822320290746845429784) (lf 12416639129) (lf 12416639129)) (node (lf 1761433) (lf 139651399532616) (lf 1761433) (lf 1761433))) (node (node (lf 95118293082253) (lf 70927023743041) (lf 9445561702846107680776) (lf 95118293082253)) (node (lf 127005875364007) (lf 11544059948) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 109961632350236) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 1130504670935449612) (lf 17114587295) (lf 17114587295))) (node (node (lf 114908697059465) (lf 3326245) (lf 9076861011850404134926) (lf 114908697059465)) (node (lf 61026184060943) (lf 7379400270195359711248) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638077641) (lf 7084333445201925619756) (lf 15638077641) (lf 15638077641)) (node (lf 16577847527) (lf 1153059503249293332) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546408279848181766) (lf 3408215) (lf 6789149506826970382372) (lf 84023517546408279848181766)) (node (lf 16308920467) (lf 131951059927056) (lf 16308920467) (lf 16308920467)) (node (lf 16174948557) (lf 7379562419573154644020) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485231) (lf 828759096714264624) (lf 140203773485231) (lf 140203773485231))))) (node (node (node (node (lf 155659) (lf 62129722499121) (lf 891813885987192859) (lf 155659)) (node (lf 7896026205551489900678) (lf 3342697) (lf 9445561718239270469668) (lf 7896026205551489900678)) (node (lf 9002857885867424759972) (lf 7084261376612771282968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 7896071254737473241142) (lf 14430134419) (lf 14430134419))) (node (node (lf 110511187370119) (lf 140204310421719) (lf 1153059509154873452) (lf 110511187370119)) (node (lf 6509797393) (lf 900803493189935128) (lf 8707800060372300988486) (lf 6509797393)) (node (lf 2056381) (lf 7084261378811794538524) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 698136016694919176) (lf 1827037) (lf 1827037))) (node (node (lf 9961448981879765196806) (lf 3326211) (lf 8707529812508821061644) (lf 9961448981879765196806)) (node (lf 15637815433) (lf 1008911880586788928) (lf 15637815433) (lf 15637815433)) (node (lf 614467) (lf 139648446742556) (lf 614467) (lf 614467)) (node (lf 876611) (lf 1130485979371716622) (lf 876611) (lf 876611))) (node (node (lf 7748434236364146507923) (lf 3391797) (lf 9002803822876323872788) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 6715389541134645952528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832771277) (lf 9371810775139363586092) (lf 14832771277) (lf 14832771277)) (node (lf 16175145161) (lf 747687708499165220) (lf 16175145161) (lf 16175145161)))) (node (node (node (lf 1409359877) (lf 141303419363537) (lf 936857579513495579) (lf 1409359877)) (node (lf 101715094462601) (lf 3252619) (lf 9076843009546522525732) (lf 101715094462601)) (node (lf 135802102669463) (lf 6715398552731947221016) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 7527172407557188288576) (lf 1761367) (lf 1761367))) (node (node (lf 13624254603) (lf 2007273) (lf 6789068426640514777096) (lf 13624254603)) (node (lf 10773348927599370608674) (lf 864776894858919964) (lf 9076861061328427384936) (lf 10773348927599370608674)) (node (lf 4094074925) (lf 7527055294175667142684) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 891797947497889800) (lf 6510321749) (lf 6510321749))) (node (node (lf 11745222791) (lf 3162383) (lf 6051207674188580175886) (lf 11745222791)) (node (lf 1417261) (lf 15033172003) (lf 1417261) (lf 1417261)) (node (lf 12027736550504384708614) (lf 100066161770526) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 1130534357884059662) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235091) (lf 3350935) (lf 7305649325995941199894) (lf 117108257235091)) (node (lf 11879702701) (lf 7822230214356251344912) (lf 11879702701) (lf 11879702701)) (node (lf 13624729743) (lf 7896026214343152943150) (lf 13624729743) (lf 13624729743)) (node (lf 130307900154029) (lf 1130533259848810532) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1006706695) (lf 1990771) (lf 1153059506604736582) (lf 1006706695)) (node (lf 1946329101) (lf 734172510832263184) (lf 7305739412282139934768) (lf 1946329101)) (node (lf 1405154423445291032) (lf 7379517368183718068248) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 118211661586583) (lf 9371909865326282195008) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 81000833945388945089052676) (lf 115457138711704186097745982) (lf 8560027915313891016712) (lf 81000833945388945089052676)) (node (lf 10846928735012479320070) (lf 1008895937332641822) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228309023) (lf 7896026204447548293148) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 698136016963354636) (lf 6510338079) (lf 6510338079))) (node (node (lf 44531361882121) (lf 3359007) (lf 8707655914397899292686) (lf 44531361882121)) (node (lf 130303739076749) (lf 7526956208386795044880) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512009) (lf 116558836432926) (lf 13490512009) (lf 13490512009)) (node (lf 7047274567) (lf 936833944576983060) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957683957892) (lf 3440973) (lf 7674674279463350894614) (lf 7822230220957683957892)) (node (lf 12953460881) (lf 7896107262643771342864) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192781) (lf 9371900848231422787630) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834670) (lf 1130531060959739942) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 13355835527) (lf 2023543) (lf 1099005862830047336) (lf 13355835527)) (node (lf 999903581552459918) (lf 1080953530431176720) (lf 9445795912016963928112) (lf 999903581552459918)) (node (lf 12416622745) (lf 109961363914776) (lf 12416622745) (lf 12416622745)) (node (lf 1745049) (lf 131955086458956) (lf 1745049) (lf 1745049))) (node (node (lf 112710479093893) (lf 17249067233) (lf 8707800026287440527368) (lf 112710479093893)) (node (lf 11208532105) (lf 918829986595848227) (lf 11208532105) (lf 11208532105)) (node (lf 1581121) (lf 8265060165114212745244) (lf 1581121) (lf 1581121)) (node (lf 8657838173) (lf 936833944040112140) (lf 8657838173) (lf 8657838173))) (node (node (lf 114910844559501) (lf 3260711) (lf 7305586274501646270484) (lf 114910844559501)) (node (lf 91276186993368266130636814) (lf 85771570872336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5167996939) (lf 95669054717996) (lf 5167996939) (lf 5167996939)) (node (lf 16577781927) (lf 792718756635082774) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301511) (lf 3391835) (lf 8781397866791225835556) (lf 87421443301511)) (node (lf 31339638579221) (lf 6420169582758764707864) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027399313) (lf 8265006135112823734324) (lf 14027399313) (lf 14027399313)) (node (lf 17114718383) (lf 936845489918836784) (lf 17114718383) (lf 17114718383))))) (node (node (node (node (lf 1138821) (lf 70926083956785) (lf 936849887965347896) (lf 1138821)) (node (lf 13745439023113) (lf 3244399) (lf 9002902910864219226148) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 7895918115857467949080) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531287651155091538) (lf 9371810780636921724982) (lf 1531287651155091538) (lf 1531287651155091538))) (node (node (lf 10268778629) (lf 16577896681) (lf 1153052356893474926) (lf 10268778629)) (node (lf 6510092313) (lf 1008895936929988632) (lf 9076843028238220197958) (lf 6510092313)) (node (lf 2056383) (lf 86871887822876) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 698140414741495816) (lf 1810587) (lf 1810587))) (node (node (lf 9731956875) (lf 3547567) (lf 7674584201973245181964) (lf 9731956875)) (node (lf 1044931881714614408) (lf 12885450816) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758963845) (lf 8264925058224903012382) (lf 13758963845) (lf 13758963845)) (node (lf 1990885) (lf 792718756098211854) (lf 1990885) (lf 1990885))) (node (node (lf 46731190509587) (lf 3473719) (lf 8707691946493453205524) (lf 46731190509587)) (node (lf 62125695688749) (lf 7822194185559232315408) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906611405) (lf 112161729380396) (lf 15906611405) (lf 15906611405)) (node (lf 15906726091) (lf 828752501791981604) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 2483200005) (lf 132507057856721) (lf 1044943975603830854) (lf 2483200005)) (node (lf 12416393365) (lf 3449251) (lf 6789194543922755797030) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 8264925054926368129048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 9371846814931498893376) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 1155085) (lf 17248886969) (lf 8707529810309797806088) (lf 1155085)) (node (lf 11611185285) (lf 1008892084880957468) (lf 9445840980998586548332) (lf 11611185285)) (node (lf 12953559213) (lf 8855220867485170778140) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 1044920334828765192) (lf 6241820701) (lf 6241820701))) (node (node (lf 9346855575561) (lf 3424531) (lf 6789140487533087719438) (lf 9346855575561)) (node (lf 59926672416781) (lf 16107462768) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503909063) (lf 8265006123018195828766) (lf 15503909063) (lf 15503909063)) (node (lf 16443580645) (lf 1153059502846640142) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657349) (lf 3506497) (lf 8781388851895389683734) (lf 86321931657349)) (node (lf 12953460911) (lf 7527091316375616405520) (lf 12953460911) (lf 12953460911)) (node (lf 16040648847) (lf 7379562416274619760686) (lf 16040648847) (lf 16040648847)) (node (lf 130307497500845) (lf 1107975678689460260) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1543626759) (lf 16577880275) (lf 1130533262801600592) (lf 1543626759)) (node (lf 990878240020267148) (lf 774698305241579536) (lf 9076626843361478115376) (lf 990878240020267148)) (node (lf 12416639157) (lf 7379562404179991855128) (lf 12416639157) (lf 12416639157)) (node (lf 15101255893) (lf 9372026958916594040896) (lf 15101255893) (lf 15101255893))) (node (node (lf 95117487743115) (lf 140204310388927) (lf 7674638242969750470664) (lf 95117487743115)) (node (lf 88859811120685952352403462) (lf 783720896249823267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341855) (lf 7527136358968959959068) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 738675560435449868) (lf 1843423) (lf 1843423))) (node (node (lf 3288473609) (lf 3490079) (lf 7674674275065304383502) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 83572547584016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512009) (lf 9371909846634584522782) (lf 13490512009) (lf 13490512009)) (node (lf 7449927719) (lf 1062934734143586324) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238650343447) (lf 3178833) (lf 8560181045397803286550) (lf 30238650343447)) (node (lf 8855301943827497320592) (lf 9371846788543219826704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843385361) (lf 131953073193006) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735787) (lf 1130534359494672422) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 7305658333200028598407) (lf 13798732086116386258998) (lf 1153059508886437992) (lf 7305658333200028598407)) (node (lf 4362330141) (lf 1143993478645309456) (lf 7674737348549831868472) (lf 4362330141)) (node (lf 1581241) (lf 8265096191712208519192) (lf 1581241) (lf 1581241)) (node (lf 1646745) (lf 139652204838996) (lf 1646745) (lf 1646745))) (node (node (lf 7526974222789667537028) (lf 17248952545) (lf 8707908112678497615880) (lf 7526974222789667537028)) (node (lf 15637815463) (lf 11678277678) (lf 15637815463) (lf 15637815463)) (node (lf 8657575993) (lf 7896161312436369653788) (lf 8657575993) (lf 8657575993)) (node (lf 17248821471) (lf 1062934733606715404) (lf 17248821471) (lf 17248821471))) (node (node (lf 7674638247921714299016) (lf 3391789) (lf 9445408587055846572052) (lf 7674638247921714299016)) (node (lf 97318524477583) (lf 6641539514444890226704) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663115) (lf 8264952087519248678956) (lf 1663115) (lf 1663115)) (node (lf 13282160193960349040712) (lf 1130512368188047382) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118207768879239) (lf 3408225) (lf 7674638258362913259556) (lf 118207768879239)) (node (lf 64325255864357) (lf 7379400274593406222360) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353741) (lf 8855337974269622157364) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 1062946276330831899) (lf 62129856946257) (lf 62129856946257))))) (node (node (node (node (lf 1204359) (lf 111225898279995991730552880) (lf 1062950675384467512) (lf 1204359)) (node (lf 31337759301641) (lf 3408241) (lf 8707800041680603316260) (lf 31337759301641)) (node (lf 65424767508519) (lf 6420241640352802766872) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916693) (lf 8265060179407863906358) (lf 14295916693) (lf 14295916693))) (node (node (lf 13490069641) (lf 2105591) (lf 1153059509825962102) (lf 13490069641)) (node (lf 303139) (lf 10201096216) (lf 9076843033735778336848) (lf 303139)) (node (lf 1400987) (lf 7527046286976412385308) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 747682759421771784) (lf 1826971) (lf 1826971))) (node (node (lf 96217938927759) (lf 3260681) (lf 8781442889593360089100) (lf 96217938927759)) (node (lf 1400875) (lf 963882476215304259) (lf 1400875) (lf 1400875)) (node (lf 116561924391044) (lf 7527082316872943042590) (lf 116561924391044) (lf 116561924391044)) (node (lf 1892515) (lf 891797947900542990) (lf 1892515) (lf 1892515))) (node (node (lf 46732801155093) (lf 3277113) (lf 8560226080294565445652) (lf 46732801155093)) (node (lf 35737416605713) (lf 7084333429808762830864) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027415751) (lf 131952938975276) (lf 14027415751) (lf 14027415751)) (node (lf 62129722466349) (lf 891802894427799588) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 1122437) (lf 141303419314385) (lf 1130533262130511942) (lf 1122437)) (node (lf 237595) (lf 3359103) (lf 9445525690541763067942) (lf 237595)) (node (lf 9076653869361651826838) (lf 6715425574329711493144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134471) (lf 112163071557696) (lf 14430134471) (lf 14430134471))) (node (node (lf 42333143932939) (lf 1040507) (lf 7305586267904576503816) (lf 42333143932939)) (node (lf 15369281669) (lf 774708756708950046) (lf 15369281669) (lf 15369281669)) (node (lf 12684992669) (lf 7084360458003596869660) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1071941932593037320) (lf 15101304989) (lf 15101304989))) (node (node (lf 1140973577) (lf 3277079) (lf 8781388847497343172622) (lf 1140973577)) (node (lf 90673421238059478307651596) (lf 5756068777307456864272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874311) (lf 8855337962174994251806) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941733) (lf 1130493676355878932) (lf 1941733) (lf 1941733))) (node (node (lf 117110136316053) (lf 3211591) (lf 6494001593950499291158) (lf 117110136316053)) (node (lf 132504104607919) (lf 7527136352371890192400) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071971074081079438) (lf 8855301942174068244526) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1080994218401956012) (lf 792724804284579878) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 4764917767) (lf 1675403390463279188) (lf 1130537660848177232) (lf 4764917767)) (node (lf 1302559) (lf 864780748316999696) (lf 8781587024572645507120) (lf 1302559)) (node (lf 106115288719513) (lf 8265006119719660945432) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843415) (lf 8855446071655795523656) (lf 1843415) (lf 1843415))) (node (node (lf 112711552835723) (lf 9445881521099197104318) (lf 7305739390291907379208) (lf 112711552835723)) (node (lf 12282290311) (lf 810742495423397932) (lf 12282290311) (lf 12282290311)) (node (lf 17114341567) (lf 8855301932278463594524) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 792718755963994124) (lf 17114587351) (lf 17114587351))) (node (node (lf 79724190736521) (lf 3195173) (lf 8781587005880947834894) (lf 79724190736521)) (node (lf 61026184060971) (lf 6420169578360718196752) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027399305) (lf 131951999451166) (lf 14027399305) (lf 14027399305)) (node (lf 16040927463) (lf 1130534358286712852) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832447049751) (lf 3391829) (lf 8707908120375079010326) (lf 47832447049751)) (node (lf 12148170899) (lf 9371900831738748370960) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755344) (lf 7896026217641687826484) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 17114734831) (lf 1130538757541249062) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 9740205138888510980100) (lf 16577880279) (lf 1099008059705819244) (lf 9740205138888510980100)) (node (lf 6509813785) (lf 734173610880778264) (lf 9076734934150581715000) (lf 6509813785)) (node (lf 516147) (lf 8855401009271242670104) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 139652339056726) (lf 1007709) (lf 1007709))) (node (node (lf 7527046286980976582788) (lf 1157564758318907584) (lf 9003074032256896827400) (lf 7527046286980976582788)) (node (lf 12416589989) (lf 1008905283517022260) (lf 12416589989) (lf 12416589989)) (node (lf 141300197695665) (lf 9371900838335818137628) (lf 141300197695665) (lf 141300197695665)) (node (lf 843877) (lf 1098963530625744908) (lf 843877) (lf 843877))) (node (node (lf 1204243) (lf 3359023) (lf 7305649324896429572116) (lf 1204243)) (node (lf 105015105872015) (lf 7822131135164449013776) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052440094493458444) (lf 7084369473998944649260) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621357445551800392) (lf 1130531059885998102) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 118209782145171) (lf 3539297) (lf 9002803831672416895012) (lf 118209782145171)) (node (lf 99517816152213) (lf 8264843990133075312664) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609772716176) (lf 116560312827956) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856913457) (lf 1071953478740197424) (lf 62129856913457) (lf 62129856913457)))))) (node (node (node (node (node (lf 548869) (lf 62129722695761) (lf 1130538758212337712) (lf 548869)) (node (lf 7895918115861830975622) (lf 3228009) (lf 8560118002699601379364) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 6420178589958019465240) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309199059) (lf 7379562420672666271798) (lf 16309199059) (lf 16309199059))) (node (node (lf 9731907719) (lf 16577781975) (lf 1130538762238869612) (lf 9731907719)) (node (lf 4362313753) (lf 819738699561877528) (lf 9076861034940148318264) (lf 4362313753)) (node (lf 1548467) (lf 9372026936926361485336) (lf 1548467) (lf 1548467)) (node (lf 1007691) (lf 130852286586990) (lf 1007691) (lf 1007691))) (node (node (lf 81604190059559036492267526) (lf 3260675) (lf 8707502790911056789516) (lf 81604190059559036492267526)) (node (lf 15637717129) (lf 12215148598) (lf 15637717129) (lf 15637717129)) (node (lf 1153027620231119024) (lf 123155772080156) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 876647) (lf 1153059502712422412) (lf 876647) (lf 876647))) (node (node (lf 14161191059) (lf 3211569) (lf 9445471637450629873684) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 9371657637358869921808) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 8265006130714777223212) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908965) (lf 1130537656955863062) (lf 1908965) (lf 1908965)))) (node (node (node (lf 729663413244969092) (lf 141303419363561) (lf 1130538758749208632) (lf 729663413244969092)) (node (lf 84122774184073) (lf 3342709) (lf 8707908128071660404772) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 7527046284777389129752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482325) (lf 123157516910646) (lf 16443482325) (lf 16443482325))) (node (node (lf 80396297311661228071944203) (lf 17248985321) (lf 8707493781512778776584) (lf 80396297311661228071944203)) (node (lf 1466531) (lf 810733699330375708) (lf 9445840965605423759440) (lf 1466531)) (node (lf 4362575925) (lf 94568469331996) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 828747552714588168) (lf 1663131) (lf 1663131))) (node (node (lf 11745222795) (lf 3195149) (lf 9076861010750892507148) (lf 11745222795)) (node (lf 11745452171) (lf 1008923970718318659) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504451858498) (lf 7379517371482252951582) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 1130531059349127182) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371656237060) (lf 3473723) (lf 6125057705276382412822) (lf 83418980840616371656237060)) (node (lf 11216124826914795126800) (lf 6715425569931664982032) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027382927) (lf 7084369475098456277038) (lf 14027382927) (lf 14027382927)) (node (lf 13429734148748914294828) (lf 1130531060825522212) (lf 13429734148748914294828) (lf 13429734148748914294828)))) (node (node (node (lf 1220741) (lf 8892402629997261095088) (lf 1130538759688732742) (lf 1220741)) (node (lf 1269907) (lf 3506559) (lf 8707908129171172032550) (lf 1269907)) (node (lf 35737953558553) (lf 8855247886883911794712) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650887) (lf 9371900858127027437632) (lf 16577650887) (lf 16577650887))) (node (node (lf 42334217674757) (lf 70927023792239) (lf 9445408580458776805384) (lf 42334217674757)) (node (lf 1368103) (lf 864780749256523806) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 7084369465202851627036) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 1130538755527983112) (lf 1826911) (lf 1826911))) (node (node (lf 44533509398543) (lf 3440925) (lf 6789194530728616263694) (lf 44533509398543)) (node (lf 130304007577765) (lf 6715299469142098378768) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399367) (lf 8265060166213724373022) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 1130504671472320532) (lf 1892455) (lf 1892455))) (node (node (lf 7822122132367603810436) (lf 3375433) (lf 9076590800270807924758) (lf 7822122132367603810436)) (node (lf 106114751766673) (lf 9371810759746200797200) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 112161863598126) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 936839992360697894) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 13355786375) (lf 16443547829) (lf 1130533264412213352) (lf 13355786375)) (node (lf 855771350710796430) (lf 963849490866397200) (lf 8781713125362212110384) (lf 855771350710796430)) (node (lf 12953526453) (lf 7896107267041817853976) (lf 12953526453) (lf 12953526453)) (node (lf 1843413) (lf 116561923440716) (lf 1843413) (lf 1843413))) (node (node (lf 112710479126669) (lf 70927023611969) (lf 8707754990291166740488) (lf 112710479126669)) (node (lf 8486322024707295297670) (lf 11543273516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 9371846795140289593372) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 891789696731144204) (lf 1843297) (lf 1843297))) (node (node (lf 114910844559503) (lf 3162407) (lf 9445795893325266255886) (lf 114910844559503)) (node (lf 25841409253391) (lf 7822122127965194256400) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399305) (lf 7822203208151649861676) (lf 14027399305) (lf 14027399305)) (node (lf 16040911047) (lf 738675561106538518) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301523) (lf 3424599) (lf 7305658340891777351716) (lf 87421443301523)) (node (lf 8929043885775664726162) (lf 139647641436176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432081) (lf 7527136372163099492404) (lf 14027432081) (lf 14027432081)) (node (lf 16040943791) (lf 1130504673351368752) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 548875) (lf 70926084153425) (lf 891813891691561016) (lf 548875)) (node (lf 7896026205551422750854) (lf 3195245) (lf 7674737337554715590692) (lf 7896026205551422750854)) (node (lf 9002857885867424759956) (lf 7379409281792660979736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 8265006136212335362102) (lf 16309182611) (lf 16309182611))) (node (node (lf 84122371432581) (lf 140204310421687) (lf 1130537662861443182) (lf 84122371432581)) (node (lf 6510092317) (lf 900803493190197272) (lf 9076734941847163109446) (lf 6510092317)) (node (lf 1564851) (lf 7379409283991684235292) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 1130481580922486792) (lf 1810643) (lf 1810643))) (node (node (lf 9961448981879698046982) (lf 3350935) (lf 6493992581253686394892) (lf 9961448981879698046982)) (node (lf 15637880969) (lf 1008911876090257472) (lf 15637880969) (lf 15637880969)) (node (lf 680003) (lf 8264916051025648255006) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 738675560569667598) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1220629) (lf 3359031) (lf 9445525680646158417940) (lf 1220629)) (node (lf 1450033) (lf 7084324422609508073488) (lf 1450033) (lf 1450033)) (node (lf 15906513101) (lf 8855337969871575646252) (lf 15906513101) (lf 15906513101)) (node (lf 1908937) (lf 1130494776941264932) (lf 1908937) (lf 1908937)))) (node (node (node (lf 2483101701) (lf 141303419363505) (lf 936857584546742342) (lf 2483101701)) (node (lf 10268893321) (lf 3277175) (lf 9445777891021384646692) (lf 10268893321)) (node (lf 135801968418967) (lf 7084333434206809341976) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 7896107289032050409536) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 11476787339) (lf 16443580601) (lf 7305577260705321746440) (lf 11476787339)) (node (lf 10773348923200854310916) (lf 918820090991370268) (lf 9076870070726705397868) (lf 10773348923200854310916)) (node (lf 4094074909) (lf 7822203199355556839452) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1130512367248523272) (lf 6510321741) (lf 6510321741))) (node (node (lf 11745353871) (lf 3244303) (lf 6493929531958414721038) (lf 11745353871)) (node (lf 59926403964965) (lf 15033720928) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430052551) (lf 7379562407478526738462) (lf 14430052551) (lf 14430052551)) (node (lf 7315693605) (lf 1130537656418992142) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516339626131) (lf 3375425) (lf 7674584207470803320854) (lf 99516339626131)) (node (lf 106114751783085) (lf 98965710602256) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040681615) (lf 8264961095818015064110) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823949) (lf 1071946881670430756) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 1543577607) (lf 7986913395) (lf 1044949473161969744) (lf 1543577607)) (node (lf 85837127663780156267462668) (lf 702640711203520528) (lf 7674674293757002055728) (lf 85837127663780156267462668)) (node (lf 1405158271937331224) (lf 8264961083723387158552) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 135804116164759) (lf 8855446067257749012544) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 81000834017446539126980612) (lf 115457101795695841518534718) (lf 8707601867903835865096) (lf 81000834017446539126980612)) (node (lf 10847144912193109418018) (lf 1008893184392585246) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8523341879) (lf 100066027552796) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 698139315498287116) (lf 8523604055) (lf 8523604055))) (node (node (lf 3288473613) (lf 3408159) (lf 8781442890692871716878) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 7822104113566684741648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399367) (lf 8265105202209998159902) (lf 14027399367) (lf 14027399367)) (node (lf 7047274535) (lf 1130517865612050452) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230220957885309060) (lf 3457357) (lf 8707691947592964833302) (lf 7822230220957885309060)) (node (lf 16174817457) (lf 8265042144118633463824) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395921) (lf 117659421818926) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995246) (lf 1062940781927301158) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 11208417415) (lf 69826975162423) (lf 1130537662458789992) (lf 11208417415)) (node (lf 8191210140077751713934) (lf 1080943082922860560) (lf 9445804919216218685488) (lf 8191210140077751713934)) (node (lf 1515701) (lf 9371846792941266337816) (lf 1515701) (lf 1515701)) (node (lf 1843401) (lf 139651667968076) (lf 1843401) (lf 1843401))) (node (node (lf 112711552835717) (lf 17249067201) (lf 9002947931467330224136) (lf 112711552835717)) (node (lf 15637733541) (lf 918829986596020270) (lf 15637733541) (lf 15637733541)) (node (lf 4362575929) (lf 8855355975473992138780) (lf 4362575929) (lf 4362575929)) (node (lf 8657838161) (lf 1130517865075179532) (lf 8657838161) (lf 8657838161))) (node (node (lf 114910844559497) (lf 3309863) (lf 7674521155976508391444) (lf 114910844559497)) (node (lf 91277957943850287122169894) (lf 9371648630159615164432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679563) (lf 7084360466799689891884) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 1130500273559961622) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985504407) (lf 3440987) (lf 9002758795676143108132) (lf 100615985504407)) (node (lf 29140480991253) (lf 6641530511643681980440) (lf 29140480991253) (lf 29140480991253)) (node (lf 16175079633) (lf 8855301945472603127860) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017710) (lf 1130517867491098672) (lf 9372026984762366017710) (lf 9372026984762366017710))))) (node (node (node (node (lf 1204357) (lf 111225898279995991999184944) (lf 1130517868027969592) (lf 1204357)) (node (lf 31337759301653) (lf 3285391) (lf 9076689887159191650340) (lf 31337759301653)) (node (lf 1499191) (lf 8264852997332330070040) (lf 1499191) (lf 1499191)) (node (lf 1531274456545771540) (lf 7896107283534492270646) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 110511187370117) (lf 2023669) (lf 1153059509289091182) (lf 110511187370117)) (node (lf 6510092305) (lf 1008889885857701912) (lf 9076861042636729712710) (lf 6510092305)) (node (lf 1466539) (lf 6641602571436743295004) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 1130485978969063432) (lf 1827027) (lf 1827027))) (node (node (lf 87420906365063) (lf 3178761) (lf 8560027917512914272268) (lf 87420906365063)) (node (lf 1044936279761125512) (lf 1144019866924638272) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14295867525) (lf 95668115193886) (lf 14295867525) (lf 14295867525)) (node (lf 1876131) (lf 1130500273023090702) (lf 1876131) (lf 1876131))) (node (node (lf 46732801122323) (lf 3506487) (lf 7674737328758622568468) (lf 46732801122323)) (node (lf 35737416622097) (lf 8855211853688846254096) (lf 35737416622097) (lf 35737416622097)) (node (lf 14832738445) (lf 116559775957036) (lf 14832738445) (lf 14832738445)) (node (lf 16040943787) (lf 1130504672546062372) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 9463472261) (lf 141303419347153) (lf 1130531063107223622) (lf 9463472261)) (node (lf 12416393353) (lf 3187075) (lf 7674638259462424887334) (lf 12416393353)) (node (lf 9076653869361651925158) (lf 8855220865286147522584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419007622332438) (lf 7822338327135587500096) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 15944059559947) (lf 2105529) (lf 9445399573259522048008) (lf 15944059559947)) (node (lf 15369347237) (lf 10940022812) (lf 15369347237) (lf 15369347237)) (node (lf 12953559197) (lf 95667980976156) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 1130531058946473992) (lf 6241755165) (lf 6241755165))) (node (node (lf 1140973581) (lf 3195157) (lf 7305649321597894688782) (lf 1140973581)) (node (lf 59926403915789) (lf 16107044931) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 8855301933377975222302) (lf 14430036103) (lf 14430036103)) (node (lf 1908965) (lf 698140415546802196) (lf 1908965) (lf 1908965))) (node (node (lf 99516339658901) (lf 3522881) (lf 9002749780780306956310) (lf 99516339658901)) (node (lf 11879702673) (lf 7822239221555506102288) (lf 11879702673) (lf 11879702673)) (node (lf 16040845455) (lf 7822284274044454305838) (lf 16040845455) (lf 16040845455)) (node (lf 1080994218402152652) (lf 1130538757407031332) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 2617368583) (lf 16577880243) (lf 1071971070926241872) (lf 2617368583)) (node (lf 990895282651873428) (lf 783715955024183312) (lf 9445561724836340236336) (lf 990895282651873428)) (node (lf 101717107974297) (lf 7527136356769936703512) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761493) (lf 139650862661696) (lf 1761493) (lf 1761493))) (node (node (lf 112709673787531) (lf 9445881521099734106334) (lf 8707655911099364409352) (lf 112709673787531)) (node (lf 12282355879) (lf 783720904101576748) (lf 12282355879) (lf 12282355879)) (node (lf 12953575607) (lf 7822284264148849655836) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 1130493675819008012) (lf 17114603743) (lf 17114603743))) (node (node (lf 5435957257) (lf 3244321) (lf 9445561706144642564110) (lf 5435957257)) (node (lf 8707709974640019669132) (lf 9371630615761105649680) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 8855446048566051340318) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 1062930884175167508) (lf 7986798663) (lf 7986798663))) (node (node (lf 47830836387863) (lf 3244369) (lf 8560226081394077073430) (lf 47830836387863)) (node (lf 1466419) (lf 8265060158517142978576) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 9372026949020989390894) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 1098969578946330662) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1122313) (lf 13798700558169410289718) (lf 1071986464089030764) (lf 1122313)) (node (lf 6509813789) (lf 1143993478645571600) (lf 8560226100085774745656) (lf 6509813789)) (node (lf 12953526425) (lf 8855392002071987912728) (lf 12953526425) (lf 12953526425)) (node (lf 1008923978503880856) (lf 123159664394326) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 7527046280383705464964) (lf 17248952513) (lf 9003056017858387312648) (lf 7527046280383705464964)) (node (lf 12416508041) (lf 11677491246) (lf 12416508041) (lf 12416508041)) (node (lf 8657575985) (lf 8265096193911231774748) (lf 8657575985) (lf 8657575985)) (node (lf 15101305041) (lf 1130533258238197772) (lf 15101305041) (lf 15101305041))) (node (node (lf 936845489248256140) (lf 3457325) (lf 6125057704176870785044) (lf 936845489248256140)) (node (lf 131403519221927) (lf 7084261372214724771856) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 8855247897879028072492) (lf 1679437) (lf 1679437)) (node (lf 1621357445551800420) (lf 936833944711200790) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 118209782161559) (lf 3473761) (lf 8560081973902582349860) (lf 118209782161559)) (node (lf 64325255864341) (lf 7526974227183351070744) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556881) (lf 7822338320538517733428) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946225) (lf 1062946279485440048) (lf 62129856946225) (lf 62129856946225))))) (node (node (node (node (lf 1335431) (lf 132507192107241) (lf 1130533261190987832) (lf 1335431)) (node (lf 1677893641) (lf 3457393) (lf 8781587017975575740452) (lf 1677893641)) (node (lf 65424767508503) (lf 6641602569237720039448) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810645) (lf 112162400469046) (lf 1810645) (lf 1810645))) (node (node (lf 13490135177) (lf 17249001657) (lf 6493884492663606050824) (lf 13490135177)) (node (lf 319523) (lf 734173611149213724) (lf 8781713142954398154832) (lf 319523)) (node (lf 2056363) (lf 7822194192156302082076) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1130494775062216712) (lf 1728715) (lf 1728715))) (node (node (lf 10671497359) (lf 3293449) (lf 9445525676248111906828) (lf 10671497359)) (node (lf 3154485291) (lf 13691543628) (lf 3154485291) (lf 3154485291)) (node (lf 125358017413252) (lf 8264952079822667284510) (lf 125358017413252) (lf 125358017413252)) (node (lf 1990891) (lf 1130512367651176462) (lf 1990891) (lf 1990891))) (node (node (lf 46732801187861) (lf 3309881) (lf 8707800032884510294036) (lf 46732801187861)) (node (lf 62126769446957) (lf 7379481334988652527632) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730827) (lf 139649520484396) (lf 16040730827) (lf 16040730827)) (node (lf 13429734148749317144652) (lf 1130512369127571492) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 10000375941) (lf 141303419314353) (lf 1071965573368102982) (lf 10000375941)) (node (lf 253979) (lf 3383707) (lf 7674737338654227218470) (lf 253979)) (node (lf 9076653868811560468630) (lf 7084360455804573614104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577650899) (lf 9371864829330008408128) (lf 16577650899) (lf 16577650899))) (node (node (lf 42334217674763) (lf 2089211) (lf 7674521149379438624776) (lf 42334217674763)) (node (lf 99517413499013) (lf 783715955963707422) (lf 99517413499013) (lf 99517413499013)) (node (lf 864795044384964764) (lf 7527082315773431414812) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14832804045) (lf 1130534357481406472) (lf 14832804045) (lf 14832804045))) (node (node (lf 26939175854089) (lf 3293463) (lf 9002749776382260445198) (lf 26939175854089)) (node (lf 97318390292621) (lf 5829855753602429288464) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 109961766567966) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 747682760227078164) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626117) (lf 3227975) (lf 7305658333195195957270) (lf 99516339626117)) (node (lf 132503030849681) (lf 7822284257551779889168) (lf 132503030849681) (lf 132503030849681)) (node (lf 1071978771065159822) (lf 105564793733166) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1067481769849749676) (lf 1130500274633703462) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4765048839) (lf 1675403390463279156) (lf 1107999867945271376) (lf 4765048839)) (node (lf 2080563215) (lf 864770297789153296) (lf 9076734929752535203888) (lf 2080563215)) (node (lf 12953526455) (lf 8855301930079440338968) (lf 12953526455) (lf 12953526455)) (node (lf 15101255833) (lf 123158724870216) (lf 15101255833) (lf 15101255833))) (node (node (lf 86321394720901) (lf 9408965512754617893054) (lf 7674674271766769500168) (lf 86321394720901)) (node (lf 15503646887) (lf 864785697394393132) (lf 15503646887) (lf 15503646887)) (node (lf 12819292335) (lf 105563585773596) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1130500272888872972) (lf 14967038111) (lf 14967038111))) (node (node (lf 97316511015053) (lf 3227941) (lf 9076734911060837531662) (lf 97316511015053)) (node (lf 26941189316623) (lf 6641530507245635469328) (lf 26941189316623) (lf 26941189316623)) (node (lf 1908937) (lf 139648580960286) (lf 1908937) (lf 1908937)) (node (lf 16577798375) (lf 1098963531162615828) (lf 16577798375) (lf 16577798375))) (node (node (lf 84022336846697872777953286) (lf 3424597) (lf 9076861016248450646038) (lf 84022336846697872777953286)) (node (lf 16308936883) (lf 117657408552976) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078722576) (lf 8264961099116549947444) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203907735727) (lf 1153059504457252902) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 9740205143286557491204) (lf 16577880247) (lf 1130537662727225452) (lf 9740205143286557491204)) (node (lf 4362330129) (lf 774708756306296856) (lf 9445669815625443835960) (lf 4362330129)) (node (lf 516123) (lf 117657945423896) (lf 516123) (lf 516123)) (node (lf 778315) (lf 131956428636256) (lf 778315) (lf 778315))) (node (node (lf 1171471) (lf 3162371) (lf 9076861008551869251592) (lf 1171471)) (node (lf 11879620745) (lf 12080930868) (lf 11879620745) (lf 11879620745)) (node (lf 869299194305118384) (lf 8855401011470265925660) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 876645) (lf 1130537656284774412) (lf 876645) (lf 876645))) (node (node (lf 1543675923) (lf 3408175) (lf 7674584206371291693076) (lf 1543675923)) (node (lf 131404458746023) (lf 7895918111459421437968) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124497688531386380) (lf 7896026213243641315372) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1621357445551784008) (lf 1062934734277804054) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 100615985488007) (lf 3162467) (lf 9076590807967389319204) (lf 100615985488007)) (node (lf 134702322573477) (lf 8855139800492854706200) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 123157382692916) (lf 1728595) (lf 1728595)) (node (lf 70926084202577) (lf 1130534360165761072) (lf 70926084202577) (lf 70926084202577)))))))
set_option maxRecDepth 524288 in
private def p42234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0438987bc92ef28844bb54258b8216e4058813092f726e44bd542399060a1468354218e9a1deaa0fc31f06e150763a282c4a837187435454198ed2505e3c987eea82b5054600828d1905505614282931a0d504e05480f2a8230494013540f89c21394173540da81a2a2413f8a7ca81b09e41488ac6a6ef0fd49bb4c0b981a30242218c0aa817137c21a527b8306081a93cc7110e261fba93bd27724f61fcc93c540984f20a4c6ac52d386e222f49695339a67211429edc9ad141925d69ed8974a80f1cf497e54058e9e017ca01c77b28032404501523f8e9a1d3c91f42af853a00cc19b82aea7ff060c0e553fd91ee212a9fdc0a902614fe636d86a8a7ef02a407b5259a4b649743f99258a7b728ec52052e9848a4ba435441b183624f6a640d3f719020a0460c53f784f20a4c6ab53f585464fce3b682e6a7e31a3434885b8a7df11d428353eda7da0a4464153eda7ae31729f5c29727d30a4c63053e785262a229eec291152909ae371826aa6d34da49ee53e5878214124d5ca49090626e44d553e3884e4f865218993946a264a9efc7410a461b0431592baa7bb4f745fe8273182d4f7613c828519214f6e36092baa7b34f649ed8297050230329edd3d9182e09fc62e53d984f20a4c1488d3484db139413653a7a74e280a9ebc2930522394212cc24304b14f5623a84fea7a7234c26c87ee8a13142414b8293051a2fca9e8d3d1052209fc1458be8a7a34f445f9827318194f4613c828519194f3e05480f4a79b092412180f4a797181c42c53c9854a0c8c013539780a64e5a9e3c41d05a54f16029802f272d4f0e48b8901920226ec9de53c1803e1c929dfc75b277b142c29453bb8a16017c2954a25942e28929dcc48b093a0d3a9dbc047038d4ed615187690e494ece16993b1a5aa245a9d7c18b0c8218429d6c24d043e2cf29d5c5250b754ea62db86a8a6e701849b953a7920226ec29453a58c324e429d1c07d12bb257451c8918a74328b44c4539f8ef24e76168939ba5aa280a9ccca37130927569c389d4a72f142c294807d137628dc48b53958a8614f47575393a04a0fcc7b049df946a277a9c8c561271f00f42904d058e4a230442a86a897c334145f082731aad4e3626284f8a717142c293538992b64e1e51b89baa70b38c469e827b18d54e0e14e82ae991f334c647827b17e94e0603180a0a23305240ab8155223145ae10f8219044a45aa9bfcb3f04ea2d229bec06b26f53cde79b8e9504263a4279bc21f04323cda9bdc0730b75214e46088530d514de61f9872d006a0ac29bbc29f00b6106c1689375889a259c51b8998a6e70c840578130a6e3060c0e340fd8dca13a446e40f981f2005407e52db89c24b6a9b6c24504d5160e36b936c8aff15fc33d8582a6df1ab4378536d917e23cc26e88dca6d70a34600536985260a341408be8a6cf394473f88e51d0114262848bfd05163172284c2850522336a0e7c57311861b843f188dd09221e620e4c1c9002e073a283c509090a141a9b2c0470a39241600889051205161e056858701ed4d8e45f887b11b61a5c42c52f9a59227ca1d7c3af25f14d86273933aa6bf1cdc28d535d8ffa4d6e3a4877ca6b31cb4157535789c64bfa9aac6470a714d4e30d86270d514d463a487f90ef924264cc899d120224245148a09269f21dc380877aa69b1afc2cd534b8ec214e29a4c3db086d4d0e9a18130880f011c0e543438e8201241a1840705894d1e991899aa68b0fdc91053438042081a9a0ca3714054cfe19683d4a63f090c98f533d8306082a99dc8bf11bd4ce65049337942e267299ac2a10092009a999c7110a46178429045958e7a165428d53318e7a1654291532f8d7e1aa2996d3270ef54cae51c8936942728dc50953299e5a3cac3545327a6462812992c7450092147a991ca3912b94c86324854f0a7125960c180450812072a487c90f12c902ce12480b2a63f1aa4246825aa63b0ad4013531b8b4e16941c45319917e0b9c3b4876d11bd4c5e15182e6a62b060c10252bd8d7a4af2989c4bd04ad07060e081b1004d095e3608256a62311cc25a83c109fd09b63718245025e09b2981c24326054c3e45f86e10fda2372986c2a30ede0b9a985c4b70a094c2647688ef1ca124a65168928a603090c9804939942e24e2508ca2d1421278e51f89e2a60f25144fa49e9947625d24f3c9fb13d1244648889e6a60b27a44fd8996a6071b0c980c4b704b14afe36192bea5ff22fc46c52fd8f261ee297dc3b525ed28f650d881a943f0c841c24a1b947a28fc50d49139226287a97cc4b509fd4bde23984fea5eb11a496152f381da0962978c2a5054e128a977c32106a94b7626192dc928b28ec4a252ed856612e41a752eb89523642974c18b04d526364d88a3b131929865308026a5cf180431a52e58c221aa2971c4bb036e4aea970d2e1050e0a445b252e196960a2c5fa52df84b2095425d81caa5bb0f6421352db848a07bc13552d98e82148296bc95b25ab28dc4b349b7949213e448ac915136d27fe48089ff0e1d4b4e4668a45130728844c1497d947e25f2968c183004d4b3e122826ca59b0ae418b494d947e2532965ca4712ab27ec4aa52c9947e28f2963c487086d4b1623392c3896613fa960c4b906a14afe12180f1257b12f412c4257848606e412b52bb8486095a95cc799093a1aa295bc5730b71) (ReplayFast.packedGroup 6 0x47a29bac41d26ea1eea9a2c2f5243524de11184f308a2266c4ce8a39142e24dc4b6891d0f7601ec8f4813f02960a8c89c93452229270650b89c10a595446085950f946e24b250aca2d1429542e029821502fe50ca132d50b04ca1aa2a86d399074d542ea4a8417041215bc3205433884618bca199494a99f0a7ca67548f8e6e523a9a2c0430152148401386130c4205f49a281a4aa1325c443089ad144d52c602f94b0aa0f1b5c37d550584be0432a49c4f10751523e311948e934328fc4d08482a8f7267450b891c9463486ca498a31117201c4033807323d2432c902804b235e0874a3d55038f0e1c92a80c51f0a421afca0d547ba922228403f9223123e51ec3dd4df3981e37cc61854ff8e4e188c9c84a31a436524c45c8a30a91b0a7ca4654fd82aa02026f9c4e504cd28c69078a3100c601946f991e9240a46bc20d856929cf2284a734df380c646bc0468df2a9f7097c0f24a31a41e432c902804b146201bc8f49491044a5222518d2050a16012c8d788a1115a488c91087570c5e107ca2a884f146153e626d8266a9ef106ca4a54f5807a0282a78c23300720282a71c78f0141500e02f94032929524ea4990cb2436538c18792050ec2155c29c82fb23d25264a5e94f0a9e7511408554f185f647a4902862d235e016c45088ad24464884a77c75929db1eec42794eb90ee28044b854e9911610eaa73c43b29cb086c62654e3a926432c90d830f241e4814450922305f647a4a70c05f0f76500ea018970a9bf12d41a754dd914210eaa6dd17f240a488420883f7188137ce90288a1115a19941199223244210448bf862f07ee37caa6cc03929af08848bf54b1a92a1eec20b94b1244553560859443137d534e3608254a9a32d945dd84b704a52fd690291f509e2315427f92c5096e2fd4a13824d22fd533e16883a927334e644b354ad89ae10d424384fe927728dc49d5493a43652b4a4954cd88360b4aa65c5990a4552d602194b49463270c5188876a993014ca44d48900fd531e2b785bea95b52b4a4d47bb853e1eeaa56d4ad0f1e1e0c17a91e9053e0144a64920f298a14e4a4c861d00fe247c4f8896f05a61d64a63461d8c3a515aa4cc41d0836526491154c9a95a0bd48f48051277e270c4f8896f292a1074a63c8a12445531610e94bd235d09ae13593faa98745fca60c17f03c552fe0a49114a97b1d84a5e461d8ec23e8c7d08029005a45fc39b854b0a3e14842cb858b0a7218749fc54bd8aa650faa5dc7370086152c28f85210b2e009c30486a8a9731c7401354b78a16108ca2a949528f6270aa5ac5990a3d52ce2cb858b0d5152c6325820aa6ab1d7c2a99354a95f1d4c9de54ad82aa47d2a55c87b0e4952a6370933aa94f1bf49cb4a01935a28ca387ca3914021c3a518c9f11461529610f917ea92f08648d75493a436524ca4b54a389ea48929e3c29f00a21eee3ac93c681071e4c3dd408181020004041422984524cf2a4bd21b241e52444509496a94313c4227549f8eb64e5aa4cc651235d21e619484a290eb21e43848874a9271d842a985390c92191c8d79223009e524c490891f122e26b44f88a37146625bc49d949923d2527614f875908460b4aa4cc7610aa614e432392230c9246bca4c841f05f24812a4cd499293722e490254998ec2154c29c8649235e013c32392230c5a08740f2949910ee1d4490f85b504be44e2a4cc84f115a4882a47c047291d525e9118757272d525614f875b05a55246014802d2921524e040807d042a00a4a48d17f0c461cdca47c55f0a414ece14f821d08364ecc040548d86be0b42a45c9c328f60b42a44c921280726b44e293bea47f48fca0190cb00c244e40a191f506124814a34922100ca47a403191af0026007420d821b28fe50dc8bf89670466188c51b81cb13320fa42265403827a150489c806d241d48fe02594032196019c032923ea807012c09e913900d601b491fd23f2806483aa43c4e9290b1b949b654838c5e213c43b548194161deaa2cd45912e151fe20d83f726ea50daa3ec0130e8251c631085208693188c0e3433f86920cfc2514625a8e225c2202c625080a072aa18c29f0436106c0ef943105a551ee4f8896ea8ef270ca3b8774a8f31c7c3f7434b8026006c394921d0696166407b46458e521dea320c6450c821aa2a3ad4750ef551de4f88a0aa8eb4e1c501547386c20b42a38c9ad138a4ef2a37c54d271d214642887410e4951b617b946b84364812a34c7410c424e42a33c04f03c6001403f54658e96213c43b862d0c5e483ca31c07328c31dbca2fc5490a71517610c807ea8b7108ca1b5459935a28343bb485f9446217aa2bc02f005644520f0c50b0a56078420a89c0a8ab1d5c317852aa8a750840299451941601fca27c9f1123d10f63b580670a7110ee21d848f0879513601b815d27ed4de614e9378a897019c3b386430a7150de14f9436a893082c1048017023e0282a23c29f083a0b4c9cd877ca88b25aca21ca2d125d510638d943f8c9214e2a1ec01700260812a1dc013040d50e614f82d1276201faa1bc74f00b60b4aa1ac29f02fe085c20d82d32867078ca18c96d082b285c49e4411882a121c208542f8bde50b636a86faa8571b843ee88d6a61f139c987420d894e12a46bc4209841a00741045357910a4d5aa14c56f0b75509e0c181c48f83008406d92de8f7b)) (q (ReplayFast.packedGroup 6 0x11c2908711125a46bc4cfc649298524b686585c106961c04311853b008e14843a0922126ca150490792051f463e8410e892d0c5a190c323863d24461d2c20f884f10ee28a45198a37135a26644a0856f089a078c35483e902fa1b0c0e6492da196481410e85c106961c04311853b008e148438887270a82483c29c806d00e648fc89c91e90e9e53344b38a37122e097c03d800528611c061a5853b219617042a0920f240a45fc11187010c9201c429c94410e221dac3b7922323d24dd450783e9244221d6310886a8e034814865917f04460d2c2e08541241e46bc0bf94a30c5a191c911874b083e078c49e8941127e285c4d689f1141228cc4cf887510ee113c380884f0eee4884472892ca9470d2c29d85c121961504907920522fe088c8d794a30ee614e43b7831693bb28ec4ee546785460c5a48fc9f10292247c04054638b2e148aa0dc8530d524d3e0c5861084d74feca07826a8c5318a4a0d434b86fa47d486585c129960d2c31686470c92488c8d79463240a526c9a789ad12422504a33549b884651c2a33c21928cd518e20f821d269e26b4a89534f8e964d3a1a5c37d23ea432ca31834b00a251c617891e88697518ca6590cb0b8254bc8d794710696488c3a594a52935546614f836b05a1529603885c10452105c21591e9053e54c4169434ba8e2532ca9791af00e2518c865876b085a52941a55471a99654bc8d7807128c608c42e08921123e54644d689f123d228344b7829f0e9e0b4c20b820b002e1dec2a487270e5651c4910552fa8c61704a9991e90e9e54bc911945b2a6325c44d68a0d0ef61cac4589220aa5f432ca9794cb0ed654c2a99d0cb2a5e532c3b7953184320d2aa97d4630b82247c4f8896f2a3247a4a2d952b914a488aa8cd46306fa0bc48fa5463a996432ca8c85c1240a54ac911874b2996518c3b7876723d2487c3dd94470ff225c491289ad141a1dec395952d91524882a95c37d23ea432ca958051009e01348f491af22720dd4a8d552ba9961daca31d463219608941a5d4cb06fa47d486585c1010201fc09994570a920d2c29c5463a996432ca31951980960144a955463a996247c4f8896f28c601c4a8c92230f7654ae2a491e92a531dbc29c55198ed615245185517853e0b4aa31c91f13e225bca6585c1235e5334a3191e8a99b0a7c3a794cca997483ca8c90cb00a6545c4e189f11416532c88a94572a4f052403e5517a196014ca8b54cb8b8221cc91086210086532aa8cd519241d5496910872b2a474e9ca10552186ee546aa52c2292949522e14f94af06d6522aa8fc74d278514a64b889ad0a51547609a807c8a532714294551b80de0a8c21993f286970d2c91f54cb8b821d34a1086450e4e532c90e5519a196014c49089ad138a545e2e095158e9a4ef29a7ca0d14664d3aa89c9211282519aa77c047004d53b637f8778824f049c01354a19412285c4ce94a0a98b1dbc3b391e9243e51ce14f9472a98701c429c54bd913a4892972c6bb0a7200742b786d525c9528e2e0807328fa47a4a3f9220a92f1d3ca4640ad815a1aa2a2fd221125b22a491248d9829601f2439c72b28410df686585c1071e1dcc18a831b116e2294458846308f24894911922110221d2c395884f0eee280c5058a3713e224b44dd8a29123e528c90780730ede4c341ad837d0a7614e4316864910e621dc8d788c7009e487c2da9139027e043408581d5000601ea1bec073261a1dbc2e092230e961cac91288110eee282c4f8891f06fa517c324949686fb1704912881124460e3c3b98fa3010204fc89c837d0702487c46c8849118e321aa51c5c10e96142c2a080530a56515431691af00de082c0c1949ba2fe00b410f807ea7b724849ed8778a9334f6c49053618fda4d8290dc8090ef1170690d88b90b8152469d8807aa8f701c4a5e54358b2e147a9a2c5b30d5128c603886510a71187602d94348b83481430e91e90b82486c3b08a310a764d140338539293218b49aa94bd244646bc3ac805b115a53b491053458c3a47a490285c12436432c9a28071235e106c10e947b244601443dd8967146e266422788b3294551ee450921aa68b432c30e91e9240a486c2e08761146214ec29c862d293251ec910934526aa488aa3dc8ad24354d1602894ee988713cc227461da436481445988ad0c3a0bec865461da43617040399355244652f48d7841f2442213c9128761146214ec29c862d298a013c30e921f0ea221dc51989ad291e2504a61461da4361704039861d298a0bd42da91f5227213cc09f807b28f6113a4e0c9f1133d170690d949b0b82310c865806523d2018c8d7841b241e1d6c025850b243622844569223244218bc4278877138228ba621c5c10096004c9078a310a76486c45c88a1115a1cdca478521240a488c910917f082219b432b822307ee283c62191e90c5e01bc8d74a0f84460fdc9ba49379472283a2e0d21b1172170242ec56f0d511706902920f2436228445988ad126e432c42e830d23e916f62de86990b81217690d88ad244222cc91288a1244621749a291e890bb13cc427875700be10743dd896912e2259c51c89ad146e288c519899910ee112c227862f07d20fdc10891af22fe060c01c94ff0396184c42e534585f6486a49bd221244a488c9028a310a76486c02994910e6e523c8bf822307ee24dc8fa9375268a) (q (ReplayFast.packedGroup 6 0x2a1c18993312272058ca7880a1168e45fc00a8029006e05fc88a81df0022097405c8131075a3082998c41b0b82098c02d81e1286e25b450b893d00ce4cc490f87670a7218b4a7d533188361704131805b03c21d3c972943712e226b4506877700ce0dac3fc8c2d244a0edc45494f1244251fc8bf4a33942e2822514c0a5021526ee2a68262933b00840794909a35e242413181e11312488c97285c129461d2c135945a9213170413181e11312488c3a592e5235e481449691e9274e098c2aa80670ede14e431689892446107c2e0874b25ca1dec4848a03146e28a4a32922104c62624911841f11524894279946d089d26262aa86470879162634686910b7509963a689bb268250820f0c263133a4cc44ce88a5244622dc91282630b82483c99c803d0a764b94519829f03c208443a68fa31f4220443bb8a03140e28dc51689671312516c16891af06be018c89c80a102ba04cc88a84f707560cd490e873d274a148428f861f0b1209929cfc73d296926760f09205273e14eca6b8263007a481410886230a42147438b873d133a526a9cfca33240a078490793f329ad28ce0f0826323d20a8c0328a330a760bdc90294d704c6084401e80a10c46148428e873d28e2526a4a5c94b090627ec4d44a33946645fc2e0920f0e9a142c9cf9522a937086c8d74a33a3d228cca4d54a3946647a2a4dc1e104424812972c2630b821caca349220945726b44b849bb853e142c4b389bb05a614ac20b8a018c5a082a42fc25f05cf029408441e183c2483c131823325ca14ec2e0862326ca4e4438b873d133a46bc388946924424e7c3a682e723d2280490288a5244618bc211884f128221dc0be8a2b080e28e41f4885e940317043a692e50a76188c9b2826328d248849c887170e221cf417391e9046626748d7921d273e00e420d94cd12e2259c4d68a37141a26643bb844d100a0fa491281cb113a05f45009222933b00e4031947101410b9e90e939f04c608cc01c85c100ca028417b82f3026648148fa88090eee280c5038a09146e28b450b8a2913122674a3891af29360d6c173841728ca113c91184f32979526e2e08809292551c60c19371004e039c36194418ae2166a9f9d39f04c608cc2e0874d0ef6280c51b8967299a46bc031818329614e9e17991f4a73f53fc131539d853e4d741b0939ca6630c248fa50cb8ade166a4a0c84f0c5e108c4a041e18b82483c99c853b03c2432c8f4917f0e9a4cc48d7817f286654aa998c263007a08dc03180a104c60c248fa85c128d24884395803d046e0a7c8bf87731f4222dc23a922510221ddc5018a3712ce0b441af913902ba445427b824d18be2fcc42594d3266209529cdc29f06c21ff49cf5339a5ca483a312c74d0c494b962e0874d0a165494a348262a1970784519c2f704c5288e3a6940083c348148bf85c1241e1d3413181e128d248841fb899b045e46bc0bf8a012446288ca3f91e894471704902920f0e9a098c2e0946924421cac1798a2323e92806427841f0c5e25060f18877140225024cdd17f240a098c2e0946924420fdc208803d0a761dcc7d0899b23d251fc8d7831300c602840b49115049a2fbca6982550d8614724cdc5c1240a098c907946924421cac3a682f323ea266c9118a23913a489440884f326721dda4cdc2630b820bcc8fa920528d24884395877310da213c45d84f1187e114447b899b188e28e44048a23243a218439e8613272124b63dd826ba7361dea0f0c26303c246bc117826328d21584a6d41e1a40a45fc907826304d647a4032920f03c224b24dec2a3281e099a496c26322fe481413591e905e6158490291f509e2536c62a88a90a0d09ae2e094b728fe09ac9114529920a26f2135c8972441078690285c1241e1d34285826303c20bcc8f4852929990786131809f013245fc90285c1241e1dcc8fa831309e224b40f081d11f4244e40a1825f177653e45bc41e184c602640bf81d11f4209ac0f08381243e17043a6850b274e4d720f0c2a30b821d349f993fb2446097431781e084d70a8c16f82d704d524b68bf8fa1222a09340a794d08f83042c05291148e031b8c1bec56f0b710d2e36187c084c7432c2e0834b0a76150490782630096014402791e9235e1dbca1f4263a19617041a58541241e14ec1be91f51f463e843808263046a188c02393650a421c543888741244224b431686470c92488c8d7874b2936213c43b8a33145d24b6972867684c71c0486585c106961504907853b06fa47d449682310c9201c4178853923d21d1c3b3921f04c625c44d68a0d1162488439587770ff248fe45b922484c701c429c8767243e0a7c38887471f460b4c168841706d6082c1049139002e1b8c13185ad0a3e148435f92e8925b432c8bf802d0e0217041a58541241e0df48fa91af02fe0854496862d0c8e488ca4d81e3127a28ce50b896d286e51c2496c7010b82432c1a58541241e14ec4529223146651f4039922123d21cac496945a94670df48fa85c121960d2c2a0920f0e0214ec452922329361d2c29c87110ede1d9c8f4921f053e516c4b4897112ce25b451c89ad146e285c4818a0d1432245c49e807b03be04cc12e8a330eee1bfc38187cf00220d6c1b580a3026244e2519c5c1219614ec3f9921d296a52fa496c967146e245c91f807a8e03432c2e0834b0a82483c29d87010c46) (ReplayFast.packedGroup 6 0x93401880a507da3e8a8c1d1830442460429e917ca307460c8c0913b23d6484488b829f00ae142c1268031014a004449c946903420fdc9155183888214f48f3913722fa444c14f8057049a00c40529469082248541fb8a851f47068449c8010950747d40c1817d0172149429c84310e8e1c4438c8767150648147d1822122ee44ac8c2918300ae1fec51f4fa398d6201c3fd87b924612a0e8c0913b23d63e8c88b922904420a7c02b9517006202941b5896915062412902c1830172481411091772256460c29087fb06d6270465a82871b794816902921b84121b8c90d52058172060c0c4844103f210dc2428253240a483c36a921b8b7e15bc28f520f98ba305c13a8bfca40b174c5ff828f18bd47d6103820b09c247a637192cea35f229c283517f942a1f3a89cc14502b644ca88ac10312093e8e8f59211083a10c491641e580aa07927d0c74f28612fd60349448947f1d3ca234a3b80a250e251cc54128a528de12192de946b1d3c9cd4a338e52486a496c74f125926f612289bc94631d4ca454a2f80a24dd2516c05f286528861519318942f230c95c4405846a1012507c04d292d27ee0288a0e93f30144a4649f180be52da4f7c50b28a927b602f94f693d70a749ac49d78d864bca156c29d05590aae14e82aa85630a74158424f847a093a4dcc44325b9098611f826085ab0a7c16a42cd853e0b32295c50b0a550b4614f82d0859f0a7c16748c9917a2322467c8bd119d232e45e88ca8a5b142c29648cd917a2332053c9b9014d27464fd89f8935b27ec4e8490d935a2432499c9ad126524864d68920921727c448549c393e2270a498c9f11261273e51089ce830328d40c049a39476268a483ca3b120d272e51d89ca934b28fc4d2498f947e263a4d4ca17145d256650b8958934f28b44eb4957945a255a493ca39124d23fe51b88fe8d1727bc34549a593d61a2a4d1c9ed0d15120e4d48482926b26942414923934e120a483c9a30905060649a8180814f248c0534011920e004247fc8ff0021242e4858010921b24340084a0d8e3e1ee24e0c24329a526ee02c94ae9337017ca4a49998546503a4b8c2a1283924fe46093ca855f1cbc157492f917e50aa484c05f277d0ebe26c83ae86870a841a148df80e24c8246ec24325790636123818c90b3230442c432b854a0caa46bc8bf11ad236e45f88da8f3322fc46e42538486094a12ac24304a9096e121825a858b0a8416245c191861e621f3c2a707cd09a6122826884df09141374267848a099a293c6e126c110c63b58a3081fb22fc07e42d380e64c32131c5910a3d078624b8491086d02e605c856104c502e6218862d11be0b4c90781e100be47a415180592272098c05c80630b824b94293803d01420454013818305ee45fc46f82d3240a08844cd45278e9a142ca3a8526886302e4169920f03c2017c8f488df04c6018c02c9139289210ac902843105e62424048815d023e445493d917f0442266c5fa490984c602e446f806329e9240e0f3802691bf098c11780b885a7098c169855512e10b4e131854d23d20b4c90285c10e9e0a7c46f821104c602e403192e50c9214e448194490ece0c2420b921f121247d2169d1e911be084413180b900c617043b98441125e10f429c92230ece487c97282d32272536449f48df91be26ec4b8c0b90ede098c031943e92cf044401348df925e237a49fc0a102c60c4a497c6490171237e2e091e90e9e0a7c4dd82630172018c29c8767243e4b9411788df240a240c184944923ea105c484c3610ffa5164167490384c602e403185390ece487c2e0874f22720c2402b91f50ffa5164a6248df84c602e411792e51376018c29c8767243e10f491185c123d21d3c14f8fa11f46110420e82d3227216cca248903059e0d6c1b091f502c653c4050917f002a00dc098911509c2093421b88df090e0f6c1298bef18060fdc463945e92074b9413180b900c617044b88967135a28dc50689990eee11343fe87f923ea48940b194f122fe0fdca9642d38b821d3c13180b900c6015c1b587bb12e225ac4d68a2d141a24bc3bb87fd23ea0b4c0508017006e081c88a825d014a043a3e0c6ff0f9d0b4e169826286b31b040e542d3826605a43e0426b8e9e0a7c13582d2817346bc48192050436240c90291af06b2017490782630172015489c876f05e647d448480650a721b6c2da921f127e17043fe87491f42098c7d1933124421caca508776927f240c90291af06b2017490780b90ede098c03289090a72107c3239222921346bc1ac805d1376483a1acc903240a098c05c8065235e17040f089090ede14ec29c862d0db64b944c4863d24461d2c20f946924420bcc42791f510ee48745178a330eed079612f84f103ca113c4e0893e86a70d4c2448358a6731a442df5331807a1d04a37851f0c4e186c42e523f8fc2211a90ec263007a3e842e08fa310121ff490e921f0e7a16aca37932f0a3d240e13182f7017346bc8f48903017130860b181309207098c02d81e10b821d3c4c492230846240c8fa943712e226b450692e50b821ddc408923e927b1ff43bb49038612098a05cd1af23d2481420d85c1286e259c51b899900b6242429d81e104c6262421d946b089e02e4119917f09ea51fca2f40b9a3d2481420d85c1286e25b450b893d12d228e4481826300b60784033829f0ee6)))) (q (q (ReplayFast.packedGroup 6 0x2e4a3a82fb22760bcc899913909e2204c5dd910917a151d68969131226e08dca36cd41226951ae4509140a8bf4e6c00883ed28bd2ece459850696f32de49158bb2a8cb051412f9430a8bf08cc04c80b9028a16244958b7928be19cc5e7545f84ee0a0c5b28bbb28ab12dc95d545389b6099a96fc05925be469aa24c7270a3d511e8d892dd235150fe8d38057235a4b7e7d191a8a42f483490d841b242d48ae2708266a42f48ac90d874f00ae545c4b789c31212097c8d64d418836500a69ecbb303ba2f32375c3dd03191a5e49580b9273e147c423858b01ae16fc01386970dc206341f0825f1a76349c69e8d41245221c48ff4011802200dc1f680b90dd644b490b92df2795485e1088067269654a489d9131046608dca34912b226a51fc89f46eb84661baa5c3c2a3004d1bae3758011006e4b7a375d39b07da02e48c0814504be1baa5bfc41f242d1bae1f6892b0b7a02e411b93d328d2104400880370cda1474a1486c70dc21b5404c87c316fa2dfc5c08b75170e18042e986eb0dde2e0c3f08b7309a6233452089dd0c2e0fdc30a539b802200dc9cd53f38d860952882d50f0211004600883ed27e64412a1cd16923560fdc8db5105807a08cc2c482551256441433486d528521472882c0b9220a02645b28bcf04ee2de23bfc77f0dfa1df2a19c6d904d145f6889824d22f950c64958b78a8571cf4865541d8c564b629f9c03d2737019c9cd52f380ce4d2a008c011007a4b7e39b92de85331b94137401187da02e414c806700ca00449e545718ae202ca90acf9b1f3e1aa28c0d1b10a7a46b2008c23727a608cc10892150a1614f402c91b1222e47ac8c0841b02fe097c0528031053e077c20a8010a457097c8d8429987da02e404c82990a4a14f49e591b1046608dca34910523024f4c208922b04be0fdc5ba892b8dc609a214cc03d07da02e49f98299283a44da14cc211220a50748d69113274e08cc11b80a525e645f49e98031049a13c412f80cd12560a62a0ed529046e0c4a9f9c03d07da02e418482f32736485610891ad24224f4c8f3823328d245f4a3f9214a73714e438892df8cda148290dc25f234d483612f91aaa373106c20e91b8a417051c09d910ea2231d6c9a043ed80c60fb400b809523e931be02b8109288625aca8b899b0e9e4842294d211226e479c8f98c6f0e9e45ec96a8a030ef21ca49cf921287db018c294934b07da02e418682fb061e479489a91f124061d6c1af8057028e0b444b59443134e042c39b851f014a15dc888939f241222cc406920d0dde1772294c3ed00c602e411780a123ea00840be818327e614a40bb921b27360bdc89a920723e24b7c901517b80ae525a6e1c74f05a114a618482f302d20f441db9135240e45ec8f29111053e015c05280311b86482ca0792030a1614a4484540f8ece14e26e1c7fb06d6370a9f9c063045e47d40c1802101420fb405c936102ee486c9cd82f727a7481c29e9202a7374e6c18953cba27614f489b53bf94061dda95ed3a7273e4af29d3d1f30a7a47da9cdc58908c6082437192cf273e50a4242849106a24aec07d521b8a7254a438887670626118c90d536186120bcc0b483d1076e44d4903917b23ca444429e824d240614e438887670a42482c4e087fb06d632d29acc9d50bbd4d0602b835f26630b44a22810ca453204c4019228a6435114166531980b23e8a986ca8f12114bce2bb857924264b9639e851ea5bf016496ec74d10263e7295ec813101a489a95cc18323e948c63c388a1115a48be42c8724a44b1a5c34f85baa307460c635522381a6009a910c8f90a0d487e47d8506a43b138490cc6d9259d256637788b3243124ae4ac892aa40b1af425d8258a30f1af412a5105828a05448825185821651141684fa392121d6c1af8a8f938a28ac1684a83901a533a1f6c063017208bc05091f5004a06240c1818b07da05dc54182fb2a522a3c1109179225646048be805910261d3429e8f9da77a4e1c501877c951f018ca9485bd0ed20bec8fa8183088202e45478f9d0fc24c5c0fc8c0f1f46460e62a910991ee141a7d1c4f509e20a0c90088f518d13e762208c6b1f3a13c44098815101a31548c0922f244e1e4c9e984ff258a12d462087b907ee1cec9154f9da3ee201c9cf91f898df47cc4099210951f1da4220806301722a3c3f887e1262e546c20b8c570a7a47dc8c084f1273e51a4425841124560fdc47b8c3e98af47cc908921709e21d2c2279337273e282490987290eed2a3e2208c570a7a47dc8c0939f28d2489c208922b101a2a3a62bc44123e648448be881328d2104490a8a8f87ee311a541c44101720c4c9a585bd0eba1e2c4598787114222b428388590e4a15cc3f185bb0daa2a0c618918704422a3c62a4c318dde4d9a547c0b91506317c2e485d318ae3174546c6d528512a0e27a84f1116648021f6c22f00c602848fa818302fa04cc05c838f07a20c3417983b7078605a41e68a830b7a1f0c8c183ed044245dc895918122fa442402b874f121202944df89c5288628ac084951704ba105c10443ed951e2a346358c31184a315426284f509520fb48c0913b23d6484488b8057121200c4052852887db0c7c5468a8f100e0cec4b992c912fa0dbc1b880570e9e0fb448489c51456545c3dd8417119208246378f998dc613a496743eda2fa3e647ce91131342) (q (ReplayFast.packedGroup 6 0x46ee1588033224d46e620d94e4a36b0bd495651ad8dc64db28bbc30d255a46b41799249236a14ec2a692970d2e45da8dbd2d7299946d61849287061a4ab4030816305e649248d5c03d235546ce49c8960a3630c3495651ad8e9e45fa8d5c0a1042208bc119946923be468ca3f92b2a34f06dc25d91838d864aea8c0c5a7252d45fe1799248a2fb16442fe517785fe48cc8b4c72d0ef545062da92aea26b10ac89a82d2a27f14ec2a1934b255944f64c88426a2771d6c02f836126190e061c091398ed24c5a4b3c18312ce49ea89bc02703f204c289ac2d7025e0822898c4e10871077e0bf821703bd44b622e84fea25715dc3db511780b226ec1b294d4a2270f6c205432986521c92888ca050ee925664ac93bc9f4351dc9de4f9d8d3a1a9c2dd4f8f86ca1f3a6f9c62b0a4534ee38c87b681571e5c055832a9a4f0154a824c6f89ba141262bc4db0a09306626d91e893ab1b0ca2a45d9921227542ec4c0b8e7a1eda5e6c48904b12dfe02d94cc96f31d347ce4b478f2620943f74a2da77a1feca3b469794060fb69c3890883cb1b94967400d8ac20032008c79310a1003634b80b9002200340f283ed225a0bec17b82f3227644cc4099133226a086c27891828d2f079417d869692b327542ed469781720fb4008800d03ca1a5c032952905ee0bcc4ac8a2c95071cac3bd495981720154541895904364b74903495984be2562541d1f104be2a0a516d1f32406097c10d84f1181e514c62a469780ca54a48d6805905e6511a2eec8130efd07961f685dd03ca003400888b9226244b489a841b29cd17760f285dd07da0044006830f0d2e4b7c516830f23ca486c541c21b12b128b602c8fa31a8247c234bc30f25e6479c8f9920306be3e6c8d6825f043637ca2eec30d03cb07948988697227644cc05c83ed001a004489c85dc942b4b54a8b45dd90261d3c89685dd0122021c5169137121226fc9c389a714062852516c74f00b610f4a079141227a516c1b08a3512d61bfc8bf469783ca44ec1f6800d017244b48988697226e0c24a364a2b8c46148234bc05b00ce10f4a079141227a1fec51f8309226914a645291fe83cb0794006801107da1a5c2944a158bb61de42bb94488a5302e40a2943f00aa17740bb825f0a52256449583131a760764a018d2723d6478c22d874d102634bc9de829526b125664958c0e8d2f0794006801107da02e41848697242e519409981691256303c69d81d912b2086c8f24959a80631bc05291128d2f0c248d691b1234e46ac02c8a311212500c3ad8145236a26fc4e291b90eca269c51582d106b61a5c1e883cd12564e144078807237646cc46894168d2f50c45a5827b04fa2eec5e785df11f2203c8dd410d84be04320f2c0b907da00440068a150612019ca0785390e8e07944ac817701221c4438e843d2722188c34b4a1580ce503c29c874703ca10f421d892b04be303c69d81d91a4d256603380a1006e482c2eecb4b179a07640eb8b7883cb46c48d391b500ae0dac3fd82d112d64b5450a8a0329da1f3a006c0b9001a079489880652a520bec9e541e587da003489680b903ca4bcca47912b02fe44dc1879135042e28b4a3541e5a79644ec033843d281e1d3ca349141227a44fc21187fb0e565164a1b400d801a0bec006806500220fb401e80a105ee0bcc05c9529274e4f4c8c0817704be4af49cf85dd0a7a097c10d81e5245a1db444e89bd109630620f2c21b083e18bc0f245dd81724e7c95e93a709e2460410d85dd0eda26f460c93fd1819177695e821b16fe315a20ac03d05ab1cdc28f400d81720fb416a800d061a0c3c008814512b205dc5418091082a3e347c791e52436086ca348737291e47bc9d293910a3e10448bb861f0b160fdc35486e31811105605c800d061a051418782d507da105490191f1241a444220ac0b907da0b54006830d061e00440a2895902ee2a0c0488414821b4c84086441584be086c20d8055028a1cdca47939f0a3e15dc2ee875b13da4d044b69179082a05fc0ef4a83828a46b48d591a7235201643ad939f06be13c454191b292b32d1c18789591f4247924accb47061e0c3401e87371816147c9cf8577222e177602a91f312b2484c12f85dc98170c3c1868737291e4e444e08c0b222f1d6c7d091f1241a4d027d0c21b04be24ac59f4c0ba40645f410d8b3c968f0c3c18691ab235251a4a47814722d250e420882211689276634c86fa801b0b5405c89d907da46040068309274e302c3a7875b242127668f3853d23d5003605c82d527a60fb48c08011083600340a293d32302086c12f8b4724562cfa006c0b905aa4f4c1f6918108360c4c02a813302d2097c637800d014a3e8488b493386be461216ac0b907da004416a830900ce4d2ca0785390e8e24cc02a871113b247ac90d91e323da51a40a2922906ca47bc086872b2a1e4efa605c25f028e4d024ecc309002202e401e851f014215bc09981770b7e4e7c36a86e1108e22dc23a825f18624d049004933a362469c8da946900ae1fec1b591b70e56516416842d580ce4d2c1898933079a0244033892b087a4d2ca0785390e8e0b5421d871128d24e4431193610822097c10d8c0a9267019ca7a42d5a35646c48d391b5237251a402b87fb06d60b548db92d50e564efa2eec35f101a04342ee893313b1004604c823728be44d49cd83ed0022) (ReplayFast.packedGroup 6 0xf6c21c51e7a3ce4a5a996d347089946ce02a90ff00a20bd492441a5a366069296fc30b250e485c95782f524921d5402a90ff00a20c04919802f25be4cb4168836b22ca169c94b856729114cb602a90ff005e25bca27807f00f6159c990d321252d159e0218566a643015487f85a7027a459296fd2af00aa43fc951830106160bd49199287249200bc3aa92df0a7614fc94b80430e6e523c290947b2346184c8ef822302fe0fcc60f81a5127225b296fd2af05ea49243aa805521fe01441809233005e0c2c943921700fe245c96a8c1f23be0fb496ed47b252d486e99f82aaa42f015411290fea417055c03e52078eaa01440a091ef86d601f49d882d0a3db01540a490fea3cf169c8b2517780aa43fc10a9141a8f6477a693d511122d26f62a5851e8acf015487f853b0a7e47ba02ac9bd0ace4a5c033803700aa4a1c11b855501420c3c956917724d60bdc924874f228205748b2917b28d24acc4b5944312d24c8c02b835f060648cc09989331a4e000c8ef82b10c920fe495c91a28acf015494385670e9a486a2b3c055250e486c4de803700aa4a1c8bb926b2282479c00d806500c249248b2917b12d24b549918a0323724a8c2b3816b060648cc2c8851d01ee188c19691a3006a27aa8f3c9bd006e0154943823722ee49ac2b080a105ee05ac0ae92492546459429e9318937b015494382f7249245dc93589bd23be016c18792ad0e9e0c0c919912700660cc44f5895b25aa52348b282d106c24abc9918a05228216d494b91ed2373204c29e8778937b26f48935181934e176a512c24d019526f602a928722ee49ac181830f05ee48cc95692490e5a0cc43a791bb12b6257c99192d5274228148bd9165137a4a8c40981530ef20e9c29e91b8937b159c0b291e7230125861179380821b01840ae822f014101568bb926b00aa492451292ad12c21d6c3aa9297255e51ec2da91df0b4a459402d841b25460d7c0a3810c92c326f44b051bb80660cc49c149bda37648cc39889bca377289418392ac92c328949568055249225848ef8c1f12d24c8c8dd4961944a4ab48bb926b00aa4924a3d929700be25848b2948d12d24c8c51292ad237751a4a4792b323460c1c1fb9233006a0ac24b0ca25255a45dc9359469291e46ec27892b3234625841fb8221240d479e02f8063045e45dc93580a1005200ec01b9233224e0cc49c1895b25aa4e1c4cd841723cd46ee031822f144a4ab42b4803d28d2523c05092b323460c1c0ae83f7237648ca8f3cbf5235718b42964c1f80b6106ca8b4a25a2ee49ac02a92490e9e289494b855523ca45043bb8a0325aa45ec60f916500b616d48ef92af045e19241b082cf082e2fd28a0c72b1379307e3a7917b05a245941b09140944b0154924874f22ee49ac02f94690ac24acc3958a250a7a4a8c60f91ab23ce018496a916514061ddc3f88811256a1be42fe8591224e029409c8932983f017c3a7917724d604cc0b2816b22ca449c0528932944b51a4959872b00aa501492440558ac20bb4919805507ea26f6a3492b28e13277c345405585f64ab417692330e5a485c0329087210601548d18233137a188c203929703924d940c395290d8615bc32186a880ab0bb4919917724d60bec9569469256600f4396829d242e01948439083006a4de44ad896126464cdc5128a0525ba028460f92a310261ddc384870b0e921d3443092af252e184ca25940f0b6a147431e864922ca16ac8ef80550d5205fc47f85972415307e919917724d605ac89383530662088460f5217a8d2485a96ed17724d608442788450a42f0fa4032844122ee49ac95982ed2466104439882fb255a15844de92970ede4794a94863d0c861924032841129e204cc1198039256648cc39883e922ee49ac84390830c464d942b786a90b2e1b0c89381c700660cc40c282b1081a257c24293a108720e9c1ad9316937b0194919917724d60bec956856129e208cc01c90872106188c9c8851d0e22485c29e92a302d605942fb85850b1a449c1a991650cee190419891df137a086c12f8c04a42f1d34a108a0514064c8c9c39216a57b07ac0c65111a6464442916ca0b0efd48a630293f8a4370c3c9565217856200049de521390261a5c3bc521187e64de4906d34708a1479640987fd23ca4a8a905c0a5224d481e99b8450a407164495151efa5461cdc13151ed8b524a8a8f5c5a7254546e61b09141252d46de40992a283a7074c47f51b1896a13fc2488354a2ff26ac4645177a2fe0c249439177236e468c18682ff255a48cc3a793790e5a4cb28bbd17705fe48ca8bbd1b7234614ec8dc92a302de0c24943946925660fdc8bb916500ae00d439882b112b64b548d891e7a356533403191dea3cb169495751b98a7646dc8d1917722ca0c3418482ff255a4a1c919874f0a7a1cb49bc8035252e257c9918067235624a4502813302d2449c3bb824d014a172406651b7a2ee459401c823323724a5c033855529e205bc0b4830d05e60c2417f9127255a4924943923300ae1cb4019941d0c464acc9c8851d07ea1c5ca3882b1236e477a8dcd17f22ee45948dc816f25460164119830d06120bfc04392ad250e48cc29e872d1a82477c0c18264a37308cc01c82f324921584a78830900c60c3417f92870876477c956923313da1cb44b49323237214f4951941d0c464acc28e83f50b22))) (q (ReplayFast.packedGroup 6 0x468c8ef83f9042a05fc053c1a50561000695780a3255a1d2402a90ff014e48cc39681a100020144924836305e249ac3fe87791416513ca7e436380aa028c053831b00aa43fc000804d22ca02a402892490546013c8ef804b080a4a5c0af837505a6010c89b40018342028c95680a724661cb400092af0e92015487f856d00fd068605192ad014e48cc39692af0e920d8c0d0856da89e52021b1c211080a4a5c02a90ff009e014402691df2492459411292870c9244d20d0c00100aa43fc0d0807c86bb055493541a180aa43fc0d08157254506862029320814f000402a90ff23d6468c0539165009a068403f807d044604fc94382fd24d506860539165255e028c9568749122e513c9c08a13141649ac3fe87790dfe3e3a053c0a70082101494b82a100da02a4013817d23d6468c000805521fe421c841835d24d60d149fb941304961b0c3e9897103160fa48ef804f042a01fc0d0893912390d7695780a3255a169c95187fb00aa43fc1c781592709029e0208405252e0a8403680a9004e03fc8f591a3000202d495780a3255a1d2402a90ff210e420c099816102be4a8c93587fb043e0204a278a0b0ef21c9c39592b3014e013c8ef818b0fa6165c3138522814f4abc05192ad0ff61d2402a90ff2346087c040944f14161de438287030dfe246c4d38917142624640be9081120a1f3c2ed85df0f960d8c1ae856d0dd21bbc46580a7149147ae02082a10002101494b92af01464ab43a4805521fe4e948b280a900da009c0c191df009e47ac03e944f14164d640b092a30ff61de4395921725654d6602a90ff0082101494b82a1274a459403680a9004e060c8ef804f000247ac03e891b134e061c202929701464ab495790872106169c3e992a304a21fec2ed8577279d47ae9ac91eaa74b010400093a7274a49aa9d3c05521fe013495780a3255a1d243fe8365027e01f448d944f2742282c1d38779065a1cac4b8840925654e9602a90ff009a00049c0939b827a01f29c0c05521fe013405192ad255e245c96a82e924924d161b58dc28003101494b80a3255a4abc02a90ff210e420c0008029000600bc016923323461d149a392a3268a4d649c0916527360ba4924836b021651146e1539ba55e028c95692a30ff64e16423854917a14e063a280a900da4cd40c385ad0b661f4c3149462a6b301540ab90fea68b101494b805521fe00bc9198745268e4d1495153478a8e078a9a2c0a3255a00a402a90ff005e48cc01691a3242e4acc3958133080a4a5c95787490ff61de450389a70bb615dc2a49324a42f1d1431584090a4603a41624405808610128d9c21500fd101602a90ff255e028c9568749080a45948d9813d272d46ce29291b30b791016957805521fe014c05192ad0e9210149de51418c464d92202d141254602a402a90ff00a64abc05192ad0e9227144e18921141646cc03e807f02aa089410c821f05220a4c935928723be468c0348183080a4acc39587790ff24ad437c84fd161a009a8d9c05521fe00bc91991778e8a15640f1514180aa43fc02992af01464ab43a487fb145a45040ab93bd0e4e1cac01689bf2566468c4d3862b0bb615dc291514180aa43fc02992af01464ab43a48a2d272e4ef43968159138a48cc935892100fe44ee17e9217250d28b63a48a2c8147015487f91b324d6055405145678e6e156c0f140a3a36649ac957805521fe028c94b80532276159c893802b291e468c8a08919122e4c8c96a87d124920bbc919833123760aac39883f3268d4506a4791a300aa43fc893802b227f087c03d513ba55e028c94b91b324d644fc89d9248a27f4abc05192970ea6015487f82ef278a48ca492c0472839078e02182628147015487f80a3009e4502051d1b324d64abc05185a72546200c036876100aa43fc8439083291e468c016917700f6245c48d92d512764e843e89249124a14ec89f862d28f618f439b91df0fa605fc0f1861f082e148498b804300920d6c893923306620e9a492d2af236649ac02a90ff291e468c016917700f6028c2d392a310062492693c2ef2465249648d89a712324c8c2d392a300da421c84187370a964d2c2d685db0aee4d7c99289bd245248cc0218627224e4acc39891ba8fa716b49a247d18eaa51ca051d1b324d64abc02a90ff22ca028c94387d325aa1f4417c92488fa7028c94387d300aa43fc8d9926b027e01349578917124a01f403d8d27224e02949ac91a322ee4a5c3a982f9126649229accd27224e14ec3e98737008e0c1428f92330aee0cc40674d278ace4a5c8bb92de8fa7015487f802f060a48ca051c05521fe028c01692de8147349c893805521fe46cc935813f255e0d9402693611232245c99192d5270e284c3e892490fa64a5c051870710020bbc95a9233114e1f1495947d38ace26ea3e8c75513f11f161fa9358814746cc93592af06ca015487f813f1a4e01349b0891712364e84a87810b2926200c95180a325aa449c84390830f8a523492482a300e6168c2ce94ba8e0f1f4438387d29a4f015487f91b324d604fc9578365009a00ac0528d2726c3015487f807b04464b7ea4791a2a3674b7c8938301061648cc943805521fe00ac8d9948f23460fcc11191ed26c147be3aa802b026a47ba9b0c07b115a2464959932326b31cc41585347a56622bc94353418ea600ac0a69396a67f) (q (ReplayFast.packedGroup 6 0x468c02a90ff23de4a1c11180a3249200b48b2804d000204fc03d891725aa523430dc75b0c35349e0008831105249ac69392ac8753468c02a90ff23de4a1c11180a3249200b48b2804d0002050403d89171236513c96a93a114164b743f883a924d620ac956874f0a861de21d4c7f1014649248b2800122f60d7c95683a9104e13cc95a52dd80aa43fc8d1802d014649248f7928722ca0134111814100f6245c96a92df255a4d6c935835f25ba52329add2df255a015487f91a3005a028c92491ef250e45940268223028201ec48b92d512324c8c990835b05a24b76166841b23be1d6c96e532187aa0c04196938324654b7e02a90ff234600b4051924923de4a1c8b2804d0446050403d944f14161d3c2a1877aa3df468c02a90ff22ca04f48f752af8ab245f28f7c8b9255a349c93580a324921d3c02a90ff005a459402691ef00fa48b6a278a0b0ef61cb417e923290bf1d1442f4d278146492402a90ff005a45940268001027e45ec4b7944f00f601f410a85430a82477c95192970ece237a4acc055027a43fa1bfc73107f201ec4ae82b08147256495692af12b24ab402a90ff22ca028c935932124660dfc8ef821d25bd0dfe02a90ff044a4c84919916500021da4051926b12b24ab491683f32346060c037805521fe00bc026813f26c2246499187c52566247499b8d27114e4ad46218417262e4c54105837f26b31b7c967532192b20bbc9564d2792b24ab48b280a324d6084417c92871a4e4b7e91683f325bd4abe17c9286a45b015487f802f027e013403d891926461f14959891d266e229c95a84f308a147be02a90ff0a8215b494b51b793ca18c24acc959252e015487f9165014649ac09f804d236d4796021851ca36f15b402a90ff236e01f4a278a0b23ca1dfa8dbc05521fe00a4017802d2466468c3a28a2b8a9228aa4acc05521fe028c9359165027e15043a6922d005e00ac919912705d647bc9438591236e2562916c74d00aa43fc2a080a324d6459409f939692b3015487f804d0f2e48cc02487450e9a15048f78577245a14842ac8959254548b602a90ff0c42188c95991a3242f1cac0168223147147be02a90ff236a188c8d1802d272d47b630f92288adb000402a856d21fd47ae0159136a3cf1cb48dd51b58e8a012429151379f1e01f289ac4d725e93e3ea27922c8f2f1d342a0802f0efb1cb4313471380564e5a1b1c7970655028e8da800122ca015487f80a306c61c162a185412546186e2d2929686c7015487f804d05d248cc017939a8147028c17492328147000402a90ff22ca0134051929706c615b62a185a525450d8ea278a0b06c610163f8877e86c700041bb805521fe459402687690e5a00bc48c932305620fa417892870f8a4acc9bc91a301464a5c16985b106c61fbc27188a911b50d8e389871f000216ac2d89087210618a443541a5830e1842051c917270e015487f85412a290006000856d22c900061b180a3255a4abc0d2840524661cb43a480010ef21fec95187050ef90d8e95780a3255a0694202923300021cb43a487790ff64a8c02a90ff009a014c8f3400186c6477c0d28001224e015487f8a0b289e1ba48b280691f1e015487f8001224e0694505944f0c35444639687490ffa44448dd456d81464ab420292330e5a06940009127255e1d2402a90ff0ada1ba6015804d2a39101689a8917270e069405192ad255e44dc8f587fb25461ba4202916513764a5a8f5d135289e282c0d292af01464d6c95646e9a26a245c9c380a3255a4abc3fd86e9254544de89a944f1416069405192ad255e015487f8053252e1dfc3fd8405254544d61b191df00aa43fc3be804b1f1f01440299249252e1f2e32494608efb069402a90ff0002449c30dc02b2a4d0d8e0d2805521fe0004893802b009e51740d292af01464ab43a4944f14160d8c95187fb0ef910162a380a3255a4abca278a0b034a1d243a29325009216342c285210ef6028c956908721061cac959861b08090d8ea278a0b06c648cc05192ad255e3e3c3fe87cb24d53e3e0d292af01464ab43a487790e4e1cac95985591273188442fc0490a411f2e1b1923300aa43fc02781a50002449c957870522ca47bc17492488e0b245c9c386e9834a4abc05192ad0e92169c9de929686c7015487f804f034a000489392af01464ab43a4872d0c864a8c1b192972786069402a90ff0002449c027802b28b9190e0158749029a1fec313d3db00f90d8e02a90ff0002449c0a4805521fe013c0d28001224e00ac03e89172a1e169c42f9164834b028c956836323be189c919872d0349189e02a90ff0a76028c95685432546150494b908721061d1499280490b0a16342908619080b168c35443638002449c05192ad00aa43fc2a192a30a824a5c8f692af11be1dbc2d3924922ca01441b580a529e64d120d2c001224e015487f91ed0056013c0d2821900f5069602a90ff01464ab42a092970a864a8c29d8001224e00ac84390831232245c99192d5056206941b184050bbf16740d044058b1a187c28d93650e82468c1fc92b2834b028c95692af00e601b40d2436380aa43fc05192ad0a824a5c2a192a30a764abca9485a7034b49249a291648343190c31e86a88003028c956805521fe000429d85430a824a8c94b80430b224d1c992851d0e4e1c443a092330c26188c46f92b3005e) (ReplayFast.packedGroup 6 0x1af49804d278d7a096251dc4d708ba140a2cbc5971476017c02e90b89477165c868805b2179165e027805100a646fa2abc22724f50ea62ab92f286bb1f141fa932c8147013409f807a80ab01a496840018b2e0d74051800100aa43fc84390830b6e16bc1d48029005e00b491991a30e7254021d4ca3b0002028c2da929700aa43fc2d492a30a7e0ea49054a3b8002028c2cb85b5252e015487f85a9254614fc1d4835d1232245c991938712124ef492486fd05ea0bbc17c926b24664a1c8dd802f0f8a0ac489392b307e6468c01f941c944b060c99a49598eb60b422cbc78f06b915b68dd814b27450ea600080a300aa0ea487f435d8146000402a90ff06ba0ea602983a886bb028c000835d075106160c283e686bb4ab43a6805521fe15041ae8029005a468c0159127277a15b4919874500aa43fc95685410e9a27144e189211416165c17e840124d6289431189592369289602a90ff042253f22cbc56d24661d1495680a300020154843908315064acc204862b058a46d41a28959063201ac2cb4959858a03c40e4459781520a840138187035a46d42cb858b27510d7602a90ff255a15043a6856d24664f0c1ae48d380d60e021aec05521fe01f403f913b06b91c16396802f1232245c99192d513d60ac46e184ad063e1c122b6c05521fe4ab446992970a821d3401780a3000216a42b64939805e052c9d191e691a7028c2da80009057052404047058e9e01446e1951707b2186e26585d986e2260c49145b18e9e1cb440987788adb4a8c1ffc157272d0ea62da92968157088ca4440a38156028c924805521fe45940269081210a0ea4893948f0c464ab41ff9233005e0da44ac807d0a76150c901936486d31cb4017874f009a246448b932325aa27ac1588a0f1b86545c1ec84ad06ce0da4228c9a112e60cf21ffc0a3249202ac023948f255a1d3c31183a9224e015487f9165009a1d148da8a2b0a4215dc2c892970a764a8c4848141137e27149cb85d928862484001810904fa02021d4c3a9255a02ac02383ff283a4acc395805521fe459409a80a50056013400086230a4214743a285772466114448c870500f9114602a90ff0056249c99180cd0f8a0ac4125928707d208d40e443ff8146492402a90ff07524ab43a791650a761ba448b92d5009a545ca278a0b08a20ffc9434451814649243a780ab008e106c8ef877b03061c9c396872b24664acc204862b058a46d495f81cc87ff028c924805521fe45941d492ad0e9e1ba448b92d513f248b493543a9a91e02aa1a1c5a50b3502ae051924900aa43fc8b2804d0002421c84191a3005a47bc9438223075204cc03d8917123a077ca87933723be02ac3ad874f252e4ab403887370a96503c2d285b10b5619343548343224e05d4052810b05960c0422683f324650d0e02194348157028c924805521fe47bc94391a3005a45940268223075204cc03d891725aa523493580ab255a2464991830124661f149598a25114e13d495a40ab814649248f7928700aa43fc8b2804d234600b411183a9026601ec48b92d52a2e5234935891d266e24649919379246601243a2856d254602ac22883e90c360b12055c05521fe45948d191ef250e028c92483a9009a00b4111813300f6245c96a9517291a49ac48c932326f248cc2b692a30a861d14024841905a20da41b3835b289e282c00087c32102421c84190850efe1dec407872b256a186c95982c506860ffc41580b50156128c27788d31246241c4bb8a41067223246cf482ba2ca468c8f792870146492402a90ff075201340168223026601ec48b92d52a2e5234935891926464de491981730adb1d14024805521fe00b40268223026601ec48e933712324cac493816d224e093405280cb019a0cb42bb882b0a46110c49c41df922e24ec96a8919053e307c20d817f0e160b3488a81de8753015487f9165027a468c2b683a909da015487f91ef250e088c0169165009a01ec48e9337144a48cc415c049105625c2512c91d266e015487f822307e6114249cc613034d20ae1f484508adb0ea42b692a325ba0f04935456d865a0ea427691a300aa43fc8f792870446028c924802d22ca01340a0807b12364e842b6926b06be0e922b6c3c10753468c02a90ff23de4a1c11180a3249200b48b2804d07521bf42b692a3028201ec48c8917289e4c8c96a8a0b291a0b44935835b10560f54196861b055648ca415c00100aa43fc3f8882b255a150c3bf461b80aa43fc8d1802d014649248f7928722ca0134111814100f6245c9c38919124e0cb41a29127014a033c2bb93250a7624242a492968adb0ea437e91a300aa43fc8f792870446028c924802d22ca013469392dd24d615b403f8a3b12320d6c493932307aa0cb41559233068a449c052813514490aae1f982aa8adb4b7493591a31a4e0ea402a90ff23de4a1c01691650ada4ab496f8919122e0c0499192d52466186c1f9835b243515b629d87270e5a1cac919893925650ea68d1805521fe47bc9438223005a459402683a9027a01ea1d4c0a324920ea4956874f2346015487f91ef250e088c016944f141615b451c92968adb15b43bd43a987524a8c96e926b2346349c02a90ff23de4a1c016916525be246448b932325aa4c841ad861aa5bf015487f804d027a4d8230dc0a32492015487f9165009a000430d82d0a5bb))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c38b851f0aba156c18a4901848e092499a8493091612741aa954f12020e0caa8824704925554aa18026aaab3b647668ed506be0cccaa455438926122c24e83552a9e24041c19551066a5524aa195550bce1794529839b15c55556121833515461c5c57080c314a617b428f55439202553c38b86a70d3a0d0c2dd4901aaa2122c24e83552a9e1a9c34a85a90b3616d42d482470492550c19a8ae10af24cd47e3902f004e02e43ad805f0e2e0abc28f895b0a762402aa1c5a9048e09241228eed101a554c76a8333004e1c8c38b871d0e422b8c28f87e12a8602740985553848e092499a4ae1848e09245708026aaa3122c24e83552a9e091c1248fcf004e0a8438b834320761d6c77a82a11f520cc41218aa300661c5caa88ae10a3e030c29d8a53272e027475c55519dea0a847d483310d4e1a542cd85e70b52294c09c8f2886871a9c34a95510686147aaa8c54d0a960c52aa7c24704922e1aaa6c74d272d552e9918a050eed5526123824915ae009aaa3c3331da9551603f80a300a63b342d38ee8a7f30a5c9fc55438f1a0c541508027057a1c923d4c7a90f5e1c92aa0c2a505460e0aa9fc6c1016202a4354848d04b154f61478295167954ee0fd8201004d54e636588bd047a1ac44d1553785be0c52a9ac40929e954ce1938388aa63138436f820326d954be36486cb1c9954b627081ef04cd54ae36f81f104d1549636f81f126d9548e27081ff04cd54763a089250a42544e076825aaa231794a635507a7f254165b1827716ed4fe614682811919020e4118082875f4fe469f83af04f631b2a80c4bb016a349a1d7c3af1c6518fe31f86a8a597135496553f9875e34fc33993f8a8bb02641e8945ca9ff22a493653f9a7f238caa7ec88509c653ee37088daa9f306dc20854d989520e44a6c54f781320f440bd54f58e860b12a79c6830c2d53b6273838b91061b7446d4387871612441c354e783722702a51c4bb294553964758883125d536e0368538a9b30c7c19e54d7816a05caa6ac8e12735534e2738798a9a31af497154cd9486232aa62c0e704a951d626e88f3296d0ebea3a83af2989487e1e7921ea99711cc99054c588e64c8473154798c1a0632990c3cf22110ebe69f83af28f24c8297dc4d925f552fe29b9428a97711dca5d54bd88ee5192a5dc8f90a05522636984d510e25222a5bc4b308d2140aa5ac395063e1e74064833ca96310c4a948436a77f1f1c72dc4d50da623321d7d4751a7e0ebca3c8e5b277e11dc25b94a51b8952be2ba80b2a94b13641dd84fe9cb751b44778e5aa94706dc1294e5ba77e518c73284d10da6396c6c854a18b9a28f272dce5f1cb6238c3ce85cd291951e63399474a8c31364a30471b8e3651e2a4dc4d709fd525e0c3949590aa1842a46c39526c1522e2598502a7c34f84467548983ba233c965d2cb04c151de4799506a8eb34fca3a88f928ed52064d08973067551de636827d1cbd51d669f8c6d04f251b45e954738d7a4e6aa38c46b0a0551b623a91de97ab221446d4923899a08fc49a89231326260c5ea515791ee4ad2872d0e5027a455a33fc6b9285d16062c0867f0de151ae2448485090e0b5c1c288d1086d519625b8502a8c7039c981546187764bd2a2fc31f072a0cf2a24c6bd2891517623c878b0635505e35e88ed0dae505aa02c57528091eae3d887ab0e49512e26488caa89323d4a17512d89ae44b2a23c1210705511623b9220a5e723dc97943af875e34faa1fd1a30c6934be51e881b0cfe34bc50e543988b613faa0bc5f10df503860709416a86b0c841d881210fda139c1c454318566102aa0ec7c71199505e06a8026a80b045405954038d32166a9fec73d0a414fe61418e5ea6030b7421a43af875e0a0c9808e5ea7a74c1421343af875e38ca9e7d3e111953986074817a9cbb1af495d4bd1897a2f42607c60903192f4635e9164875f12d46078bd1078e0ebc26e92f697ab109412f836c875f0ebc7324bd1981e0ebc3398bd109ba23bc25a84770a052f46730828117a90ebe9808bd11cba0ebc1e393219cbe0a045e943af875e371428388e10da613543e388cd148e274472f93210a0e397c4708e5b0b9a1abc378532184ee4c829e5c1b7081d4f16159840c9cbb11dc6074bd1a602303c72e8bd111ee398a9dfce5f04ee33929d4c5350e4939761408e5d274f0f249d2c8f7274711dc2834bd188ee141c1e483c717a14e6e2f8942ca70b06f4207538180d6009a9b0c7c714794d6e045831aa1ff1c5487f53018ce6303a647c6bd191d303e6078c6ca5a323dc2824c0f842209c413e8c0f26024b42996c7b301d20d52990d2bf19c94c0672f930122ca3392980c6bd19c94bce2358506a5bf137496ec8ef0a0928f651e88cca5a309e45e94d2f93961602647c8fb285d303e25a84bd191e34bc1438275181d34be62a82711a5d4b0e4c1836ea52f22f443883d9252d4ad626b845f0a05480e2729202a567125c1a852ad89220d420e1c1c325754a8e8d188cea52f26ac467528787761364282527b89b20e22935c6bd28a9492643888caa4670f644d0522d895a1acc064921b833e093a901c11d243147be23991df879a141a8dfc11d0711468e4f38a46a2cb039412c513b869e449e19287b6a22b011c97250ff8e3e1eda868c4d708a64b0a843c4d504c2232c0e8886d0871421616b8382a103) (q (ReplayFast.packedGroup 6 0x122c24e83550486551c76a872f1016257c4b193a1289e0eac2da8ecd02ea028c1438b5a8dfb1e843a883430052122c24e83550dfa3b3409f86271de224ec29f8eed009220a4aa388b30f9e3c1249dc029027e014c03e89192646554c76a872f1015247e4568efc8dfb00a43e486271de216a4776853f00a601f49cb89190dfa1d6c9918ed905de202eaa393831da91f260ac85a91dd91e863a883430052052c3d087c91016247c31385a91e49189e02988090e5215043a68626923f014c285814b066a00a4052891f0092011c7d28f51053a0abc4ad895f12c623fc494944f0196064403d491f90121ca42a0874d27b61ba2405c0290b4a052c19a90351012202c48c8969130e0e9c1ad80471e9216a478e917b01463f0c10a82230ed24c5c7b9842b201d202e35382470d3a1a54351824926460abc99a92148f931e840a5833500ee1d441a18029091612741aa86a70d2a166c3e4891f0af2413c817804901720a748f3895b12c6513c2da81751e42013440580a2923f1a9c34a859b02960cd403b848b093a0d543f3491d8a8616d481a484d923e258a3e4c6a70d2a166c3d0814b066a01dc1a1848b093a0d543e487e782f62e4a3e4c053029615e4827804910121e5c05c47a182960cd43a883430052122c24e83550d4e090c34a84990f420aa414e872f2376256c4b1944f115a1f242cd87e70a16014c2b6807b0a7e416c02384131e9a0fe464b8d71017a064447f47e78d4e1a542cd872f2376258ca27895f125228444ad829d02960cd403b8029091612741aa87e700f6202c0ba85b5205e20342bc87a6901700a41218b9316b629542bc80bd008e23fc0c88f4c8fcf002402680cf0af21f9a3e4c7a10ea20d0c2d28829091622b439791bb12c6513c0a58335005212741aa87c900a601ec40580471ebe22e41119022901720a43e788b909160aa424c840d10160fd46bc480b916640a23e4c48b066a12741aa8493116622e482585010f92403a3f3cf210b6a40ba3e7c80b1b391f2640584f31b111e8612382490f424cd403b88b906211e863a8875d0686006424c86a305de48c43e487510eba0d0c245849d06aa1e843f393168f43105c49d891d266e011c79d87a1089a310c1fb8fb9114e3ec23e4c2ef05f23e523a9c865081d1d463a8835b068600a43e4898b12020ccc397938312b6284c426835b0f221fdc3e78753007a12742498e891d5a054c98d8eb0931721344c58add807a3a224ffd323130d262e3fb8335074e261c99182af1203012401e8e98909b00f475e47c9893a124c3a8838507120d6c1a180292aa6551c3e4872f2706256c4af8a13274221341d388090fee202c83488b32129213624e849306b605640a58eed1df24c6c3c887f70f9e1d4c77447c980521a9c34e86950d46551c76a8faf02961fdc1d389871316249ca2780471e761e8403d800900a6033c90a85790b4e02e23d0c247048a084411182151f2a3d9c21582048ea30d0c245849d06aa554caa38ae10fee4ca43a887a11d32052c3e489011f191f26aa993290f421d4474c814b091612741aa834315c21fdcaa380290f924c5c42682f91f2a24ec48d93a109e20eaa49dc14b00521a9c34e86950d4624ec03e8053009e4854a3d8f669277052caa380290d4e1a7434a86a30a7624ec051807b1e1e014c02792151ece169ca9481f70b3602e42bc8c269277088c49d484d80523a640a5831b1f4a10ac7b3804f109a01ec10a893b808e3cea426c7490e521fdc3c886a70d3a1a5435189191236513c49b93a114161e8c64e87790af23c3c2a080b90b4e48523e4c7470ede1d8c7cd8fa500a61ca42a086268f431d44245849d06aa0d0caa98ae10f22551c3fb872f055e257c50887a08ea34ca4245849d06aa0d0caa98ae12a8e1a5434e86a70d46285c0148ed51d121cbc9c1895b25aa1d4476c80510fa11d463c887f71daa1cbc0149383264628144ad893b27323bc43b182f9262e3b8c76a829d0032122c24c80470e6e3b3c205872507e6213456e8d6113fe1d443e48f01111e35ea9ccc7490ef214ec2a08ee9008e1f2ca9482d31d9e3b4c3168417009e0854a605329807a0d0a64ec36502720e9a570d5471f5e3be401486a70d2a0abc4b1944f007a011c75e8f5b02962e1c2cd90570af22b825c3c6a70d3a1a54351821f014601ec99480530b4e40fa570c243049a3272480c3610eaa01441d3939905a10d0e1238249266a0d0c245849d06aa091c24982492a8624045708b8707092b86aa3824704925524aa78ae120ee0d845c38fce95c355245708247049215e4aab955520ae0d845c38fc6aaaf091c1248b871e2155561238249048a04c42f680272aa31c5c28f554faa92091c1248ef906c22e1c76c5547aa9e551c77a4901aa860d0c245849d06aa1a9c12384930d2a09242cd802705460e144808f112a92553caaa8ef4aa9f0cc419a8fa89e233c441b2835f1fa53c46353869d0d2a1a8c78883612651240612482451201550e1a1848b093a0d54353824709261a5412482451fee3b747fe8f912a860cdc2cd802705460e147de954906d63c54480c5e702610d0e245849d06aa1a9c1238695049224047fb8edd2aa63e4419b95430b36009c15187171f7a0d0c1578fe912b61d6c02f92d505a2091455e85a90bce3c540808a52aa873e4419b824704922b842bc8fed004e) (ReplayFast.packedGroup 6 0x2e4817829d0662479c2da940f12b6258c0ba8f210c92513c52a8b71014a01347bb81d30145032e1238249266a032c1c080cf0492091409f8e891d7a3a6475887fd0662479c0a9895f274232741d38e8d06b6064e0bd8130827f091c12485430a823cc4776945720ae02e481787fd0662479c4af89632742513c1d383611f8e0a8c3e580271eee011c3e78f4c81970e0429d80cf001212742459553069e1f242a080cb1daa3ba4017873d0b1e445428d85a71d9e188409f8ecd1dfa01341bf8211042a2be2065c02b0296153c0658faf23ce163c88a89631eb6513c5c340cb8ffa169c24584990e7a262c2c780470a36188420980cb1e763c2419891e713fe3272065c7fd093a124c2d38389029600ac12180cb06623c3c052804d06ca237c0648da30326066420248df96ba17cc65a41938192064c5768aef1209032e3fe814b0056237c493932323ce3c3c052804d06ca032c56a8ad91ac2064c48248df829600ac48c89870f9e32741d38f0b0f963c422a7c6a70d3a1a5435192150a9e40fa3e4d553019e3a2475e8e990a9f1ff43a4872d2a96479a202c91900f50e06aa98b9f019e2b841c087fd080a3b5477c802f0b4a3ba42a7954c81071cf4041454f8f9204fa202c0cf173e2b84015814b1e9209146bd4381973e10140678ae10012310c015814b1c060e04245849d069e090c2d2854f11be338c6c780c90bce3962701c74d00a61e5c03e944f14161de4393872b1f6215642c78c9b8c42146a621ced50e5a00bc6218ee90e9a014c7d04c43819e169477c88df0e9204cc3bc949918852e7e0678ae11e622e7c77688131c06554c76a872d005e310ca278a0b0ef21d243a58ef91936191c782c549281d2e7e1238249266a033c5708f311e0a3d0c1c04405819e2b845cf8f31080a00ac7a195531e9355341c0c7730d4e1a7434a86a3242a24e48888051009a013c81f8fc31e3a3dcc1c0842b06353d0e1228549075d101679887f11c06554c76a802f1886513c50584049887310c03e8211009e2be657c8ed29c07091c12493351c053cc60ac814b1dd92e7e57080cf173e055400488230fe2033c353869d0d2a1a8caa98e031e0a4854888903e9e0b00acaa64e039daa3ba43cbc0530f2d2e7e5708009104617cc46fc5a70a9e033c24e848b092612641c4813f173e3c443b793172a52237c323843905d6116c1a78bbb07222e4209fc13f02963b326bdc54f075d35e6353869d0b7128d602f8a348273029409c911695c33a24067824704924cd474c91e722224c8c75e8a050492091c99a8e990e5a1dfca108ae08107163c0414c43aa8a310a64dcf011f6a24e48888053009a424482285b51e61310e040882b02b23bb25c9cb930ed21d947ed4b93a1221db47e9452b80a614aa570cead102616947584add8f264ed2457c2a105460c4a426c52f075d20a639e890a819f033c7f8884d184e2b740148edd001212742458ae10a7600f475085430a823fb47f48049008e163c1a78f911e86146c45782b112c6513c397882895f3091c1228649040d2b86426803d019e3fc44268c2700523b747508ae12a4e2be45c98fe2984f1cb40248f9097272e4c45290049727513c5058b5b8e961dea57cc919264601240238f9126f23d0a570c05300a2013c7f48fbd0f963db256ec73d00112136004884d13171cf42ac890b8b1e147a457c6230c423d0c1fc9000909b033c7f88249048e009c38b8fed0ebe213429d853d0a423fa432b8538909b0a841518315048a15841d740cf848e0924067802700120a84245849d069e1c84399878b0f711ffe20e8af88f432b3413a8b0c8ebf091c12494b88e5f1c643df40cf801212742458049007a011c1a780cf016e3fb437e878b1ffa3d0c7c8848b0d3a124c24c88ad2002104c45988a107f240243cc90050ffe231c70146fd80321264351852d8f2648c21a1c75b0a7e4e5a067cf431d4209143a387630ec21d7c7de8fe9200a0144a858f6d019e18b41888231287a105c4cd896f138614b2067c247092612641228207041e08c421b40b7906a163c3de4009891612741aa83430dfa3fdc76e80491f220cdc0238f43007a3a8401482af12be258c494944f109a3fc405b8fed0af205342a180cf001201f205bcff11f220abc4b1944f066e0a7475082430ab21cbc4148fe90a16014c2a087a100fa326c0c880b7121520a646f88288e5f3fc47c882af264628143978ea10e8e22bc2a08fe90b4a3ff449dc7f30eed22be7c88ea1048e09143d08211042a54dc1028f6c909b012476e8047091612741aa8f911fee0cdc7a1848b093222b4800841307f235e2414c5a71eda3c5409a87ce8f43213415746fd86861bf43d0480b848a0eba3d0cef50052012401e80472a8e3ea475c8f5502961e843e78f7f101641944f5895b25aa20a4415807b0a82014481d87cb1f9d20a612382450422088ca1e82072036105c324842b2076266c7e7480b80521f3c7bf947b2076014c89f47cf809e085403d47a19dea2464991938323ce0aac3989065203622bc83d4751814a04e406746fd891612741aa83430dfa2b7419a86a70d2a00f43a8859b1d6215e40a987e68ea3122c24e835506861d4437e803d15ba0cd412180471d22053c1268b5b0b5205c237ec7510f421bf477482470492169499a87a11dda056440686fd1dd201dc3a883430052))) (q (ReplayFast.packedGroup 6 0x3ad417c8ea68abb03fc09f824502e2097c5b941759d3a028c750875b1d12029409f804b126504fe051813f1dba052409b8ea100c23c5209fc155029e050c74480611d99034627f87c8819f541c5e040bb8e2e009a051c009014602ec065c73d007a157448540bb814602ec15180b68177028c24e84930492091405d80d101960e140988247048609241228091004e2afc552809904e22a02065c0bb14aa122c24e8987069e032c0678249048a05d448f81311dd229d43f08153172e04fc409903482eb02ec00480cf0146032c4c3848b093a0d3c52a813f02e929d6353869d0d2a1a8c77483312429034605d8a55091612744c3834f0196028c067800914ea04fc05d80cf0146261c245849d069e0914124835b01a204c253ac24504920d6c0988a7501a32a8c0688f8d06c23eba068c33101a12a8e76c83611df1034605b809901a129d61228249026205d609986a70d3a1a5435185b51dd2485481a833123ce204c4af93a1075613dc82580b710422b8a05dc48b093a261c1a780a3019e29d405d817506622b9405b49319e4a0d7c7e541759f1a0d7c78740bb8196033c53a8153092612741c1848b130e0d3c00486a704861a7455187170e422b5c552833101763e3478780570b7e042c498896f02ea3e348bd8fa49547028c05bc247049202da53ac0a3048e092405b80cb092612741c180cf1db23b340a3835f02ee295a52ac6a70d3a14942dd8525091612744c3834f0196028c067800914aa35e409f8a7494ff2f245b280c9172129d60a98247049200f40138a75101629fc198809d14a529fe0a98249048a3e94409809d02621f845364a758916126429d853d27fa3e943108623066241b47a8841307f22b6a52ac5250d4e1a7476c8ed514aa3bc448085b894ab14f434b85b094331c843df49878146091c12482a10076009a48fc49d0926092412281310b6a0e12065ceed019e053c065824704924cd477680a3019e1274123848b04920d3c05c83310122026401380d18486091455e8aa304e229fa065c24704924cd477680a3019e1274123848b04920d3c05c833114a602de01e8026814702dc06586a70d3a16e405b80cb019e028c068813f80121274123848b049204fc480490d848e092499a838092031ccc3c98175903e1ee2068cef11d6a413c81a8f3100a614fc015824704924cd47d294a70ad9032e05b80a3019e002424e82470916092406581751de23ad4827873d266a0d3c7d2833101a215dc4808249048e0a8c01380471ea21f2c2a48f7b2a52146c10a8659184924062bb8249048e0a8c01380471ea24cd47d2848b093214ec2e395290a36188432a906d08260fe46ba40d19de2092412393351f4a0cc41518027008e3d4479880290f963dec3e78919124e093406841758196002424e848b0e6605d43c9881f05de0d3c3dc47c1911610e20c9c22307e631020bac0cf016e0024065848b093a09241239335069e05d479882a3004e011c01481931daa3b3ca3d8ed3009e08541bf891e83271a7435385bf0492091c1518027008e4cd4014819301723d34a3d8f77009e08541bf88ad20b5064e0c982d305f2124c24c935528f610e20c9c54b2a520924123933502421f047d78193066219945a047c186b6092412382a3004e011c99a802904861a7424988030f820cc479d935528f64cec7da8f67009e05fc48088c711663ee2480ca770e0e2dbc53a8a19017624323e0c78b172d05d612482470546009c023933500523a247588ebd1202054c40183311d22122c24c82f91d4e102c15583f312be35dc9d08833075613cc76440cb816e033c123824901963a247588e9d02a605d475e83610eaa200c99a8e9900660cc41d38987130a4c8c50987c1270505d60658e89019e02dc758815302e9285603e93b10fa1032e0658ed9016e033c7988a55048e092499a8175291e51ec1c08ef91d9e3b4c10a80bc8197033c05b8f3114aa091c124802b266a032c7c6948f28f63cfc7b4804f042a0dfc4568fd68197033c05b8f3114aa05d401580510196064c9aa947b00f642447c189170eb2108c50a4175891612741248247266a0d3c52a80b7019e0024249881f0b6a05d41c1831108ea1f220c9d48f28f63d6c10a8f828197127412480b70d4e1a7424982450f860e140c985be817b0144a4887d0816f02f405180b71d6a033c778814b019641a424e82470916124c12485a707123c941b29335069e3e941988171171102f605180b7017a40d20e2c247048601142008235038902f605180b71d6a2b5415180cf1de2002424e82470916092439e93350b1e009c1a78047017a06462ac8c9a817b3d447d28331053a014c285814b0056122c121849920da104c39883f906fe46ec6b88c970322256c05e88fe95ab02dc52ac24704924cd418a40b78492091c245849d016e04fe09f834e816f02dc00447c98f92237c5c783951785237e1c88399172d1f265c48ba3073e2e723a8c05712650e06017802b1da9032e00480cb0105074e0229534827f0a8498e40cb89161274aa9834e8147002424e82470916092406580a3266a0d3c04140a38012032c3c98381019e1274123848b04921cf499a834f01463a2474c8eb1066200cc8f3853d12be3ab449485b51d1a1d442bb87be8147122c24e8249048e0e0499a834f019614ec06782450a8615047988eed28ae) (q (ReplayFast.packedGroup 6 0x4c41bc85b885a304ec77a80bd1fee057c1a18249048a01b41d68130817b0aac7d4813b1dea1274123848b04920e3c1a883430266057475c802f05a201b4321802705463f3c2a5884d0b6a3dfc05e90768a9701441558fa9005e04ec77a849d09160e3c1a88343026609141d7807d0a96513c8328a0b0b61190e09d80431de90b4609d8ef5048e092481d82d11f9e0a8c0358043004d0b4609d8ef5093a0aac245838f06a20b441a1c2430492010c07942d185563ea409d8ef50266057475c802f06850aae1238249266a190c1688fcf0e0a40ec1558f7f00d2018c4518f291d723fdc4848141138a248417e8081044a406a155c7050b8a1a9c34e85bb02763bd4020824304920aac7fb815f068a03ca155c0611d7207441688fcf0e0a40ec02586430b8a09140ac82ab13e2420c49c8759075d24e610c80808eb30b447e787052076190c3ad8917289e4e1c505875920ca226440987790e5641ea451c7052076190c1688fcf00d24c64794470580e201b40338eb900963ca40a08f7f0c860b447e7813b1dea010438290650e9e4ecc80d82fd1fee0d7c507881312d625bc9d0944f074e01f4196802d12e210047aa47059efe3ca47e7849d092612642a58301060a3fdc1c1901b086a0d7c20d8da88c870b447e795530096190c75c853f0a86213481d90651efe01b4a478f291eaa050401683050f9e077c80d4643aaa6019c81d853d060e4192168c5c50d4e1a749be82d085e3087404042d182763bd402082a1048e0924013413b827617143538695016a166c165d3250cd646d209dc2cb1d7200ac0a6813b1d0a08ec7d482d120ca150c39682f11f9e0144321807d12721c12178cfa905963ae416890650a8604ec79480b5048e0924151806b00120bc480d822510562464991937929de3d52168c13b1e5202d41688fcf05ea01ac05142d191461cdc1658eb90b8a1a9c34a80b50b361a7424c86a30a7614fc168851f26be40ec50b801300321d849aa8621245d228e1658eb900a200ac0a6824500fa245c9c383af0eb3152c484903a8c57014403e42cb82763ca42e286a70d2a02d42cd869d00c2261c0048379059616e209dc13b1d7203fc2e286a70d2a02d42cd869d0b760b2e033803d016e1534aa8413b81fe171435380b50d3a04ec165937b01450b2e07f85c50d4e1a742df82cb203604ec01580b5048e090c16882e905ea1ba47d4906512321cb499182b10f8a4de41f4907b1eaa011c31581cc85970bc409dcfcf009a04ec05280b5059a41dc16886e927620b2a168c5c50d4e1a542cd853b0a7e150c81d90650e6e26f49af80130cae503a165c0a5027601347e782d11efe0a7c01586e91232245ca279387020e282c484835f20763fdc1659517286e1c2c832890502fe3d542e286a70d2a02d42cd8737008e26f2165c41b0596108c80d80011146419417e91691f510b467e7804d109a1ba448b9387121240ec3ac92d52a2e105c16847598e9e1d6483290830a9610c2426c53f0a8640eca3d906485a3245c9c38247048a242481d8071109a083a166c36b0eaa4612083c29f2a1e4b5416882cd020e1c2c0ed88fe930f092412280611842002248ec53f123914b63948778819f090c122852d048609140674933970209c45b440bd843202f248fcff10a823fa2485ca8904e22b1a3f3c977136514b62968b5905062da2296c28f04ea2e021a4c24704860d221d2c53f26810aae7e78f7f2076406c829875b0a7e4eca0bac2ab0f16028c0ba8e8d00d63a740348e95055614b41828ea708363a2475083a51d720cd4245849d06aa12642498435027e2e3408c8d631b020e6427f8d7c8a5b028c0ba8e8d00d60aac1d28eb91d1201b47568e9d00d23a5474c8311055e256c96a899b0846228c76243a58556028c0ba8e8d00da01ac74e80691d42127424987e70a5a3af41c2836110020e9444d8ec88fcf0aac05181751d1a01b4756806b1d3a1d6c0348e951d123a8409f804b092612643f383311d320c147538435083614b474e8ea1093a124c75e838506c2533c6d884f310663b2241ac8350b711f9e05181751d1a01ac74e8ea1027e012c2ae8ebd0a5b0aac29680a28abb0d84a8687d08a5b007c24c86a30eba14b2155c0a302ea3a340368ead00d63a743ad80691d2a3a24750813f003e3ad415583611d7a1574758853d13e23b143b287e70f262144760872b24251f9e2ae8eb11d423a2409f86a7093a122c34a83551d72166c19a85790fcd157605181751d1a01ac74e8ea1027e3a2415583610b523af2155ce8d00d63a8475a831902360aaa1d2ce951d3a3ab434e849309321a8c762843f0ca618bc2118dac85573a340358e9d009601b4756875b05a225ac9d082ab1d7225a499191e71d321cfc0348e950026090c1d2832d058a11b42008e91049a084c59e43a59d1a01ac74e804b00da3ab43ad82d112d64e841218245074e0e9440988111d623b242ae8b59051e1be45c0455d84ea09ec23c8b3c82eb028c0ba8ead00e23a5475080731d3a0d7c24980ff093a0e0c2ae42ab866a20241d3417581fe1a9c34e85250b7605d42858e89014a028c009849d0916126415582eb0e8a262c2ac852128fa0d54311840f05890aae051806f1d2a3a24750804b00263a641558e911216523c18d490b848e090c11a8348855700cc198829d02fe23fc4ad91e70556) (ReplayFast.packedGroup 6 0x16ea321c7930d4e1a743f787b70b761784447888d0bce34f4084456d8012004c1ff804b005601f448b950f1451153e08380a3009604fc0048381010601f448c93230a9e15b22d8c2d9070515b681a8fe914ea27ac7cd454f827e0e040048107010655340518077062a0b84037813f00960e040048107010601f448b9387003e3fc47d28ef11e4a3dec2b6813913de1cc48349071002300448364083a772028c009891f010615041ffc98b0a7e413a041d0351dd2150c81780830a9d0dfe48f8fe91fe23ff43a49396820f028c03b8073020e0c521a4c5471051041e004810705cf151c168410780ee028c039831900da01c40258013027e0b9c7a181071e4a150c79041078a7600241a485431eee3bb47e393fd005602941af8623020e3d3448b87ce86933bc47bd8fcb126200ac0528107122e07143e78f508557020437482aa85cf124c051806d093a01cc1c18071003e00247de8f151fe23b747b68fed0e9e00ac2a192070dd23ff448b944f0f261d9c96a8a0b28b6401442890010e561de43f8880f0fde234480442d18b1e4c92166c04706910aae10c8ed2853b0dd42e14263848609149fc80ce83bf164c9e64195956609cc566419182ba058c0514167a7a24dfc59e413b838e104a05dc247049202ea05ec0611f39029e38c87b8806714ec03e4009801202f42ac9052801302f482980090026202c0198f2900da0184034903b1d723dfc2a090650ace1cdca47947d1dea14847aa907b02ce00ac309817f042a3ea439883f9014d00ce0198fcf101600240258013017a414c09d8f7f00c601c475c903b0a8241942b3948f28fa3bd4015813502ce22e40ef4167a91e159c24e848b09320c041828355081e25c209dc009002602f4829813b02ce3ae4017802b1f523bd43a2826282cf002404380090276004c05e905305563bd40458031032904ee05e90530276002402580bd20a6059c1558ef5014a097c14e808b1d7206448828916853b02f482982ab1dea090c1228b59049a3d54004801306910646004804b00260a720b3c0330012004c05e9053010e06440b3429d80f61f3c108819586923d520c8c56704c605b43a2831482cf002402580871d72086403d89172a1e097c1738ef4827704cc15581371de900ce4058009009602f4829806b00e601940378f2920763ae47bf854120ca159ca47947d1dea3d5483d802b026a0854177837f1f5100260c88eb9059a00240b380330612406c05082110492091c01382a31f9e04ec832946929e2258483d8f5528fe3dfa0c8c13b20ca09241238033004e0a8c7e7874f02ce0b3400480bd20a601440c88f290b4e40ec2a082d0832309241238033004e0a8c7e78167059a3bd409d9065017a414c24e849301fe04d453085412076169483b838d06d6295a019c2cd1dea092412393351f5200cc05e9053007a011c75c8f55032215dc28b81952076169c79480a5026a013410f824d00f60334494891a832b04ec83282cd1dea00cc14e81670012090c285874d0a82014c1688f29014a04d43748b65179624640ca890485a3092412282d08323092412393350276419401e8eb9093a0b34245835702ce002477a8243048a064481d874d0a82014c53f81351e520b46098835b06ea4ef45478fce8323011c7aa803d1d721274166848b0492091c99a83571f52059c77a80bd20a6090c24c85a71e5204d40c8874120f6104c1fc8b5f171603245d541918492091c99a8fa9007a3ae40238f55059a3bd40b380bd20a6122c1218499032241ec20983f9029209345af4167859a002477a813b20ca02f48298247049204cc0b781671d723ca448680a5009a4cd47d4872d05a2011c7aa821f049a01ec48c892726460334158857707f241ec185c74103210b461238249004e1c5c2f3851e859b02f4829849d048e122c1218249059a05b499a80430b220b42166c0bd20a60aae0218591279904ee05e90530ace02f48298ef500120aac81d85a70b4a3ca483b80a502763ae409a804d05ea0b347e742ab80120bd47e7805f1dea0c2c75c890d291e22e4155430b817a04ec82942ab8492091c99a814903bf3ea47aa901b044601ec48c891726464b543e287bb20f6225c841413b893a122c1218249060e0c34051835102d600dc07940bd8d4e1a742e280bd0b76077c09d8ef5008602f479482ab093a091c245824309260924122854b00ce15347e780270ebe14e438b852106160d447fb838306860d7c5528abf0caa0264138827718690c2e09d8ef50086077c2a68249048e019c01387170a421d7c29c81690cb202820efc13b1dea010c05e8f2905563ea4742823b1d7200bc0a0804d07fe152c7e7830b2036077c03e8919122e0da499192d520ca1f143dd907b112a420a0efc30b203604ec77a804307fe152c7e78eb9017a3ca4026814105563ea40178543109a41947bf8737145608747aa81df00f50c2e75c830b0a8622e4832430b82763bd402183ff0a963f3c75c85b1017a3ca4026814105563ea40178e85047601f41b4830b20c90ffe05e83fe8b6302f4155813b1dea171424e848b06a205e41a1454b848e09241518073004d0ffe34e86a70b8a16ea168c35101f502f6168813b1dea02f47fb815f0b8a152c0358fcf2076171405e8ff702763bd40af854b00c23ae429f82ab1f5200bc3ad83fe8a971a9c34e8249048a)))) (q (q (ReplayFast.packedGroup 6 0x15241ff40bd88720b4a026c0410635000e0018009009a0e04026800906d202f40658008809b1584026408380be020a03ac05f1461013603a80030012090c1248175019e010c2cc804c819f3ad4756874d054614ec00482470486092439e80430b32009c29180fb0096188c196834d1d223a6401a813880eb1e3c001848b0926126403a82ef115a0bec17c88b3081a3a847608e991d923a9c28083f509e637c203ac23b00121ccc245869d09261a5403a87930eba1bf41bf8901115a028c1a688a1116622e43db88db0a020c442c980e90fde02844b0835b0df6084406880cf18624022067c6950d3a1bec0ad80ce81a33f1c05c905f202a3ddc817905b0eae4dda03ac23b00061274249838500ea0aac1ff80611e22077c0688087027e12742458b89060e0d3a068c13f0916124c1968087061e03420efc0090556004c1ff8d7902d6077a1ffc00300120e069cf817485570da400440758d4e1a7475080750d4e1a7403085c28477002440f86a70d3a20d2001c00907fe08ec00182ab07021a9c34e842b00d6170a215c53b06d10e0629d837f06d34e7c05142ab8012000c11d807706d20dfc48082ab01450da611d83691af108ee11d800300121a9c24e869d0926152c21580a300da0e0c1c083690b7d10ae1ff853b273e00221c0c01f0ec21ccc3c9881f0fde0e0439243ff8006157c405437f803e1ccc24e84930f26207c3ae872507021fbc1bf85a90b610e0634e849309321a8c43d88db114e21621bfc6a70d3a1fbc09685ba86d3002411d80030ab620a2155c8b9069a0c4211dc0130086028a0e2c28f05062fa2083c27717e5020e3ad930c80eb170c24e8493070a028c12482451af20584098401180222d140cd8b5e8023067c0ce8b3c8007002403a80030a764e7a001c00300ea0024123824304921cf402185990a4603ec9e6832d069a04cc7d2802f01063f2c151854b004e40d4025806b00de01f47928f7b1232245c9919387270626ec4f7873120d241c45c98010810700bc099805100fa246499193830e621884836400380ea010c03a80090b32000c2a5807500ee00241218249009b03ec1a68314800701d4004800301060134014802f005a1664121824901f60d3479d873d0c46148a026c00904860924021804d02660712026c107008655340048243049240bc2c981df02c203ec78e832d069a01347cd807d12ba27aa083c04302b2041c48c807d0102014c028804d009e3c747e18f7311a610ac112900e820f4c8c0ac80090d4e090c34e86950d46092439e85990a4603ec310832d069a27ac90a8fb100a61d34395807d293246e2041c009048609247f480530106041c03e8919289e4c8c505823b0b3203ec613942084770024196834d13d63e42083c2430492041a0e2c59901e9000e03a8003010704cc041413993d64e249de40838012166402193cc800701d404182a30476000caa6903f0e921ff400482470492010c013813900961df2001c2a30012091c1248029000600bc0e28139222e4e0415541398d4e090c34e86950d46092409c9214838b090c12481c48557090c12481391e1d08ee03a8009048609241bf8107805208ea041c0750012090c12480830e9e041c7f482ab272e08ee01781391f21041e041874f00ea041c81f823b055700a49cb423b820e3a1c02880b5001208ec12182490556164c0ef80fb02c20d347958faf005e0da403e42ab820e40fc00482430492415c4098797038b3ebc09cc34d0213166407d41078e9e01449ce408380ea01dc004824304923ef47e18fd300a61ff43cb8f8d0e7e0d340208319058a03ec20185931fae3f1c3958a2c80eb00240518013020e01d40358109010604e476c8fc31fa64d044c58fc68273028c03a806b021200240838083027201a4025813f0e9e0aac0158edd1dd23b4c0e28ef9146a4ecc3958ee311323bf2155c74f0146012c09f807d122e4b546e182ab06c24e5c7f442ab8e9e04fc9cb903e8273028c025813f1fe23bc47e5906900562852041c0a30026020c09c83ff206904e62a082aa821301d42d480a300ea01ac083813f0702042481a8ef11f9600aca4f4109820e01d409c838100121e4c051804b027e04243a69397277a00ac4df873d1dba3bb44d388132256176a084c1070146012c09f8fe9205e204c0844381923a413c2a0902e838b3bc47698ed91e0215044f841398012208c3f880a300ea01a40358107009604fc0848139005600b41c08ef11da63b6476785410e9a4ecc0e28ee2827304fc051804b020e01d403587f10012208c084801302720ffca4f8fca821340d4774902f0056150c89b4075820e028c025813f00121a9c34e854f0e7e01d481a8fe91e3a3ba405282ab0dd2245c96a950f22f63f0c0378f730212042c1ad8365207e1e4c3b493b505ba1c143c9804b0d4e1a7435185bb0c861edc32985e70bc234f2155c543205e14ec16840758146012c09f80750a821d342b6806f0e261d342a08ecd27860aaa2b6c5410146012c09c802b1dba3b347d18ed882731d342a0813f272d01d6051804b002604fc0048ff11de23c9401583ff00fa245c96a80751ef601bc7e5875b13f101d60048ff11e4a3bc4051801307fe04e48348793027e012c015807d122e543c9c380a50a9e1cfc08380770d4e1a740e889ef00ea41c43b493b50ada0d6c32187059046) (q (ReplayFast.packedGroup 6 0x12ec5e44f8d8c1a1aa26bdc4bb037e35ea3d2c6e30f493e0e062879d0d6634ba353c1c30976090c36191a713320d2c3538a349eff16fc2de85732751080e27082029ef71b3c43889210c020764a1f4bd589c62f527bbc4e1086d1e9e37187a69ee712ec0df84110082094a7b6c07104153a362708e8c94af0f6c52b4f6986260c6c03293169ecf23843e64a7f91c229fa7afc2bb1eb71e1c18b468189a625f43404d79837635e2792c4dd1e493d5647794b69ea3134c3e383709e9b136c9674f4990ce219451c4f438dc6544279fce77111e389a79dc6e325b53cc626d92f49e5713442698d5a9e53366c0608d069e433c846e94f2591e22e22790c1011ab13c7611c8665041d3c563b688ba9a5f17441cd84d30f8e34ba788c773062d3c3e0f6892a9e1718343294f09a7824c5a780c4db0a053bf63b487ee9df31a6406c80b29deb309c4954ef18a6216f2776c60b10fa21945b24ee98f5617043924ee390e207648624edd87b610d276cc6e31dab4db403492ce9da712e40df80eb04a53b3e96489209d9b309c13344198d1a1a442e1436788320d9a762c52f1d831b6c2dc4ebd806e028275cca4112411e66370875f0dfa1e621b3c4cb083a0d9c8bf4d8f8dc64db46c792ce9d6b12e415f81bf08153ac6031820a9d5b0b043be4ea7802e082a750c3c125893a761e085069d330c6c1898e9580ca4fd2748c06522713a360ff93009d1322143ec4e878d9e2852101c88b040610e2742c1d5084d28c63ee8a30986b1f7461a4e598d86432a711c8eb1711380e6f9820a94431b942748a209be70f740c1840a9ba30f742064ca3895612a465147a7891e0f743d2cc27259d1bfe3d386ff0f49370e16988d30b7136c643481bd082136be3b288909b471e747354d8f83ce309a6c0c867057610423eacb2f01fa1f643f186428b6303f43ea85b09af70ae42054d79857210426bbc8bf1d012e263ee8b889ae31b84a884d638376102a0d3c2d7086d068e43289ea800b069c00281a29ac30a9c5ad4d3d83e209ba671c68d2805327635592e29937230c19284a28d031a041b74c7b84d2240e0f6890295f3238444294fa81e303c457c41e589d203fc0f24c43858231064338410986b23ac9ab4c318f16210a607c1e7181d309e0959410984b073c3214b898dc21e62096c7c32951049e0968126825304a45c44c21857e06ec2084c17a48a476c20d927e97970acc18b4bc9837e544a4bbc97712912f0e6d781011a552e8e9fd801327ed2e7e37292da972f1b143544b93835e06fc0134a21944201ac0f24b91872e0e8c6e84329892e122424e8328971b31ec0ee8c169717125c244840c9713048c0134b878356009a5b9d36d25d2082a5b8cc4f1c46075c6954b6587be21625aec3df10ca4d8a2e0c5730b812d6e1ee802695f31b0c12d4aef85b204a41c346a7835e009a2ffc5ff0c690d0e34a86a70686166a576d2bb15da0962194d2f10652128a56ac4c515a92bb601f80f695c312ec56dc259257600fc9fb4ad991d61f3256ac4c31b5d2afe1ef84a2957b01bc5104aa38086148a547c02104150cae057832a95031b94274933a8fd71fac39249318d8224c253fc885125d29d6442852694c3178486548458fbe0ecc4224a5789c2128a0e1c4bb0385295615d831a85cb1c9452a82e5086d295643f88890e4928e63eb87db0e4928d625d92ba946317ac4244a2d85660c6a515c4d32919202e472880a847714f411d452d8e9e14b2514c2432a7d19ee33d94f2943f14f45164a178e9a46e21a5c015069524363a0890c942b134ca0e484d89b62132507c6c925cd0da613c836893f31cac5ad42ab8e620aaa46fc39711bd27be14b953c93d712ec9e549d787964cb2120c051268906061208180938b085ca3f42db875a0b6a465c6d3119524862678920922f1b5448b475f8dc21d7a3acc6bb0eb1098e373826292b3017c4ac455780c6155a4dfc4bd22c9070e36081c2937b011c51547cb80e21f2a4ddc05d13dd268626d92189333090c4eb4987896e095a137c6e304dd15b639f856c87ff1d041ff44158ac610524b8c0732a51257602489709273136ca9242db89ce1fac16d8a1e92634aec12c80a90381232e26a88ca92530b5ca0549218d9e492248fc87f11121ea248ec6d709c6236a48bc56f0bc616fa486c51b0d865472137c4e5025e09ba480c0e52945234607394e6919313841ed81ef08ae228e4428438911f080c9154681a59223344648681084310844d0488d8976095a428c11f02e521361e38504906b1b8c414c11f259d207e26f9084901713243e3839914791f6637284e911b51f3e0f784e108691f363ee80fc8f2f4b3c1d7477d89724acc9e2475f8fd2220446b475d892212141e287b306a91d662b785e30b351d5e44188d68e3301ac9fa46a38d4616fa389c0470c524ff2382c6c304b11bf63f187248dd3179486546a3a7f601b42dc4643910252aa2d8c4e90dca03f446d87d92955164e0d793c8853313a414c456d80820d34162455b80e6152432395288a9f1e443e6454b93324db2215c02f0e5a28e21ffc0471be50e0635f856f24510dfe0318183044e082a1b4c27104fa2da2155c3f9056108ee02f8a2c83bf0bf420741918bc250a20bac41b04d504fe2c787b6827301a410740cf80c20642001c0cf0006019c2aa82aa81a303a43db40cf8006) (ReplayFast.packedGroup 6 0x17544a2866511a925168af894522a9235673b81891b4604cc09c86e111ae16d446a927d239a18bc93a490d82660f54127843d03124f6423c9313097a22ec33a890c91ab13d4728443d83123c846d188830312355c9ec847902660f541279313257e235433a843d075e17f471385d522c21c6409c8c1691ab1e3c9af443d82660f541278da30312355c9ec92bf0cea0ebc2fe85d5087a23548ac880522b61e4c60548d5917e12f412188d525e221ec23c8c250f3206dc6c0443d826610f409983af0bfa17548ae87f922b110f644184790e321b845c6843d062d355e727827f1aad10be21784a29f5f2b340808af0984b22fc46a92f110f626044698b8d0f320dc43c384a326e60c5a5c6c2a1056e0d1c612443d8116027c21e85fd284904e64c08138928b10748a247d5849e368c33ec4b709ba445a216cfaf17190de62378d80831310b40c48da306f21b9407e8f9911a613a49b68133128a1e1c3ea8da2885b093c0c48c5727d90de67448da2831310b46d184e90dca093c12188bf026619f41bc8f9926da12f40c492f1184e42160758f5b836a094a33ecda309d21b9412788bf0cfa3b549b68189067f13a4744838b0415062625e82430312060c19f82528cfb10b46d1813306f110be217867c9e532014876442d9b46093c25b8f0108d608a63ec84b71e0213a4372936d085a3b547cc80fd048622fc33e84a306c60cfc129838b0451093e7949085246614246d18f5b049d428688c90a3029e43527adc4e91b1e0ad47ad4157a1ca05440ab90a0a1cb44840a490de9eb71f6443d84790dca4b6c07e8f9911a613a46c78f5b0f314216559828b16193d6e04a8f5a9e53093c6d184dd21092606010801d0261251623c83190cea02544b0485787ea0fcc8c6437986f20f5233ec18906e11766a7e8da2849f093c213cd07051639421f3c46d05720254188437190ae0f9a127d4231b461374a5b8dff1b461374a118e7f1a0e366c79483a104e635643ec80fd0dca3e6443687c325b64db407f8e2703a2093c6e983792745093e1ec84af047a0c7c26583710bb225fc4c0867d128a27a44c9824f06720fcc213503f812a0af418b4da39b463a027f1c4af0d6a486a74ec4731d393ea611e823f1921368e7f18da31ca20a4423c8c829b473f8c728827f1ab209b47f18e5104fe35641458d071cfe0e8c91793670266374c3e38da31ca209fc6ac86e325b60a2c68392bf1cd6174425e8b2f1f5240fc9228dfe9f5304cc945927f0bfa16a404f90e49b47374c3e38e5126ce0f547d4926f0dc6408c96d926d1c4e368c22191a71bfd49160db8ed305661e9c20552078d8606d4903492983d224a2919d233051609fc648523399b609cc69a49b7936e2482917d3ed1fc73f8c919924508ee48ba922c4b509b64f92919ce9d1fc548a643493849fc748a423b8fe3245239fc6ac82731a0e12dc51d85031c4e13646e987c7020252243328e76996734541398cb29fc748a423b92332452136ca5b89391cfe140c25284b71b3637fc6838e271cee08f47f18fdb863e3f6a919cf3b245348a4917cc8304f23562915c467291548a6895942281e312f4078521589b646b27d0c4cf1f41484e25a92b499ef066467b4da39b46366a903c0ed04a946ee1368d58a37340fc6ff517f80864fda43ec87d22fd46167dc8ebca2ff221c3d451698c962242787cc271e1e009a8b2c60d031a126c3544d058ed6341289fc31f095a241a62bc4b718ad44e61e793ee9d0b0f642228e84a26f1c4439f8f6887e3005401081ca867727a448383f10675408e97e8793204544ae25b84db222f11d428151159cd6366c3ce8e7e8f4b1b8c12192f10d8626642b792e90f4944462d490caa20b118c21b5029972240a46dd509588f21e2c18c50918046007c0984af989c62be2842c4b527c9420e2228426a0f712d41e092dea0ef132c91943e387c610da838c68d267121662a880a08c1f183c42c506d899e3e8443881d927c541a626793e10851419644e88a910b1417e20f91daa0b713940979540a0af538c18850538042005c07a504f89ae50e27d0c6cf1f41412e3e39488a08b118c25a83c1293533de0ce8cf6a07f110c713503b856a025418d50358b52099a817c4491ca140a65c8839b1c9d3f5e24083d71fad03be15a80ef06a5408e38887eea037136c97b50158782136c25a93d4a01f076449f4e798da239e21bcc0fd06f23e62804c4d708b61402802c7610e4907960f28370a0030f3c47093ee9ffb1e3c18c4ff791de236a7f8c3cf11ee4fba7f6c4e3110a23bca7d492987c224a21bdc37907a90d8e1bd83629fd3116c2834fe384da374a7edc4cb0f8e1b3c94b4fd7886e0b1c1b74fd389020fac19c493f899e21c49f1892090c7218c49f437386e607827e7c1ff29613f2e1de84d90a013f1e020803f08151fae254833a83bf077c20947e58fca1faa753cfb91d4e03da7e1c72d05611e563ca85c29f7b004c0e34fb98036004c07b4d638572358a7dad3f711523e527d8cecb100a3aea7d7c1d903aa353a7d4d36711fa495a78ac7811e290b8e15282a30709049e09382e29f4b1b7499d4fa38e7e1ee27d0c871119d0b961ed886710ca0b9243cc8c310f13e6e7ca9412870f07fc0fc802685c70e1ca9982e3004d2afe4608abe9f2b00fc020841095db1a442ba8aec86c702bc1b14bc98d86))) (q (ReplayFast.packedGroup 6 0x208447b8f9b15c2144c1a191a7069604c4035831895c3436c5d184bb15c2094c347831b14aa0ff483281e09f3711bc057882f104e049409592452492144e898882d104e2084289889d11523e6c865868f16ca458451c5249979222a48e1524591ee11bc05785b7105e209c922831911a64b6c4f7524588de02bc1b1882f104e12ec570869314ae45664698318a2a71afc28b941322213ed634d86a50b7102be05781c311ee19b44f743698dce0da252bc24514ad02be05783c522b131063c58a2c94330a941a8454b808603d2097c6af0d5a38da057c0af0a9611c409788391082286442f8c410cca22a42088f9b03761ba429093f10e22536a620c4bb0d865474a7c4a1991ee152c097883f143211c4092916121ca22a46bc8903047104be2a588f7025e179441e8c411433286486d4c4188e20494646831b057231046468902943311c47da94a2825f152c47b80af1432454c419812f245f469c86d412f8ade11c4371812f0b724b6c1698318a2a711c4423885f0f0a229c20881bb0a4128662a5847111ee02bc6c08a1911523e54a5190da9433286439784710dc604ac8728665115214e420892b70e7e1efa6c0c78b108d152e057854b0bca456441c883f08de48bc1dc83431302454c90d806b02620d2c29081c71b0148be2b786e3025e16e490d82d32a6225c290dc85f062d4566057846f0f1644c642f831a8a9723dc3c5846f22c2152c420831906360ae46ab806b27ee04948ac454b8f1623dc2a583b91aae11bc8b086e3024a04ac898915993de12ec5c98252a26303e49fb84bb15da35ec96685b907b60b4a2a5c46f0f1623dc64683190636211c15c82bb0e5e1efc6ab86e30a964ada7cacf9527ed44663cd80029883439411c4a618c1a45623c6d3250a364d9462045c1a1421472275c7370a4102be3c680af078a10a6159846f063502be3c685eb22320f3c41c83b9015e4fc42378675113a22a421484eb097609646ab80a90256470a275c429282629848da852308220c5c38881c726e201ac98b83dd22622602214c2b9008e1042195c4cf279e10a2057d119077220e41e7878d11d601b4298852f08de19d4454921b05a64b3418b82a1057627bc8e180af024a1704275832aa43722a444e846f07b6486c174840d097627ba90dc437087613849a151198f1a11bc18d82b9063201ac47b8675115244644f7454b8b6601ac0978c270a9607e41695119a38604946ab4b3f8d621abc3568ce886d34da41b486e726d22cfc1448b5886d30da413b8b3c86570cac39250a1897606fc0218252a13f428488c815102b6427a8e1c4bb1ac2103c20682a1172546361e88178a2c30a84a334c8d854232328afd3250821038e071802694331c5c50c515987ba4af2397c7110e5d45563578bd8a2a700540098130a2a31b8454084e908624db28a5c9dd0c29451656382771555450e141828f153d44be35886ad19f52e1e01f8b86991b0a8c1884c0d8506071613b8cde820f071408381c5181a0a2464641c5852a0712083c27d020d448639e851a95471cf455144ab895612a4653511f97620a3466350e5837606ac61349ef8dce27bc2848b6305122d2286dd3f92a0a0a3c1418b58a1ab1cf43df50918d5e352282fc6af1c7940a625d824316b74bc45ad84a28e0b039c3824faf84fa2a22313c02b0296189a195c4bb04861c7c1958abe9e431abc3568e669b4717cc072817a9aaf1b9c9ec8da31aad3a56347818c9b4709f414a8b769aaf2cfc1418b4898df1b243184a8f80362a3a612c6c1137d305e1e1809902e216a40bd4bd5823e54aa0e6c01d002607325e1c11f2a592e3636881dd04c12dc62b780e90bce4d324bad45f12ea28524a9c4c50da6239445e839f094e0c7c50a8a41149227a489f89150fd60fac27c494589c220d2486c11f1f31235624288da845308a462b488188ea2202414c6e309b620a2440c507079a02c45f1424f87b244fa058c0b1071e093c6d1930f205212dc637442d885a2dc23eac4dd245510f6360825883c3424439240b19b464c3c058418988c60b5c0f0881e8163368c05886e111b6121446b8bd50ebe0624127843d0faa4f6423c8d571e42389c440914722a2107420f9143128a44ba440c4790266234c2d488810f1e0ebc2ea925f246e1074927488188f20c64119808b27f6094a058c1891b46093c21e87d527b211e412188bf0266221444180b124ae24348a98137027a05145e18faf223e1b8486d92610116027c04a8e950bfa48f4361856f01b6106c354802703164722058c881110621ec44287d527b211e46ab8dd31e42389c73b84cb0162451c27a8b0d1a6a0774368912f04c2254c4c188d50f1e1e1c21887250dc21f8c2b985c291ab452c46a87f9283e366a058c88310f622143ea93d908f222fc099871902721b8405888a1063102c609989810486022c04f93fb02620ebca7380b10baa184435486c30bfa48dc8e1841b249d25160379316921b062409987190272389c91e841b239123564408885115e452c7b487f9100a0adc8a7914d0f26190a3eac4b725bd10f66d1930f0879176613f8d58887b17643ea81891e4210f40c493d908f204cc1ea824f257e23540c48d5727b204cc33286751c4e0ebc2fe85d524fe4584953813920bd235621e81891aae4f6423c813307aa093c95f8e27121a1e3c17a83af0bfa) (q (ReplayFast.packedGroup 6 0x8847a58b9b8cc20dfa2a8d01100be3f02164cfc900be40c20a3c49b092a0bb41818437247e2e6c17682ff0606020c78b8349140e4e8496a82c9028e45ec799841d1e35051e34d84951f823c4c0a38fc90aa21e5a0a3c813028e524a164c2c924612e6e24d849505da0c0c21b82ff01063c5c96a849f17ea0e0c5cd923122f60d846d48f2ca4633c4c1b28fd51b531d9c8af4b9b859e36a47898551013a3f240a38b9a97eb0bb4181849b092a10dc91f41398a6a2fd404c8d8f02713c5e96a849509363efc7f38b7f1ede48c421b9007083a1eec4cd80571fd63c5c91fc5550c9208bc5fa5231a70e24247f591598ed6457a041c2ff05da0c1c50180831fe63efc3a78a8328d2400a625c7fb1fd61d9c7ff408394060c0c17f82ed060e125424d834920323f348ac903700be020c43689f1083a1eec21b8f7d12de08bc4e18ead0c5a0dfc7a99019091a125427f84f10442312a041c30705da0c0c501834922b240dc91880831f9948c6183907305da3f341b0906b231b1d948afc8c311820a843a28724a2b30c1c176830305fe28ca8a1c35f0b6a3c9a519cfcd2032230c24f86a51182128434d84950d26126c15087450a9a34143929073086e1d9c20e838520d60d846d443498076230c46082a122861d1439287470ece28cc3bf935d102641e41a49058a28b28cc541907ea28745148a151538e9a1d3c7e251458076230c46082a10e8a1c943a38765228a28cc7e8877f0196204c7e45145a28a017c8a9902728d227e4812515394662a0c2b094690a3e41fc84c858f147e204c82e5145950651a48215143a2864d7482051438e9a4d7451990790196177482c5131a03e032c80b49ff93fe0eaa86ac6f70341421e473944a9f9723dc2358fcaa0cb2f943ce8bd8a01f12dc1294ff7896a0f242824fcf813246327ded36d075d3d562748f549f5f13747fb4f7f8db2136c9b64f498ade4cba784c499092610d2778c14900f53ba696b89ec9dbb018405048d980562362756c75b277536c64738e82887b12dc21e4d81851a324a6bcc01d1f7935561ec900e98f70f0425a912c988313943728f9926da079c0944c0f873e13e25c6c44309f12d9645e831f13562852130c4d504c10d2e121834a925313345c6484d88c224a2307c46d1af1127625b8f00835b06b460742ab806a0aaa245c4b510990f961f2860e80071274001879b09160d52132c05f04c92bbe369908692cf01a44b34a198f0648c24a0c05f1281209e25d8b931ac2104a39ac4cf1b4d0136237804c815f047c0bc404d815e01341e58c4082131cd4756404d809a20bc4138a19015e17cc0bd8179023e042406f81c301ce29542914109820e43448ac404d815e0f4405785f302f2045408d817b009a12ec06f80e727be470a026c0af0be605e408a817b1b0220cc026810895db2e4c51a4ae1924a102a551c29514f929861418fae945b121421c4a19815e223ea2e866d107b19d442f4781a286451215fc1bb057e102a2e1c6750cca14e21fec4711b61083e0d58a6083671b2c36686c91aa902be0d988f71aae083c41780af108223dc83881b325c6436a107c3fd041e20b441388210b8612ec0db88a9116e103c1ed83df212a295478443dd8c42103a107c1b311ee355c33288b7115223dc0d980af041e0f6c4f590da841f436c97181b713d6106411c83dd00e2083a34fc69b0d4a16fa2e1c1b311ee436a299c01b002603ca289c76f0e490ff60d988f71aad0b064b8921a837b166455141b3815e06cc25c85c3104220b43f087db0fae20bc1a183fd0a2622dc454889d0cda195c3be81bd058248945b287248a270ff42e181b3015e1b9c45b882f097220841a18f490efa1e04160869f14723bb433b43fd8cd6170c417882d104206cc37180af116e22a444e867507fa50a428943fd8efa0afc16084b9068614cc3c08a3907fa183c0e38027279203641aa478189720d0c3be840f05822b8234fc22b125506f650c888f037a103c24783dd15d9170e0d983c508de06cc05786e3145a12e441e87810f0a226c45388330b7e0d0c34f8b6505731c941928ee8837b0f6c2708fcf1db906ce37180af057206f42e18827105a1f6c3eb882f10d2195c45b889d15de50a49128b6522be06cc52a93c095df195c371940f00e209a2576cf6d04cd223e0d980711255170e15c8869037a1b8c057951108de4c9483245738e2214e20dec66b057106ce0de81b323ea24aa15cc0af0572208437188370b7e15cca8890d485731b8c05786e708de0ae4417883f108254442df869f0b8622744548b6504da1b8c2df85750b7a28648b08317259a0aec7bf8c7b0ced170e37185bf0ae63bc48da85c310ca219c39280190a45170e3719064857311bc37180af0f160c6c15c85c311524b3c495848f090a103c11593708b8711bc3c5831b0572295418c86e3015e1b9c25d88a92262454c33b8eed111e3c244168aef1432170c2f28aec9e13211c91f87db0fae3c228a9c46f0f160c6c15c8a550dc602bc2f585230a9250a2577caef09ca54cc8e1513193d6123c9675065a59e3e6e247848508192b861ef8a3894330b4c44789708853008400b80f68263061c0e340af815e20bc09888270851144e45491b50ef90d0e1508a18826302bc4178827104211bc09881c322a619ac992831a826311bc057882f0fae1f6c3f0882d104e) (ReplayFast.packedGroup 6 0x16481b8f751d5e410410e844d07d2112c9a88a83209a224c821444b8a764e54818804912ba262c28f832d207a15dc3f986fe85931d1ca8b92d5140625bca27896d266e1c44180805906060b243f883c5089613cc75b853d0eee3acc394804913163aea279c21d089a0fa44ae444b80b21dfc75b821d089a01fc1f4802905890c0e74b8f7d1f0a15049a88a831f16224c7c342c9859214ec6a042c99b660b2475f906b0a82386a164c8bf1c561f1c714415b80b20c64078c78322bd020e20e84231ee101767e08f71202227c4813405985da0bfc181805900ba056c078853b1312457c42f94690c46020c8088fc513023dd2041c9890c4651a429e844b091a126c207876522a6125421a889d110e19b4280808314064b541648fe71f8240842a887d085930b247df8f6b1e823f647ef821707ee13cc61f42c980be27b47b787d11f09020e04182c90eed020e46088bf112222743b280830eed03c60ad805d00b214ec18182ed111203c24ebc6f9128313fc47e40f18d361a84329803b091a126c3a2885f0a3e51a43098623081e0b1407889411387409c7ee8f89130b3d8c4e290989283123424d840f22a6125421a89091f823dc48088f47204a108c317817f128237740cc8ccc921324247b58fc51e823f6420f862f07ee3772484c41d12123e1c79c8f750e560fdc427950913352426484862f1303410c4e28f4a92131074712488980ce056c02c853b06060bfc01d849f0d4a123434d84950d26126c35082a109fe4db43a2946f0a3e51a4408840f031a4aec162802701ba02cc08a80a10cd21942408c74513791a7e39587768ca3436c9198b81178209d45b4444f820e483c227827b04e2336a227cd35050e3242164cfff0ff2402a0adc0590a760c0c176803b092a126c031815b086210dc117864912c248fca078209089e1a7a0adc2ff05da0c0c02c805d0a7600ec0ad885f12c2192c31182c882b714ec01d84950936056c21b837f05922582227c69b092a059496742c9a2a614ec01d849f091a126c3a2885f0a3e51a4309840f058a275c07483550f36032c227853d20c2112c89882c91f923d3c82e841d109e545c1fb9508889f123424d840f092a10dc8088feb1f8a411c7a59043206210741fb88131bc1056e24f8495089e3fac7e2915f0eca0e1482083611fd6404424684950936227444b88890a024134821837f09e63d2c207815a889f14ec29e915f11121d94388803b12c204cc24f848d09360dfc44e8897081e0b14196844b089e3fbc06581e306a9113e8a980830eee281c9d083ab09e23f0481085510ab9112e394872b20ba032c83f4147874e26149d092d5140e25643bb872b1fb1020e40887fd212d017618182ff05da0c1c24f848d092a126c80c8fcd1fe6017481b805f0eb6020c0a38417083a41cc8af8765070a41ac1b087d112de270c8d5837f1ea6227444b850120ea41bc20784f302b70fdc6d04147a03200ec24a849b028e10dc444915e828f3f3481b899b12da4cdc7f984f1089e112c108822107d23d4c1bf81830cae072a041c30705da3f3402e903705fe0c0c80c8f7d13da106c4b693371fe64064278821b089d017617f83071fe60bb47e68303010601747e690191efa106c24d8495086a127c0ad85b5070a051a0adcfcd20323df420d849b092a10d424f865081070c1c1768fcd0606406402c853b05fe127c24a849b086241cc21b841d0106056c328c383028f3fcc80c848d092a051a0adc083060e0bb47e683032032016429d843120e6107424d8495086e0bfc7f9849f091a16d41c2814789fe13c46d3408385fe0c1c7f982ed1f9a01761b0805c80b30c1c02c8083028e40da041c059060e020c17683ed1f99051e18382ed05fe0c0c02c8a331fe501768a1906a80b3020c9c392d506060bfc1768f1700b201748bd874f028e3dc4786815b1f1210744cd82cf1eea0d842da8f8482b726244848f74828f1d3c60f945b204e2624484901080bb0bb402c8083270e3dac0a391531f8a01749de414780b21a6c24a85551f79016602c81398e8e457a02cc2ed05fe0c0c0418f1725aa230445f8059027245eca8b8417028e056c1a4c76b0ca222420add38725aa1f44a8b8417118222fc32588910eca2424820414781064b543e88303028e3c6c81085b507da40420a3c08325aa1f449c387bb1e66424c2da8909208d04e602c82ed01064e1c09c93bd1f8904e6176830305fe00ec24f849509360a848ac843722be1d9c1c2854d0d36125409c879680b3051c8ac814705da0bfc18180831e2e4b5402c805f02b60d241b0918d20810d2602f8551091a1254167841709fe13c41a482211e96192c1bf415b893e12540ad405985da0c0c0a382ff01063c5c9c3803b093e1254150805902b746341c2405982b63f1402c8f1300c62e6c4c083af014204441c34981973601647898063013a2fd44c08e07040d2fd602c8f1303f2309a0adcfc50aa2123424a84ff09e248c41a48b9b18aa02745a4815b07363f242f58c5e9737125404f8d8f075d0d266da809f185d051e17682ff0606020c78b834914124cdc9c381470aa2126c24a8437091a22fc27f84f117ea3f147ee8b9b246238bc04f8c6310e2198462d4e2f875e38d462a887103e238ba918c2211e820dfc703c62d27152e6e703844f04422e6c7a04bf580be411c20e8e07089e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d1402481830456188c291885f0ab20f7482c905d00ea1cac791806904c90f762a083ed14062a0c84787fb074a14b477f859920fd0b2e0e982c90a82014c8af874702b60b2c1ee909909e71a5c54143dd8e8a2304310885f10d61564454840920c242747b18303901e00b411194510efd0b2e2a094e08593074c02c87730632056c74f805f0592188442f853b0ab2225c4548eb31d8e3b2c4078a3e8593017c8af8059091a126c761872b0592217c30986231d26077c1fb895d078a0b2c76387bb109e5422165c7651d7e187470042c980be14ec2ac892d1d663b1c11d87651d7d074e8af874500b21dcc18c815b11861a94250869b092a1a4c24d82a103a63a7c7578d050ece10dc7638ebf083a187402c848d093620442a48e9310be188476181df07ee25741e28de083a7457c02c87730632056c16482cb03a63f1481e8051068e0c0c397883b0b3240c47758543029a47aa0e9c2cb02b601643b983190d361d14150869311861a942508d05091a126c408854910be18840ef895d068e3f440e98000859701643b983190e8a012446186a50942123434d8693117e126c150879b05963414408854910be147c31081df12ba0f141e083450eb20eb647e88ba85971ca40ad80590ee60c64164915f0e8e3f141d6904707ba281449b915f0eca41043c8879f0aee0b2a1eed15f0e8e1ca41d690470eca113482043ada8b24f1a164d15f0fe20c0c1648fc5207a014439487f320821d94823892d0a76217c31186211e9627ec82142c9a2be1d1446186a509421a6c34982a11a0a1d9c16490930fe60002164d15f0ece0b2483c8fd50e520144496853b10be20443108f5d13f6423a164c7f30ff61c9c82a854710be204431081d39eb227ec83f415b80b23aa47e0915f03a640443b0876706324064810815b22be1d9c810876120320b245018a0725aa269c1208f1b22be1d8480c87450092123424d88110a92217c28f85a70c4215dc80b840f0a86176c4ae814d068a3b92164d15f0ece40843b090190e8e1dfc2a1901705ce113480f41d3a2be074c3c1901883a7457c02c8ea91f8201443b9854106322de43a387f10606407c511864482b71fc43f98303203d01760ad82c91f82017481380591d520c0480c81d300a2230c35284a10d361a4c15087451a0a4044511915f0eca408434d82a10d26230c35284a10e8a3414808804900b23aa4180901903a60eb444b9024875b1d3c395823b0ef2405c3f9898b203d074e2a091592021017602c82c91d523f040288f7102b60c0480c848d0936516c4b792d5289e280c02e81d30a761504808881112ba0f7442f41d393f240940e98f47005a46ca02ec15b06020b2480c8fc11ee2516c96a8a030e9e01647548347203e01742a090111b521134810405d8e523f047b8945b25aa280c436874f00ba1de46d487f320410b260ad830105920eb427985011ef91bfe2d38f268a030c047e693c712de513c10e886d22be14044ae83e9145d14061808fcd00a20d14779802b00f604d40a68f2720a2169c2d4877089e7056c16483ad0936125421a86ff09e60c0c2808f6b1fa2107c10e87290fe620ac628853b0cda217a280c4f306061d2c1d68051278e25bc96a944f140611347c0821d145e0fa4181895d068a3bdc0158ef089e71d2c1d687f1078a13cc3bf87770a76150c2a087290e4e217c4ae83e9145e087428047279f923f141738fd089e7280c50492d5266e4f1c7b5841f09e51bfe164874b02b60eb443683010936125421a87270dfe0f144438f6b1faa013c10e8831105e20947e48fd10a861ca43bc88bb1416074ca278f41005a01fa443c6ff0e4e014451f854312ba0fa4517821d1f0a20c47bc46ff8e4e0c0c44387291f021bfc7e848878e961ddc50192d510564f1c4438fd4905720ac028892c90573dac20f821d1c3219d462847278e961fc418187271fa23dac7ea8729110e1dec5019387137620aa443c541105736a47e247278fe20c0c3a580510f764b5450186ff1f0a3e0432285411b523dd2181c8c306051bfe02887bb25aa280c4b7944f0e96087451783e90dfe24b403f882b0c8a1c9c01482c5068e0d1477b46ff843a28bc1f4853b0dfe36a442f88110c423d744e2908e8dff21b434d86a10ca6217c30986230c4224221d6c30100b23adc74f8e970e9e457c37f861d1d7e1d9c75789f10c5e0eb237fd45b25aa280c02d874f00b228fc3bb853b0e563b0c310885e8c3b230c3f887f31d760c0e1a38fa28593056c180805905920c0c8ac8ec686070c0c8ac8fdc860701448af87470ed641cc7c48b7f043a25bc96a944f14060c0c29d885f0c4618844c245978c8e2242164d15f00b2165c0ad83010e8e0b247e68e9f1ed63f147ee85410eca3f5430e944f14162a0c44b8fd88c3b08742a0882b00fe3b6c01683451e82074c7ec872b143e45dc7e442c98e8e01642cb815b06020b243b290731d8e3e24823854116fe08744b792d5289e280c181c82b00fe2a0c781802d21320d140e98f6285931d1c02c859702b60c0424d8495086a1dc4164841b1d2e3df47ba854114460c0a2a8d3872a29140611186231e71112e3118f52875b14ec02c8e970c3a3a4c311885e85931d1ca8b92d5140625b499b8969126e1c4418080591186112c18182c9075a0ee43dc84f31d6e3afc75d844d8e5224ea225c7110e8e) (q (ReplayFast.packedGroup 6 0x2e03a805d05fa0164055846f001603c49ca81351d6503c6055805900ea03c4501800b1d5e017c2a8400b8156016402e82fd1d4601d40788a0325aa45ec74785b500b201d43a780ab00ba0bf475180f114064b548bd8e8f027e105c46088bf1d7e1f4402d8e9700160d24763400b8156016475f800b1d96017417e8ea301e2280c1b080750ffa127c24a838514261d3c18288bf118e153c6eb8ebb05ce2122005c05900ba0bf40558ea301e2280c96a87d100160d8403a87fd22f63a3c3a7846f0296055450393a1140a0a7c44f88ab1d8e3b0c395884f0e1e1e444ae85471d760cb41a68eb3074e054c74541559d46127c24a85b5070a3afc1b08dc4829702ac02c805d05fa3a8c03a80f114064b548bd8e8f142614ec2da8ebf0ffa0d843e8805b1d2e10c476388b71d96231c383413f859e266c1b083031d5d03c605580590e8a017417e8ea300ea1d3c46180f10c8a1dfc75d87f110261edc2c78eb281e302ac02c805d05fa3a8c03a874f0a7603c43bb872b11623b0a078c81310123acc1688eba815701d405580f10a82014431240f181564b54501896f289e01d43a7805d05fa22c48af80f1027e11bc09a40f180a21ca439580f12006410c83f854311b215249cf8efe827f04fc2a187791026312a09fcfef20621d9c49e90588157014403a805d05fa02ac2a1854108de04fc09a8fee827f45ec3e8813f026b04d44ae413fa0b240c42da8f22826b012424f848d026903c6394872b20fe41741739042815701d402e82fd11861a94250869b0d260a843a2915f015603c409f87671a0a3ffc80389f9200622ac9a8900a827f03c47f5887320061d14460840310e903c68af805114064e1c0788fff0ece54547f540f1827e3fbc3fd80f0827f282ca278a0300a204fc0a581491dbd052e3a2934707da3faa09fc07d005645dc76f40f19416513c50289370e8a01443a7829f11861a94250869b0d260a84078895d065a04fc03e8007005600b476f8f450ada3fec3948791143e1e8c3878feb0aee34141ff9007109e400a09fc95d065a457c0a68edf0ada3fec3948791143e1e8c7f585770a624c92078c4011e8a00b490540ab80a201d43a7805d060a1f4405580f120b2204c0ac813f080610048478f5d0e5600b43bc94990c5504fe02887d122f63cb43a2874f2a2e230c35284a10d361a4c150814b212634148208f8f11b2020477d856d20f214b450193871d5a07647c28069027d052e02887d122f63cb48af886d28b61dc47c2806d027e3bec7c788d8827f01442b680a920f24cd4296818314163d74a27802d00f903c6055807522f6457c3a780512a2e01743b2813f2a3e23640a5815501e227e40ad81d30ada177477741d38bba41520adc7451186100c159907f1dfe16643df415580ea01440558a23027d052e02888d9082e3ccc8308f031026056403e8081005a08447b184010ada00042968a03270e3ab431681d91f1201a499e413fa2be1d943b3917b1e3e411c818945b102605647ba8f8f00d2014446c807d1dd600b40548a251e9502ae02887d100ea45ec8af80ab1406282ca2788d9027e1d9c0a585a91e3d052e03a8051144602aa09fc7451df64d1c1f69040815701443e8915f009201d402e830501e202ac3b2898b20f102ae07880510fa245ec8af87451186052c3b380ab0002208c09f414ba2be1dc4173907881e3202429640ab93f2457c0248771266616a43108f2e80eb01741828fcd00b23adc17e849f091a11bc0558f7d01e201244ae8075206e14fc8288135a2ee262c1aa40f188de0c1402c8eb705fa3fcc0aa80511fe6457c4ae8075065a40dc4f89073113e1d9483a906b10021572055c05d08de0c1402c8eb705fa25747e68075206e0cb402480511fe6127c24680ab1de60d540a588b7131641d482888150a7e236448d93a109ee0eaa055c075206e012415091771fe641440ac853f26323c9c03480a9004e060c7a9802d293d01d6196915f0e8a01447f9876720d601d4779834d268e419c82887f702b2157203ad15f0ece41ac19680511fe6127c24680b502960d542ae82e71006414202ec059092a126c02e815b03a60e9407883191f9a01d421b9073015640dc024834503be04d47a94345917e0f141e0854910be188433383ac83bf060c324822b1ed904d611189fb145e41bc1f494f4815703c40e983a500ba056c02c83191f9a01d483993c712de1494a27805122be1dc405583451de600ac204814d026a41442d48f26815741cc4ae83e9044a28ba03ac48d093601d429d885f0cda1884311906f1ea6077c11183f7189101d68af876520d61a6c3a282a10d26230c35284a11a0a40dc02880751ea600b4055407580ea3c9c034915f0e8e060c99a80a91de600ac0a49396881301f403d853b0446112c42f43dd91961b4c96543a583a601640788eb6868f230c4609004860716d475f42cb80820d140af93f6859315040298a2283a7074c164854100a61d140ad88c105960d1c7ec862110be21ac2ac88a908123f247ef83031e810d1e8af874728022a0a165c2c903a6457c02c87730632056c02e82cb0eca225c8af8747091a126c1ee81df12ba0f141a383450a02176c30e8211044613cc1d28ed08c3b1504a6445db805600b47684501a11e485c7ae44f38a8213cc82e8f6120fe156411187f318d50f762a0915f0e8e) (ReplayFast.packedGroup 6 0x126c4cf87c085bb05d415188c311820b7441242b1910e0ac216ec00b1f76054c765902b044a10aa0bac4172056002c7dd81531d9600bc24a849b1fbe10dc21a843105c1012e815800b1f76054c765802f092a126c025841702ea0b747ef843500e20b86826899b12d24c8c3e2909b112a221c7e1907485bb0b740254175892a126c21b806f0871012e81581531d96230c460869b0d42012c039806f209a3e2c10e8175213a194c20f862f1c2e0b842a093c10e6e41d20bac073209a3b2c0058fbb118623043b693c10f0e10ac83a404b809642740ba830d80b241320bacfdf0eb6012c84e902b00163eec0a98ecb005e230445f889721361f144ad92d512b2307c7c580690c963cd4448836b0eca425a025d02b00163eec0a98ecb005e3f7c02587bb12d24c8c3e2947d2135054e815849f0d36125424d86a102a6402c0ba806100ca019c0318f3507063f7c8268f8b086a0d7c20d830d213a194c3178dac82eb40ac24a849b02ea208c3ff88a105f610da411c00b1f760fd4456909a8fff05d4005902b091a126c456840d11424274461849b0d420bec50c87ff1fbd05d6005902b02a6402c460848d117e126c83a8823131241343a6888710ea225c439840d20c6204c29e8175007a37d457d8fdf1e2a212c448887d25c9221e0058fbb07ea225c84d4875a0ea208c4c4904d0e9a002c81581532016123424d889710e6103483188130a7a00f46fa8afb1096247c972487380163eec3968873264628143bb880901964232439c00b1f76479c9bc8f071eca05aca7848318d3612547de4825a0ea1d8ca81477b80160c4a186c00b11423a620a9c77b061a41d41798fdf02a605bc815800b1f7653c47b2937912b64b545bf8f8b007a25823bdc30d20ea0bcc7ef902b00163eec246849b003a004c045806700c641347c589ed12d251f4991840d26f23d94135c623039508ee01c8063044e02820a9d02b00163eec24a849b104a0c3483a872d047642743a5877b14064b541798fdf086e054c496945b209a015c7c5923f1e6908ee11d82f31fbd08ee0058fbb0e5a1d3c3bd8a0514064c8c96a937916fe3d947c5818300c610c41138265209905d60058fbb0e5a230445f8989209a017c11d90970eca09ac0ba841722d23e2a415c8a121392096831830d20ea14f48268989104751a445d47138d7a1b540928713092a12349b6899900aa4aea389c5e30ade1af412186d50d521c4c0768c27102b061c974848525751c4e35e82430b361c4c8c344978e26166a071c4970912102a06bc0d701c5204606f9222900345ac856821321751f4600b943a8f7f1efc645828918091efe13b827d17d51e8e190877e8f23277c4e6477f89ca46fa3b8c5d30ed70d3450a42e78dbe0b9a3a3c6930d361bea3a1c39b09a64d82397c4b50782406a322c4d70c89114e22993488e531b2c50a4727896a4bea387c4db1fed1c1e072834e8d2f17cc2de464588a64cfa315c3b50a59189e2698b648c4b1e2c424461d896e44b22eec79d1455176e00580b906663fba2a3c49f0a8d166647a86fa8b2f2384a36455d88d20c0a0efc33303bd0b9e08e82e68aa323b437d454f879a11cc296454780160d42298c4b725f514b625b84fe8a2704747cc44f389ba13ca280c8ef23dd13ce47794bc889713a41c54433892a20d2204c3d325e5100e2f3817a88031b0c073825a874f12cc1d343ed89d254921d6c6c329890eae1ed84e311450e9e1ed8453081d0e9626d947086c31b2c843434da5f21bc209bc137027a429a1a4d0a90292441a1a2d46d01410cb626d9358860b0f4c9d2430387a6141a17ec68d25750bc63708fae85d70edc090818885cf139496742d18daa1aa2167c4b31f9500161268221000908b613e827717fd078e1168eb083bf1cc41fa84f113fe0ab20e9c03506b9056e98386f082b3014ca8a415585022d520a9c05f1259052e9b4836912662d4209fcd5727b22d445e0827b170104e628489ef16a22f041438b6881574e547598541206101f63c887f30f4501d612f8b830cca320202ec3651ad5016646088bf0ed6165a005c00b00fa02ac03a800b05de016475790370a860172078c73f15b902ae055807500160a843a2813500bb017481840ab815601d400582eb05d20bbc15080f10e8604d480890371fd60564409877f1416513c17880811eea08441118f4b0c422592078c00b00fa03c43cd8139015601d400582eb05d20bbc80890371fd645140ac813e81e304e4055807500160bac17482a101e21d1409a90111fd6410c0ac8a83027f282ca278225010104d646188c10a2503c603a800b05de230c46082a1206e419c3b7873f0e4902ae03a800b00b23abc03ec76f22bd00b6325802c80eb002c29288c30d4a230434d8745276a16e402ec00b05d60ba4246849b0ab2217c3108623081e04d2024c8130ff63ffa016c8c1117e1db42198890801701640058e9f00ba0bf47df8075093e12343a2802d1f8a01247e482e7268e0d54237895c8093457c3b38fd50ffa1a6c15087450d26230c35284a11a0a3f742a18159116215247ec932513f215dc8c08a06805b01640058e9f00ba0bf47df80750e8a00b47e4855903c60b4476d86271fa100b64588fd90e561504029915f0092287c50b81591faa280c5058765270e513c7ee89bb00fa02047b5802d04223d04200862327fd))) (q (ReplayFast.packedGroup 6 0x1a84002807b04660b22002c04f0326012c11b802f02d61dcc039803d02ea0ac445f88fd0fe22274352848d0d361254349849b000a211c74884390b7608bc4b0883502ba096422740058ee622a416e889d001622fc0a393fd273e05043098623055e1ddc502932b2646479c7cb80051e7905ae02588bf11fa22a4005849b091a08dc2068065106e002c24f848d06a21a6c24a869302d6096403a8d6f192e0a3c6ba416b806e05aca788961257609ba027c237009e00ba0efc00b20223e7c82181df2079064e0258237005e01cc352869b03260ddc14e42c98c46101c33b81830ca5064e0258237005e0b640c9849f092a0e24164804b046e00bc0398fb485931dcc005831b091a1a6c24a86930df20594a7884ff257600f44b0826fa6da19420c9c02f046e0b5c025807311a608dc02586a5091a1a6c24a88bf0fc2275c2dd4073891a125445f849b0ede25c44cf864708720b4c03987e106ee19744a0414f807a1472039c49b12e2191c24a876f133e10e41698073133e09bc3b9800b093e1a9434d84950d2622fc35085c30cba050c18d8389024253c40508037263e052a0a1c3b5077223f20a0c74b0e92424a027c773009d04d69939378817b417480b8f79138a3d3a03fc41f1ed500be01788b3009501ee005807b1f2e3ecc1fb8f3c80f74e4c1fa83f91e8d01d600580751f263b7c19b8ffa805f08dc017804f00f601fc7a9800b0936123420588af1fe6406434d84950d2613fc95d84f1044232f461f824d013202547798ba9028609cc7938d1b0152240c9b6407f80f6013c0058fa720323fcc2468495007213fc278807f013204d405e8ff309e204d40ba8693171e35bc0a192e328263c9a09acff300163e9c24f848d1de60d3c198814f171d01fe01c8ff3203213c424a848d09fe002c7d3849b02ea24942068d6f00fe02f6199830880f701ec80c407f9fe613c40058fa7093e12343498ef3069e096419894271846086c7be407b801614ac7d3404f80160c6a017c00b046e012c19a83170d36125403f8fbd20323adc03f82c9054604d480c8f7d043a013c0058fa7005e125424d874120de1f144b1944f00f60c3482881411e4e156c1ba80bc80ff01fc324897080ff002c7d38eb7005e406481b80530592064c108807f12324c8c3e288a920dd064e80c82c903263ada164c00b1f4e3adc01788bf0592210437c88a911fa41bc11284ed07ea48343e241938016123424d842b03262494206826b808e09aa0c9c00b1f4e4064246849b0816064a215c00b1f4e40642468df30306064e0c98f52866b08dc025842b066a0bcc34d8495117e126c01e844d80c602840b183d1079a4b3c47e865d0412227421b4335801608dc246849b066a002c7d3823720321134295c3f507e641bc4928f52889b10ac11b82f31efa406424a849b086a3f3421fc41b043630f2215c22f046e3df40058fa72032123424d823328d2102c7a9906f006a0fcc215903700163e9c1798fcd1dd21f12215cf7d2032125424d898920e610e420f8de2866b2b84206430d827a1bfa184d39f20cd096e050803904b50b8634d84950f2d0b76005872d0e563eca164c0ab20a23adc29f903685633fcc7f7853d1fd50abe7798eef0a7a3baa132cf230a7a3c7a11acfcd1f8a14f47e4405d871e08d482c805d1e4501261c780491012415211bc8b7009508d62ed905480eb002c11a80751f5908d619983311ded05d6005849f091a0d3c9cf8546828f2084811407d807e015203ac3351dad012e03a90751172012a03ac04b114a01d4826807d1d9615040058fbb0e5a0b24a10407da13a012c03e817505ee051a0bac3090095051e03a904d1fbe012c805814700c608dc0058fbb0e5a51a484d89f904ca28140c1932305623d920a3cfdf00c6012c11b8075209a1d340058fbb0a7a418c01e94690196054c4b0908d1e0e04cc0b2833710123cd41af814680fb427403a904d0096002c7dd849f091a1a6c24a849b0d423e2c329862f00fa3f7c21f89f1084614f483183090196402c1a8908d066635fa03ec2f7009501d60258075117241d203ac075213a012c0058fbb0e5a1d2c0ba82351eca0ac49918a0500fa418c2a18ecb06121ddc409900a80fb012c11a8f6505624c8c502895f142201d484e85a5212e0abc2c8807d1e0d0abe3a5800b1f761cb44618777089a1fc4605908c80fb002c7dd872d0aee163c846833700f908d60058fbb0e5a1a9434989bd0c461cf49b2908d0aee08d4783859b066e0abc4af8a1100fa169484b42358c464d940258235008e05d424684950b22418c2a18ecb00ce028418480e7106a1d1c282844e82eb1a6c24a81751f790ac60058fbb055622c484d417580ea4274025800b1f76267c38888b1137a426c7b289f9264e0aaa0a9c16b1d7901d6452804ba056054c765817505ba41d4025830d00163eec396802f0a82508450293230561012e0058fbb05ba41d43968175009640ac0a98ecb213a1d2c1708075209a15042159421042208741118a031f163d949c38183140214aa170c2dd0016054c18b407585ba22ec83a817502a6002c151876f12e204d4169899f0cba1cec18d837506ee0edc1dc8f8b04de423479a90970fe601d216ec82b2056002c7dd81531d9600bc461849b0d4222b484d87c512b64b549e38fdf054628620bac17505ba41344b8876f092a) (q (ReplayFast.packedGroup 6 0x119c21f8a53073e29b2233ca5d16220e8456f415982b22b5c575839f15e505660ac8adf07322b8a0acc391072a2c420a1c2a70542050c242871308d610348d7846682971d6c0ac814b23810566211815924691d6e92a8159238d1d5e23a83348e9323dca3647138286136c568814309ba2ce40a184d915ea1c4c45e823f0286135c2608aff15ca093c583471394821b4c1a28713153609f45974713a7464e944708a1516691bfe4a5922c8dfb1b4c313446788ce22ba34fc69f15c9050e23a8ae5028613fa34fcb350f3a2c7a0a1c4a5096612dc2838aff115e1e2c55b8b35047a238415182a711f223bc44d8b2f167244143658b0707b2189c57a814304ee2b421c1c11d0705194e15282a7096a0d0c88c84a28c571e043d08ab28b1f163c14a82891555163e55982871619099635d8264868b19cc54d80190ce614ac47c801f0cde0d143398667003200940e5865d0c5622e4450858f0c9745ac400821b044242aa315c52b08ea45822edc8f928d9163e151801f004a0a9c1038f77041514ae2c786730032009429585db0d7a2c4c13d866703964aec2428a71106a2b422edc52b16260a1c55b458f8ce62a6c1488b128ab722ac45391608aa30a441428aaa87130e2459c452b8ce62a6a24dc7210e2e4afc25e87b7068511362218b06887f0e741d18ae2886b2adc1398ad0869304dc1a4443188f210ae04c8c8c8713239459a43778546006400f82a120ae22ba1a8c87106190cd63c588ae83ef07dca7443338032009415382a1081a102c43481c68287050c82d40f38032008c079918301ed0cc625b92f0861b0f6484142b5812a0ad4188406980d201c42c44309a0ca2e62170c2e1217e4734111916e85c30b84858821d23210b8610b821521bd03d600d801301e9064636d852f03210b761ed8457081d0b6627292188593047c49542b189ca05aa157c6d70aa10a761c8938c84df13641da92c484d71714a1642658daa178c37d4237822201520c5c4b70d7a349c0c592ba846b1b8c0efd2cf1daa24c20e9c4750c550086010801d2385064e758801712c1062e7bf807d134103c6190838325de03c41a741758dae23cc26e88da82d71b6490c805526d905863f486fc82b3107c20d923a8297471c20e91bc812f02c4534408d812e0234013407d815201f20a3d2cf0283121412c4135910a2472086c7930ece1c92041c4c90d9e4a8c31d407f91ea189203dc5e3048615bc36a86bb0cde197433980050e261aa490c94291256062c2708f6c80eb1804364863280e71aec2fb86fa80b305849fb404b8dba1d5a024c03d00ce153429c946f0702147a017c74b0d3d001602588a9009608dc01780050092016437c87730016123434d84950d2622fc24d807f007a0c4c0b78073108222749b692af04b2052c119808b00f601d44e1407f801608dc01780051e2101d6041807f1f8101663b9800b0d4a1a6c24a849b00ea0164218899f086e1d9c2df923f062d01664548075092a126c21a80590ee604347e08fdd1f923dac2a1841f1d3e019c03d410d80ea1dcc086407b8016126c246840d0d3612549b684350d2604d411992bb00f632ec68c827301322e9a09ac00b09361234206869b092a4db421a8693028201eca78831302d20f3412c844f0cce0722086c00b093612342068495086a016434d936d021a04d4041814100f6011c31193650396072400e870529e20c5a0a0cc3d1a320c4c13c827b174e0f346ed41358016126c246840d204e3e2405e843e821b002c0558316817b002c8138fb707ea4262055c0670cda170c388946e80eb1dcc005869b092a22fc24d8235015600f4a34889d086e01d4039810d042208cc05e853d2022411c7a590431f3e020c0e9410d913a02ac01e86a50d2622fc08680a102d20f441e688fd0cce4ff42cd851c821b002c24d848d015651a4206801d00c2021c132826b017a01ec29e81452022411c20e8ba680eb1dcc3bd4073845e1132024c005005e1dcc11b800b091a1a6c24a86930f2e3ef418b8313009208bc0b1825918da0176672828517a5013e9708c5517760a14669402d82be0962002c02d005e1dcc11b800b0636001434d8495009e08bc7de404f805a00140c9804b046e00bc34d84951f7a01cc00588c3093e1a94246869b117e013c77e8821105a0d442dd804900ea3642027c06500e60b8402780490d4a123434d84950d261a84a78931f09fe16e437c8138809f1a9434d81650b71012601b810c805b0bcc11b8049000a012c0178073115220c4016800b009e40447cf9043208e3d2c09a89f8809f0b740059421140a280c991938702b23a6c75493791d25012602582370016123424d804911521032024c04b046e064c00284950936011c31185210e220124203801d03064c5c44e843880931a6c24a822b1f7900160c9804b046e00bc039800b091a1a6c24a8693117e126c350800505e602ac45486f91082103447e889d09da012402382c90c4608ac290851d08721c442c8931704b20732024c00b009215048088f9f1e960894908404980163a6c7548e9304424842002c04f00ca064c0258237005e01cc3b988c30d4a1a4c45f88a9000a1be433988f50cce0ac477e939102ea00f439e80a10a3a0124099859b03be057429e805c800b123411b849509fe002c24d848d046e012c454840d113a013c01780730d36) (ReplayFast.packedGroup 6 0x122c34d854701a23d34419815d06290d661bb8b12855b006415282a129be050a0b7c16f159a058c530827b152904ee25d8704817b0c7c7a84019817a0f4400c80bd079a23841a1802528e604ea012c35d165d006600c8025017a154421a87210e2e0f0c1db87b9003e09942f3871d0e460ab43158bd51786047c48688910a550cc607386c30dc6047c0a340258aa22c4c05e843500320cc41ac947300490d6609987210e3a1c5c15182a50542097408f826d121a20d43f784850f6e0d6434f80e506ad0d6692591672562015c3aa836b26610cc62a88019086a02f4390871d0e2e0a8c198811f121a20d427287ef07861ee434f876d2496459c1b592b0866315442c7401f8bce039c72c4019817a0f3458980bd086a007c00c802482b30d641294019886a00640ac88ed054e0a8419884bb08de156c206401f8e421c7408f826d121a23f43f7801e82b310d405e858f023e2c4c0ac8f9911f9163e58981590c5505be5308aa282c72b1c5308b0c803f17c400f4019886a1c8438b80190f6e154405e858f0aa202f40b1816f086a1664a1486e10daa23f22ccc71d0e2e01242a68004803302f40b4816302de1c7438b801921961a4c34a80490b11163e12282430b1d006605e87170032027428f458f8132071a2a8c3cd017914ae390871d0dc61f643f794c6804b2b441418b2e803f0b2400f80250b7a163c32491f4886b0f4405e435d962623a459a433386ba2cba0f0c7dd1ae102f60f083cf017907861998a7103c22c4a199c33302b2512405e43338ce629c4a0684350d7a02f436c83330b3110d63398a710aa22a22199c5ef017b02f459a41e1852e2cba05ec0bd03c229c2198c52b11f90786589829705222cbc1998a9b29a214aa05eca7103c22cbc1e084350e3a1c5c1518723054e0a34149828106622adc54d8ad1096e03cc2398939130e1f3c39892f110d62bfc5948891160e2ce443880bc886b136c1408ad083c329c419881e109b62b4413c827315361dec55b4331848a10d20f0c3b514e2078459c88f30faa0d120f0caf50e421c7438b8723118a1f1c3f7887503c22b4408082731e5a0cc455b487591f20e941a24873a75e1aa221ac243086903ce25d81b701e6528a434c6d90bea16621aec35d162521864738be680771e2c1dc831900760c4a17ec2fd26d9064e11781928c0f181c7a4414184d2099c34681409083147c290858d0b0a20ee30c86a88417005c009820a906f0f0c7304003848e0384001483191ce3182093c4df024d0b9622c82e4827704ec1a241d389b2074a1d2c4b3074920b62228d548e53238c3944757879e1d5a0fbc46503ed008600b802088a7135c22943ab88b20eaa130c6d304c10ca62488328826b23b409a4547891a151a415c00b1f250cee256833a86cf0dac1b348259daa2dca23ec47d1fad1a0645e8680904708fc4a942e3895a3f6a093c2e3024d20865478ea685cb137c17242b994720ae2400c733226d1ffe23d8fd28b83070c2e041098e6604223e2d3f924651f062389228899b133474247bb879e4b423d3c46d1ac51e8615387a68653127c19445b191d616c23cbc5e707023e7412482470a6e145c013478189ba23bc1c54237a90a08dc7cc47778eee29749f38b0c8ef753441a2476d954a2bac147815915e11d6e24288348e630a9415388bf09ba128a383c4b50eae03421c4c4bd0e0d0d0e1c48b1281a31c8438b82a505420d3c06883428ca711bc1a2458f8e3a007c08f8bd50be219c429c85bc889b503ca1441c7889a071c54f827b14f111364858aaa855b0ab42c78a88887f194c0a14195832a0a341408a9e88771b2c3a1442b818a5362210c619275d0ff61fe8ac714a20a5c56643fd87fa0a0c1408a5c87fb2c3413f8a6886ef0564597828f156d0cce0ac8b2e844f0d5c41d834e838f0a1c13a8a7c827723b436b8673038e235409d41c78032009415086730cce071c113413b8666006401282a70542199c458813a865f104c458840a844f229444b841082b319cc55b82871535025e08f91f4806b11e419a40238e2e0064150802308f222bc3c7803507fa148201ac143004611e421588af0f1610fc15182a70a56228401a88a7247a495c04b9273052e0a0c20e815914a100d60a1852b004611e421588af0f1610fc64682a3006a089c21d814b14b60a5c5824035828614ac0118479085622bc3c5843f191a00d447e877b065e113457e829714b10cbe1509253231247c41fc8afe806b050c21f8211045e00d20acc7cf14b5008e0a1802302b20ddc237852b02710566011814302b214ac156c58f14f20a3c54a4159804611bc457878b02b21c8438b83330f72129424283e90546006401282a10f02229c44d84112692071c3ad86130eda494c92884f91fc247c491a8fe524aa1cc44d7884f10c2289c48782ad160e0cbc21047818666121415192570eda22849a4476d960e111c54d4159866612140a182a3054a511c0ac40238032007c011878108de22bc45691c28eb7130c262876d0eb62ba23c0c1430a562a6c14a8b2e8ef70a8c15384e322091dde3bb93dd14d11dde14a8a9a8edb131c2618ac286cb0dac1b292368eb70a8c15284e507051c4e36588cc88cf22f418f87c70d01106e45287d886bb239c59c4035a4ae0a8c15091c9247a48048c7805b08360fcc01a937506ba49cc44a9270887f)))) (q (q (ReplayFast.packedGroup 6 0x1dc31b8b3311de01dc587829104d518de14982950c6e1c1e53b8829162d1ad631986458426185a31bc295052623bc40846318a9219da1c6c3d3261509ae4868a6a810701dc13e8b3080ef09ac03b879501061ddc3d5838d15761af48409455016a063c3ea85458a1e14343c8438d8f2a1ddc0ba84dd071a2294a32438d957209ae32e8b2b00ee09ac59d86d10f561ad43bb86130a1e142c0ba886d0c6227944ee838d153a185ca3a819f160109ae569807716761ddc4d087ab0a163dfc0e886d90d6a19bc287858302ea1c1c436863713ca277430b85a90f2a020c3d586130cde142c37d86bb049a479489140778eee1eac28788bd0ef61b3c135823d0d6a1f944ed80770f321a7c30b861503a221c40c7819f10b63dfc56283a7158101de337825d075e09ac3bd86cf117a1eac35a823d04e21f944ed89c70496020c3bb850f0a1615143cc869f0c2e01dc0e881dd10da063c3228477047109ae3ca826504d61dec04187770a1a2c8455c9081031602d4569857d047e1f944e4426b8f2a1ddc3d586ab0d6609949cd8aaf14c6062c56482790ce62a42041c77711f2020c355826a81071ddc47c866f16321714a1680830e6119163bb87ab14f62a1c0cf864515091cc635d8b210b922cec3bb868b9e4a2cda041c0830d7a1aec39887770cba1a2c36786d3163a2b2c2e587a88d1722f43bb87ab0cba143c286868b13be185c40a81d11efe209c5588aa10ce6075c53d48278f56143c28688bd0d16277c30a885b0c2e063c3bb819b033e209c34f88710ce62a141d38a86904f19743398a92902b1eac32e8799156219cc0cd8a928e6308f455785cb0e6120464868a5e8fcb143c28688bd0d9e26923eac26516451a7e287850b0d3d1f3e37986bd28aa090c45f85830b3e18a23dcc6bd28591eae3338b248f5320a45334799917a1b3c39147918d6615f43c886168f2f276c30b479591f21dde0418b148e6308f411f8a4f155a20a455047238a1e142c39147079f3216d48a845178a2e009a041c6730e0e1cc43bb808306622c82383c7070ce61dda383ca730ce6020c383829115211c1e53986730f2a01ec38347958bc6238438e87308efb13a4152469f8d3e46da3bbca9d04f62b4a383c28b052229ea041c67301061cc435e877705221c1ca17947314dd1dde041944915311d5e28e851b002615ca384c7090c2d020e041827b0ce62a72340c1a907f910aea2f82b18d0225ca041c08315722b4c15887770d662c9433c866f163217242158ae717a24c4c5398291153910ae1368af70f3a15fc40580c50eae2cea158cad301062ae435e86d91392274c964897b05622b9c3ce84a90efa051c136811f15ee10ac539477d95ce02d4a2f826d15ed0ac635e84bd11ba036495d80eb056205ac57b84e916762394743877b8cba2caa3bbc66f16321724286857b0afa1e7405a88dd15cd020e569828b0eae2cec1458a7304da0a1c4a282c903a22bdc54e87c703e2020c595476d95a61d5e274883514e5020e287850b010621c4584473195720a1c54e47258d7a12f446e807d2575080e1ed82028e471a7c4f286328e4327944ee86168e3b1b6435e86fa8e2f143c28588710c751c1e47a8b368137026c0b9438d84f627742878b25162a185c138818f24d62ae21b9c2d708c6137c0c4837307191a9e1ed84551af63a34013469f8a1a143c4d1469b8bc62a32329c81d1436396a036c06d2695190e2958bcd016518ae36c838726d904263c182b3258204243be832510ca03422d8c4a9181d1666371856f0d860a8c2c78495091a4db402a92ba8b1f090c40a86a88ab72a042718fa50fa1154625e825886fb1b542f1837c846b1e4c3ca4019803208d2001c0190005151e00c8796846f006411b407d803201f2046c0190119043600c810c82c300640b042b180320ac20b5c01902d5077e00c81de80f7006403d418b8032062a295c0191021035e00c80d680ab006402a449b803231021a3c019068d122e00c8aec887f006441342b980320ae221ac01921c910c600c8b86881b00645c9438780320e1a1fec0191e1d0dde00c890286bb006477a42e580320b921acc0190fc90d1600c86a68687006451c433380321e62153c0191d990a9600c8d8e854700646134129803204a2150c0190b61071e00c8642838300643d540b7803202da0cac0192a7505be00c87a8828700640e040e180320382079c01912cd034600c8724804f0064013405b80b65272012c25304aa1214011c68d26d9006600c82a501a20a840118389004a03cc0a1890d0dce006419981c6806b220c540402382de034401281430dce008c01a877682df03440a18b1282c7134c969402581a22cbc00c82a3054e0a841a286530976103445683128047050c00c849b004a008a079c0d101e605bc0b185f101a206540b186bd055d058e07980d10286058a19ac7dd109105be0a1816e81e703440a18019086200d424d80f3068a0ff20b7d40d14ba292c13d8a5082c705bc0b1419581a2065400c849b02860d0c0e3c02316250656068814300320cd423c8b1315a209ec54d41438032050c3ab849a806b006401a40d186ee2c4c23a837701a22c4c00c8143096a141c27f84db11f206545348a5104ee2932068c01901a20d6421881c686b300643838142855b1ae49cd40d180320a8c150835902860ab426d843f096a) (q (ReplayFast.packedGroup 6 0x21ae25e908490cf23843e3816290671a2c981409588ee3c0447b87d5096e11dc78084db1e761b8c15292cf036a025456d900f0d2201044598dc3062d209e06c868f07fa0ddc0c643bd877a4e9235ac6e3240e1b0c2a2892b0d6a051a40ac47709b62e7c4778a2106660a943c3903e90231a3456d47e589b61dec15247d58cea17f23bdc1b501d6403a03fc7e10bde01fa3b6cc7f17be1dec63f876d17be0a1413c8d010316354a226c44d122d001e00388fe8f9f001c48247ab933a081a3d4c6191e911e7e9fe87588f33219443383428f2b0f043844791a3ca4d948c3477b8522392a3bac89315011db63b68e76868b3b641a2476d97be0a4c63f475b91ee315a398c4dd11de51c2391c8e31cf518de47786368e2f49ac35e8243117e1b5c2c1817528ee167c3e794970d5118ae06494d88153138431580a924311c3625b92dc8e1723bc9d140239da64b8ca5181b70d1e03641bb8023091e06341fe470989ae116c29642b990f60ae2199c6e111b621ec199470788e2310a375c8f904c91ad606d83768d571e249a545b591f24ad2287c52b1eb50a6654085b505311436159945c801f1d0428d4007800e003c1468a73000e003c144828f0a1e143435586b50dd62a2c58b86cb2a722794164811f2a5a2f540e88b0b0e2e2c0a375c8290d6b001c007827715a51aae003800f04ee2434569469f8dc6047c2f394c68c1b117c88445e18a5e15bc2f08ec08a2b1b0c121856f0db6064428a86a9022a046c30680268a17136c36f850b06591a6629b868b81b603b401346438e82148c850886a88ff11fca9581b503520e9a056c6df0c0a1b041218269259e051c0ca84950159166618f81628a8b04942cc447f83e25494a958025091e121408b92bb1d2a14aa03bc6df074e09a423f8146800f01dc003800f153a09f42a24077800e003c58a82951539001e00780770c86238c345800716562c5459b8939060a1a6456946438d1601dc0078ab9000e2cac34f81b50352190c56981f106b9190e34f81b9031e1b2c45e823f0c862c9234fc6cb117a143c2868b151272515456986910d561b0c11f84d51642268c52089f5119a1bc43e185c50b8e3b1458c468b801e2ae4003829705062cac56981f12a4a54ac24784850d16009495d8a7301be1a3c0c683a68d1706d40d482a28a8b0a4c35a450b80fa4db223fc0d303290e3626e88f10719117676982a2846f28a41354077800e2cec03b8b2b0f022c5203bc23700ee2cc4141876c846f01dc14b827f05222c9c56783ed152d06b647b83c918ad033630681fb035e1baa003cab9000e08dc0d680770a1e142c5398b211662173c36486af08ba063c0dc8b250c2e15144ed80b5018a278c5738633097a074414b828104b22c540668ad288bb01dc598845d201e1c2222ec07716621abc36485cf0a1e142c28680b50afa27244f1863303a20a5c1408b150e622b4a0d6c00708ba261c12b94e7090e121406f80d3035a01dc598870715a507ce0f48099047107a60f481f30a5506b60d683a706ee099a22ec007046e117403b847f1e422cc223fc0770a1e142c345818f036a06a45698b31164a0e9c23f86171f322c244ed8b3b13c621c46374141874e0502345cad30d3e037c069868a8d3f1d6c129468b86ee0b2222ec007046e143c285850d047e1b44007870b0d3e2c94590870d201e02d422e86330f32279459d89cb0afa1734345445da01e07440ee8b090c3a11740b482388e1b063c32188bd09e62cea385c6ad0d5e2c6a34fc707001d08de00380770d861a7c468946301ce09641d69207090e12145988707046d0e9e08b83a688ff54b430983a78222009a11bc6c9031e143c2858ad3164a2c5411b86ad0c2e2cec1d389db117a11fc4f1886d10e218cc58481d108ca10e2383c28316291a7e003800f0d3e2b4c53987070e130a5c58a4707a40e1c0e26d82a48d3f003c34cc28114e51916272812904cd190e287850d0d5a1c22003c007153918c630984e10d82099c96781f90d3214ac321826a8c27045ca91447f8d92143c2858c6f0d3e244423f94cc874f239c59d40cd89b6008a003c007001e2ae413e8293052a2b4c58a80cd10522992135c1431381077e47e80b0819b12dc26d8018810712dc26d81de801f01dc598400780ee2cc4309862d00ee19dc13580830c8a18c4309862d0a92142c383800711c6412445b82252019001e285855f20661c1c29d870b0e061c343ba8a05126e249c00383a7037a1e7c81c4007801e001c0a680cc8e0f15242b08eaa8c8b1ab436788bd0a1e19122b9c0670ae651ba318c6ad04d61b3c45e850f0c6219163f2872313b61912318c6130c5a01dc28587070c6240b2383c5590c2618b403b86768107020c13543a780ee142c3188ee681070e9c2e78083052a1c1a35ac6b515a51dde47b83a48e63136c01194548e0f2b4c58a86b5905229ca1d3c6ad0d9e14341d380b50d6a15f21d3c3a7052a2c521d3c6ad0d9e1c1c1d386f1052623844718ab918ae29cc1e98b36874f1ab4367850f0a1627cc4fa89e313ba31bc31986170c2a21c40e8818f033a216c0128aa9074e2a9a383c08315a509ae041826b15a51ad6287850b139227344f189df0d6909ae03b826b0e622ccc14982950e0d1cc6398807716620a4c14a88108e631cc41498637121a293a398c077156a18de1d2822884d7) (ReplayFast.packedGroup 6 0xe744b3845d0e660a4c4148be68e670a4c50888290e65284636582931052020c1848be50b9a28ac5cc445d88ba28322c0c6af13a226b42c04a0d84fa357a22ec27d12ce117436586af111209f44b38d5c940b0e7450289cd141320a44de4a078b9a1772502c29314030a244e389ff90522db24fccc3905262e923adc3d30eb527b65f7828d1689259e1ce896713da136c4fc8847137927e61ce89ed09b6259c1448293108e2db24f6c96713da26124f8cb41050230124f6c96713af09f44e9c2931709273660d89c984ee30024e3c27d138b0a2464a49c396820a345f549bd980226ee1468b54934f37644718dd4933b1e74685498b896e455a229c2c708a526160aa8c1a9303171c2e78bd292f7134c45e824e92df12d41e3904e92cf1d241ce4847896e1eea2b6c56d108d25963e1862492c710e42438502840b01bc102473f879a3fa2043c08702f11cee39d873e92bf1e7461549598f3a344248fc3cd2589221e08d9316873b0e7448f829518e520364748e6c81c712f407146c1848e4592287c0170a1d1a060da8680821311bc084439d8aee1b021b8c39d02660dc23fbc80d0fed06c625e81b08533192414c43c5878a221a05ec3950179181e460860690d31aec434443b91c610ea1a8c4cf06a115ce48593668a9b15342b9473189661cc21b3c8bd06cd0d460ec83508d83247c36085c7052a1984636491f9c7a1b0433085c71c6501de36f811f0592247c0a381fb01be01da1b2cc550512334a1afc0ff0b7a0b4c1b2835e92a707ec100852a86bf457492e85bd06be0b4c921494b872230a237fc31f0dfd24f60cd8de892631e7449846c18d820a541418c1b0d820a5461c893d0d820a5414b8b55121a047c41a82c9015a121424881fb040214aca578253032a00e40b985f311aa32244a0c6cb18f232143ef936e927b1b0414a828f180124ee0ca936c853b12a414e46c18d8224de63088af84fa34e2360cc61052622bc41a82c9090a12440fd82010d8214aca028253008e0652360c91918c102b636086df015a037c0a341418dbe03340a080df01a60e9c0ca826882831b7c0668933028206541d380b28dff12c411e83d90dfd24ce25d81bf04a524c61ca881a91bf09f4698439d873a36f41d08d64873b0e6c1c98d8881674b3c24880b3028d0dc61d188df073a35aa15ec2bd007a0c520f8c37103e1249e2398318836306c406c491f8a5e162248ecc4704fa348244fc6db26da07ec151473b8e76227a030c06b00c20c62404c7111a751ff692c87f725321ff494f47f78fee202494d489fa2760d4a39fc2b317164bb207ac0f51d790d563578c72869f0d5439f834e8fdf1c6c3f78735113d1a963528ec5000924661448cde921f2f144748be49217242c4748db09217395c4718e5292130d0c29a89028877175c21d490590be0d4a323c8eb08950a663238298920715bc2f285b891ff091c7c644558ade16e4a15816081bb115406e8026802300445ed489f864a0d5244cc35506a601149e44893872e0e8c61b47b5941200ba101c45904051cd63da87ad01a1115622a80268827104c44c840a881f224c44f840e8ae31324269873485870b0c1a94455a79215c2059c691016507ae0fa81ea81b3036422a485980ce2162479c0a112c2018413448f18d5a1abc6a148db875e174c9b7489b851a325243ec5c726dd07ae0f580268947357c22ec8e31ab9048e5c1827d16a5020e04181230cca0d5a1d9cb4d04fa2dea1abcb5504fa2e12114c2810526306a0f8d3c90945048e14082930106199460d40eb85062e12041c2450dbe54c443e84bd257e020c2728321259e4db4091819501d63b4c1298551008a1a4c1a7835709460ecc87f8184810721f40f884db1136020c4708ff708ba08a446ccbe70e67238c5f24083810618dc5f341ad869e0d4c399912681071b7c95f80831e421b2c5d28bd9035a22245f2489b83e2136c49c887d0526226c4708ff708ba08a446acc89118f238c642489b852607c444d89390f02322244dc29303e2226c43e445d88ba0cb244dc6df09b64db40fd832d127206b436580ff097a321461c85d708761f1c1cd879b02c60c7415180eb201e01141ab41f1913607c4457cbc511470a545aa489b83e24faa22ec0cd08b921864308bc483e321f44359525091e54ac0f8812507fa1a04a3c48898e52220e2e6834c90fb405433289ee90ab1b2c39485d325f24dba422c29719bd1f7e97c87288edb007400981ca8e4704f486c4593803a14e222ac0eb004d0ef61368db885b721549a740e388aa0acc1ed8a5701c63a3475a859280ff2f7c3b6872300fe220c6cc83931b9e0e841de8e7a80ff1c8c1c78bdf1c960e8c1cb8e7b1b9e01fc43e41c185b61f7c273878b11d6211497f887b0381221e3c58479207519161c793a48253139419084bd10d60bf4322812906ee3be496742fd83ce06a417e47238eda19cc5ef8e77111221f43b687231cee2f7c443889789b6225647b94bc8e4739dc5ef888910fa2f7c3b688831b3239dc73d88951cfa1c8c44b85311b9d225e36585d70f8e0c7c51581630f3a04047348d53051a1ad468048959cee2f7c444876d09e621f2441c76d0ce6220a444c28d1a0121f673b887d17bd1dd60b08774910739dc5ef8883110f0a046a948838eda2f7c3978e7710fb0a5c72548758e2a2832351c6a30f3d))) (q (ReplayFast.packedGroup 6 0x24cc1d34849852a237a423c847197e067467448478332066c6fb43b380e239bc36583b300e204645038295051209f414988471c7234c466a8bbd128a3824490882d03b221c45218de71222070c9738e36908f1e5c149807110522f623cbc27d00e235223adc92103b2286a1d9c3b300e239ba1d9c3b30cfa01c4473827d0526238471e8d4917b20f4c62b43b3852a01c41d98e6e877f290c48892e6876719f41d9807104fa0efc6a443b380e2046413e8293108e0ecc3cb8de70eb62eaa3cbc82d0f2e38243ad8bb487670464038827d108e34c468e83b3096e0f4c416904f1a51211e03f8e390eb635123cbc98b1c7919f6038828919e10efe3bb8e3c80e30a54038436591d239ea038c67d077e01c41b286e70ae60a4c486890e8cfb0efc1b2867d11c244aa33ec797077f271c1df88af06ca238433e4789896e445a3bfc4b7250d0efe038894106c9099e25992b480e30d9447080710f9a099c6ab8f2500e1099e1b28071077e099c47085c10f120f44518426780e20efc1c683650232289c53f820904ce09f468d8d25088a1bbc47085f3125e22948e6402d9712121449785f30fba1b842de92b727e2071c3c2802d10910efe0388f25020d099e0ec81d71a4901c61b2877f13ae211c4ff81190efe275c42382671232395c72581c31c8a384c0ec8871141e24445218fa10f86047c2f982c920e216f45478a3500e21032133c77f13ae211c1b2826713fd0c760ec887125cd099e50082670efe275c4238365023254bc4e48e4b1be2395c25688bd1c260764222835107b2133c4388991132e264c83689e70f8618d4342897b126a36fc18e83be94030d943bf89d7108e24644ffc29310c124664a289d68fc34c1497341278fc2049a3bfc9c70f2e24621dfc3bf0efd1e5e144829313fd099e1b288e113ae1c3c14982890232337c4308e4b097a0394612826704a639146f8818f1cae18043578a010f2d099e25e80e5079628444998253137e06bc34683a704cd28064c78351143d275e1b2896711c251b44eb4365852a0d92071c8bf01c51f260ec8d2c8e1b0dc43e440f3897a0394079436585260d92178c8a505e10d963868a0106ca18dc14489fe8e1b09f43868d3902320d9451989c704fa3c943de8d11096e09f46ae879d11de4ad41048d2d03b24782519c27d1aa528be477946c8e1b1c34500c27d178a0d944868d388e1b0d9413e8a010e1a18dc5c240f3a90e3e6410580f304a528ae25a92de8e1b13741e3870c945312d41e388ef2011284607284bd1da6154412986130d2606bc9e48a568c631104a184365852a0d94318891d85262f12318c3650c622472506c4db0782284248ec29317cd18c61b286310526275c48e89d70eee046403f8293141a20b45d74a2593e64b244908bb8943721c4a1f491d8d961abc50d86f104da247250dc5cd17c924764f992c9123a2e92423c4db108d28364c58bb8923b1ca45f2463186ca0a241dec29316d90d961b28e57105228321b2ca1b06ca1abc08c86cb0c6228ac48e8a2f0b9a0ef437889f325921ca44908a24877b28a41de4a2f9c5239244908871105a07645218def1222070c9738e42923b1b2c357891d0b9a289c13e86f11a4a3b3c4f94a2b8c6225144574a2784fa34ca48ec27d1a6d18c650d836504fa18c441486cb0d5e046448e85cd14561bc44f992c9144d28ae08c891d1452074c6894a298b9a1b2c357876a923b38a46a8892110e220b40ec8a43123a24440e18a0f1a9518c613e8a1b06ca20a425b86cb0d5e35742e686f113e64b2439486311a2d289e4908d2c94470f343844a1b938e286c4148e569437288c36489c706ca1abc414828919ba173437889f32592248450d4a2584da369a511c1190c720a2466c46399052271a318c3bb209d0d963a48e570c6204643a483651c9654bc357811f0be625141368835059215c424281d10c724aec0c192b91eda16f43e188cd1486291c48889d11c261bc4438882d0b8e4b9c51181c31c89288e3b6866b1bc918e683885890f8614944668a431222384c438863884cf09a41bf817084ab138496782670d1a0952318c749115d0d9608c87492a5e0a24670828919b2041c35789450592331c0e8892110e2290c523891113a2283c3788cd70b8e19ac1b242558c2618c40fc852b146e05c401c8254943f25147094a1b928a331a50cc8e71cdd285e2e98e2c940f238c736444b91c2112c2b949c9940e367a091c79d1ca50466091826d023118961df86248233272408c8c1a93930a0c08c8c61024604640e989c8942720c46314a1188ea14b2503c8e71b15281616b83168c4b1f84312496784fa27c208cc29502310d3e25e80e507624bbc3db84bd064203941a7411984fa259a089c1130232009a4f8cd3911ce357a4b3cd390246074c4e3494184fa128a1cecd0d11c6342a0d3c487034d048e1ce87810245231e3ce87338b9a16044bc945e8247048c3998c7305262f621d9c3b305020a4c6084733873a20a4399812318e51cce091827d1a91048e09189f9073a20a40918c390246117613e8d168247259c1ce845d02460cb407f8c891052020c6428729148a260c05e8c2a82471174644845d12ce231c365845d12ce1ccc04189f1140e1b9c64081228e67117439985cd0e521f1c5228913126230ac39985cd08ba28144b38c2512811cce4b38c8508bb) (q (ReplayFast.packedGroup 6 0x37fc0b882530256110c02a91c0817f02fc23c8d59032f0f0c7cc9487173e288408b811103ce0ad205fc197017e0e646e940bf84ea0f0c05f8d0709c622144df80e50d1a305c99d41978786374c1cc8479032e389c40087b7064a0eac25e890101ca0e241298dff0552063c253844307b20fec4c6938c832f02641e184e3110a0eac4df80e50d1a05c40bd85a92675014674080511cfd041627b8196818f0414936405180a2031c9874181876e11e40c0926d032f13d49284181873e366a082c4f12511031e028889d0a4d02fe23c92511a0e389c2218dff111a19d43c640519ba6010488a8d9b121a356402883ab1bfe528c05a94d912f226b423d86751cbd01460828e270886366c254839915aa01043de9115075608fc1ec831f165a04cc04c847921c640742288935124602d406380bf00a2539c2028e710c06076c0cb8180875709d468341e9816a528a082d4fd00822e7c082812d84ea3562082d1150f7a01040828d071bfe528c0f483aa820b01045cf8d590082238444284650afe374c02088e1110a000427183f3025a11946cd8399098e08fc253831f07d625fc50e941f06de11f440d8817020a52042e4872d12590fae25389e9120e0fac3f543f387d20fcc4ae8faa87e70fcc1fa8f5707fe41f22bfd01d1ba6131c11f84a709c60e649c689af136225f46cd913f025a11f2127c4a707324e344d88d9b049e389a15ac2b5004d15ae4a789288aab02641db817088f717242bf44058f9e1012191d12121c50bae0d581bb004d026e2f6809a82570c8ca0240419906010409582ea88570e6c0b1433f8f8e0e6c32942eb8cba0cfc47d867f18e60cfc47d842b16aa31e460082eb01861c3c07c866f074a31b40e48c490b96067c2f7910a8857323c19fcc730cce321419f847b11f20e940c5807f0d9e2d5463c8c011892030c7f18943259209b461c84d30f8e10ac467895f2426275a23dc2eb067e23e425b92b500fe1b3c60d8c7918a6275c0ee86010d6649ac0c787210c690cfe23d818b11f20e940e486d909b63b547bf89a116aa31e46448c01189217442c1833f0186067c82985a9221511ee1758175191110ae2e88949139e15fa175cb55183609cc600412b8082176c64140698b1201a4a07404198c20104641812b28922642095cc83008217ec09582eb0db206c647a866f0cba1bec0a3c2c9023e01a4838940f0b1104ae64180410bf604ac36c814711ea1bec164811f128a41c42c487db0c92267c5478554828f17ec38e86bd0db220d4164811f128a12140a392bb01be034c0c181951eda3ac42de882f015d04ae47a8a06808331cc6308c83008211ec642842b04da30e4215826d0c7e18c42b589330c7626443e3866f1126197435e866f18a6237425e92bb00fe275c7d08a43148a264c489881d0ee61adc09581b123c91adea1992b903a208ec03789b9189211bc5e5463b8c6232222b5c6d909c248642b5936c8c633e64a43856b8e4a264223dcc83008210ac5e8847b17fe1adc5e88bff047a1b6448682c9023e17c44a2865d190e07443338c51126631f445e8c770d9e21c449086011482290c4d189110ad64eac31d447b8082320c215890d08f6320c9018c3888f72f4421589450cce314c32e8933106a121424789450592322463f81d10c5a3a1c438820b148629249b88993122a26e4318847b09de24fa318c399271a18c4624499198020a2c5aa442b943e3184175cbd105d50fbe603827517d90bae60d8275180101f647680fc8083320c1758c8518e610ac6308c2b12be2d542e8828b018a30040208c89126619e402cc26d1871010635e842b1f322b6c25d842b18c226447cc9487189209b46308c2b09521ef41ea8c391fea3fe488d925b098a0c7c228807d00b2462c02083ef23f119e62e88678885731cc6309203185630e44af84a9073e0c7c4868c890f8e251441a8c53090a2844499842a942302d40648d2718011f9e3f3945e8aab155410580fb02e50bae6398a1f190628445188c8518c21ef460d8c3912be09d460086bd2736197444e800105d6275a518ca11190a31843de8c1b191230e413a8c010d7a53544af8c1b11da04d4a76820918a631fc0ee91e0944f05b49364a1198e6284450fcc61183609fc5aa4a11942232146308c2b183624644af827509521b4c4118c0112ea5404624494b943e252c62f4a1f87320e5461147e78fce0a7250dc0c912e9284664488ed18c2281e60d827528e63002500c209239124ee36f893a810f046c04349ff839e071a4ebcc5310e231fa387c8fb0e1d1d0e890935f109506be25d8a35035e14ac12c46798e8619e469749c788862fc24c8c39f07462d02449c5c90ba22d2a38bcbf318b2067c61f463f8c7e30bc4498b428c7f0e641cd8b4882eb05d436b8583117e090c35e871728ee167c31f494180de0c5a499cc89123332144728c60901b203471e48df80e203cc3cb891885e31b9427494871daa380a079c2f111be0ecc03881190f2e24cc42484bb117e13a437280f3290e3b547cc8a8f04163584814840d06c603f42078a8092671e5c03889328f2f0bc439883b285e31e5c03882f112330a541498bbc85e319f41d9863702321e5c03f88df076601c410489191bf223bc70f844505e24742499c295051233523cbc797121a0eca48cc1d903ae34a246fc29300e22f644a28796915f) (ReplayFast.packedGroup 6 0x43636f810c859712cc23583451802144428a84db0a5a12cc3718f4d26da3b54092840d201e0b2c8898e02868b136c46f83450779145626d83448a230464285c6c328aa142c12c44bf897e0fd4144882918c1143e4148d8c88a721b422944bf84961b8c25f828d051227bc5ab8b5309b61ca49678a4501fe260c05e8ea113850e061c08511000912fe125877713dd0ff63e1869e86c712fc1b143f587ea180c28a828f198a07b608f86e3106a0b2424281e703da14ac28780b307f9133641a849105922144a0284cc8c0f37e40388c488c07180c48683f48c07145430386028c4b1b2c3e3879d2941181e147851507ea0cc46624603876631222edc8e71bb107be04c804c83d354b422b81ef0c2607a228ac3f5121a14522dec8e919090afe3948e29124233fa15bc4b9106a0adc24782be8a2b0fd414a828f0a2a239c686818d1911145614785bd031a343414785150b7915fe5ea857e8a2b0634332866d1a0233ec5e182c90a2a333a2bfc11f0dc60b240f381ed0afd16f614a8c89051e0a5421acc010282070c63c8c7f128a0b2462989d703a210d22c1c11f0955063697194a301be034c0c6457f8bce50a406b94c70136503a293c2bb1ed114560e884c790e210d649091a3141d0fd614b843107ea2ebc011852683773e64274847103760a9421a8c210e0e21943ba43f5852e2ebc14b843109da11c428a8527234e4b8c346857f259e131c1fa890f07aa1c343de830929fd15fe2748be68a2b10c414b84ed0dce231436588e70a2a199403f852725c61a3496d8a250afe0f5438688fd0f7a0c24936457fa5c61a3496d94a322aa11c42aa87990de23ee423885c520e24fc4a2693f70d560b4c966455593d63dcc3d04527852e0a3c5b64515852e0a3c8d38b6c837713a4199870703761df227bcbdd12422eda27ac8a9098f469c7ca94a288630a5414b8b5487eb2b645f3410d8bca0a8c1fa951128521ebc08643f58d861b7c2b782a30dd21a642dd4363848a22fc27480fd0fb23e641b1948686571b4c0ee887106550e16459892686530f64265913f22790ac62f98624849f0ca41c24051879a014472841e596e2181c39a41438ade501c9a640519bfe07941e881430886389c4a283c31b360edc6e9831f0892320c2218e271cfe129c028838f1ab208fc1278e8109ea4efc41186d30f8e058c520879b01fe27a42f3801f07e9093e02884e3110a09d4683824f04560eb20a1c3c3028609b40a180510662129c0f2838f1ba64e344d7897d259226c46cd814307a239fc683823d121a3a0405e897b1d0e03fc79f414387860e3c0f284a71ab2131c27c89af25920f4402883ab08621b0c1218e7f277e3a046bb85e70ade007c37088750d52501ca63811b022a0eb40a182b1034913be2f39405071205ca1d5c3ab1ab110c61db8dd2849f119421c84870e0907966ff83d10ae623841c783c3076e093ca4380fd0fb23a240e887c310da2b546cd8dd31c4e0c7c4dc899513060792127c3d10ae623840288d5904ea341c07386c30e0a12142f3942b0665024e36182b080a30f346ff83b701260f442b988fd00a20f0c218911521164224817857300a213bc7408e7f1ca2374c2648945049d13d67408e7f1ab21bf46e944f18cda4d7a217d0e3043e46521b1c363085d024e486809311de024c1e988808127024c02884ef9ca209ec6ac4093812620fc218878513fe24ba049c5f308621f7447588428113024c044802688630f0c1e887bc863b0c748d18fa0874f0f1c896418d86ee1a3c346936d04d2123c08b83a708620632266c08f06ed0c76367831c895717cc7e7449791fe035a1a8c6cf06a221c40ec87e08903232c5218993099911fe4bd8a4088a312c4a5a44058bce05ec04380d686e704841b943ffa58629121fdc6d31cf10fd6276825d089e09d41cf8cc30ffe0264a6b42b18db6039c121856f0bce145424b42a98b9215ea14dc4a90fcd076e15b808f03b507de2f980ae83d3044404c82eb047106061e88099212901467358e51030246ec0288e7e8103026415440518302010402883c30132076c6ac40518302014446288fd0ae601043de91150132440404081f70956341c6e98d9b01920ac44ba8e270d8e4b6a040d11502660104125829b12ae246c04085c91ab2374c23f880b0d9e39da0c0c051008207a473f8181075612f443580e504a615540d481128303231447e87bd222a06020f4c051008239fc0f483ab07e7039425e8253035221ac04c83eb878605c409583898236009a0f4c8c511fa15cc3de911504ea341c23c928909de1b4c0f48dd31046366a0f4cdd31b3637fc0f48974864b1b4c26981dd10e23e848348a4509024b0a15bc835059212440f381ed06ee0384a0242b5899226da0fbc1f705690ac63e3839911ca0ac215ac8e5194634546878c911a560e643e382b083ef25144728ca3099234546878c9107321f1c3ce831f01920ad44ba89730d9e25f46a7836f058e07da158c31f05620ad63ce862a85530f0c0edc2c9023e079c0f680e102e101460288e50832f1e1c15b831a817f057c0b6907080a3010402880bf1d021e6c4868d59075602641e184bd01ca094c0b881a90236226205fce811cfe50d41e180bf11c211e46e98105032e0e646ac94fd1002389c3db879311c2012c73b81dd08f20ccc24283ab01320f0c480886b01ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5184182866d07ea189423dc675075d114e13680e28607329c1468b98809b09f4141804d18c20c0ca5180b525c6070c12e804d0a1e0a0c1408e451b162f1471e81f31c261994725845708a6394c41e945c88a718041408283178a1b3412e85cd0f3a1bc44f989f5129a278c4e589290c6611ec07f8525075e17b42c44303981a0136398828304fa01346308303038601341418e450606013422986090cca07cc1418e130a5a392a304c2830b7b0a045e244538506395a181cc0d009b09f414083e9096611ac026831d294a2d52026c04d059f469c12fc6750b810136259825d07d211ac026831d294a0da2026c4b304ee0a041f4825f059e0c0c18288f7009a2d9c5b78a3b0a5a2d8212fc2770cda33ec1f480d328c20fd402682770b7a44d41c78d0d0bc20c7c68583e907ea134402686cd142a1f1c5218a4502c624444c1825f06de114c50745e184ee329a2dec277199e09dc2968d0c8a5f091c30481908a5b07742634517993a44ba22bce4b03ba384a172c9f3259234b46af89211aa50b760db84bb04860f6c26f82e505b907ce22b81f2899b1e1c52a422f845e521a234ce21124239d2204c4091c890d2e361834b0915106e68688e719bd10264738e74876320c46444321916e106a172c87905c90476456841081e30474272824507620c8425c87a301d22afc078431d809a103407184cd0a2e10242348277063a3004266831d0a2e1cc446a852d0a5e518c36483550de21734642452f8e6223544f992c90a5e3a1c642452f8e623222296d46318e5145e2348281063a2d521a6c6c90bae0d3474344cd863a11a4249c28318c111a660d831d84fa180c18e8731076609f4a3185da863b0a5413e86e71aae0d040388d30845b1c54388889083d7046c08a8516832322fc370885c82ab038c60d41438b7a318206fcd5d11d234e2026c04d063a038c6a9827d04ee0a045ef8c7f1a0211a48f7891f091e22a44f540bd828616fa026c04d0aee1332044c4bf1abd013618e804d01120a0413b80bd19e211a40428bd8817b02f48d380d3850209dc5b640bd841e14b2042c20f036e528c06980df0a5607ac04282388113013418e840d01c60554044840904fa1e0446a4089881209f408c946304ee02245fc83810926247a044c27d0232518c13b8781180608b49df8a4713a2255452289830d9a12cc46d81190bce1b6ca31822d04fa09dc60181910bc214bc07f8115017a09843df81d1078e03a43f7817b0eca3c2c044460782de1ba20aac27d02a9013618e840d01c6181c3078d4908d2083c259804d0f0219b43318625075d14b61e6852c8c4b128c6ae8d5f10aa3532307cd49234e023a2aecd811705023e44d8b84809b15741e984ff092201340478085004e035ca024607863a038c08c85db28c6180e4e28c1a8bb7274c60d4581852e2e120f0c8eb0bf215bc0f087dd0dc224bc3af811b0b7221ec355816f1085007e9fe801e8a5b0264202431d863a038c6a982831c95143e09d845c863b038c18e850f099914561478c948a1f0a0c22e828f0276325218ec31d099b199408c431d81c634e413b831d08bb48bc6ab443f89621e740648732886b173450b44138db6179ca5f440d9b4a0fd620680e308261cc42388dd91a2e09dc1408cb7174a469c0db900f0812240433281f31b8e02d46ea89a71ada373c6d9879d0b9a24842c08a46860712cc1fa87c083e706dc0f994a283df11a40f783028827345c1418dbe881b30e4071845c87eb123c3dd43bd8bb636fa1a0c13b089d0bc61cf8c1c81f70d3449040e387ea038c07d8da5086a36fa07dc3f501c603ec4148dbe81f727e4071c0e310520d02071c0e3175e03ec1a080e305e21c0c0da8043201d0d0607183f51be10bc61468cc4859738044718e0481f7038c1fa8df10c0e03ec15bc6e3096e26642a28f4c8377136c29640fb93da0a241498b5e81c703ec2748835056e03ec0dd80e2856f03ec0718f5501c603ec15b83d51192288427483e705490ade56c80fa81c703ec48680fb0e6203ec37284e9117e09144f78f99290e3b5425d87a5024a04642068253056e038c76987a116b60d04178843f082622ac3ec42b7904210a4353412f91be318207dc3f505960ef4414818d08e2160c07d8ce11caa0adc2bf850f1c7e12c4064879d12161cca07dc5830cca54bc23881e9031a0914373866d023e1b8c41a82c9056e15fc2478485092a079c28a812f0b8a13347e380fb0aea16fc38d8611172d14562c1890a825f04bc28a834d0e522484708451589a6392471c84bf1b0913d647184bf872a18921dec2cb086a0fd416583bd07ea11661468bc4877b0ef421ac4db296e1c0c454860e8047136ca5b846925c6008c34684f51e990ef666f91a729461994011842900fe395c0db8a350d1a4b6c25d82571c8a18048d3905f08e2384c438855510b610d424783bd26d910d6238855510b618048d3905f294612ec7e3835d077b0744507914b13c90d164f992c91242384a165c3f5097e0b2c414834518c620c41a2843518c50d161d9831d8276337a165c4bf07ea0b2c47083a507ea12fc1658a1307ea12fc1658cdf1cae0ecc485834503861794371807f1792391428a87c30f320c7470984e108b2008415382a303fe3c14a14434597920d1448542cb85960ef46304515979215147a143bd859624721a2ceed019a) (q (ReplayFast.packedGroup 6 0x3fc3e1927a8643025428082e584ee34046678d0d0a5a33ea15ac277198906e604a8501000206e433a8d3e8373000404a81b9068a0eec9d1809905ae0e120dcc095000219d469f8501225e35740d985d30a1d025604a8d8b0372025400082578b7a34e20dcc2e5012a394c00080951a721b3415a86591c8a06e42e681230d5e1bc412b89f50d06272c2bd42b58cda025472580951c8a1b2404a86011ca6095e04a81b902460ad43de86af009a173437889f513ba37c430b861507f20fdc23c895d241106e604a82b51c79025614180011a22199414180011aa602541b98257090a06e471180011aba013400081b90d920cec15a90910b9a0c821b9c2830002354c14b8001170a0b940dc82b506761b2400088f1009a1624190c4a90de2348c6ae89f713fa0e7c3ce8913122a206c3e18361064234b21b0c4c317190cee15a830283730a5c0dc800101d506e60dc82e5809a0cea0dcc283012a000415a86e705ca06e44e088fd0f7a18246a442e5850600040d982b505ca000447880010b121bc2172c9f305ca4b246ae8d5f09920d84394871310da345c3e18372856b0e441fa85bd07ea0ad2214c2830b010fd600082830b020e4604a808d8e0a12241d681a9240e039c468940509de023400f43458c4a345a0f0d4e503c103ee1e880fb29ed0cee4ae945c8643138c44294a8860700046a442bf8002344215ac0011a71026e2e6831f072a12b446386f1016a27d404d822f075d0aa6916897708a108be3ce89dd13960aa43418687067618520f7c2831929025604a8001038a0c9a07dd45d0f1615b204ac00105061452044c3d9088624fa000c66d04da038c04480950d6a18dc0008ad901f60a5c6c58e3d1ca612b406288c681f70a5c6df40018112025407d8637290e2e7c37284e904da2af435a81e71f322b64151870d07aa1ef418481b5247249b48c5822f0642227445490d724a200044fd9268812b0ad413680fb01121b9c0f784b7012907be15f81ef052e391215fc1ef01f62f6a0f7c0fb011207bc15a826d057e0b3e332807e857f3cec15f8297059e175c2e78e6d112e38f2167c2970d961ab437889f3068a4b2426d8921112a36cc1a68e28857f3cec15f8bd90cea260215fc6cb0d5a289437841ef83de0ad407d808904da2f9c0718e571bb2367c73784db112a12b406288c71d0507be07d81ee856b1ad404441ef852e2f9a07dc1ed011303ec04482cf04da07bc146828f178a2e945ec8303087e3c945f241ef84da03ec044881506d103ee044804d01f607bc67d823d051a0a3c5d68bbf12722f7c136847e81f7022416780fb04da3cec071828d056a24e45ef84af047a2ee45d28be70606133c1ec8921063e22f44d542b5851e0a3402683f5171e2ea45de88bd0dc609b496d8b9d176215c437f40fb856a03ec2558cde81f70ad404482cf167e03ec79d84db0dc64db40e8843a81f70fd45b18cd50b9e1b8c96d80fa856b10a4044c90d057e0ad4147808910522f547204089856a0a3c15f8391105208f40268de904da25146db8e0b01123ae21c8c8291c8d0ad615f8cfd17aa33d415a882919ad0ad60268cc1193e12b41368945195e332c1c8844305690afe1678b3f057e0a3c41484f68b8b373c6cc84d3060a12fc73d44f7809a13dc2e288bd0c1e09b441a8bd5128a130471c8d851b721bfc706460f81c634f46f545c589ee2f5472644f7847a1b243008e57117a114c0cf8945059207442638e091afa48b44a18947134a277c33d42bf90520afa255c9391a0110ee68684c7199d0afe4a2826d059e2cfc15f811f106a2f542608d0319d6328465884bf095633fa15fc4530d92047c41a82c90982074430782bf135e27cc37884c71932171427b85cd1f9e12b47148cdd087632d215fc62d2592278c490871300ea32ac3e185250d2e0afa307c6c919e632a46688ce11972110c14e89b513a221f433a8ce689ef12b46568cd5199210ee1c8844327190b3e897857f08760a34167828f0a2e2f1223fcba11e762f745db847f09ed0b3e21d828d047a15fc22c893917be09b4071830317ce2e9479d82cf177111661478458887710ec2bf83690a2f09b440a443b8876532c21d89390afe01fc2bf826d1a1a342c65b834d16d910ee2bf836888530a5c5b64369908a2db2167c97b1d7102266c1897b1c15013602686b10d5a1abc0448429059e0da40e1813b08760a4c13e8b7c8877304c1408b4e86d3022416786e7089e0fa418e84b308760da2214c8df17ee070c63842cf87d2183c044c66d0a2e01361f48089059e0c74026826d1aad0136167842911be013460d82cf07d2183e136831c88530fa4167831d01121b9c1368340859f0fa422982cf085118266ae8d390b121e741cf8a27254916266ae85cd1a9110a60268089064f145469c42dda34e528c7dc842925c61a340db84bb08e2139c16e8f1d006e03dc1938379157e0d64a69889d2675143e17286f081f71b2407d911f051e0a5c5b043f587ea2dbc1478bc687eb0a3414b8ce081130fa4044831d04da0fa4044831d09660fd421dc46b294903ce0798c1a87eb022402685da83df327c1468b9481130fa4229850f234e01341f48d111a9210eca3081f307ea07bc6968d5d09961cc4044443b8a1e469c0268d4907d22e1439894cb1abe35744ac843b03a60fd2287c3e908a61cc402683e9011e) (ReplayFast.packedGroup 6 0x15cc01681d30716121422580df0e0a09dc07d4071831a00b40e9866500e1074e1b28e4a831b07840e9818d07620a2420d41d3831a07841d8896703a60784198811883c319940e9c02d031a392c4738e7c838b1c14227418d9ece0634016828329ca354a0c6c02d29ca392a0c0d3d3141d00b62cb802c82ab05544e64075890e28b2016c075005a03ec373857304ee243406f41079b1623a46ce40fb99be23a468540f183ae1f2203ac59700e9035638b8087127901d603a802d0836035414483b081ab01d4016841b0b0609dc4f84095823e3f3a043c199033a335a03ac075010e09740168106810f0784016807511c206e43e68c1a80eb01d4141802d038a01d6470930f11c200b403a802d064d01d6071808707d20d8a016c6e7005a035407394630ae601d407d809480eb01d401680d528c6050c373857301e20afc31688e1030209f406f4181a90e3a241d6820b27fd035603a802d01aa0ad446a40d5805a01d403888e109ba0f349854071901a01c40a14075805a238403a91ef121501d604684f304be19b433a802d121a037c141802d121a037c0788df115f21b84719807507e6362a03ac80d024639140c0823f0d5e18b44708dbf1ca6115c709831f09a20e54117897f13ca287403a8a0f10da235c3e1836f103210742a0809908f20c8a016c02d01aa0634a3183b10662259a0c6c0d5005a0ad43a483b081ab023433a866d0be64794a7b402d83c20e34016890d031a306c141802d121a0e340c68c60805b03c457c80d5005903c6470930f01e10636038884881e323843bf82b112150226001808901c63124026c0f301e20132044c90d01e60cc441481e5000613b4147894505920744044415584fa180a044cbf3180602245f8412b98c20a0c60d40f3831a28bc0018119025631fc0c6815503a6000c0958c73058604ac001820f191203cc095800309aa30e461584f51909083e0aa82c3031a03cc095800312de30941078c8902560c0c36682a111063a1a0aac0f304ee0552161c74903190a86628852d18ed083e61d8c2d0a5a30ca0f3c9ad090507960018c6082ab000c0aa418d800604ac24980f282ab04ac60040f3800604ac60d882901e609b44868003025605540958119059225140e8818c81e7000c079419798460a3c5f5418d98a63224630808918fd000e33a800304ee000407083c7096a1c2c18282e520360ebc3368344830310d471d85c71c61045e107802681c3000c13b80e081f71b8407485e70d7e2dc41b6942b0f5a07ac0e394c70fd205840f2849910c5038600083c30002076c69c828f000503561698180810315c46e084cb1c29000e00080810796000c04c8da2810f0f2c1508f99290e045c08887b103ce0ddc07082c28007020400086e70be603541e580990a1a06041e28479032e021c41b8fcf01f6000c013866d0b6e0d0c46985af0d8a21fc42983e48103000404083c7096a0e246858081000212d41e3818d0713026407282530ef607be0b881a901aa0e220c6c1ef0002020425a83c720361c2c0c68c950d9a1734357876b1a1907be000809919e2179c41b418d996e000404084b505c90206040800110d6039425e8253035202641f580008103337c04081ee80470634011402d91d600b21c8c6cf0eb506ce0d98be0870b050c6414361894e0d821a5c1c306950dce25b8510815f17c405740778bda01da1b6c6bf0a5d0d7e25b94a486b712dc28543558236104a19dc4b5074d0c8636683fa863b08443cb430386aa010215fc3e906390ad610883b28257084446f40718aee01c206ac0d5025506e6108867c81a70d6c1af40bd8dc2115204dc559108102060408000812b1b842b786bf0bce14bc0f580bc800319b40008d9703720254000809b05022e6204ac0011b3a000404d86cd01a6025423b84b7294a518c15a8d950b9a1ab437887df1ad90ad600080d3012a13cc6cf40d38002178404dc2bf0003026c14080d30002353204dc0d301362f6a069c675012a532c069415b970a2f9c2968bb881a7000404a80d309e6026c35682b505022f9c5f2815b03a62e9215ac00101a6025427983af03a60d120dcd4cb012906ce2ae828104ee2daa069c09b0002023e069808e8137199404d415b8d961dc41d7409b812a0c1404a815b09e6026c04a815b03663a0c73d8e730a5a288c714409b83661b340dc86af0b9a1bc44f992c9012a056c19082b514460c0c04d8468860702542e28e7c8137025400086cd0642173435786f10a9e13048f783cd01320e141638a2313e625f411f8303063e0e541b680ff01350c0e6d9852d1bb106ce0ad81b9012a000427981b306420c0a15ac15b012a13cc02680010372348c0ad809506420ad42064321896e0b9623b94a4856b01342688e01097e38120adc04d012a06e400082b502b60b947f6832085cb09dc68582e508ee09dc357833b1a19056e0ad86c91aa5056e64a86af0aee16240ad8d4c860715dc6af85891aba177468b42b5856a348a0adc15b245906e604a8305012a06e4a3183031cd20254a318f211cce0254279809528c600041b9861d077639bc3668e6d1b8e1dc423d4373812a518c70f852d1cdd0c0e04a81b928c60c0a0dcc095060a02540dc83210a0209dc23b912f1a1a342c19dc67509aa135c3668ce50ba61dc43788cb713e60eeca52894d2592121c2448aef0e26))) (q (ReplayFast.packedGroup 6 0xb60008880800700040014019800202c45e040038ce63942000c02d00020a3c14182950006016407980810992020c5f48019135e4b241fe8712803300041478083052a000c1418be900b201c45fd82e717da01345f7953103c22fc401680f309da0a741b08197073200645ff4083805a0164079833100b200b40798705091a0eb4038800300020a5414180928103000c000829501c101c6016805900020a5427680890255016600082971146000e0008297005a000c1478b6d025e000414b802d000603aa00cc5f901d21ecc1e5875d02ee03bc088893a80030064000805900e220a400c828900023182038c24b02a9016614489ba8003006402c802d00021cbc01680030496023a02cc019051a06e200cc02d01be01c4099829300b200644de81cb19bd00660998081024a04cc1498985035201fc26d84b7005a1b8c00c936d18f20744263898b18a502060168001274e04cc097825680b301c406f805919be04cc14989bd0286023a02cc293026602040928985190a01641498133130a06a415b813300fe0a4c016830306990206099802d00024c4c95f80831e4201fc04081d3025e0a040168d5d069a345a040c133005a0004041807f257e4c4c7908e5304ae04a41a68dbe80e300b408c81f103ce01c40ad808103f606045aa41fb82b600b43f2800082b701c4040802d170a09f45aa8001130e020c1e48bdb00fe18740ad4129805a04a4000411981be00b408c81f196da337c001882902a907ae2f381210db60d542b7849702ed046604081e700e204645aa82b504fa0adc2ed411980e22f94365802d0232074c8aa8bd911122e920f3c02d178a000c0798331126d037e06f8281052602046868c89025e357a06fc08103ce037a026c02d0006013415f41e79cae01c468641e18892271a0e9c02d0e4e00020e5d3a7000107062f286e3048a1c0429b89030bca1b0c2b786a511fe14d4354868b0c16181a0dcc02d00062f120d4c93906e5060615b82b4828700b4397800081c70e0412384a103d6151a070c0811911037e5f380818286037c040802d0dce0384001834101e50386040842904ad037e06f80e10302144c0714181805a038400180df03020a0c14a8c08830300b4070800301be020468d827d187d0386070814381be114a070c0df010203845d482811a350386141829716e9037e06f8081028613a4070883513dd0386016808101c2037c22c83688287037c040802d0dce113c070865081bf050c48680df052a050c040812a8127024c60a412b805a000c095414381be050c0978430828710a406f412381260eb206fc0df121a00b406f8003010224da06fc081005a048c36e808301be00046ab84e9290e3e6476a81fb0d164fcc0a18605046d050e016800107d2101a092d3e91789048e04086e1028613a40978f991daa04940c0826b024603b42a241818102050c56c8f99290e04bc27486e1048622fc09186c3257e15bc0c885450b1e2094308949501da156c43a91108287020412b412f805a006c0004123805a04ba08cc02d257e000207ec1870395037e016811901060002040c02d01020c7406f94630c71037e040829301be020431b828916d9037e040829303a5020683d80810c6e00b40008a09010323bc0404071805a01c2040c4dd0f1200b4000815480e3518c079402d828601c44858071005a050c04088e101fa037a038c071005a050c040845313e100b61408123028600b448741238502048c0a1802d10c1048e140802d0286060409181c1057e097447090db036e1c1c497875f05710606091825d028600b4470826321b6355c0c094a305ba4b8c7dc8ba30fba1d7c2e184188303050c016845c8287050c80088e1030206a41d284a2835340040c0802d050223620c0c7310287050c800808111c20b2c69180fd81fa1fb407141438502048e040802d175d03ee3118676810303ec040890b0246020407d802d11b20a4c46a4123810203ec01688e111b211dc091849d0502128a091c08101f60e74016828d11b1020607d9001010200b443082930761020680080fb005a218414089f104da400407d802d10c20a044f881810102006e09181a90d02079400d80d8824721ac152848f097a094c41392ba810303ec80083bd005a218414089f1052e060437786ed139212b41c9831f037202040a183d903c222f433684090d6a048c06281f10d061a140f3857c83e30c7c256820f067207c430b83f90c2907c64ed89e120ee273c0f8420f92e625e483b89ad03e31a242be41e58dc606d40d48681054602ca0f0c02d01f6400443082971cad06e607d9001005a21841408f3b13e1060607d802d20022184146841a8287384c4738e2a8247286471e41078a663af207dc18100e222fc1f4802d11c21b9c48786ef052e0a04149828d01be050c07d86e50fb203f42748e891f321ad40dc887b11a60dec40687bd020e048c0f0837109360d643c382bc83c31f5492d41b9848a12f476a886b05fa07c20c0c8e1261e079447081e10fb221b474486e50c6e09143c088bf005a01fc364820f26d606e41448ccf196e0f6426581d9088a0c340c0899719f6279c2ff8f48841f00b45b6828916a9079628b81e183c20794279822883cb00b404741e1805a074e04784f306ad0636031820680e33c940168ad904ae0a0c2c0802d8b2e01c40c688e10dce) (q (ReplayFast.packedGroup 6 0x2a3c50681ff096e0adc371882100aa094a0ffc0d9105201fc00184db096e082c4cc945310224db206cc4db235a20a403f800303f207fc8fa882900fe000c0fc81ff106601040c58281201e0364a26845f131608dc3de8283885e089411090b4850307e402382a280ab136c7a6805526d907be270838723590776058805883b70f0c0f781db03ba09fe077804d04ea07ea0eec665105203bc19d81d3078e12d423c84ff09ba0c84075827f03720f1c28388e11196290c48881dd25ce19b40e5427f90e206e20f7c86b0132039425e81ef04a509f63fb87fd1006204c95442778b3a1aa2135c3df08e21d4a131c563271d00060008cf680a300040284041800201020efc00103bd095e000842c81630004058423780024452117c0011e5508a60009308841f00046b441fb8002341a0f8c0011781079e0008bd683cb00046ef41e1800238720ebc0011c1d074e0008e26839b000463a41cb800239c20dcc0011ced06d60008d468367000469541ab8002347a0d4c00118b9068e0008e4e832f00046224181800237ea0b9c0011bd9058e0008c4e82b700045fe41598002320a0aac00118d1051e0008d92828b00046c34143800233b209ec001198504be0008b68825b00045a8412b800236ea094c0011ab5049e0008bce824b004c00e81590aa1037666e827b192500560008e51002a197472540158002394400a8d390db218b409286730cce318472286010be2051c4a2890d0df6384c72b88e1072100560008e510ce6318409380dd0002394437c81251c66199c00a412780023184728947301b90496000866f1ca103761388cde802b005429d851d0a76007c00ac0011ca200543378e32802b049472580dd1a7200545e2800318c21f440eb8079024e03b401b8e3d0b9642fa093c0011ca2011c8c340158002037469c81251c961b440098017002a394435e852b091609ac8c38d271be2391401c81b5090e12140b98c610fa203fc0eb82af1cae0d441308e1312a22444973886d087222dca3941258002197472840dd80023944337866701ba238403d879081bb0004728871d04ca0372080c51d23ca00f485140dd800239442f480010f223942069c8c111860342047c001084d018609984b507821cbc239931118f63a74393848f092201841598f9b0f4e102c960812503564e9c4538f6926b60374404408b8002374a037c0011cfd01869d387272622137474e8c7b0e5e0f0408c8133024e06cc1cd808f0f8e022c03080d300de1c8c8a740d3800204643978727024e4c4426e808f1d3a238423983c106323ff43b983af0baa0cfc6ac406f88e61da498b806f047219b40e64061826601849fd909f0b5243640a4911c80c311cc45980608117000408c872f0e4e049c09993a703664c4426e808f1d3a0e6c47084c108e60f0404f83af0baa022c8d8879b26c21b4c6ac408f8002356c1398d08811704cc9d381190e5e06cc04f83af0baa022c74e8727024e0e6c470931109ba31ec23983c127f645f40008fa9011e45240808c911a56347c6ad84af01a60d9c7489236824f00046594125a5da4fec4538060823304cc04941118d7a28d2079c0e90805025602680010ce60eac4868001012a1fc433980510ae637fc683812d000239dc74086cf094e1fc42bf81db04da39ac88a8d9b1436374a04ac0010ce639fc00086731a0e17cc13a80951ab103be0008d5881d7000474040e18002366a06fc59123c9024e00182ce811f451c0a2924e8113000472f408380022e42040c0012371008e23883df0345000e33980230a62000a01dc4650772213416b803b024d008e0008003009a2f8c13f91ba800719cc0008dd30002000c04080830112008c6ff408989e6532c0008d591c4e2f8c7408e7f0202412a041c01b0106070c8d384710aaa219432140838002000c6ff40818006119404084b7256a135c30e8025036e0f6c889840f05d24412040cf3b003700046ac801b009900960008dfe803709fc5f140038ce600046e9867300061ad40008071000602040418e810036366c45e8e6b018a3cec713844310e211e404481e51dc200940e883288113000427681df08f23a046cd8f3b1c4e22f48bf8443125607441948f19028a04f48098ea50bd600dc4b04083800201c400180810d6a39ac56c8001173e389c221948703a20e5c26284a7016239fc47085d109f226bc4d9898f122626e44368a810f8624c400d8d9a810300040408e511d02261c26d88971ce252f473f88e10036366c7c186b51cd5020600084f31ca101c6339805980022f8a001c0030ce600042ec8be28007000402c80710006323c6e94003800601640388c8f000212dc5f18d59020208fc9d38d9b11ee28ec713897b0ad501c6038808104ca016447c8081800201c495f80030d9e2f8c73f8d591ba6366c05881010f8e0c7c470842a80e319cc000805900061b3c7358be31cfe35646e980b10f8e0e6c2e884d502022384a448a3d1c4e1e5488a405980061b3c02c9207257e01c402685f51b16099447086691b7e0c7c5e283931a7204040b187c30ade19c436a86a280e34afc33980010e1a34d45e08dbb1b0e00647278101063e219a02cc059000251247284059809a34e45e28dbf1c7a394c080839b00b24c4ca7387bd07aa2e8c6c5879d229901663388790809b000472840038002000c27986731d01) (ReplayFast.packedGroup 6 0x8a40278bd3052201ec020422980fe000c11441cd811219cc0e6422999ca0a2c5e941cd8112067c1488bd2833f0994020415b81120ebc434815b02ef19cc020415b81120ebc47a8291050e339438e85fb17a504f636b8072800300040ad8197033e0732000c00102ee04f2107c27b050e2d6209cc13900ee113a030c1db00c201620abd09f09fa055a0fbc1db00b1071e18f83950c35031626983ff119d030609980c0813b01bc04e8159038e04cca6580c483971ddc12941c780b202740ac888f00dd04b602b92d5032903060a080c1028d02760e3804d013a0a4402c409d838e04b4077821100de072c107822b07a2074c04e80250be606e41ec804d088e047c7cc80eb12ca41b204ec13b0b8202740fb420f825a00d407741cb838e04b4077829d11c2074c0268211006a06e40ec882d10e20a2401281cb038608aa0e3c12d01de00dc4148211282a0162096c06f038e44e4107812c838f071c114812d842209740964229838e083e13d8014838f23dc037411789ce0d64127406d81320c643b086e106220aec1f38ffd038e16fc08a811b022e01b20e3c7e302c2071c77694c30295080e16986e10ade179c3af88870b7508061eb87a70e0507c611b87bd018d079e28483ed0f890796333851c83a3086485a41a78776069c47c8fe8834f116c16b81a710da13641dd904f0a0e52b424488e128d6074440f838301d603fc1ee80ee8383498c3fa9264834f117c26f81a7294906fe35d856f05a1068e148827b00b2050e03b80ee825f0a440ac403b807629d40ef40c58126023a060c0c103ce032409740c1818a03040a14191832200120cac7552a3106465f28bc511ca2f9a0c0c21f043245d206ad0b70426431a043c0d5010e32f20b7ce010332083a086c10d21f61fe4880410d8fe6201488140ed819a2f141438b6c819b0a441428cde817b172c2ea8e6c815b111c22481e4806b03340c080370cca080c01a81810dbe09142b786c30bca064447080ad0d5202f4305816f186102b60c086c30ade00d405686df0d42230498f80db01da0654360810c817b00d43ed87d703021b0c2b786df048a23fc05e86a8832300d40c086c30ade198436f8245000a070447f86a90fae1f6c05ec60b01a214640864035830200dc06686650dbe09140ef88bf09d2013401a8299034615bc36188ff0c82064415390350c1603b405e41a385220102056c665019a02b432b81a3090a060436f81bf006e09a410189990a8906fe24283f1006e06544cc82028347011c33280ad0cae0fc449d416f8f5e24240b74181819a1994a0a4177833606020a0c0c3018a329a066c0ad0cca016403b882900a201bc2f9822b023e0b244a98176815b02b43c080ad09d2199436f804d019a243402c40cd82660a4409c828d008102b605688290282199411540b3917a03aa056c059015a199401b9414815b199436f824500b214240f880cd045206fc1ae82a304020654967834b0aea02cc24a804104a20a4435480ad0c9a48940d185eb01bd08a63328509146a1b0c101d3d7008107c60e18138803302b403b87f104520062056c07703e21fc40ef407784da0a7408f88290462022c101804d0fe2231447287c711fa49bc38d825505422f54414804d0fe2080c11888e5118a23f404587c724de49e438d811f04aa0a84115811f015a0cc403b851a8543074c46281b91b5e21c49394255840620a4a9682550455080e14e8829009a132447283c301c212a41c783b70116080c0e98467135e16c42238159012b19d404a4203876e022c3e3805108de20a402688e5078603841c7820309c20f6c0f481b91d1a1b3c2cc822b01fe4b3c34681ae853b24340754297a4ee0a5c942880725050a5e93b82970ff64a0214bc7f524ed037606e828704e234da082c69113b1031e08280c6841f38040ce8cf883db12dc2da414583da05141cc820e846301341cc808a845701340fd828702b107b61ca839f025502563398829106a0b242bf81ed17aa123c2428095045608c4992840a851f24347328089051e1f1c4a282c903a20a5414b8c4d0cba199c6338c651f4221c436783be852f0a7414b8e6511ca02241478945098a0e6497582a109f226bc70d84671b210a8614b8945088e386a14ec08917a233941438297905238ca14ac67301110a4e8908904851f20a43399203051e0a4c48686671b9a30cc6db8dc9052a25146d5429591ca132422389211492245414385b1195e2f446b34293851e480c32a8dca851f0a3c32e92031b9d0a3e48680150ce6480c61c8601240637644728391240625146d9428d9daa0d2a144c6cf077e512a140c8f90749094e0fd81ff84e603ba0ddc3b501160a0412981ff079a0f041e783b51a2e1bac01b8cb70376136c7bf8ba51b8e1ef407c85d10f3a44941428c390df208ac334922b221a372c0cf8da485030f341da8ba504f219cc61c425387820ed46b640a78e22029a0ffc3cf076a37520ddcba5196e03046b6418b92b235220a8cca5133a33ba096d3d903e209ec096405591de00b201bc037031620a402c4037941a136c02a832d113e054401c8037201d05460a884750375054602a818b03fe0d6c19684db113e24e402084fd079e08dc3de8283007e198409985fd02a201e40444151a14e054487641ff896e136c0c580b101b30f3c2824055905201fc00180d9242a)))) (q (q (ReplayFast.packedGroup 6 0x1341d1809c805f05540ef4003800601fa015c26d01150036041806f073604aa003c0070ab2001c33780070072158418d80070ac243242a491f300a600e48fb874d017219ac45888b723fa4804395880f039e09a44258a0b037a513c887814d005600ca003c03923ee001c00680b904a207148f980ab219100360038673001a1644887802f219205242f38058805f00342c8800704660a3a006c007001a4324336814e801b001c01c91f704be07148f980b9001a00a63328756801b20ac7c8861f0c32168c13b4007800e00e418a803923ee001c86481c50172097c8f9882b1f221f2c4b891a90bbe187c2c6804126ca0872003c04923e2001c17b91e2800f001c316803923ee1d3c02491f1114a22c48ff91fd109e016c32b865d001a03ec0a74007853e003402491f1007247dc01491f300be51a401e80cb23fa47e402b91a900c625840a98165221e44cc05288a523fe118c45b837f03c648048bc817d100a00c40038a03005d015e01c91f7005247cca3491fd0e9e01248f88057133625b44d494830a51015e02491f1084614a2014c29f001a16948fd85a722660dac02b8195001a019c0a9910f0b4e44cc052896912d6510c087810b04ba04cc42c94f100521f448bc87cf02fe46a2006c04923e200e48fb882b1f2202e412891f328d200f417b898900ce47f48f191ff109e034429c800d0a9a1c442d987a90a3d034601c91f70e9e18b4324805ba352016c21194ea809300e48fb8f910882034405c825123e651a44c491fd23fe213c189874b12e21dbc3e5862d009246a439e841f23f221dc40389a90f6903460f380d101f646a410d815881f716342c2859110563e4432080fb051d079e020914104f9034622080d10172178c020821b044246a48bc85f10475034601c91f710563e4412891f3062625c432a863d037e053a01cc1f9219215a40f98039291e080ca348415007a45e4334865523fa003476e815d075a443c187824d23e2104411083f717dd00e60f982930072178c020403983f2432445c91f1052607cc2b4821b044246a48bc8063030600e411d815302ca034432a81e726e10a4e33981f284fb08848bc41f9a91e45e410f81f904fa05620fcc27d03f202e42b28567291e13c4147d10f22f209349f981fa84fb07e405c8567221e523c8bc9187043e09340a481cd0bee19cc59e41f983f247cc2af8254843b08548bc41f983f207cca3d91a90aa622e4864882b1f2247c4188821d12e2197c31e81bf008107e60f9865d075107ce45992010f16073a0f4c7c70649071e1ec84ad038d06de333866f27f906be8758579214905b63e885330f55050e001865f00fd017613a8c0480a30214276805d00a2050c03b81af04f9050e042805d00a202fe07784ed04fe09ec0f98158810b0f3400a405d80ba01a60a1809c80bb0f340f481f900a20f0c12e8293051e01740378237002a01a414d80b504fe528c13d804080d301441e6801504ba11040e9844702b2026413f94a325c606dc042867502be05b405f806904710a4e1e180e0851b25cc96493bf01d507a61e68051051a07a48d3827e851f0edc04541e980ee07a404e428d80a20564146813b04550a361e9946300de07ec03b828984e203ba13ec09d03d208aa0fcc3d1039d06be2708613035e1a349b692cf03f2057c457426b8076022a134c53b0ef1013e2e5804e84c71754027425f8a82013a12ac53f009d094629e804e838b150c0274181806e03ba06ac18101a9049625e8124827f071409f424f810e1c5a0e6c55f039901567928054832322fc0c840d3a3ca0a4a024c0d30091065602b8194847f00545e242298c9e0b6a101c73704c5079e35e9187007228da0aac65d006a080c02c878103ce080c3c08093027d02b6056815484071e0402686650406083e077827b02b1080e03b864700dd073e011806e839b0104334935e839700dc32e81ed041101e603c804e83831bac020418b831635720d1c25f0cea023c0e580bd809e030409980f90f7a08dc2fe80bd2249065e4a582f082c309f43fe81c10ffa1fec4039266822b4f441078b7704e22d8a068c0631d62487410340978b92013a025c013002e025c103402380461fc447080b100b2065c23c81a280471fc447080b100b208a40ed8229039a1fc447080b100b2065c2b9801501c20e7c11f824f0ebe012c3de81cf022a008c0db837901a104560cb87f111c202c402c806d80ee09fa025c0b100b2074c101809900da012c7af8333022a0582025c5e70ade1d7c370804b0b7e16e408d86750a71045643d88651f360c0445d406d8132179c2b786e100da1334a1485b90666046c08a8161090a0bac135424f8fe223840cb94fd0ae508fe3f888e1032e4c3c2b942298fe223840588059032e068e0d1838483e309ec07741a3834600520e6c7f111c202c402c8197002a07340d18384839b1fc447080b100b201440cb801500ee09fc0ed808d03e1065e47087f10059058ea368058810f0844043415b8332066c6b9415582c6110c0cb41278da608fc3e393bf0c4e0e54522898308f901ee03080e080bb1fc404e404f809e01741d7807b19ca0a540aa82851052049a02ec3af10520a5447c819f00f60172091c0a710ea2242044c705091a048a03dc04f006e0eba027ce33075e056c027828f1cc5013e044865d075e022427681cd11c2) (q (ReplayFast.packedGroup 6 0x15401a802b03fd00d60fd800300c204cc01b80ef127200d403f403784e607ea01ac23d005e01bc12e803501d60b8c0704019896e261c064400380060062017c02f03f60094001801b009a03ec0ac402f8006006c058823d04960094026815904a6018407084b101b6000c026801b02b2018479881bb026624e403f80e10966073c03786cf0402189a001c01b016204cc27688fd005e231402b8003051607ea01ac0ef00ee074a00dc28503f6006c01f8279050a07ec00d80370266077401a807f039e06cc09480371ef620b46a681c30355006e148801980de04cc00c801a806b00d4a04403f8e1200c60a1815b038209e40b9814302b607040bb926b2102035c01b812303da04cc03f820900621f2447c90c680630f04099803f0061048e1e7814302b605cc0bb83c1038204cc03f908102ea035c25b803711c24ad40e584751a5a048c132918482471f2485d817f02fa060409190c3100a35720c0cee31abd05fe45082f5218a107485c417d8f9243020bbc65d028500c68c28edd006202820b9c66f0285056e33981438266024c0ad412ba01e10f49ff40db91de03aa06bc0d7006e03bc09980db000609e403d40db81ae199433080da81f7469c03081a281b701e40ac40d78266035c0a181c081af19bc03c40c9a60627544cc80db03064ffc01381f5000500ee2f186bb285a23842b786d506aa196c01d80d680a710cc0294097812e013c5f2407180b2199c0388bb900b219cc09580fb04960724008805911f24ad425a80f906121ef4064910c825704ac0388bb881f701c407d8bb880e301643338bdb02e601c4020417380b205dc1408173175e2f9c1a8865d17bd05de038804104e22e120b9c41702e62e1402c8f7f0ce60554105866f03c905ce02c81730cce2f6a0b9c73109ba01645ec8baf04e20104a2284772976487c25a8be517320aa40dd412f808605ea08ccd7929e103265ec8b6d01922e62087c1b500ee0782047cebd04b501de047806f00ee077408788fd011e01bc03b80591e76043c46293d700ad043e047806f00ee016401b81fb050a3cec03d408f821e04cc07d80338066023c02c403380b204640978033035104be02c8119025d05a602585f3066904ae095805882bf17043378058825323bc094415b830209e40ac4157916e49348e0862f113a4952034c25d128a01a207bc80901ed054e142829119a9054635d9440829b012c0bd404f84c6013c7364085a102519424a808481ef12149564085807e17c42f186d50b0e03dc31483f080c7476410c90ec80bf3e6c48f405181ce018c025c3cd002a0144042804b1aa609ec02f413da166094485740518cba014208ec21f043246748b882550c924662042c3d10109029e45c811c812b23b409e408580be021409983cd04f608fa042c3cd0266021404a80a7047e012c69183c31aba0534367805f00a20e3c264820d11ca112427c89af0be251cc96488b711663a1c4668d170f86048448b87bd052d0536028804b282e357a053c04b192902561e68015010a014404a813500960f0c0288d5d192a34446af813b240a12a447286cf031602d44ba83b71a2d0256237862d00be084402583c304123254696813b088e07640c587bd239d0216042828700bf014402f826500be025402885f70d760f0c0a6942b0eb2197433781b725fa029c009853906f9053602886d500be17dc0af942902d2152432e8667116e22cc16040958ade014436a85f704ca20e4417875902be16fa02fc17700a1012e02886d9009617ec0d8404b8096014402f86731909017e02f82870109017e02886d9012a01cc470890d10d2017a04ac04b012a0f4468580510cce1e4204ac66f00a1012e48680510cde014432e87f1106a1254029866705920254025851c82030544653879d19e1035606a821f0426430a06ac1d122e5034e67d8199018737f40cd8cc48003087c061884704220004069809711ea05ba069c0d5029e448428d8745042202e48768101066e053400880d302b6329a069c3c301a505360a780d501864794108822102ae0a4412740c381aa146c3a0814f0e8a211c108814d002201e402790ef020202e406183f9198905364239121029e146c38880d5029a05cc0a9816e82e7025c0b98f2921e505ce10a825f02ca20148ed899f25210596946899f23b1053606a814f23ca44849af8847043e05320a9c3d10e85035628d8741029e47943a2935f02a6035485290cd21ee0fe41268cc481ab084400085f10422004400086f90dee1bcc0a9851b0e2a053c8f29121039217bc0b78165021a3ec476480d50b3e21ca0b2c8e1100a04342d4834882a7084400080790be200420a6c1af21e904ae47c8266823f47940a7817a8217073c085806e821f251402c410b846e1ef40a2926c80db013461a81fb00da0a2c02c406d80da01ba07dc3cf0c1902b605680390351034607781d503a5032ea3180e5035902ae6f98204814b05640fd828504e201a402c40838e3e061464d407b83820562031c5f70d76199c024405f80a619bc00240538daa0914136811f00a624aa02dc94b032e30ba02bcc8902b223b40cf40538bc6531c0df871b08410126a15939102f500ee00288fe807302b40eb844502e500ce9eb80588063019c34d400d8062003403783a100f500c6322800d806200343f8809d009a0e5c13540318076) (ReplayFast.packedGroup 6 0x199c0e48007000a1be4005849f092a04cc88b80350bea010407a8227009a3b440a08152808b000c0178673000e1be424a8045009e445c0028035917e00d2027c003008a00dc01786730cce072400386f9092a17d406c804100f23a4c026c291010d011600186f90d2650bc00180070df200fe24a91170be2064201cc5ef000500de001802f0df21254a3885f1000619cc3378005117e00cc0c88035819a24ca019c0030df21a4ca17402f8006199c001866f0d26037c12c402d8be2000a012c6a90c5203f2011c003000a23843a3401f9cba000a00dd42d0005005e3dc8002802b013c04b8bd8800f19bc001c00300b2011400b8015004612d400384d9034e006c12180e528c600bc807401b803e006a003c08b004600b400a80170036084402281cf00de001c0018059009608bc077802501d64efc5218a4713262554138896f03f6074c06880e5201e0f64240844504c20494212886d10de040c98a82c70ea211d40a5402f81060d3a016c017005a000c02c8a29006e006a016c017000601640258a2b002e000c02c943502aa011403782310036084400a8039000e082412b8045039e000c02c804b005e22dc8e0401588de005c0018059056600fc072803308d6000c02c804b21a201149628035005a005c00a82b301ee3da201fc035002e12e4022800300b2012c39d8352806b005c0018059009603a49768491258a006c10880170972001c09f402d84de01b400bc023002e000c02c81a700360844016835f014900b623a80238006008c11f40178046000c11f801b000e005c14481fa802f022c00b800300b2012c25b904f03a6000c02c804b008a518c11b81cf0f7a01bc070839524da23bc25b904f0036084400a8007051a07548e2943d006a11ac01687110a4d00d6022806f072a0c7c00d8211025602d419e84ad004900b6001805928c6070c2914023806a006e0ac80230006016404684790046005400180590096026418d801b038646d200dc00300b2012c04c80150636006c4ae4023805a056402a800300b2012c38580eb00060164025912d094a01840d384d708ca01140e7806f000e03bc070804d01161b4c18f87c7024e21b406282c7004500b60168159002a000c02c804b08f2026418c82c7007e00cc3858061008a01bc00380ef03a603ac0dc804d03d2022a01fc03300060164025801508f2026418c82c70e16518402281cf000e03bc0e980eb037200941ec832a805b19940ac4023802a000c02c804b0132249a00ac0690029007e00b827103f5005e00380ee802b00fc011801f002a02b402281cf000e055412b82090059005603b803f00be008c00a82ef05f2007c02280070006016404084bb027602ac11b87bd007e007c02281cf000e055412b80168103007c1154077807e017c011801505f61e1c3b1804500060164025943505a64c5c035817101d204243db86e10469017e00a82ef05f2000c02c804b0a0e229c02f403f802a0b5c0348077008a01bc00f800300b2012c4598139007e042a03bc01505de01dc034805480db000c02c94350045007e00180590f1e1e1c336851b0bce006200ac01f002a0c1c036907b006601de022800300b2012c25e80e5257e06b2036c00300b20054183801f008a01b401184b50096032c04c80a480db4114011401f80060164459946d002a0c3c03694dd002a000c02c809900da22cc048878f009601dc0fe888b003e044c0c4401f808a073c037800300b2012c085801f027101de03688b3002a000c02c8099008a01bc003804b0aae06341f08077090a137c0858401027101de00a830f00da228421b406d91660054001805901321e0c1878787008a073c0378007009601a401188c502aa015c0178257041205148e884e7022e2d7401c40699166000c0b1405580da008a016c8b91166474200bc8b323c1005600b8015008a22d4016404d808a01bc0708395011500fe0018059291e0eb200ac0170006016400a8479007d005e001805900960c44001805900960134079800300b2012c5d9800300b2013400b813b0065005e02687390006016402582c5002e1012026c78f264901167f8878b0006016401188eb02d100fe003820e803f038c00f402f800e000c02c804b04ae2802015d34b00260b52011c00700060164025801501de00ac017809d01021fc4011827b11fa05640ed80e1073e11e492b402f80060164025802f0be600cc01f808d0cda19d408f403f82b2000c02c8037802a00d600381f08067001c13f402f800e09fc00188fd00b2005400380ef009609ec0ac81db011a1ef411b8461018d00ae001800700b2005405f800704fe000c04e87f111fa001c0778059002a012c13d813b02b224043de823708da031a00dc00303ed0066275800d809600f40974007800601a402c400380063fc409980328007006c0ac8003016200ac00c800709f609cc8d680ee800f00ac003807703fd001e01b802b0032000c23b80b11166001c11c831b008a00d2003c0b10266199403f88a90cea00640018477001a00bc11981d302960bb44b8800710ae055a01bc89d016100d638181fe805704cc04981fa8033000c02a80190056056c0fd402b8006018411b87bd001a02cc01781cf00de04cc11e824b017a030407c911b037603ac33c809f04e604dc3e3810f038e051a00cc133005e0fa4001801903f6))) (q (ReplayFast.packedGroup 6 0x1ec04f80310a0e0f048c28093015a02ea018c059008a01ec04f8507005a192c06082430062057c1e0808481830164022807b005a027c90a807180e209e41428c9480e301c45b6408f813212dc3b6808e81770164283802d000e01141e080810232011490a932100f601743de80cb01ca465205cc04f011225840c987d101b608a400540ad81860fa40ce80d280ef01dc015409ba5b222ea03bc07705c2085411182552395025e8608251217d01de015807705c2085c86082512179020e0268023017e0054046402b81ea020c8cc825523390006020878d000203d4041822523250056021858b0a4202ec38a8872801f010400a800f005501b606c859500d9021e354941b045222ea041c0f501e607148cb403380664a7487c8255252901e612a825f23ad002e1228c190b42039a004d3210a0612d43de800b001101de86f90dd04a24382036c7d100c20152034c02d001a148201fc04900a900ee08d803a8057038c86f400f843e08948c84009807e00249af84eb008600ba004c02b00da003c12a806900f2415430c8009012e00fa034c00f00d201dc015806d04aa00fc041801b291e467c82a80090116021c04693ad2249003e036803f001e002481e948f0c32466c10f8097819a034203bc00f005600fc0048097207a01da04bc03f005601b4004825520aa01de03b80ac810f010c16a84eb0c3252ca03bc08b00320534006861929660b52036c03f00da22cc880406d80da3aec01f800900ee238403680490056338c02a4077808603ec275406d807e02049af403f8056003c01f90e721da094487a403f807e071412a9292807f4a6412f928c8057003c015803f00da01740434029800a013c0449141008e188c2c885850136039c38a8029030e01dc308406d809e02240048211043e01b48a086230b22161401480e680db468412f919a80bf0174020403f8e6e159c015802d00a2523c04080451172023428d885f0506017c053807b007e44a48d28149002100e639b805d0a3500ae02e8045008200e401590f48073017402280410072014475d802d00124504992830b01aa42d486790fd07f2018c2ba859f0b4204345f28e01069203042a54063809e022435480ef08421c5428d402ba91e22e41414029808e061c51b8130801f00240318029001e15bc03680490f52068407c400f80c6003c014d0670e6e0d1a007c063001200a42ce80970012003c99285a70b4a25c43ab802b01fa03fa043c045008100a603680b900c60024043810123da4d949af811d00510406004875700d220ea043d32500c616b42d5808712e21d5c0158621228203fe91391632552491c95591a1032a4b5c15540878172018c29a899f010e4504014935f234208548ee406380c602e2007c00f00da16749a940fd80da167431440b98172192407e914101aa00a207ec0b90c7a3aec00480cc81733aec00480fd12e2434c75d8009264a45043ab90cf216a01a4310861900da1f4c87e86a921520aac2d5895b025a43ea031c009038a0404031897101fe4c948a0875700d2188430c8103233e085405c410380da167407340b9838a14940049055248202e495081650fa60aac3b3915b12b64a7c96a824081ff002407f406382020714324810300ba018a081d14101a904060e280090052017482a81010c7a0332080c009005203fe02e905501fb03e407dc619019903e601780cd0086148438a87110b261842014c041010600a207bc561029d032e003804104360894855803d019503d609e90b0806700cc87481c5251d03ce12f8251216103be03480890c32039a075d3af01cd03a6231820a81cf1aa4002c48d000903960c582710201038e11090b081c304540b340dba56a135c963400382a2000a042c085000503660db800281af067c001405380a6000a068c1cd0005033e0e58002819b06fc00140cb83ca000a064c2810005031e0f68002818b0414001407d80fa000a060c111000502fe3c88002817b05d400140a98152000a05bc79f000502d6157800281670df400140b18d36000a057c869000502b61568002815704d400140a582d6000a04fc265000501ce0398002813b0b640014099a4d6000a04bd0d5000502566938002812742040014091a442000a046d1870005022e37a800281131bcc00140878caa000a041c66900050206333800280ef197c001406f8cba000a036c6d5000501a635c800280cf23d400140618db2000a02fc5f5000501762f1800280b723b4001405991f2000a02ac6fb0005014637c8002809f1bdc001404d8d7a000a024c6bb000501163398002806b00d4642403f9232015a01dc0030bee008c36a86bb009604840f5844c806f01440014035800601042fb804b006a1c14073848d02f601140448040806b000c02085f7009601240bd803b000601ec02085f7009601240bd80e902f203fc0578265024200fc4708037006a013c64487c70099013e00180950081013664486cf0b32308c02e8ca68093158400180410bee1aec025804d0caa00ec024404d800601042fb8023008b000c2fb86bb00961b54022869b02ba033c3d48048808b000c36a80670a9a02dc3d4403f80f62fec62d8275182900de1f78c2e806b1fc402080e900b500ce128825f21e100be3ac8002801704041428308800b000c37c8007000a00cc01f40058006011401b802f0ce6) (q (ReplayFast.packedGroup 5 0x162c41284e524f202ca00ac0610046217c023892526ca14849fe8715002a0694a5940158092510405284851f3602540e440038012018400b800f000e011404080ab0006011c00a4017800e0204459803f26bd0056001803d00860184270936d1daa020c42f8001062e0c6c50282df0ade16e45a3802e80074ff428e81ef0152000a009c0090096001c040811f015e0184039805b00a500260038081001202fc01b8081000e002400685210e2a02fc011801100de0114009889d0116005c00e80a1016e003c0038081001a13ac01992d9008a01bc0088023017e148438a801700420074026858b002a009400f807700ea275c02b4017801a013451b86112965004e00b8008801b010c023808c8013011400480e1000e0204025811f0092006c02580070102047c02480b5001a4ff40348019001e00240228067006a004c0b080dc802749e401d80b0802300240378045048a092434a869d0486091c16680110412004c070802d001a0154013806700ca3cdc01a4013808a1a7434a8009002600c44598054806301141218245000e020442f800901c2012c18940138486091401680e08023091c12280070102217c037804500221f440c6820709d62502008c045048e090c1248245001e002400380811e12004401380430146012c0704011802601ac058851c801f01bc040800712e2153442f800f26960c5a007c0070102217c037854d12e2004c27583168013001c037808100b2477c018800912e2486c004806f000e0204036934a801302441e7805923be00c4007921500120114037807b000e020442f80851142523c053809905c201fc008808f01e2135c4b1408fa2da09548554085800e020442f805923be00c40078009008a01bc03d8077008e249429088bb010a031c05e822c810b07249db84b31ba101b600984ea80630244003804501020f04018806d020e001c04080f7007a02da036c04d011d00c60048059002e001c0228081023202041bc9390802305bc1318010801f002402c804500de001c040800f0062018402a8049029d00c63e882090e7e2582007c045019e002402c800700de020406293210a0e024c02581c9001e012402a806104124ad425a816d00da166a004c0590a0e0ed401880590a0e0024a8d82f5001722ec02e830a801301740188005009e022403780450102002460c84db001616849d7822907c62092004c081008a01bc003805900620214067802d00f6082426b80088127016403780450192099c10440858a0e00b417980b880630164283802d008a001c04f803105fe0f048c28093017602140c784b3065e123c9154085805a01640408045000e) (ReplayFast.packedGroup 4 0x45000222dc06b8009000222e4003806f0102003400587570a3a4d94002802b0426000a006c001116e020404f80f6800b0004037804501d1000e0018004801701240048001116e006a004c0450016017c00680090102001c06f808d005a03b2004c001000e01bc022808108be002490a400d800e020406f8045005a0234070807b00ba01c4070400b800e011416680288013013c044820b0412148428e82450e2a16140754005812e42f2001c07923aa07148e940018022001c0378045010200040148003000a0174020814f0c950016002804f01121f44290851d0e2a1614439400380020014027808900a20044003806f0102000c270936d23d200240058585010d002e00285a100c5002600380810071000e0008007010200e40228007000200b40448003007a23ca001c00100a2001c040885f00de011418b831b00060024495820b2a36026a004c0510e32002a001c37501390006003808110be01bc00480610026005c0018001290e016c3ec807d03260c5ca90831a80030204022806f000e004400480150006018400b800f10be0064021803d04160034000936d015e1394059802f28320c5a00cc081008a01bc00380090006008c00785210a3a02bc05b804900c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42234 : (runProg 6 (evenMask 217) (s42234,get4 s42234 0) p42234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 27] [12] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [12] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h62 h80 h84 h98 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s42234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2849,Z6482,(R u1 Z3 1)⟩,⟨Z556,Z3767,Z7511,Z556⟩,⟨Z1347,(R (R Z4919 u62 62) u126 126),Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R (R Z5648 u62 62) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R Z166 u20 20),(R u124 Z3030 124),Z6681,(R Z166 u20 20)⟩,⟨(R u16 Z786 16),Z4066,Z7718,(R u16 Z786 16)⟩,⟨(R u29 Z1477 29),Z5047,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),(R (R Z5868 u62 62) u126 126),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z308,Z3318,Z6877,Z308⟩,⟨(R u84 Z1028 84),(R (R Z4463 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1654,(R (R Z5181 u62 62) u126 126),Z1654,Z1654⟩,⟨(R u49 Z2492 49),Z6094,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z429,Z3539,Z7209,Z429⟩,⟨Z1193,Z4779,Z1193,Z1193⟩,⟨Z1948,Z5450,Z1948,Z1948⟩,⟨(R u124 Z2659 124),Z6276,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2868,Z6520,(R u65 Z28 65)⟩,⟨(R u16 Z577 16),Z3830,Z7543,(R u16 Z577 16)⟩,⟨Z1375,Z4954,Z1375,Z1375⟩,⟨(R u108 (R u98 Z2176 98) 108),(R (R Z5691 u62 62) u126 126),(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩⟩,⟨⟨Z189,(R u124 (R u108 Z3086 108) 124),Z6720,Z189⟩,⟨(R u113 (R u65 Z866 65) 113),Z4123,Z7809,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),Z5096,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z5982,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3359,Z6984,(R u103 Z336 103)⟩,⟨(R u93 Z1070 93),(R (R Z4615 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5243,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2517 113),Z6138,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z480,Z3589,Z7278,Z480⟩,⟨Z1217,Z4819,Z1217,Z1217⟩,⟨(R u103 Z2007 103),Z5510,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2756 u62 62),Z6370,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2886,Z6588,(R u65 Z67 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z3882,Z7607,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1413,Z4981,Z1413,Z1413⟩,⟨(R u108 Z2219 108),Z5732,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z261,(R u109 (R u93 Z3150 93) 109),Z6773,Z261⟩,⟨Z927,Z4203,Z927,Z927⟩,⟨Z1553,Z5120,Z1553,Z1553⟩,⟨(R u109 Z2362 109),Z6018,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z360,Z3430,Z7093,Z360⟩,⟨Z1127,Z4736,Z1127,Z1127⟩,⟨Z1828,Z5276,Z1828,Z1828⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6184,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z503,Z3647,Z7332,Z503⟩,⟨(R u84 Z1238 84),Z4854,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2028 103),Z5541,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2786 u126 126),Z6408,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2970 u60 60),Z6624,(R u65 Z115 65)⟩,⟨Z750,Z4010,Z7666,Z750⟩,⟨(R u84 Z1447 84),(R (R Z5010 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5782,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨Z285,Z3264,Z6833,Z285⟩,⟨(R u84 Z972 84),Z4334,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1591 93),Z5147,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6057,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z383,Z3493,Z7151,Z383⟩,⟨Z1155,Z4756,Z1155,Z1155⟩,⟨(R u108 (R u98 Z1859 98) 108),Z5418,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨(R u113 Z2604 113),Z6224,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z534,Z3712,Z7391,Z534⟩,⟨(R u93 Z1292 93),Z4894,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2057 103),Z5594,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2823 103),Z6449,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2853,Z6490,(R u1 Z8 1)⟩,⟨Z561,Z3797,Z7517,Z561⟩,⟨Z1353,Z4924,Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z5654,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z174,(R u124 Z3034 124),Z6685,Z174⟩,⟨(R u16 Z790 16),Z4078,Z7726,(R u16 Z790 16)⟩,⟨(R u93 Z1486 93),(R (R Z5056 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2310 45),Z5954,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3324,Z6903,(R Z322 u39 39)⟩,⟨(R u84 Z1032 84),(R (R Z4507 u62 62) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1658 u80 80),Z5186,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2496 49),Z6102,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3547,Z7227,(R u65 Z446 65)⟩,⟨Z1198,Z4799,Z1198,Z1198⟩,⟨(R u98 Z1956 98),Z5460,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u124 Z2671 124),Z6288,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩⟩,⟨⟨⟨Z35,Z2872,Z6530,Z35⟩,⟨Z594,Z3850,Z7553,Z594⟩,⟨Z1386,Z4962,Z1386,Z1386⟩,⟨(R u98 Z2180 98),(R (R Z5703 u62 62) u126 126),(R u98 Z2180 98),(R u98 Z2180 98)⟩⟩,⟨⟨(R u65 Z221 65),(R u124 (R u108 Z3090 108) 124),Z6743,(R u65 Z221 65)⟩,⟨Z883,Z4143,Z7833,Z883⟩,⟨(R u29 Z1502 29),Z5101,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z5988,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z343,Z3375,Z7030,Z343⟩,⟨(R u93 Z1083 93),(R (R Z4686 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1788 u39 39),Z5249,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2523 49),Z6150,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z486,Z3595,Z7308,Z486⟩,⟨(R Z1226 u20 20),Z4827,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2013 103),Z5522,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2763,Z6382,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z2891,Z6597,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u109 (R u93 Z664 93) 109),Z3886,Z7625,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1425,(R (R Z4989 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u108 Z2224 108),Z5739,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z267,Z3233,Z6794,Z267⟩,⟨Z953,Z4219,Z953,Z953⟩,⟨(R u29 Z1557 29),Z5129,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),Z6026,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u16 Z364 16),Z3455,Z7110,(R u16 Z364 16)⟩,⟨Z1135,Z4740,Z1135,Z1135⟩,⟨(R u108 (R u98 Z1846 98) 108),(R (R Z5283 u62 62) u126 126),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R u49 Z2576 49),Z6198,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z508,Z3671,Z7342,Z508⟩,⟨Z1242,Z4859,Z1242,Z1242⟩,⟨Z2042,Z5566,Z2042,Z2042⟩,⟨Z2805,Z6420,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z2988 124),Z6658,(R u65 Z125 65)⟩,⟨(R Z772 u80 80),Z4030,Z7679,(R Z772 u80 80)⟩,⟨Z1451,Z5016,Z1451,Z1451⟩,⟨(R u108 Z2281 108),(R (R Z5805 u62 62) u126 126),(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z289,Z3284,Z6854,Z289⟩,⟨(R u84 Z1016 84),Z4374,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1595 93),Z5158,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u16 Z2444 16),Z6066,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z391,Z3500,Z7174,Z391⟩,⟨Z1165,Z4763,Z1165,Z1165⟩,⟨(R u108 Z1864 108),Z5426,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2614 113),Z6242,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z541,Z3722,Z7493,Z541⟩,⟨Z1307,Z4904,Z1307,Z1307⟩,⟨(R u103 Z2061 103),Z5601,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2830 103),Z6458,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2858,Z6500,(R u1 Z18 1)⟩,⟨Z565,Z3813,Z7533,Z565⟩,⟨Z1357,Z4928,Z1357,Z1357⟩,⟨(R Z2133 u97 97),Z5659,(R Z2133 u97 97),(R Z2133 u97 97)⟩⟩,⟨⟨(R u84 Z179 84),Z3051,Z6694,(R u84 Z179 84)⟩,⟨(R u16 Z794 16),Z4087,Z7775,(R u16 Z794 16)⟩,⟨(R u93 Z1490 93),Z5068,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z5962,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z328,Z3333,Z6948,Z328⟩,⟨(R u84 Z1036 84),Z4538,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u98 Z1749 98),(R (R Z5220 u62 62) u126 126),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2506 113),Z6118,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z460,Z3574,Z7240,Z460⟩,⟨Z1203,Z4803,Z1203,Z1203⟩,⟨(R u98 Z1963 98),(R (R Z5471 u62 62) u126 126),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u49 Z2682 49),Z6354,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2876,Z6572,(R u1 Z40 1)⟩,⟨(R u108 Z601 108),Z3856,Z7557,(R u108 Z601 108)⟩,⟨Z1403,Z4969,Z1403,Z1403⟩,⟨(R Z2210 u44 44),Z5713,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),(R u124 (R u108 Z3094 108) 124),Z6756,(R u65 Z233 65)⟩,⟨(R Z907 u20 20),Z4167,Z7845,(R Z907 u20 20)⟩,⟨(R u29 Z1508 29),Z5109,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z5998,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z347,Z3388,Z7082,Z347⟩,⟨Z1107,(R (R Z4703 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u103 Z1797 103),Z5259,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2531 49),Z6162,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z492,Z3615,Z7314,Z492⟩,⟨Z1230,Z4838,Z1230,Z1230⟩,⟨(R u103 Z2020 103),Z5528,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2773,Z6390,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u113 Z2921 113),Z6608,(R u1 Z91 1)⟩,⟨Z715,Z3982,Z7638,Z715⟩,⟨(R (R Z1439 u20 20) u60 60),Z4998,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2235,(R (R Z5745 u62 62) u126 126),Z2235,Z2235⟩⟩,⟨⟨Z273,Z3242,Z6809,Z273⟩,⟨(R Z959 u20 20),(R (R Z4246 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1567 29),Z5137,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6036,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u16 Z368 16),Z3463,Z7116,(R u16 Z368 16)⟩,⟨Z1143,Z4746,Z1143,Z1143⟩,⟨Z1851,Z5299,Z1851,Z1851⟩,⟨(R u49 Z2586 49),Z6210,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z512,Z3677,Z7352,Z512⟩,⟨(R u84 Z1246 84),Z4864,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2046,Z5577,Z2046,Z2046⟩,⟨(R Z2811 u39 39),Z6432,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3018,Z6666,(R u65 Z129 65)⟩,⟨(R u16 Z778 16),(R (R Z4042 u62 62) u126 126),Z7686,(R u16 Z778 16)⟩,⟨(R u124 Z1455 124),Z5022,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2286 108),(R (R Z5845 u62 62) u126 126),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z293,Z3299,Z6861,Z293⟩,⟨(R u84 Z1020 84),Z4402,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u16 Z1623 16),(R (R Z5163 u62 62) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2456 u44 44),Z6078,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R Z400 u80 80),Z3506,Z7182,(R Z400 u80 80)⟩,⟨Z1172,Z4769,Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z5434,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z6252,Z2626,Z2626⟩⟩,⟨⟨Z545,Z3756,Z7501,Z545⟩,⟨Z1316,Z4909,Z1316,Z1316⟩,⟨(R u103 Z2065 103),(R (R Z5606 u62 62) u126 126),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2840,Z6470,Z2840,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2863,Z6512,(R u65 Z22 65)⟩,⟨(R u16 Z570 16),Z3825,Z7538,(R u16 Z570 16)⟩,⟨Z1362,Z4933,Z1362,Z1362⟩,⟨(R u108 (R u98 Z2164 98) 108),Z5668,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩⟩,⟨⟨(R u84 Z184 84),(R u124 Z3082 124),Z6704,(R u84 Z184 84)⟩,⟨(R u16 Z798 16),Z4107,Z7803,(R u16 Z798 16)⟩,⟨(R u93 Z1494 93),Z5090,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z5974,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z332,Z3352,Z6974,Z332⟩,⟨(R u84 Z1040 84),(R (R Z4583 u62 62) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u98 Z1757 98),Z5235,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2511 113),Z6125,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z471,Z3581,Z7259,Z471⟩,⟨Z1210,(R (R Z4811 u62 62) u126 126),Z1210,Z1210⟩,⟨(R u98 Z1969 98),(R (R Z5497 u62 62) u126 126),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2731,Z6365,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2881,Z6581,(R u65 Z63 65)⟩,⟨(R Z612 u80 80),Z3868,Z7573,(R Z612 u80 80)⟩,⟨Z1409,(R (R Z4977 u62 62) u126 126),Z1409,Z1409⟩,⟨(R Z2214 u44 44),Z5719,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨Z250,(R u124 (R u108 Z3098 108) 124),Z6766,Z250⟩,⟨(R u84 Z923 84),(R (R Z4183 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1531 93),Z5114,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z6010,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z356,Z3417,Z7087,Z356⟩,⟨Z1116,(R (R Z4730 u62 62) u126 126),Z1116,Z1116⟩,⟨(R Z1815 u97 97),(R (R Z5266 u62 62) u126 126),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2552 113),Z6172,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z498,Z3620,Z7318,Z498⟩,⟨(R u84 Z1234 84),(R (R Z4847 u62 62) u126 126),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2024 103),Z5536,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2782 u126 126),Z6398,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2942,Z6616,(R u1 Z101 1)⟩,⟨(R Z721 u80 80),Z3998,Z7661,(R Z721 u80 80)⟩,⟨(R u124 Z1443 124),Z5005,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2272 108),Z5757,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨Z281,Z3259,Z6825,Z281⟩,⟨(R u84 Z968 84),Z4315,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1581 93),Z5142,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),Z6050,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z372,Z3472,Z7146,Z372⟩,⟨Z1147,Z4751,Z1147,Z1147⟩,⟨(R u108 (R u98 Z1855 98) 108),(R (R Z5305 u62 62) u126 126),(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨(R u49 Z2590 49),Z6216,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z522,Z3696,Z7372,Z522⟩,⟨(R u29 Z1255 29),(R (R Z4874 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2052 u39 39),(R (R Z5586 u62 62) u126 126),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2818,Z6440,Z2818,Z2818⟩⟩⟩,⟨⟨⟨Z159,(R Z3024 u60 60),Z6676,Z159⟩,⟨(R u16 Z782 16),Z4050,Z7707,(R u16 Z782 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5040 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2297 45),Z5856,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z297,(R u124 Z3309 124),Z6872,Z297⟩,⟨(R u84 Z1024 84),Z4422,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1628,Z5174,Z1628,Z1628⟩,⟨(R u108 Z2478 108),Z6086,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z404 u80 80),Z3533,Z7203,(R Z404 u80 80)⟩,⟨Z1184,Z4774,Z1184,Z1184⟩,⟨Z1940,(R (R Z5441 u62 62) u126 126),Z1940,Z1940⟩,⟨(R Z2651 u20 20),Z6264,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z550,Z3762,Z7507,Z550⟩,⟨Z1327,Z4914,Z1327,Z1327⟩,⟨Z2072,(R (R Z5623 u62 62) u126 126),Z2072,Z2072⟩,⟨Z2845,Z6475,Z2845,Z2845⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2850,Z6484,(R u1 Z4 1)⟩,⟨Z557,Z3793,Z7513,Z557⟩,⟨Z1348,Z4920,Z1348,Z1348⟩,⟨(R u45 Z2090 45),Z5649,(R u45 Z2090 45),(R u45 Z2090 45)⟩⟩,⟨⟨(R Z167 u20 20),(R u124 Z3031 124),Z6682,(R Z167 u20 20)⟩,⟨(R u16 Z787 16),Z4067,Z7719,(R u16 Z787 16)⟩,⟨(R u29 Z1483 29),(R (R Z5049 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),(R (R Z5871 u62 62) u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z314,Z3319,Z6880,Z314⟩,⟨(R u84 Z1029 84),Z4471,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1655 u80 80),Z5182,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2493 49),Z6096,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3540,Z7211,(R u65 Z434 65)⟩,⟨Z1195,Z4780,Z1195,Z1195⟩,⟨(R Z1950 u34 34),Z5457,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6278,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2869,Z6522,(R u65 Z29 65)⟩,⟨Z579,Z3843,Z7544,Z579⟩,⟨Z1380,Z4955,Z1380,Z1380⟩,⟨(R u108 (R u98 Z2177 98) 108),Z5693,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩⟩,⟨⟨Z194,(R u124 Z3087 124),Z6723,Z194⟩,⟨(R u113 (R u65 Z872 65) 113),Z4130,Z7810,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),Z5097,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z5984,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z340,Z3370,Z7001,Z340⟩,⟨(R u93 Z1076 93),Z4619,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5245 u62 62) u126 126),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2519 113),Z6140,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z482,Z3591,Z7285,Z482⟩,⟨Z1221,Z4822,Z1221,Z1221⟩,⟨(R u103 Z2008 103),Z5512,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2757,Z6372,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z2887,Z6592,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u109 (R u93 Z654 93) 109),Z3883,Z7608,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,Z4985,Z1414,Z1414⟩,⟨(R u108 Z2220 108),Z5734,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z262,(R u109 (R u93 Z3151 93) 109),Z6774,Z262⟩,⟨Z928,Z4206,Z928,Z928⟩,⟨(R u29 Z1554 29),Z5122,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z6020,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3451,Z7095,(R u16 Z361 16)⟩,⟨Z1132,Z4737,Z1132,Z1132⟩,⟨Z1837,Z5278,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6186,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z504,Z3649,Z7335,Z504⟩,⟨(R u84 Z1239 84),Z4855,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2029 103),Z5547,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2787,Z6414,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z2975 124),Z6628,(R u65 Z116 65)⟩,⟨Z767,Z4015,Z7673,Z767⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5011,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u108 Z2277 108),(R (R Z5784 u62 62) u126 126),(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨Z286,Z3272,Z6834,Z286⟩,⟨Z979,Z4354,Z979,Z979⟩,⟨(R u93 Z1592 93),Z5153,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6058,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z385,Z3495,Z7158,Z385⟩,⟨Z1157,Z4757,Z1157,Z1157⟩,⟨(R u98 Z1860 98),Z5419,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2605 113),Z6228,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z536,Z3716,Z7489,Z536⟩,⟨(R u93 Z1293 93),(R (R Z4896 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2058 103),(R (R Z5596 u62 62) u126 126),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2827 103),Z6450,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2855,Z6492,(R u1 Z11 1)⟩,⟨Z562,Z3799,Z7518,Z562⟩,⟨Z1354,Z4925,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z5656,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R u84 Z175 84),(R u124 Z3035 124),Z6687,(R u84 Z175 84)⟩,⟨(R u16 Z791 16),Z4079,Z7729,(R u16 Z791 16)⟩,⟨(R u93 Z1487 93),Z5058,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z5956,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3325,Z6909,(R Z323 u39 39)⟩,⟨(R u84 Z1033 84),Z4531,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5188 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z6106,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3550,Z7233,(R u65 Z447 65)⟩,⟨Z1199,Z4800,Z1199,Z1199⟩,⟨(R u98 Z1957 98),(R (R Z5462 u62 62) u126 126),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6292,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2873,Z6532,(R u1 Z36 1)⟩,⟨(R u108 Z595 108),Z3852,Z7554,(R u108 Z595 108)⟩,⟨Z1394,(R (R Z4964 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u98 Z2182 98),(R (R Z5707 u62 62) u126 126),(R u98 Z2182 98),(R u98 Z2182 98)⟩⟩,⟨⟨(R u65 Z226 65),(R u124 Z3091 124),Z6748,(R u65 Z226 65)⟩,⟨(R Z904 u20 20),Z4146,Z7834,(R Z904 u20 20)⟩,⟨(R u29 Z1503 29),Z5103,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z5993,Z2329,Z2329⟩⟩,⟨⟨(R u103 Z344 103),Z3376,Z7039,(R u103 Z344 103)⟩,⟨Z1091,(R (R Z4687 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1789,Z5253,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6154,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z488,Z3596,Z7309,Z488⟩,⟨(R Z1227 u20 20),Z4829,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 Z2015 103),Z5525,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2764,Z6383,Z2764,Z2764⟩⟩⟩,⟨⟨⟨Z88,Z2892,Z6598,Z88⟩,⟨Z671,Z3974,Z7626,Z671⟩,⟨(R (R Z1435 u20 20) u60 60),Z4991,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u108 Z2225 108),(R (R Z5741 u62 62) u126 126),(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z268,Z3234,Z6798,Z268⟩,⟨Z954,Z4231,Z954,Z954⟩,⟨(R u29 Z1564 29),Z5131,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),Z6028,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z365,Z3456,Z7112,Z365⟩,⟨Z1137,Z4741,Z1137,Z1137⟩,⟨(R u98 Z1847 98),Z5294,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2577 49),Z6200,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z509,Z3672,Z7344,Z509⟩,⟨Z1243,Z4861,Z1243,Z1243⟩,⟨Z2043,(R (R Z5570 u62 62) u126 126),Z2043,Z2043⟩,⟨(R Z2808 u39 39),Z6426,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2997 u126 126),Z6660,(R u65 Z126 65)⟩,⟨(R Z773 u80 80),Z4031,Z7680,(R Z773 u80 80)⟩,⟨(R u124 Z1452 124),Z5017,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z5809 u62 62) u126 126),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨Z290,(R u124 Z3295 124),Z6857,Z290⟩,⟨(R u84 Z1017 84),Z4378,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1604,Z5159,Z1604,Z1604⟩,⟨(R u16 Z2450 16),Z6068,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z392,Z3501,Z7177,Z392⟩,⟨Z1167,Z4764,Z1167,Z1167⟩,⟨Z1871,Z5427,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6244,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z542,Z3733,Z7495,Z542⟩,⟨Z1309,Z4906,Z1309,Z1309⟩,⟨(R u103 Z2062 103),Z5602,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2831,Z6460,Z2831,Z2831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2859,Z6501,(R u65 Z19 65)⟩,⟨(R u16 Z566 16),Z3818,Z7534,(R u16 Z566 16)⟩,⟨Z1358,Z4930,Z1358,Z1358⟩,⟨Z2136,(R (R Z5661 u62 62) u126 126),Z2136,Z2136⟩⟩,⟨⟨Z180,(R u124 Z3079 124),Z6696,Z180⟩,⟨(R u16 Z795 16),Z4099,Z7782,(R u16 Z795 16)⟩,⟨(R u93 Z1491 93),Z5069,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z5964,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z329,Z3335,Z6950,Z329⟩,⟨(R u84 Z1037 84),(R (R Z4546 u62 62) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 Z1750 98),Z5229,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2507 113),Z6120,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z465,Z3575,Z7242,Z465⟩,⟨Z1204,Z4804,Z1204,Z1204⟩,⟨Z1966,Z5476,Z1966,Z1966⟩,⟨(R u113 Z2708 113),Z6356,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2877,Z6577,(R u1 Z41 1)⟩,⟨(R u108 Z606 108),Z3857,Z7559,(R u108 Z606 108)⟩,⟨Z1406,Z4972,Z1406,Z1406⟩,⟨(R Z2211 u44 44),(R (R Z5715 u62 62) u126 126),(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨Z244,(R u124 (R u108 Z3095 108) 124),Z6758,Z244⟩,⟨(R u84 Z920 84),Z4170,Z7846,(R u84 Z920 84)⟩,⟨(R u93 Z1527 93),Z5110,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6000,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z353,Z3390,Z7083,Z353⟩,⟨Z1108,Z4707,Z1108,Z1108⟩,⟨(R u103 Z1798 103),Z5262,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),Z6164,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z495,Z3617,Z7315,Z495⟩,⟨Z1231,Z4839,Z1231,Z1231⟩,⟨(R u103 Z2021 103),(R (R Z5530 u62 62) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2776,Z6392,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u113 Z2927 113),Z6610,(R u1 Z92 1)⟩,⟨(R Z718 u80 80),Z3990,Z7640,(R Z718 u80 80)⟩,⟨Z1440,(R (R Z5000 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2241,(R (R Z5748 u62 62) u126 126),Z2241,Z2241⟩⟩,⟨⟨Z275,Z3246,Z6813,Z275⟩,⟨(R Z960 u20 20),(R (R Z4247 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1568 29),Z5138,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),Z6038,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z369,Z3464,Z7117,Z369⟩,⟨Z1144,Z4747,Z1144,Z1144⟩,⟨(R u108 Z1852 108),(R (R Z5301 u62 62) u126 126),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2587 49),Z6212,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z513,Z3679,Z7362,Z513⟩,⟨Z1247,(R (R Z4866 u62 62) u126 126),Z1247,Z1247⟩,⟨Z2047,(R (R Z5579 u62 62) u126 126),Z2047,Z2047⟩,⟨(R Z2812 u39 39),Z6434,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3020 u60 60),Z6668,(R u65 Z130 65)⟩,⟨(R u16 Z779 16),(R (R Z4043 u62 62) u126 126),Z7687,(R u16 Z779 16)⟩,⟨(R u84 Z1456 84),(R (R Z5027 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z5848 u62 62) u126 126),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z294,Z3300,Z6862,Z294⟩,⟨(R u84 Z1021 84),Z4406,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1624,Z5164,Z1624,Z1624⟩,⟨(R u108 Z2466 108),Z6080,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z401 u80 80),Z3527,Z7183,(R Z401 u80 80)⟩,⟨Z1175,Z4770,Z1175,Z1175⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5436,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2628,Z6258,Z2628,Z2628⟩⟩,⟨⟨Z546,Z3758,Z7503,Z546⟩,⟨Z1321,Z4910,Z1321,Z1321⟩,⟨(R u103 Z2066 103),Z5611,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2841,Z6472,Z2841,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2864,Z6514,(R u65 Z24 65)⟩,⟨(R u16 Z571 16),Z3826,Z7540,(R u16 Z571 16)⟩,⟨Z1368,(R (R Z4935 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u98 Z2170 98),(R (R Z5670 u62 62) u126 126),(R u98 Z2170 98),(R u98 Z2170 98)⟩⟩,⟨⟨Z185,(R u124 Z3083 124),Z6708,Z185⟩,⟨(R u16 Z799 16),(R (R Z4114 u62 62) u126 126),Z7804,(R u16 Z799 16)⟩,⟨(R u93 Z1495 93),Z5092,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z5976,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3353,Z6977,(R u103 Z333 103)⟩,⟨(R u84 Z1041 84),Z4595,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5236,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2512 113),Z6128,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z472,Z3582,Z7260,Z472⟩,⟨Z1211,Z4814,Z1211,Z1211⟩,⟨Z1974,(R (R Z5501 u62 62) u126 126),Z1974,Z1974⟩,⟨Z2734,Z6366,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2882,Z6582,(R u65 Z64 65)⟩,⟨Z618,Z3875,Z7576,Z618⟩,⟨Z1410,Z4978,Z1410,Z1410⟩,⟨Z2215,Z5721,Z2215,Z2215⟩⟩,⟨⟨Z255,(R u124 Z3100 124),Z6768,Z255⟩,⟨(R u84 Z924 84),Z4187,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1532 93),Z5115,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),Z6012,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z357,Z3422,Z7089,Z357⟩,⟨Z1117,(R (R Z4731 u62 62) u126 126),Z1117,Z1117⟩,⟨Z1818,Z5271,Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6178,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z499,Z3642,Z7319,Z499⟩,⟨Z1235,Z4849,Z1235,Z1235⟩,⟨(R u103 Z2025 103),Z5537,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2783,Z6400,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2946,Z6618,(R u1 Z102 1)⟩,⟨Z722,Z4002,Z7662,Z722⟩,⟨(R u84 Z1444 84),Z5006,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2273 108),(R (R Z5759 u62 62) u126 126),(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨Z282,Z3260,Z6828,Z282⟩,⟨(R u84 Z969 84),Z4318,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1582 93),Z5143,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6052,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u16 Z373 16),Z3488,Z7147,(R u16 Z373 16)⟩,⟨Z1148,Z4753,Z1148,Z1148⟩,⟨(R u98 Z1856 98),Z5306,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2591 49),Z6218,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z524,Z3707,Z7376,Z524⟩,⟨(R u93 Z1281 93),(R (R Z4887 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2053 u39 39),Z5587,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2819 103),Z6442,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u124 Z3026 124),Z6678,(R Z162 u20 20)⟩,⟨(R u16 Z783 16),Z4051,Z7708,(R u16 Z783 16)⟩,⟨(R u29 Z1469 29),Z5042,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),(R (R Z5858 u62 62) u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z298,Z3310,Z6874,Z298⟩,⟨(R u84 Z1025 84),Z4430,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1641,(R (R Z5176 u62 62) u126 126),Z1641,Z1641⟩,⟨(R Z2485 u80 80),Z6088,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z405 u80 80),Z3534,Z7204,(R Z405 u80 80)⟩,⟨Z1190,Z4775,Z1190,Z1190⟩,⟨(R Z1945 u34 34),Z5442,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6270,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z551,Z3763,Z7508,Z551⟩,⟨Z1328,Z4915,Z1328,Z1328⟩,⟨Z2076,Z5633,Z2076,Z2076⟩,⟨Z2846,Z6476,Z2846,Z2846⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2851,Z6486,(R u1 Z5 1)⟩,⟨Z559,Z3794,Z7514,Z559⟩,⟨Z1349,Z4922,Z1349,Z1349⟩,⟨(R u109 Z2110 109),(R (R Z5652 u62 62) u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z172,(R u124 Z3032 124),Z6683,Z172⟩,⟨(R u16 Z788 16),Z4071,Z7723,(R u16 Z788 16)⟩,⟨(R u93 Z1484 93),(R (R Z5052 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2308 45),Z5935,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z317,Z3320,Z6887,Z317⟩,⟨(R u84 Z1030 84),Z4494,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1656 u80 80),Z5183,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2494 49),Z6098,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3545,Z7213,(R u65 Z440 65)⟩,⟨Z1196,(R (R Z4782 u62 62) u126 126),Z1196,Z1196⟩,⟨(R u98 Z1951 98),Z5458,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u124 Z2665 124),Z6280,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2870,Z6524,(R u65 Z31 65)⟩,⟨(R u16 Z582 16),Z3847,Z7545,(R u16 Z582 16)⟩,⟨Z1381,Z4956,Z1381,Z1381⟩,⟨(R u108 Z2178 108),(R (R Z5696 u62 62) u126 126),(R u108 Z2178 108),(R u108 Z2178 108)⟩⟩,⟨⟨(R u1 Z195 1),(R u124 (R u108 Z3088 108) 124),Z6725,(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4134,Z7811,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,Z5098,Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z5985,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3372,Z7011,(R u103 Z341 103)⟩,⟨(R u93 Z1077 93),(R (R Z4667 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5247,Z1765,Z1765⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6146,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z483,Z3593,Z7286,Z483⟩,⟨(R Z1222 u20 20),(R (R Z4824 u62 62) u126 126),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u103 Z2009 103),(R (R Z5519 u62 62) u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2758 u62 62),Z6378,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2888,Z6594,(R u65 Z69 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z3884,Z7611,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1416,Z4986,Z1416,Z1416⟩,⟨(R u108 Z2222 108),(R (R Z5736 u62 62) u126 126),(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨Z263,Z3211,Z6777,Z263⟩,⟨Z934,Z4207,Z934,Z934⟩,⟨(R u29 Z1555 29),(R (R Z5125 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2381 u126 126),Z6022,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u16 Z362 16),Z3452,Z7099,(R u16 Z362 16)⟩,⟨Z1133,Z4738,Z1133,Z1133⟩,⟨(R (R Z1840 u34 34) u44 44),Z5279,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6188,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z506,Z3651,Z7338,Z506⟩,⟨(R u84 Z1240 84),(R (R Z4857 u62 62) u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2030,(R (R Z5549 u62 62) u126 126),Z2030,Z2030⟩,⟨Z2792,Z6416,Z2792,Z2792⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z2976 124),Z6654,(R u65 Z117 65)⟩,⟨Z768,Z4023,Z7674,Z768⟩,⟨(R u124 Z1449 124),Z5014,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z5788 u62 62) u126 126),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z287,Z3273,Z6838,Z287⟩,⟨Z980,(R (R Z4362 u62 62) u126 126),Z980,Z980⟩,⟨(R u93 Z1593 93),(R (R Z5155 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),Z6060,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z386,Z3496,Z7165,Z386⟩,⟨Z1158,Z4758,Z1158,Z1158⟩,⟨(R u108 Z1861 108),Z5420,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2612 113),Z6232,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z537,Z3718,Z7490,Z537⟩,⟨(R u93 Z1299 93),(R (R Z4899 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2059 103),Z5598,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2828,Z6451,Z2828,Z2828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2856,Z6497,(R u1 Z12 1)⟩,⟨Z563,Z3800,Z7521,Z563⟩,⟨Z1355,Z4926,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z5657,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z176,Z3037,Z6688,Z176⟩,⟨(R u16 Z792 16),Z4081,Z7771,(R u16 Z792 16)⟩,⟨(R u93 Z1488 93),Z5062,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z5958,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3327,Z6912,(R Z325 u39 39)⟩,⟨(R u84 Z1034 84),Z4534,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5192 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2500 49),Z6108,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z455,Z3564,Z7235,Z455⟩,⟨Z1200,Z4801,Z1200,Z1200⟩,⟨(R u98 Z1961 98),Z5463,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u84 Z2673 84),Z6350,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2874,Z6569,(R u1 Z37 1)⟩,⟨Z599,Z3854,Z7555,Z599⟩,⟨Z1396,Z4967,Z1396,Z1396⟩,⟨Z2189,Z5708,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z227 65),(R u124 (R u108 Z3092 108) 124),Z6753,(R u65 Z227 65)⟩,⟨(R Z905 u20 20),Z4147,Z7835,(R Z905 u20 20)⟩,⟨(R u29 Z1505 29),Z5106,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z5994,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3382,Z7054,(R u103 Z345 103)⟩,⟨Z1095,(R (R Z4701 u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1791 u39 39),(R (R Z5256 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),Z6156,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z489,Z3613,Z7311,Z489⟩,⟨(R u84 Z1228 84),Z4831,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2016 103),Z5526,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2770,Z6384,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2893,Z6600,(R u1 Z89 1)⟩,⟨(R u16 Z682 16),Z3978,Z7634,(R u16 Z682 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4992,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2230,Z5742,Z2230,Z2230⟩⟩,⟨⟨Z269,Z3235,Z6800,Z269⟩,⟨(R Z957 u20 20),Z4234,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1565 29),Z5132,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z6030,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z366,Z3460,Z7113,Z366⟩,⟨Z1140,Z4742,Z1140,Z1140⟩,⟨(R u98 Z1848 98),(R (R Z5296 u62 62) u126 126),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2578 49),Z6202,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z510,Z3674,Z7345,Z510⟩,⟨(R u84 Z1244 84),Z4862,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2044,Z5571,Z2044,Z2044⟩,⟨Z2809,Z6428,Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2999,Z6662,(R u65 Z127 65)⟩,⟨(R Z774 u80 80),Z4034,Z7681,(R Z774 u80 80)⟩,⟨(R u84 Z1453 84),(R (R Z5019 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z5812 u62 62) u126 126),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z291,(R u124 Z3296 124),Z6858,Z291⟩,⟨(R u84 Z1018 84),Z4385,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1606,Z5160,Z1606,Z1606⟩,⟨(R u16 Z2451 16),Z6070,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z395,Z3503,Z7179,Z395⟩,⟨Z1169,(R (R Z4766 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u45 Z1880 45),(R (R Z5429 u62 62) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2616 113),Z6246,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z543,Z3735,Z7497,Z543⟩,⟨Z1310,Z4907,Z1310,Z1310⟩,⟨(R u103 Z2063 103),Z5603,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2833 103),Z6462,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2860,Z6502,(R u65 Z20 65)⟩,⟨Z567,Z3821,Z7536,Z567⟩,⟨Z1359,Z4931,Z1359,Z1359⟩,⟨(R (R Z2157 u34 34) u44 44),Z5662,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩⟩,⟨⟨(R u84 Z181 84),(R u124 Z3080 124),Z6698,(R u84 Z181 84)⟩,⟨(R u16 Z796 16),Z4102,Z7785,(R u16 Z796 16)⟩,⟨(R u93 Z1492 93),(R (R Z5071 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z5966,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3339,Z6951,(R u103 Z330 103)⟩,⟨(R u84 Z1038 84),(R (R Z4547 u62 62) u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u98 Z1751 98),Z5230,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2508 113),Z6122,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z466,Z3577,Z7243,Z466⟩,⟨Z1205,Z4806,Z1205,Z1205⟩,⟨(R u98 Z1967 98),(R (R Z5479 u62 62) u126 126),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2713 113),Z6358,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2878,Z6578,(R u1 Z43 1)⟩,⟨(R u108 Z607 108),Z3861,Z7567,(R u108 Z607 108)⟩,⟨Z1407,Z4974,Z1407,Z1407⟩,⟨(R Z2212 u44 44),Z5716,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z247,(R u124 Z3096 124),Z6759,Z247⟩,⟨(R u84 Z921 84),Z4171,Z7848,(R u84 Z921 84)⟩,⟨(R u93 Z1528 93),Z5111,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2336 45),Z6006,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z354,Z3405,Z7084,Z354⟩,⟨Z1111,(R (R Z4714 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u103 Z1808 103),Z5263,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2550 113),Z6168,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z496,Z3618,Z7316,Z496⟩,⟨(R u84 Z1232 84),Z4840,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2022 103),Z5532,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2779,Z6394,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u113 Z2933 113),Z6612,(R u1 Z99 1)⟩,⟨(R Z719 u80 80),Z3991,Z7641,(R Z719 u80 80)⟩,⟨(R u84 Z1441 84),Z5002,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2269 108),Z5749,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z276,Z3255,Z6821,Z276⟩,⟨Z962,Z4313,Z962,Z962⟩,⟨(R u29 Z1569 29),Z5139,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6046,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u16 Z370 16),Z3465,Z7120,(R u16 Z370 16)⟩,⟨Z1145,(R (R Z4749 u62 62) u126 126),Z1145,Z1145⟩,⟨(R u108 Z1853 108),Z5302,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2588 49),Z6214,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z518,Z3689,Z7364,Z518⟩,⟨Z1251,Z4867,Z1251,Z1251⟩,⟨Z2049,(R (R Z5582 u62 62) u126 126),Z2049,Z2049⟩,⟨Z2815,Z6436,Z2815,Z2815⟩⟩⟩,⟨⟨⟨Z139,(R Z3022 u60 60),Z6672,Z139⟩,⟨(R u16 Z780 16),Z4045,Z7697,(R u16 Z780 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5037,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z5852 u62 62) u126 126),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z295,(R u124 Z3307 124),Z6869,Z295⟩,⟨(R u84 Z1022 84),(R (R Z4414 u62 62) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u16 Z1625 16),Z5172,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u108 Z2467 108),Z6082,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z402,Z3528,Z7187,Z402⟩,⟨Z1180,Z4771,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5438,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2649 u60 60),Z6260,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z547,Z3759,Z7504,Z547⟩,⟨Z1322,Z4911,Z1322,Z1322⟩,⟨Z2070,Z5613,Z2070,Z2070⟩,⟨Z2843,Z6473,Z2843,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2865,Z6515,(R u65 Z25 65)⟩,⟨Z573,Z3827,Z7541,Z573⟩,⟨Z1369,Z4952,Z1369,Z1369⟩,⟨(R u98 Z2171 98),Z5675,(R u98 Z2171 98),(R u98 Z2171 98)⟩⟩,⟨⟨(R u84 Z186 84),(R u124 (R u108 Z3084 108) 124),Z6712,(R u84 Z186 84)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4115 u62 62) u126 126),Z7806,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z5093,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z5978,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z334,Z3355,Z6978,Z334⟩,⟨Z1042,Z4599,Z1042,Z1042⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5238,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2514 113),Z6134,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z475,Z3585,Z7266,Z475⟩,⟨Z1215,Z4815,Z1215,Z1215⟩,⟨(R u103 Z2004 103),(R (R Z5504 u62 62) u126 126),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2750,Z6367,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z2883,Z6584,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u45 (R u29 Z628 29) 45),Z3880,Z7577,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,Z4979,Z1411,Z1411⟩,⟨(R u108 Z2217 108),(R (R Z5723 u62 62) u126 126),(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨Z256,(R u45 (R u29 Z3121 29) 45),Z6770,Z256⟩,⟨(R u84 Z925 84),Z4194,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1534 93),Z5116,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),Z6014,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3427,Z7091,(R u16 Z358 16)⟩,⟨Z1119,Z4733,Z1119,Z1119⟩,⟨Z1824,Z5273,Z1824,Z1824⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6180,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z501,Z3644,Z7320,Z501⟩,⟨Z1236,Z4850,Z1236,Z1236⟩,⟨(R u103 Z2026 103),Z5538,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2784 u126 126),Z6402,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2967 u60 60) u62 62),Z6620,(R u1 Z103 1)⟩,⟨Z724,Z4006,Z7663,Z724⟩,⟨Z1445,Z5007,Z1445,Z1445⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5779,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z283,Z3261,Z6830,Z283⟩,⟨(R u84 Z970 84),Z4319,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1583 93),Z5144,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),Z6054,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z380,Z3489,Z7148,Z380⟩,⟨Z1152,Z4754,Z1152,Z1152⟩,⟨(R u98 Z1857 98),(R (R Z5308 u62 62) u126 126),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2602 113),Z6220,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z531,Z3708,Z7383,Z531⟩,⟨(R u93 Z1286 93),Z4888,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2054 u39 39),Z5592,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u103 Z2821 103),Z6444,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u124 Z3028 124),Z6679,(R Z164 u20 20)⟩,⟨(R u16 Z784 16),Z4054,Z7710,(R u16 Z784 16)⟩,⟨(R u29 Z1473 29),Z5043,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),(R (R Z5862 u62 62) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z299,(R Z3314 u126 126),Z6875,Z299⟩,⟨(R u84 Z1026 84),Z4450,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1650,Z5177,Z1650,Z1650⟩,⟨(R u49 Z2490 49),Z6090,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z406,Z3536,Z7206,Z406⟩,⟨Z1191,Z4777,Z1191,Z1191⟩,⟨(R Z1946 u34 34),Z5443,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6272,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z554,Z3764,Z7509,Z554⟩,⟨Z1341,Z4916,Z1341,Z1341⟩,⟨Z2082,(R (R Z5636 u62 62) u126 126),Z2082,Z2082⟩,⟨Z2847,Z6478,Z2847,Z2847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2852,Z6488,(R u1 Z7 1)⟩,⟨Z560,Z3795,Z7516,Z560⟩,⟨Z1351,Z4923,Z1351,Z1351⟩,⟨(R u109 Z2115 109),Z5653,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨(R u84 Z173 84),(R u124 Z3033 124),Z6684,(R u84 Z173 84)⟩,⟨(R u16 Z789 16),Z4075,Z7725,(R u16 Z789 16)⟩,⟨(R u93 Z1485 93),Z5053,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2309 45),Z5939,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z321,Z3323,Z6896,Z321⟩,⟨(R u84 Z1031 84),(R (R Z4506 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1657 u80 80),(R (R Z5185 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2495 49),Z6100,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3546,Z7214,(R u65 Z441 65)⟩,⟨Z1197,Z4783,Z1197,Z1197⟩,⟨Z1954,Z5459,Z1954,Z1954⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6284,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z2871,Z6528,(R (R u65 Z34 65) u97 97)⟩,⟨Z593,Z3849,Z7552,Z593⟩,⟨Z1383,Z4957,Z1383,Z1383⟩,⟨(R u98 Z2179 98),(R (R Z5700 u62 62) u126 126),(R u98 Z2179 98),(R u98 Z2179 98)⟩⟩,⟨⟨Z218,(R u124 Z3089 124),Z6726,Z218⟩,⟨(R u113 (R u65 Z876 65) 113),Z4139,Z7817,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5100 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z5986,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3373,Z7029,(R u103 Z342 103)⟩,⟨(R u93 Z1082 93),Z4675,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1786 u39 39),Z5248,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,Z6148,Z2522,Z2522⟩⟩,⟨⟨Z485,Z3594,Z7307,Z485⟩,⟨(R Z1224 u20 20),Z4826,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2010 103),Z5521,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2760 u62 62),Z6380,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z2889,Z6596,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u109 (R u93 Z663 93) 109),Z3885,Z7618,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1419,Z4987,Z1419,Z1419⟩,⟨(R u108 Z2223 108),Z5737,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z266,Z3216,Z6778,Z266⟩,⟨Z936,Z4210,Z936,Z936⟩,⟨(R u29 Z1556 29),Z5127,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z6024,Z2382,Z2382⟩⟩,⟨⟨Z363,Z3454,Z7107,Z363⟩,⟨Z1134,Z4739,Z1134,Z1134⟩,⟨(R u98 Z1845 98),Z5280,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2575,Z6192,Z2575,Z2575⟩⟩,⟨⟨Z507,Z3652,Z7341,Z507⟩,⟨Z1241,Z4858,Z1241,Z1241⟩,⟨Z2041,(R (R Z5557 u62 62) u126 126),Z2041,Z2041⟩,⟨Z2796,Z6418,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z2987 124),Z6656,(R u65 Z118 65)⟩,⟨(R Z771 u80 80),Z4027,Z7678,(R Z771 u80 80)⟩,⟨(R u84 Z1450 84),Z5015,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z5800 u62 62) u126 126),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z288,Z3274,Z6851,Z288⟩,⟨Z988,(R (R Z4363 u62 62) u126 126),Z988,Z988⟩,⟨(R u93 Z1594 93),Z5156,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z6065,Z2435,Z2435⟩⟩,⟨⟨Z389,Z3498,Z7166,Z389⟩,⟨Z1160,Z4761,Z1160,Z1160⟩,⟨(R u108 Z1862 108),Z5424,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2613 113),Z6238,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z539,Z3719,Z7492,Z539⟩,⟨Z1304,(R (R Z4903 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u103 Z2060 103),Z5599,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u103 Z2829 103),Z6452,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2857,Z6498,(R u1 Z14 1)⟩,⟨Z564,Z3811,Z7531,Z564⟩,⟨Z1356,Z4927,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z5658,(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z178,Z3038,Z6692,Z178⟩,⟨(R u16 Z793 16),Z4083,Z7774,(R u16 Z793 16)⟩,⟨(R u93 Z1489 93),Z5063,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z5960,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3328,Z6947,(R Z326 u39 39)⟩,⟨(R u84 Z1035 84),Z4535,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5217,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6114,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z459,Z3572,Z7237,Z459⟩,⟨Z1201,Z4802,Z1201,Z1201⟩,⟨(R u98 Z1962 98),Z5469,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6352,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2875,Z6570,(R u1 Z38 1)⟩,⟨(R u108 Z600 108),Z3855,Z7556,(R u108 Z600 108)⟩,⟨Z1402,Z4968,Z1402,Z1402⟩,⟨Z2209,Z5711,Z2209,Z2209⟩⟩,⟨⟨(R u65 Z232 65),(R u124 Z3093 124),Z6755,(R u65 Z232 65)⟩,⟨(R Z906 u20 20),Z4155,Z7844,(R Z906 u20 20)⟩,⟨(R u29 Z1506 29),Z5108,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z5996,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u103 Z346 103),Z3385,Z7056,(R u103 Z346 103)⟩,⟨Z1102,(R (R Z4702 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u103 Z1796 103),Z5258,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2529 49),Z6160,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z491,Z3614,Z7312,Z491⟩,⟨Z1229,(R (R Z4836 u62 62) u126 126),Z1229,Z1229⟩,⟨(R u103 Z2019 103),Z5527,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2772,Z6386,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2895 49),Z6606,(R u1 Z90 1)⟩,⟨Z696,Z3979,Z7635,Z696⟩,⟨(R (R Z1438 u20 20) u60 60),Z4997,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2231,Z5743,Z2231,Z2231⟩⟩,⟨⟨Z270,Z3237,Z6801,Z270⟩,⟨(R Z958 u20 20),Z4235,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z5136 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z6034,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u16 Z367 16),Z3462,Z7114,(R u16 Z367 16)⟩,⟨Z1142,Z4744,Z1142,Z1142⟩,⟨(R u108 Z1849 108),Z5298,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2579 49),Z6204,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z511,Z3675,Z7348,Z511⟩,⟨(R u84 Z1245 84),Z4863,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2045,(R (R Z5575 u62 62) u126 126),Z2045,Z2045⟩,⟨(R Z2810 u39 39),Z6430,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3017,Z6664,(R u65 Z128 65)⟩,⟨Z776,Z4035,Z7684,Z776⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5020,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z5816 u62 62) u126 126),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z292,(R u124 Z3297 124),Z6860,Z292⟩,⟨(R u84 Z1019 84),Z4387,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u16 Z1618 16),Z5161,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u16 Z2455 16),Z6072,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z398,Z3505,Z7180,Z398⟩,⟨Z1170,Z4767,Z1170,Z1170⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5432,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),Z6248,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z544,Z3737,Z7498,Z544⟩,⟨Z1315,Z4908,Z1315,Z1315⟩,⟨(R u103 Z2064 103),Z5604,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2835,Z6464,Z2835,Z2835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2862,Z6504,(R u65 Z21 65)⟩,⟨Z568,Z3823,Z7537,Z568⟩,⟨Z1360,Z4932,Z1360,Z1360⟩,⟨(R (R Z2158 u34 34) u44 44),Z5666,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩⟩,⟨⟨Z182,(R u124 (R u108 Z3081 108) 124),Z6700,Z182⟩,⟨(R u16 Z797 16),Z4103,Z7789,(R u16 Z797 16)⟩,⟨(R u93 Z1493 93),Z5089,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z5968,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z331,Z3351,Z6953,Z331⟩,⟨(R u84 Z1039 84),Z4551,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u98 Z1756 98),(R (R Z5233 u62 62) u126 126),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2510 113),Z6124,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z469,Z3578,Z7257,Z469⟩,⟨Z1209,Z4809,Z1209,Z1209⟩,⟨(R u98 Z1968 98),(R (R Z5492 u62 62) u126 126),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2720 113),Z6360,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2880,Z6580,(R u65 Z62 65)⟩,⟨(R u108 Z611 108),Z3866,Z7570,(R u108 Z611 108)⟩,⟨Z1408,Z4975,Z1408,Z1408⟩,⟨(R Z2213 u44 44),Z5718,(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨Z249,(R u124 (R u108 Z3097 108) 124),Z6763,Z249⟩,⟨(R u84 Z922 84),(R (R Z4182 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1529 93),(R (R Z5113 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),Z6008,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u16 Z355 16),Z3413,Z7086,(R u16 Z355 16)⟩,⟨Z1114,(R (R Z4715 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u103 Z1809 103),Z5264,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6170,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z497,Z3619,Z7317,Z497⟩,⟨(R u84 Z1233 84),Z4842,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u103 Z2023 103),Z5535,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2781 u126 126),Z6396,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u113 Z2934 113),Z6614,(R u1 Z100 1)⟩,⟨(R Z720 u80 80),Z3994,Z7642,(R Z720 u80 80)⟩,⟨Z1442,Z5003,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z5752 u62 62) u126 126),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨Z277,Z3258,Z6824,Z277⟩,⟨(R u84 Z967 84),Z4314,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1580 93),Z5141,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),Z6048,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u16 Z371 16),Z3471,Z7127,(R u16 Z371 16)⟩,⟨Z1146,Z4750,Z1146,Z1146⟩,⟨Z1854,Z5303,Z1854,Z1854⟩,⟨(R u49 Z2589 49),Z6215,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z519,Z3691,Z7371,Z519⟩,⟨Z1254,Z4871,Z1254,Z1254⟩,⟨Z2050,Z5583,Z2050,Z2050⟩,⟨(R u103 Z2816 103),Z6438,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨Z141,(R Z3023 u60 60),Z6674,Z141⟩,⟨(R u16 Z781 16),Z4047,Z7706,(R u16 Z781 16)⟩,⟨(R u124 Z1458 124),Z5038,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2290 108),(R (R Z5855 u62 62) u126 126),(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z296,(R u124 Z3308 124),Z6871,Z296⟩,⟨(R u84 Z1023 84),(R (R Z4415 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u16 Z1626 16),Z5173,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u108 Z2472 108),Z6084,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z403 u80 80),Z3531,Z7202,(R Z403 u80 80)⟩,⟨Z1181,Z4773,Z1181,Z1181⟩,⟨Z1924,Z5439,Z1924,Z1924⟩,⟨(R (R Z2650 u20 20) u60 60),Z6262,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z548,Z3761,Z7506,Z548⟩,⟨Z1323,Z4912,Z1323,Z1323⟩,⟨Z2071,Z5618,Z2071,Z2071⟩,⟨Z2844,Z6474,Z2844,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2867,Z6516,(R u65 Z26 65)⟩,⟨(R u16 Z576 16),Z3829,Z7542,(R u16 Z576 16)⟩,⟨Z1370,Z4953,Z1370,Z1370⟩,⟨(R u108 (R u98 Z2173 98) 108),(R (R Z5678 u62 62) u126 126),(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩⟩,⟨⟨(R u84 Z187 84),(R u124 Z3085 124),Z6719,(R u84 Z187 84)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4122,Z7808,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),Z5095,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z5980,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3357,Z6981,(R u103 Z335 103)⟩,⟨(R u29 Z1044 29),(R (R Z4614 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5242,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2515 113),Z6136,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z478,Z3586,Z7267,Z478⟩,⟨Z1216,Z4816,Z1216,Z1216⟩,⟨(R u103 Z2006 103),(R (R Z5508 u62 62) u126 126),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2755 u62 62),Z6368,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2884,Z6586,(R u65 Z66 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z3881,Z7597,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z4980,Z1412,Z1412⟩,⟨(R u108 Z2218 108),Z5724,(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨Z257,(R u109 (R u93 Z3147 93) 109),Z6771,Z257⟩,⟨Z926,Z4198,Z926,Z926⟩,⟨(R Z1552 u126 126),Z5118,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2360 109),Z6016,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z359,Z3428,Z7092,Z359⟩,⟨Z1124,Z4734,Z1124,Z1124⟩,⟨Z1825,(R (R Z5275 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6182,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z502,Z3645,Z7323,Z502⟩,⟨Z1237,Z4852,Z1237,Z1237⟩,⟨(R u103 Z2027 103),(R (R Z5540 u62 62) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2785 u126 126),Z6404,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2968 u60 60) u62 62),Z6622,(R u1 Z104 1)⟩,⟨(R u16 Z729 16),Z4007,Z7665,(R u16 Z729 16)⟩,⟨(R u124 Z1446 124),Z5008,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2275 108),(R (R Z5781 u62 62) u126 126),(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z284,Z3263,Z6831,Z284⟩,⟨(R u84 Z971 84),Z4326,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1590 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z6056,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z382,Z3491,Z7150,Z382⟩,⟨Z1154,Z4755,Z1154,Z1154⟩,⟨(R u108 (R u98 Z1858 98) 108),(R (R Z5312 u62 62) u126 126),(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,⟨(R u113 Z2603 113),Z6222,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z533,Z3710,Z7390,Z533⟩,⟨(R u93 Z1287 93),(R (R Z4892 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2055 u39 39),Z5593,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2822,Z6448,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u124 Z3029 124),Z6680,(R Z165 u20 20)⟩,⟨(R u16 Z785 16),Z4062,Z7711,(R u16 Z785 16)⟩,⟨(R u29 Z1475 29),(R (R Z5045 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),(R (R Z5864 u62 62) u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z300,Z3317,Z6876,Z300⟩,⟨(R u84 Z1027 84),(R (R Z4462 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1653 u80 80),Z5179,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2491 49),Z6092,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3538,Z7207,(R u1 Z408 1)⟩,⟨Z1192,Z4778,Z1192,Z1192⟩,⟨(R Z1947 u34 34),Z5448,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6274,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z555,Z3765,Z7510,Z555⟩,⟨Z1342,Z4917,Z1342,Z1342⟩,⟨Z2083,(R (R Z5645 u62 62) u126 126),Z2083,Z2083⟩,⟨Z2848,Z6480,Z2848,Z2848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42234 ok42234)
