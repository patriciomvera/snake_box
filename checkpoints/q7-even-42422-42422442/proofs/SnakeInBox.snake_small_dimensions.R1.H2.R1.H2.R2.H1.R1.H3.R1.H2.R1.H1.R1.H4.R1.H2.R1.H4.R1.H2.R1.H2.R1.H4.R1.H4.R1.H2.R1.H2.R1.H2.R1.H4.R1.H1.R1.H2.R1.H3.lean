import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s35041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577667257) (lf 7969822198936891752496) (lf 57349)) (node (lf 237595) (lf 1080959575597105187) (lf 237595) (lf 237595)) (node (lf 864792845495992472) (lf 7084333445201925619756) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061571222) (lf 6493884492663606050824) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1122313) (lf 3375389) (lf 1122313) (lf 1122313)) (node (lf 3825524745) (lf 7526956208386795044880) (lf 3825524745) (lf 3825524745)) (node (lf 141300197695665) (lf 112162266251316) (lf 141300197695665) (lf 141300197695665)) (node (lf 12987084341976450695248) (lf 129751768203276) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 10671497359) (lf 3211601) (lf 10671497359) (lf 10671497359)) (node (lf 105015240155279) (lf 7084324427007554584600) (lf 105015240155279) (lf 105015240155279)) (node (lf 57730333745161) (lf 85221278908424) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 8560027923010472411158) (lf 16577847527) (lf 16577847527))) (node (node (lf 12147957909) (lf 1008913528579162128) (lf 12147957909) (lf 12147957909)) (node (lf 31339638464533) (lf 7527082315773431414812) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065159822) (lf 747687708499165220) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 70926084202545) (lf 135254426697816) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 1335435) (lf 1933500) (lf 9445669822222513602628) (lf 1335435)) (node (lf 846763051944411276) (lf 918834390481076278) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564843) (lf 8855301941074556616748) (lf 1564843) (lf 1564843)) (node (lf 15101272279) (lf 140746616209416) (lf 15101272279) (lf 15101272279))) (node (node (lf 900803498022609028) (lf 3326247) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3154485291) (lf 7084324422609508073488) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 8560081960708442816524) (lf 876647) (lf 876647))) (node (node (lf 44533509398543) (lf 3473761) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622125) (lf 7084369463003828371480) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107668971721) (lf 972862741059141644) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 127554355527716) (lf 1925227) (lf 1925227))) (node (node (lf 100615582834835) (lf 10939990040) (lf 100615582834835) (lf 100615582834835)) (node (lf 828761849185206420) (lf 8855355975473992138780) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12396716465226405969936) (lf 891803996086911014) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192107185) (lf 747687705881919524) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 9463472261) (lf 3260675) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 963880277192015939) (lf 1351843) (lf 1351843)) (node (lf 1581245) (lf 8264961095818015064110) (lf 1581245) (lf 1581245)) (node (lf 778315) (lf 7674638242969750470664) (lf 778315) (lf 778315))) (node (node (lf 112709673787531) (lf 3424567) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421184014633310388236) (lf 8265006115321614434320) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027736550504451858498) (lf 7896125307828606435400) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 7231862345302922264590) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559497) (lf 3285391) (lf 114910844559497) (lf 114910844559497)) (node (lf 7583834161) (lf 8855355973274968883224) (lf 7583834161) (lf 7583834161)) (node (lf 59928820162629) (lf 891797948303196180) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177957) (lf 114361021104176) (lf 16175177957) (lf 16175177957))) (node (node (lf 7896026202252887867526) (lf 10940022812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 94568603549726) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353737) (lf 891813891691561016) (lf 132506252353737) (lf 132506252353737)) (node (lf 8892402629997261095088) (lf 7969885242734605287460) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2617368583) (lf 3293453) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 14362632278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 123156980039726) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 9445804897225986129928) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046286980976582794) (lf 3227973) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707655931444491223180) (lf 6641530511643681980440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 131956428636256) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 6493992585651732906004) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 8855301943827497320592) (lf 6420241642551826022428) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 936861435992506508) (lf 11006861348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192090799) (lf 118760409858116) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10330573028832560988180) (lf 13087522846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558553) (lf 8265006123018195828766) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 1071965573368102982) (lf 1761367) (lf 1761367)) (node (lf 1684411689229664310) (lf 792724801667334182) (lf 1684411689229664310) (lf 1684411689229664310))))) (node (node (node (node (lf 286739) (lf 15638143161) (lf 9445615768031868780592) (lf 286739)) (node (lf 1269907) (lf 11677491246) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 95669054717996) (lf 1007677) (lf 1007677)) (node (lf 1777753) (lf 6493920521460625080328) (lf 1777753) (lf 1777753))) (node (node (lf 4899151881) (lf 3490077) (lf 4899151881) (lf 4899151881)) (node (lf 3288637449) (lf 5829873768000938803216) (lf 3288637449) (lf 3288637449)) (node (lf 1153027620231151792) (lf 123157382692916) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490649) (lf 6125057699778824273932) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11745222795) (lf 3539287) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971431) (lf 8855211858086892765208) (lf 131403384971431) (lf 131403384971431)) (node (lf 110514274869385) (lf 698139315498287116) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 6789194535126662774806) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147925125) (lf 10939924496) (lf 12147925125) (lf 12147925125)) (node (lf 93089501971846011145191444) (lf 7084369465202851627036) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395977) (lf 828752501791981604) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 135255768875116) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 7158066364012550996100) (lf 2105585) (lf 9445795924111591833670) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 12215148598) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 109962706092076) (lf 1400987) (lf 1400987)) (node (lf 1843417) (lf 7969732104954111623176) (lf 1843417) (lf 1843417))) (node (node (lf 9597722763) (lf 3391789) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 94567664025616) (lf 11745452171) (lf 11745452171)) (node (lf 11953940559313576148996) (lf 8265042170506912530496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942147) (lf 9445624755439914237964) (lf 942147) (lf 942147))) (node (node (lf 44533509398537) (lf 3195235) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288719377) (lf 8855256894083166552088) (lf 3288719377) (lf 3288719377)) (node (lf 8560262142083443769540) (lf 10403037198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 135250937036836) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171548823) (lf 711654507528044572) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772796967) (lf 117658213859356) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 1107976778201088038) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363505) (lf 7969786163542802956324) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 7896071250339426730030) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608356753915930) (lf 9445525674049088651272) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743109) (lf 3473723) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 7896107262643771342864) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736550504384708614) (lf 8855401035659521736776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 8707601871202370748430) (lf 1876069) (lf 1876069))) (node (node (lf 936845489248256140) (lf 3195253) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318524526737) (lf 117657945423896) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827939109294114947140) (lf 10067337238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177901) (lf 130853695766576) (lf 16175177901) (lf 16175177901))) (node (node (lf 13745439023113) (lf 783715955963707422) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 8855220868584682405918) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990867) (lf 1071957876786708536) (lf 1990867) (lf 1990867)) (node (lf 7986913395) (lf 8560262117887677497380) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 4765048839) (lf 4765048839)) (node (lf 819750800901554310) (lf 15033172035) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 864796144030826654) (lf 8264961099116549947444) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843423) (lf 6051198665889813790732) (lf 1843423) (lf 1843423))) (node (node (lf 25840603766799) (lf 3162439) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 7895909108658213191704) (lf 1433647) (lf 1433647)) (node (lf 44535120453641) (lf 698140414741495816) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 6494001592850987663380) (lf 1892455) (lf 1892455))) (node (node (lf 10182836929063844724740) (lf 734172510832263184) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 7379472334386467536924) (lf 3691421747) (lf 3691421747)) (node (lf 14027415695) (lf 12349300792) (lf 14027415695) (lf 14027415695)) (node (lf 16040943791) (lf 140750642741316) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715094462613) (lf 864785690750451747) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 7896107270340352737310) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254295) (lf 1153035864219058256) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798700558169410289718) (lf 8560118003799113007142) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1204357) (lf 135255501242552) (lf 972874284320620592) (lf 1204357)) (node (lf 10478164980977407000588) (lf 864790095440904244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1007679) (lf 98967589650476) (lf 1007679) (lf 1007679)) (node (lf 53332287234073) (lf 96766150443016) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 84122371432581) (lf 3440927) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046733833) (lf 8264843985735028801552) (lf 7046733833) (lf 7046733833)) (node (lf 565315) (lf 8855301946572114755638) (lf 565315) (lf 565315)) (node (lf 123709958062288) (lf 7969732107153134878732) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 11745353871) (lf 3342681) (lf 11745353871) (lf 11745353871)) (node (lf 7010555477762724118670) (lf 7895990173451506008088) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119310502125705) (lf 9396248588) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584161865) (lf 8560226081394077073430) (lf 7584161865) (lf 7584161865))) (node (node (lf 47830433718291) (lf 810737553325326360) (lf 47830433718291) (lf 47830433718291)) (node (lf 99517816152213) (lf 100066027552796) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 1044925283906158628) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129454063665) (lf 16509747316) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2483101701) (lf 17248952513) (lf 9445705857616602398800) (lf 2483101701)) (node (lf 855771350710796430) (lf 918839888039215168) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 112161729380396) (lf 4362575917) (lf 4362575917)) (node (lf 15101272265) (lf 6494001586253917896712) (lf 15101272265) (lf 15101272265))) (node (node (lf 24740957921293) (lf 3522861) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131685) (lf 95667175669776) (lf 26941055131685) (lf 26941055131685)) (node (lf 15369576645) (lf 8855355995265201438784) (lf 15369576645) (lf 15369576645)) (node (lf 1990885) (lf 96766553096206) (lf 1990885) (lf 1990885))) (node (node (lf 10035389090457605734408) (lf 3260777) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 62125695688721) (lf 7896071238244798824472) (lf 62125695688721) (lf 62125695688721)) (node (lf 8560262142083443753096) (lf 1044920335231418382) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016382146554406048989228) (lf 114360350015526) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100615985488019) (lf 819740898585133084) (lf 100615985488019) (lf 100615985488019)) (node (lf 93694038668630720082395158) (lf 6420241643651337650206) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 891809493645049904) (lf 14027399313) (lf 14027399313)) (node (lf 132507057856689) (lf 8560118002699601379364) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 1080976071694614604) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 7527172397661583638574) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 8560117987306438590472) (lf 1728715) (lf 1728715))) (node (node (lf 112711552868493) (lf 3408193) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 8265060158517142978576) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 8265105227498765598796) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 7674674275065304383502) (lf 7047258149) (lf 7047258149))) (node (node (lf 1543675923) (lf 3211639) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849681) (lf 6420178592157042720796) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344827939107644646129676) (lf 882790749182656534) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 114361557975096) (lf 15906480301) (lf 15906480301))) (node (node (lf 48929945346057) (lf 900806791724818462) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 8264952079822667284510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564352149) (lf 1044942876092203076) (lf 14564352149) (lf 14564352149)) (node (lf 204517015437412) (lf 9076843009546522525732) (lf 204517015437412) (lf 204517015437412)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 16107724912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96718788228421268288241712) (lf 8265006135112823734324) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1826975) (lf 91268860657676) (lf 1826975) (lf 1826975))) (node (node (lf 9961448981879765196806) (lf 3293511) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 61026049777679) (lf 7084261376612771282968) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852101) (lf 792718755695558664) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 101165136543766) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339626131) (lf 819744752043212816) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 8855211860285916020764) (lf 12282388627) (lf 12282388627)) (node (lf 16040730767) (lf 14496784472) (lf 16040730767) (lf 16040730767)) (node (lf 62129856946281) (lf 135253218738246) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094446217) (lf 1008900885470511148) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 8265060166213724373022) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 1153040262265569368) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 9445624769733565399078) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204359) (lf 2097388) (lf 8560172056890246201400) (lf 1204359)) (node (lf 103914386137229) (lf 12080930868) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548467) (lf 7379562415175108132908) (lf 1548467) (lf 1548467)) (node (lf 1549291054346862616) (lf 114358336749576) (lf 1549291054346862616) (lf 1549291054346862616))) (node (node (lf 7379382255801213173892) (lf 3260709) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7046897673) (lf 7526983229984559317008) (lf 7046897673) (lf 7046897673)) (node (lf 1614019) (lf 8265060179407863906358) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 6494001588452941152268) (lf 843877) (lf 843877))) (node (node (lf 26939175854093) (lf 3318163) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715618958) (lf 7527082313574408159256) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912455598217) (lf 828747552983023628) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145189) (lf 107763145932836) (lf 16175145189) (lf 16175145189))) (node (node (lf 47832447049751) (lf 1008895936929988632) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996881045) (lf 7527172387765978988572) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843385361) (lf 1153011674963247140) (lf 62127843385361) (lf 62127843385361)) (node (lf 111225898279994892218925104) (lf 6789149506826970382372) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 12886237248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 123156845821996) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 8560036922513145774088) (lf 761939) (lf 761939))) (node (node (lf 42334217805837) (lf 3391797) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416781) (lf 7896026197850478526480) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758931077) (lf 117660629778496) (lf 13758931077) (lf 13758931077)) (node (lf 1990887) (lf 140747018862606) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559503) (lf 3260781) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416605713) (lf 7896107267041817853976) (lf 35737416605713) (lf 35737416605713)) (node (lf 13758980235) (lf 747682760227078164) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 140748629475366) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782210711) (lf 963859940924637212) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 7527046288075924013086) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178579145) (lf 96767426068528) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 8707745998485074772004) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1543577607) (lf 3326217) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682161262724) (lf 13691543628) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228309023) (lf 8265105211006091182126) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 8560262102494514708488) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552966797) (lf 3522881) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884133) (lf 123154966773776) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486466154191170060422) (lf 131955086458956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 101165002326036) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3342711) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 7895918118056491204636) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912724033677) (lf 1071941933532561430) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648379043718709294) (lf 135252279214136) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 48932092846101) (lf 1080953531370700830) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558581) (lf 8264961087021922041886) (lf 35737953558581) (lf 35737953558581)) (node (lf 118761350267028) (lf 1153029265337311300) (lf 118761350267028) (lf 118761350267028)) (node (lf 1675403390463279156) (lf 7305703377987562766374) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 11208417415) (lf 3277079) (lf 11208417415) (lf 11208417415)) (node (lf 7046750245) (lf 6420151563962208682000) (lf 7046750245) (lf 7046750245)) (node (lf 11806492703664571351088) (lf 7896107282434980642868) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 70925010280529) (lf 108861046964236) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 87420906365063) (lf 3457357) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524510375) (lf 8855148807692109463576) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933166948361) (lf 936833943771676680) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 140747555733526) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 918823943845543952) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638579237) (lf 8264925057125391384604) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040845455) (lf 1269876) (lf 16040845455) (lf 16040845455)) (node (lf 70926084202601) (lf 129756331606096) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 972878684850667668) (lf 13087637548) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703129) (lf 8855401012569777553438) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116164759) (lf 1108016360619688046) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249001689) (lf 9445777892120896274470) (lf 17249001689) (lf 17249001689)))))) (node (node (node (node (node (lf 90117) (lf 17248887001) (lf 8560118009296671146032) (lf 90117)) (node (lf 253979) (lf 1080959579020197934) (lf 253979) (lf 253979)) (node (lf 516157) (lf 7895990184446622285868) (lf 516157) (lf 516157)) (node (lf 9076770979996205891734) (lf 9445363544462503018504) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1677860873) (lf 3391773) (lf 1677860873) (lf 1677860873)) (node (lf 7046897703) (lf 7895891089861657165840) (lf 7046897703) (lf 7046897703)) (node (lf 869299194305118384) (lf 8265105214304626065460) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12987084341976450662480) (lf 130851279847436) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 11745239183) (lf 3244369) (lf 11745239183) (lf 11745239183)) (node (lf 131404458762415) (lf 7379472332187444281368) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135754491495030974873608) (lf 1107970729612066824) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040911047) (lf 8781388851895389683734) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 1080953530431176720) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864357) (lf 8264952078723155656732) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065127054) (lf 747687706351681572) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856716849) (lf 140751984918616) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1597579) (lf 2105473) (lf 9445705851019532632132) (lf 1597579)) (node (lf 1302559) (lf 918834384642531382) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 105564659515436) (lf 1564827) (lf 1564827)) (node (lf 14564384969) (lf 6125057697579801018376) (lf 14564384969) (lf 14564384969))) (node (node (lf 1138699) (lf 3424553) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 7527046280379342618640) (lf 11745468587) (lf 11745468587)) (node (lf 11953940561512800755778) (lf 131953610063926) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 942183) (lf 8707655913298387664908) (lf 942183) (lf 942183))) (node (node (lf 26939175837705) (lf 3490145) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189365777) (lf 7379517368183718068248) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311039013001) (lf 1044920335097200652) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 129753378816036) (lf 7449976939) (lf 7449976939))) (node (node (lf 118207768879251) (lf 10201096216) (lf 118207768879251) (lf 118207768879251)) (node (lf 846776247694688404) (lf 112160655638556) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12396716473473078722576) (lf 936839992360697894) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363561) (lf 9445480653445977653284) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 1008916278633300040) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 100067235512366) (lf 12685058221) (lf 12685058221)) (node (lf 1007711) (lf 7969786148149640167432) (lf 1007711) (lf 1007711))) (node (node (lf 95118293049483) (lf 3359035) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 8855301925681393827856) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027664485213765386246) (lf 8855355999663247949896) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 7305649321597894688782) (lf 1925283) (lf 1925283))) (node (node (lf 792713258540826760) (lf 3457393) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7583703057) (lf 112160387203096) (lf 7583703057) (lf 7583703057)) (node (lf 44535388872717) (lf 1044920335634071572) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 118759067680816) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7896026205551489900678) (lf 10469531676) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968418983) (lf 7084333437505344225310) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178546321) (lf 936849887965347896) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464107209818288) (lf 8560181053094384680996) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 4764852231) (lf 3162383) (lf 4764852231) (lf 4764852231)) (node (lf 100617059360903) (lf 14362001475) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 131953073193006) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 1152996279988420616) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046286980775231620) (lf 3260741) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486540) (lf 6715317487938654404632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 698134917183275016) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 7231862348601457147924) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475564880016) (lf 6641602571436743295004) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1062963875027697804) (lf 11141341222) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175194343) (lf 127556503011396) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330573028832560988168) (lf 783720904101576748) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655833) (lf 8855301933377975222302) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 972891879123910736) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684411689229533238) (lf 9076590809066900946982) (lf 1684411689229533238) (lf 1684411689229533238))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140753999036632) (lf 9445624775231123537968) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 13087653934) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 7084360466799689891884) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 6493929528659879837704) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760533807327459983364) (lf 3522845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046832165) (lf 6346382602065745772560) (lf 7046832165) (lf 7046832165)) (node (lf 1153027620231119024) (lf 131953475846196) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345490641) (lf 6493992581253686394892) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 96217938911367) (lf 3211609) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105872015) (lf 94568200896536) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107132035271) (lf 698140415009931276) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 7969786155846221561878) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 9664225296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 7527091322972686172188) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418185) (lf 882795697320525860) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084186193) (lf 140753327095916) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 1089541) (lf 2105569) (lf 9445804931310846591046) (lf 1089541)) (node (lf 10551960982613777399822) (lf 12214362166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855787295240175770) (lf 7896125292435443646508) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1777865) (lf 8560027915313891016712) (lf 1777865) (lf 1777865))) (node (node (lf 7453250302387237781643) (lf 3440941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 7084333429808762830864) (lf 15772016811) (lf 15772016811)) (node (lf 11953940561512599404548) (lf 8855337980866691924032) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 106994141370981130044981282) (lf 6051207674188580175886) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035244958226898321416) (lf 3178857) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7583703087) (lf 100065759117336) (lf 7583703087) (lf 7583703087)) (node (lf 7969930299079227113608) (lf 738675560569667598) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1071986469458493610) (lf 140748495257636) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615582834823) (lf 774708756574732316) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772698647) (lf 8855446047466539712540) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432081) (lf 1153012774474874918) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 8560081973902582349860) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 3557138469) (lf 13422362691) (lf 3557138469) (lf 3557138469)) (node (lf 1548461) (lf 8265006131814288850990) (lf 1548461) (lf 1548461)) (node (lf 1827027) (lf 7231952413996934955016) (lf 1827027) (lf 1827027))) (node (node (lf 112709673787525) (lf 3506491) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577771) (lf 8855337954478412857360) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430052551) (lf 117661166649416) (lf 14430052551) (lf 14430052551)) (node (lf 7315726437) (lf 9076536752677232869390) (lf 7315726437) (lf 7315726437))) (node (node (lf 936845489248256136) (lf 3228021) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 132503030849709) (lf 123155503644696) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344237589254090412032012) (lf 738675561106538518) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 11812110384) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31337759301653) (lf 810734798842003486) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 95668115193886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 891820488761327684) (lf 1728659) (lf 1728659)) (node (lf 16577880275) (lf 9076770951952484466724) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 9597689991) (lf 3440913) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652258) (lf 15033983072) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 82472767504396) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603750411) (lf 3211591) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941189316623) (lf 8264843990133075312664) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745223) (lf 10402988040) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 7969786154746709934100) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321931657363) (lf 711647910458277904) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282405043) (lf 7527046286976412385308) (lf 12282405043) (lf 12282405043)) (node (lf 16040730823) (lf 13154607172) (lf 16040730823) (lf 16040730823)) (node (lf 16040911023) (lf 114362497499206) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094462601) (lf 864785697394393132) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543129) (lf 8855337962174994251806) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 1044953871208480856) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 828753598686363686) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1335429) (lf 1153056760108089528) (lf 9445705840024416354352) (lf 1335429)) (node (lf 10478164998020038606868) (lf 918833285130903604) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 417835) (lf 8264961094718503436332) (lf 417835) (lf 417835)) (node (lf 1549291054346977352) (lf 101164197019656) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 110511187370117) (lf 3473695) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825606665) (lf 85771570872336) (lf 3825606665) (lf 3825606665)) (node (lf 581699) (lf 105565330604086) (lf 581699) (lf 581699)) (node (lf 140752589668568) (lf 8560027917512914272268) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 8855220865286147522584) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595147913) (lf 738675560435449868) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 91270471270436) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 30238650343447) (lf 819744752580083736) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447589) (lf 7527136358968959959068) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418129) (lf 1071946881670430756) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926083956785) (lf 17180917876) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 4630585349) (lf 17248821441) (lf 4630585349) (lf 4630585349)) (node (lf 999886538786652302) (lf 1008911880586788928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575901) (lf 8855401020266358947884) (lf 4362575901) (lf 4362575901)) (node (lf 15101272217) (lf 6789149491433807593480) (lf 15101272217) (lf 15101272217))) (node (node (lf 42333143965709) (lf 3359023) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 7379508356586416799760) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495621) (lf 112163071557696) (lf 13490495621) (lf 13490495621)) (node (lf 1876163) (lf 114358739402766) (lf 1876163) (lf 1876163))) (node (node (lf 79724190736521) (lf 3309929) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477613) (lf 8265006119719660945432) (lf 4362477613) (lf 4362477613)) (node (lf 1663051) (lf 1071941932995690510) (lf 1663051) (lf 1663051)) (node (lf 13429734148749316948012) (lf 127554489745446) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 118208171532435) (lf 864780749122306076) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 6641602572536254922782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16175079633) (lf 972874286937866288) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347121) (lf 7305793448880598712356) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 13221798021) (lf 13221798021)) (node (lf 810742502000967812) (lf 1080976068271767619) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592303) (lf 7896107279136445759534) (lf 4362592303) (lf 4362592303)) (node (lf 1728667) (lf 9445615746041636225032) (lf 1728667) (lf 1728667))) (node (node (lf 95118293049477) (lf 3440961) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 8855355968876922372112) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503909063) (lf 8855401037858544992332) (lf 15503909063) (lf 15503909063)) (node (lf 7852630117) (lf 6493929535256949604372) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 6641539521041959993372) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114897932) (lf 891797948437413910) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 118759604551736) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 48932092846103) (lf 900806791725080606) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 8855247890182446678046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14161584277) (lf 1071964473856475204) (lf 14161584277) (lf 14161584277)) (node (lf 1675403390463279156) (lf 9445777891021384646692) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 10134610055) (lf 3227925) (lf 10134610055) (lf 10134610055)) (node (lf 3288653861) (lf 5756068777307456864272) (lf 3288653861) (lf 3288653861)) (node (lf 11806492703664705601592) (lf 8855301945472603127860) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843297) (lf 96766418878476) (lf 1843297) (lf 1843297))) (node (node (lf 87420906365067) (lf 3342663) (lf 87420906365067) (lf 87420906365067)) (node (lf 91276186993368266130636814) (lf 7379409281792660979736) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874309) (lf 828747552714588168) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 108861718052886) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537312403) (lf 819734301515366416) (lf 10537312403) (lf 10537312403)) (node (lf 16308953267) (lf 94568469331996) (lf 16308953267) (lf 16308953267)) (node (lf 13624729743) (lf 15570526312) (lf 13624729743) (lf 13624729743)) (node (lf 70926084202605) (lf 140750776959046) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 119307280490633) (lf 1080958479508570156) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 8855355976573503766558) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441649815) (lf 1153040260453589080) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 9445669805729839185958) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335431) (lf 17181802684) (lf 8560181064089500958776) (lf 1335431)) (node (lf 86321998758028) (lf 12080144436) (lf 86321998758028) (lf 86321998758028)) (node (lf 1548459) (lf 7527136367765052981292) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 118756383326216) (lf 14564384969) (lf 14564384969))) (node (node (lf 900799099506311300) (lf 3309861) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10920940896786848202788) (lf 86871082516496) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1630403) (lf 112162400469046) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 6789149493632830849036) (lf 876645) (lf 876645))) (node (node (lf 44531361898509) (lf 3375457) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 7896017195049270280216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906181) (lf 882790748511567884) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 108862657576996) (lf 15638241481) (lf 15638241481))) (node (node (lf 84023517546404981246148614) (lf 1008913529116033048) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 109961632350236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192721) (lf 792724804284579878) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 7231871364596804927524) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 12885450816) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 131952938975276) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 747672312719130632) (lf 761931) (lf 761931))) (node (node (lf 81000834017446539126980612) (lf 3424565) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 100065222246416) (lf 59926403915789) (lf 59926403915789)) (node (lf 15369543813) (lf 8855446067257749012544) (lf 15369543813) (lf 15369543813)) (node (lf 1892547) (lf 6125057700878335901710) (lf 1892547) (lf 1892547))) (node (node (lf 97316510998665) (lf 3309933) (lf 97316510998665) (lf 97316510998665)) (node (lf 62126769446957) (lf 8265042148516679974936) (lf 62126769446957) (lf 62126769446957)) (node (lf 1925323) (lf 792718756500865044) (lf 1925323) (lf 1925323)) (node (lf 132507057873069) (lf 101166881374256) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6715326495144419672198) (lf 1008895937198424092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 7895981169550786134046) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912724066449) (lf 1107982275759226928) (lf 114912724066449) (lf 114912724066449)) (node (lf 132506789224625) (lf 8781532974780047196196) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2617319431) (lf 3178765) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 13690830915) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 8855401021365870575662) (lf 4228243487) (lf 4228243487)) (node (lf 6510321693) (lf 9445705818034183798792) (lf 6510321693) (lf 6510321693))) (node (node (lf 6346382602072256233604) (lf 3547567) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 131951059927056) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 8855446079352376918102) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 118757188632596) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 8264852999531353325596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306155323533) (lf 1107970730551590934) (lf 130306155323533) (lf 130306155323533)) (node (lf 1648379043718676526) (lf 140749837434936) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 48932092846089) (lf 1080950779504255006) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655861) (lf 100066161770526) (lf 3825655861) (lf 3825655861)) (node (lf 14497235092) (lf 936857584546742342) (lf 14497235092) (lf 14497235092)) (node (lf 204517015322676) (lf 7674638259462424887334) (lf 204517015322676) (lf 204517015322676)))) (node (node (node (lf 13355901063) (lf 3326231) (lf 13355901063) (lf 13355901063)) (node (lf 3825606695) (lf 6641512492847125954576) (lf 3825606695) (lf 3825606695)) (node (lf 106115691389105) (lf 109963242962996) (lf 106115691389105) (lf 106115691389105)) (node (lf 106390194929471084095537232) (lf 114358605185036) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 96216999387271) (lf 3490125) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015240155303) (lf 86871619387416) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259970569) (lf 972862740790706184) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 7231862349700968775702) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537345173) (lf 918813493921603600) (lf 10537345173) (lf 10537345173)) (node (lf 31339638579221) (lf 8855220867485170778140) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978771065159878) (lf 1007732) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129856913489) (lf 135253889826896) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7969822186296669536392) (lf 810743601377476654) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526453) (lf 117658348077086) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 1153056754939986038) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001657) (lf 7231952435987167510576) (lf 17249001657) (lf 17249001657)))))) (node (node (node (node (node (lf 90119) (lf 17248886969) (lf 828759096244502576) (lf 90119)) (node (lf 1286299) (lf 11677319203) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 8264925065921484406828) (lf 499763) (lf 499763)) (node (lf 9076798002144061472918) (lf 78074452492296) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 40133852274697) (lf 3440925) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046750217) (lf 8855121781696298680336) (lf 7046750217) (lf 7046750217)) (node (lf 9445602264933595545776) (lf 8855401024664405458996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12987084341976316444752) (lf 135249326424076) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 96217938911371) (lf 3359063) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 7895981166252251250712) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614661) (lf 1153006725885853704) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 9076536757075279380502) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537312389) (lf 1080943082922860560) (lf 10537312389) (lf 10537312389)) (node (lf 64325255864341) (lf 8855247889082935050268) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978770662473870) (lf 792723704772952100) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 70926084186217) (lf 135255500439656) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 1335443) (lf 70926084087873) (lf 9445669823322025230406) (lf 1335443)) (node (lf 10551816850382935736334) (lf 1008906383028650038) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466539) (lf 7527172396562072010796) (lf 1466539) (lf 1466539)) (node (lf 119311441666201) (lf 6493992579054663139336) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 1006739467) (lf 3457321) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 7895981161854204739600) (lf 11611234443) (lf 11611234443)) (node (lf 11953832472922519257092) (lf 7527172407557188288576) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843843) (lf 9445525676248111906828) (lf 843843) (lf 843843))) (node (node (lf 44531361882121) (lf 3514795) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695688749) (lf 7896026202248525037592) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107132035209) (lf 1071941932861472780) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 130852890460196) (lf 16040960235) (lf 16040960235))) (node (node (lf 87421443301511) (lf 13087473688) (lf 87421443301511) (lf 87421443301511)) (node (lf 846777897163456660) (lf 8265105201110486532124) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027432137) (lf 972868789379727398) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074449) (lf 6789194542823244169252) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 1008916280780783688) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 7379562416274619760686) (lf 12685058205) (lf 12685058205)) (node (lf 778267) (lf 8560081958509419560968) (lf 778267) (lf 778267))) (node (node (lf 112710479093899) (lf 3391803) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238057828838834188) (lf 105562780467216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12027736542807803314182) (lf 112163608428616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990819) (lf 7969732108252646506510) (lf 1990819) (lf 1990819))) (node (node (lf 936828446616682632) (lf 3482023) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 62126769446929) (lf 8265105198911463276568) (lf 62126769446929) (lf 62126769446929)) (node (lf 59928820162573) (lf 1071941933398343700) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 127555160834096) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026205551422750854) (lf 13087506460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 7527055295275178770462) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855446076609772716176) (lf 972878684984377400) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464106941382832) (lf 9076689887159191650340) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 2617434119) (lf 3211535) (lf 2617434119) (lf 2617434119)) (node (lf 127005875364007) (lf 14362894422) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 7084369478396991160372) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 78074720927756) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582788) (lf 3293509) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709974640019669132) (lf 7084252369413516525592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852103) (lf 698136016694919176) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 7969732111551181389844) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004465157) (lf 3178881) (lf 29139004465157) (lf 29139004465157)) (node (lf 1080969475564863632) (lf 6715389547731715719196) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14027415751) (lf 11812429872) (lf 14027415751) (lf 14027415751)) (node (lf 132507192058031) (lf 129755526299716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330573028832560971784) (lf 810742494416699427) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543157) (lf 105563719991326) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254343) (lf 1044949473161969744) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 9445525690541763067942) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1106053) (lf 140753999036600) (lf 9445669811227397324848) (lf 1106053)) (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 8264952087519248678956) (lf 516139) (lf 516139)) (node (lf 53332287348761) (lf 90169080578056) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 84122371432583) (lf 3359007) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825508361) (lf 6715317483540607893520) (lf 3825508361) (lf 3825508361)) (node (lf 1153027620096901296) (lf 7379562420672666271798) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345441489) (lf 6789140486433576091660) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10671480967) (lf 3277145) (lf 10671480967) (lf 10671480967)) (node (lf 131404458746023) (lf 6641611576436974796824) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912455614601) (lf 9395462156) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 7674728322658879438870) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1237015) (lf 13087408144) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 7896026204447548293148) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535388905489) (lf 891802896575283236) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722499121) (lf 135255903092846) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 872488965) (lf 2105537) (lf 1153030364848881734) (lf 872488965)) (node (lf 105014031999119) (lf 13087719478) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 8265060173910305767468) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 738665113464373256) (lf 14564270233) (lf 14564270233))) (node (node (lf 1155085) (lf 3457325) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 7527055287578597376016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758963909) (lf 109964048269376) (lf 13758963909) (lf 13758963909)) (node (lf 1892581) (lf 90169483231246) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605750796) (lf 3211625) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416622097) (lf 7379562404179991855128) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560226109437932765320) (lf 828747553117241358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 96768163708966) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879239) (lf 783715955829489692) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508503) (lf 123155772080156) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206729) (lf 828759098861748272) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347177) (lf 792723702155706404) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 13423370312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548445) (lf 8855301942174068244526) (lf 1548445) (lf 1548445)) (node (lf 1827019) (lf 7305739390291907379208) (lf 1827019) (lf 1827019))) (node (node (lf 95118293082253) (lf 3350935) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 109960827043856) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503794375) (lf 123158724870216) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 9445471634152094990350) (lf 7852597349) (lf 7852597349))) (node (node (lf 936845489248239752) (lf 3277173) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783057) (lf 131951596797976) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827885064449117683724) (lf 747682760361295894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 135251742343216) (lf 15906676941) (lf 15906676941))) (node (node (lf 48929945346069) (lf 864780749256523806) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 7527082316872943042590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309215443) (lf 936856485035114564) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 9445705833427346587684) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 10134560903) (lf 10134560903)) (node (lf 1035923583015338118) (lf 16107462768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 70922862534705) (lf 7379562419573154644020) (lf 70922862534705) (lf 70922862534705)) (node (lf 1827031) (lf 6051207673089068548108) (lf 1827031) (lf 1827031))) (node (node (lf 9961376916589078724614) (lf 3227975) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 61026184060967) (lf 85772107743256) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166964745) (lf 738675560167014408) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 90170020102166) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516071190675) (lf 774708755769425936) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 7895981168451274506268) (lf 12148170899) (lf 12148170899)) (node (lf 14027382927) (lf 13288824902) (lf 14027382927) (lf 14027382927)) (node (lf 1080995317913796782) (lf 118760544075846) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 119307280507017) (lf 918828892922937388) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719541) (lf 109961766567966) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151174) (lf 1071975468972752984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880247) (lf 9445561719338782097446) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1597573) (lf 140753059381432) (lf 9445795912016963928112) (lf 1597573)) (node (lf 10478164998020038606860) (lf 1008905283517022260) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94905178124558540946620442) (lf 8855256905078282829868) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1549287205854838808) (lf 107761266884616) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 110511187435657) (lf 3490079) (lf 110511187435657) (lf 110511187435657)) (node (lf 7046897713) (lf 6641539514444890226704) (lf 7046897713) (lf 7046897713)) (node (lf 614467) (lf 7896107283534492270646) (lf 614467) (lf 614467)) (node (lf 140752589668560) (lf 9076536751577721241612) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 95667712540696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311039013061) (lf 747682759690207244) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175145191) (lf 96768029491236) (lf 16175145191) (lf 16175145191))) (node (node (lf 47830836387863) (lf 864780748853870616) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447573) (lf 8265006121918684200988) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192777) (lf 90168208818212) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991998988336) (lf 140753998184566) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 1409392645) (lf 17248952545) (lf 1409392645) (lf 1409392645)) (node (lf 999903581552459926) (lf 1008913531800387648) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074925) (lf 117659287601196) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 7674593206973476683784) (lf 14564270233) (lf 14564270233))) (node (node (lf 42334217707533) (lf 3506479) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 8855247882485865283600) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907571875973) (lf 8265105220901695832128) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 130851414065166) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015049) (lf 3195245) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288702993) (lf 8855301930079440338968) (lf 3288702993) (lf 3288702993)) (node (lf 1679563) (lf 10403086356) (lf 1679563) (lf 1679563)) (node (lf 13429734148748914294828) (lf 130853024677926) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 100615985488007) (lf 900827138327379996) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 7084324430306089467934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206673) (lf 1044931880975925296) (lf 15101206673) (lf 15101206673)) (node (lf 132507057660081) (lf 7969876235535350530084) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1105927) (lf 3227913) (lf 1105927) (lf 1105927)) (node (lf 1026919682631049378) (lf 1080976073842098252) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592287) (lf 7896125293534955274286) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 9445624753240890982408) (lf 1663131) (lf 1663131))) (node (node (lf 112710479093893) (lf 3473729) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 112159850332176) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430036103) (lf 117661435084876) (lf 14430036103) (lf 14430036103)) (node (lf 7315693637) (lf 90169885884436) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3277175) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 7084261378811794538524) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886871749) (lf 936833944711200790) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 127555697705016) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 918823944785068062) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 98966650126366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564237461) (lf 1107993270875504708) (lf 14564237461) (lf 14564237461)) (node (lf 204517015437364) (lf 9445795905419894161444) (lf 204517015437364) (lf 204517015437364)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 11208351879) (lf 11208351879)) (node (lf 3825524773) (lf 5829855753602429288464) (lf 3825524773) (lf 3825524773)) (node (lf 11806492703664705601584) (lf 105565196386356) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 53332690018385) (lf 101164465455116) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 96216999387275) (lf 3424585) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169894) (lf 7895918115857467949080) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535120437257) (lf 882790748243132424) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 114359276273686) (lf 7986798663) (lf 7986798663))) (node (node (lf 12147925139) (lf 864780748316999696) (lf 12147925139) (lf 12147925139)) (node (lf 8929043885775664726162) (lf 7084333436405832597532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14966907023) (lf 15838961772) (lf 14966907023) (lf 14966907023)) (node (lf 62129856946257) (lf 118761215164496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119309428007049) (lf 11544059948) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526455) (lf 112160789856286) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415255) (lf 1071984265065775208) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 8560262118987189125158) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1597575) (lf 2097340) (lf 1107986671322693688) (lf 1597575)) (node (lf 103364630364308) (lf 864791194952532022) (lf 103364630364308) (lf 103364630364308)) (node (lf 1548443) (lf 7896071249239915102252) (lf 1548443) (lf 1548443)) (node (lf 1777879) (lf 127552476479496) (lf 1777879) (lf 1777879))) (node (node (lf 900803497552822404) (lf 3211559) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920940896786848186376) (lf 6420241635954756255760) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 6789194529629104635916) (lf 942181) (lf 942181))) (node (node (lf 26939175854089) (lf 3408225) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450033) (lf 8264952076524132401176) (lf 1450033) (lf 1450033)) (node (lf 119310502109321) (lf 891797947766325260) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145161) (lf 114360215797796) (lf 16175145161) (lf 16175145161))) (node (node (lf 84023517546408279781031942) (lf 1080953530968047640) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846777897163571364) (lf 7896125283639350624284) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12396716473473078755400) (lf 828753601303609382) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363565) (lf 7969741127546529169444) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 13087801408) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 7896017207143898185774) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 9445480638052814864392) (lf 1007709) (lf 1007709))) (node (node (lf 86321394720907) (lf 3359031) (lf 86321394720907) (lf 86321394720907)) (node (lf 90671650296583557193433100) (lf 7379562399781945344016) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412634141899923931268) (lf 123158187999296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 6493992582353198022670) (lf 1892515) (lf 1892515))) (node (node (lf 114908697043081) (lf 3162479) (lf 114908697043081) (lf 114908697043081)) (node (lf 62125695672337) (lf 109961363914776) (lf 62125695672337) (lf 62125695672337)) (node (lf 1663115) (lf 828747553519894548) (lf 1663115) (lf 1663115)) (node (lf 15906726093) (lf 107763951239216) (lf 15906726093) (lf 15906726093))) (node (node (lf 7895918115861830975622) (lf 1080953531236483100) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 8264916051025648255006) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 1153018272033013808) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419117745) (lf 9076680879959936892964) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4764803079) (lf 3195149) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 13691805772) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 117659421818926) (lf 12953575607) (lf 12953575607)) (node (lf 6241755165) (lf 9445777875628221857800) (lf 6241755165) (lf 6241755165))) (node (node (lf 7526974222789667537028) (lf 3178821) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6936768500368374268044) (lf 5829873772398985314328) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453701) (lf 123159664394326) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 135249863294996) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564880044) (lf 8855148809891132719132) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130305886822541) (lf 11006148635) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318318) (lf 108864805060676) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10330428896601853558792) (lf 10940039198) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 7527136360068471586846) (lf 31339772813337) (lf 31339772813337)) (node (lf 14094467220) (lf 972886381565771846) (lf 14094467220) (lf 14094467220)) (node (lf 2023543) (lf 7969786164642314584102) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 13356032135) (lf 13356032135)) (node (lf 3288653833) (lf 7084234350616960499728) (lf 3288653833) (lf 3288653833)) (node (lf 141300197744817) (lf 8265060178308352278580) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517712) (lf 118756651761676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9731956871) (lf 3539277) (lf 9731956871) (lf 9731956871)) (node (lf 97318524477583) (lf 6641602569237720039448) (lf 97318524477583) (lf 97318524477583)) (node (lf 57730333810761) (lf 1044920334828765192) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 7305649325995941199894) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 918841536031588368) (lf 99516071190661) (lf 99516071190661)) (node (lf 29140480991253) (lf 95667980976156) (lf 29140480991253) (lf 29140480991253)) (node (lf 999913480043151502) (lf 16510050422) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856913457) (lf 140751448047696) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972878684850667656) (lf 864786796906020910) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416622745) (lf 123155906297886) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 76974940848136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577798361) (lf 7305739412282139934768) (lf 16577798361) (lf 16577798361)))))) (node (node (node (node (node (lf 155659) (lf 17248755897) (lf 9076626843361478115376) (lf 155659)) (node (lf 1302683) (lf 11678277678) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 8855220876281263800364) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 81372987424776) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 4899086345) (lf 3473693) (lf 4899086345) (lf 4899086345)) (node (lf 3825606693) (lf 83572547584016) (lf 3825606693) (lf 3825606693)) (node (lf 1153027620231151800) (lf 117659824472116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025179345) (lf 140746884644876) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10671480971) (lf 3424599) (lf 10671480971) (lf 10671480971)) (node (lf 96218744414351) (lf 8264916047727113371672) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147973) (lf 698136016963354636) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 6494001593950499291158) (lf 16577781959) (lf 16577781959))) (node (node (lf 12147990677) (lf 1080971122617221136) (lf 12147990677) (lf 12147990677)) (node (lf 64324987297813) (lf 98966515908636) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 792723702625468452) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 140753058660456) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1597587) (lf 211114890494048) (lf 9445705852119044259910) (lf 1597587)) (node (lf 10551960965571011592206) (lf 1080963977066709046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466523) (lf 7896107278036934131756) (lf 1466523) (lf 1466523)) (node (lf 14564384921) (lf 6789140484234552836104) (lf 14564384921) (lf 14564384921))) (node (node (lf 5033287691) (lf 3375405) (lf 5033287691) (lf 5033287691)) (node (lf 15772000427) (lf 8855211853688846254096) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 7896107289032050409536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843811) (lf 7674674273965792755724) (lf 843811) (lf 843811))) (node (node (lf 44533509398541) (lf 3539297) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477615) (lf 8264961083723387158552) (lf 4362477615) (lf 4362477615)) (node (lf 128107668906121) (lf 1107970729880502284) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 11006804004) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985504407) (lf 734173611149213724) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 8855401011470265925660) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 1044926383417786406) (lf 15101206733) (lf 15101206733)) (node (lf 132507192074417) (lf 7305703376888051138596) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13221568645) (lf 3326211) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 1080973869248479299) (lf 1466531) (lf 1466531)) (node (lf 1548469) (lf 7527136368864564609070) (lf 1548469) (lf 1548469)) (node (lf 1007691) (lf 792708308992917512) (lf 1007691) (lf 1007691))) (node (node (lf 86321394720901) (lf 3440955) (lf 86321394720901) (lf 86321394720901)) (node (lf 90673421238059478307602444) (lf 7527172381168909221904) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98531217821732469624815622) (lf 8265105225299742343240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 8560027918612425900046) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7674638247921714299016) (lf 3178869) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751783085) (lf 8855401009271242670104) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551661581) (lf 10403102742) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177933) (lf 129754184122416) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253401) (lf 774708756708950046) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 7895990176750040891422) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761491) (lf 1044936279022436408) (lf 1761491) (lf 1761491)) (node (lf 1990771) (lf 9445624768634053771300) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4764917767) (lf 3244303) (lf 4764917767) (lf 4764917767)) (node (lf 127005338427527) (lf 15033720928) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819226783) (lf 7527091336166825705524) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 6051171644292049518604) (lf 15101321431) (lf 15101321431))) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 7526974227183351070744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 698139315229851656) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 8560027921910960783380) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182728842672787832836) (lf 734170311808974864) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466419) (lf 7084324429206577840156) (lf 1466419) (lf 1466419)) (node (lf 16040730827) (lf 11812167728) (lf 16040730827) (lf 16040730827)) (node (lf 16175194287) (lf 135253084520516) (lf 16175194287) (lf 16175194287))) (node (node (lf 84122774184073) (lf 810742495423397932) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 7527172388865490616350) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106488855) (lf 1107999867945271376) (lf 48934106488855) (lf 48934106488855)) (node (lf 1684411688424226870) (lf 7674674288259443916838) (lf 1684411688424226870) (lf 1684411688424226870))))) (node (node (node (node (lf 1138821) (lf 140753998905528) (lf 8560262124484747264048) (lf 1138821)) (node (lf 10478020865789331144716) (lf 819754092724666420) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516123) (lf 8855247897879028072492) (lf 516123) (lf 516123)) (node (lf 48934106505241) (lf 91268592222216) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 110510650499207) (lf 3408159) (lf 110510650499207) (lf 110510650499207)) (node (lf 7046897701) (lf 7084252365015470014480) (lf 7046897701) (lf 7046897701)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909264) (lf 7231862344203410636812) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11745222791) (lf 3293529) (lf 11745222791) (lf 11745222791)) (node (lf 131403384938639) (lf 7084333434206809341976) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906183) (lf 10403020812) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 7674737329858134196246) (lf 1908841) (lf 1908841))) (node (node (lf 17044108140563) (lf 734172511369134104) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973740181) (lf 8264961085922410414108) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192781) (lf 972867689868099620) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084153425) (lf 140753461313646) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1409359877) (lf 17248952545) (lf 972891876506665040) (lf 1409359877)) (node (lf 122608365592727) (lf 900825489529700416) (lf 122608365592727) (lf 122608365592727)) (node (lf 4362575925) (lf 8855355984270085161004) (lf 4362575925) (lf 4362575925)) (node (lf 1777817) (lf 9445471630853560107016) (lf 1777817) (lf 1777817))) (node (node (lf 24740957888523) (lf 3506477) (lf 24740957888523) (lf 24740957888523)) (node (lf 1417261) (lf 8855220860888101011472) (lf 1417261) (lf 1417261)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 91268994875406) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457605750792) (lf 3228009) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 62126769446959) (lf 7527136356769936703512) (lf 62126769446959) (lf 62126769446959)) (node (lf 8560262142083443769480) (lf 972862741193359374) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722466349) (lf 101166210285606) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782161559) (lf 819744752848519196) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633159703) (lf 131951865233436) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 882802294390292528) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 9445525689442251440164) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 963882481382768716) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 105564793733166) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 7674674271766769500168) (lf 1826971) (lf 1826971))) (node (node (lf 112710479126669) (lf 3375425) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511141) (lf 7896125277042280857616) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512007) (lf 131954818023496) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 6494001589552452780046) (lf 7047258181) (lf 7047258181))) (node (node (lf 1204243) (lf 3309941) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 6346391615862070296604) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114947084) (lf 792718756635082774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 140749300564016) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301641) (lf 864777994370547742) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 7896017198347805163550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 972885282054144068) (lf 14430134419) (lf 14430134419)) (node (lf 135256239390898) (lf 8781695104366632828964) (lf 135256239390898) (lf 135256239390898)))) (node (node (node (lf 11208302727) (lf 3490065) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981061849222) (lf 16107044931) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 7527136372163099492404) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 90169349013516) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961448974183116652550) (lf 3260743) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060943) (lf 6715326495137909162008) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259986953) (lf 747682759421771784) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 96767089967126) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268876947) (lf 783715955024183312) (lf 10268876947) (lf 10268876947)) (node (lf 16308936883) (lf 8264916049926136627228) (lf 16308936883) (lf 16308936883)) (node (lf 16040845521) (lf 13959913552) (lf 16040845521) (lf 16040845521)) (node (lf 1974385) (lf 127556637229126) (lf 1974385) (lf 1974385))) (node (node (lf 119309428007063) (lf 963877534184423468) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 7896125284738862252062) (lf 101717107974297) (lf 101717107974297)) (node (lf 103366625961301253300994070) (lf 1108004265991782488) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781975) (lf 9445615762534310641702) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138823) (lf 17248919741) (lf 7305793459875714990136) (lf 1138823)) (node (lf 85837127663780156267462668) (lf 1080962874132160564) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 100067101294636) (lf 1564861) (lf 1564861)) (node (lf 12691792317210438467608) (lf 108860778528776) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 684626317392527492) (lf 3522847) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046832137) (lf 7084261372214724771856) (lf 7046832137) (lf 7046832137)) (node (lf 680003) (lf 109963377180726) (lf 680003) (lf 680003)) (node (lf 140752589619408) (lf 9445471633052583362572) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 9346855575561) (lf 3539291) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651726) (lf 7084360455804573614104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035269) (lf 792718755963994124) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 101166076067876) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832447000599) (lf 900803493190197272) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 105563585773596) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 1107975678689460260) (lf 53331750363153) (lf 53331750363153)) (node (lf 111225898279995991730552880) (lf 6494001601647080685604) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 2483134469) (lf 17248952513) (lf 2483134469) (lf 2483134469)) (node (lf 999903581552459918) (lf 1080969474624847936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074909) (lf 8855446056262632734764) (lf 4094074909) (lf 4094074909)) (node (lf 778333) (lf 7969741112153366380552) (lf 778333) (lf 778333))) (node (node (lf 24740957888517) (lf 3375413) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926672416805) (lf 98965710602256) (lf 59926672416805) (lf 59926672416805)) (node (lf 15369609413) (lf 8855401031261475225664) (lf 15369609413) (lf 15369609413)) (node (lf 1925351) (lf 135249460641806) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059465) (lf 3244397) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583703085) (lf 105563317338136) (lf 7583703085) (lf 7583703085)) (node (lf 15772262603) (lf 738675560972320788) (lf 15772262603) (lf 15772262603)) (node (lf 16175177963) (lf 135251071254566) (lf 16175177963) (lf 16175177963))) (node (node (lf 118208171532423) (lf 918823944650850332) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 7379472335485979164702) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948497) (lf 1071953478740197424) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314385) (lf 8560172045895129923620) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1006706695) (lf 3260681) (lf 1006706695) (lf 1006706695)) (node (lf 1026915284114751620) (lf 13690830883) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309039) (lf 112161863598126) (lf 4228309039) (lf 4228309039)) (node (lf 122059885199514) (lf 9445669789237164769288) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 112711552835717) (lf 3506497) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 117657408552976) (lf 103915460010125) (lf 103915460010125)) (node (lf 15503777927) (lf 123158993305676) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 96766955749396) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 3309943) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 7526983236581629083676) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306155323589) (lf 1044920335768289302) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503521126143666995246) (lf 12348981304) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48929945329673) (lf 918821190502998046) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515577) (lf 7379517371482252951582) (lf 1515577) (lf 1515577)) (node (lf 14497235140) (lf 1153029267149291588) (lf 14497235140) (lf 14497235140)) (node (lf 1675403390463279156) (lf 6789194543922755797030) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 13355835527) (lf 3162391) (lf 13355835527) (lf 13355835527)) (node (lf 2617548809) (lf 6346364587667236257808) (lf 2617548809) (lf 2617548809)) (node (lf 11806492703664705568816) (lf 7527172400960118521908) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010329681) (lf 107761535320076) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 9731956875) (lf 3391821) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 8264852997332330070040) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57730333745221) (lf 891797947497889800) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 135249997512726) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 900809545336029200) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 7527055294175667142684) (lf 1482805) (lf 1482805)) (node (lf 16040648847) (lf 15973179502) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946225) (lf 127557308317776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 972861642219094152) (lf 11543273516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416639129) (lf 8265105202209998159902) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 1108013062084804712) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001705) (lf 9445705834526858215462) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1204363) (lf 17181802684) (lf 9445624786226239815748) (lf 1204363)) (node (lf 103364630364300) (lf 864791188510081078) (lf 103364630364300) (lf 103364630364300)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 14564384921) (lf 135249057988616) (lf 14564384921) (lf 14564384921))) (node (node (lf 900803498022609030) (lf 3227943) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1400875) (lf 6641602564839673528336) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 117659958689846) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 7674638245168773726220) (lf 827459) (lf 827459))) (node (node (lf 44531361898505) (lf 3440993) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288719405) (lf 98966247473176) (lf 3288719405) (lf 3288719405)) (node (lf 128106595131529) (lf 936833944040112140) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 118758262374436) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 87421443301523) (lf 10200834072) (lf 87421443301523) (lf 87421443301523)) (node (lf 846777897163571348) (lf 8265060165114212745244) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12396644407632368042000) (lf 882796796832153638) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507192107217) (lf 8560036937906308562980) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 918844288233209928) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 98967723868206) (lf 12953559197) (lf 12953559197)) (node (lf 761883) (lf 6789194527430081380360) (lf 761883) (lf 761883))) (node (node (lf 95117487743115) (lf 3408183) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 7527136352371890192400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 6789140487533087719438) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559501) (lf 3244399) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362477585) (lf 7896125281440327368728) (lf 4362477585) (lf 4362477585)) (node (lf 1679437) (lf 882790749048438804) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 108863462883376) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026205551489900690) (lf 1080949679992627228) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 8855211861385427648542) (lf 135802102669463) (lf 135802102669463)) (node (lf 132505178579089) (lf 882806692436803640) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464107210014928) (lf 9445615761434799013924) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1543626759) (lf 3244301) (lf 1543626759) (lf 1543626759)) (node (lf 3691372583) (lf 1080981569252753494) (lf 3691372583) (lf 3691372583)) (node (lf 12953575599) (lf 8855446057362144362542) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 9445795890026731372552) (lf 1826911) (lf 1826911))) (node (node (lf 7527046280383705464964) (lf 3195205) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 6346382606463792283672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166964805) (lf 131955757547606) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 6125057704176870785044) (lf 15638241477) (lf 15638241477))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 86871887822876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1062963875027697860) (lf 11007123492) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194347) (lf 114362363281476) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330573011789929414664) (lf 10603749406) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543159) (lf 7896071241543333707806) (lf 4362543159) (lf 4362543159)) (node (lf 14497120404) (lf 1044943975603830854) (lf 14497120404) (lf 14497120404)) (node (lf 1684411689229664342) (lf 8560081975002093977638) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 7305658333200028598407) (lf 3490073) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046832167) (lf 7379382255796850196496) (lf 7046832167) (lf 7046832167)) (node (lf 106115557171377) (lf 8855355988668131672116) (lf 106115557171377) (lf 106115557171377)) (node (lf 12987084341976450695256) (lf 127552744914956) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 96217938927759) (lf 3178833) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221927) (lf 6715389545532692463640) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933703852041) (lf 1071941932593037320) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 7969732112650693017622) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268876933) (lf 1008895936393117712) (lf 10268876933) (lf 10268876933)) (node (lf 64324987412517) (lf 7379508363183486566428) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071971074081079438) (lf 17181139072) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 70926084202577) (lf 127557845188696) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 972878684850651272) (lf 918829992434565166) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526425) (lf 131951999451166) (lf 12953526425) (lf 12953526425)) (node (lf 8191327264458147414166) (lf 6051162634893771505672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577798329) (lf 7674674293757002055728) (lf 16577798329) (lf 16577798329)))))))
set_option maxRecDepth 524288 in
private def p35041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d62ba865690f7126c03d85fb09b11aae00380ee80131bc439187e512a225644af88cd125221ec3558009033545f63d3871e926b257c49a517b8a6a195a2c1d12f0aff15fc3268582a2f3011c317809ca2ef1b5c3eb486392ba218a49fc953127d17d615c86d50a8e45420f7c1ef0be945d60f99173808602728b8c103013d230e4b188c3082945be0a881cd007a05a28b6d1592291459e8b3808aa2d71b74392879b0ea545a634c84c4a2cf216446688f30987124c26148df8922237a8b2c2432101458e31381f8a2c31fcc1e8495783ce0272487c043012d237e01e86151216243c4af891911be255c254869d0fc9457e3f686c6922305440cd861510f62334488515da25218128adc4c522b303bc43388eca2af194432685fca27f237c4af8069227d455601e81510952066c46e887792ba21da8a5c499009a452a2fac5f5077e06fa1cac395071e10aa8a9c5350b0145463918730a2371bf424d850f2235453e17e90b0a29b1aec35e8028a297157425e50b389361bec28790b2a2931bcc262514780ba13121e3c05d22610f0e1e183c708554516283871e8fd31bd4249911f0bd623c43f4891912ad450e121826e91cb00cc30287d1108b21144725141a1aa1b1a3f3c7e7011544fe47590e0a26744cc045513d8e4a1d4a89dc3bd04dd44e6437888ea1ab14ec39547e7a1aa237a3f1c7e70d461f8a89bc0330c0944d637f90b4a267216446688f321c144c624986f50bca131a897c2ff216144b60fa809ea2571f243f25129a10623aa893c6bf0ed9181624886d70951180e301864b0c09449630f91238b8e1802890c49100ce13842f5911f033621e4477511f8dea17ac263511d83da01b404e43d38e0e01c426c43d187a2107c1e9486792a6219a88dc5f309b14466008800d0375445e00681bc90f3250443c51158a4e027a1d2c5b521790e861d284190741444e33684cb0bf9420603e9080a22305ec2ed510f8b663b6e33486948fbf1aac3ef892912be254276cc041012e005c06f41c383863b640eb8f52838707540ed8eda837f070c00c81bea21b09040258252a2171154331855296430fa41ed83e51641442629a857ca20f054c0c545c18b8218c441a8696915b251445648b191b622c2882c6e704b5440e2e98656a20302a406d50ff820e00a287ec463079543ee0a981bca1f31ab4357876ca1ef02d45cf50f58cda195a879c0a901bd417e103905f0cad43c60b98478a1df090c138c70904e123064ad88c0846f119c11b421f840a087a876c66b0d2143ae05480dca1d3082c10280dca1cf17243e7494992be2522872c245054a00a2871c45f0905438637b84c58926131286fc3030ed943762498069098d1f6636c824d0fb222644a6c9411299436e1b5842aa1b3090c38286c6a1af1c14037826ca1ab257c42948e991d2257442850d385460c423e5c6c70f96195a83ec23b20fa0932868c45308e1433e2198472894f124425344c189261302866c95d11d1432e86590cd1e6609cc79050cd851609fc78950cb9e2a3d1413c8f2ca19319542b050c780d64316038857ca18701f42be50c189221b3c27984a6a17f14d42b050bd8cd21a42072c0e5024e046475940e59cca048473d40e181c2003c072505188ca41422a9c5530cfd42ee2568560a173080c22c8193045118ee340855388ea1536491892511ad08d61038234891b153431d85528917212444840a1891a105c245409f8142003404f483d80da027a41dc00b107a20ea838c34720e121f64ad887ca16f1b8438f50b584860eec13750b38be21362858c2430dfe09b2857c373085542b624d850b0dfa1362486c36b0799210e421890d0c29253e24c824100a600a249ec95d12792116422894e9a6734cc32b50ab8dce014c25e50a992322392853c7bb06c502ae10580aaa14b0bec17c842aa147250448650958ada15ac18b484f912e1a044278926911b425444650a18e1209ba84fc24304e142760ac81baa137054c0dd509982220c5a84bc449043942564b1891aa12706140b98028a12305bc0bf8028a11f16947a042378ce2081c0888236a11b090c3858270a11710fc244508991c2217e4a9885ea10f1104244507f840a41fa842c16911c621d64a08874926f254c49b508392be237a840c70b04dd24164b18904920f21bc48e48a992c222a2424c849120d41d61029074a0ff10fc10f507d91ca246444d507b887a419a83cc8df12be242a83bc8df12be24b283ac44d043d41ce15183129287062425c85de9097212c4a15071887a120a837c3d520db109418d506b81aa087a834c245048e10aa833c2a305c5419622587511041418e13c8f28a0c3212c436812c91072344437c96111052136426886ea0bf056c11a48b992c222e282ec49d093e195a82dc34508e941661b590578546110c2155055888a05e423c5053830207fa828c207034e08d246cc84f11b122ce4b188b2a09f054c014504d840e08da825c5c70bb54126101834508aa11d41159047919e41164b1888c912b249444a50438876120a820c20501b240fe224821ea07b114c2198201064211d405888d7042a22264268888a07708040588215207304b4441896110d10876102817b043911e6102821c88ef11e42018476a06f080432d843304251a16101866308aa08a2341c6850c6e1a0a81ac3e108a211da819c53b0af5) (ReplayFast.packedGroup 6 0x10404d51d780de026a88fd1b90bb52ace88f8fb11f3209fc7d249639566258c0fa91d703e646e42ee51dfa3be46fa34cc699094d475e038895b12ba47ca4e8c0ed13a220fa7dbcf1b09ba3c6241fc867107d3c0678084f31df5258e756896323d62acc8dc85d692c7475c0f88f1d23b23edc5598963195215fc90191f6a3af2acc7db91d69f8b179c2f48fc4a3f30bfc86b51ed920623827dbcab3195201c44ae8fb703e247ca7dbceed1e3e017c7908ed51e3239bc78984a902a200d424880a5047a477a4b1c96300e2256c7db8fb509e63f22559cead236247b436f91eb23f207cc0fa8f1d23b215fc48b8149156547e68f686df23623c748ec91eb195215fc48b814923ed47b68d891ed23f207cc0fa857f1e3a47645599203811a052481d91f295670e845598f171daa0e147934e919cda179c74851ff8bce130c6538cc911de0d0443c911b1dc147e68f691f903e247fa900c66b046547fe78e91d9236232a48fb808d029215fc8ff903b1e2547fe78d849321c223ac8fec061047a3b547378eed02a200d4052883aa3f33c748ec91ed236247cc03791f923f7437c0a451f9995247de56491f59e363c7c2f38eeca3e73c4c8f8cf1705063c828f7c6e3224147b6317807107a6475426c86ad008e12f429a85810c9620444ac85daa3d701c44ad51b18c5e46c28eec6f90afd46c68d8807123523c728d8c62f23ba46c478e51e98dbe479e48b857ea3bb3c748ee91b2a3cb14e405551e39b1a195a8eecf1d07a647740fa91cca0df118c83751dd8c5e20428edc671046546f62a184a6a2d345a42534ca9a3ba01b48de895b1952010c02391daa3c33b0c26e8ec0a3bf20e446e51dd80da32a44b0c01112c1476e0f691d6a3b33ab408d8e6ea3af46e42ec51bd99520044036896100da07ac8de8f16913f227c13051cf9d2613cc7474fb789fa13c47db4ca9995201b48e751d58e0613628e9cec709ce3b0a8e8cec709e63b027cdcf9f09e63e6a8e7c09d03d63c5a8e6cf2109fa3c7a8e5c7910f063f3a8e4c3c91e2546fe2a190c099530f5c0368f1d013a44740f38f1f237a256c2bf91a9237242f437c91bf122e1c7c78a87a31e56028433c846d195146fe36f85d8a37b3c848df857f237a40ec8e3c2951e2947162a184a4a3871b8c25e51c1806a20ea8dfc95d1e4246f61418f12a377054c4b051b98c9619442be51b788c60f328dac95d23673c842738f1aa363256c8d4cf1f09ca3c6a8d2c7a906b9468e05e8028a33719ac8265179893200a429e857d22ab192c2ed511fa23e3eac13d8f9ea23f0a0c14a8f96a1bf15fc81dc2ff1f671c14136496392c63f0426e8fb492c713c42728fb292c306f40e0846512bf19c4826495d8e1613624adc6fd09b125560e6915492230734488495380f246a2472c4f911c91f6611d87d8928b10e481d49418a3645e23f4c0670fd1156624c8558924b01d48d249238082468a48cc06b2335245e37c917c8beb1ddc2fa49158926447a46dc7a921bd084e1008212844b080c112422b840608aa126c23b049908561008214842f080410b420f8402083a108c2010421128e24884a2894b124425244ab892212aa114c2030451089e101822684c308f413044c78926131a264c493099112a627b84a8912f236c44b488b91b6222a47dc9251245233649288fa90ff249443f4847919a211a42cc8cd10b123c648c88f090c3246443048f9928a23e2452c945114921b64a2886c91eb256c47a48bb92b622ea451c95b114523264b088c89083258442048f792c223da465c963119522f64b188bc922725044aa490392a6240a42ec95f10b920e64ae88388c93245c32448cb92261922464c9150c9110564658414918f231c20a48c591921052420c8c50829002e420800a907f20fc00548399072002a423c847001545260319148a22b07d488a43d389360f4a1e3c4ed078d44161209104a1af090c86b50e180d24382838c45f20e142de37f90b6a07f081481f415d84120572156c245055909b6121826c84d7090c135421b840a086a110c2050441096e120825a84b3090412c42558482095212bc24104ad09a6121826889b3126c26c4375848e0dd2129c24104a508ce10382328473081c11c4231840e08c225ec49909790f2603c83c890f71c1c43d513580f244d28a7c075229d423603e908ca157126485551af80c601a475d45598ab212f28d6c42508420f328d5c0290d7609b28d4c243037e03fc134483d826a20f28d3c19f0051469609a809aa34704ec04b51a181e600a28cfc70f102146760f5883c85cf01bc12182fd04d90b86170841b05cd1f063b387c0a0f3181483c8618a33704d404b51998ee21c4a8cbc135225912a601e84a8a32b062c00f80daa327040c0a4514b808e14a282cc6e322950c362319058861305640e0426f80de090c86b870506120c34137519180de44ea450c8cd114109be137918f876e10aa890c5350ac542860a891208793090c1e490a0a31b20ec475518b85d203ba1dec243077a1c2413551898ce214d42bd5187848609bc13683b7214944ee121913a8953124436784a8a30b220c2375173892645ca8c1c491095109c603c8243079209c28c0c6ed098942061219080a2ff042401451738bce131a840c3bb210144ee384913aa23705440e6819a92b307c48b9492980f6446a2e8c5d10cad)) (q (ReplayFast.packedGroup 6 0x53e0a7818f1dda47d478b81d3150519d626d85271e3e438447790a311d6420c0e3867503ce3bb4364c5e70c2919d676a803d0bc7181479341678a3e3c620a7c06d02cd03c60038061014f144c78d4061800e3c74053867500c23aec7638ec51d863c048d7851d1d82136c31a80f102761b2473340f18d9e44fc0c88e6701e224ac86684c7124601b475582830bd63afc4008eca81e318643898ec90ede1e3c14182d51d9a274c75f40618cea029c0038f1d13a214a478984db1e023c6c87090cd125647c4030811523b23c8478c86190d9e3c8c38982d50ede1e3c2f1836480c3136c780849321c223ac47988ed10ce4334495814f1e4207d426d90e1219a24ac476886711d6420c0308f010c32258c09d889f01e203b417482f10006290436790c10e2614fc3b7878f1db20d8c16a84811fa929067dc8fbb05aa1e841af489f8276136c87090cd125607d447988a100c2290478c8eed0d9e06540c98713157209843b783f5113d290654188011dda17ac7944963a1c2433449588eb21063c0478c81911481053e0fa88a100c208f4036892323b2258c0a780ed014a3a3c520c6cf0e261e3c4038e96829f420c030823d044606f40df90fb029e0e9c13080eb10762904747803d1cd129060c880351dc5274e240836493a3147478f46758cea3ab24cbd1310bca482233acf13014e3c0433a91f092c701b44918e93014a03b411181bd21f6053c7738035108d227e17483628ceb3c7400384db0cea227c304818f1e36438447790a323ea184a0c7c609000e136c78e8f1b0cf247d477690e11e5623bc489818e92c321bc81b418f8ff63ca40c78f26913f01b449191d91e36124c87088eb11da219c030823d1cde02940768223037a43ec0a791c11da921e620d821e8ceb001c0f581f10ce91e3636687128ceb071c030860909b63c7478d8ed523ea3bb487088ef10f2428c88d8617075e19e479487fb1e55186636587870e25029e7898ead000e14448f88f1f000e01c426d8f1d0c32029c49191d91e42018473780a5032200e42a188dd11c2218c42f890301de02ec2cf85a105d20abc33c876f06ba178e2408f2a82cf258404b40a7800e07ac0f88f2100c208f40e3849109b63c742f180ad1dda35846ae8ed5007a12a40a888dd11c620e443a90a3014e059a2f1c4db1e3a3bb473785e31da9186600385091e31178e01e80a50a861e320b3d16f02ce186430a84370cb6085433a85e3119622023c6c49102a220e446e84a48d9344fc0c84583a19a43821e9ced51e2e076478f4007800e01bc3c6809f013a01044ae91fa833b05d40ae4191807246fa0c7c3af2255001e7568f13000e1e3465483d3031e3bb487088f311421bdc031819123b6160c1d3819c83232ce40c88199033b09841758f14800f001c8f58f1a831f3c4c654878d07a6001c8f58f1b00c63c7404f813b022a1bdc87088eb11da23cc84188671142063c0ce857f23b61be448b87a70d5e160c1d3826105d21db22c1c58317d2064c64a4583832e06545eb419d967217ac2f38f290ffa3c7a0c7ce6d014a03bc1788f03122e1b2436f8efb007246f2003cead21963c4c654878d07a6063c04f81150b0604ec78d889f00be438447688ef10ce21e48f9896301da03c400380a504be067474885eb10023a524b1c3d31e3a4384477891311da240c7808f2103260654737857f1e4e258c2d08cc90a8a1e8479149638f1e3cac3fd912b1e51227e59c85eb0bce47cc79488011e3d160e6548eec8323476c579418f87a61e346548f1d00e2475404f809d022a00ac02380410086476c776805f0b06063c5f489d3032227440528e6e831f017c7908f13031e06547378f19047a290405291de8b07017c4cb8f131cde3c948fe80a505e2219407743d38f1a3c741e985831d7601bc4ae8ee523c1160e1e989630f1a3c742c1880907a63c743c6858323d6478436f8ebf04f6479c75e4583a3a647440388ee487a71e341e9806f12ba227c037809d0082027c2c18148913f0f4c03791b51e3920fe41f80ee87a7227c4b1880907a53ed602386df09790f4e78b889f07a63c4c7da8f1d23d23eda7cdc1211e293c0637786f71f85227e78e91b307a71e346548f1d00e20f4c4ad91d509b21ba4780805f013a027c0238041022a3e6c8e780a51f960bc47de80ef075e219c44f4fbd9fa213cc7de4fcb9f9e13cc7dd4f019e023b96023809c92c73c748d4807112b647323c6c78d03ea07cc90291b112c632a47728f1b07423bb476a8f271f960e1478b4fcb98f217ac3fe8f289dcb07d4020920723ae04ec8e34c5388c208c23c6cead1dca48148d889631952314c046813b1f961bfc1368f1b1dda3c7c78e85e70afe1d9c664871f1e2a1e3436e8f229f97258c65491b1240a314c09d8fcb03e2447a7e5cf131e2e3ed613d8f149dcb3b947564f058bd63f2a77fceff0bca3c12772d1f7195246c4902806f18a6258c09d91c7232207c41218041038e15fc8dc870521ae450c3b383a7076e0fcc776815d00be45e478d91ff1dca3f247e590a11f69471e78b91c71e4147de8fb8eaca41323bc8518616a3ef48148d889631952314c09d90ca98a73c742bf90bd23b647dc90480e923ea314c66387670b363322905c465046148268fa8be8a40f07d48f9520580e225744ad8963240a04ec7908f1304fe3c52902c0712407) (q (ReplayFast.packedGroup 6 0x10f41a3918ca3d7171c2ff51e9819a41d28f0c4d30d8d477e12f83b2a3b320dc8e9c3ff014147460af83a0a39f06041cf51cd80ea00a28e3c6690d25471633485b50d2947063a4881ea37f034417151bd87f602828d9c45d236546d622e844123670fd424351b1888246428b9c46722e546be0b18212a35319042a751a1830e11e28c8c34d231b117c244514586fe230a2a5d1450a9545e63148692a2e703fc8cd516f81fe0c5a8afc54f228b23e4443512b8942152288fc5db2237175c87dc0512385410e22e83ed208543d60278252a1bf1b8412a50d783ce43ea860c6e1216b011412b50a7a142144c0d7809ca143144c8f550898dbe4512827c073209d05560aa8374a0ef1e9438f430f80ea0c3a7eac8c3114e0b0a3adc04f0eb53f4637380531d293e6e03c90b48733013c1cc82530892441a2acc2fd1f35141628285589f9f1b7c28b85589f97014c74b4559809a15627e2c6df1e0515d62b985749f87240c42a475b8dc21d661cb82588d431d64350875a9f7b1b6c2534fbb8db646f27dcc7bb0a2e1c7a29bc5370e553ede37e871e9f670dac1e74f9b82720d7a793c1530469160e2c188509e4b01f48c34f1f827e1eec1b24f1b80f23a5a78ccf05230e1ab412c8257071a0b24852842b077209a2782c2cf0726094a781c50709793c06385826c9dff0b242154efd860211ec8534efb805a045c7724eed8de6017401681251dc61312772c05722923b8e474808a85af0e4c16b4ed980de0272766c85b01753b2e293804522393b261b58463079d3b1e35682569d8b110c8334ec38302412a760c1a302b93afe03681eb01393af6022806f1d2d3aee37082569d5b171c87a42d785ae094a755c5e709ca131a74bc6ff0dc23a568a1826d04b20c3412b4e93864229da748c7bb0e3d3a3e37382569cdb47e42bf4e6985a2095a733c1cd1ac3244c2f38843908623ba664c151014a00d46644d5d80da07ac04b4cc9892646344894ca9808a094a423c84711e6132264ac06f012d2f5e038851301352ce6338823495e7011c28f809a95731c2c081826c9483054c8d090fa861f0c3c7d949d19dfe179c782491380ce45ca3f2c7c90c0a1f9448988e2800f001c756499b814a1bd48ad49978072150c4974981915a2312498c67f11922472497c5a1120223fc84190cd22d1227e031914905de45623f1c36b07350f4e384826c87870dcc87340f185561b1a030c64b0ca21602003c0f100c63c74030806f000e0f0c1e9919109b63c7c79485270a3a07d437a8f211e32131436788eb219a420c49581910e2639bc3c889231e29178e32786550af91676894914887a70f0c07880631e3a0184003806f09b63c5c78f85270a3a3c8478c86ed0d9e131414a90cd1e2a24ac81d85e30e250f0e07884bf00c201bc00384db0c120f0c25085290dfe450c1d3859d07a646443f18f288b3b03c425f80611e3a01bc86f8f9a87a7001c03080f1097e3c7403786090786128429486ff228609b4031824309b63c5c49783d31e520f2444f8eed012a074c2ce43d39e2e18244cb81c703a60f4c8dd8eec925f01bc37f9143074e136c33c8f2b0fc61fdc79447e380c644c42f288ef12261f8a2cec57f217a1da44cd859c913f15fc85e87691302167638d915e87870f0c0038f190a3e3c821e1c0f100c6001c26d86ed098a4334495800709b61bb42ce806100de3c743c883c3100312fc2bf459d8e261b3479343c3a0763c52078c0f107863c6a078c0f1113e3c6a078c0f11e350be67e28efc81e33c740788061000e0be4284870b00de459413687910242357c78c859d0ece0a5478b9081232209bc1fa8eed1e5217a42258c33066632da2cec6cf05d2136c79286eb0e2624b4495908310c612a476a91bb1dda017c077800323050be603080f122ca0a541fb8f1681e3001c07882f91e350f0e00382f98a223c7a078c06100de001c26d8f1d01e204547cd91d91abe3c6c81d89230a26142438591651e4a071c7908f1904da1bac3bd86cf05d20be4389892d125624bc4989083127a240c85184a90eae3b5439181e71e463bb416a88010b3a185c29f85e901c23ca410c83c290031644367892d2106128a078cf15000e20044e8806100de248c78e800700c201bc81d84db1e3614247928f191cde1dec0c8854301e12006030806f207620042bf889f913e001a4e8cf1b113f144c7904801800e0184037903b1002227c02f84db1e3614247928f191dda1bac36781e71daa12a44b1d0770e25227e78e800700c201bc81d880101260254037824309b63c6c24d85090e163c9478c826d0dd61b3c1748713125a24ac497908310c6240c0c884a901de16847378ed5014614fc014816b01b9200678e85e38ef63c92053c461091101867568f131e3a01847cd80a7000e136c400851f1e2a3c6403190e105d623b443380ef000623ac84185e29003200413f8f209003018478a46758daa029401c82b90176422425340a7800e029c03090ca8c2709fc7e441678a8243020a7d0c101e347b42d040619e26018407880070a4e3c7c78e800709b6438447790a302ce19d447590830a26149c309814f027639bc01c91c48c274764491806d1dda47d430986790b363cac3dc8b4703a6201478b414f9e3a001c26d90e111da240c0b386750dee144c293814f0b3e14fc2a185411cde3c8c0c7c2d51db1) (ReplayFast.packedGroup 6 0x338c67c92c9024e0ad478081031551451e9638cef1a5e35941048653041609ec95a914719e54c1e36e84270ca61c9436387ff0f9d4b1e6978d650412194c105827d05264ad46ce9147929e4c42697d3011aca33f413e8da693370a4c6e347e5a58e355a3c0d3011ae6266c6b292ad0852107436e87af1a5e0b748a38ce3261e4c1c67b8cff0de6082c104894f19ea00e4214841d08461c7c26d8521113e33ec67293150626450c1d387e51a060f243fb87ff0fe633a4682848519e6179c3c0846d196d1f9638f84db0bca1f94680530f99fe082c104894f0852108c37f914d19de0c4c02782ed26322024401930ea633194c2ec5147a28e266c32a864f26321bf42c25319a28e266c95687af0dba4c64983c50b0e3d451e1058209083a10a469782dd129e15b49839146a63b00b40198d1aa28f082c104841d085234bc16e894f133635ac8a388eb210644dc6bc51479aee15b46b686f3228d4c6e6b584e31ad94c6632a864f0b092abe557931315420c94561531386420cbc5534aaf953a4c4c5574d2f883a20744028d2ea6270cec5554d2fa55a4c4c6978d65261a4c5e14482931b114c5610582070b62044a989c6530aae145c87d92df0bb534be6b286531a5e4c34988c75b0bb94c3e679841d08463414242878108da3132986c41d084e437c95d804f073d4c2e1f8839e9a5f33b420e828719e6341e402881c93374ab43cf899b1a0e1b74697913ca60f4b7c98384ed09c6373a983cdcb09f23772971c031005a344a697c6f925c5341e9808d7293374c046b98ceb26024ab43cf841d08520b743729307261e4c2c2b592ad0f3e1c946b286f90eda4c342b882e9216e341c2908d211bba37bc697805d13354c3e32986090416082420e842905ba253c2eb530d8852108c3b6857106214c2e20e93098fee2072983c20b0412253c26d856b260a4c0c67e530589b64c1427193031bbd4c1626d8dd126071be438f53019aca0a5c67552ff8252048c68f4d07823a048c68352fd8caa193c2bd489f814a046444f515b80c6456a97dc051220d131e02e84c6a5f31c9486c52f784f2361297ac5b102994bce37192e8a5e3093c16e52ef80ba016c02c8db11b3642046a752ed85320a446d687591b094bae371851525d3155c25e52e789324b9632985d6a29b0824105914ca5c7169438f48e58dae2392970c6550c9e1be437e857aa5bf1074401881ca5bb049c2a18aa2a5b70fc48a152d9814a046405d52d79ada13846b952d5808e010c969c6530bb94b461448d909bb74b446ed84ff1bb94b4627484ed1bc519d62a38674a59f24ec85484a6a59b1f3c36352cb927642a425550958852108c6718cf7024e425467c52c9a592014c0238ceca59333d40228d8aa58f0eec88c52c59a36138c68d8d1d09ea15b468f52c38412081c0e381d5039236246a583bb03754b06331927c9a6f014469b52b18416081c95845f18be20f3a8d5c24323554afe24d8584a57b09dc67852bb8412082c12b82410d6600a295cc45508e54ade959851f256b4ad4139828919dd4ad66c0827d19d94ace959828b04fe3602959cd9104e6369a958c13702254abe1458d22a55b10744104227832a089a955c4471039210e2f2884322614aa638592a780fa3f423a1c0b904291ce639c87430d8d4a9637185d6a54711441d884731182234a394c7290cad4a86122824306214a7e32d91ae836f41d40249254836706cc0db8028a53b0aa418b529b893212742af52998e821cdc3635297866a020c098529588ca19bc0dc8234a527198465c529188ca069c118528f8cde06a4119528d8cde06a411a528b88ca06d411852898cb649e2943c65b24f2241c33f52858cb649e4941c9070d014a064468682a4ff19443268600a4fb08ac163c88d0cfd0b0616384070581496630f9258a4f716a48a95279887202c410a52778cc62f9289ec79f227949d64158690a4e703f426a857ea4e302b407381488d23113440e46678cce1884348526f82f20e82936c43106424972935c44d24d320a440e52678b5642fa932c44d1052207a18cc66d09aa161218ac31908420c52931c17b04354986081876706a20c5a92fc31f24bb0a84161525b8e8e157a92cc17b0bb1495e0679074a4ab113423c52538e1209aa928c72d249105762e7815c86bf117c1af524f87fe49364168486a49718cc349523188be0ffc91852498882207a923c07504d1491619282a10e5e02e41615243a2ca15fa43dc87b12ba0f32920c53d0155449e37282568d731ae48934fd585423f5291fc2b1071148f646188a7057d101620283b0a47701e41345227886a0da41ed824b0712489c16352398dca095291bc43f236548d608192338b560522918c43f090d41fe067907ea45f11044169190a45b0a8419282c2a457113440f52298a6a157a913c8bb11554896226821ca44702b483a52218b6e1d9c0818580a41b14f4906521f84c643f290ec7450e761b1a90dc835221d48661a983ff23d9485e12e810306214856416843d23e2474a909c2490e5a0b92417c44b105d483e064920ea42318cc1d2447187ca0d04238520f817e00a2906c0f7015548262259207905620728e3c82b238d48160c085daa3ff230444851fd8e0a09aa8fdc075062d47de2e5815ca3eb09dc7ef482f905e47028f9c6e504b147c683a82d5103d47b641680a0a31b)))) (q (q (ReplayFast.packedGroup 6 0x23fe37c876c8fcb359421184290622167c95686550c9e23fc35e86c30b021f9495948ff83de23fc480c20904161264023802891ff3594214841d0b3e0b7495686550c9e1584959916b0b011f963cd876c8f0312fc2cf8d6525fa4acc956841d0852167c16e81ef0dba4b848b5879b2192147c38f4699856a362a2cfcd6f041608244a786550ac209040f780450052167c6b28d0f0416082412080450052253c6b586530a86137451f8d6304fe09ec6b98d690a4e1d6c2ec459f893635b2252c4290846082c10381130aee0c4a236c4bf25f907be3c081ef19f211b46b286550c9e15ec2be827d061e368a0f7d2ad1aca4c043c0846d0fca1b7432a842904121074327820b03de14fc25292ff0b4215ec2be879b22d60b744a79305061e167c2a1827d1b3d167e68e8d150dee167a2d0c20904164b8c4a7931c8b3f0174262827d05120a4c4798d151a26346442c875b226a022c68481c91a1512960f7853f1aca4c043c0846d0fca4ab432a842904121074327820b19c6150c67a894f05ba2b3a0f7c78108da1954104864f041607bc6718cf7094a33b44a78cf50072137497e857d1a021b5c25388dd219a43841878cee800b137401c85a1132e2404002885d017512966b281ef19c6049c2368cf726021e043f28429083a193c3298249056a0b7414392b519e61bfc1369135227633a43038d030bd62a94081814683df3594980878108da1f940f792df1bb507be6b2878125fe4c0423687e50412082c0f78d1d00ba09f414482931a2a344c68c894f1a4e4c7468d876f125d07be6b2828911fe00b46b2878125fe4c0423687e50caa10a4104841d0c9e194c10581ef05ba478c02e8293256a4c5c6a28243226a44ec4798d4b0c0e365c42c85eb011627bc61592c3005234dc86441ef9aca1e0497f930108da1f940f7820b0412253c6e5802d04fa0a4c6d08dc1226a1d6c6a98d211a8107be3c08d6525fe4c0423687e503de23b4481827d052616843c986550c9e15ec2be830f1b3a20146d541ef8f0223fc6b292ff260211b43f292ad052601741058209129e00b425281ef0b3e438426286991b3d167e3ad805d041608244a791351a4e1dbc3cd89971ba634fc6a881c91dd907be3ad805d041608244a788e710b2022c13e81ef226a44ec2cf8d51122a37520f7c1c70412081c69c81c903ae35346d281ef037a36a42f086f5098d167e02e88e710b2022c47089032276167a693d0b7101214aa2cfc92f0b3e131426187930c1a1bd46fd88071bdd129602e820b0412253c0168dbf04fa36746938901094a238442f92d91a5a0c3c6ac8dc8894b082c104894f094a36fa693d08322d123fe6b28781255a4c0423687e5056a23fc42890cd1aaa349c6a24d598f0616826a2c6550c9e194c8f18d8900ba351489a913b1a9624546cb4d55852635926a2d0e11b01349e15786550412193c105894f0ac22b3e8b5857a91ff35943c0930108da1f9447f805d00b601646d08d53226a0a4c6e048ff9aca0ad4016878125fe4c0423687e5011609f414988ff1b4236346e091350eb6354c0e48d4091ff359419b829304fa0ad43c092ff260211b43f292ad0412082c2d088ff219a131437486f3159e12644a78d811b2624a46c44acf9aca0ad415793010f0211b43f292ad0caa15848b58acf1b2637243ad8d4498ef44d46ac4acf82be4b4a3f2c6550412082c1038d2319fa37946ef802d25fe13a402e8d27159e0ad46c88241129e15842968dd1147e00a40278d431572214c045827d0526071c0e48da70fca371a567cd2319fa37946ef92ff1a4e0174274802d0caa0824102820b05123644120894f0ac214b46e88b99184a28fc014804f049e350c63b8163159d349e104820b0a8637444a792d09a4301640e48acf8116214c55cd083094911b69808d73228e4ab423686dd09361c9486c84270ca645943f687ce9253090c983446d8416082424d9147048600a401584bf0f02359432a84290c9e108c32990b30ac211b48408f0122ca202489d83170c02256c55c892925fe2b3c6f18d551bce17a40e883f715052b3e32786530c022b3c6e78dd51b9a3542567c64f0ca618045678d211bda150c6e14acf89b62b3c6938df91ab6150c3c1805903a216847e1808a959f2b3c2a18d0b1b9b17a456b4acf959e17a46ac8dc38f061c7456949298c9e194c30086550ac2338c67c8cf519d2425467d8d030a8617a4567446da1661e04964846d1006373467d8cf909e233d2236d14721664b243c0864f0caa160496285611aca10742118485125233e467a8cf31a0a150c2368cb29253193c32a85810e164bfc6e68929213e040c6eb84f51b864c3c6f44dd79b7e375c987c46d158937366e68dcf09ea378a6e6c4f909fe3732962d2c519c54b26964850f21664b92964c6550f0242cc2b08d65255a107421192c919c633e467f8cf519e61e0c2a18cc30f5a3414242846d19494b266b282931ad14b1e3f983cea167082c10491470f02359432a8429083a193c4a7850705ba25742c092c725fe42cc96493170c9e194c84087ff0c014b2628388090e1624a484f8103159942ce6b28781228e1074214820b0412253c16e92c7041608244a790b305123c72859c4ff259124a62118427216624a41e752c9841608244a78289262e20246c752c78c9e19542c0820b0412126c12180290942) (ReplayFast.packedGroup 6 0x36264048d889a5734c41488d2a9b3f355c1488d4a9b3b053c6754d35829e33ac3da8d8d0dca356c169804f04aa0d941fd841d084e0e7a4f7c9ef1a6936366bb88090a42362646f8d819b120a341408d809b13367413b8d889aef357c1488d729a9b371c1488d8892030a644804d479a8e369c13b8d909a8f0a141488d809a6b371c1428d9c9a3b33bc13c8cec93df0a641408da692230a3c14c8cec920333f41468d9091bf1ec437f8ace8f03082c10382fd0225199e0f3809688db0b5406d43bf8dca0b6c12b414f88da1e040a7806d0412081c3d883bf04860f2437f91f9120235f48a18acf1aee35ac37883a709b6149c2898d8d1ae235b40de90d70bca071c46f8d34829f1e040a78667077f0efc6b146678846109c329824300de1bfc4809143079e1ff42eb446d877e358c037814f1aca07bc2368666877f053c6b4827b04ea0efa3c0c14f1ad235cc1478295077f357c6d18d64829f193c329814f038e07d40f583bf0f02090c89d89010c023474488895d13de351c6b68d711afa019c4214911848607ac0fa81f10412082c26d8093229a00a48a1849b074e351c6b68d3500ce35c42f389109a3b1bfc1fb91428f0336943c043bf80d601bc03883bf0f0334743c08da31abd0efe32786551b51053e32a864f029e36841df806b00de01c40368d4d1a9e09fc6d743bf9b42053c104820703de010404e914d08da367c6a381bd03760efc6c64d9f9b3e3e6c6a58d4f0516355a236c2db08d936be6ab8da99a1216126d2c41d1a0d36866d1814f0412081c6a3806d037a06ec1df83bb1abe36843c04da3808a356a6d0c64f0ca636346c588090bf9363632786530a26149c2fe414f829e011c0218da5100e4c626c5c7b10dba3eda0a7c18d0caa10746c58d8d029e24646d0809d1246025c6d18d131b52158449787530692341c8a6826d1b571e046af492f8412082c4974da98c9e194c28f851d120214242ff82430f02001a6d2c41d1039368e104820b0d821b0c0144da180e2053c48c8d8b0bc51e066b182791ae5053e6c58da31b4236346c5809d012e053c09987811b3e149c97247818caa0824327820b04861e026d0cd8d1b16368c04e8901048636826d1c6550c9e431a6cfd2b31b3d368628f92b71b3f36d497b8d9a9b1b362c32a864f0dca356c12b82db218e07ba6c5cd8b027a05040f7806f083a341c68e4d8b8b3e027c29192e49ab70b4c8934d598dc23a426aac429083a081410580dd01c2012c16f4d5389c613126a8c6550c9e453c89785849a8b04f49014d418412082c121807d005134fe81d85809a6f18ac2974d1b85fa01d481d86550c9e3502689c6550c9e346c6898d370f6a34fc17e8d419a4215ea69fcd371a261ec46a081351a7e33aa6a0cd131a6e1ec410582071a7e35cc6b18ceb00d6044c1a5846d04f2357a69fcd73050a358a69bcd131a3634da69cd04708e534de0f780770caa193c2bd81ef00ea01ac67587af1a2934be6da84ef1b61344e68d8d130f6a1ebc2d78d2f0b6e07bc0068d3919d634dc6b94d398b3e01c404f81f513dd34de27d8501052e36bc9758db29a5f10a421183171aca34a46878d771ae609fc44f8d631a4235b2693c4fb0a02373a690c07d1e01347e45688d49a27344c68dcd1b0f361e7c3d081ef0caa193c68f8ceb2186345268fc6550c9e431268ecd651ae609fc6b14d1b8f421e6c0f7807500d634ba68acd151b360a5c6d34d1584fa0a146da4d138caa193c2c04d0b85263672684c01b003a1be498349298e4a1c1421184270dba24a486c87ed079d2b3e36e871e954b07bc6b28d0f0232048c694806b19d527be55289ef09c213dc6ee4aa59b9637442758dce93df2a946ef492f8d661ad4014459f8dc6011c28c92e883df24bc6b281ef0482090c95941ef83de2b3c02289ef0b3e3592567c9ef03de3594104820b00520a54145827f159e025c3598d08959f27bc6b2820b041200a413f82950d6645340a781ef255a10a420e8d0b159e0b7412c8d6925b6358a685c27f05160a5404e8d09a29a357c6b18d6904b20fbc8a14ce3a5ae35aa567c6c10d66170c2dd8752954b137c6f549ef9ae624be0a781ef255a1954214864f08461b743d785250e3e1be437f86fd06264ac42c247e5905a12222cfc28b1abd053e2cf81ef0486053c18782090416178c24d92d500511e06014849b0af9053e3c081ef0b3e090c6b282090416053c6f292fd093600a4022828b1e39053e0f7859f04861954104864f0416053c02287e4829f35940f7859f0f02053c32a824312021584214841d08460b7497e8f01062e24bc4f7810325b927be6e8828b1b151f960148699893615ea0a7c2af08da053c3f2446d808a4aea0a7c24312021a640a784f31a460ad46c8414f8486240434c8209041611b4552849b005200ac4978127056a150c6c891cb029d24be9578d128f0319540f7859f0852193c21186ff04da450c18b87810af51f9668f82b51e391a6634c8d1a8f03108c21390a10a2645c41fb81af258d00162a180048ccf357c1438d688b3f07bc6b292ad085210742118d6f0b3e0b744f7878106264bf495986dd25c24284289871f0cce1eb424487e5066630223f2c65513fa311462589010b12158462347818fca1e044974aa58caa193c3298d1d056a478a4f7c7e51aca1e044978d6305da35da497c5771ad9)) (q (ReplayFast.packedGroup 6 0xefc6978d4f1b6236d497782910dda361426286e5075e23cc0f78aa51a2e2164006802d01164bb40e48d3a877f0efc14c82971b590efe4cd8db483d3107498483bf029e07a41d78ceb03de01e41e38d0903de01ec32a864f00e616121dfc3bf03d2053c67586ff078e1d6c32988090bb50efe0f48653077e0f543ad85da87ab1b740f483af03de00740a78ceb048210a421184270ca60f3c1e3807504d60c5c39292cc878f0f1c6858d9a878f09f41408dac877f07a41d781ef001a3aec00e82410dba109c32987cf0d8e1cec3158ace875f012c1df41e9829e04e437f81e919e233b41438cf3226a053c1438cf3100a3414674864f0ca620243ff860119f6340468185e9075e1ebc67c868f0cf233721d7c14f19f617a41438cf3100a34143278acf075e0f1c67c43af89b6142c28b8cf719ea019c48a803f22b907a60a781390dfe1954327865303d2361498b91351a96016440288090ffe18046c78d9703a217a41d78acf09b60f54285884323c50f566c78d990c9e3c741e3c68f0f2619e466d43af9b1e366432787af0e3a3c7434784ff0cf2331a0f4c28d051236b41e381e90852108c1de91fb227507a632783c71b6e44d46a7823b0dfe090c36e84270ca636ec0f486f11b62181c6dc87cf092617ac3e486d9075d0f1e37f8243260e202497343af8fbe299439086c683d3194c24d807d101235040f7804d0bad04e695a8d9b257a3612015cd75005604e40f4814f1b4a34d20f4c139083a356c0278d070ab104e632a864f0272237c3c081e90d560f1a0f4c78107aa07a43ee87ff075e356c169800d26190f1e1ea87811bc2053c28788df078e37b432a81390c9e194c69984db03d21bd49718d930eba0a340e88c771b911e0637f903b05fe007403c892904d51d7602b8d251bf2045c77191308deb1b7437f88df09b604e432a864f0ca6356c169800d04aa44bc8a183f11a6637b46f08df91b92015c0ed884287ab193c3aa88df027219541ea86ab8a1616021eac13907a90f1e102820b05aa0f1c09f852b009a157407143d58caa193c3aa8584878f081416a846d01c201342ad852a875f364c6fc828d0ffe37220f4c6dd029e109c32981e9048604e446f86ff19ca136c1d787ff226a340c67487cf00be0f1c1d39165228609ac67b801d1a120ba437a89150d8e33fc4768721127e1d721e3c14f075e1ffc68181e91a021f24327913519d2143c329860111be136c09c83c700fa1fa467b43af83d2237c0a781390a1e194c1d78ce900f20f2488983c7a25e354432a864f215a16021d7c1e90dfe04e432a864f075e459413582ff0b090ebe0c6841d0846109c98483ce83d3053c287865303d20f1c1d78d350b4217621d7cce919ce33ec0e68cef0c9e108c21386530ffe18041ea8d03075e17a40fb8b24878f053c0f48ce919de143c67d864f0846109c32986ab1a6a1ffc30083d51a060ebc2f48c9e83d3053c1e381e91a6a1aae0278d5a83d3143c3ff81e90d564b94104820500a20fc40c546ab8c9e194c103909b037e01ec2fe43c7829e10741e385a11a0e34d22d0c0531ab50f1e0a78cf5078e053c673803d1a021b5c30288e3129a15643ff8d030f921f422acc14f083a109c69a839f05a6437a1e3c14f0a1e33ec26d84df1b1633da015cd750056143c6ad80530337013c2ef402b8056367209ccd1b00ea04e2015c14f108a15640cd800d00ea34ac0158115022e11b4691402b8a1e00ac0a788450b42367c2ac8deb033601f46ef85e709da364401881d100b2459a0cdc50f0056053c42285a11b3e15646c880311bd6074402c864f0ca644ec6fb86010f02066c428808b09b613b44ae8dde833717a40e88059219a218c43b83c71bbe34848b282e905fa0e9c69586ab03351e060a788450ab2081408a87811a56045c08f8d231bca0b542ad80e08b4308243278653040e01e41e483bb210217f40e2413982721e022acc2911abd00ae0a7802b0ab224046a6455999e6244467e402b829e27bc2878d5b05a6013c025800d0056014c81d8d130f6a1564675814f13de168469680570fce37ac6e38d231ba213e40ed80a5022e022c77288511bbe218c8c58d208fcf015c69382991a7a34646df8dc503ae12a408b87e69a2727bc006903b1a39143e20e84271a26143c3728d5b05a6013c1cf825493df27bc67e8cef050633ca696cdc9053237d22d0cd31053234b2287cd130b42053c32a864f1a6a346c69f8cf31222143c67e4d3f8b42053c6898d351a3619543278d3f0a1e353269fc5a1029e344c69a8d1b0caa193c480850f91be143c2be4d359b0233b4677827519e5344e2d0814f1a2634fc4048d349a7f1074169881d13a71ecc4e94d358caa193c4228d1b1a7e193c32a90c3108911b6102820b08d9344e4048d4705aa344c0068d5b0b42053c69a88449a8f344c0068d5b0b42053c3278d471012211403e80752211351e689800d1ab616840a782050416038c69a8809108934d603a81449a2716840a7841d1a6a356c169804b1a262074240835d0206051269ac809029e211481d85a11a3b193c32a8d1b0b0121166a38d1d19f9168669a85b11b1a367469a813f1aee1b9416985a110124c322d0c25506ee082c104894f0b4235ac6b98285053213ec6b18d69227635f46bc87c90c0a21148bb4d779b3a35dc6c48d9c9b1b36740068d5b1b19) (q (ReplayFast.packedGroup 6 0x423413480790c05397671782791cb9441622883e108e543fe021839aa1df0fac1ef8b269677020c0438b3aa1b311dc23a843321af2bac1f08b8ea1ab111c84a50998ece4262863c447218b20a47db50c3886610c45b750b79bde413239ac7491052346a399d185041d1a6e39a869b0e6542ce336895ca15b06041d04d4d8e021fd2678ccf120aa111c1fe8d4d19420dac8e74d4d87fa30e45d68d4d11a20ce422883df1f7135360588339088e22a40c08d4c99e3111c1fe8cf102f249bc11082db104133c6678906519ae0ff46f28115175a02cc8568ca1061a43a468750ada0ca335c21983a910de23442238451103a208c4148475068a3382843c71d0a5d33c61fe908706d633c2843d055210d42260cf8deea10f31042238ca1175a31848438c3921124256411881ca1130a84058832d086611d446888a910421cb41615087865a2eb4219906519ae0ea443788d120d70f7c23750618b2633427e8c2ab21a9370e6e185fe9f87347c9364fbd9bba0ea26b9c43319ae35cc7ddd1850751353641083a10e5a35327dcc46f19da10cc5b74fb78e8e207a7dac43307513c96265857e9d5719c43b38eaa9e0721bc19c8ee29e0306041b68df49ddb09241d04ee391a211d2755c11124f53a3e153842a84a3110c128839c9cd323342464dfb834a469a6fcc06b013537de83088929beb067c8fb4def821a43fa6f6c45b045537ae087917e9bcf08241b69056820b042c0824de5849e05f41d04de3a4da378645688869bbf01e41364dcd8696351c6e64ddd910611d26edc1a719d1375e823822a9a7f188c69f4dd5865a0d1462f4af7968a066457b4105820a00a26e9c49d257d327611a905f03812f665938c9d032a2f623e7c36f0f9d37461ce839f009e095a43fc1e110fe235a6e7cc1307c22c1a6e6c2a3088641cc18b8ec505be090c05480751aaa093c74a90570d76372e1b680289b93110c82b906906de1b1a6abc4ad1aae175a6e3c881208a08aa6e2c0ad0441370e328857a9b833ddc78e82791e6103c683480f1085536fe22a845117b136ee1968339180936e60258eba9883114c6204db780ea450a6dac21f08f201248794db3910611da6d8cc4b06523ac46d7cc4b191e491c6d6c25f06523cb2072c0e51ce63d0408d8eb0988311446204da9824a39ca6d3c36f0855369615386c68d33127434c4da19a7242e26cfd04708dd3676221838d1dfd366e7be855b043d365e05681309b27087c2ad8f409b2301bc1344d8f86c23d3a6c6c4ad0abd30de1a28339186d3626256862d0bbd36161c6842a830f061c11046a1927a1a826c0c5c90bad35463158d509af3169485d4d77919e11ba6bac465085535ce229845118c20c346504d71809639a26b4c4452341358e0cc8d5f8cca08a26abc6510abd354e0c085de9aa312b42ef4d4f87d611da6a6c24905811fc63f687f10d8d0bde17b88b3119d1d7e3af87630d8d352e33685809a8f110c1a582511a870a8c16f4d41816a4a5a69fc4cb0c0534f63b087650d8d265e26e89968fcf00ec3f346e38a4a1b8a69dc70b1e4934d6031916c99cf14d467347818dd61e0237acd070de934ce19693129a6311049274d2f8b8e4962113c665044d19d608c86749a5b112c8f84d2b886e46ba694c6df1f71349e0338eaa9a4b00dc7dd4d23807a460a68ec4390e85346e223881a8fbf01c43ef4d19807e3ef20f4c70103d1345e37e90889a2b13e489b4d13807a18123bbc06d21ad0b5e02582d685df1ddc37982ef0e461d5a685c20520d5342621f821c99d319c4674425b8dca096a683c49b1a8134160298e8e9a07147c7da495d80fa2572680c053220933fe32c858f0d011d0e32e874299fb19748c2874299f7197423988830e8533e6855905905b933de10f81b701bd33d623c821f0152424a0c2c185044133ce1b58187261533c622391ce99df1fb43f8873899db10c419c846e875319741d44ce988ce044411c4ce7a3de1582672c1930d09331e330865b0cfd31de0dc920a964b0f7c23b4acf8cca065411449ef820205124cdc60d0d05250619e89449253039c11549159062421a488c671120304048264877834e11941e5486588821184927485d86260c5c05491cc908b164c096484380ea43ba41dc751103d1fa62d49120875302cc10a42f388a20c84150846f082a0ea4179425b80960b6c12d45558aaa195a3f3c38702d11f7e2868d4485b31b9416c82568f031b2c8cc475d80de250239dd0a10cda144c7da85c722f51c8601f86db23051bd636f85071e0601f44ad86f18a6a3ab2371c6ff23ae16fc38f46ab80da054c0f381c08d4f01bc3848fd0878f082410583c68cab343c08b8d288c9f12b429846078b4a44222b5c56b063515666b58d7109be35b2282c74b01b9129603b84a4884f1b743cd930287ab145c97943c78482012c01443bf8dc614121dec6cf094d07a6392879d0ed900b62ab90aa805735d401581e91b3a34541de83af03de01f40f48d9d077a0ebc0f78d1500ea00b21dec3bd1b6a0a446c243bd852e4b42016cd9d0caa193c2c2872503d2109c3298d150e0a0efc7cd83c7052e0a246ef8d311aae3644249805d023a1b941d781ef1a460074006802d014a436412c8257072e0abc6a187cf039205441de82e901de2194433885d107623b442a92d90d4e354c045853f1ba2136c85543c783d2) (ReplayFast.packedGroup 6 0x2c446882c110de09248e8820ea577111c9344b3b823e38423e9d24d1979157645488d121b232f202ad24d0faa035c08a92eb0aba111c1bb8691104220a41d7836525e63c547a58805100e1fec36c8f451e863d343e487d3128e433402a82911c21157608a80d701c21f54970924d25d6111c8628821103a0d94979855b0aba384440288070a622cea926c3671da3117c3ed4d3188be0d3c48a47db888e0fec92647d59a624aea34ec7db0d3a1f52698c36708be34c2753cea71c9e045c768530f88620afa986c58509961712984c447119a2082983c39f009e0e72982c017001a037a981c8cd10354c06011801501b54bfe2238820a5fb01048eb52f78c6a14c2979d0ef06ca3cea877d0ef191e0f8c599527b8ece49ea978c2a9018a4792977c45108dd4bb626591378cda44da956c111255930de61b8c1f067a32ea975c33f066a307a974c19703262fda921d24306294b9e25685d8901b1c5440652e585524902971c24504860c4a6d8cdeb1b614b768ff83b0a10f18d484352c58ed21dac36350f78b8e186c25685d69c1b06d40d8802895d72bac03c83109b630c5494e826300512bae962831686cf0d9c1f88aea9b5b387470782791c1933c63a387e895d74b74678844701ae0d9c6d8811506b643dc83a8e731b5a207441088050e9a4b8c5758e10a5c7364485a90caa1ef035c1b38db1022a4b741ad8cf11e960ddc95588070ff620147a18f4d1e8a1f2436687d3128e433402a8e1101062d2a02ac09f239a136c02a807122623cfa6d6d0f716de02cc6164aeb9b5a02c40418aeaa5c34734020801701b536b60418b0699e3035c08a8cf106b636b296ec3fb06cd3f0e7e192d4a1ef02c487b52db90de49e296bc5cf0cad0d9e6b483669b9f373c60f4dd186d6374285bc67120ba42da96ac43108e94b3643e81e0a3c316042bf853b23c14b0e23e8eb09ba311946e852bf80f607026bac36b1ae936ee6dd92d518954af60af92549ba30e742158249053e0afa466c39d0dca37421b3c36717592316466854e86cf111c06b820125a6318496a92cd087202c415092bf25860d9c410872d058622bc456888924f218f495e845311894b561968323183d4b4e41692aaa5a3378416152cd81ae30e2964c07303754afe21c8881114e083c95f82bca58710e41ce839f0492057c96152c785420af2825c61d20954b0e8d0820ea57f057c7765101a242157c0269100a57b0d9c1b588c308ae323a959c6350e3a2052927c5411a3147ee230904c8b33166409851f588ae32828f6c67120a1257e073895ea343378415e5169851e3f7a8aec5af210d3eae5d680b11871388e7198e23051e38e27abd16901353b1644388ad058136c61948335180936be6968f4e901b1c244064d55910611ca06bd1ed1b62035c7628daf0e921cb43a882d500560c741eb83fd1aaa04545998b95197632bc04185930cba02cc0988dfd1cf621a404f85190a46177c437815f21fd3b1622190ea9b6335a495e80d707ae47b46d7872d0e921d440158ec51aaa36c2762c33f068632ea6d8c11516662e5465780830166384473991cd008245726d7c443104136b66478c4b1b5e36c46d680e904d22f846e6c1a523b5226644c8fab23ea391244cd2b3050a0a447cb40d7a3da035c6e692bd1d8a110c4108f57055e0ddc16982d51e2e39d401bc6d9006e093444c894d0fb543ae83a82d510413b1687590ef1d8943ae221836b073a3bc616988209d8b2ccc9278a35888628d26e6c0d723da045439a83629ae709e47974d559ae62eb2133c2670635035e22192bf01ae28d6186802b0ec31cb441040d7822a4afc77880d70ec247b49618b332342323a3b0c2a323f601ac037831081af3bc495f91ed19e228d451980d723da33c451a9055257e3bc46f382a3022a41946f290eb0e9237347628d550ec143ae5ca8caf016628cc51a811519760d0c73980dd10ba43ac00b92c58ed6450c1884ef1a57e107c2338463257a3bc4961d0ef067e3cea778d1ed022a2ccc6478ef117c1035e1b580d7243f06ac90f52bfa3da4adc79d92bd197a0fac5a552bda3da4aee6788cbca56f0cfc1948c4aa3db0fec8f652b59c923f9413b8faea3e3110c1c691f0a567389413c8e30a29b110c127914ca563118424351ed905a47b42218487083e110c68d82d3073943fe05982109de3020c0c983e31de243fc70952af8c9a030c05552ad8ece0c5292cc293052e09f47f4524f87c6323a3e7c5cd0fd61f3a8a0d21d228147ee22191cd23f5480e3138602a3f74bc404b43cb86d60f2a8f8c2cd0855141628282dca3df08d4039904c8307110c0c180d30441478e04b91cd008608827a4cf2d1d620bc47a451cd8082025a8e5cdef046146be29a8584a34f010404c4e5d9cba38f26e1c66d1b85468604183e31c2546660358097001e044a8c5d11900da025a8bfd17f051a0a04789517f9c1e09d470651698e3a3cca87fc44300da43fc04b4877834e45a443b517782be07ea8b6cfed1c7a0a347d150898ce208d4844904ca2d30f3c384826d00ea08c287fc24f21fd2a9603681c081af04541868de7041600ac55280290e5a035c6aa4dc980f240ea3b2c06f22851d863a287610eca37228aec01701b942661a582a32131351e23390568e8b1d146a3509988ce42628a6c0d305b9451e0c68234a26f46e42ff5127a4a6))))) (q (q (q (ReplayFast.packedGroup 6 0x48470c40d781ae3c5a91bc59119493f7e4378d1c9cb339647e48e7b022e38627e4c11b023e37f27d8c0711f3f011404d4eb1911a08a272cceb31cca04947024b3b9d622cec7a042c78cc60b1c1144e45816a02c45ab4e2b88aa375a6c2c3931b09388e7158e591c8a09e41488e229cb338ac14c82831c45391671382851f3138ae7158e4504ea0a347114e459fd209dc7284e2b9f623e7c1408e2a9c6f05f40b68dee9c5339147148279052238da714ce29050a3e72722cfc91cb209dc7fa4da99b5239ec0918e189b53049c0948dfc955b3d046d48e108e0f1c1c7eb8fdf053238c2383c7071c8a0a0c71f4707850a0a0480145f780ee1c1c0f784d90aeb17dc2ba43cb80e601d41e54aab84ea3c52551caad06422a8a54eca9d1555372e222820520d2372c2154aaba46e300419a8aaa953b0cfc54e529d819e087a94bc66308aa4a3e340888d04550ece22883b2a4fb34e4115464588b64b02321c8cf0c86191446151df88ae477a91ec66308aa49f2785c6510b093bae7858e4303923baa54ec32706662a722f6c6610bd948de194831f154147d689c8d62a36b0404947519182024a428a3c53501a216ac2b1508b8b02195c2e492c49107347444192d49d8b02e43978ec51a393fb623289109b0711545fe474381721cbc3a148c788b62b3a45bcc89116e10fc14e8ce115b2240483f8bfd19ae46441018c6108b648dc4638c611942097c1b4832b1872427c125843505421cbc91e8d871b0641d48b291fd248e04fc2bf48c7819a0d4c110908b08420b74171804f23e522de64491b5228e3fb445b843d103922de8e98c39049632841b483db12022ff49ac8bad086e26044638b4b08be040c0b181930712436445b863d26613fb68da914706a60d344638c391942092c1ed844110360ffc78b48c7a3ea3fb45d68c3916963184650824b05420da446341ff8c5e42440ff5251a4a200aa8a3c29d15b124063388461120143d61258c70a1af06ac13183d0a13f443487a822097b305ec1104af795ee2f627dcc4bd0bbd3eae03c909e803300649644af7a5d22bda3e5c0d3022705dc110401f808a025a00cc01f0032044a2bbd05d0f9515c62bb85710a51380674c8e01050a3a82752c36908b2435a6cbd25502d64a7494849818402080c5ad495f81ce4a42426c671228d0de610083791302085a14ec055191233841a1829d17fa4d9465e842f08aa0f9423788d110de213441d8cd707521a445d648ab8106365c83a484d8686015464483e51872092c34888aa853b1a4402a8c89109a32f41f2842f053a33841a18bad1076335c1d4886f11a211bc99488a3846e3182426c29d1146118414e8ce1068601546448bad086e20ec4af8cd6853b1a4402a8c891872092c6708343022a3eac4268cbd06ca0f94752829d169622ac99c83f725c122ae7d58c391f722344454932d0581213661c80551912092c7d588651696213414ec24b0686020c1f4829c830b11240698184914734b405344878cde448a1afc35f090d206e91c881a909b3a1c8868f2a853b4c4416088ab115e228c426829d0f1e4a5a988c7850f160a749889296a6d3092c78a533d88ba4cf29b3d10d1e2d4cfe220845d267d4d96220881ca6c7039c9865361885e10c4606529d836e04120dcc1b919d143ce83a81b719ee43cc94e535f8fd617342fe4dcd9bde3734014535d8e0e1f2a9adc58d02614d6622c8ca0a6af0a8421a8840814f10fc053530d8cda4c346a55355915221041bf82bea0bf19c410290691a1614d482f90b69077112c41d535387ce36cc69548e591ca3cf29a8c44b10394d3e1ec8d9ea69b112c215534b8042006c08943b587ba0ed29a4c63d1a55231e0b18437040243641c4863d118d436621b816321b234aa9a3c04903154d16411918ca5470da41ec92a2a687007c00880dc8c9f18ac3274845866221127dec4331f79257e05983a90b26221c436895f02594d061f38d551a55204e31387f310254cfe416933d87ea121299dc74710314ce62288ca0a66f06540f045558aaa175a99ac66519b94cce0708e72a66322f446183b1053e0974188532f8e9a2062880c7470a6a4402996c72d10314cae20b904c93030e041bd898105790de621a8378a653114c65e4743a45a37843a148c79176231a8fad1f518c14c9e444927886fb0df415e5325a08e358a991c62f0bad4b369668884a6430f6465051958092465298fc62f10294c762288cec86f3220444388c3115a104c1bc82bc85630ac420a531984c60c421e0c3c106214c5e1b8842aa62b1b8412c5313881a0af2752cea5221a3eba988c8a310d54bce3f981af22c2348490150bba5ce194485d5125835e19b489252eb88a211ca970ce9d221a3e92926c0430315358e22c8d62a3ff18bc40751d190de084a86cc88511760e2286bc1990cca0ed48ff82289fdb3fb463483e9164d3fb61f183db1639373e6e78c6907ca323a6e7c3db07be31c26b9c0110032025a61bc3db1fd9274e010801301b9035e6b98f5480ab01541f880d68fab127c24c85d681af035c02a87d386d64c222aec04b00920e6a1b3c2791cfd01561b3823700aa41d4926844701ae045495d8c37104220742ae87d313a63eac73947d381ae015483a8fab1ce91576223881d1046208439680d7249a30dc02a90750faa0f5c6e787d3218636fc86b90d90aba) (ReplayFast.packedGroup 6 0x45b414087c685c30f4c3fe87f705c21f0c02185de85c30f4c9da86fb09b61c7c9df87fd0fee1eec1ea804505c24ec43a582870ac90b861e983d500824ed437d84db0e3e1eec3d7804505c21ff40098015277e1fdc24286a70e951596809900b09be4022242d3b50df61c7c3d287bb0f5e4efc3ff87f7214215b43f583150b6e1594363872b0842106c2428a9d1fca09d47d743d5a76a1bec26d871f0f764efc3fe87f70bee330a1e9d3b50df6136c38f87f70ffa0f4c37a87c30f764efc1ea8cc3998633bc9d88d8b09f23fdc13e90129b173fbc13d900899df407c27c902699874ed437d871f0f764efc3fb8e551c9209ec9d88e3c8f871f0c7298e5b09e2395a3e1c7c309fe13e481047c3a04613d481846f58fee1ff437d93b5277e0f4c1ea87c31cb6409c37a82811fed1f0e26d93b50fee1ff437d93bf07a60f543e184ff19864ed425e86fb0e3e4efc3fb85a905264032661c6fb277e1fdc69490250dea0a047f947c3a76a12f437d93bf0fee395437a8e3d0f8634a46c5912127821f1e13a8e2e8f871fdc37a8e3d277e09ec72443d589b61c7c3b785f7093212f429f87c309ca13b47318e571f9e0f5469487a51c06397c7248e6105721b4c3918731127225341438e2f04824c5412b837708861f5c17187c71b491f0e72d84e90b5240c22fbc5f71cb6138c81145f789be13b472943d38ffa1fdc1e985f71f06137c7b4474b9f7e3f32353c275050e330c7ee45f787a61ff43fb85f71ee61f7c3e145f787a64ed437d84db0e3e1ff43fb85f7203e409c8168ea90dae13c401c93bd1d221ebc3d2900b205240ac2fa8547259517de5eb93b509b61fdc35385f70e951f0e7c18f6909e23df23a5c6a70df6136c38f85b702911a9e26d8d8b10310f4e9da86fb09b61c7c9df87f7097a1a9c1e98d990b7e1d2c8608cef22421ec414387c28e971d2c8a34d99a76a12f437d871f277e1fdc5eb91d7013e3fc46cc90c104ea33ba6ccd3bf0fee1bec3fe874b04ea09ec677900b262a34a490243d389b61a9c1e947c3a01636f439d43d39f9e4ed425e84990df61c7c9df87f70f8604ec06883d3218233bc14382751fc933be6cc873b1f8d1f0e5eb91d71fe209d413d8fc72782402a353c7f70d4e1f0c2728fcf1ef91f0e3fe87f71f051a9e26d93b5097a1bec38f93bf0ffa1fdc3538de90f861ec489047c38fee1ff49df86a71be2404a1e9c24300de1d941e987ed19de34f43e14df19be209ec1438ff71d7a3f326f4ce910dc6404c13d8ff68d4f136c27293c30fee4ed46f486fb0e3e4efc9e48f1d0d4e3fcc9e293c704f640329e4c275050e3fcc806806f23ae0d441e953c7897e04d48f353c5a76a12f437d871f277e1ff43fb809f04f609d48068f1d0f624c54902c5630ca248129e1d3b5097a1bec2d4871ea7830b4468246c983a21b226dcc2d11b713a462928e90a1bb1bdc86e53bf8fee1ffc7ad52cf8a8e00e496785f4a77b408426f9024a7773c5c79782771c254ee64a6869ca76f092c7624ddd9bba40da9dac6dd0fee20629d9c3e51915330e7f884df1fdd2b4e32885d69597330c565858915a5330e2cb8591198541f683e84aa958f16542cd8ac6a76325743f99164a75f241c33e53ad8bae192c3494fbf9f8e137c7df53ab8326116416348339066207289ccd2b22722b3a9d4c5ad21794e9e19d92d4a74b0dac1f791cea74720b492453a18f2a212c490539f8cb62a4a9cec44110623eda9cdc82d26c94e663a39397905220629cac62b0e2e14a29c9c829107514de39e8536a7231d34410538f886e084a9c6c07521613816702857ea5fb094c12a800d0d5a450a875c44b21d543fe32e90fea5cb06046c44df582764bf2679c16f1be911162228cf2a53f10dc94f4fd182124b923b4c7691fa122d6214802b0e5a107417142f3916a0bca42ed2e310b933260318cc8948301cc52049558922255267ec43919f921ee03d887a9aab10cc6aa538b88a61144621538988720852856c6350c4e13627edc3fd215935566aa821496eb05b45ba4e419c8209dc7ed51418cc619845fd464581d21912867c455159d406e22a90ce9e1725742bf4ded81d237b2760c66d0bfd3ace3258f0a9c9b3ac43404e198cc622044379045123a08ac09086809c0b352c26c4ac99d8229fc3068ac887930f242fe4b3b9676386470281291d65392e72584e11c99406680c84e320350a9e36382a722814e1e219863aa70b19442ed5383846e0d6a9c0c32318454dfe196833918114df629e857ca6f7107c20b839ca6f31a0c9bbc54d08ed4dd62a38e7aa6e709cc1448e34a663090499853718c6a14ba760c6111d81438e21d90e2973316442cb8b98830f11140c3419d8b9606729b7c08503c549be7088f45050a3cb26bac2071ae933ee21c8cfa9c730b6c93747079c721c1a9b6c0ad26d710cc10a5331848a0b7a996cf3b1c220a047964ec18c162a0a5bac5cf1d812d9e5ba8b67065a2d825bac33906462dd2994ce4105023f6a551caa3157d4c465cb8cb301662b1292ccaa915620c845624da988720ccc67e4aad9b522ab2721cfa91fba09dc7214e39a4b238e413f82951c6538e692c8e3904f63942974c0b3169d4b8625e80130d8d25be970896f064225b2970c339065a278a964cbb51a3a2d52065c0cb005106761b6819ca16b1b9485a4ec186da3b0270ccb3b023a)) (q (ReplayFast.packedGroup 6 0x1b043b6800920ee143c08a859b000e009c00e89e1134a2954524866d037a3bd4532450f800e1aec360876d00121f54304849b093a12644c681030afa158432f8669015a033c0688a6b0c5e15e4315850e8af329ac32d862b1fde26d44018f648a1f27e44e28a4d087216549d78214860b19a494d872d00564172003c6c10d760c143348a6b0eda00243ea850f000e126c24c8f7d1ed23dcc3158a3e800f1b0435d83050faa19b42d3876d0af200244be8349029605242258803100e208416d8da5000d25f636085a7103e1acc24c849f0ea64bfc7d685dc903f1b04359844d23d21a363a988208b4f1aec360876d060a19a4535850f00121f54011897d130e113467b8f7d1006201c7bb90eb1ea20a547a0450f8d821acc4118689231a1d4c92443058d761b043b68009093612742be8305020612266e9905c80131f542b7907d00121a342d3905d083a374c287881e825f126c24c8cea8013002435d86c10eda29ac83e856f0faa421422f85870b4a04bc41184410912207c287905c825f29ac3048683124221b4425898d149a04bc538400994d641f42b785870faa126c24c898d217a16940048803149241748328ce3260227e44da80b11a1d42f683e856f210b29244c3507d8ade1f542d8907c80131a240048a4ca0fb293482e849b09324b7c671474388721d0a83dc49d093203642b050778936127433881110af940c66fb822a8d330d1c34c502d905a46ca52ac49d093229543a8855e94ab127424c93010ac1261e4be8023002a03744e28a5d131a02cc6878e7b0ade41724bec97d130e164452a502b893612642d8852c92fb163c4be50298cb6405a7b5d0cf208e4ae27b2cf65093612647af8f6b09c23dda77ac1951de92b2e32d84330ac9002624c80091ed12b1e565858f158d409e1f580d69fdf009c00a8499093e3fba812c8f912412236306888d219d408e2a68472a0433f7c48e4ceba63633aa80fc65b128940663a3922aa02f19f4483929e911b223433e501388b644e2806c16303c1402e41886909fef20b43484d538c5e354a7fac6910f6620827f9c74924c93fc63a392649ca33edc7284fefa556062c2ee4fe5889647027e6c24b06663e927e3d2651ca31d2467b4e4b9c9640647284fbf91a233b27d7c0cf030d3eb601380150932127c991818a9f4320c47cfc7492491350e3a48d428fb711843ed443b819e08821f6c43b07d93e4e223839e9c97392c27784fb202d38b67d68fa104fa38b27c5c5ab0abd2926102905c87db0dac1f6839e8013126c7b9800909c23e1a522c9070d0528fe26e8a45147e163c524497d8b3625f27c1ce2104ee3ce27bad17f27753d860c686849e8b127424c925a9caf169c85e4e4d9a1e41726e9c01d002a43a40f74dbd868e41ea6b6c28b04e63fd21fcc3f921c51a6622f90d28d170d648ec468994e2209451e424d807e09322acc66308b23932247c46720990eb6334869885c3126c24c82e1075a15646b684dd1cb50eb61d682e1093a127c247868b0d12195a345c49b1f3e00246de448f893a127c3458656875b0b8424d8f731ba6137c72d8f8285c3395c24d84991ed23d746b584e51e8a3d82004c4db0d761acc24d80091ed63ebc7b940099f7e136c35d86b3091e007400a84e309be3dd47be8f831c420b844048f951f263d6c36b87c910661f5c04d809d223a3e3c7c58137038e3be475c805f075a17ac0044f759f7e137c26d86bb0d66200c7d78f749f7f136c35d86b309323da47af8faf8f6e1c7a7cfc4f109ba3db27b2c49b09323d947ae84e71ec53d9626e84f31edd374e24d84991ed213747b94797868a11da097c7110686021c3cb812f0eaa039c6e94f55923a1a0a72dce5b1ade3d147be454b8166152a72bcf551cae12643458d6b20b93d5624c8f5e9e8b1a2482e4ef38936127433881010af93aa621d84889cc7397c33f4e618a8a3d9272fc66114c9396e3468d7f0d0e417272bc4991ed106460c884f312c539561dc918e827b04f48e64e538d5a1adc3a94e4980de256271ecd13070a4212701c66b0d251dd636a87749b7b36f47bf8f7509ce3db22f2c5e51de617a47b845e58bce179477b4df18c5e177a6f4d0ab01a234126decdbd1eee13ac7b54dbd89fa13947b74da59b4a3d141478f3a9b4b0a2c1438f549b33137489f924e9b17147c36f89169a0f014c68392a899df07d404e44a38946420c49686188ccf01b43334cc38a1a05047d8499780c6046c4cb49538776254a553c06323011dd601c8774898b24b44959083219a13124abc1d31ac1242e89f8d128eb3013c3ac48a18282027a419c6f920ed1f5e3d7871e8f8f1c8c3b887308f87228413045f1a2ca17c44ae47a589364d723bac547094d1d2e3f785fc89471b4c2a084a28e57110441946fb80de3e7a262c4dd0a821b542628001094d1bd637c87a30e3d1b663ba872305761cc2353caa706662b0a351c481234917de6d68291050a3c4a1e0c4250781159622a86630c7512162239206849b1b6c83e403b80761b6412643d59ac2179c35186150fae252448543d380da010c4ab42e189b64ed437d87fd0fee1c7c1e98015001a004c1708051008e0f549d8826d228612143f887af0f4a0aac9c2872a87ab1fdc9df83d305c2011c3ff805307a912162428565204e13a4818456589da13fc81244859cb6395c2728e5487ab) (q (ReplayFast.packedGroup 6 0x11346854f7388c2417a7b5c4cb1d810f1e15183c69ed30a8c4be8349078f0c4483383c705b93d9615180c3021249027afc5db25f6175a7a2d0450d093c4681285489e1f19ac8cd800704690eee1dd8d909e1b46e48894ef58fe606bc9014ef38dda1b3c27087129dc700e48c14eb185064722750c2b901753a7e8268417043d3a6622393029b670ce46d992789d1719ac2268479043e06dc8cd82350152001a392c16307ce36cc10747038e4a1c0c3634e639ef63adc08f8e1e9cbf12bc06a85608fcb11043f24e5ba2f218a48aa4e4d834206ac06547d78cc63ac433e46dd8dba1f5a720c70505fe39541354007800e413a71bc00725c10a9e00382a69c4f001c71b41ff800e07fa6e5c0071b953866003908a9c1b001c7064dcd800e37326fdc0071bf5365e0038d969b63001c6d84e0f800e4b126fcc00723c11d7e003875e9bdf001c8e54deb800e42226e9c0071bd536960038dee820b001c08240f1800e03c267ac00719e92176003885c9b3f001c97c4d3d800e487269ac0071a791fc600387f08367001c0d94ceb800e4242671c00725311ce600387389757001c8494b6f800e483a520c00714812ace00390e48d8f001c3634029800e00a2538c535215504de09b8df894d7011c038850909b21bc425e4a65809e3a5a116c079045a0f1484d4a5d808a096252ac77b032129362ab90fa94930f649754a458692026a51fc06f22e928f609d912c945b4d5c4684a0b882e11e24fcc4550866196c10a886f1c323b8a4f0c3e71ed5271688190be8abb0d142cd863a8797001c23182a306d60c346f3820b116a157401483cb263126d60528d348583092c16040cb800e030406549a5800e031c8d143c7800e1b9497c41ef800e0f1c0f7498d8022445a4c3cb6f0e5e2eaa3ead26f0faa387413e8f328fab0a5c13f8e0e8d130f94199847689330fbc7644471867e11da1d6c34116490b862178470825f0ce496a4007800e18bc3ea40a785461f1200ac0ff2521001e003801514d64e6c344926b014d005633487d5000e208c170905d0d2a005409785ad1499001e24c8a6b0faa396c24c8a6b000e0eb224cc4990c121f523d4c3450f3117762cd834526f112663d4849905c226344d289c524d629c42cd8345136a1a0a24fc59b0d0512663d4865b0932127c3ea86090c3a1774731815f12c3258448e497d85460d2418b481f885e0f9c23947c588ce45ba3cdc66f091d0b86170869105c220a483a80cf103d0b864e282e114d61f543048499093e083432d861d1cbe029c33f891d10de1ea481b815f0bb90b863cd82e1104647123d4d39b14791e6e526862b0fa90eb62c383ac8d832b3c30692808d77117c1a390728d0f3cdc7c682f11d6d14b62e1852c8b7b0d3499f40999cba09dc1488ff8803b3e0c7954015803a0054291809889134b6c48e435f95660d7c143828b04e63fa21afc48904ea45a2050c35f014115e608183148a5b1c743e2448388be0d3c241449d8e5a4e8a013c6d5259d008e78e93731c81001e003820520ba009c3348a6a800f009c5358023000e16f494d879d221d008e011802714d647140138a6b106a001a24dcf991f4a09f471344899fae09e48014023804e29ac00a802301ba126c2448a5d138a02cc4c6449b931a29740138a6b0faa18c42c68a4c89131f5473d86871c990fce1f99070814f208c7f74027893a14b405380070af22974244879b004e1aec4be8a3d0cb228fc331849b093214a431a8623134a223453246bb800e009c51e874913f210c43cd80a70af22974244849b0932162452687671de614a431a86231492282c4f089a514ca114c1f586b39b3e433a013c0070f361e842bc8a5d0d66009c00e80150046402c4e28767141646ac3a489f901c6095c05c831f1d163a8413c8e98814f1274003857914ba19642448015004626342c887a90f421e6c4c380a7041a02cc06e86c0814f11ac411849b004e007424c89c50d7610fc0538663267a474c51681bb134a064c85c8f0f1e1a3c4482284e11236293433e86090a511b06003857909121ea43d08a5d131a164474f80070f5226343a489f906461b024c3ca5d131a164400a8023147a1d244fc80df067202d474f47a9893a14b64118818893b001c3d48a3d106e2914003857914ba196424489870b2226343b38ef31416278422d871d1de6278424d849d093214a42968609012a269496082c701ce06542be866d14c929162448007149a15e452e85891efa1e8c7b2497d9de627823d4c007091215e452e897d0f461ea45228a49800e1d9c1938a0a948b3d042c8898d0cb2126c24c8a3f0a5214b43048095134a0fac23b88d711f6188c7314a3f9eca29324bec0070af2297432c8489093225f44c385910b122634526876714160c9c51f879b0f4e40542a09008947f126c24c902b0a52025430489a50cfe26d61f59376930f12247be497d8af22974244866313c23bcc4c685911ef91b063b38a0a8d7728f44e280a713c115be522929e8913001c3d585790b6e15bc24445a7866a092c7454579800e16a47a28006891f03fc247450f8a861504740430588aa4e9a0dec45308e900267af93751ef1001e538800700120c142878115000e1aec360876d00121f543048755093a1264535859b037a29542af907b0e5a27e419e8579104648c43444579a7421a0a0deca6b0d76) (ReplayFast.packedGroup 6 0x2892282c2b913e2278c4d589ed13d6164419690391f691276122824108961d2417240a1822a004c122824700421104050939d093a141406e8eb10572343c215847b08fd1276418939d08823e7c67b40a1893a0bac22f80a1140d34b683a81150d861ad45018daf1b361d4a050ce79093a0bac08a845f26961b0c35e876d0882090c4ee80e91d5e3ad41768f49258611ec69680a0893b43ac220845f093a41a2875cd4314ce39e44ee8e791c8e281c36186bd0eda04549a582431bda03a44478eaf1d6a21bc4e082ed25124b0c4e88e650166296441d89f4a1d302cc6fb50e594b23ef44e050d388663772501d22b13a127ee331863b085e28624e4c9c913fe280c4fd86630cb210bc2ae509390460a7482dca6d104a28e27fac44d1fe93f06437891d19fd3d1e32d903c941b10dc1d4468f8d1e28441ef8a0c9e1b0cfc19a89ea9557132c78642b985722aaa73fc453140d260e0098021063a3d1c4c18e7f01b91c9621987249f3b090c12290929e8f0914120831d1e8e260c22582dc9e8f0914120844105ba3ac279ec2eb08c228e45368f3d0c7a18fc32c82eb08ca0cb408a8453104611ac5148f4714b22864217836920ca11d451689f49e7b166c1758465065a04542298823040e11ac5148f471e7a28643208661085e298423a88d111ae23dc47d86830c12113441085c70de21cb42eb912b14b13d1e23382430026006c120905526f620141b1809711313cf62cd855d0d0210bc4938a1911b2415481a89a0949f119c5034a218ea20b9223ec4d908fa28842318362944311f4234847d0d861af446d84d9063a299c18089891472277441180130036293c5138f230b36025c56589af208241545108a0d1b5b10bc80a4a4f87be198c4118477119e235c82288fb1ac6297c56586810cb236b47a38a4e94bf166c79e866d14bd293e4dc9041149d3d1e3038a589e7f1d445184f3d8b0e454c528c5910b3629426fbcded01d237da26cc4d9082e208226ccf471e7e0b5479e83490d861af446d847d09b13d4e0f581f50c01136635e84230d6a15fc0a28a6b003611a47a9809509b23d5e1fb92f29ea70514030857f0026006c04e85110bad3d46219865d04253cfe23282d51e7a1b0c35e88db1e7e3d1e0a08f229e7f476c35e801b004a05142bf8f3f0382025426c4f3f8026006c0d484cb01393cf609a8f23848609042fb88051ee93a063058cc6857302c405989ec856f3c8c74082b91cde0adc7394f218cc642e2777c32108dd3b9e331865b08e6355446788d7015a411447d822b0d02039c2c381469dc30c8467e49f38162083a4c1cee113e625b419d89829dc325d451b833d13d53ac67238eb1082e091c12083fb07393ac6723845f08ba28644fa8a29140e090c120831f04be092c7cb4ded8cc637b2723c245048e1104215849d893a00aa71dc67f120e4e22712ceb11c4938b67168e3b1fc209dc72346138c263e7276fc24304823b8476f827f1dcd3ac61408f969d2338fc13b8fd69cff1d4422593309cf3081c2308f3e9c770a241398e3a8a0b10f40098245048200841aa8505266136b635e86b50486004c00d824101361c7c2fbc5f71b5a3ccc13b8f209cef269c4de845520b527ce19c834513e537f61218247236d372e22a89dc876b065c1da4d438c52471a555c9ab016a26da4e8c0130042036c41d89d292df1b0c35a881d1032112c3a942f993a20be47e0468f87b60f9450e45e7835e45822d6c6690b5a1a3a2dcc43726810fd61a58d4285d7091c1228205089a10aa0f6c96f05d627f206bc9f507ea3cf408a801300420cd423f80db040a037c77780d681bf2aac85e40d78026008406f82430036091c120835b06ca118c87e83cd01ae3c5c8bf8eb101363c842dc8af30f6248a206bc3650026008406d82430036090412580d722fe09d41478f5681af090c00982450036090401080d72776372c78f87b9124607b47a886971eb63d4c33c8a1488ff090c1208e6f1ce209d473a43f59e7a045435e86b50486004c00d8241074e0fd47378e711a1e0cd42f3827904ee11fc1b28e7f1bfa2f5c5798e910f6239e473b8e7b1b323a021fac1150026008406d844d022a004c01080db07ea081435e86b50d8a091c1d383350bce0d6c23180f09c5738ac23b4f3f888241a279ecf3d13e93c8e15c8f23056a3d1a15cc2bb05723c5279ed22301622702777c45d087e41a223fc45d08fe41a22f3c2431e5a090478a82432196004c00d82771c22357488a809b012e2f5c5798eef1e86136c0f88f3f1e7a01942f38ed70db6255285ec24304823cbe78b8f2f04e63cea555c24304822aac796509388c60c6a1dac369076942461ec8ea4878f118c1518317040a1124215837106e60f1c06180d30051422e217834107ca11ba844c0b501662dca6cfc3171b3e0c42842c31725c6041283ec017001a0372303c66d0996181a69ccd39045141ee6a990ab1fb541de331865b0c22405a82fc36b07de0e7a82ec65d0166355229bc4530642220a155c2ab0a6d413e2d59120a057182c812c5970d05405632c85910ac9402e0ca860d058d402608091da9ff3119c07f82309e1f119c7874fef864243427f4c82b23893eb6306867e9f0719c482691ef19e93df63068cc69ef302c496892889e0710cc0588f0327113dde9c882070ce245ec2e485350b02442438188209a17)))) (q (q (ReplayFast.packedGroup 6 0x244c76e86671ded32568fc8f8d0dda32540218edd09522374866891322923bdc75b82fd0775325664a8d5d038e32766b08ef6957301bc0228f18954f1bb413c82831e523d640228da31aba3e2477b89131ac223ac0e690831dba1dd41cb8e8505a232a23abc4db0a1a3dec3ab8f370dde09e47948da31f12128c7c8475780e21b3c8fc8d211f1a0ba43bd86eb03221c4c742892d1256248c841893d09521d5c76e872303e23e247ac83af14c30a3c7944a5f80e601dc2f247ed8fda0dcc1e7480b90524e5c3a08737103a202c20c871521ce1b1a52ec5c922f529461a59066949f11344104011802200340e04a39808a3b62514c6f90dc245f2513c20916de22d2503c46306924a845034a25a53e241c7be4a219c1a33a250ac46308320dc41b98b6f1ed1281e23182a30622098c2258a0716de082498b4a078896118c15188b5140742bc7b449fb8866154a4f8c3fd1f2527b621988cf11a241144378685039a084a4d7c463135d269e19089a686030c7418049e18c3e3b0a4eec42f13c127661038d46895700f425547c78d961f1a1e0c41f078111ee223847a85cb112c17245e787ee179a333c0430ccd27561758e8a939b149c51f49c9888e4e92273c4e7154d00ee1c3803a938f1b8452e49bd886a4d521bcc43906f126ee8f78c9c9373081c85b49b7807a2ae24d7d2e31b6126ae3368df8934f114c7e142a78ebe0a9a4d0c42f2545263e1fe91ce90270fdc409477f8c5e1dfa4c1c5ab0de2178c105820909aa032c01484b92191251629a85ab1a95245622e89148c37171c30d8f6a8f570814378412f88aa04ba3bfc44d02f620846c485df20b2086a3bccfdb1a0a354a32ad0230cfd15ae2258751237d11f618e89f506070c0c0f6c44b03d90bc620b891085db090c79c82411e560bb41788f4f1d7204d413b8e2088f7091c120839c88db19746aa43038422090c120830306cf3ce479582731e9d0c0e120824306ce0c0a234c24304820d9e40290ca8607090c12090bd01be0a1c13d8f128603090c120849b04e60a2471942f3905a11041088245048e0bcc6bf842a85e7084412182411e723cac13982751e9e11ec7ad42b984863ce2108ca6d05e6208c06b86c30d7a1ad4121824120b611048d891b3140e1db4514832b24a2097c8348f351e5a1de43bf847b1e663cc47ba85250e3d036e22a934f1ac5035e4c480a1804204546a180a101b641d406b88231406424c2268e5081af028451c82f301ae0d14536831d01b611340508f0d03db1d2499840d781ae036c7f880db089a04540108fc681bb418c79b40d781ba277406d80d7089a0bac06e904114a241d4056844f048e09046fb81ed08c627241f8839c83db28a406d80d720822944175844f14b219644fd855920aa064c4d040d793ea035c06e80db05d6113c22680a1022a4b54467904504223d3c69681ed06020c0c2cd8a5f08d22762108c0db05d6113c96a88cf208a035c2268021022a33dc06e9075015a1b0c35e821105720c0446d89dd06ce166c52f84699ac6289a1b3d2d5119e411410289dd0d0a235c47d88d510da02b4098868303a20d9c6b186f114c10d9e10e899285732354436824304823c547968a6d0b3609dc098421181ae037406d82eb014211a206ec0db05d6028408a846701ba07b67a78daf06c1037606d82eb1e7a293a06dc0db046e02846a181ed2126084406d82f303da090c1238367137a269c2cd866301ba0ae432a8e772092233c46b80e7208a23ec3428683031a182423689b91336358c4c789af07ee43f2236c243048a19b437891eb084615ac6b742e5848a090451042b9815a0bcc33180a103da26f42cd80db022a260c1228241057226dc225865919fe0b9494b8921124e1cb4073884b11b21e543aa8b251f3a26ba06ec367042204540508d4303da260c0098245048e0084236842d086226ac32a80dd1a1e39cc743847d08551956108843120ca26aa236c367022a02840f68983137a08444d382f30cc6166c0098e77202a412446788d511ae26dc073904510da23ec34281310d0606340e880810c12263c0fe83f7135e358c4dc86f1083a19546b2846d10410d9e10882f306ce27e44ee436784220bcc08a80a103da260c1228241015a02cc058850506ce2752282c43308aa198c56584750236375a108c2f3014207b412282411366273451b86630b36141494289eb0896084405680b31e7e0b92108c0a105e6198c0f68a370b3626cc94289eb0896196c340891d10de091c1208215042210dc0af83a3142114160508d4303da424a1b3c9c70896288206dc9c101b60bcc08a80a103da260c1b3905b21ca28e21b3ce7f1471036e05081ed022a260c009802120ca0d8406d8e73016227d2179cd4314cd07b60508d43022a004c120802103da0bcc06d85050f560ae478683670b2229621b3ce73048239bc1218e711cf61eec1b347ab83da090417981150026008406d8cf08a0b0454009802101b609044dd8055142a27c405883f5849639ba179c44b07e907b608a81ed105227420f6c0a11a8612741798cf101ae045412182b914b239c40f68505146626ec02a89f1144a4ce450a83d919f9141608a82431ce207b473985911cf61eac74182f1140d0bce24e80d70142350c67882b90a0a29645038d111a1a2704191865d087234744a2886f111216444688a3305e6) (ReplayFast.packedGroup 6 0x16c7c286ed1dba3e040fb8e1f0a0204847a68d7d05223ca40298e67050a3bdc79b80791e3107de7c081f71e5208f47b8805b1f0a1bb417786d102423d341478f59098223c4499871304f23cdc8fc8f8d0ef61e047bd859f1f11130602d8f850dda011c0908f4d12263bdc75f8d5d0a3204d41eacf7b09ce3ada11ec1f71e52016c7c281211e9a011c284823d07aa0a3c7ac43d580e2026c09a809d04f23cdc8fc90b312ba01847a942ef808e04847a6805b1f0a136c27584fd1ee23dec11ec0710282026a0fbcf8102423d3402d8f8503ee13ac27e8f7119863dea0fbcf8102423d340fb8f711986142417741f782423d346d18f890dce35c474281f7008e095c157805b1f0a08f47bd87870dda1b2c389892d126a1a6a177c1211e9a368c3738d71224242aa11ec05b1f0a1bb437381211e9a35c474280471dba14640a081370df6026c75b8f3700da08f46648ef683ef14fc2a290ab0a323dea090c05b1f0a048428b8f710dda07dc2f082ef1f0213ac1ea85191ef61e4428d84c087ab0f54177c2ef1d6e048403584ff1e52014c02d86cd1f0907de02d8f8509fe3ca4029812105de3adc03581f70d9b14742d1c2950e45146e47889330f1a3e420fbc05b1f0a04841ea85191ef61e4428b8f711f0213ac37682ef1d6e13fc79480530a363e443668713125643346938ef71aba07ac4a981f68a373e1414a8f5887ab13fc79485171ee2016c7c28f8109d60bbc75b812100d61b9c0298f910d9a204475f8259013a3bdc1bb81c707a9145e09084ff1e521b9c02d8f851afa29ac38581f68243048470f44ff80b60a2c7c242ef80b63e14177842785163ca2177c6e700a6039c18e805b1f0a35f40908e1f084e01bc6838e951ee21c140318f8d09fe136c8c0889f11da3a1449f83af05de3e2227fd0ab0df637a4919442780b63e140fbc27f1e6d048602d82971f09016e6be84ff1e9a016c7b8873b1c3e35fc6be873b1c3e01f44ad842680b713fc7a6805b1d6e3b740908f7b1f9e145c742803503ee340c8558e1f084f0a2479441f79f9e3a1405281190a2e1b7c29f85571f123a8442d893d10660bbc7c6412180b63adc03184ff1e9a1b7c76e858702421bcc37c851b03ee340c29f85a31e6e09cc79490c1138e1c7c21382af06ee1dbc7c48f910d3a1a6c49b894a8b47340c02385a283ef3b7427f8f4d00b63adc03181210a36387c274827d1e6e07dc404875d85263d620fbc05b09fe161c0a58e1f1e9a3adc0908edd1afa3e040eb828914fe3ca40fb80531e35146e25f8d7d09b6147c28d8e1f1f0200bc13e81d71e6e022c42890cd0986179403c91351f963d641438f288de7016c2c388008b471d748eb814923ae01bc37f82430eca02741fb8e4d03f113fe02d86df1afa13fc28d85a30de6387c39d91e68de73b7402d84ff0b463dec75b802f023e1bcc7b884e923ba146c36f88090e3e3d643d38d470e633b947c646f39afa1bf44048f5905020a3479b92a71e51168e4048f590b46387c69486ff0da70a0479b45a38a3618bc45044ff80b63adc36f8edd1afa3e0427f8e1f0e76011c28f8d03122e3dc47c6849300c61bcc2c18fcf0dc605047428f37013600d4052823d00da3bdc2f28151108d160e6be873b0dbe147c8f344ff9f02016c76e802f03ae160c276ceb70dbe13fc3dd8fcf0a2e20cc68b8e851f1a3dc42768efa89ff3adc02b80811ef6398c27f808b10aa240c3698f711a2e1dbc3dc85a30cf23e52369c0570116214486690e11dca3cdc8978f8c8b073b747c081d7005e016c75b80570102160c77b807b00f23dc479b84ed0da6398c89946d38dbe3f3c28b88331d0a3bec7c645839dba3e040eb802f00b602040c681f71f02049479485070ac709dc79b45079d6e015c04086ff00fa34a47b885e51cc613b48b34125801a02047c08eb71b723a1408b812500fe180c2f286ff150634a40a241259b72356c37e85071f8a34a4538856280b73b74092800d00e601ac03b80751dee387c7b88f37039205440178d2d1e5209f47a68ebb262a160c7c08a5f09da016c47490dc8b07003498a83771d760abc6ad8f890a36200c8558a291f223e5429f8f8d0da61dcc0b49151126e21ca092cd4b1e52014c0928f810a3642ac7c885831e9a35f47e58f3704f609f470f872399de3d622c1c53f1ab628a475d8803262a3e247c682af1f2a0ddc36987230ee61cc49dc8938824b35f46a58f2912b63dc47e58f3700a63b746b78e1f005e075c2768d9b1e9a3aec98a858300b736e4742805b1afa0a040458f59022a04946ce8efd1ef5256e029850712b61bc47e24d9b9a963ca46b78e1f1afa3f2c6bfc27d1e6d35be6be8fcb1e6e014c28f8af3013a271c7a683fd1ac309ec7ac4d4b9a5a3cdc6b0914f1e9a352c1448e1f008e026a6a5d14f1e9a147c6a54d6182064e326a5c2891c3d34366868f589a5b09cc7a68af31a59351e0ed81d51f02175476e4af380d604d45794d2d84ee387a687c8091eb134364048f80992b0a6470f47c7a3f23e343758f59051e3ca46d18f890ee21f1c28e85110a463d9c7b88f7b098b131477947c7851e3ca46d18f8909b647e47c687570a324f0468287811ef63a14157892d0a8a24d43e347579f021c3c26d8f670eae3dc429486ed02822a9c79b91f91f1a32547ac828f1e52368c7c48781125a24ac84190cd0952)) (q (ReplayFast.packedGroup 6 0x3d64692911509e23e0201dc02f1ece149436e8f890a8e0aec02d803b1e99016e292802f1ece22841fb8f590702093201dc2bb005e3d9c2a3803d25b2218444d803b1f21001601f8e85005e3d9c6be8ebd1e521b6c03790b10dfe1d940188edd229e0c3c7a68f8d000a3dec29286dd1f12151c2fa893b215212aa002c2b5005e3d9c0938783000a3dc48508513224a45c201fc02f1ece35f475e8f290db601bc85886ff0eca118c1d380311dba010402d803f229e0c3c183813310ba2f5c8eb80971ee2136c29381a11f023bdc033806280b714946a2403f9d6e010403786ff0eca00c47bd803f00b63dc48508513013a0fdc8b1405b9dee017c0178f671afa3af479486db0dfe1d941d3806f00623b7425f84dd00c63e042938cef00b5018e2f2895480b735f475e8f2900623b747ac805b1f2100fe020802f1ece35f475e8f290db61bfc3b2806f00623b7489a8f59214e3dc426e803f1a45016e0178f6709ba344c01fc8dd050e43347a6914923f23e32018c6ff048600bc01885e1007e387c4e6806f0eca010c8508f812162118c2f281e70cce1ddc520904d0c96175a01fc03f1ef600bc7b38d7d010200cc27a80631dee016402d8f290eb629947ac80751f22073c73186d70116214c84184a70a82150c7c483af1d09016e01f8f7b051a016c7ac40638dfe018a01fc0310dfe00fc70f81250a42142c0908f80824b00fc70f86ff024a3e041168f290eb635641448f58845b0a346874125807e387c01885e112ba1bfc090c5e500c744d40318dde807f00c42f089cd0a4a42847c083d30bc900c6018803f0242387c2928e48824300bc7b391351dee028c47190a310123e0427c81d10c29028e0178f6710123e0468a8f90807f00bc7b380310eb63ca401f91351dee028c70f8e4909b6144c7b88067098623ac84186051f21028e018875b1e523dec02dc02f1ece13d401f91351dee20144048f951f0219e47c881d120f100c637f8f590062387c0908eb701463dec731805b005e3d9c27a8057006634846ef8f711dee073c8b340a3814600c470f8f590dfe0a341498f291ab23d32090c0311c3e3d6402d938c814700c470f8f5901463dc402d8d208147136c0178f670062387c0198f590dfe12fc02e80a3271a42c46ef826b1d6e3bdc94581cf0242398c8b341218a4207f43018b1115ea03a42d88a82814700c470f80639eb2016e6be828d05263ca47a6804f1d764c5417d839120ad00c6121806f008642c4174803107a6054c33384db0a2600a408a80f51ee2028c75b806322b2130a018c06f21620ba437f876508c635f475e8f29139a3e040218f5904863bdc76483cf03a60dc401480a30062136c29285131ef63dc4033805b1d6e453c1438f4c80b700bc7b384c311d623b4477908310ce428c68c80ef0b22185a018c043048601bc37f876506e200a48588d7d1d7a3ca44e68f81005e3d9c8eb809d01ea28540188f71224a4282018c4bf09be180c63c824b184d00be6be802f00a200c470f81251ee2016c7c286df0baa147c6818f811f22048479b86ff1d7a1b8c724806f04da1d947948f7b1eb202741e984991dea0e0c27285e518f10486017805b1f0a17547c080311c3e147c0928f7104ba01a437b83d31dee17940908f4d15e6362c2c18687114207c42648f5911e60eac3e14121805e016c7c282731e521d6c6b0405b8062387c02d8519024a08b40908f2905163d3411e8e6d1e6d08f60909062845b048479480311c3e016c1458f4d005e01440358279026a3cdc04b81f10f8d04867c8805b09b604947b886ed0062387c28e8f8102423bdc48988f1126614647bd878d0c321e447c485a11e99048637380311c3e016c26d81251ee21bb401780511afa054c03681e7129e028c0908f37012e095c12c8399022a2acc1c8842b078a08b46c88eb705d2456a090c02f050604847ac41258062387c6be873b0a12016c7c24031805e08f47c280311e521d6c7ac8d7d00a2049477b8f1b0da50496017823d1f0a17547c080311e521d6c7ac81db010235f40c681fd05023cdc5328075024a0a261498f4c8063158c017823d1f0a17547c0828d1eb200c489a8ef703a20a247a6914f0a0e13b211ec23d005e016c27585151f020a1479b82cf1ee21bb426d86e705de1d6403c8f5912ae3bda275c2851e6e0b3c02d870f010200bc2ea852e85df0bbc14b8f4c85df00bc0288d7d05320a447ac8f191e510b3e6be92a9047b0a4479441f7852e40ec7a6405b805e016c7ac81211e520a4413c8e1f1c923cda090c6e70eb1016e017805105320a3c1418e1f1e523cdc51c86e703020962017c05b1f0a04847a6802f1eb207dc14c828f0506387c7948f37008e28e4373825704b201bc1678a45274a36420fbc02f1eb207dc02d8f850a3a3252029c6ed05de3dc2017c1f702423d3402d8f851dba35f411e8f3709d6387c27e802f1e52014c3738f0525523c646b882571ee201d403c8e85059213bc75b8ef71c82045c0e4873089fb08f479b81f709d6387c02d82911f0913ae023851d03ea3b6211ec05b1f0a418c02981211e9a356c373825703ee016c7c282851c3e14748969147215507de02d8f851afa07dc70f823d1ee213ac79492a9050a3cda275c05b1f0a07dc260c2911c3d0bbe37786eb1e6e3e3403e903a847b07dc70f805b1f0a08f414c8f58847b) (q (ReplayFast.packedGroup 6 0x9ac1568e54806700bc7b380051f0a1b3c6be803b1c3e00cc14b8299050a0a447a68f591e6e3ca401e80531ef6003c7c480570e2624b484183bd0eea14fc742804b05a204fc9828f1880af35f40028f85052e3d3414c8f59050a3cdc1488f29001e3e243c287711f2a3e340fb82ff23fa003435183b707723c1477f400f8dca0b4c6ad8255001e00341c9838d230e429435b82ad1caa09a2029c0051f0a0a4479482851e6e0a5c7a680530ef61e1c7c68f8903ee00346ad405380ae3dc40028f85052e3d3401e802f1ece00cc36781911de63a1449680532106059c7c44057800a3e1414c8f59052e3d3401e82911e520a1479b802f1ece1b3c6be807d1a7607dc16b8f8d14aa3a12029c0051f0a0a441d78f28807b00140298f84807700f47b8803b1e6e00147c2802f1ece016c794828b051e3d347ac91f91bea3e34742805d1f0207d48cb88a100ad017601d8f37000a3e1402d8f29051e3d647248edd05163d348fc8f8d007a3dc4376802f1ece12a446e90cd1226452477b8eb703d620f202dc03d1ee200ec79b806f000a3e14017804500b63d3414a85a31eb239242ef405b8df601140028f85005e3d9c8fc8df5124a05047c68e8500af3adc7bd877b132d010e14585a3008a3ca201ec03d1e9a010c01d8f3712ba01bc8b291250139010e0028f85008a109a01ec03b1e6e25742f0870b216601bc121802f1ece00147c286cf1bea0b9c8b28d211d6e0e9c7e880391f0200f476e8043008a3ca41478f5921023bdc02f8954808701bc1218ed9005206bc1b8815c807b010c1e9802902ae180201ccdf51a423f4417d82e922ca1c2c1738eb712ba01bc12180051f0a28fc2f98edd1dee054402f80391eb217c41b88029008a298201ccdf51d0a02940178f67007212446be8ab9225a3ca408a823b107d00ee0028f85005e3d9c377803b1e5209fc7a68da31f223e2401e8f71198600fe2518f7a807b00bc7b3803b1e5200147c2827f1e9a368c7c4803d1d0a1dd446e90cd008a0a0c7ac8ebf1dee1bbc4898f81225a465c0a083d4807b00ec79480051f0a0a0c7ac827f1e9a00bc7b3803d147a04ec7b88aa71f0100f60028f851f6204ec13f8f4c8077001413c8f8480631afc3a94005805e3d9c0028f370062387c01f803d1e5209cc7a680571dba00ec0f8805b12b2027c450807102763dec7b88e8521c244a4692405b800a3cdc01e8f2904e63d340188e1f00ae3b7401d81f1007e00bc7b385250a263dec7b890e111d636648418f891a32349429f8e850276063a01dc03d00763ca202bc03f007a3ca40178f670e42238c4a68f91070e1a7201ec0571f02202401e40598b3a3e3201ec0311c3e015c7c08ecb1dee016476e8151005e3d9c01e803f1eb2072c71e8f9080b300c470f80571f023b2c77b8527218200fc0028f370eb607cc7ac83d1013e0eac59183eb04f632341a98f4c80af00c470f80571ee24304120803f000a3cdc0178f670c12016c76e875b00b23e442f086030dae437403681530cce23ac5b7908300b9016e0188e1f00ae3dc401f80051e6e00bc02d8f6680bb3b8c742405b92163e4202ccf59000a3cdc0188e1f00ae3dc437b90c1138e110c01f89571dee1aac3bb91ad1ae9015e4e390c10dc2090485086fd0a261c7c3e782a6807f00c470f802f1ece136c01f8f8109e2137c7bd8f710dfa015c79486e11f6216dc38f40578062387c0178f67007e3e0426f8f7109e23dec3ef8e8509b61bf436e8f890a8e001479b827305763d340a08bd700863e4476e8387049900fe26d80311c3e00fc794804500ae3dc403886fd215a027202bc0051e6e20247ac80311c3e00fc7948ecb1dee0eac03290c1055e011437084db005e3d9c26e86f71ef620cc09b8f8d0d0e098444e893504f63d346dc88031b463a147ca8f890a8e1b543b99150807f202401dcf59000a09d479b4031807618240188f59000a3cdc01782771e521d6c2ef403b9a1a00c63698005800a387c01f8f2900b600fc794803b000a387c0188edd226a028c77b88e31f22054443a87e6807f00fc0028e1f1afa015c7a68123023a3a1475b804b00ea3a5a02bc03f000a387c8a78db91d6e045c742403f807e00ec0028e1f005e3d9c0188edd007a1bfc02c914f1d6e015c02e885310ae420c85180a31eb20a347948d5909b614842858f811ee21b247728ef71b923e3202ec02f1ece022c26d84f91ab23e041168f2880b70a347ac40598076001470f802f1ece00c476e803d1e9a016c75b805700b2239c42c808b052613e4686405980b23d3202dc03f0076001470f802f1ece00c476e803d0ada3dc4271805d0116214c8418059800a387c051875c807f001470f8f7b00b200fc7ac828900623b740178f67000a387c7bd84f500b200fc7ac828d1e5200ec01e914f1b723adc74280570a86022c4db885280b33dec70f81291cc6453c7a6403f800a387c89a8ef700b200bc7b384f5007600c476e803d0116214c8418d131f2100ee0028e1f00623b740ea81c91eb244d477b4005805e3d9c0188edd007a1bfc6be8ebd00de1d9479490b105d200fc74280051d6e029401d8f7b0a86046c02d8f4d23f23e3403180bb05763e2446f84db0a2626d47b840638a861b6c430885f1276238436c8d251f12136c46f405b9d6e3a147bd802f1ece150c18e82b525b2052442f828711c2) (ReplayFast.packedGroup 6 0x19642ac407187fa3a62032c42f01b50026032808b0012208c3a392ab01ae0d641ab8351063a49ac40e842d00e201f2045d39700c901f651889b313d6018c4fe8a111a3a0a8403ac24b234101c673f8a59138227d450c806787ca36a2032c2110011016e05c8de31a390166067867102023a7a00ec5ab019e4482004c05905e6016c004841d029e2082004c01d1056035c00e805900b6019403882470d7a1ad4362835d00ea03c409d8817209e090c83a81410d86090423f806314b200246818e371b82409c033809513390026004850f1cc101d606b813b026a01c40a086c30d7a1ad420b88db0afe29ac85f868c80e3035c122824709b24d32032c059003a035c02d81350276120440281410d861af435a86c5048e01c4172912106ba019440b814f01e2236c2bf40719a86035c1208243028237045368a5900cf163c533405d900a17da02dcf23003b016406b86bd0d6a00740a0813b00b61c7c28f90bf12dd016e02e805a80cb1af435a814f14d642fa02dc2411e55007612082430039016606b882900b2019409d805b2455019683a805980ca33c406b813b00b1019601080d706ae004c071806f06a2019c03289ac80df20a4743406781ae0d5c1a8806513c602e44ff405d80ba0ae2032c82901ae090c1208f391e560bb413c8f8f0f4e3e1a031c9eb136602e4518405d84f23e1a02dc24304821ecc3d880991cba3e8c1428fd280b3090c120801d0f7217da02bc3df07d6264a029d0ed0f7a380a027c631275100e6050896907ae0fdc414897113a2114424e896d1b524e644bc402f8486090424d83011d21001e00380570b8e19b430e80392226001c1a8805322464674017823724f60d2c1a78351063a202c791804e8073014c336802f24f6001c1a5834f06a20c7430e82370ece1fac3fd8059009e00e43df4059800e1ed49cb40538c3a20a440a402f800e0d2c1a78351046e0bf4017805300af1ec49cb4053848236ac30e831d0de220a4027d26b014220544ba896912f225b41eb8dcb19f900be01d802f0d7e338c3b4403f9a0a066a017c61d021e00bc2b9803b0cda00fc89187eb0d8e18742e3904b0bae440c25d892e807f18742fd880a805f043c084861d046e171c33685fd23d61fcc8258ceb2135001e3b3803b0cda00bc0818006805f171c30e8315007e459401791ea807f0c5430e87f308c6448c18b8f9b0782106c214803e8077171c30e866d09a61d2a003c10f021200ec0038ceb2095010e3ea88051e9e388413e8f38807f439c07887191021001e30e80070fe600ec40540078cda043c30e8237000e15b48f5909b2095001e3b3803f0cda010c0298007021e08dc2e3861d0cda42ac02b9123009e17fa02bd09b0bbd013e01d861d0bf6177c0278dd3033a4c548f987c080a719b429a86f1094a15ea003c03f046e19b4021809f0c3a001c88c912321961ffc7ba40078076374c10480068087171c30e91650e9636da003c1090076187402180072095010e2e3803d8cda010a01dc2370ece171c30e866d004a006c009824325c626bc18a84170846113c22f81030de200ec01f803d0376010e89185750bfd00f61208fdb0d1e00f201fc61d0cda132c38e8d3723d6199c825403d8d6a004c122801b0482026c25e8d2f13a60b74556896d12ea25a46d489788077171c33685690cad00e62e392a5135500ce5d5904a805f45941e44027848200a41548ab31d8e09b2007c15100be20e2006c05f014a20fa002c02f1ece00147c2800d09b6138427984fb09ee3dc47bd8e1f1f02003c7a6803919860372007c0051f0a00bc7b3800d09f6387c2708f7100e213dc7c084db0085003601980051f0a00bc0068f89004e3e340078e1f007a1df43bd8f4d1ef6148c3ab400f80763cdc0028f851afa0a5c14c82911e9a3d640078f28807b00347c4803b1e6e00cc0028f85005e3d9c037803d1e520a2c1478f4d1eb21d5c288852303ea3dc47bd89231d0a34944cb88dd1d6e433417e91810776019c77b403d801a3e2401d8f3700de00cc0138f8d000a3e146be8da3075e1b9402290b51e9a3a1412c8e9505b20b3414a870b1eb23dc48f88e55113e36441858eb6807700147c2828504f209fc70f8f291b463d32013c0051f0a009c7a6803b1e6e0a1413c8e1f1b463ca201dc0271e9a00147c28d7d0076003c8fc84c11e51009e0028f851afa0a5c13f828b052a387c79b8f291eb2011416c826e801b00147c2802f1ece00347a6829704fe0a2c14a87891c3e3cdc7948f59007a3a1433a80271d6e0c3c7c6403d9f2201bc01980051f0a00bc7b38d7d05ae09bc7c686eb007a3dc4286803e807b00147c286eb006600f47bd8523027a3e040e381eb193900f60028f850dd600bc2628f66801b00cc0178f67000a3e14367800d1e6e0a1413c82831c3e3ca47ac8757008a07d4288852312323dc47bd8eb70f0e1504273899711d63a1484182d1221a12ac1cb8edc801b00cc0178f67000a3e14367803b001a00f479482911c3e1d5c03791f903ea248c2918f8d1d0a3dec3b88190801b00cc01d802f1ece00147c286cf1afa003481d8f8d0dd61dc478c804b1d0a258c3ba403b800a3e147ac87c7192900360028f85005e3d9c6be8017001a01d4037807d1d6e387c7b882991eb23c1401d82d105923a1472080590ee900ee782825304ae0e3435686af214a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270c14b82a724d629ba153c44d0b0e166c4ef8a5b131604040a742999ad2285a12cc33b08ee40d41f38258852f124c24b86610bde242444b939b04ad0a56011821a83ef0fc40fb429186b21f92147ca69009f1cac0278a3a851b0d4c82142898a6a3ab42e3820b04120a240d684d523d50a2601c801309721762141c4b9002509fe0cc8d63091617ba137c7f303e5013e121804f14b5090e3148e56809f20ac76d85b30b6a013c1218a47130a09bc93a89be827b112481f80c308f2034c09e426f8b1a09ba121d27504fe14fc14186090512090c3108a6284871994121848b219d0a2629f82830c66268a13fc27f1386277c02784910926275483a9255036e119423380ad14962824515858b065e0a244fb91e90186262c14589a307c20214098886910d621b447b88f511aa1234281878508ed0a2e0b5811685131cbc218922d1cd222ba13fc27f050e3fa44b54287905619ac8bc428588660f9c8c28d2a8507296c4e1804f1496162c13783a513150a061a28fbc84ff164c137427789963b046e191370b9a173c3d1857101be12d4050427591f21542139c66b0d2909be24884951f6a19742a54261895a36343a68d81027d096650d84451455095e1148455147509361968fbc8237080c24b84950c92225c445822b02360852123c0950289091604a81fa8487125c24981950bdd09061b5930a847b35b4309422d8dfe006a025c2a308320dc416f8a510096004a108c32f104a2b2a0ffc535089a4e4468582050cae297407882ab0b96006c05192f1235e135c00941f786d63e4a0fac90714190026102800883e719b4102861d0b8e17f4004c4d51d5a14f400441f1892a125c46441ed95a6175c2af85c90e7a006a0f5c44d21e5079e09b8879015507260b58136837719ac08e8234836710fc7b9419d865a18ea0cdc44d1b6906465f681951995063e20f906c826704cc8e640338e4e006a004c0090065062e004880a82cf00247c1415d8012289a0abc0091441054e0048982829f00247bb414d8012393209fc0090e0504f60048f0e827700241e3413980120f2a09bc0091349032e00480ca826b00242bb41298012389a092c00903fd048e0048e18824300243d2411d8012383208bc0091b9904260048dfa820b00246cb40f18012383a06fc0090ebd03760048dee81b700246f540d7801226e2051c0091ba502860048da4813700240824099801233d204bc0091a7901a60048d3480c700243f84057801206ca01cc00919d500be0048ce28053002439c402380122eaa010c00916dd006e00486c6802700a4004c0d700720084004824304820d7c00d87a30132008c02b801308fa028419b8a3680470084004824304820d7c00d87a3012e1b0c35e8247079a118c3b6401b812e00e40048243048a091c00d8313079a018c0098e4700ad006e004802300c6037a009c009048609041af80211006025c01c8013003600bc8008fa51fae401c04e851f0a26136c7fd80db0e4201a4894913080470024121824126f6025c6fe845f0045025e004824304820d7c3fb802080c7002423e80dd055e3ac201cc0630142035c01c40638012025c078806301360024121824101ae0d7c01086bd0d6a091400d8a11242228cc08480950dea1c7c51787ad0f6e0b7c4f5824b1e3a162451885351c0a04cc05141098012090c1208139005e38b4834868f0706118c06e8e2481e3018c12080d7048e0e72031c4170012391c04d82430482035c1af8021048e1fdc1e680090486090406b835f00421af435a88290e3e0254031409b8132026a06ec0a113fa0c7c23e40d7801211a401040a1866611f2010c0210012090c120821106cd018e004802f08f61a3a012c3eb1b51008e3478f2e8043008c012801b0042004c04e86b500264e643178fb880470094050800903da3ac4011897513d6008404a871d25562654508824b1dbe058c93589b2804b028400481ed1d62008c4ba8021002600940318095255649ac0c54063801207b4758802313d6008412180130036091c120809d12b20f4c0388a11049600e418f89fd21fa1a3c78b40238012008c0f680630073002406f402380421ad4009802303e207d492a8039012a4cec7dc402380460082031c33313e9008e00d8013013a1c7400482430482432a010c00903da3ac405082430482018c010897512ce03c41f58899005e350c38e880912fe25dc30880d68043018c00481ed1d62350c4fa80231466265406e8021063e27f495589950026009412084011422118c12582eb1366062c0b18ed481bb002475882471d3200bc1f48a10804700240f680631a8627d412182410666226438e80230042266452180891c21008e00482471d3200bc1f583e51321008612082430012226495a81ed13ea004c010880924d6035c33c80230b7e1ebc07180a281af002412182411c85018e00481ed13ea02844c4824104860024031889901ba035c3d780a281af002406e814c80c700240f692ab01ae48944fa939900123ac4121824106662844031824b1bfe09f474440f180123ac44ba833312d9037600481ed002600849cc926b01c5035e00481ed00260084912939901c5015e02b80d71439036e004824304823e9c7ec82751ff9035e1f18994817707340eb8e0a8147002412082b6813702844ba40998012025e1818eb0811742e4823903480fb) (ReplayFast.packedGroup 6 0xcb462e409b88ce0a8c22483f902d60a6404d8109255e41320b5c16b08f110fe19c833d196d10a660e83451865109e2138c49068a316a213c32d066232da211c437042910462c890e8881f14144fc4409920e3ed20e2c06d03890fee0438cca87f311243e543d587fe41c21e9c3ff090509061a383f88253110c948812904810f3e1e780b501662db21e7cc2b01622e721e6c59b20c10f2e2288c9e809f11545fd400f809e003a006c04f0019002e027800a8793112402443c7810a4d6a1e2c88710da0f060428598877b01842e580a2877718c42d641678892059a1dcc45318b90ede299807b0b090ebe1a582a30892119c10387451b4e45340348de721090eae073810d020e04b40118dc481b3036417d42f7865a114c15082f719d90e966f3830d03810e6622985b886ab166c2c88cd2843f20dc1aa8ea8824f0f846d0411993f2141408c8127252d06ee923826900f2314a024c21f08f20124054c465037602a48cd4397812e012a145c0c305150e46396805a86cf18dc32092ff0bbe1cb4895435f854e053a16bc447128602840a740c5a4aa05ac83a81b70532031408442d1865e114c31d42c98b1e084201fc03f04a50a3e8108cfe84ff0d1c1fd90e284eb20dc99e411b815a3552027c2c914de013c4d1882906cd013e16b8a6307220b245378275009e0a3c32d8201092e1254317811b1496182c49888291be5046e13f82d707220b24537804f273628ec219811b04ea0a3c32d8201092e12542d782d11196220448d82150d0202b4093898b012a27ba13fc2d714c60e441648a6f009e4e6c51d8433023609d4147865b0402125c24a827f0c1a182c4d18a4b05a2232c467847508a611445048ddb14550b4641482d085af013c9cd8a3b0866046c13a828f046e282422982d7060e377216bd39b1476046c11b832714110b26027939b147610cc13a828f0cb60b24504832f08a611d46ee88d111ae057c43788fb042a02b4825839114c633fc13f863b1d02296c30485872176292a164c237023509fe027843304ea0a3c32d8201092e125449884110aa5046e08d89de84af24740f8c86f060e40da08dc1f1009e4aac50d8437023609d4147939b20960d7c40e8a3b02be112c22a8ddd067627da0f8c11b051e198c13a804f0cb607c4825882902be29bc1099283051e12442cd858f13160a0c52d41f1809e10cc164411b84fe0a3c3318275009e196c1008497092a4e6c16b864903e2225c46c888b123a1a0451d8a6304ae10cc22a90cf08e640dc305818d0236268c1eb815f149609144c542d784fe09d4027828f0cb61044531860b05ae402c4d142d7881210449cd828f0cc609d40278a3b14960b444148a6f05ae296c6c4906502be27dc1998ddc85af09d414782d70e5e1cb44fb839388962082168d39b1476104413a804f092220749558dd90896286c25689f714b60f9467d427f94c6013c147865b04ea0b44331867f1236241435484970d4a1a7c249827f0bda1f844a889490fa235ea122c62d04890e46147866114c50a46230829084eb4e6c13a8a3a871b189c3e78d1b07fa00bc3f7880e84eb0a3c4128823009e196c248849514de4e5c9cc8fe50e5a296c4fb80b904ea34721b3c04f051e196c248849514de4e5c95593991fca1cb450d8a5b13ee4a7c05c827584ea221a1afca6f1032187418ac18b0e821cdc187c7ef0fd6006a185c0ad0e5a413a183c15f20950c0e3969396860302b467842ff905a22da17ec4330332199469c42fb8a6a35e2179c74f10410bbe30f8288849b114c12642ed8cde08142d285350c0e195c72f85cf014101de2dd90ba809f013c03b8a6885d716946c6407780ee270a06ac0c501aa004a173c13720e90b9626a8ec080ef01dc3049225134618340198a6285b312b49c885a503da13349ca42d78922125432c858f1e2233fa019c44d104208142e381f300763ab495287eb00650ae62eb92a5097902f608082331d3e06dc05e805680ef270c03b82b885a3125c24a82030cc624c215cc2b914b61eac53142cf8cde171c410861d0aa90b264168a3a857349ac226804f09221254348882314d229bc32c858f10421cb42a488f71ea90a0e3788153041608246b580fd05050ade081815280ef01dc4e141ab904a127a0d0c1a1035604da156d25520ea02f40db828a81f303e415642b5a5220964156c0f3002509fe24b849304fd0a66233809b04610a5e92a9075036e0a5a03bd22500ed0a5e062828a80ef01dc4d141e784b21194118904d0362193409b81e70529096607c928a80ef0a5c0ca80771352065c4d88465109901de1478297032a065c9cd8299055606540cb82b507ce1984156865900ee275c935925713b617744b54077831a096403b823084b319840ca8197056a0ab432c84651446495c12c42b59ad206344e58a0f00ee482a14cc18d139e287c2328b3880ef113492a8077013109661028197031a1134410926b04b225cc4bd84651a160a6212cc205031a0ad4685875104b217746518465053319c4153823084b3073c1f382990b360d143418921124e21b446c813104b202b40c389e6856b294c6b485dd07ce284a153c2a722f50ab621783e7092e125432a840f082224c203bc0770922124c7ae85d51ed90a5e14b89c30557208c34842a78b96028214bc28f0cc2124c24b85ef1092247c33f86590d06)) (q (ReplayFast.packedGroup 6 0x455c29d87010ed908f611e8fa91fba09e4807427b84fa4ca4149827a8387070c7038e1303b2386a072cb3b01ca41f48d3427b84f638d2272c7290ed90b8e17186e505b9137e84688030fee1bfc7d5860289bb18947b544db8996188c8ae44d9958a134e4128ada89a3208c9a844c98b8e18742eb44c58b2232ca24bc41f092d130e3aa9362808f14a4023852e84ef16bc8a58276807700ec260c66d096912ee33784b58c3a1f3c2e392ff094e11ec268874a895711445ed41bd865a06f2254c4510b71046632d8118894f18742e3844b20962084832911a872732cc63a8a0d172d0ae62c883ce84ef16bc265866d04ee015c083937c851314f401c85da807700ec30e866d0512132c9af8392851319b401d84a90c3a171c01984a70512412c225882102fe0ae2254c61d22461fac1c9c47b0725129e30e84a38b8e3d7a240c4a303521202251c61d0b8e3d7c240c44b0901127e10492d685e7112c17941138892004c0e7811284fb393c7f3827d1ffd1276331928e89370cb41a28b128933166c2c88cb0892f201c1cf44958ff60e7a249c48309232cac1ec8b1e807b02842e7803c8917165c2c88cc4890f1c5c38d801a89070f841f38c6a8903121c410874f0e7e0c3a23fc597246d11f67598ec088d30cfc592443f8b224a5a0cec42f033906b62178a48834706b40d144298b3631fa0e7c0c3039d109e3a48a50881f0dc49a640338c3a00ca1fdc25f186d068e0d1801284ef16bc13b43cf8cc6213c6f64155905a0442018c155149e1ac401843cda736044212dc25b149d0e963388f2701ad0446088921b07490f1640c91ff077f1cf403143bd87ce058c39943a5874a090c08843bba08a10bc1f38d76874b337c0888cb924ea2b5c41583bb074a19a49258b48874b33541a28ba9199602cc1e28fb483d719741424111822233720b5cff50d22293c3ce81ea822304440b583a50757208c99d43a595ae04440b582ab074a0f3c0708cb919aa2ea461a85911f6a0ce473d88870b5e21b41fd8130874b05ac088837d90463f920b5c111197205ac1d583a50e8e2b5c1be87e8874b0eac1d2816b1972044456b8eab18ba2ea47a38c34875705ac7f88110874b04449c9816a86eb20a47f2416b82222b5c0b5882906ea03841e78e8686eb49ac088416b82221d242258cb915ae3fcc1ba816b14a20df60568ba913f22fea0b5cff306ea2ea45fd816b081d0dd684c8cd51752093462e428b915210bc22982a106fa4d5a088c11119b9073e06980128223337c14c828b02222b5c65c81cf186a0d142cd8ba90cb6103c4a08f0317f6039c94883ca839f0a640e7906519aa2ea4140804f1bb60f2a0e7d065039d0a662348cb88517337c56b8111051632e414c877f06e90d5611b8bfa85170a2c088844d02f6061431788212222172410d85df0e9e172c07883bd077e028c759417982f20ff497f8e3904350a2e0888ad706aa337c2cd83a505161dfc66a43a59972109c61a8267052e33521aacad7085204440bb828b20823352145c65922821a0448d904517f637b462e4177a4aa05dc145907482b31284246411199ba2b5c0888299197211a40ac8cdf0b3630d41aa9141250a2ea21afc65b1e050d562348c35046e0ee496a88d110de4a245d4415995ae0eac0888cb9074a337c56b829902b22d2483a80ad009e11342348ad7053230d496a88cf11aa235c822886d11f60f0409881ab0c12074434282d917d105662348ad719be0d7c1aa8cdf20ea02b42348d6902b10e9656b83a50757166c66f43a599be2d2456b811119720e941d581ff8ce207fa1d5cad7053230d4234836107724b5446b88fb035618448478cca874b337c234829906eb30d41338cd486bf2c1459f82678862166c32c80b50e5e0d7c67f86410a9e23f446c88b104cd0d7e218891d124e22a446c826784ce10349d3431b889a08141af415b82b64afa133c0b50e5e0b0a088cad7022232e41a28cde82232b5c088826706ea2d1465a829d00aa320c5d28bf710460f9c22a905d06350dd6133811115ae32e4234843f074a41941ba43a5809e450431d84331751099e11b826686eb196c32c8b9c84cf099c0888ad7196a336c14e8c59174a208c2298281063741946684267a0ca32e40888ad708d2073c62d8ba7049a334a0e7ccd5077211a41408ba882232b5c8328111168a32d466d829d00aa320c1e6882307ce11dc46a886d115504461d5906515ae10a40889075015a32e42348d69039e056457a8b3f1b5a2c6a0e7cbf919a636b46424159809e450466a865919fe157448d8921124e10bc822886d11b22f3c3428131039e11da088ccb91692081413381111eca06140ab4111885208141518467269a19c40888ce902b20704552837500f2293c3e683110636195c16a856708020fac753426788ce0a8c22592ff1b4e1d3c39f801b08ce0a8c0888ce901e2099c1d2447b8e9e1cfc00d43ab99ba32e42348ad7075641d482080ad1ad211ea1d5ccb915ae10a466f83b908962b5c6b490410ce2321c217847511a2235446b88f710da212c47d81ab1692335430486110cb233fc665864110420eac396874f0e7e1e542a4875509422b4c2eb85850b92133400d447b885232e423d8c55178e36b461e447b9bee2fea234c82519bd10fe2cd8ba7081e2fe2214d04106a90fe638487f4853310fc214416b9972) (q (ReplayFast.packedGroup 6 0x7a4004405180a20a4a16cc62b05b113de41285dc85fb116417e40478cb627b200cc019008d00f6196803c8033045400c413f8d7204fa27ac2051d590e36414838c8957115425544278896109a21ec03b079904ce035813285bb41c4151845f068e22d421e82dc878f115469c430f88723de209cc443027102f6332888c8087196c33e4009861e02f4004882519b100261878009008601ce662859519b1010e01980090b0e188c08683c70b8e186c8898f5f00e61fcc223804325550f1e18780bd020200ec1b084f5078e3d3a27ac01915450c3e004858f0b120c3c0f48cce861f188c18780bd09ea00242c384f30c4613dc33b88230b1e2d345ff92ab021a00cc64580e7175e371c94f44f589ea002227bc00909ee07a427cc58f0b12333a27bc009017a13d40f8858f0b0e2d34311810d01ce13cc3368bff0cc608ac82288cf103e322c6318277096a30ea27ac62303e216442c3810d02021172279c45308aa2f2a278c45308aa2f22276c4310ca913962298ab089bf114465144c98cb610cc32a41f18c460c3a05ec1e9196600242c78cbe801307c40048825017a07c40048825104607a466c935110321a4461d872d00b62eba187c5c70cda132c2d7871d22264d7c29484b1061e037c819400983e22cdc0048823196619640198b97099218243088cad0b8e13769558f5f0c3513263319017094b4aac63a44959a3a308a004c00917c907c601981f088fb0d046a741f188fa125422a866303e21294340891b123a249c822886f11b208a458a827116f9129632d865916ed12560f88009179511f662781f183e2196432d8033174509c6219903703964ae20f8c271001207c423e866309021a0223ecbf503d2114c23e8bd50b72125223ecbff08fa12560198b5e8903249c46c827888fb19b43a184b5178109c61388659196509c600492770d02246c82281f117ca116c85c8229192607a43f9818d1a7e129c23e8033172d07c60048b3703e2196c32c803315cd07c657d86630d02249c46c827700762c2a005c8750015015e2d88f24801312540048057104a02f60f48c6280af1254004805704e22ac202bc10118ee4e2c33780bd162a2df462183e103e1002624a8009104a120494a805703d22b6a240c825104619bc08080bd18ee4d440f48453175e328c61d8cd9169a0f847704271a52a015a004d29504e2015c004803b24b207a46c74271892a19bc05e84a504e207a45b98ba3175e10c413b86590e5e0b44468864111ee152425084c884e312542528271020231dc33780bd06ea19bc5c88baf065e40d446b88fb0d06182425a8480894b09c40808c77094a114c0f883e1182e14dc64d44a5820231dc337845303e212d424941f1886611cc0f888d084e319bc05e8aed0cde02f4252827089b70c8458444a586ea114c5a6832f060e434a138c271168512566278495252a015c5624495807619bc05e8b9703d211f66118cb30e8632fa1e3d29500110d6e68e8d2b18150c56218910484f30c9c6a7427788a60c8496a4271961614dc57641078e5e041a0f4c61d062a4e5a0cdc4311fdd043626e87ef1555041e192879480af041c01d801f020e015c0868cb3166e02d40cd886910de4a249358b96833704c41e3808109b632b2086c03b1845041e02b803b26fe4e2c083819b016a49ac070810c833749ac0708b73016604361ad8e72820f30c464d8b4308620f8423788d110de4a249358ba280af015c0048cb3007632fc6278c230e8603963488b9680af00ec00c80092716015c4128b4d187633646318ca3016a0f846768cfd11a22ebc454922b0e5a49b202bc03b001200646c74047807a313419e8c00807b0cc41918c20803f4e046274019868a34cc19c8c06801309dc31184cb033609dc01e801904ee132c311800903d209dc31184cb04f200f400484ed00764464223801f008e137c2928ebb1ee9011e4088271008601b43834043a136427424a403d84ee132c31180090cda081c0728043094a08d420f8417260e00f2021c00904ee039408681070c4613b401d8057008e007c02184df0a4a2a7499640439022210c021401f8c46449c00f40478996188c3e7866d008e121c819916b25fd039610382770996188c004866d007619cc13c847d209a107c20b80e5260e0e7402b8ebb0a7a204498687ef0bf2139223ec4cb0c4607a669f847d03d24bfa13bc67309da00ec41485c5158e2a747a0413fa1f204fa00cc0190c350026004861b0012188c2e380331ebd0396072930d21f244f4410419ba2ba16bc13b91990c46462c89b4009801213b401d86731052171456384f3040a066c27844f381c23d0473d8aaf16ce02c40598c2f068a306a278c8290cda15fc8dc8a4f1ca6139213bc6230e3a09dc8ae44a58ff6201c30140e58ff6201c8ab400989da42340048573094a3ab2004c4cb0ce6002441485c48013132c276803b1052002456380e5155e3d02276c03b10520d820f7c2a303dd139e5438a9b27562aea021c4e70fa9007e41187fb100a010c69f801f2195137626585e309b913ae8558cf905bd1376265866d1e4a46e4272445d95b6163c56a43978346137200fc06d003d0dce22e90ae83df098c1b981ef085504ee1a3869904c604ea1b9c37304ca0e5a16ecd8505b9139e00f90ca85df0b4c97f4293a386208213ec66d05dd09e6336857f0afa) (ReplayFast.packedGroup 6 0x65c64984431222107c04483e303c2057c17783a28113244420f81010ce2110c0448f93073a152c16d92fe81130f5c0f180810112052c2d88cac89ff0b7400385a285bb061432c8007228216b4306867f05ba246c48e8be50b8a41144378227275602740738a0719250b768a08509037e0b745ed8197105a3be216ec6590c1a19fc48e886f2016002428885410a4a100c27f82dd0429142632c91410c1a19fc48e886f0a2a2ffc284858f06a6410c28745158cb2183433f891d10de246c8228009044e039c2e785150b7a2df228ac659051e34ac28a834d140e410c60845cf98c62ebc1a68d2b2086322a2d6d1410cb2337c65c8ba917f633fc147891b123a30d4822886f06a642e46958c9f2086321a2a5c2330d56050a148c0ff15d63fe20c2d26b052105ce488841724d1023e0c2822102e6023c0118ab32419023e07e808f028d136607e84d88523001c14885ad0a962e5a2d6c54b0bb10a4600382910b5a24045cb45ad8cb22e5c5d4860d06b216b2148c0070b9e0a442ecccb91efa247443783750139173e32c939b0b8b2f946278009197116fe0c585b58e821cdc031435986b224522d9cc4f00122f922d6c51116bd168e4808cb88013116c8054007800e2d0c01980088b43114464d459d8b2a1a0a2c1c3e70b05166622a8bf48013001c5d180070b32167400385990012072c11b8bf48b3b20940f48cd8839710cc32d866308aa011c33f865503960b1a2ccc0070b274e6c659458d8b2a32922c1c3e118cd15de218843316d5137e23984df08ed049e21881268aeb166c942457381060f8c0f14571866e4da2244c4890d05154e5a68825166d14a619c85288aa31cbc19d81d889bf0cec26f452988a218ea28ec3dd03c1001e0048237000d13761f08cfa83b310c4441840d0a39001e0ec800715f51366047814a83e33d7c89141d983b2001c0f48b4d104a4e6c59b41d98cc6001c32c81d903e2136401d84fd0d02249c46c8b37150e04bc58544d983e2076433180070cb2002459b8b4d0b1e33fc94b892701ce23641828b0b140e0eb459544c386822b2a0f8c1d90cc6001c32c86730aa200ec27e8681123a24845a68a87161623dc436884b09850766003855303b200ec26c85890b2207c453f44d98cc61964340926b124e236448e886f09b23474539812f15c9136653b8adf02322c020ecc5530cc6001c32c8009166e115426c8681124e23641ba81d9161513662c48529167907ce19a82c0800f07cc4118007007619cc26c8591273607a428180b50d22038473d85c50b8e187426e45039846209461d44d983e6001c9cd81e909b107ce0f98503000e00ec5e08a9b17fe0cf4133856da7362f920f9c503000e141c2818007007615b432c86630d0224844368d410076196433186810ada246c82290b91876305c3f986590d022484436803b0686020c09881f30a0115b633186590d02249c46c8adb15520c142aad39b1589130e05a872f067a153c09687950a66130a281d26b0a05152623190da8a07001c01d80e11052140a2a1ca8d016a2d92003c033000d13063b3835102061522138d26b17fd076619992d483a7118c10284490546033450140fb85c6367a003c551000e03ec0f4814997ca20945ff40fb8292134407d8455104a30ec0128bae81f7198c32c8c23013a2e5c65f80b90e5e221c437858f11f2247433e848d0c1212842e385d680af039c50340078aa2002407d8057000e074c0ec8b5f0cb209c43208bc117fe142405c872f0b1e457a138ccff17fd074e96489070981001e003800882bb2474437850880af196433180570ada057467f81d30cfd057622a866312362474493904510de236485c8685103e0634138855502ba150c1828b6482bb1fcc0ae8ec88adb198c2b48cff197d15a648e886f0139158e3b3852c82bb0f5c1f892b908622d8a07dc55100120dd407d815d098214ec5af84ab0cda19642dc84b517a913065f1927719fd057607d815d03b3095c5af415d81f615445f2413987e204e207dc3750aa20024331865901f633fc33f86810b0e057465f8baf08aa198c21981271945057630886090fe605740e9cbaf008f10cc0ec8047257222040e98f4482bb32ac0818aaa81f7198c48d891d124e411443788d9217203ec22a8685045609c40738a07172103ee331891b208a42e448e886f0cb203ec5c48d2b0982319207dc91d10de0d245cb8a071a5603ec63a815d0619076681b8433008e076495c455588aa207c24acb63060a2e120a4c0570011027624a8b9680af0d4408187670b6e052c0a4805724e6010404e452188c6148202bc10300ad154e69880088aa348bc004454b869a4cfc08187670a9316dc921454782061d9c92145439236411485c8ca28a83246c48e904510de42e4286453b8206281a294c1030ece015a293cd2b1a3a3042292c91b123a411443790b90a4734ac63542dd815a0b72071c1490296010407145218546498228fc5b71e39147668e80b925a1146e18f93688a3302d497445178b624bb228acc09051a30fa289cafb0c222fb2287c50f15f514465c893ab15d9143e5af856f17a914365c88d1d182d00269cd80088a132f0468e8b5e8a0f164422e450581ce47ea281ce870a03422454980b915510c8e1918331187513fe62193ab179513f62c7859115090a4e5f9859517cd072e0e589608013)))) (q (q (ReplayFast.packedGroup 6 0x45049cd8be519720274306888110de411448e8acf0cfa116c2c48591189e32b4562840586a2158a201c4471a360f2e1f8836b11990ed640c862b0b7d0ebe1be8026872719847d6436788fa0ccc5df435588620c562c7833b0ac9006600c8aae861b2f2419d8bb08443163c110828e86130cbc5b8427988a6207a138c7dd0769088639791a883a7065c28e4185862201e4184934c82cf0d2409c40fb8906059c23b92eb0672305a066c17126fe40d2025c2a90a91009e013804b000e11ac07d40a787ce13da047c4f3103d012e0538027000e012c04780cc83072f0418a8bda82e3305c13b8c42819b35a40668167090619640b886610c1a195411b84aa82e30f2c64f8473119e41146728354819b059c241865927160334330860d0ca9059e218842f182103369c58c9f186a321c62e8369086203340d682a10c85023e2358659011e059c8f481110cc2183433f84e7124e0ebc46c818482cf11ac8f4811107262ac2047c1670906023a0b3c44f08a24e2c2558abb05460d24148408f8cb2023c330860d0caa10bc8f48ab6811f47a456b404b814e009c003804b011e042e1b583f12611023e0038027014e012c32c808f0cc2183433f891b124e411446c90cf02162adc3448aa88217042c0b380ff03cd059e5e08bd507ce11dc19d827082173fb4085415988a609dc40f8c1082172f0413b8bca811f2b5c643808f1fda013a047c159103e235c47d8cff011d0336218865918ba0ee4190863b0b1e023e9358cde8097196404786610c1a19fc48d8927208a2364867804b019a2a6c13c847d15620ebc56d40cd840a03341868166819b03342248183044209640b8810a82cf09e45e5404b811e1964330860d0cfe246c82290cf124e23640b391e91536012c0c2c47d15b5012e3a4804a82cf023c32c86610c1a19fc49388d923d22adc272881e811f2b5c066815902ce023c0c38c8682cf0ee402780ff03a505667f69140811f207c46b88fb085e0f9c32c86550d0233fc308858719be023c66540a7804e11ac00380a701f704542c881111336249c46c8166814f009c32c8007014e03ec0ac8ba917222dcc330860d07c211442764159886605647be891d124e21bc46c91050a1905661e58c9f09ba30d207dc007004e029c32c80fb0cc2183433f892711b205645b983331a9d05660138007014e03ec32c86610c1a19fc48e886f02b2149a07dc659175230d405c8d1d110e23e407d83670c8206142a783a58e5a4bfa0c2c58f03090d9e1478185a576337a07dcba91a3a21bc4688689190d029e32c80a7030a0d9c330860d0cfe246c4939045117a2364867839301f62a4c5af8b7d17220a8c23380ff06920f84228819706224bac12e840481f719fc48e886f088610cc10a80ad074a113c228938b09562aec15180ff0692081c97f8da701f50e96219867f124e23641f584728727198430683a486cf19640c28ba9193e10cc1f092eb11a2235c43788f711f640dc0af873519be163c67f86830c120d9a0c2c483030a1984306867f123a21bc1c984510a462e421c9c67f124e236440f865508662e1a0c2c3cb0309029e32c80a706d60e4c330860d0cfe246c48e904510de433c1d2815916be27645be43a5890219fa1c9cba903962fec16ec36b08ca081c9a682a508863a3c16e40a7872619641d286610c1a19fc48e886f076e12341a4891b208a433c24b80a70806163c238449796be34ac5ea440387261964330860d0cfe247443783b712364114867892711b2143c23e90990805123655b929f152511c63b3840399164a7c5d743b7987e4a7c5be43a58cb22b5c0c28c5d009e03fc50343938cb2114c0c286610c1a19fc49388d9103e2e1c2198475065e07861ba8c8a830b321c2dc8ba882cf0fac2384159a06e057c0fb408f819a11241ab808e811310bc199824b261e104c1c440278cb2001c044939b02224a4c3068ac50b2219f4490886d02b2059c0f082050cb204443069293158a164433e891f10fa009c0c28c92804f0c3401385c482cf02249cd800702224a4c0ac84470cb2183456285910cfa247447b886f172e4c441d490ff0806057c97f92ab20161cb45f2854f091a07dc29984a10ce2177c24b89ba82b302249cd800702224a4c32c860d158a164433e891f10fa2484436891d11ee21bc1c98c7502b2059c0f0cd41184505662268c751926065c1ee936f03c22084656815f0e5a18ac10d85df015a05620b3c659022218349498ac50b2219f448f887d02ce04441f484ff17c90cde5508d1d151d042e5598d7480970d2c15184650892081452882df018607bc21583110216012a0b3c46502cd094623281b6804f11941f8836b04a2110c1038e8f00c63ecc0d881b5031a243404181df02be0e6c12780271ae906de0db83a524a9089e41b8e86830b065c2b94107888240b2044c659000e06140448ff7252632e465f860d0b1e19ec48e892111ee212c1138671020208dc8048c4f23d2308c39781070eaa41d492a80ad23760edc2a74227800e06140448ff7252632e43068659197e163c33d891d1152246c82285c517ca402c9d58227081a100c64980e703a6308c3979075015a0cdc16144ffa57a183499b42ef866e0b0216ec3f104a24c1c031811d1f6502260c2800705ba13fc330860d12022e5c65f8f7d051e163c48f8c23205221f463a8fed1926) (ReplayFast.packedGroup 6 0x20a4217837726720d446508bfd06d2119c148833304960a7c20d82bd1036229c6c388c289b702341118c3924d6136c5d644ed846e2f4226dcd8300cd132663082bf011a132461c8c8920aa2eb441483911a3513262648c3885e30bc440e44c986ee139c229808d0642132426d44e7857e0234272c82909b1137626d808c880720a420144dba4d62eb226cc3f7272e16d48ff44c99b9e33f2046c08d19ad00561a482a3002912f607e8012890b379423ec911201210840cf81a5021200849064143a01204040cf81a50042050a158c47b25fd0a6e19988828347197405c9389110a22ec44483d906d20e241588cfc811b023465e4015802a119c148408d99c202348f482bf175a0a6c0d182fd846e2ff20d1c53b19424d4422a81a305fa337214dc47d17fa31847f68ca123d22eb4219844b122240240808421033e06940108247199a162c1ef825f0e22425419790d111aa2294425829b24261e6223ecc6108a647a45d6847d1942121466e81a326a112168f48bad08a6121224dd07b0c5e0ff404a905288fb318423e8f5719b911f68f48bad08a6112c332847d1039096e0af89f0839316c426c408d99c2126c11b849b057e02346c18c390aa2208c03381a1a5563222046cbad187241d492a905506761cbc056815f0392322412d808d244e32841fb81a104c6435c71187fd03f9126e24d8c610e8630e224dc2bf244a2eb20b6c16d02fa004a123c5b1048d0bf641183df05f911b69908c888347208c313849b19122dd41fe8de507be10cc2368473015a2344152886f0346004c7a8808d22ed126e0d688d110de0c1c7a842a5854a483224bc33b19f912363128516890b10cc6b19045119e0f7c1a0846e89072ff46508479187111f665e882319c210cc23e834108e911f61fb8cbd104633842a88c39119e2344822886f04523d440c6815f0c5e091417981fb0bbe024425e4479a3ea3472238cc1f01722e52216d3250609103e1278012880b1014916440b8816136c59a440b865e0c9458044059a3e066a1dbc33f20d50ebe16083e511523efa15fcb4b24360afa1bcc0b9234234721b9c45307b20da4516811c86b7197405c837919f9073e151844104e20dcc1328263039e11ec6de42bf96964e6c9048b4d166e2d0c58582bf067649d47f48361018e4cca15fcb37168649d41ad8b0b057e121457693b7163d0d6e93a8b0b22e62bec242845506b6422c58f435b91a221bc68e8aec857f0cec1a28a76852b360423d42718546118c20742598a621bf429541e783ce2c3c24d8a7883cf0cbc1988a7c818f031c05a80b315bd031e53980b914ed009e1ee80c71a5500960128007004e335466c86610c1a4e6c659882503ce326c2d0819707c213dc56a84c9174611348f48c3108f210c426f815f10fd079e01282591746111401282591746001c66a939b1966009c66c882503ce183464083e709ee008c56a4259804a009c0038cd52736336465988251efa249c46c847c83cf2fd44ee81cb190211145d141d388c206da079c59b1531009e9358025004e196c5d1402781e600940e988231746009c1f38fe51862092c19990d908160a120e9c0251746001c01280f30866072c66a8393123a249c43788a911b240dc695910502be2fd46408c9b088e4bfc39a836b1aea1cb461883a3053e092419982be81e700942c94099800e3352013d2ab19010096003802701320094235882305321a444128823175e074c2358659104620940f381490c1a198494f9029110a141c43e810101e606340cb823108ca328a0f3c4552272074e9558c8a83230f9c217846e826f0c841424025804e208c3488025004e02644118659000e064430681370b1216441d7823725560fac0f3852703a621bc08088d11552047455841e796e62df45cd8b8708a6047446788bd0c560ed40c582711721074e293888510de21f446881d301e606340cb8231089e11941428c170642310a0e9cc11023a30fa09bc007004e026401281910c1a198441186590cfa2474493886f11b20ebc11b92ab0cb2149c5c383b7026e2dca0c8c46b02222ea4411837d186a347443788d1017a31741f5811c817b0d4407f85b70ece4ab42968f0a804b009c4118691000e009c04c88230cb202f42c48591075e00940c890cf16be2f045f68a9b03a610145e541d388a6016c190872d050a346c5ea41918cb2223c437819103a62aa468e8a9283a74aac32c8527076e10145cd4191a5564114467888f10de149c5b98b87026f0f9c08e4025809e2ea40128c34817b001c8a080270132208c32c83af026e183405e815d0cf904de8a08ba917f630d468e8881255641146438685217241dc0c883b5193d047621884531ddd03ce1f3900c8133009c41186912736074c013800701e604742c7865901324a4c216411da736074c65f40f389a2009a063c16325990266306939b0531008e12c81e701e6026414a80230832031c09b811d23ed074e935802710464aac241860d000e0ebc9cd92930cb2074c070835b085b15a433e435b8b12164455e85010c5639f20e9c483000e009c1d7847127364a4c4118b970c1a19641ad888510fa10b463a8c9302c6074a216c60d0cb20d6c437891d0cfa119432c835b110e22b42c4881d10320ed4216841b0e5a306493080b924be3112241c00709034e6c65c4471875e009c4118659000e)) (q (ReplayFast.packedGroup 6 0xb2c1ca817508960b4c00882d500ba174c00986ab2011004e3fd880502ce03e401781bf05ba081c04681c7002608bc0e0807b0cae05142b3870c8027059c07c802f051a0a94009405d900e05d407c85d70c9601743558232851b135c03f4037a5fe0b4c16a837708960abc1ce836f08f60f1401b908d24a61bfc6c888110c5617547258ccc806f3fac74d80371f3100460c4904b07460e84008841f100e455411a4167805e059c1a981bf237a20b40b3c1bf2556059c4118bfd005e06fc39a808d051a32f4650808b06823382146c65f096a4cd20b3c1bf005e059c146802f037e1cd40f5844b06d60fc41ce808d058a0fac65e42c585fe3cea0f5c2c503d50bfe2258ef0858b0d041938c5e83d7312c1958cba837f00bc0df882d1fca0bfa0dfccbd191202340df802f03d60d64268933905890d6629d802e863f1d3c52741eb83d60dd401742c5858a335a0f5ccbd011a00bc66b8c8918c23384229832f23d207ac5d642c5975a19742dc408d805e0dd4017825d005e0afc90c808c8567025497a400f801e3b3212ec0d10ea2413a0dfd1e9005d06460488108805f064441492ab005d052e2e1814a81130d443b38578805f06449cc808903221a2c0e38cbd005e335a0d1c37102de47da044d39b1872322465e81a309fe02240c8850f07ce20a440e93972672106420b841b0e8232841b48bad0402058c0d0831d0642318407f83111b3e097487387dd076622fc43793490589068e65e84ff011206446df9399057e0acc0f48af7037e35240d142c5886a22e491f884083472eb40d18cd685673284044c19106b2022460f8c7104962ccc1f48435032213fc5ca9399195e3474238865d110e4364456841306060b12044cc3919122d2c1f38191011220a415980ff18ee02f2159c191011213fc5a583511b060ccc1594089811231c427f8b95183e092c625831f054210d40c88379273232ba044cc3909fe2d2c1f58c8901120474630408991a222e445483330322092c9cb872d01124c3c0b182a116f10ace4c090c308de4e5c0f488d1247210147a58f1502c60dfc159450fa7320afa27fd26b032113b629a8f8a89bb040c33684ec890710e4922443b864a3f521e2cc6104be3282148c5bb0c5a355a0c8c29125a60642148c2ff0323064465e422d899210ea0d0c451086211bc1e288d08323338461c8291045a0684241819109ba335a276c535128a139e32b85cd01e113760e384db88ce0adc0ad43c584020f120c8c483034208b426d90c30522335c0c8820fa5fe06d608086710b5606d20c8cc41067613b4468886f03222eb410784af815a04042d584ae841f083c0b18c88895f19c482781b5a2a604fc8844191973e08040c8415781fe31dc3388ce90a6a16ac2c081b50362442406591d51fa242fc2578156892f11940808671046214d42d58581036a06c488480cb027e413a241cfed03410f160b18369056506465cf8c7d0b0632640b1819106d2125a0d0c3c5045a0a446c181a1119e411466b8bfd056e120a1e2c22d05220f1224bc2b311a10f166c18cd70a6a16ac0d088cf208a0f146c18496880b10145ad430ba61e0c2c15e42fd8a6a1372116c22d05fa139a0adc67102b5139e11684db17fa139c5a584ff21aa4ce419d92d511a222a497f872d18c20a84286d30f0a1309247ed44ff975a0804644833b08d60d74630837319410d761ae8d6689db4ce419d846d08dd139e8c88b4a85f33bb4987415b840e14d408082310b56195c0ad91b8845b08b4235808d04fa2d2a116c45506764cd411690d525aa233c8228b4b19ba358c65083ef0fa508b6116846b011a0cec0818b4b05f23374644806519410be619d82f910460e2217cc45525aa233c8228229031a322466e846307ee1fb42d5862f0496139c8908ce705760bec91c80f120de257417c44e784960f949b344dd893e0e2a116c22d08d602341e8c5350b560f16336849f07160efe07b80fd0026032c25c8560871719b42d58945221204fc26a84dc845b33741c5822d19410e2e22a833b1ac601948228c89119e43549d3422d9696272426d90c319ba19945a58bad08aa11ac046833b19120fdc317838910464b54630833b0b5608b21c4c3f7265e0f12116c4550406233c46890450452063414580ad2242339c15d873d07a20f0c1168810851721bc9c4820f0c7a0a2a15dd12119ce0efa159c8b910de084c1078389071618f415d82b313791376065912089b7113494e84da899319b426441a186764e9c0c888230341136e1488cd68993033c10285350b5627120d1c2010862058c0d1429185223382212c2a104ee347c9874291987211ac29f808d09920a4499c8bad084a3282148c4c908d614fc046829120ea02b43978ca107c2228c15583ba89933fb4264833b09b6111c1b583f1073a09247628bac89b7360c19d846b0a7e02345d681eb1911132601182918066360c19d846b0a7e0234264882325562ff4644829119b913266c193a7119e4114235853f011a125e5fe8483959e3372212c3e1092d101622a8b8305222e921ddc43108090a461dd8ace8287113484f407188fa02440a1402f811a0afc26484e70522120c414835109da0ff468d80710e82107c212836f005e01a440683128907136c1118c8909060e3466e44dba4d620a49558b82852330e426e84c9011a139c26d80b90402) (q (ReplayFast.packedGroup 6 0x19c4103917b0b96182416b85870b4a4a1456440298052059c61f402d863a01c2014c02d0052059c0ad8171039a06fc0cf41cd904a322a0dfc65b08a646d46458c81037e321a0b8c15b0052059c0e68823190205c4016845302ce46446358fe518220f7c6d441cd8052059c01681cd033f40240cf81a505ce2e1a0e6c02d0052196c21984530b6e0644056936b10de2344193847483232444210900913de48340c8415b805a0234014c1670052032e0128b1e8053032c01681010b5619c48a982070052053c24b841702b5032e016866f020214d42d59109093e13541c580cb19e1059e0b3802d039a126c0128b14839b00b406fd0c7041d00a63b1853514ba037c01484b70abd068e308859c82fb0c841844167805a11ac0be81a320ca07340b381d1804a154a0e6c17d034647a483281670383114c012800716862d245768b4d0cb206fe2c7866108660cbc31d41a38e6a05f63bc817c831322a417c418788620c84963417da1aa061c0be820f004a35a4576417d841e05f20c3c187218e00949358aec830f431c0bec02502eb2d0c29b8b0a82cf110c488847d083e05f412783fd0735047e1ef8ca2811b46d408086712012067c0d285ab2212032c8a9824723a901ee3788110808b166c2c88b40805b0114558807b005a011455b873502f241949cf808d08662a4a046c4d3087a198456d845d05a10116016843d00f6011461f86610e6a05e416e938b18c602345be4045887a19842298045011a047c0bb8b86823f114c046882502f2419416e8b91023e2e8a022c1e10e6a05e48328baf19b24354126402d80f611ac016876f003201145588ab707fa4154549844708a6209421990d308ea057c46883a11152092455482a10ec24c3a022c46b005a1dbc00c807b008a30fc2cd846b0ede0064412905516fa196c6048f03203e257c9c5404588a601140b38825170e304414b82671901059e412865b1e063042022c04520aa111c229882516e60a849d388d1104222a4396850c808b111c1fe8453104a11ac04690d30cc2057c08883a1073e2dd40d48627083e0112016c02d156200b403d8ab720aa2a4c56d90c71052346c3968aa900b62b52016c02d187e4aec631402d80f600b40b38c8b02e349ac5c3416780f600b4645832d18220c0c06e414d91a221bc180936a805b435401640dd85420c3a016c0dd20aa11ac0a6811102ce196495592ff10522e846a98fdb1e024b94317802d05ad059e5d7866107fa0cb422990c710524acc5cc863b02b310c45b9414d871a2eba06ec3fd065a114c235865b049a10cc869903d037a057c46b8f9311f60db406e81110cc2331c740863b0c12161c0a682d7185d05361fe90c710524acc61240dd87fa3e4c1b6841f074206a4313804583f6011406e40cd88a20236412865b0866157203dc08d162a023454380cd011a01ec58f843d0cc2209483282dd16862cac08fccff124e236423440cd80f61dbc235808d03ce2a1c58f84470ec2209458582a1134e0c3c056818715d902360668ab1019a01ec55b8453065e2094012846b20ca4bfc396808d0222198430680f915522a4c4d380ad030d03360129065023e01ec61f83450b3620942358207088e4bfc396808d022218344cd84f7123a249c1eb88a911b2302406684311ba1047e012906500f6166c412802508d6047c0a281111336249c46c8158828b081c378411f88a60d142cd882508d6023408886610c1a266c27b80f9124e0f8446c93a702e211145b9408d804a111c10382ce80f702345a6807b10462c7c05dd26b0e6a431c68d8b1516162bb41c88b4280f720a405d8a7914f649ac39a90c71a3629cc53b807b15021cb40ec40bba5762c34196845308d602ec0038b19022219642c88fbd0cc218ec57084311fe62bf205dd3931fe22bf41af8ae0811b02ec046802519160fc41b59065261103e632d89fa817702ec0468ada8177023464590d508d60094832801918c6047c46b88fb08d603e408886610c1a0e4c4cd8ca30c7202ec61d411fa06a09dc60a40f980f223444378c3b199e4a241768bae81db431c01240bb8b0e065c1f0811d119e234c482887d0bde078c25f811f23121d5417b408da732009203dc32d1d2501e6308902480bb115435940378b864bda017c14d0346032a009c36904be358c0cc92dc80230bbc6f082148007097c4d04001805e0974017844b037e059c103800105460d243e280ff08ce369c1888705056100060b38901037e4aac046802f037e059c16e873503d612ec00880010006201c2ed85cb078a004c1348d9100f23bac05d8ed303a23822009c1c71dd23f740e681d71e0e2a947184003838e43bc1bb83c500250006008802f037e059c97f82f3011a071c16e90ef0e6a07ac1118377055e04540ba818901f20f140098807100a1fec3ac805d1f2e3b3c7f08fe30d3a1f244a387d910c6000400180ec802740147eb869d211a09ac92986ff04d2364403c89471ffa1ba480390031c7e3c2486685eb09de131a008c02f037e059c25d92ff05ba02340e3844b05a600441d183a1083e201c2ed93850c9626ea008c02f089602340e381bf02ce0b7497f82d3002243bc0ba80f9006e201c402801300bb42341348d9100f2017487d85b11a6d01762eb864b0465004e0178167037e0b7404681c721de12ec97f8037071e1fec873847b040e) (ReplayFast.packedGroup 6 0x2e8c9cd8b9707b2066c46788d111ae22f445488fb048e2ebc0c587dd23bd091e32c86610e5e163c936867b015a182c0808247173507b69d38d1d18fd05ae31782b1020a08dc621809187ee0242082c08d074e08dc62b8c090cb24e6c9128c4f16fa4e2c1ec80b91aa903e619080f8818b18bc04a8291095a16ec12c874d03d900c60628467040e4954082844d19ee0aa4215816b0061069e4328b9682fb114c5be409188ca069c0fe887701220dc415a416782fa059a14bc53501460a5a158c23700310a5e33684e70631061e13b8d1f030d0a361bb877901150a0e6518abb0aea2e4213fc37720aa022a13dc501186109ae7ef8bf484d315445fa40ef8aa22ffa05bca93175212345cd40af8232196c22a866306764e9c86988cf11a24114437868504564e2402f8151016e02bc0b480ef10c621c2105c487102107de8599220830712ac23a416d8a3239145dc413983320f1a085c36b243e05b4025c20b0095027604e8cb2819b0cdc55f408b8176022c10f80cd01160ddc05d8045069204e4045837501160ddc05d804506920a8c2b58183043e07dc6b4826904f62bec0858b3704d606642ac858f169909ee0038b488307022c1bb827f01750116022821f01160ddc05d80cda68a1cd42a9404581160ddc05d8a3501161cd410f818303ee0ddc05d808b04fe10f46b480450cc209a4066868102162cdc48d90451ac609ae57181c51651033657c8af114ea2bbc0668adc843f00940c1d0650117022c0c18025000e07dc935840315f62d245a18b0b165611e45764183a18e022a093c4591655022e86a8377017607dc768808b004a2d340039141004a2bec0128b37021633fc49388d9060a2c2a085c0251685022e6b4808b088e042c96981f715f6087c5a68b37024e2bfc571833b1596165416c8b22824f2d242168b0a811735a4223810b25a6060c331821f04d6072c093808b171a2d9486790470609022e1a0808a84d7324c5cb8f21208a246c32d8f7d2756184416c8ca6824f198c0e584551946049c5b8418382164b4c0fb821f17ca060c5fd8f7d16bd060e49388d9030503d621c92d1271102ae15480f50a72030405541458a6a0baa021c145008509a632d865915cd097e8e8891c84b7154458242138872196c109404589fa0114540424982ae136a0fbc377046e02ee96980ba81db14d41df40bb849203b40fb88290175092659b80ed81da07de124855303b207dc1248d69166e41940e0424983ee419401241f78312076400c84471ad2096c22d825f0aa6102c134836b07e207dc1ce815f04922cdc97f90d30e5a109456f42698816154c22d8aed166e10cc23a88cf208a358c595425f88b6111c306819521aa2084163865b079619845cb8b9102fa022a12dc1e702922bec330860d17ca114c07c8b5e83134b4c0c4424f81ce08320c4d2bb031108ce8858321186108be05682fa831343541178cdf045e076400c8189049e044412d8cb904be0ff45d4832f08b6198c219821121a603e423a858f0b2a057c30488cf0466330212fc02515d20b2459f425ba0aa00945a4424f97be2fbc127858f0cb20cbc229905516b245049c3424f804a2bd20c4c22f0222076400c8bfb19720cbc22d844720ca20843968faf1752072c21990d308ea057c5a48c3511a20ff41508188846702548228f6103f505660ac858f00e505661978acb02b21592079c68119fe03ca117c21f13c2001a116c5c70c3a175c2508282843f111c410872d00561bc210bc59b079d08560128b30841f171c33684cb0b62025429584b3072e14f407b857c841b19b417e41eb8b1e16320f3c1e7065e0c845df41e797c60c945da41e183321f5a0ecc181187d07162c784c2837f0cec0af90d2830306fc1fe801903b2110c01d81810c5e263c82f836d03f2071482941d98ef206fa0ebc44d045906fe61f92d321aa2c5401290c7003235a40128bcb16fa196c0e581bf0c1a184462490f7188906fe33190650cfe249c46c8c4f18c60c14604419f833215620b3cb6106762dea014c4471f6d006600c8c3f25a600a20a2c907251100a600c8029189d04a69ce802481bb196c06e41098b2210a200cc0290032037e9cd8c7481bb166c4a040198052006406e890120aa0ff495d8b97197e196c4888485011a059c20f8cb30872120c05c88af1112096c10b40dd8032219400c8029028a43545628cbf0662166c06f83fd0cb6083406e8c23007604a49498c930d02115c48d891d124222cc437886d0ce241946f28cb326220ea487f812d0262101c0af80e7010227c420f83630472097c043810924760bd4656853d0e0e09ec3aa850b0b09037619883a501b9051601480190e6a037c5628c23003e10e415092890162221c45685090579037e4329055172d006601480df005205143ed8b37172e00945628447218e419497f8cbf06c200642cd8d9282e3009459b4145828a00a406fc17101be00920b8c901166d059e4808c22828b43540a2415b810a165c0984145805205140128007150e2d0c59b8b490b22118433092851616087c0128a871686001c5a486610cb61644340892110da02cc3388b4d0a0a21120a2c029028a056c29a86710cb64aac0aa8cc7123a21bc0b384392512084c562815f08c20fb44dd4167a0ca4e6c611415b888e4aac832815502ce19840ad41678c1a182c16c8b0282b7))))) (q (q (q (ReplayFast.packedGroup 6 0x161c2ca815f208a02ac05780db021a335206dc15918a102be342818d1ac601cc64d83f7048902ae32d830511a221bc9b580ad119e411445484550676434c0af8acb0b2a161c2198609038e0a340bd90bb015609f466540ab82be182485d86851ac617a4150833b18f6325c18583f705760e041c3901c809f2dcc331830511ae23ec67f8ba3009e08345d4401b805e02bc00d80ab18760a3406d815d88aa019c66c40db88aa31fc1418882815702bc5d7401b815e002c00d82b719bd006e30580ab0c1216ac6678095095a051412c852b0e9a1cf400d80b6815f00bc00580db02d205740578663186230d412b8cfe82bb02bc3058c29012a16c4618865b0cc6163c67f8acb123a0c740ae40af8cb60ba422a8663022a071c057833b0aa20c1486988cf11a205940b0904510de1a14115936b14ae00320b4c663051a089c5b58b6302d233fa113c663060a235c47d821d99fe2e8a06dc02f0016036c0e382e902f60adc61a81f58c160314614417b8866196c22a8663022a02bc19d830521a6233c468816502c2411443788a90d0a08ac9b5800d047e08ec18540db80160adc5d4804f8c1603145cd402f8016024401781e701b62efc5ae84f11106434c5f9815f009e412c5fc40db82f606a41468091043a10bc11380db17722ec42c7845305a2434c330815f20962eea06dc0db02f702441068bfb012205ea02fc8d1015a0a2a017c00b01220a340178bd3177e2d7402f8bf303ea347202fc05f009f182c130402f80160244146802f043a089c21781a9009e07b60488bc082bb21bc9b68146809f02442a885990aa20cec04890d302be013c8258bee809f1824330860b0c762f9c2c385db270a37c432586530962048a017c00b012206a40ae802f01220adc027817b8c1603145f6415d8122057415b8bba82bb182c0628bb6805f10cc32d833b21a6057c304904b0bb64e146f891410c96194c25b863b0b0e048a005c02f001603be32d86591745002e07784550cc619fc48e892710de2364005815d20360f9414681ed181d05760bd82908017002c077c091035205745df80ef17e5089e32d865916ad057604880db1772163c0ae868281b706a40488268814b187c107405f84fa2fe2017c0db00be00bc052401b8b92006a052c65b175d00be02f865b014a00bc0b486830b2a03145b4416988aa249c46c82e0805f017c32d80a508aa0cec9d38227119e1a0c82285870b2a1a140c6802e816f4b9c2678038805f045405b8b9b00ca0254256862d05f62e4429584cf005d0296146849511ae23ec3418595018a2dfa02fc6630cfe002c0bd828d0512303a005c6630cfe249c46c891d10de1154163923d038e0c140bd805f051a12544f2903726d600d40a88169014a002a130c0c517d5036e06d8587056202445f68095095a18b429a852b04c201842eb40778c5a01da158c09101b616545ff40db8122036c32d8b5e81b71a0c49388d9123a21bc048828d056216ac06d8b5f206e4dac05690bf1a023c741c0847706762f02158c09117fd08865aa8bb517c62f743a18bc283fb2ed45f18bdd01720882040c18d07ae02040fe42ad87ca3f3209cc3d90271061e19081870a8a1092154c27703b10a9e1a0856485230a345c28b8106aa2d8a144c455051a249c46c92d505070ccc1a08c0e844f249c46c8688843b2f4c5d98bcd0aa22d4a0f3c1e7061907d643788d10d11052e04a814a835302445af417b88aa198c21783e50ca905ce1f292b8822f0a345c340db851a2f5206bc0ad08450246432820701ae0244088861f0b8e06a417285c70c3e0a2475640d781b6498c10e841919e6105c0bd80d7009a37c206dc091022e05cc06d81bb95521644618414f90520ed206dc1bb0cb605cc048811701c2036c0a780b10b2207d41138cb283eb40f47818c571bb616820a7c091022e06ec06d828d15aa2adc0a78ac51a3a14dc4378ab111a2376c0d68aba837705cc048811703372a4c2c88ba282e7066c0b981170cc2024432d828d155230c460881a783ea1a020cdcb7302e719840b992850cb6045c0488681123a21bc68e8ad482e74e6c08b80db051a2e1c0b984350cc220a426c8ba3172e2e4432c852882e70244549416b9d5600620a7c46107fe476441b834f25622ac420c8877157606ec1fd4117a732036e912814f01b6198404882370032045c0b58cd91876141c942416b8cb6166c2ba868103ea30c208bc237003219c4828814f01b619840488b73175e2e8c5be8117086a196422b855d034d053e06d80910cc22a4c56a8adb051e2aa208bc283182d04164108557029d036e29a8671040e195c08285cb054e036c08b816b082e053a0b5d04d082e1084410855b23c904160bf84b91be103e622980f881230414317808d055a05ac174809119362e449cd8c930a6e305a082c173020a46d461a410582e60aa4158810505221a2c0f48cb8820b0a340b9810503350ac60b982a9051a066c046845107b233ec66a879b03d2091c62b42a9855a46d45d4419b80321e6c6434173855a05ac174801908ae1984046817318622dcc32c939b18460f640d68d5511ae02b447d86810b0e06420b9c16b011a066c0b9829185d2006421a836908ae023412389010cb608046598cbf01721cbc2c78483087622bc32388c4848f0804174846b06420d741b9419b85d200641b4862f055a) (ReplayFast.packedGroup 6 0x10bc0a6825d1746163c05b8b7c829b002c3318349054615ac29d8ba319fe249c46c81ad1721005600a802d8cb2053200ac14b002a10bc0be814d0b1e00b43308ba9236a2d7a016c00b016e18ec0168b50802b002c00a8b5e8297052c5d7413f81a216ac09f414b970e052c331814d19fe054c48d904501c6358c4e48b9082a7052c0a686590b1e198c67f892711b2002c94b80e7140e0eb45c8414d801609745d1414b801602745af402185660724010413f8692464a085c3ef02150236046824882530c842124123800e085208bc45508dd043610281ce81fb10e41bc40f986a2151a039c4f900e5007e9bf801e815f19c405740f7838e04a2044c455011103b6104827081d7071c10f40bb86ee02ea045c3770115038e1bb818881bb0ddc0c040bf817e0a92012c1c70049036e2198ee6816f209416840af9a160c6a055c8250ab9027600a801880174e6c00540918b224a0a027c59b250500de2a18b8a805f198c12f867e8037198c32c80b91c75005e63a82ef197d002e912800a801f0f9427b400b801e005c017800b01222f9432d809d0cc621bc48e8681098a2b12005c00f002e002c0178037001e006a017d3990017005c007800b01ce024401780e30206088433180ab08b608ac447886f016e002c048800f002e00bc0718103009e0882055cc4718020a3c626402f801e32fc0078c23002e002c07380dd001e2b1407e80f70b5600e4017408988b6313a03bc659057101be2d49100802f2e5c007c00b01ce005c007806f0cc6115408c822b111e21bc0448d1d00ee2b52044c01700de198c00580e708aa08ac82288cf20360464007828d07ca2a7a03bc06f001e005c32d86630016039c22a822b208a233c447886f26d602b4219847502320c1467886a680df07b4048800f002e0a3406d8a9a801f005c219800b01ce003c331845504564114467901b08ea040c1f2832703b100be07685cb015d003e0f68017001e002c081809100de00bc344406f851a2ecc5e6853703b100be13588d0801f4e6400b800b0122040c0f38bc10206196c04884f325aa434c468815f10de4dac056807704fa003a00bc00b01ce024400b802f0112198c22a822b208a233c0378a8b16d6196421f408981c202ac544402f8016039c0d4866308aa08ac82288cf020600bc2178172802f002c07380170352198c22a822b208a233c5b9806f825e2a4a00bc1a92732005a017c28d05522d8a00bc6630016039c22a822b208a233c1468495085e11d4081816680170244146800b002e022432d802f00de2ed45508c1b1816198c049c591034d01be048800b002e022401780e301c20a345f2866300de02c49428e6508fe16447e48c6f0126094c1fa406f81c201bc55f40e3851a038c5da8aa11836302c61086631f822832071c0e30cc603ac24c928481d72afc1478ac281c7196c0fe8a9711fa222c93c402fa732005c61185350112196c00b800b01c6198c56292790aea4a1444085870b2e411465586070222358c6488d8d005e0e22071c089002e02440058be3152e49dc2ba4089972e005e00b808901220a3406d81191781036e08c865b1b6603061f28bd48113002c554800b0182022400b833308aa220c56a40c18112005c00580c115520ccc22a84330cb6053423a40c18112005c0058aa90cb62b6c182833b11a22b2c437859526d608bc566408980160222037c0b900dd02260488a9a802f002c0488089002e03840558b7308620ce480a8ba281572d5c5a7816d0b220ce47438e731cf6099c3de8b5c81134e645b9800b002e06a4097811711ae23ec19c8baf035609f408880650c162e445cd8389028a00be40b82d8802f2a4c005c00b002e00bc00d8b97006f196c0489277013a32cc440886f208a2474340867f0b121824656820f1972358c2728c92802f005c0058089012a16dc146871d006e421c68084cd099e09b42fb40898016005c01780890156030406d84330a6e19646148589064e159206dcc09012213cc14d40c196fa03045b9842f0cb20c842b2824b030d030632c828d16fe2d8c2c4843106421592055c5771746196c62b8233198a182c0f48cd48113005c048802f01122d7c5e58537178102260488bf4802f002c1a8802f02960d442db80890ece038c2bf80170a7a1c2c702402fa732002a007d14117f62f045e58bed0c1603e2005c00b197e003c017800b009f036c5cb400f818214fc055802f00160454027810d0cc6196c33f891d10de0a344f48c0b1802108c9c7845b006a4b0416380eb001d0436017804f0cc6196c33f891d10de084c0af9389015a02ac2d5904f015e0186030813f237102ae0058cbf009e00bc00580ab01b7308c331828f196502ae05580c18016031413e8cb90c1632b205bcc211a3a32c2055c04f0cb600bc331867f123a21bc005809d001600bc027865b0cc619fc61185350b562474437865b04264e240af80ad19ce02ac057c62f0bb502ae32586530245013e0058b96805f002c00dc09117c9002e0178c3b0016006c0178baf009e318c29b8cd8809f013c0a98cde809f182430585ab199e025425682fb028a14ac060813f00c202da017c01b005e002c02780ab015e30c42c78211181102be30481f5015e16ec0868c34815f07d461485950422054c60140ab801600bc00d804f0cb61154304833b0aa20c1456590d3119e)) (q (ReplayFast.packedGroup 6 0x52404c8389197e328c1998064813301fc411801326a208dc0a4850305562ebc0ae809480e7196c0394013a73601fc15586611046004c05d8099104a2e5c32d81d1166e313c63a883b0c1a40a480985030f161e4c5f282a1095e03d204cc013017601fc1558823012a2ebc32d81d118c6154c0e6883b08a604dc28140738c1a01ca009c07f0026209463182ab00fe20945d7882325564d4440c81cd0a061cb402d8cd90712091c651401380fe0aac4118095189e2e5c00993510712140c3a18cb2802701fc62780990292208c64992ab002631d204cc82305e1025603f8cbe80270f6c009407fa73601fa009c45b002501fe41192ab00fe0aac411939906ea4e5c40e80250e5a105c20d809516862bb4585805b24c22c5204ac823103a106c20b93970e820dd49cc807f0bc218bc272818b013202542e1879f0f5e1ed488f931f0b920f5c1fc825506264e2c11e860b185236a4662409586ea1394317809527324e5c3a08823103a1394317818b083a1cdc2f0911f0c9619442e481211a9a15ea04cc7dd05562e441558b87212224445af407f80fe4e640b8407f90463f9431784e500fe170c04ac71d012a4dc401f91650bed01fe317818b1046207420e93970e6e1d0427293991fca178488f864b0ca21724090813507f2353438a803f00fe19e43058c6d1832092c28f407f8af61ed411e4073832e009a038d0d518e9018692b802480af05145cd4051811a005201cc1bf1aa100d60118015020208dc48881b509da105c082402d8c1a198433f892711b2023c2d94023a7320052010d2570029006e02c8015a73600543318003000e0094045802116862d2459b8b1f0cb2115421781391656006c5a6858f062a127402b8b0a8037000c01280150cc6001c5a4808b163e10bc09c8b2b00462c2c0018007004a2d245a1801524d62bb400d860b029e2cf2011c003004a005433180071692022c58f842f02721484595402180420054001808b0cc600945a18b15166e2c7c32c842f24d601845a64021800600d401040158006008c4808003002a008e0128afa802b08dc0168023002900b69358015802a00940018afa802b00e40288003004a2cdc0018007004a00540168ae9168e096c04c402d80060054016802516861984001802500e233fc5a64071923a21bc68e8b0a802b0d2423380ff040e000c003801519d1014601c805080c3163c05b4051800600860128021162900e601a8003000e20a405e403586ea000c0128b15166e000c0128175000600b60128aec804741d4056844d000647a40b8802301760094410872d169a2c5458584930775008601281c1166d00561518a070309000e0059219001600b40818035012a0d242d8814701a203e40108003002a112c29d882105b63f6c65f8cb318ea324c22c80d6806b002c016813f001600d4016c00b04ba014400585b1017e18d404a844b10420dd439f80c902fe05bc01c802d099e15fc47f852e80a30084001801520f618bc331865b0016112c41084a706ea01440448cbf03d61a0424e891b123a039c822886f00c208a40c68cb918ea358c9c78c9302be0fdc2ef859f03f500860058021000604fc005834901f2040c05f8455002a10cc32d8073012a16c406d814700e202b49b5888110de4114468868508ea06341228039099e01fc1318341023d01ce005803586920302010c00b04ba000c00580350b0e0dd42258455002a10cc331862f1042008418e90d308ea057c46785db208a24a40304021801600d42c3862f06ea01cc064816f004101ce005837500e500d600580150866198c32d8115252e2b2c340891b123a0dd4822886f0d0a4dac81b8151006a046c193809c823741143428663016e2814006409d94020032038c455002a10cc331865b07ae49f49388d548007000c5f28071063a00540058349000613cc869815f06ae097404e858702b218d4064c44b1042177c2ed84b30b9600b4030409d802a01c418e800b0692000c27990d302be196c9c3904b2281000e8da801500e20c740058349013a3fb4488844f201206340648587000605042d8923b034a105c05f862f024a20849a8880505a632e4656860b1c51000e32d93870cc231740018c9e80e301c40b340c1820602fc31782a3089605a441084eb0072014414a84d70ed63aca038c00b029604fc0058071018219848a0814d094d0306005814b01f201c40b680150cb6025408185b1028e002c038844b0236208416d8fdb018105b600a800b0546196c0ac8681123a21bc81b815f02d1052e005825d0296059e005807117c9056614985890b1e2faa0a5c14b002a10cc00580710cb613cc0ac80a5228205b443788d1123a11d43408167065e2ffa0b6c5b1012a18bc32d936b206e02b40af81471be2176c25985cb00590566005807109e6005432d907b094e05648a0816d00e61a020b6c00b08962084219820112362474493886f11b240dc239815f07020dec1c28169053e0b346ca88c282d3112c2758df082370d242d881030a76051c255811a81af198c32d858f19fe127448e80e710de035c0a34167978a163c5e44159813a2f520a9c44f09e64a341dc414d814a2fea064c47d01920642028c5db00a2175a07cc5b70ece040c4be846301f1005600a814b86ea002a016c0bf097900560059219001647a45cb8baf02960054016800b0cc6) (q (ReplayFast.packedGroup 6 0xc8c39680ad086a4972060cded111e21bc0088645079e165c66790f705f6337c056860d08462d3400b8bae817f02746f690451236019c00882170662166c32d8df7015a02dc21e800b017e00a61028028817f00445768ba900f202f687b8b9a816f0044341860d011241d4576409d813a2ac2055c6f115ad02760338ab715b6027456b843d15520c949cd83611aca1bc204ec01101122a1c4ee855481130044832800a80cf019c02180070022198c62b8c6318ba196467f891b208a358c6218107010307643318089189e01c621780aa808737b4449886d01d2004403b802519b22d0c10b83310b36002c32d812d0896010c5d140679562155456a86630cb2019655b845d15b610bc05b404b88860fbc025810b06d61f8c90f840e808b115400886c0808702b45ec403ba12e002a01bc011006305dc00540178022005a010c011004100a637883cc802f410400540078022001c01d800a8027004483f80148023004c02188232556004c0088823005200641ba8017006240640654017802e004c014801906ea0274008882300ce02c401b802519022c7c2c880bc806f004c0b58029806e004c014804380ca4e6c0098070805300444118043002e1644040804507fa00a4959848a8103004c411933b1901010e41192ab24d64e64012801306ea027400b866300ce10e494480b100862204443886f0c12411443688d1017e115419c868508de2c7c0408130817f004c06f409d80263042033c013170d005e41192ab002d00de0098bd4802f004c0088ab680274e6c009801709a2140a00bd39b1046005c41280e5002e00449cd8825158a0cf42cd801300ce154c0e8865b253e02c44a0809d110e039c088886d02b6181c656401790461a44009939b00ce154c01b8baf253e02c400b406790461a4405f80132736019c0a482af06ee00441b280c1175e00c40a1851b18c5030601b8013273602c49448017910e21bc45688d1086a32fc19c824b2626005a033c06700224e6c1bb82af002603040a183650ae1030603380bf80224e6c4128ac500262e5c05880a5958a0cf4157837706ca39cc886857080cf004c9cd882300ce48ac3968037197e0ce422a9223075d019e009939b175e00dc944886f11a20ddc65f93b308aa33b201bc01115b6004e01b801300ce01ce9cc802480cf0dd4585401390461a44157803700e6004c0088237273200940708007018a2bec0888075014a11545a1806715d902965728b2f0162164473d80430b5e182c5964037a4d6004c1ba8011006e208c9cc80a5037602f61ba939901c202f473d40a5802209ea01bd26b014a0044009837507560384039882303d213943178111031608dc3ee80bd017e391405880b5006e3a941ec8b92817f39f433c8e7a817b18bc0c5881d0836105c9cb87670f6a1ebc1898317263e043c89d40a5875602fc0398011158a025456a40758cc22d22039cd310025007e05885a680270df400f801324d62df2009c01f1046004c58a933b0049004e00f8073017a4dfc604865b24f221bc468801309ca310a009c3d9002501ce9cd8c4f003f49ac9cd80bd003e01d40528c2316e62c2c2298072814b00449cd8075017a007c15083ab004a03845a18b3715da031c688845306b501d605e939b003e004403a8c2316e610bc229865b075630c40dd8a0d01661044052886f1782039c468846f25220f6460b4075817a4e6c00f82a1075601d45cb8ba3016a10d49cb84e50e5a2e4416183d91152234498e4075817a4e6c00f80b1054210d432d807524f102f693580bd0756033406080bf00220dd49cb8aa90e5a2b5402d8ac4819b00940088865150d02f693583ab004a4e6c0628011153602f4064c1e9022103160088a868183004455840bd80220dd4272862f017a062c6b187dd111e424443780cc817f004454940bd80222aea052d039084502763068661205102661a59072802f10bc1f2833f08dd004e21792ee80234e6c00980170022019686a81cc8023004403281d7002e004c04c855307ce208c032883b0a0610bc4128011175e4a7c43788d1023a318c04e81490666045a04ec65b06ee19bc23380ff18ee08e4651818d004e1824251409980ca09f400840658022004c41181d10c4e019200bc823094a00440098017045a074203fd0f71959005e008827d10464d4400b40659032171c052911e802f004c65982ab172e140c68e8887115a02e41bb8cbf0e5e005a008c01300220a62009c82300ca4e6403f80130022208c9558c86802701949cc8823002601fe03f800680274e641ba80130022335461a926b1752025619980670496103407e401380224e6409180651046004c03fc4c10c4e204c2f381af1dea1fcc38e927f03ed01ce32d828480cb07a49cc801101c600945a4801302a6321c66a926b1752019c1ba8c34802732e4008c823002646c44118065104a12941558065104a2e5c03f86611046206400881d10aa64cbc39e860d00e640a464985950f1e018c65683c30c56121c7bf4011904601fc40c872d26a20aac0328825172e196c0098237029200440628389195a324c305859508b20782008c2ab104a01fc2818b97086e196c65980b900210196155807f175e019404580990aa64a7c440904503a2004c04a90cf011a0522032c07f104601949558099839a31ca032c07f0026208c9a88503046e) (ReplayFast.packedGroup 6 0x2d3201bc463089a081415190af01da0d1c086813b0d7603c405180d305c5005e00b80090022002c04d803720822fd201bc01100163fcc00b80090022002c04d80130cb2198401085910d0201945f2892711b22ffc1a2827f17aa10bc03a8182802f005c01080430cb2004400580130012342418f8cb3006e326c6b19045119e05e40d68c80806f004401b800a8087019c02140698546118c857806900dd010e00880430026002c004807500ee05e40088109033e31aa03bc4550cc2004421780710272328a03ac01100160bcc01b4073802232cc6498591033d01be1a582a308c642bc04c826503de025c16f406580220f5400540438022002c7f980130022002c0048d09063e126401b819f19250086010804280bf0d3c13a4043950e0044005804302f22ada021c0090022002c04d8375242a00f6832801a806f3d941518449040a118c07690af269a044c0788263021e063a00dc011158a2a6c56d845d15aa10bc32c82a6803318ac10540138022002c001843c8013002400980b680130024009820718c6006c00c8b15017e00f401240198026002400d8b7d0cb60064008800b000610f455886610b361a0448e886f141a419462b401b8032081c00d803715622c5401281b3189e0f9c27b860d007b1bc462e402d8ce24194037932b2189006e008801a80274e6c0168073002500b60168115002600940048019040e00f4021807a807b00b408a8013004a0024103807b005a004c306811500260094004801906ee081c00886710a6a41040578143007a0d842c385a50d06248448f892710da21f446c8279197e32b404283c1015a086c0af85d103ca40441c18fa880870044512860d172e029c5d740319fe20092016c013001200b40188901004a002400c820700222a4c51280aa806300b4009802503660022016c01300120064018802d002200d2016d39f005900c600980250012016400980250012081c56280ab0022002400c801304f2235c47d80251336161c057402d80222a4c1cc8ac4803b004400a80311589004e0098009002200740448aed0cb64e6c59b845320ca2c2c7818035150d0076009800900320ddc008801501de00ec005843d0cc200b42298043003a01c42c8837519b1010e0088015087a1984077837500c900b60048019002600b401dc0ef002200540038aed16862a1c03a8092805b004400a800b087a19840048019005a00c443280088063004400a8b97262232cc32d8091084500b64328ac48027002401d802d24ae2a1c00c80110a6a004c05780c1085e16940de80c5167900b6004803b0032004400a8007079a19845a18a870cb21644009801d8022114c0ce401383a600440188b36801300245e58043002200542d58009000602ec5ea8afb04ba2f041508435045a2fec0118a250c1a2ffc5af8013019e00740168be504360bec933872d0c7a18fc279808f0baa2fb409488cf0b2a4514817402d80120044021800301762f5457d80150026075c0168bfa8013010c00480110006005402f80bf045a317202fc01100062c540ec80150026075c62789dd18b9002603b8043018e004400180bb0012116c0088003017600541e8865b0022321c5a485b90901002632d8203002200540018009163e2d3421b825d16160c949cd8b370102017c13b407780ee004402180230022000c05d8b8715da198c00a8baf20ca4e6c5b98b97064a27741f38e2b049e2ea203bc04300ee031e008802280ef010c00982050022000c05d801500ee032c06380d10de2321a068c043002200540678205011e235c47d80cd8de2004466f82fb0346332a065c6f11971031e0088015019e000c5a484c9043501de0088015019e000c03b8081163e322c022859505f631ea040c45b0022005400189dd085e2d34197847505f6235c59e88fb0c16167203bc011002a033c009866300062cdc10d8009118e0654306815f0c722244822887d1092246c0ef85ef0d060bec2748cac808702045e580cb00ee0204021801115362d7c0638afb0cb603dc5e0903d17c9032e008800b018f01dc040804315362d7c063939317e9031e008824d1f422f92062c54d205500ee008803a817f07640088b7d144a2c5205bc01127320dd4012800b162902069cd807700220204005804310524e6401280e11d0e031c5738a8102322cba040c375008501de935804280cf00447f9800a8087010c5ff8011010210f4005807700ce010c5fd8bc10f56166c0088b5f0cb6122404ed0f70a25020603b804301022f54832828c8103010c033859b0022020457d860d0d06249c46c808f0ad902060448077800e4504008802500ce010c5fa8afb00ee33fc49388d9002227245ed84690ad901de008802517aa2fd457d865919fe01dc48e8be510de342403eca0d16bd01de279807080cf2a6c021c06701ba010c03e801100ee0a348328cd880fb2b6c021c06701ba116c0718663002201f46f680e9042e0cc42cd90452062196c021891b015a02da03ec0e30116004414689c920ca2aec56a845d033201f2033c0bf013a019c331801118c6020421e8c5d181215d43d58b7c810302fc033809d18c6166c040865b16fa005c58a80452736313a040c0bf013a318c9cd8080818313d41e640bf813a37b4822891b111e22a40338011017e322c060865b175e005c5a68079199e03640a282fb1876)))) (q (q (ReplayFast.packedGroup 6 0x3600b800d17aa003c008800b045a0052007c00f001a0024008800b00062c7c1a6865b190e18349d5933f18d5005e00680110016000c007801118ea2c7c0e58bd48017006400b800a8033001c006800900222adc5c38c75023208dc5ea400ba736003400d800b163e0094308860d18f643dc643400b80261984008800b001e196c0068ab71916013c00c401b801e003400d865b00222adc6458b1f0b36009424490651821006e007800d0022002c0098cc7123a21bc00ccab718ea3ed48328c80801f001c5c3800da736003400480110036000c00a813f001e006421b801d00424a7c308886f004623441f381ad2732137c60b40218032196c0088b3716562d240d688d110de0c1c9c74019800e0064576400f80220054004813f001e196c00e8021253e184443788d10046011c9a9939902ae00441b34023995a43dc65c40218012004400a813f001e010c00ec011002a000c3068023006a182c59b8b0b169a2bec59e84550071006e0068009002200ac01384370036289494f8611087a0444437802f11a2017c11b8be48037003401580270cb6004400d8013087a2cdc54384930041006e006802b004e196c008801b003a2cdc5438493008a00866d98b0a803b0034330802b004e196c0048011001608dc010401b8cc2001c00882230052002c1ba9065003a046400d4027800e2e445498b9708a2009c00380110016004c330837520ca2ebc077807080570034008800f0056071c0128a250c22044494a809d005f009400881cb00fd00ae015802f00262d2494a8afa805f00ac0048661005e08dc57d402f801a003c32d80090022002c6ed802186ea001c0088a9b17fe41940798907004100ae006800f0022088c331802900160dd40158119007900ae0039065003900a60088b3702322a1a007c007001e009e57680250033183430880bd1751003e00380110016004c225860b17360fdc410874f0e7e018c1e18018801b00340148011001e0054004802f0cb600c494f886f11a2247433f865f006e009c0d6818d00761104247882122821cb43a6802b09b900ee6748be4806f02345ed4031801e00340088003006a2bea017c011002a001c0188008801b00a400786630022000c08a800905d200dc32d8437005e19fc0b1816502c224744cf812710de4b04163800d084500de0048011002a04fc33182030006001c5768b9116e60da41ee93ab1e4211640c984350c7a224444a8415078e230414f8b970762117c1a69216805300a432d8011001e0054004803b253e21bc48e867f045a00da01dc03b001e004400a8043800608b45a4403b801e00a40088015001204fc32d8003004628946638b4d161600d448e892715f621bc46c8423060a2cdc1a680ad0022005491a8008806f004400a8157228100a6007800700ae001c0048011002a00a415b8ba880530044001800715da002400a89dd005100c60468b5e8053055c5af400fa736010c00780310cb600440228029092600dc6d98b0b0952305a01bc65b00222a1c2548aba8063004400580130cc2331c48e892710de23649cd80070022419400e81ad19363ed455d400f808610dc32d80090022003c01b804500c200ec012929f02c615bc07b886f005e247401880790b36333c87b8cde8077196c0038011150e00ec585939d0912166c5a640378cb60044022802900c2044494a8065023200da032c011150e072c54d4061802219845128a87250e2c2a022c007002210f451290650075003e00480430022002c1f980090022002c32d8013198e24744378423015a109c330800720ca00740228a0d001e3362022c0091bb6006a021d39b000e010c576802515262e5c1f384f727322eba021c007152600440228927008623645c881ad00af4e6c5cb404580261984008800b000e19fc81580ef0ea2015a021c0430022002c225800715262484425808909ca20841fb862f05e6066c5d7872d0e7e1ea4031919e80870024008800b000e0fcc5cb403795f62f041f38db28053001c0088b97158a308c014928680632b5c0dc8a9a8053002411b9276804301f45fa4007800e01840108043006e001c0128031005203ac102800917aa322c2cd844d1a164e4483a804521e2035414b83cc806f001c0128031208200a407582050012004454a8ab5153e1134685939120ea0c1487880d5119e0a5c82290cf079900c6014800701d6037a014c0070062001c0129257000e009410286f1079a00dc00383e700521834032802503fe0022032cbff09ee2a6a02fc011220a03ac00880fb157500a600380251fe2001c0128029019e004401b842f07ce4ae446b88fb13ba081406640298022001c01b89dd00520092021c031000d00de0038031273600dc08a8007004a41946118cbf20ea02b40524037800e009492b8554802f34c40044007802e001c57d8021846e0022003c007002e008408a801120ca2c2c01b8b37025e235c47d85350182113400b8021002240ac16c8b3c806f008400b800720ca2c2c0458143273a2d342cd801101162c7c08a824b1e3a169459e809f010e20b47174007802e008408a8007079a2d0c32c80110cc61644340891b208a358c595892711b22474454808b0012113401b8b0b025e2cdc021805f1699010e0458b1f016a1cbc0f94037889a19643318b1f040a00dc59b903f08aa01c4061831f00d2) (ReplayFast.packedGroup 6 0x41040e98287001200fc912809f00d238442d48364802700848208287244a074c009809f001200fc034806c8027008414392250026074c2008465002e00ac3274017850e0024020821b00ba01ac4874013804241040a181d3050e002401f9225002e004c1b240179e763c54017804f002d0086912828701860082015c8050e3a026a010c09703a641d40388115007e01540108043005610042e0802d1e76076c3188f42805b074c016402b80aa11944ea4021822a016c33581d3007e02b4708802b08ca01241e480a9233608d420c821906ca014c02680e7031a1824095886b10fa078c1eb80208057100470983eb0055015604b81d3005e01c401f825108023cec0088054808304cc0208d5d046101c605d80708043070c94a8a0b03a618c441a887b04e6008478f8e1103aa3b5a038c287001101b69c18e1080bb08c410d86671cb1014e0e9805306c9016e02d806d0cce473410d405b8cd6480411a806b082e478a02ac237008d012e01a816300f5000e0398027273600341a28089016e02c40119065000500760af801c808b01141218096806f00dc03883dd009500fe11b8115010200fc4178a9c805702f4590802a8043008470a8e1d00aa385a014c33d068a00e2007c00f004e0cc40144003811200d4012800320b900860108f6300b63dba010c05d00423d72037c08d0501008627d802080d3021c01040618c1e008202ec4ef0041016e271802080ab13840104051931a441a01bc0c7006d013e02782ad00fd011e05d836280870214010403f867e0d0c1948c4c807700bc05f8060806f011c1ec804e80271dbc128801280634d0c9a3402d86c604f41b24021805a0082008c0110ede486c009402b87c63192008d21b020e49ac00093970e8e1d24396801110521dbc070800900563a0c74380790046009401a800d12ca016c350401180224e5a017c3eb07d2012a008c76f2436004c00087470e921e8499f926b001203840158009002239ca016c82b0c52206472d93ad149a1a5a00ac0b10e49004e013801500264e6404b401f803e012c219802e803f10bc21b80368027009c062802d06ea006c08a801f007e48940478011002600c4070802b0076169c65490df25fa380201fc01f00360454418844124d6206c070802b007e010c02a8b7307b60ffc1e9807d1d3900fe00f926b022a0cd4045401f863a48949cd801b0062004c047802b0076007c02f808906060eba01dc03900762dcc0448fba8063014400f8054805b4e640134013802600dc21b804a800f001c01f8022805704540154015818a024c00a800100de0174013801b06ea0034018802f00ca015403a83e108a233f40168050806300340188077008602c404480b68063009c0068001012a2dcc034802d07ce071c00d80e10062100473a4095801a0f9c0d080aa802b01bc02e802706ea00540068339014d024e935802680230cfc008408b81c239cc015d089005600ea037c02710624d9202ec02700ba000469880950012006c045806f0126002c04c822506d20f7496e4095832601ba02ec00100de009c1ba80090156003406083e100260ce402e80c881270024074800680e7000404e403f840210bc01f40579c22029476b403f81620a2a00fc00b012622a446888af111204549128057003e092c21a853f055e038405a862f007e3a341fb80af00e5024e912801f012a0ce415780b505821cb49cb8092803f489401b865d003e4c9c457401f822a0abc29f922501c2004405a8037003e0c0c16040578a7e0abc08a801b244a023c070807b017200dc272801f822a0abc00880b506ca015c00f872f24723a8a05cc3e500f7006c005402b806201ec05c802a806302d40588030818f0f841f3807480fb0c74194801f00f90316000800881870004060c01b001101ce03b8fb500e502fe1f2804e817b12445908b1681773fa400040b788660ef2057c451076d02ae011921b1875029e11b803c814b35cc92640a3905a024204ec823013702440044003800611b204cc0030789025e00182be8127000c4c3409180060a72047c0031b9d02360018d828117000c9ac408980064ce2040c003256d01fe0018b0680fb000c602407b80062b4203cc003104d01de0018b8e80eb000c634407380063262038c003191d01be0018ca080d3000c5ad406780062fc2032c00317a1018e0018be080c3000c599405f800632ba02bc003197501560018c0c80a3000c63e404f80062c72025c00318e1011e0018b26808b000c5a540438006304a01ec003177900ee0018c2c8073000c60f403780062e5201ac003175900c60018b9e805f000c5c1402b80062a42014c0031895009e0018ce0804b000c66b4023800630e2010c0031999007621c89f28037000c02a40018006000200cc00317f9005e00190f5183d00560018dba8027000c9b040118006307c19a8ac0801f000c6ea400d800632f2005c003191100260018ad8800f3184001c009046e002c146906500160a3439a80070cb6002c04580130cc20044001828d001209040068bf515362ffc5f2840901e50036003865b0016022c009801100060a340048241001a003c0398ac4801f002c04580110006046456d81c515a9001e005808b00261984008828d000e00245af800d1722358c822891b0e6a419410e8bae801b03b4025400b80160024006801100a1)) (q (ReplayFast.packedGroup 4 0x11540398027068a10bc23a811502aa233c8228d5f0bd211ac0138345022a18bc83283651e85002e00580030089002e22a8073004e0d1491280351f7a09f401240098186002a001c09100e60454004800302aa00844ee807a8007028c0068013001e000492a801b0005003e03980270036028c00b879711a621f40098115013600240aa9255006a012c00a8d51001d005e0e3803707ce000403240138026006c0e380170043028c00640138146009c039801310fa234c3cb800c8027004c0af8115013600240aa808303ba065400c4015808601840f240138026006c0e3807b006a028c08a809b00120554013807300060004028802120ca00a48ca802b00c6005401e402b80f600d44ee8195007202c473540218012006c0e380a3022a026c001800100a201ec01a815500e600c400789dd032a017c0598e6a801f009c039806300de019a004c0090036071c336826f0fe6171c30e81f08013006c0198003806a000c03d4001a73600440004007800e002a000c0010012026c0609295079a11948f68671036e08dc11a904d001e06c405080210056201c3fd8045008e3d0c002804b1e9601843e4805709662392015c009001e011c79d40218002030401d4017808a0f9c005401380420a1c0098faf0181004e01080590042004c2d280130042) (q (ReplayFast.packedGroup 2 0x1400080891f7a009400280c3244a00d4235801f00e6009c1a28001011211d44689065046e001a002c019000600240058045000a11540398027068a489401a8fbd00490016048811502aa489401a845500e6009c1a2842f08ea233c8228d5f031a2344437800f000a1fe43fd906503f20074011400f8122) (ReplayFast.packedGroup 1 0x28001000e000a000c6290001001e3348000800b20ac00040038d2600060628011014600340018045244a00d40398027068a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35041 : (runProg 6 (evenMask 217) (s35041,get4 s35041 0) p35041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h16 h20 h63 h80 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u126 (R u124 (R u106 Z2984 106) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3088 124),Z7636,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4405,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1460 u84 84),Z5420,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2238,Z6719,Z2238,Z2238⟩⟩,⟨⟨Z141,Z3451,Z141,Z141⟩,⟨(R u20 Z997 20),Z4742,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1650,(R (R Z5624 u63 63) u127 127),Z1650,Z1650⟩,⟨(R Z2459 u16 16),(R (R Z6941 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u103 Z335 103),Z3690,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1182,Z4955,Z1182,Z1182⟩,⟨Z1838,(R Z6018 u122 122),Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z7314,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4032,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1321,Z5118,Z1321,Z1321⟩,⟨(R u103 Z2027 103),Z6350,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2849,(R (R Z7472 u16 16) u80 80),Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),Z7747,(R u65 Z29 65)⟩,⟨(R Z722 u110 110),Z4478,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1490 93),Z5460,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2274 124),(R (R Z6792 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R Z193 u84 84),Z3506,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u29 Z1044 29),Z4802,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,(R (R Z5701 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2495 49),Z6976,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z363,Z3761,Z363,Z363⟩,⟨Z1203,Z4991,Z1203,Z1203⟩,⟨Z1861,Z6074,Z1861,Z1861⟩,⟨Z2681,(R (R Z7405 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z541,(R (R Z4118 u63 63) u127 127),Z541,Z541⟩,⟨(R Z1357 u122 122),Z5161,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R Z2053 u39 39),Z6414,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2870,(R Z7498 u122 122),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3323,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4567,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5527,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2303 45),Z6821,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z277,Z3575,Z277,Z277⟩,⟨Z1118,Z4854,Z1118,Z1118⟩,⟨(R Z1786 u39 39),Z5755,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),Z7085,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z398,Z3823,Z398,Z398⟩,⟨(R u20 Z1219 20),Z5025,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1936,Z6198,Z1936,Z1936⟩,⟨(R u126 Z2771 126),(R (R Z7426 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z562,(R (R Z4186 u63 63) u127 127),Z562,Z562⟩,⟨Z1400,(R (R Z5221 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2073,Z6498,Z2073,Z2073⟩,⟨Z2889,Z7532,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3378,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z962,(R (R Z4690 u63 63) u127 127),Z962,Z962⟩,⟨(R u93 Z1582 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),Z6880,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z297,Z3635,Z297,Z297⟩,⟨Z1144,Z4908,Z1144,Z1144⟩,⟨Z1821,(R (R Z5865 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z7203,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z465,Z3875,Z465,Z465⟩,⟨Z1251,Z5088,Z1251,Z1251⟩,⟨(R Z1972 u110 110),(R (R Z6295 u16 16) u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2817,(R (R Z7446 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4252 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1419,Z5263,Z1419,Z1419⟩,⟨Z2189,Z6586,Z2189,Z2189⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7575 u122 122),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3098 124),Z7651,(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4419 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2242,Z6752,Z2242,Z2242⟩⟩,⟨⟨(R u20 Z161 20),Z3456,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1001 20),Z4751,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1656 u80 80),(R (R Z5646 u63 63) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2467,Z6946,Z2467,Z2467⟩⟩,⟨⟨(R u103 Z342 103),Z3724,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1187,Z4962,Z1187,Z1187⟩,⟨Z1848,Z6034,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z7332,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4046 u63 63) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1328,Z5127,Z1328,Z1328⟩,⟨Z2041,Z6358,Z2041,Z2041⟩,⟨Z2853,(R (R Z7481 u16 16) u80 80),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R u124 Z3301 124) 126),Z7790,(R u65 Z34 65)⟩,⟨(R Z747 u16 16),(R (R Z4510 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6799,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3528,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R (R Z4812 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1736 u42 42),Z5712,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2502 49),Z7008,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z372,Z3767,Z372,Z372⟩,⟨(R u20 Z1207 20),Z4998,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1865,(R (R Z6110 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2719 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z545,Z4123,Z545,Z545⟩,⟨Z1362,(R (R Z5182 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u103 Z2059 103),Z6442,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2875,Z7505,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z4576,Z883,Z883⟩,⟨(R u93 Z1534 93),Z5536,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2312 45),Z6828,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z285,Z3594,Z285,Z285⟩,⟨Z1122,Z4862,Z1122,Z1122⟩,⟨(R Z1791 u39 39),Z5775,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2522,Z7090,Z2522,Z2522⟩⟩,⟨⟨(R Z403 u80 80),Z3843,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1230,(R (R Z5046 u63 63) u127 127),Z1230,Z1230⟩,⟨Z1945,(R (R Z6235 u16 16) u80 80),Z1945,Z1945⟩,⟨(R u126 Z2775 126),(R (R Z7430 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z567,Z4198,Z567,Z567⟩,⟨Z1406,Z5231,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6518,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u49 Z2895 49),Z7546,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z983 u84 84),(R (R Z4707 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1604 u127 127),Z5593,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6903,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z308,Z3642,Z308,Z308⟩,⟨Z1148,Z4915,Z1148,Z1148⟩,⟨Z1825,Z5966,Z1825,Z1825⟩,⟨Z2575,Z7215,Z2575,Z2575⟩⟩,⟨⟨(R Z483 u42 42),Z3978,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u29 Z1255 29),Z5092,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2007 103),(R (R Z6306 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2829 103),(R (R Z7452 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z594,Z4325,Z594,Z594⟩,⟨(R u20 Z1427 20),Z5271,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2199,Z6626,Z2199,Z2199⟩,⟨(R Z3025 u63 63),Z7582,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R Z3102 u122 122) 124),(R Z7670 u122 122),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),Z4426,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2260,(R (R Z6781 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z178,Z3463,Z178,Z178⟩,⟨(R u20 Z1005 20),Z4763,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5659,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6952,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u103 Z346 103),Z3732,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1195,Z4973,Z1195,Z1195⟩,⟨Z1853,(R (R Z6043 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u20 Z2647 20),Z7371,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z516,Z4070,Z516,Z516⟩,⟨Z1341,(R (R Z5137 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2045,Z6378,Z2045,Z2045⟩,⟨Z2859,(R (R (R Z7486 u16 16) u80 80) u122 122),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z3305 126),Z7802,(R u1 Z38 1)⟩,⟨(R Z771 u80 80),Z4518,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 Z2285 124),Z6806,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z261,Z3534,Z261,Z261⟩,⟨Z1096,(R (R Z4825 u63 63) u127 127),Z1096,Z1096⟩,⟨(R u106 Z1752 106),Z5721,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2508 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3797,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1211,Z5006,Z1211,Z1211⟩,⟨Z1870,Z6146,Z1870,Z1870⟩,⟨Z2757,(R (R Z7415 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z550,Z4143,Z550,Z550⟩,⟨Z1381,Z5208,Z1381,Z1381⟩,⟨(R u103 Z2063 103),Z6458,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2879,Z7516,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,Z4606,Z927,Z927⟩,⟨(R u29 Z1554 29),Z5542,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),Z6833,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z289,Z3615,Z289,Z289⟩,⟨Z1133,Z4871,Z1133,Z1133⟩,⟨Z1799,Z5802,Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z7120,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3852,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1237,Z5059,Z1237,Z1237⟩,⟨Z1949,Z6254,Z1949,Z1949⟩,⟨(R u126 Z2780 126),(R (R Z7436 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z574,Z4213,Z574,Z574⟩,⟨Z1410,Z5242,Z1410,Z1410⟩,⟨(R u106 Z2166 106),Z6546,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R (R Z2967 u42 42) u60 60) u62 62),Z7555,(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R (R Z2967 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,(R (R Z4720 u63 63) u127 127),Z988,Z988⟩,⟨Z1628,Z5603,Z1628,Z1628⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3649,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1167,Z4926,Z1167,Z1167⟩,⟨Z1829,Z5982,Z1829,Z1829⟩,⟨(R u49 Z2586 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z491,Z4002,Z491,Z491⟩,⟨(R u93 Z1292 93),Z5098,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2013 103),(R (R Z6322 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2841,(R (R Z7459 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z605,Z4350,Z605,Z605⟩,⟨(R u124 Z1443 124),Z5280,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2223,Z6650,Z2223,Z2223⟩,⟨(R u124 Z3034 124),Z7604,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),Z7691,(R u65 Z25 65)⟩,⟨Z714,(R (R Z4466 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1485 93),Z5454,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z6785 u16 16) u80 80),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩⟩,⟨⟨Z189,Z3493,Z189,Z189⟩,⟨(R u20 Z1009 20),Z4775,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5675,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),Z6959,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z356,Z3756,Z356,Z356⟩,⟨Z1199,Z4982,Z1199,Z1199⟩,⟨Z1857,Z6058,Z1857,Z1857⟩,⟨(R u124 Z2665 124),(R (R Z7401 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z531,Z4102,Z531,Z531⟩,⟨Z1350,Z5148,Z1350,Z1350⟩,⟨Z2049,Z6398,Z2049,Z2049⟩,⟨Z2866,Z7490,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z776,(R (R Z4550 u63 63) u127 127),Z776,Z776⟩,⟨(R u29 Z1508 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),Z6812,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z267,Z3564,Z267,Z267⟩,⟨Z1111,Z4843,Z1111,Z1111⟩,⟨(R u106 Z1756 106),(R (R Z5742 u63 63) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2512 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z389,Z3814,Z389,Z389⟩,⟨Z1215,Z5015,Z1215,Z1215⟩,⟨(R u109 Z1906 109),Z6182,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,(R (R Z7422 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z557,Z4166,Z557,Z557⟩,⟨Z1391,Z5213,Z1391,Z1391⟩,⟨Z2068,(R Z6482 u122 122),Z2068,Z2068⟩,⟨Z2884,Z7526,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3359,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z933 u84 84),(R (R Z4618 u63 63) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1565 29),Z5572,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z6863,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z293,Z3619,Z293,Z293⟩,⟨Z1139,(R (R Z4897 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1815,(R (R Z5813 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3857,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1247,Z5067,Z1247,Z1247⟩,⟨Z1963,Z6278,Z1963,Z1963⟩,⟨(R (R Z2811 u39 39) u63 63),(R (R Z7442 u16 16) u80 80),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨Z581,Z4238,Z581,Z581⟩,⟨Z1414,Z5253,Z1414,Z1414⟩,⟨(R (R u106 Z2184 106) u110 110),Z6567,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R (R Z2971 u42 42) u62 62),Z7569,(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3427,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z993 20),Z4737,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1632 u16 16),Z5611,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2452,(R (R Z6937 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨Z331,Z3675,Z331,Z331⟩,⟨Z1175,Z4933,Z1175,Z1175⟩,⟨Z1833,Z5998,Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,Z4014,Z497,Z497⟩,⟨Z1309,Z5110,Z1309,Z1309⟩,⟨(R u103 Z2023 103),(R (R (R Z6338 u16 16) u80 80) u122 122),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2845,(R (R Z7463 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4368 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1451,Z5299,Z1451,Z1451⟩,⟨Z2231,Z6694,Z2231,Z2231⟩,⟨(R u124 Z3084 124),Z7622,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3095 124),Z7637,(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4406,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),Z5425,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2239,Z6730,Z2239,Z2239⟩⟩,⟨⟨(R u20 Z158 20),Z3452,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z998 20),Z4745,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1653 u80 80),Z5638,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2460 u16 16),(R (R Z6942 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u103 Z336 103),Z3691,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1183,Z4956,Z1183,Z1183⟩,⟨Z1841,Z6022,Z1841,Z1841⟩,⟨(R u113 Z2613 113),Z7316,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,Z4034,Z502,Z502⟩,⟨Z1322,Z5122,Z1322,Z1322⟩,⟨(R u103 Z2028 103),Z6351,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2850,(R (R Z7473 u16 16) u80 80),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3264,Z7753,(R u65 Z30 65)⟩,⟨Z724,Z4479,Z724,Z724⟩,⟨(R u93 Z1491 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2276 124),Z6793,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z194,Z3510,Z194,Z194⟩,⟨(R u93 Z1070 93),Z4804,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1733 u42 42),(R (R Z5704 u63 63) u127 127),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2496 49),Z6977,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z365,Z3762,Z365,Z365⟩,⟨Z1204,Z4992,Z1204,Z1204⟩,⟨Z1862,Z6078,Z1862,Z1862⟩,⟨(R u49 Z2682 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z542,(R (R Z4119 u63 63) u127 127),Z542,Z542⟩,⟨(R Z1358 u122 122),(R (R Z5164 u63 63) u127 127),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R Z2055 u39 39),Z6418,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2871,Z7500,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4570,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2304 45),Z6822,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z281,Z3589,Z281,Z281⟩,⟨Z1119,Z4855,Z1119,Z1119⟩,⟨(R Z1787 u39 39),Z5757,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),Z7086,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3829,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u20 Z1220 20),(R (R Z5028 u63 63) u127 127),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1937,Z6210,Z1937,Z1937⟩,⟨Z2772,(R (R Z7427 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z563,(R (R Z4187 u63 63) u127 127),Z563,Z563⟩,⟨Z1401,Z5224,Z1401,Z1401⟩,⟨Z2075,Z6502,Z2075,Z2075⟩,⟨Z2890,Z7533,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3382,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z979,(R (R Z4691 u63 63) u127 127),Z979,Z979⟩,⟨(R u93 Z1590 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),(R Z6882 u122 122),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z298,Z3637,Z298,Z298⟩,⟨Z1145,Z4909,Z1145,Z1145⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z7205,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z471,Z3881,Z471,Z471⟩,⟨(R Z1252 u84 84),Z5089,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R Z1974 u110 110),(R (R Z6298 u16 16) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u103 Z2819 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z590 u16 16),Z4314,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u20 Z1421 20),Z5264,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2193,Z6602,Z2193,Z2193⟩,⟨(R (R Z3022 u60 60) u63 63),Z7576,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (R Z3099 u122 122) 124),Z7659,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4420 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5432,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,Z6767,Z2247,Z2247⟩⟩,⟨⟨Z163,Z3458,Z163,Z163⟩,⟨(R u20 Z1002 20),Z4753,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1657 u80 80),(R (R Z5649 u63 63) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2469,Z6947,Z2469,Z2469⟩⟩,⟨⟨Z343,Z3726,Z343,Z343⟩,⟨Z1191,(R (R Z4965 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1850,Z6038,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z7336,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z506,(R (R Z4047 u63 63) u127 127),Z506,Z506⟩,⟨Z1330,Z5129,Z1330,Z1330⟩,⟨Z2042,Z6362,Z2042,Z2042⟩,⟨Z2854,(R (R Z7482 u16 16) u80 80),Z2854,Z2854⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R u124 Z3302 124) 126),Z7793,Z35⟩,⟨(R Z748 u16 16),(R (R Z4511 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5475,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6800,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩⟩,⟨⟨Z244,Z3530,Z244,Z244⟩,⟨(R u93 Z1083 93),Z4815,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1737 u42 42),Z5713,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2505 49),Z7054,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3793,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u20 Z1208 20),(R (R Z5001 u63 63) u127 127),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1866,Z6114,Z1866,Z1866⟩,⟨(R Z2731 u125 125),(R (R Z7410 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,⟨Z1368,Z5183,Z1368,Z1368⟩,⟨(R u103 Z2060 103),Z6446,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2876,Z7506,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z894 20),(R (R Z4587 u63 63) u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5537,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2318 109),Z6829,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z286,Z3595,Z286,Z286⟩,⟨Z1125,Z4864,Z1125,Z1125⟩,⟨(R u103 Z1796 103),(R (R Z5778 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2523 49),Z7093,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3845,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1231,(R (R Z5050 u63 63) u127 127),Z1231,Z1231⟩,⟨Z1946,Z6238,Z1946,Z1946⟩,⟨Z2776,(R (R (R Z7431 u16 16) u80 80) u122 122),Z2776,Z2776⟩⟩,⟨⟨Z568,Z4203,Z568,Z568⟩,⟨Z1407,(R (R Z5234 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6534,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2933 113),Z7550,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3394,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z984 u84 84),(R (R Z4708 u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1606,(R (R Z5597 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z314,Z3644,Z314,Z314⟩,⟨Z1154,Z4916,Z1154,Z1154⟩,⟨Z1826,(R (R Z5970 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z7231,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z486,Z3983,Z486,Z486⟩,⟨(R u93 Z1281 93),Z5093,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2009 103),(R (R Z6310 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2832 103),(R (R Z7453 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z599,Z4326,Z599,Z599⟩,⟨(R u20 Z1430 20),Z5273,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2209,Z6630,Z2209,Z2209⟩,⟨(R u124 Z3028 124),(R Z7585 u122 122),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3103 124),Z7672,(R u65 Z22 65)⟩,⟨(R Z694 u16 16),Z4435,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1477 29),Z5449,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R Z6782 u16 16) u80 80),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩⟩,⟨⟨Z182,Z3464,Z182,Z182⟩,⟨(R u20 Z1006 20),(R (R Z4767 u63 63) u127 127),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5662 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6953,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z347,Z3733,Z347,Z347⟩,⟨Z1196,Z4975,Z1196,Z1196⟩,⟨Z1854,Z6046,Z1854,Z1854⟩,⟨(R Z2649 u60 60),(R (R Z7398 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z518,Z4074,Z518,Z518⟩,⟨Z1344,Z5139,Z1344,Z1344⟩,⟨Z2046,Z6386,Z2046,Z2046⟩,⟨Z2860,(R (R (R Z7487 u16 16) u80 80) u122 122),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z3306 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),Z4534,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),Z5495,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 Z2287 124),Z6807,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z262,Z3536,Z262,Z262⟩,⟨Z1101,Z4828,Z1101,Z1101⟩,⟨(R u106 Z1753 106),(R (R Z5724 u63 63) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2509 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z380,Z3799,Z380,Z380⟩,⟨(R u20 Z1212 20),Z5007,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1871,Z6154,Z1871,Z1871⟩,⟨(R Z2758 u62 62),(R (R Z7417 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z551,Z4146,Z551,Z551⟩,⟨Z1382,Z5209,Z1382,Z1382⟩,⟨(R u103 Z2064 103),Z6466,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2881,Z7522,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z930 u84 84),Z4607,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1555 29),Z5545,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2324 109),Z6847,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z290,Z3616,Z290,Z290⟩,⟨Z1134,Z4872,Z1134,Z1134⟩,⟨(R u103 Z1808 103),Z5803,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2527 49),Z7176,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1241,Z5060,Z1241,Z1241⟩,⟨Z1950,Z6258,Z1950,Z1950⟩,⟨Z2783,(R (R Z7437 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z575,Z4215,Z575,Z575⟩,⟨Z1411,Z5243,Z1411,Z1411⟩,⟨(R u106 Z2171 106),Z6554,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7556,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3415,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z990 20),Z4733,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1629 u16 16),Z5604,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2435,(R (R Z6934 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z328,Z3651,Z328,Z328⟩,⟨Z1169,Z4927,Z1169,Z1169⟩,⟨Z1830,Z5986,Z1830,Z1830⟩,⟨(R u49 Z2587 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4003,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1293 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2016 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2842,(R (R Z7460 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z606,Z4354,Z606,Z606⟩,⟨Z1445,Z5281,Z1445,Z1445⟩,⟨Z2224,Z6651,Z2224,Z2224⟩,⟨(R u124 Z3035 124),Z7611,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z7699,(R u65 Z26 65)⟩,⟨(R (R Z719 u80 80) u110 110),(R (R Z4467 u63 63) u127 127),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1486 93),Z5455,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2270 106),(R (R Z6786 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R Z190 u84 84),Z3495,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1011 20),(R (R Z4783 u63 63) u127 127),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5679 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2491 49),Z6960,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z357,Z3758,Z357,Z357⟩,⟨Z1200,Z4985,Z1200,Z1200⟩,⟨Z1858,Z6062,Z1858,Z1858⟩,⟨(R u124 Z2668 124),(R (R Z7402 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z536,Z4104,Z536,Z536⟩,⟨Z1354,(R (R Z5156 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2050,Z6402,Z2050,Z2050⟩,⟨Z2867,Z7491,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4551 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),(R Z6815 u122 122),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z270,Z3566,Z270,Z270⟩,⟨Z1114,(R (R Z4848 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u106 Z1758 106),Z5743,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2513 113),Z7082,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z391,Z3816,Z391,Z391⟩,⟨Z1216,Z5016,Z1216,Z1216⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6186,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2764,(R (R Z7423 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z559,Z4170,Z559,Z559⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨Z2069,Z6486,Z2069,Z2069⟩,⟨Z2885,Z7527,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3372,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,(R (R Z4619 u63 63) u127 127),Z934,Z934⟩,⟨(R u29 Z1567 29),Z5573,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2333 45),Z6868,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z294,Z3620,Z294,Z294⟩,⟨Z1140,(R (R Z4900 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1818,Z5853,Z1818,Z1818⟩,⟨(R u49 Z2532 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1248 u84 84),Z5068,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1966,Z6286,Z1966,Z1966⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z7443 u16 16) u80 80),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z585,Z4239,Z585,Z585⟩,⟨(R u20 Z1415 20),(R (R Z5257 u63 63) u127 127),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6570,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R (R (R Z2972 u42 42) u60 60) u62 62),Z7570,(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R (R Z2972 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3430,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z994 20),Z4738,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1637,(R (R Z5616 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2456,(R (R Z6938 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨Z332,Z3677,Z332,Z332⟩,⟨Z1179,(R (R Z4936 u63 63) u127 127),Z1179,Z1179⟩,⟨Z1834,Z6002,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z7310,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4015,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1310,Z5111,Z1310,Z1310⟩,⟨(R u103 Z2024 103),(R (R (R Z6339 u16 16) u80 80) u122 122),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2846,(R (R Z7466 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z615,Z4370,Z615,Z615⟩,⟨(R u124 Z1452 124),(R (R Z5302 u63 63) u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2235,Z6710,Z2235,Z2235⟩,⟨(R u124 Z3085 124),Z7633,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3096 124),(R Z7640 u122 122),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4417 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),Z5426,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2240,(R (R Z6733 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨Z159,Z3454,Z159,Z159⟩,⟨(R u20 Z999 20),Z4747,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1654,Z5639,Z1654,Z1654⟩,⟨(R Z2461 u16 16),(R (R Z6944 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z340,Z3716,Z340,Z340⟩,⟨Z1184,Z4960,Z1184,Z1184⟩,⟨Z1845,Z6026,Z1845,Z1845⟩,⟨(R u113 Z2614 113),Z7318,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4035,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1323,Z5123,Z1323,Z1323⟩,⟨(R u103 Z2029 103),Z6354,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2851,(R (R Z7477 u16 16) u80 80),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3284,Z7775,(R u65 Z31 65)⟩,⟨(R Z745 u16 16),Z4494,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1493 93),Z5464,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2277,Z6794,Z2277,Z2277⟩⟩,⟨⟨(R u1 Z195 1),Z3512,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z4807,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1734 u42 42),Z5708,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2497 49),Z6981,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z366,Z3763,Z366,Z366⟩,⟨Z1205,Z4996,Z1205,Z1205⟩,⟨Z1863,Z6086,Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z543,(R (R Z4120 u63 63) u127 127),Z543,Z543⟩,⟨(R Z1359 u122 122),Z5178,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u103 Z2057 103),Z6422,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2872,Z7501,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4572,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5532,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2305 45),Z6823,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z282,Z3591,Z282,Z282⟩,⟨Z1120,(R (R Z4858 u63 63) u127 127),Z1120,Z1120⟩,⟨(R Z1788 u39 39),(R (R Z5760 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2519 113),Z7088,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3830,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1221,Z5042,Z1221,Z1221⟩,⟨Z1940,Z6218,Z1940,Z1940⟩,⟨Z2773,(R (R Z7428 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z564,(R (R Z4188 u63 63) u127 127),Z564,Z564⟩,⟨Z1403,Z5226,Z1403,Z1403⟩,⟨Z2082,Z6506,Z2082,Z2082⟩,⟨Z2891,Z7537,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3384,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z980,(R (R Z4692 u63 63) u127 127),Z980,Z980⟩,⟨(R u93 Z1591 93),Z5587,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z299,Z3639,Z299,Z299⟩,⟨Z1146,Z4910,Z1146,Z1146⟩,⟨Z1823,Z5958,Z1823,Z1823⟩,⟨(R u113 Z2555 113),Z7208,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z476,Z3887,Z476,Z476⟩,⟨(R Z1253 u84 84),Z5090,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 Z2004 103),(R (R Z6302 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2820,(R (R Z7448 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R Z591 u16 16),Z4317,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u20 Z1424 20),(R (R Z5267 u63 63) u127 127),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2197,Z6606,Z2197,Z2197⟩,⟨(R Z3023 u60 60),Z7577,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 (R Z3100 u122 122) 124),Z7666,(R u65 Z19 65)⟩,⟨Z671,Z4422,Z671,Z671⟩,⟨(R u29 Z1474 29),Z5438,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2249,(R (R Z6779 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z172,Z3460,Z172,Z172⟩,⟨(R u20 Z1003 20),Z4756,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1658 u80 80),Z5653,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2478,Z6948,Z2478,Z2478⟩⟩,⟨⟨(R u103 Z344 103),Z3729,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1192,Z4966,Z1192,Z1192⟩,⟨Z1851,(R (R Z6041 u16 16) u80 80),Z1851,Z1851⟩,⟨Z2626,Z7354,Z2626,Z2626⟩⟩,⟨⟨Z512,(R (R Z4048 u63 63) u127 127),Z512,Z512⟩,⟨Z1335,Z5132,Z1335,Z1335⟩,⟨Z2043,Z6366,Z2043,Z2043⟩,⟨Z2856,(R (R Z7484 u16 16) u80 80),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R u124 Z3303 124) 126),(R Z7795 u122 122),(R u1 Z36 1)⟩,⟨Z767,(R (R Z4512 u63 63) u127 127),Z767,Z767⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨(R u106 Z2283 106),(R Z6803 u122 122),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z247,Z3531,Z247,Z247⟩,⟨Z1091,Z4817,Z1091,Z1091⟩,⟨(R u106 Z1749 106),(R (R Z5716 u63 63) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2506 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3794,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1209,Z5002,Z1209,Z1209⟩,⟨Z1867,Z6126,Z1867,Z1867⟩,⟨Z2734,(R (R Z7411 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z547,Z4134,Z547,Z547⟩,⟨Z1370,(R (R Z5186 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u103 Z2061 103),Z6450,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2877,(R Z7509 u122 122),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R (R Z4588 u63 63) u127 127),Z908,Z908⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5538,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2319 109),Z6830,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z287,Z3613,Z287,Z287⟩,⟨Z1128,(R (R Z4867 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u103 Z1797 103),(R (R Z5782 u63 63) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2524 49),Z7094,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3847,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1235,(R (R Z5053 u63 63) u127 127),Z1235,Z1235⟩,⟨Z1947,Z6242,Z1947,Z1947⟩,⟨(R u126 Z2777 126),(R (R Z7432 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z569,Z4210,Z569,Z569⟩,⟨Z1408,Z5238,Z1408,Z1408⟩,⟨(R u109 Z2121 109),Z6538,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),Z7551,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z985 u84 84),(R (R Z4718 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1624,Z5598,Z1624,Z1624⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6918,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3645,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1155,(R (R Z4920 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1827,Z5974,Z1827,Z1827⟩,⟨(R u49 Z2578 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z488,Z3990,Z488,Z488⟩,⟨(R u93 Z1286 93),Z5096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2010 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2835 u127 127),(R (R Z7454 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z600,Z4334,Z600,Z600⟩,⟨Z1440,(R (R Z5276 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2210,Z6638,Z2210,Z2210⟩,⟨(R u124 Z3029 124),Z7587,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 (R Z3104 u122 122) 124),Z7681,(R u65 Z23 65)⟩,⟨(R Z695 u16 16),Z4450,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1483 29),Z5450,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z6783 u16 16) u80 80),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩⟩,⟨⟨Z185,Z3465,Z185,Z185⟩,⟨(R u20 Z1007 20),Z4771,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5666,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6957,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z353,Z3735,Z353,Z353⟩,⟨Z1197,(R (R Z4978 u63 63) u127 127),Z1197,Z1197⟩,⟨Z1855,Z6050,Z1855,Z1855⟩,⟨(R u124 Z2659 124),(R (R Z7399 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z519,Z4078,Z519,Z519⟩,⟨Z1345,Z5143,Z1345,Z1345⟩,⟨Z2047,(R Z6391 u122 122),Z2047,Z2047⟩,⟨Z2864,(R (R Z7488 u16 16) u80 80),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3307 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),Z4536,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 Z2288 124),Z6810,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z263,Z3542,Z263,Z263⟩,⟨Z1107,Z4834,Z1107,Z1107⟩,⟨Z1754,Z5738,Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z385,Z3811,Z385,Z385⟩,⟨(R u20 Z1213 20),Z5008,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6174 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2760 u62 62),(R (R Z7419 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z555,Z4152,Z555,Z555⟩,⟨Z1383,Z5211,Z1383,Z1383⟩,⟨(R u103 Z2065 103),Z6470,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2882,Z7524,Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z88,Z3353,Z88,Z88⟩,⟨(R Z931 u84 84),Z4608,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1556 29),Z5553,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2326 109),Z6855,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z291,Z3617,Z291,Z291⟩,⟨Z1137,(R (R Z4875 u63 63) u127 127),Z1137,Z1137⟩,⟨(R u103 Z1809 103),(R (R Z5806 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2528 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3855,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1242,Z5062,Z1242,Z1242⟩,⟨Z1956,Z6262,Z1956,Z1956⟩,⟨Z2787,(R (R Z7438 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z579,Z4218,Z579,Z579⟩,⟨Z1412,(R (R Z5246 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u106 Z2177 106),Z6562,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R (R Z2969 u42 42) u60 60) u62 62),Z7560,(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R (R Z2969 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z991 20),Z4734,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1630 u16 16),(R (R Z5607 u63 63) u127 127),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2440,(R (R Z6935 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨Z329,Z3654,Z329,Z329⟩,⟨Z1170,Z4931,Z1170,Z1170⟩,⟨Z1831,Z5990,Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4006,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1304,Z5104,Z1304,Z1304⟩,⟨(R u103 Z2021 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2843,(R (R Z7461 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z611,(R (R Z4366 u63 63) u127 127),Z611,Z611⟩,⟨(R u124 Z1446 124),(R (R Z5284 u63 63) u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2225,Z6658,Z2225,Z2225⟩,⟨(R Z3051 u127 127),Z7612,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),(R Z7730 u122 122),(R u65 Z27 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4470,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1487 93),Z5458,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z6787 u16 16) u80 80),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩⟩,⟨⟨(R Z191 u84 84),Z3500,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1015 20),Z4799,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5693,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2492 49),Z6971,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z359,Z3759,Z359,Z359⟩,⟨Z1201,Z4986,Z1201,Z1201⟩,⟨Z1859,Z6066,Z1859,Z1859⟩,⟨(R u124 Z2671 124),(R (R Z7403 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z538,Z4106,Z538,Z538⟩,⟨(R Z1355 u122 122),Z5159,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R Z2051 u39 39),Z6406,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2868,Z7494,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4552 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z5515,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2300 45),Z6817,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z275,Z3572,Z275,Z275⟩,⟨Z1116,Z4849,Z1116,Z1116⟩,⟨Z1761,(R (R Z5746 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z7083,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z392,Z3818,Z392,Z392⟩,⟨Z1217,(R (R Z5020 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6190,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u126 Z2768 126),(R (R Z7424 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z560,Z4174,Z560,Z560⟩,⟨Z1395,Z5217,Z1395,Z1395⟩,⟨Z2070,Z6490,Z2070,Z2070⟩,⟨Z2886,Z7529,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3373,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,(R (R Z4620 u63 63) u127 127),Z936,Z936⟩,⟨(R u93 Z1580 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2338 45),Z6873,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z295,Z3632,Z295,Z295⟩,⟨Z1142,Z4904,Z1142,Z1142⟩,⟨Z1819,(R (R Z5856 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2549 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨(R Z1249 u84 84),Z5069,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1969,(R (R Z6293 u16 16) u80 80),Z1969,Z1969⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7444 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4250 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1416,Z5259,Z1416,Z1416⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6574,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z2999,Z7571,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z995 20),Z4740,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1641,Z5620,Z1641,Z1641⟩,⟨(R Z2457 u16 16),(R (R Z6939 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z333 103),Z3679,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1180,Z4953,Z1180,Z1180⟩,⟨Z1835,Z6006,Z1835,Z1835⟩,⟨(R u113 Z2604 113),Z7311,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,Z4016,Z499,Z499⟩,⟨Z1315,(R (R Z5114 u63 63) u127 127),Z1315,Z1315⟩,⟨(R u103 Z2025 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2847,(R (R Z7467 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z616 u80 80),Z4378,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1455 124),(R (R Z5306 u63 63) u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2236,(R (R Z6716 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u124 Z3086 124),Z7634,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3097 124),Z7641,(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4418 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),Z5427,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,(R (R Z6749 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨(R u20 Z160 20),Z3455,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1000 20),(R (R Z4750 u63 63) u127 127),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1655 u80 80),(R (R Z5642 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2466,(R (R Z6945 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u103 Z341 103),Z3719,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1186,Z4961,Z1186,Z1186⟩,⟨Z1847,Z6030,Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z7320,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4036,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1327,(R (R Z5126 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2030,Z6355,Z2030,Z2030⟩,⟨Z2852,(R (R Z7478 u16 16) u80 80),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3285 u60 60) u62 62) u63 63),Z7781,(R u65 Z32 65)⟩,⟨(R Z746 u16 16),Z4498,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1494 93),Z5467,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2278 124),Z6795,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3527,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),Z4809,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,Z5711,Z1735,Z1735⟩,⟨(R u49 Z2498 49),Z6984,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z369,Z3764,Z369,Z369⟩,⟨(R u20 Z1206 20),Z4997,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1864,Z6094,Z1864,Z1864⟩,⟨(R u113 Z2713 113),(R (R (R Z7408 u16 16) u80 80) u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z544,Z4122,Z544,Z544⟩,⟨Z1360,Z5179,Z1360,Z1360⟩,⟨(R u103 Z2058 103),Z6426,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2873,Z7503,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3327,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4575,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5533,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2309 45),(R Z6826 u122 122),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z284,Z3593,Z284,Z284⟩,⟨Z1121,Z4859,Z1121,Z1121⟩,⟨Z1789,Z5774,Z1789,Z1789⟩,⟨(R u113 Z2521 113),Z7089,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z402,Z3842,Z402,Z402⟩,⟨Z1229,Z5043,Z1229,Z1229⟩,⟨Z1943,(R (R Z6234 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u126 Z2774 126),(R (R Z7429 u16 16) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z565,Z4194,Z565,Z565⟩,⟨Z1404,Z5229,Z1404,Z1404⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6510,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2893,Z7538,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3385,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z981,(R (R Z4706 u63 63) u127 127),Z981,Z981⟩,⟨(R u93 Z1593 93),Z5589,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z6887,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z300,Z3641,Z300,Z300⟩,⟨Z1147,Z4912,Z1147,Z1147⟩,⟨Z1824,Z5962,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z7209,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3974,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1254,Z5091,Z1254,Z1254⟩,⟨(R u103 Z2006 103),(R (R Z6303 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2823 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z593,Z4319,Z593,Z593⟩,⟨Z1425,Z5268,Z1425,Z1425⟩,⟨Z2198,Z6622,Z2198,Z2198⟩,⟨(R (R Z3024 u60 60) u63 63),Z7580,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 (R Z3101 u122 122) 124),Z7667,(R u65 Z20 65)⟩,⟨(R Z692 u16 16),Z4423,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1475 29),Z5439,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2251,(R (R Z6780 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z174,Z3462,Z174,Z174⟩,⟨(R u20 Z1004 20),Z4757,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1659,Z5658,Z1659,Z1659⟩,⟨(R Z2482 u110 110),Z6949,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨(R u103 Z345 103),Z3730,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1193,Z4968,Z1193,Z1193⟩,⟨Z1852,(R (R Z6042 u16 16) u80 80),Z1852,Z1852⟩,⟨Z2628,Z7362,Z2628,Z2628⟩⟩,⟨⟨Z513,Z4050,Z513,Z513⟩,⟨Z1336,Z5133,Z1336,Z1336⟩,⟨Z2044,Z6374,Z2044,Z2044⟩,⟨Z2857,(R (R Z7485 u16 16) u80 80),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 Z3304 126),(R Z7800 u122 122),(R u1 Z37 1)⟩,⟨Z769,Z4514,Z769,Z769⟩,⟨(R u29 Z1501 29),Z5477,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6805,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩⟩,⟨⟨Z255,Z3533,Z255,Z255⟩,⟨Z1095,Z4822,Z1095,Z1095⟩,⟨Z1751,Z5720,Z1751,Z1751⟩,⟨(R u113 Z2507 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3795,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1210,Z5003,Z1210,Z1210⟩,⟨Z1869,Z6142,Z1869,Z1869⟩,⟨Z2750,(R (R Z7412 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z548,Z4142,Z548,Z548⟩,⟨Z1380,(R (R Z5189 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u103 Z2062 103),Z6454,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2878,Z7511,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z4598,Z926,Z926⟩,⟨Z1553,(R (R Z5541 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u109 Z2321 109),Z6831,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z288,Z3614,Z288,Z288⟩,⟨Z1132,Z4870,Z1132,Z1132⟩,⟨(R u103 Z1798 103),(R (R Z5785 u63 63) u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2525 49),Z7095,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z406,Z3848,Z406,Z406⟩,⟨Z1236,Z5058,Z1236,Z1236⟩,⟨Z1948,Z6246,Z1948,Z1948⟩,⟨(R u126 Z2778 126),(R (R Z7433 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z573,Z4211,Z573,Z573⟩,⟨Z1409,Z5241,Z1409,Z1409⟩,⟨(R u109 Z2122 109),Z6542,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2942 u122 122) u125 125),Z7553,(R (R Z2942 u122 122) u125 125),(R (R Z2942 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3397,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z986 u84 84),(R (R Z4719 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1627 u16 16),Z5599,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3647,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1158,Z4925,Z1158,Z1158⟩,⟨Z1828,Z5978,Z1828,Z1828⟩,⟨(R u49 Z2579 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u106 Z489 106),Z3994,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1287 93),Z5097,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2011 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2840,(R (R Z7455 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z601,Z4348,Z601,Z601⟩,⟨Z1442,Z5279,Z1442,Z1442⟩,⟨Z2211,Z6646,Z2211,Z2211⟩,⟨(R u124 Z3033 124),Z7596,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3199 126),Z7688,(R u65 Z24 65)⟩,⟨Z696,Z4455,Z696,Z696⟩,⟨(R u93 Z1484 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2267 u60 60),(R (R Z6784 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R Z188 u84 84),Z3467,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1008 20),Z4773,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5671 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6958,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z354,Z3741,Z354,Z354⟩,⟨Z1198,Z4980,Z1198,Z1198⟩,⟨Z1856,Z6054,Z1856,Z1856⟩,⟨(R u124 Z2662 124),(R (R Z7400 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,⟨Z1347,(R (R Z5147 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2048,Z6394,Z2048,Z2048⟩,⟨Z2865,Z7489,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3308 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),Z4538,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),Z5499,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2297 45),Z6811,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z264,Z3563,Z264,Z264⟩,⟨Z1108,(R (R Z4837 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u106 Z1755 106),Z5739,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2511 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z386,Z3813,Z386,Z386⟩,⟨(R u20 Z1214 20),(R (R Z5011 u63 63) u127 127),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z1905 109),Z6178,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2762 126),(R (R Z7421 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z556,Z4154,Z556,Z556⟩,⟨Z1388,Z5212,Z1388,Z1388⟩,⟨(R u103 Z2066 103),Z6478,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2883,Z7525,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3355,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z932 u84 84),(R (R Z4617 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z6862,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩⟩,⟨⟨Z292,Z3618,Z292,Z292⟩,⟨Z1138,(R (R Z4893 u63 63) u127 127),Z1138,Z1138⟩,⟨(R u103 Z1810 103),(R (R Z5810 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2530 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3856,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1243,Z5064,Z1243,Z1243⟩,⟨Z1962,Z6270,Z1962,Z1962⟩,⟨(R Z2810 u39 39),(R (R (R Z7441 u16 16) u80 80) u122 122),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z580,Z4219,Z580,Z580⟩,⟨Z1413,Z5248,Z1413,Z1413⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6566,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R Z2970 u42 42) u60 60),Z7567,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3422,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z992 20),Z4736,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1631 u16 16),Z5608,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2443,(R (R Z6936 u16 16) u80 80),Z2443,Z2443⟩⟩,⟨⟨(R u103 Z330 103),Z3672,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1172,Z4932,Z1172,Z1172⟩,⟨Z1832,Z5994,Z1832,Z1832⟩,⟨(R u49 Z2591 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,⟨Z1307,Z5106,Z1307,Z1307⟩,⟨(R u103 Z2022 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2844,(R (R Z7462 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4367 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1449 124),Z5298,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2229,Z6666,Z2229,Z2229⟩,⟨(R u124 Z3083 124),Z7617,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 (R (R Z3208 u110 110) u125 125) 126),Z7740,(R u65 Z28 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4471,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2272 106),(R (R Z6791 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R Z192 u84 84),Z3501,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1042,Z4800,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5697 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),Z6974,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z360,Z3760,Z360,Z360⟩,⟨(R u20 Z1202 20),(R (R Z4990 u63 63) u127 127),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1860,Z6070,Z1860,Z1860⟩,⟨(R Z2677 u84 84),(R (R Z7404 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z539,(R (R Z4117 u63 63) u127 127),Z539,Z539⟩,⟨(R Z1356 u122 122),Z5160,(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨(R Z2052 u39 39),Z6410,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2869,Z7495,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4556,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2301 45),Z6818,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z276,Z3574,Z276,Z276⟩,⟨Z1117,Z4850,Z1117,Z1117⟩,⟨Z1765,(R (R Z5749 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z7084,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z395,Z3821,Z395,Z395⟩,⟨(R u20 Z1218 20),Z5023,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1924,Z6194,Z1924,Z1924⟩,⟨(R u126 Z2769 126),(R (R Z7425 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z561,Z4175,Z561,Z561⟩,⟨Z1396,Z5218,Z1396,Z1396⟩,⟨Z2072,Z6494,Z2072,Z2072⟩,⟨Z2887,Z7530,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3375,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z941 20),Z4678,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1581 93),Z5577,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,Z6877,Z2382,Z2382⟩⟩,⟨⟨Z296,Z3633,Z296,Z296⟩,⟨Z1143,Z4906,Z1143,Z1143⟩,⟨Z1820,(R (R Z5859 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z7202,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨(R Z1250 u84 84),(R (R Z5072 u63 63) u127 127),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z1971 u110 110),(R (R Z6294 u16 16) u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u103 Z2816 103),(R (R Z7445 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4251 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u20 Z1418 20),Z5262,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6578,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7572,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨Z139,Z3437,Z139,Z139⟩,⟨(R u20 Z996 20),Z4741,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1643,Z5621,Z1643,Z1643⟩,⟨(R Z2458 u16 16),(R (R Z6940 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z334,Z3689,Z334,Z334⟩,⟨Z1181,Z4954,Z1181,Z1181⟩,⟨Z1836,Z6014,Z1836,Z1836⟩,⟨(R u113 Z2605 113),Z7313,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4030,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1316,Z5117,Z1316,Z1316⟩,⟨(R u103 Z2026 103),(R (R Z6346 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2848,(R (R Z7468 u16 16) u80 80),Z2848,Z2848⟩⟩,⟨⟨(R Z617 u80 80),Z4386,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 Z1458 124),(R (R Z5309 u63 63) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2237,Z6717,Z2237,Z2237⟩,⟨(R u124 Z3087 124),Z7635,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35041 ok35041)
