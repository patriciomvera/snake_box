import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s28116 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1135019267223158860) (lf 90119) (lf 90119)) (node (lf 134702591025301) (lf 698134917183275016) (lf 134702591025301) (lf 134702591025301)) (node (lf 138553499295948) (lf 738665108900970504) (lf 138553499295948) (lf 138553499295948)) (node (lf 8389402689) (lf 1062940778772693030) (lf 8389402689) (lf 8389402689))) (node (node (lf 112711552835723) (lf 7896017198347805163550) (lf 112711552835723) (lf 112711552835723)) (node (lf 8523358271) (lf 85221681004558) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 8560172032700990390284) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 9076861042636729712710) (lf 3293509) (lf 3293509))) (node (node (lf 2326540) (lf 1135001672419491884) (lf 2326540) (lf 2326540)) (node (lf 1044953874766004360) (lf 1130533259848810532) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9298226494919463764140) (lf 882788000269369366) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3219847)) (node (node (lf 59926672416805) (lf 1144013269854961716) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 891820488761327684) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781798452) (lf 1044917583901753366) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 1135014320024813612))) (node (node (node (lf 7158066364012550996100) (lf 1008923977362178134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512784544167936022) (lf 1130512367248523272) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 14967038111) (lf 1044936277747367944) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 127555697705008) (lf 3244301) (lf 3244301))) (node (node (lf 11745353871) (lf 9371864810638310735902) (lf 11745353871) (lf 11745353871)) (node (lf 12953559225) (lf 91269868191782) (lf 12953559225) (lf 12953559225)) (node (lf 16577847527) (lf 882786900355088398) (lf 16577847527) (lf 16577847527)) (lf 3244369)) (node (node (lf 1581215) (lf 8264952088618760306734) (lf 1581215) (lf 1581215)) (node (lf 12249124496039062568972) (lf 1130517866820010022) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203773452463) (lf 972868788909965350) (lf 140203773452463) (lf 140203773452463)) (lf 774708756708950046)) (node (node (lf 1433647) (lf 9371864829330008408128) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 1044943975603830854) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783959) (lf 7231871364596804927524) (lf 17114783959) (lf 17114783959)) (lf 1135002774548742190))) (node (node (node (lf 1105927) (lf 1144037461594194016) (lf 1105927) (lf 1105927)) (node (lf 2056381) (lf 1130481581190922252) (lf 2056381) (lf 2056381)) (node (lf 876611) (lf 7969633027961332547596) (lf 876611) (lf 876611)) (node (lf 3440927) (lf 1098992666072973360) (lf 3440927) (lf 3440927))) (node (node (lf 12013707411) (lf 7084333445201925619756) (lf 12013707411) (lf 12013707411)) (node (lf 12027736550504854511682) (lf 129752775164012) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 747675606690611214) (lf 1925227) (lf 1925227)) (lf 3473755)) (node (node (lf 125905692565637) (lf 9371864819434403758126) (lf 125905692565637) (lf 125905692565637)) (node (lf 61028331806735) (lf 138001997414448) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856716849) (lf 135252279459958) (lf 62129856716849) (lf 62129856716849)) (lf 963877533244899358)) (node (node (lf 1071961176664260774) (lf 1008918473160114252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 1062968269717995608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135255501242552) (lf 891813892295540772) (lf 135255501242552) (lf 135255501242552)) (lf 1135006073083625524))) (node (node (node (lf 11208417415) (lf 774706002561171486) (lf 11208417415) (lf 11208417415)) (node (lf 4094074925) (lf 936833944040112140) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 747674507178983436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506485) (lf 1108015263054217324) (lf 3506485) (lf 3506485))) (node (node (lf 118208171532435) (lf 7527136367765052981292) (lf 118208171532435) (lf 118208171532435)) (node (lf 15637995657) (lf 1071941933532561430) (lf 15637995657) (lf 15637995657)) (node (lf 139104127639725) (lf 7969876223440722624526) (lf 139104127639725) (lf 139104127639725)) (lf 3195245)) (node (node (lf 3288653833) (lf 7527136372163099492404) (lf 3288653833) (lf 3288653833)) (node (lf 1513271053890756686) (lf 138001864130628) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1085498367919587536) (lf 738672805482364950) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 810742501865848876)) (node (node (lf 434227) (lf 1080987063388209230) (lf 434227) (lf 434227)) (node (lf 1810635) (lf 1130538762373087342) (lf 1810635) (lf 1810635)) (node (lf 2089087) (lf 8560226089090658467876) (lf 2089087) (lf 2089087)) (lf 1080971125838446656)))) (node (node (node (node (lf 1204357) (lf 1144026468625399884) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424759956) (lf 698140414741495816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8523620447) (lf 8560027915313891016712) (lf 8523620447) (lf 8523620447)) (node (lf 1729450434148171840) (lf 8560172046994641551398) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 112711552835717) (lf 9371756724247253647390) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243487) (lf 891797947900542990) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 8560181039900245147660) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 9076770976141740277840) (lf 3293511) (lf 3293511))) (node (node (lf 1302559) (lf 9298122878036193493036) (lf 1302559) (lf 1302559)) (node (lf 15772246155) (lf 1107975678689460260) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574799) (lf 1044917586855002134) (lf 69826572574799) (lf 69826572574799)) (lf 3506557)) (node (node (lf 90673421184014633310388236) (lf 9371909858729212428340) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7852466259) (lf 1130517868833275972) (lf 7852466259) (lf 7852466259)) (node (lf 16980549813) (lf 936849887629803542) (lf 16980549813) (lf 16980549813)) (lf 810743601377476654))) (node (node (node (lf 4630618117) (lf 1135024764781297750) (lf 4630618117) (lf 4630618117)) (node (lf 499755) (lf 1130522262853320712) (lf 499755) (lf 499755)) (node (lf 6510338129) (lf 8560181037701221892104) (lf 6510338129) (lf 6510338129)) (node (lf 3326223) (lf 972885277557686320) (lf 3326223) (lf 3326223))) (node (node (lf 9597722761) (lf 1134993975838097438) (lf 9597722761) (lf 9597722761)) (node (lf 614467) (lf 12349300884) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 828744804337893390) (lf 16577781927) (lf 16577781927)) (lf 3391829)) (node (node (lf 15033958558) (lf 7527136368864564609070) (lf 15033958558) (lf 15033958558)) (node (lf 114912724033677) (lf 1062940781927301158) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374702) (lf 12349243440) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 810737553727979550)) (node (node (lf 61026184060967) (lf 1135012667535769664) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038939215151126) (lf 1130533262130511942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896665) (lf 8560036937906308562980) (lf 16577896665) (lf 16577896665)) (lf 918833285130903604))) (node (node (node (lf 1543626759) (lf 1135039060579942512) (lf 1543626759) (lf 1543626759)) (node (lf 2056383) (lf 738675560435449868) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 747678911399510028) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 1071984262045827120) (lf 3178789) (lf 3178789))) (node (node (lf 7748434236364146507923) (lf 8264925065921484406828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15503909063) (lf 138005085061236) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 8781397854696597929998) (lf 16040943819) (lf 16040943819)) (lf 3408225)) (node (node (lf 1026919682161262724) (lf 1135002771931119662) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100949364644900102929465414) (lf 138003205521456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194641) (lf 936857584076980294) (lf 7584194641) (lf 7584194641)) (lf 1080953531370700830)) (node (node (lf 3288719405) (lf 8855401037858544992332) (lf 3288719405) (lf 3288719405)) (node (lf 6510288983) (lf 1130538760896692312) (lf 6510288983) (lf 6510288983)) (node (lf 2072827) (lf 1107986674409717796) (lf 2072827) (lf 2072827)) (lf 1144021519816441908))) (node (node (node (lf 1122313) (lf 9297933719155262193694) (lf 1122313) (lf 1122313)) (node (lf 8389107757) (lf 1044920335097200652) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 8560036924712169029644) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 7969930296323065118788) (lf 3424567) (lf 3424567))) (node (node (lf 117658348609682) (lf 8855301941074556616748) (lf 117658348609682) (lf 117658348609682)) (node (lf 15638143173) (lf 1130494776941264932) (lf 15638143173) (lf 15638143173)) (node (lf 132507057823917) (lf 7969885230639977381902) (lf 132507057823917) (lf 132507057823917)) (lf 3162479)) (node (node (lf 7046832165) (lf 8855301945472603127860) (lf 7046832165) (lf 7046832165)) (node (lf 1712333) (lf 138002669437008) (lf 1712333) (lf 1712333)) (node (lf 132507124957392) (lf 8560027923010472411158) (lf 132507124957392) (lf 132507124957392)) (lf 918828887084204067)) (node (node (lf 1089970077883973778) (lf 1144046255204073550) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1827019) (lf 8559928836122088685576) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678910) (lf 8560262117887677497380) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 1144019869408149568)))) (node (node (node (node (lf 1204359) (lf 123158389325902) (lf 1204359) (lf 1204359)) (node (lf 3422871575) (lf 1130494775062216712) (lf 3422871575) (lf 3422871575)) (node (lf 6376054815) (lf 7969741112153366380552) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 7969930279830390702118) (lf 3219847) (lf 3219847))) (node (node (lf 43433863667727) (lf 8265006123018195828766) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953575583) (lf 1044920335231418382) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 8707800028486463782924) (lf 7047274535) (lf 7047274535)) (node (lf 3457357) (lf 8781713142954398154832) (lf 3457357) (lf 3457357))) (node (node (lf 1288081174635470870) (lf 9371954890327439704108) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 42336231399437) (lf 101166211096614) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332567834670) (lf 101166076821540) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3408255)) (node (node (lf 130303739125925) (lf 9298239976024551850036) (lf 130303739125925) (lf 130303739125925)) (node (lf 186924762071122) (lf 1062957274601717828) (lf 186924762071122) (lf 186924762071122)) (node (lf 2023543) (lf 7674728322658879438870) (lf 2023543) (lf 2023543)) (lf 878307492130979886))) (node (node (node (lf 11074084997) (lf 1144031961552699459) (lf 11074084997) (lf 11074084997)) (node (lf 1007679) (lf 1130533257969762312) (lf 1007679) (lf 1007679)) (node (lf 15101321425) (lf 8560262102494514708488) (lf 15101321425) (lf 15101321425)) (node (lf 3375389) (lf 972886377069330480) (lf 3375389) (lf 3375389))) (node (node (lf 1712271) (lf 9298122870339612098590) (lf 1712271) (lf 1712271)) (node (lf 1663171) (lf 108862054236230) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800420) (lf 7231862345302922264590) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3408215)) (node (node (lf 1368227) (lf 8855301942174068244526) (lf 1368227) (lf 1368227)) (node (lf 8117504253868195217548) (lf 1130537658029604902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 127553281785904) (lf 62129856946281) (lf 62129856946281)) (lf 864777994370547742)) (node (node (lf 61026049777679) (lf 9298122889031309770816) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 1130531063778312272) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577667257) (lf 891802890870849572) (lf 16577667257) (lf 16577667257)) (lf 107214463942708))) (node (node (node (lf 4765048839) (lf 1144046259834699888) (lf 4765048839) (lf 4765048839)) (node (lf 2056363) (lf 85221546786828) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 6051207673089068548108) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 1044942878038360132) (lf 3440943) (lf 3440943))) (node (node (lf 98966046916740) (lf 7084360466799689891884) (lf 98966046916740) (lf 98966046916740)) (node (lf 14564253893) (lf 85222217875478) (lf 14564253893) (lf 14564253893)) (node (lf 68727060930605) (lf 972855590743572494) (lf 68727060930605) (lf 68727060930605)) (lf 3162467)) (node (node (lf 95668720124038) (lf 9298122879135705120814) (lf 95668720124038) (lf 95668720124038)) (node (lf 1712209) (lf 138004547862576) (lf 1712209) (lf 1712209)) (node (lf 7584161841) (lf 1098992668220751952) (lf 7584161841) (lf 7584161841)) (lf 1134996726899245086)) (node (node (lf 7583703087) (lf 9371954907919625748556) (lf 7583703087) (lf 7583703087)) (node (lf 1777879) (lf 1130534363923857512) (lf 1777879) (lf 1777879)) (node (lf 2072701) (lf 8560172045895129923620) (lf 2072701) (lf 2072701)) (lf 107215269249088))) (node (node (node (lf 7453250302387237781643) (lf 7527055295275178770462) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16980123837) (lf 1071941932861472780) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 936825693676109836) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 8781695121958818873412) (lf 3375425) (lf 3375425))) (node (node (lf 5972877321) (lf 7896125292435443646508) (lf 5972877321) (lf 5972877321)) (node (lf 14564335753) (lf 882795697320525860) (lf 14564335753) (lf 14564335753)) (node (lf 139104127590605) (lf 9002947934765865107470) (lf 139104127590605) (lf 139104127590605)) (lf 3408241)) (node (node (lf 3154485291) (lf 8265060178308352278580) (lf 3154485291) (lf 3154485291)) (node (lf 16175079633) (lf 138004280049768) (lf 16175079633) (lf 16175079633)) (node (lf 16577896691) (lf 7969741119849947774998) (lf 16577896691) (lf 16577896691)) (lf 107213927071788)) (node (node (lf 1387172460931489828) (lf 9371954913417183887446) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 2056403) (lf 936830095480979464) (lf 2056403) (lf 2056403)) (node (lf 8523849841) (lf 9076843009546522525732) (lf 8523849841) (lf 8523849841)) (lf 112155421147203)))) (node (node (node (node (lf 1335435) (lf 138551552344142) (lf 1335435) (lf 1335435)) (node (lf 1396180759832051750) (lf 138001058430984) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 15101321431) (lf 972852292208689160) (lf 15101321431) (lf 15101321431)) (node (lf 3482023) (lf 8781623047872106397734) (lf 3482023) (lf 3482023))) (node (node (lf 9961593105864873598982) (lf 7896125284738862252062) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 17114325151) (lf 1071941932995690510) (lf 17114325151) (lf 17114325151)) (node (lf 6912794663) (lf 8781695091172493295628) (lf 6912794663) (lf 6912794663)) (lf 3457359)) (node (node (lf 12819095703) (lf 7084360467899201519662) (lf 12819095703) (lf 12819095703)) (node (lf 59928551661581) (lf 891803996086911014) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 91269397610534) (lf 140203907735783) (lf 140203907735783)) (lf 3178881)) (node (node (lf 1062952877763674276) (lf 7896125303430559924288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426915254343) (lf 1130537660042870852) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086116386390102) (lf 9076734915458884042774) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 1008901984982138926))) (node (node (node (lf 11074183301) (lf 1080987068958376032) (lf 11074183301) (lf 11074183301)) (node (lf 1564861) (lf 1130537656016338952) (lf 1564861) (lf 1564861)) (node (lf 1013431976714764496) (lf 639588116121894924) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490077) (lf 972891874627551280) (lf 3490077) (lf 3490077))) (node (node (lf 1712265) (lf 9371954882630858309662) (lf 1712265) (lf 1712265)) (node (lf 15369609413) (lf 138002669142096) (lf 15369609413) (lf 15369609413)) (node (lf 16175145189) (lf 8560027918612425900046) (lf 16175145189) (lf 16175145189)) (lf 3539287)) (node (node (lf 3557138469) (lf 7896125293534955274286) (lf 3557138469) (lf 3557138469)) (node (lf 8707854109071898083468) (lf 16845832240) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211049) (lf 114361558532176) (lf 7584211049) (lf 7584211049)) (lf 86866653634590)) (node (node (lf 96218744414351) (lf 9371954901322555981888) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 1130534362313244752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 15638143161) (lf 1062939679261065252) (lf 15638143161) (lf 15638143161)) (lf 1008905283517022260))) (node (node (node (lf 13355786375) (lf 6420241643651337650206) (lf 13355786375) (lf 13355786375)) (node (lf 4362575925) (lf 882790748511567884) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 738667307924226060) (lf 1925315) (lf 1925315)) (node (lf 3326257) (lf 1044949475108126800) (lf 3326257) (lf 3326257))) (node (node (lf 5838725143) (lf 8264952087519248678956) (lf 5838725143) (lf 5838725143)) (node (lf 15638077639) (lf 891797948437413910) (lf 15638077639) (lf 15638077639)) (node (lf 139104396091627) (lf 936849887092932622) (lf 139104396091627) (lf 139104396091627)) (lf 3211625)) (node (node (lf 1035923583015338118) (lf 9371954891426951331886) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192781) (lf 138005084799024) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 1108004265522020440) (lf 132507192107241) (lf 132507192107241)) (lf 1144001175226966046)) (node (node (lf 62126769446957) (lf 1008923970718318670) (lf 62126769446957) (lf 62126769446957)) (node (lf 680011) (lf 1130534364192292972) (lf 680011) (lf 680011)) (node (lf 1139548161054703804) (lf 8560181053094384680996) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1008911876090257472))) (node (node (node (lf 5167751181) (lf 9371729702649489375262) (lf 5167751181) (lf 5167751181)) (node (lf 1564735) (lf 698140415144149006) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 936849886958714892) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 9002947965552190685254) (lf 3547567) (lf 3547567))) (node (node (lf 18791202824) (lf 9371864818334892130348) (lf 18791202824) (lf 18791202824)) (node (lf 972891882010476680) (lf 972867689868099620) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9298240007368016167116) (lf 738672812193251350) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3252619)) (node (node (lf 11745452171) (lf 963869282075787316) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 138004682702958) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 882787994900496406) (lf 2007157) (lf 2007157)) (lf 1008900880973979692)) (node (node (lf 134702322573477) (lf 9298240000213807661152) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956932425629850) (lf 7305586267904576503816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523751489) (lf 891803990382477350) (lf 8523751489) (lf 8523751489)) (lf 1008918473160097859))))) (node (node (node (node (node (lf 286727) (lf 1135019269370642508) (lf 286727) (lf 286727)) (node (lf 134702322458773) (lf 698136016694919176) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826911) (lf 828752500516749320) (lf 1826911) (lf 1826911)) (node (lf 7584096321) (lf 882806693175001126) (lf 7584096321) (lf 7584096321))) (node (node (lf 11610988677) (lf 8264952079822667284510) (lf 11610988677) (lf 11610988677)) (node (lf 516143) (lf 137998239137806) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 8781532961585907662860) (lf 16443547845) (lf 16443547845)) (node (lf 3162439) (lf 8560262142076933308496) (lf 3162439) (lf 3162439))) (node (node (lf 2326588) (lf 1144008871808450604) (lf 2326588) (lf 2326588)) (node (lf 5302231115) (lf 1071946881670430756) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007367613317292) (lf 891795199524126742) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375485)) (node (node (lf 59926672416781) (lf 8265105214304626065460) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309182611) (lf 891820486613844036) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 1107967979624464406) (lf 16980549875) (lf 16980549875)) (lf 1144008874291871788))) (node (node (node (lf 1089541) (lf 1080981569252753494) (lf 1089541) (lf 1089541)) (node (lf 12953526453) (lf 936833943771676680) (lf 12953526453) (lf 12953526453)) (node (lf 17114587295) (lf 1062950676256882696) (lf 17114587295) (lf 17114587295)) (node (lf 3162383) (lf 130854232637488) (lf 3162383) (lf 3162383))) (node (node (lf 96217938911371) (lf 963857187447881758) (lf 96217938911371) (lf 96217938911371)) (node (lf 106115624304824) (lf 137999850569766) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 936830095883632654) (lf 16040911047) (lf 16040911047)) (lf 3260753)) (node (node (lf 1843359) (lf 8855247898978539700270) (lf 1843359) (lf 1843359)) (node (lf 130305886871749) (lf 1130522264866586662) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144046262788374758) (lf 1044926382948024358) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 774706001822973982)) (node (node (lf 26941189349415) (lf 963875879145553984) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426780905495) (lf 1044943973456347206) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 7305658340891777351716) (lf 16577781975) (lf 16577781975)) (lf 1144009973803499566))) (node (node (node (lf 1543577607) (lf 1144037459110920259) (lf 1543577607) (lf 1543577607)) (node (lf 1564851) (lf 85222084411404) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 8559928838321111941132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 1044953867785797680) (lf 3473695) (lf 3473695))) (node (node (lf 14161191059) (lf 7527055302971760164908) (lf 14161191059) (lf 14161191059)) (node (lf 12027664488512300269574) (lf 138004548190316) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 7305658328797149446158) (lf 7449976939) (lf 7449976939)) (lf 3539291)) (node (node (lf 810742502000967812) (lf 963865983540903982) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 43435743043599) (lf 114359611818032) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194665) (lf 891820488291565636) (lf 7584194665) (lf 7584194665)) (lf 1008895937332641822)) (node (node (lf 1071952929991475342) (lf 1080976068271784012) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1777753) (lf 1130533263338471512) (lf 1777753) (lf 1777753)) (node (lf 134155989614776) (lf 936849888569327652) (lf 134155989614776) (lf 134155989614776)) (lf 1135014320561684532))) (node (node (node (lf 13355901063) (lf 7895981169550786134046) (lf 13355901063) (lf 13355901063)) (node (lf 499765) (lf 1130517865075179532) (lf 499765) (lf 499765)) (node (lf 1876069) (lf 828753600296828940) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 7674737355146901635140) (lf 3522869) (lf 3522869))) (node (node (lf 118208171532423) (lf 864785691690139692) (lf 118208171532423) (lf 118208171532423)) (node (lf 14564335813) (lf 1130534358420930582) (lf 14564335813) (lf 14564335813)) (node (lf 130307900154029) (lf 8560172033800502018062) (lf 130307900154029) (lf 130307900154029)) (lf 3244397)) (node (node (lf 7046832167) (lf 864790089736650804) (lf 7046832167) (lf 7046832167)) (node (lf 1513271053890756684) (lf 108864000450630) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507124990184) (lf 7305649325995941199894) (lf 132507124990184) (lf 132507124990184)) (lf 878300894926897196)) (node (node (lf 12148170899) (lf 1135030259721961550) (lf 12148170899) (lf 12148170899)) (node (lf 2056413) (lf 1130538762775740532) (lf 2056413) (lf 2056413)) (node (lf 8523800687) (lf 8781587017975575740452) (lf 8523800687) (lf 8523800687)) (lf 1135012670153392192)))) (node (node (node (node (lf 1335429) (lf 117653516173379) (lf 1335429) (lf 1335429)) (node (lf 9002839869819446395028) (lf 738675560167014408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510338079) (lf 747672308155727880) (lf 6510338079) (lf 6510338079)) (node (lf 3162371) (lf 7674737338654227218470) (lf 3162371) (lf 3162371))) (node (node (lf 918828891447050372) (lf 7527136360068471586846) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523341871) (lf 1130512367651176462) (lf 8523341871) (lf 8523341871)) (node (lf 7449944167) (lf 8781541968785162420236) (lf 7449944167) (lf 7449944167)) (node (lf 3342663) (lf 8707908152260916215888) (lf 3342663) (lf 3342663))) (node (node (lf 34636696838159) (lf 9371909854331165917228) (lf 34636696838159) (lf 34636696838159)) (node (lf 1053954476615417994) (lf 1130538757407031332) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826572574767) (lf 1107967981638303766) (lf 69826572574767) (lf 69826572574767)) (lf 3539325)) (node (node (lf 90673421238059478307651596) (lf 8855446060660679245876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7852417093) (lf 1130522266879852612) (lf 7852417093) (lf 7852417093)) (node (lf 16443547829) (lf 972878684648833046) (lf 16443547829) (lf 16443547829)) (lf 810743594935025710))) (node (node (node (lf 4630814725) (lf 1135024762163740739) (lf 4630814725) (lf 4630814725)) (node (lf 1007677) (lf 1044920334828765192) (lf 1007677) (lf 1007677)) (node (lf 6510288977) (lf 8560226073697495678984) (lf 6510288977) (lf 6510288977)) (node (lf 3375385) (lf 1044942872669356080) (lf 3375385) (lf 3375385))) (node (node (lf 1171597) (lf 1144001175227056158) (lf 1171597) (lf 1171597)) (node (lf 680003) (lf 12349243515) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 7231799294908138962958) (lf 15503777959) (lf 15503777959)) (lf 3424597)) (node (node (lf 303139) (lf 864786791201767470) (lf 303139) (lf 303139)) (node (lf 130306960629957) (lf 1130533259983028262) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144046262788341934) (lf 107762072191024) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 810734798842003486)) (node (node (lf 61026184060943) (lf 1144019866924728384) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038939215052822) (lf 1071965573368102982) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896633) (lf 8781397866791225835556) (lf 16577896633) (lf 16577896633)) (lf 918841538447507508))) (node (node (node (lf 2617368583) (lf 1144046255204073507) (lf 2617368583) (lf 2617368583)) (node (lf 1466539) (lf 1130493675819008012) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 81373256089612) (lf 1876163) (lf 1876163)) (node (lf 3375405) (lf 1108015258624950320) (lf 3375405) (lf 3375405))) (node (node (lf 98966046916740) (lf 8855220876281263800364) (lf 98966046916740) (lf 98966046916740)) (node (lf 14430036103) (lf 138005219278966) (lf 14430036103) (lf 14430036103)) (node (lf 9224444023324234301610) (lf 882783596853985294) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440993)) (node (node (lf 8412526040113556504708) (lf 1144009971320078382) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100948774286038799349235726) (lf 127553751547952) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194609) (lf 972891878654148688) (lf 7584194609) (lf 7584194609)) (lf 1080950779504255006)) (node (node (lf 35737416622125) (lf 9298122895628379537484) (lf 35737416622125) (lf 35737416622125)) (node (lf 794713) (lf 1062977065811017832) (lf 794713) (lf 794713)) (node (lf 2089211) (lf 7305793448880598712356) (lf 2089211) (lf 2089211)) (lf 918839888039215168))) (node (node (node (lf 1122439) (lf 9371720695450234617886) (lf 1122439) (lf 1122439)) (node (lf 1024061) (lf 1130531059214909452) (lf 1024061) (lf 1024061)) (node (lf 7047258149) (lf 101164465389580) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 8781587035567761784900) (lf 3359035) (lf 3359035))) (node (node (lf 117657878806662) (lf 9298023798844391161900) (lf 117657878806662) (lf 117657878806662)) (node (lf 14564237449) (lf 90170355744804) (lf 14564237449) (lf 14564237449)) (node (lf 139104396091597) (lf 8560181040999756775438) (lf 139104396091597) (lf 139104396091597)) (lf 3244399)) (node (node (lf 7046733833) (lf 9298023803242437673012) (lf 7046733833) (lf 7046733833)) (node (lf 132506252353741) (lf 118759605100632) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506990739664) (lf 9076536757075279380502) (lf 132506990739664) (lf 132506990739664)) (lf 918828892922937388)) (node (node (lf 1482805) (lf 1144052852273938510) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 738671711876317192) (lf 2056415) (lf 2056415)) (node (lf 1148555360443547838) (lf 9076770951952484466724) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 1144019866924638272)))) (node (node (node (node (lf 1335431) (lf 131948912164931) (lf 1335431) (lf 1335431)) (node (lf 7986372647) (lf 85221278351368) (lf 7986372647) (lf 7986372647)) (node (lf 8523604047) (lf 8560036922513145774088) (lf 8523604047) (lf 8523604047)) (node (lf 3318163) (lf 8560226090190170095654) (lf 3318163) (lf 3318163))) (node (node (lf 9961448981879698046982) (lf 8855301933377975222302) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 17114341567) (lf 1130531059349127182) (lf 17114341567) (lf 17114341567)) (node (lf 7986864231) (lf 8781587004781436207116) (lf 7986864231) (lf 7986864231)) (node (lf 3539277) (lf 9076861048134287851600) (lf 3539277) (lf 3539277))) (node (node (lf 1288081174635470862) (lf 9298239971626505338924) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 59928820162629) (lf 138001058676774) (lf 59928820162629) (lf 59928820162629)) (node (lf 110620845065368920025317422) (lf 891802896105521188) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3441023)) (node (node (lf 130304812884133) (lf 9372026952319524274228) (lf 130304812884133) (lf 130304812884133)) (node (lf 186924762021956) (lf 1130533261996294212) (lf 186924762021956) (lf 186924762021956)) (node (lf 69826975260759) (lf 7674737329858134196246) (lf 69826975260759) (lf 69826975260759)) (lf 918829992434565166))) (node (node (node (lf 13221568645) (lf 1144031966183538774) (lf 13221568645) (lf 13221568645)) (node (lf 417835) (lf 1071941932593037320) (lf 417835) (lf 417835)) (node (lf 15101305049) (lf 9076861008551869251592) (lf 15101305049) (lf 15101305049)) (node (lf 3391773) (lf 1044943972181000240) (lf 3391773) (lf 3391773))) (node (node (lf 1155209) (lf 9371909846634584522782) (lf 1155209) (lf 1155209)) (node (lf 1728707) (lf 138001998053446) (lf 1728707) (lf 1728707)) (node (lf 16175145191) (lf 7305649321597894688782) (lf 16175145191) (lf 16175145191)) (lf 3424599)) (node (node (lf 1400995) (lf 9298023799943902789678) (lf 1400995) (lf 1400995)) (node (lf 8707800064226900869260) (lf 1107976778201088038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211053) (lf 129752305074224) (lf 7584211053) (lf 7584211053)) (lf 878307491057238046)) (node (node (lf 91276186993368266130636814) (lf 9371909865326282195008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122609976533143) (lf 1062963871671484496) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443580633) (lf 936838887815643172) (lf 16443580633) (lf 16443580633)) (lf 963869287243235380))) (node (node (node (lf 9597689991) (lf 1144052854756982908) (lf 9597689991) (lf 9597689991)) (node (lf 2056347) (lf 137998104920076) (lf 2056347) (lf 2056347)) (node (lf 1892547) (lf 828744804203675660) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 1071964475802632260) (lf 3457327) (lf 3457327))) (node (node (lf 12080816260) (lf 7527082324569524437036) (lf 12080816260) (lf 12080816260)) (node (lf 15637995717) (lf 101165472858134) (lf 15637995717) (lf 15637995717)) (node (lf 62129722466349) (lf 1044913185855242254) (lf 62129722466349) (lf 62129722466349)) (lf 3195235)) (node (node (lf 126455515504802) (lf 9371909855430677545006) (lf 126455515504802) (lf 126455515504802)) (node (lf 53331750412365) (lf 130852286480432) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 1044953870738718808) (lf 62129454063665) (lf 62129454063665)) (lf 1134993975838007326)) (node (node (lf 62126769446959) (lf 9298239989218691383372) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843417) (lf 1130537662458789992) (lf 1843417) (lf 1843417)) (node (lf 8389566573) (lf 8781532974780047196196) (lf 8389566573) (lf 8389566573)) (lf 963875879145463872))) (node (node (node (lf 1155085) (lf 8264925058224903012382) (lf 1155085) (lf 1155085)) (node (lf 12685058221) (lf 1130534357749841932) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 1044912086343614476) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 9076861041537218084932) (lf 3408193) (lf 3408193))) (node (node (lf 18790662152) (lf 8265060173910305767468) (lf 18790662152) (lf 18790662152)) (node (lf 15638077577) (lf 891802896575283236) (lf 15638077577) (lf 15638077577)) (node (lf 139104127590573) (lf 8781623034677966864398) (lf 139104127590573) (lf 139104127590573)) (lf 3482023)) (node (node (lf 11745468587) (lf 8855355988668131672116) (lf 11745468587) (lf 11745468587)) (node (lf 1843409) (lf 129754721378412) (lf 1843409) (lf 1843409)) (node (lf 16443662547) (lf 8560036930209727168534) (lf 16443662547) (lf 16443662547)) (lf 963864884029186092)) (node (node (lf 101716973740197) (lf 9298239994716249522262) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728667) (lf 1062930885047582728) (lf 1728667) (lf 1728667)) (node (lf 8523849825) (lf 9076861023945032040484) (lf 8523849825) (lf 8523849825)) (lf 112163272900684)))) (node (node (node (node (lf 1597579) (lf 139646433083459) (lf 1597579) (lf 1597579)) (node (lf 1396180759832051734) (lf 882790748243132424) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 17114603743) (lf 1044909887320358920) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 9076861025044543668262) (lf 3514795) (lf 3514795))) (node (node (lf 10671480971) (lf 8265060166213724373022) (lf 10671480971) (lf 10671480971)) (node (lf 1581121) (lf 1130534357884059662) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 9076861010750892507148) (lf 16040927463) (lf 16040927463)) (lf 3539279)) (node (node (lf 14966579351) (lf 7527082325669036064814) (lf 14966579351) (lf 14966579351)) (node (lf 12249124497688531386436) (lf 891803993939427366) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192058031) (lf 101166211039270) (lf 132507192058031) (lf 132507192058031)) (lf 3277185)) (node (node (lf 1062944631225090188) (lf 8265060184905422045248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 1130538759554515012) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783987) (lf 9076861016248450646038) (lf 17114783987) (lf 17114783987)) (lf 1008901980485607470))) (node (node (node (lf 13221666949) (lf 1135030262339436640) (lf 13221666949) (lf 13221666949)) (node (lf 1548467) (lf 1107970729612066824) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 828740406157099020) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 1044949469739221040) (lf 3522845) (lf 3522845))) (node (node (lf 114358739894408) (lf 9298239963929923944478) (lf 114358739894408) (lf 114358739894408)) (node (lf 13758931077) (lf 138003206013016) (lf 13758931077) (lf 13758931077)) (node (lf 16175145189) (lf 8781388847497343172622) (lf 16175145189) (lf 16175145189)) (lf 3359067)) (node (node (lf 88255274414894044026257412) (lf 8265060175009817395246) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535523139655) (lf 107762541953072) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856913489) (lf 118759605043288) (lf 62129856913489) (lf 62129856913489)) (lf 107212987547678)) (node (node (lf 131403384971431) (lf 9298239982621621616704) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571222) (lf 1130537660848177232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135256306680024) (lf 1071946878650023972) (lf 135256306680024) (lf 135256306680024)) (lf 1008905279020490804))) (node (node (node (lf 10134610055) (lf 6641602572536254922782) (lf 10134610055) (lf 10134610055)) (node (lf 4362575917) (lf 1130511268005314572) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 828752500785184780) (lf 1925283) (lf 1925283)) (node (lf 3375413) (lf 1071971072872398928) (lf 3375413) (lf 3375413))) (node (node (lf 712727) (lf 8855247897879028072492) (lf 712727) (lf 712727)) (node (lf 14027382921) (lf 1130517865746268182) (lf 14027382921) (lf 14027382921)) (node (lf 132507057873101) (lf 1044936278150021134) (lf 132507057873101) (lf 132507057873101)) (lf 3228009)) (node (node (lf 3288653861) (lf 9298239972726016966702) (lf 3288653861) (lf 3288653861)) (node (lf 1513262256791076940) (lf 135250333057072) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 132507192107217) (lf 1108013061615042664) (lf 132507192107217) (lf 132507192107217)) (lf 1144021518340046878)) (node (node (lf 7583834161) (lf 1080981565829988430) (lf 7583834161) (lf 7583834161)) (node (lf 1558312547588390986) (lf 1099008061853302892) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 1139548161054572732) (lf 8781541981979301953572) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 1008913531800387648))) (node (node (node (lf 9887797121270128132100) (lf 7084360459103108497438) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 532543) (lf 738675560569667598) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 1044936278015803404) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 9076734941847163109446) (lf 3178821) (lf 3178821))) (node (node (lf 1302683) (lf 963864884029276204) (lf 1302683) (lf 1302683)) (node (lf 1044949476048404616) (lf 1044925283906158628) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9298240007368016167084) (lf 747680011448008726) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309943)) (node (node (lf 15772016811) (lf 1008905279020580916) (lf 15772016811) (lf 15772016811)) (node (lf 712787) (lf 138005085356148) (lf 712787) (lf 712787)) (node (lf 8389566579) (lf 891795194289455126) (lf 8389566579) (lf 8389566579)) (lf 1080958479508570156)) (node (node (lf 103916265447589) (lf 9372026976508780085344) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305037) (lf 7674521149379438624776) (lf 15101305037) (lf 15101305037)) (node (lf 8523620417) (lf 936839987327270950) (lf 8523620417) (lf 8523620417)) (lf 1008918479804039244))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144026466477916236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936804533563976614036) (lf 85222084378632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510338135) (lf 7674584199774221926408) (lf 6510338135) (lf 6510338135)) (node (lf 1729451534465237056) (lf 936849888703545382) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 13758472325) (lf 8855247890182446678046) (lf 13758472325) (lf 13758472325)) (node (lf 516127) (lf 882790748645785614) (lf 516127) (lf 516127)) (node (lf 16443547813) (lf 7674737324360576057356) (lf 16443547813) (lf 16443547813)) (node (lf 3211591) (lf 8707836094666878156880) (lf 3211591) (lf 3211591))) (node (node (lf 19059408908) (lf 8265105209906579554348) (lf 19059408908) (lf 19059408908)) (node (lf 15772262603) (lf 1130534359360454692) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 936831195797913622) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 59926403915789) (lf 8855401024664405458996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771729391762) (lf 1130512371275055172) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662517) (lf 882806692101259286) (lf 16443662517) (lf 16443662517)) (lf 1144008871808360492))) (node (node (node (lf 4630585349) (lf 1080981565829988419) (lf 4630585349) (lf 4630585349)) (node (lf 12886417588) (lf 1130517864806744072) (lf 12886417588) (lf 12886417588)) (node (lf 1843297) (lf 7674737322161552801800) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 891820483057057840) (lf 3211535) (lf 3211535))) (node (node (lf 96217938911367) (lf 1008893184392675358) (lf 96217938911367) (lf 96217938911367)) (node (lf 565315) (lf 10403086384) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1044916486940721166) (lf 16040911015) (lf 16040911015)) (lf 3342673)) (node (node (lf 15101075615) (lf 9297969756748374245422) (lf 15101075615) (lf 15101075615)) (node (lf 112713566560397) (lf 1044926383417786406) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762366017710) (lf 1062940781457539110) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 878296495940796446)) (node (node (lf 26941189349391) (lf 1008911876090347584) (lf 26941189349391) (lf 26941189349391)) (node (lf 103367511432038939215151174) (lf 1130531063107223622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050111280365782) (lf 7674593222366639472676) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 864790095440904244))) (node (node (node (lf 2617319431) (lf 1144037463741677664) (lf 2617319431) (lf 2617319431)) (node (lf 1564843) (lf 137998642544652) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 8781289767206029213708) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 1108004263508508720) (lf 3490079) (lf 3490079))) (node (node (lf 12013723795) (lf 783720898397323308) (lf 12013723795) (lf 12013723795)) (node (lf 12027736546106338197510) (lf 130852286791790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 7674593210272011567118) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 1026919682631049378) (lf 1008901980485697582) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 61028197556239) (lf 138002668585008) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722695761) (lf 936856484565352516) (lf 62129722695761) (lf 62129722695761)) (lf 1008893184392585246)) (node (node (lf 1071961176664260750) (lf 1135019264605536332) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510288983) (lf 1130534362850115672) (lf 6510288983) (lf 6510288983)) (node (lf 1024123) (lf 972878685588357156) (lf 1024123) (lf 1024123)) (lf 1144013272338382900))) (node (node (node (lf 13356032135) (lf 8264916051025648255006) (lf 13356032135) (lf 13356032135)) (node (lf 8389107765) (lf 972862741059141644) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 7305658327697637818380) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 7969885260326791331908) (lf 3359031) (lf 3359031))) (node (node (lf 86871553228934) (lf 7896071249239915102252) (lf 86871553228934) (lf 86871553228934)) (node (lf 15638077637) (lf 1130537656955863062) (lf 15638077637) (lf 15638077637)) (node (lf 139104396091621) (lf 8707745986390446866446) (lf 139104396091621) (lf 139104396091621)) (lf 3309933)) (node (node (lf 7046750217) (lf 7896071253637961613364) (lf 7046750217) (lf 7046750217)) (node (lf 15101206733) (lf 138001998348358) (lf 15101206733) (lf 15101206733)) (node (lf 1085498367919587536) (lf 7674584207470803320854) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 864785697394393132)) (node (node (lf 16308936883) (lf 1144037459110920270) (lf 16308936883) (lf 16308936883)) (node (lf 1810587) (lf 6051171642093026263048) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 9002947946860493013028) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 1135012667535679552)))) (node (node (node (node (lf 1597573) (lf 117660831105102) (lf 1597573) (lf 1597573)) (node (lf 9002857884217955877012) (lf 1130493675550572552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054863) (lf 828753600028393480) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 7969885243834116915238) (lf 3187075) (lf 3187075))) (node (node (lf 1171471) (lf 864777995108745246) (lf 1171471) (lf 1171471)) (node (lf 8523341855) (lf 936833944174329870) (lf 8523341855) (lf 8523341855)) (node (lf 7986815079) (lf 7969930265536739541004) (lf 7986815079) (lf 7986815079)) (node (lf 3375437) (lf 8781695128555888640080) (lf 3375437) (lf 3375437))) (node (node (lf 1288063580368977934) (lf 8855446056262632734764) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1679437) (lf 91269867372582) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 747687708029403172) (lf 62129856700463) (lf 62129856700463)) (lf 3359103)) (node (node (lf 90673421238057828838834188) (lf 9298167918430513791028) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7852466245) (lf 1044942876092203076) (lf 7852466245) (lf 7852466245)) (node (lf 139104664461493) (lf 1044936278686892054) (lf 139104664461493) (lf 139104664461493)) (lf 864786796906020910))) (node (node (node (lf 9463472261) (lf 1135024766928781398) (lf 9463472261) (lf 9463472261)) (node (lf 516147) (lf 1130531058946473992) (lf 516147) (lf 516147)) (node (lf 1585320401457315920) (lf 9002947931467330224136) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408153) (lf 1071964470836232240) (lf 3408153) (lf 3408153))) (node (node (lf 1171593) (lf 8265105202209998159902) (lf 1171593) (lf 1171593)) (node (lf 1614019) (lf 16845832340) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 6125057700878335901710) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539285)) (node (node (lf 319523) (lf 7896071250339426730030) (lf 319523) (lf 319523)) (node (lf 130305886822541) (lf 1071947981182058534) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 114359142055984) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 878300893987373086)) (node (node (lf 25841409253391) (lf 8265105220901695832128) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038389123694614) (lf 1130534361642156102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577798361) (lf 101166076002340) (lf 16577798361) (lf 16577798361)) (lf 98966985883700))) (node (node (node (lf 4764852231) (lf 1144046257687216240) (lf 4764852231) (lf 4764852231)) (node (lf 1466523) (lf 747682759690207244) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 101165003014156) (lf 1876131) (lf 1876131)) (node (lf 3457325) (lf 891820490707484740) (lf 3457325) (lf 3457325))) (node (node (lf 10000416900) (lf 9297942734051098345516) (lf 10000416900) (lf 10000416900)) (node (lf 15503777927) (lf 738675561106538518) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 891790796242944014) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 1368103) (lf 8265105211006091182126) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 138004279394352) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 1044949472692207696) (lf 62129722499121) (lf 62129722499121)) (lf 1080971123556745246)) (node (node (lf 62125695688749) (lf 9371909871923351961676) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101272279) (lf 1130533264412213352) (lf 15101272279) (lf 15101272279)) (node (lf 2056435) (lf 7674728330355460833316) (lf 2056435) (lf 2056435)) (lf 918841539252813888))) (node (node (node (lf 1122437) (lf 6641611579735509680158) (lf 1122437) (lf 1122437)) (node (lf 12953559221) (lf 1062934733606715404) (lf 12953559221) (lf 12953559221)) (node (lf 7315693637) (lf 882782497342357516) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 8781623064364780814404) (lf 3391803) (lf 3391803))) (node (node (lf 117658348609670) (lf 9371810775139363586092) (lf 117658348609670) (lf 117658348609670)) (node (lf 15637979273) (lf 137999715532836) (lf 15637979273) (lf 15637979273)) (node (lf 139104396091565) (lf 7969930266636251168782) (lf 139104396091565) (lf 139104396091565)) (lf 3285391)) (node (node (lf 7046832137) (lf 9371810779537410097204) (lf 7046832137) (lf 7046832137)) (node (lf 15101206733) (lf 138003206307928) (lf 15101206733) (lf 15101206733)) (node (lf 1990771) (lf 747680004737122326) (lf 1990771) (lf 1990771)) (lf 918841537910636588)) (node (node (lf 1387141674136125476) (lf 8855446079352376918102) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1826971) (lf 81372987654152) (lf 1826971) (lf 1826971)) (node (lf 1148555359906676926) (lf 8781695104366632828964) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 1144021520621748288)))) (node (node (node (node (lf 1597575) (lf 131954482479182) (lf 1597575) (lf 1597575)) (node (lf 7986274327) (lf 137997836484616) (lf 7986274327) (lf 7986274327)) (node (lf 6375989279) (lf 101164196954120) (lf 6375989279) (lf 6375989279)) (node (lf 3326211) (lf 8781587019075087368230) (lf 3326211) (lf 3326211))) (node (node (lf 9961593097067773902854) (lf 9298023791147809767454) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819226783) (lf 1062934733740933134) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 8560262104693537964044) (lf 7449927751) (lf 7449927751)) (node (lf 3359055) (lf 9076861061328427384936) (lf 3359055) (lf 3359055))) (node (node (lf 10551960982613777367054) (lf 9372026947921477763116) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535388872717) (lf 882796796832153638) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 972867689398337572) (lf 140203907735787) (lf 140203907735787)) (lf 3506559)) (node (node (lf 130303739076749) (lf 9372080995515052818484) (lf 130303739076749) (lf 130303739076749)) (node (lf 186924762071108) (lf 1071964473856475204) (lf 186924762071108) (lf 186924762071108)) (node (lf 8523800679) (lf 7969930271034297679894) (lf 8523800679) (lf 8523800679)) (lf 918841538044854318))) (node (node (node (lf 11074117765) (lf 1080987066810892384) (lf 11074117765) (lf 11074117765)) (node (lf 1007659) (lf 1130534357481406472) (lf 1007659) (lf 1007659)) (node (lf 15101305041) (lf 6051171644292049518604) (lf 15101305041) (lf 15101305041)) (node (lf 3440925) (lf 1071965570347876400) (lf 3440925) (lf 3440925))) (node (node (lf 14026907785) (lf 8855446048566051340318) (lf 14026907785) (lf 14026907785)) (node (lf 1613893) (lf 114359612375120) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 7674584203072756809742) (lf 16175145191) (lf 16175145191)) (lf 3473751)) (node (node (lf 1466531) (lf 9371810776238875213870) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898132620) (lf 1130538757541249062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946257) (lf 130851816718384) (lf 62129856946257) (lf 62129856946257)) (lf 918821190502998046)) (node (node (lf 91277957943850287122169894) (lf 8855446067257749012544) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804116066455) (lf 1130533262801600592) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443580601) (lf 972867685371478052) (lf 16443580601) (lf 16443580601)) (lf 963869282075697204))) (node (node (node (lf 10134560903) (lf 1144052852273938499) (lf 10134560903) (lf 10134560903)) (node (lf 9224227824150015983770) (lf 101165472776204) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 7674521151578461880332) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 936857586492899398) (lf 3506479) (lf 3506479))) (node (node (lf 1237015) (lf 810742496161595436) (lf 1237015) (lf 1237015)) (node (lf 13356277897) (lf 138001058545686) (lf 13356277897) (lf 13356277897)) (node (lf 68726792233005) (lf 1071934784022118414) (lf 68726792233005) (lf 68726792233005)) (lf 3309923)) (node (node (lf 1035923583015338118) (lf 8855446057362144362542) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434573) (lf 138004682096688) (lf 62127843434573) (lf 62127843434573)) (node (lf 7583965233) (lf 1062968269248233560) (lf 7583965233) (lf 7583965233)) (lf 1135014319085289502)) (node (node (lf 4362477613) (lf 9372026965513663807564) (lf 4362477613) (lf 4362477613)) (node (lf 778323) (lf 1130538761970434152) (lf 778323) (lf 778323)) (node (lf 14020088513050675347516) (lf 7674737337554715590692) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 963877535526600768))) (node (node (node (lf 5167489035) (lf 8855220868584682405918) (lf 5167489035) (lf 5167489035)) (node (lf 16980091061) (lf 1130537656284774412) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 1062926485121531916) (lf 15906709733) (lf 15906709733)) (node (lf 3440961) (lf 7969930297422576746566) (lf 3440961) (lf 3440961))) (node (node (lf 18791202838) (lf 8855355984270085161004) (lf 18791202838) (lf 18791202838)) (node (lf 15638143113) (lf 891802894427799588) (lf 15638143113) (lf 15638143113)) (node (lf 130307497500845) (lf 8781695092272004923406) (lf 130307497500845) (lf 130307497500845)) (lf 3309941)) (node (node (lf 11611234443) (lf 9298077846437966217268) (lf 11611234443) (lf 11611234443)) (node (lf 1974481) (lf 138004548485228) (lf 1974481) (lf 1974481)) (node (lf 16577880243) (lf 9076545764274534137878) (lf 16577880243) (lf 16577880243)) (lf 963877534184423468)) (node (node (lf 101716973740181) (lf 9372026971011221946454) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056395) (lf 6124994647185017716744) (lf 2056395) (lf 2056395)) (node (lf 8523849793) (lf 101166210220070) (lf 8523849793) (lf 8523849793)) (lf 963882476215304259)))) (node (node (node (node (lf 1335443) (lf 139651063988302) (lf 1335443) (lf 1335443)) (node (lf 1396180759026647062) (lf 1130511267736879112) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 15101321375) (lf 882806691161735176) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 107764488110128) (lf 3547567) (lf 3547567))) (node (node (lf 11745222795) (lf 8855355976573503766558) (lf 11745222795) (lf 11745222795)) (node (lf 1441187619047702576) (lf 1130537656418992142) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257863) (lf 738671712278970382) (lf 15638257863) (lf 15638257863)) (lf 3178833)) (node (node (lf 12819095695) (lf 810743595673223214) (lf 12819095695) (lf 12819095695)) (node (lf 12248998395249496195084) (lf 1130512369261789222) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735727) (lf 882796796362391590) (lf 140203907735727) (lf 140203907735727)) (lf 13086867491)) (node (node (lf 1062952877763674252) (lf 8855355995265201438784) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426915254295) (lf 936857584546742342) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 747687701318516772) (lf 16577880279) (lf 16577880279)) (lf 1008913530592428078))) (node (node (node (lf 13221798021) (lf 1135030259721961539) (lf 13221798021) (lf 13221798021)) (node (lf 1548459) (lf 1130538755527983112) (lf 1548459) (lf 1548459)) (node (lf 876645) (lf 7231763265011608305676) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 1062963868517138480) (lf 3359007) (lf 3359007))) (node (node (lf 1204243) (lf 9372026940224896368670) (lf 1204243) (lf 1204243)) (node (lf 1026932878448541828) (lf 127553751908456) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908965) (lf 9002749776382260445198) (lf 1908965) (lf 1908965)) (lf 3391835)) (node (node (lf 99517413499013) (lf 8855355985369596788782) (lf 99517413499013) (lf 99517413499013)) (node (lf 61028331806791) (lf 138001863180336) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856913457) (lf 127555698065512) (lf 62129856913457) (lf 62129856913457)) (lf 963859941058854942)) (node (node (lf 131403384938639) (lf 9372026958916594040896) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076770979996205891734) (lf 1130538760359821392) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135256306679992) (lf 1098968476816900132) (lf 135256306679992) (lf 135256306679992)) (lf 1008913530995081268))) (node (node (node (lf 11208351879) (lf 7084324430306089467934) (lf 11208351879) (lf 11208351879)) (node (lf 532541) (lf 891797947766325260) (lf 532541) (lf 532541)) (node (lf 1990851) (lf 7305649320498383061004) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 1062968271664152664) (lf 3391797) (lf 3391797))) (node (node (lf 2080563219) (lf 9297969755648862617644) (lf 2080563219) (lf 2080563219)) (node (lf 15638143175) (lf 1130522263792844822) (lf 15638143175) (lf 15638143175)) (node (lf 132507057873069) (lf 7305793436785970806798) (lf 132507057873069) (lf 132507057873069)) (lf 3309929)) (node (node (lf 2617548809) (lf 9372026949020989390894) (lf 2617548809) (lf 2617548809)) (node (lf 1513271052884099148) (lf 138005219033136) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 132507192074449) (lf 1108015260638298220) (lf 132507192074449) (lf 132507192074449)) (lf 783720904101576748)) (node (node (lf 11216124835161333678124) (lf 1135024762163740750) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1827037) (lf 1130537662727225452) (lf 1827037) (lf 1827037)) (node (lf 1139548160517701820) (lf 9076689887159191650340) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 1080969474624847936))) (node (node (node (lf 11610988683) (lf 7527082316872943042590) (lf 11610988683) (lf 11610988683)) (node (lf 4362592303) (lf 747682759824424974) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 1062950676525318156) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 8560262136579375169606) (lf 3195205) (lf 3195205))) (node (node (lf 1269907) (lf 1008900880974069804) (lf 1269907) (lf 1269907)) (node (lf 1044953874094915720) (lf 1130531060825522212) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8855504637150434525356) (lf 82473304588310) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251)) (node (node (lf 1417261) (lf 1080962874132250676) (lf 1417261) (lf 1417261)) (node (lf 679955) (lf 135252279517302) (lf 679955) (lf 679955)) (node (lf 8389566565) (lf 936831191234248726) (lf 8389566565) (lf 8389566565)) (lf 1080971124496269356)) (node (node (lf 101716973625493) (lf 9372081019704308629600) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980386013) (lf 7969669054559328321544) (lf 16980386013) (lf 16980386013)) (node (lf 8389533793) (lf 972868784883105830) (lf 8389533793) (lf 8389533793)) (lf 1080976071694614604))))) (node (node (node (node (node (lf 1106053) (lf 1144026463994478659) (lf 1106053) (lf 1106053)) (node (lf 9002857885867424759972) (lf 137998642511880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338127) (lf 7969732104954111623176) (lf 6510338127) (lf 6510338127)) (node (lf 1729451533659799616) (lf 1044936279760633894) (lf 1729451533659799616) (lf 1729451533659799616))) (node (node (lf 13758734477) (lf 9297969747952281223198) (lf 13758734477) (lf 13758734477)) (node (lf 1040447) (lf 1130511268139532302) (lf 1040447) (lf 1040447)) (node (lf 15369543845) (lf 7969885229540465754124) (lf 15369543845) (lf 15369543845)) (node (lf 3227975) (lf 8781623070961850581072) (lf 3227975) (lf 3227975))) (node (node (lf 19059408908) (lf 8855401020266358947884) (lf 19059408908) (lf 19059408908)) (node (lf 13758980235) (lf 1098968479434702884) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574827) (lf 972859992816943126) (lf 69826572574827) (lf 69826572574827)) (lf 3441021)) (node (node (lf 90673421238059478307651620) (lf 9298122882434240004148) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973368901) (lf 936856485035114564) (lf 5973368901) (lf 5973368901)) (node (lf 16980549861) (lf 891813891356016662) (lf 16980549861) (lf 16980549861)) (lf 1144021519279570988))) (node (node (node (lf 2483134469) (lf 1080981571400237142) (lf 2483134469) (lf 2483134469)) (node (lf 499763) (lf 972862740790706184) (lf 499763) (lf 499763)) (node (lf 6510338137) (lf 7969885227341442498568) (lf 6510338137) (lf 6510338137)) (node (lf 3244303) (lf 936856480001851440) (lf 3244303) (lf 3244303))) (node (node (lf 783713206178758790) (lf 1080950779504345118) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 581699) (lf 16845537328) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 6051207674188580175886) (lf 16577781959) (lf 16577781959)) (lf 3375445)) (node (node (lf 1843393) (lf 9371756733043346669614) (lf 1843393) (lf 1843393)) (node (lf 130306155323589) (lf 1130531060959739942) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913796782) (lf 1107976777731325990) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 783715955963707422)) (node (node (lf 26941189316623) (lf 1080969471202017344) (lf 26941189316623) (lf 26941189316623)) (node (lf 103366625961301253300994070) (lf 1062958374113345606) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896681) (lf 7969741127546529169444) (lf 16577896681) (lf 16577896681)) (lf 878307492533633076))) (node (node (node (lf 4764803079) (lf 1135039058432458864) (lf 4764803079) (lf 4764803079)) (node (lf 1564827) (lf 698140415009931276) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 675621317361451020) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 1062977062656868400) (lf 3522847) (lf 3522847))) (node (node (lf 14161207443) (lf 7895990184446622285868) (lf 14161207443) (lf 14161207443)) (node (lf 12027736550504384708614) (lf 138004682408046) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 8560036925811680657422) (lf 15906726059) (lf 15906726059)) (lf 3375457)) (node (node (lf 1026915284114751620) (lf 1080959575597367342) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 61028197523471) (lf 118757658394672) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695729) (lf 1071964473386713156) (lf 62129722695729) (lf 62129722695729)) (lf 1008913529518686238)) (node (node (lf 1071961176664227982) (lf 1144026463994495052) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 729175) (lf 1130537661385048152) (lf 729175) (lf 729175)) (node (lf 1040507) (lf 1044936279626416164) (lf 1040507) (lf 1040507)) (lf 1144013269854871604))) (node (node (node (lf 7305658333200028598407) (lf 8855211861385427648542) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 499757) (lf 1130522263121756172) (lf 499757) (lf 499757)) (node (lf 7852597349) (lf 7674593209172499939340) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 9002902928456405270596) (lf 3408183) (lf 3408183))) (node (node (lf 963857191810515078) (lf 8265006130714777223212) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14027366537) (lf 747687708499165220) (lf 14027366537) (lf 14027366537)) (node (lf 132507057823949) (lf 8781532962685419290638) (lf 132507057823949) (lf 132507057823949)) (lf 3342701)) (node (node (lf 3288637449) (lf 8265006135112823734324) (lf 3288637449) (lf 3288637449)) (node (lf 16174948557) (lf 114361558589520) (lf 16174948557) (lf 16174948557)) (node (lf 132507124990160) (lf 7969732112650693017622) (lf 132507124990160) (lf 132507124990160)) (lf 878307491996762156)) (node (node (lf 16308920467) (lf 1135039055815114830) (lf 16308920467) (lf 16308920467)) (node (lf 1827027) (lf 6124958618387998687240) (lf 1827027) (lf 1827027)) (node (lf 1148555360443678942) (lf 9076734923155465437220) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 1135014321366990912)))) (node (node (node (node (lf 1138823) (lf 123151745400899) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424645268) (lf 747682759421771784) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523604055) (lf 7674593206973476683784) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 8560181054193896308774) (lf 3195139) (lf 3195139))) (node (node (lf 43433863536647) (lf 7896071241543333707806) (lf 43433863536647) (lf 43433863536647)) (node (lf 12953575599) (lf 1130517865209397262) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 8560226075896518934540) (lf 7047274567) (lf 7047274567)) (node (lf 3440973) (lf 9076843033735778336848) (lf 3440973) (lf 3440973))) (node (node (lf 1288081172555022350) (lf 9298167914032467279916) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 44535388921925) (lf 137999849750566) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438094895) (lf 90169885982756) (lf 69826438094895) (lf 69826438094895)) (lf 3383707)) (node (node (lf 90673421238059478307602444) (lf 9371954894725486215220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 186922882973764) (lf 1130531062973005892) (lf 186922882973764) (lf 186922882973764)) (node (lf 1135041812513980596) (lf 7305793441184017317910) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 864786790463569966))) (node (node (node (lf 10000343173) (lf 1144031964036055126) (lf 10000343173) (lf 10000343173)) (node (lf 516139) (lf 1062934733338279944) (lf 516139) (lf 516139)) (node (lf 15101321433) (lf 9076734907762302648328) (lf 15101321433) (lf 15101321433)) (node (lf 3424537) (lf 936857579513495600) (lf 3424537) (lf 3424537))) (node (node (lf 14026924169) (lf 8855401012569777553438) (lf 14026924169) (lf 14026924169)) (node (lf 1630403) (lf 107762542608452) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 738668407435853838) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 1351843) (lf 8265006131814288850990) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898132676) (lf 1130534359494672422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 118757188632624) (lf 1974385) (lf 1974385)) (lf 864780749256523806)) (node (node (lf 61026049810471) (lf 8855401031261475225664) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415303) (lf 1044949473161969744) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798329) (lf 882795691481890852) (lf 16577798329) (lf 16577798329)) (lf 98961281540148))) (node (node (node (lf 4764917767) (lf 1144046255204073539) (lf 4764917767) (lf 4764917767)) (node (lf 1400987) (lf 1130494775330652172) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 891794099475628044) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 936856486981271620) (lf 3359023) (lf 3359023))) (node (node (lf 12080816274) (lf 9371729710346070769708) (lf 12080816274) (lf 12080816274)) (node (lf 1035945575395639430) (lf 747682760361295894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 936826793187737614) (lf 68727060930637) (lf 68727060930637)) (lf 3539297)) (node (node (lf 385063) (lf 8855401021365870575662) (lf 385063) (lf 385063)) (node (lf 100949364644899552838074382) (lf 129752774836272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584161873) (lf 1062963871201722448) (lf 7584161873) (lf 7584161873)) (lf 1134993975837745182)) (node (node (lf 4362477615) (lf 8855446073854818779212) (lf 4362477615) (lf 4362477615)) (node (lf 15101272279) (lf 1071984265065775208) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 7969876235535350530084) (lf 2056427) (lf 2056427)) (lf 105558351306816))) (node (node (node (lf 1006739467) (lf 7084333437505344225310) (lf 1006739467) (lf 1006739467)) (node (lf 12953559213) (lf 1130533258238197772) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 891789696731316236) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 8707908145663846449220) (lf 3350935) (lf 3350935))) (node (node (lf 963857191810515078) (lf 918828887218683948) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15638143185) (lf 101166076878884) (lf 15638143185) (lf 15638143185)) (node (lf 132507057627309) (lf 8560226076996030562318) (lf 132507057627309) (lf 132507057627309)) (lf 3309935)) (node (node (lf 1400875) (lf 7896125296833490157620) (lf 1400875) (lf 1400875)) (node (lf 16174948557) (lf 127555698122856) (lf 16174948557) (lf 16174948557)) (node (lf 7986913395) (lf 828753600967917590) (lf 7986913395) (lf 7986913395)) (lf 94568939372588)) (node (node (lf 1387172460931489842) (lf 9298167937122211463254) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1728715) (lf 101165002981384) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 9003056033251550101540) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 112161125417036)))) (node (node (node (node (lf 1204363) (lf 138546787237955) (lf 1204363) (lf 1204363)) (node (lf 1396149972701069334) (lf 101165472743432) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 8523603999) (lf 936823494652854280) (lf 8523603999) (lf 8523603999)) (node (lf 3449251) (lf 8560262118987189125158) (lf 3449251) (lf 3449251))) (node (node (lf 9961593105863866925062) (lf 9371810767442782191646) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 17114325167) (lf 1130533258372415502) (lf 17114325167) (lf 17114325167)) (node (lf 7986798663) (lf 8707908114877520871436) (lf 7986798663) (lf 7986798663)) (node (lf 3408207) (lf 9076870070726705397868) (lf 3408207) (lf 3408207))) (node (node (lf 10671546511) (lf 9372080991117006307372) (lf 10671546511) (lf 10671546511)) (node (lf 59928820162573) (lf 1130511269750145062) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 1107975678219698212) (lf 132507192090799) (lf 132507192090799)) (lf 3539327)) (node (node (lf 846771849111306380) (lf 918839882334961728) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 1130534361507938372) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 8560226081394077073430) (lf 8523800663) (lf 8523800663)) (lf 107214061289518))) (node (node (node (lf 13221601413) (lf 1080987063388209219) (lf 13221601413) (lf 13221601413)) (node (lf 11585104751533025017898) (lf 1098963530357309448) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101272273) (lf 6124958620587021942796) (lf 15101272273) (lf 15101272273)) (node (lf 3473693) (lf 1107994367903711280) (lf 3473693) (lf 3473693))) (node (node (lf 1712269) (lf 9298167906335885885470) (lf 1712269) (lf 1712269)) (node (lf 11953940561512599404548) (lf 114359142408272) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908967) (lf 7969732108252646506510) (lf 1908967) (lf 1908967)) (lf 3490135)) (node (node (lf 1351717) (lf 918829986730311726) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 12349300784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 135249863295024) (lf 62129856946225) (lf 62129856946225)) (lf 918841536971112478)) (node (node (lf 91277957943850287122169870) (lf 9298167925027583557696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571270) (lf 1071971070926241872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443449529) (lf 1044925280483147812) (lf 16443449529) (lf 16443449529)) (lf 963877534721294388))) (node (node (node (lf 11208302727) (lf 1144052856904466556) (lf 11208302727) (lf 11208302727)) (node (lf 1548349) (lf 138001058463756) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 6125057699778824273932) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 972891881070067792) (lf 3244337) (lf 3244337))) (node (node (lf 253975) (lf 7896017206044386557996) (lf 253975) (lf 253975)) (node (lf 14564335815) (lf 1130511268676403222) (lf 14564335815) (lf 14564335815)) (node (lf 110016382146554406048989228) (lf 882806691564388366) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178857)) (node (node (lf 126455045701766) (lf 9298167915131978907694) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192783) (lf 134150821412912) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225344864161882050265136) (lf 1071975468502990936) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 1144003926154002462)) (node (node (lf 7583703085) (lf 9372081008709192351820) (lf 7583703085) (lf 7583703085)) (node (lf 1007711) (lf 1071986464089030764) (lf 1007711) (lf 1007711)) (node (lf 1139548161054703836) (lf 7969885242734605287460) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1008911880586788928))) (node (node (node (lf 5167489029) (lf 9297942726354516951070) (lf 5167489029) (lf 5167489029)) (node (lf 16980091053) (lf 85222084427790) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 1071933684510490636) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 8560226107782356140102) (lf 3522881) (lf 3522881))) (node (node (lf 153937533648904) (lf 9298077842039919706156) (lf 153937533648904) (lf 153937533648904)) (node (lf 1044953874766020804) (lf 1130512369127571492) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 139104127393965) (lf 9076861011850404134926) (lf 139104127393965) (lf 139104127393965)) (lf 3211639)) (node (node (lf 15772000427) (lf 9371864822732938641460) (lf 15772000427) (lf 15772000427)) (node (lf 16175079633) (lf 130854233006190) (lf 16175079633) (lf 16175079633)) (node (lf 9224480056519836713138) (lf 101165136478230) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008900885470511148)) (node (node (lf 134702591025331) (lf 9372081014206750490710) (lf 134702591025331) (lf 134702591025331)) (node (lf 1663131) (lf 828744803935240200) (lf 1663131) (lf 1663131)) (node (lf 8523751521) (lf 882796790993518630) (lf 8523751521) (lf 8523751521)) (lf 963882483530252364)))) (node (node (node (node (lf 1597587) (lf 1008923970718318659) (lf 1597587) (lf 1597587)) (node (lf 1396180759831953430) (lf 891797947497889800) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 17114587351) (lf 936849886690279432) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 114361557975088) (lf 3195149) (lf 3195149))) (node (node (lf 11745222791) (lf 9298077834343338311710) (lf 11745222791) (lf 11745222791)) (node (lf 12953575609) (lf 90170356564004) (lf 12953575609) (lf 12953575609)) (node (lf 15638257831) (lf 101165003030542) (lf 15638257831) (lf 15638257831)) (lf 3211601)) (node (node (lf 8191210140077751713934) (lf 7896017207143898185774) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12249124497688531386380) (lf 936839992360697894) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140203773485231) (lf 936839991890935846) (lf 140203773485231) (lf 140203773485231)) (lf 131954482479139)) (node (node (lf 1062952877763625100) (lf 9298077853035035983936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426781003847) (lf 1130517868967493702) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783975) (lf 828753601907441700) (lf 17114783975) (lf 17114783975)) (lf 1080971124630487086))) (node (node (node (lf 7231862348606289805445) (lf 1135030264486920288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1548443) (lf 698136016963354636) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 7305550241306580729868) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 1071971067906097200) (lf 3408159) (lf 3408159))) (node (node (lf 10134659219) (lf 9372080983420424912926) (lf 10134659219) (lf 10134659219)) (node (lf 1630279) (lf 138004279754856) (lf 1630279) (lf 1630279)) (node (lf 1974505) (lf 9076536752677232869390) (lf 1974505) (lf 1974505)) (lf 3440987)) (node (node (lf 125906229502117) (lf 9298077843139431333934) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535523106831) (lf 108862053597232) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211025) (lf 129754721321068) (lf 7584211025) (lf 7584211025)) (lf 963857187447791646)) (node (node (lf 855780147877691534) (lf 9372081002112122585152) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061472918) (lf 1130531064315183192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135256306548920) (lf 1107975676205858852) (lf 135256306548920) (lf 135256306548920)) (lf 1080971125033140276))) (node (node (node (lf 13355835527) (lf 7527046288075924013086) (lf 13355835527) (lf 13355835527)) (node (lf 8389140541) (lf 1130512367516958732) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 8560027917512914272268) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 1071984267011932264) (lf 3424565) (lf 3424565))) (node (node (lf 5838725143) (lf 9371756731943835041836) (lf 5838725143) (lf 5838725143)) (node (lf 14564253833) (lf 1062934734277804054) (lf 14564253833) (lf 14564253833)) (node (lf 139104127639757) (lf 7674728318260832927758) (lf 139104127639757) (lf 139104127639757)) (lf 3178861)) (node (node (lf 7046750245) (lf 9372080992216517935150) (lf 7046750245) (lf 7046750245)) (node (lf 12396716473473078771788) (lf 107764488822852) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507057856721) (lf 6125057705276382412822) (lf 132507057856721) (lf 132507057856721)) (lf 878297596391964716)) (node (node (lf 1466419) (lf 1144031961552699470) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 1130537662861443182) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 7969930278730879074340) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1080969471201927232))) (node (node (node (lf 13758472331) (lf 810734799580200990) (lf 13758472331) (lf 13758472331)) (node (lf 4362592287) (lf 1130494775464869902) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 7305793435686459179020) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 8781623065464292442182) (lf 3227973) (lf 3227973))) (node (node (lf 1269899) (lf 1080958476085739564) (lf 1269899) (lf 1269899)) (node (lf 1044953874766020744) (lf 1062939682415673380) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 9298240007368015970476) (lf 101165137297430) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3187075)) (node (node (lf 26941055082509) (lf 1135006070466002996) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309215443) (lf 138005219573878) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 972859988790083606) (lf 8389566517) (lf 8389566517)) (lf 1135001675037114412)) (node (node (lf 134702591025317) (lf 9372081028500401651824) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353229) (lf 9076473698983914684424) (lf 16980353229) (lf 16980353229)) (node (lf 8389533761) (lf 1044926379994775590) (lf 8389533761) (lf 8389533761)) (lf 1080976073842098252))))))
set_option maxRecDepth 524288 in
private def p28116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8da336c70f0cd9199638786648d7f1bb438d46a18df21a8230fc7010c3d001637f800488871b5422143db8d860f6a35ec6bf07b51aee36083da8cdb1aec1ed460b8d7a0f6a11bc66d046d001630580048c2b18540024ed38932014419f82c49d9301347644de7825e3cca0aac13102a937960288f228bbb17242ee4de3882a3c3a37ac2ad0de9032607e80c88aef17342bb45e78b96179a2f5c5cb0bd5054e098815286170ac4185414b825e052a0a4c12f029105160978144828f04bc0a341518262054215ec2ad0579132e2e784ca8bb717242ed45d98b9217622ebc5c90bad07a609a81e8870b0acc1c24143825e050a08fc0fb023d177e2e485de9bbf01847724dd580c23d122f6c5cb0bd932d60328ed28b3301340288cac887f16646ea843f009a32d26e1c13101d202840a845999b9a16626d9c52f0a4532d67b78cb4833f10f4289409b813600820cdc19b047a067a6d2c5310961359626284f8980b3d0416246fb80ae055e09881568da7015c7724157894a055a21fc43f0b3336946d981630da510fe3698dd5091e301402b8ee51bce35946ef83991e861a2436286dd0df6301402b8ee51bce04c43698157094a378c29c85e3096210fc2cc4d659b86375460280571dca379c09886d3091e0a9c7b98d651e761a2436286dd02ae12946f28de29ee7301402b81310da6123c153815102ae12946f18f73072e0b1c34486c50dba37962db8de508ce14e42584f73834203a408480a1196a3b241a386870c4e0262780c41f1e013dc625084c508c13dbe0568c049edb03a408480989ed704c425481529dcb04c477246a98e0a1aa27b4ceab05393d861538f608ae715cc1fc80c7070930166028db29ecf01840acc13102b13016602816d0da53d861cd82c68d670f6c35986fd0d7d3d5e02f8ed69ea3019476a46e18e021b82311c6ff0c451bae37c86ea9bc3060c23683191ead19ae387866b046d1b4e3698de11b863d4402a80571aca36942d782151bcd23de2e988f69ea337843698c051ec23d427b2c27304193d8660280611aca3d840788dde9ec70d1c7ad8ec89ec316e46e14f5f88ea13142ac84fc9d9312541a382c49b9b04c476446d38da630146f08dc30b7216d46ef8de505da0e346e64f5d84de065a7adc0970c4e1a1a7acc4470a4d3d5e26184d69eab114c22a80209ea7166c23046d39bc23d147a846818e021b4c22146138c261a027a8cda502c236ca7a7c1a90a253d3626285269e97156424d85269e9318cc31f4f4782f609527a2c49f1dfd3d0e153849707320b1a7a0c67d0d090efe34483bf09613cfe1f4832e9e7b115c29643bf8d8a1b721dec3bd07ce0efa79dc49707460b1a313c6f90c4d3ce6004800701c9083e00380e68417083c11d820a9d93019476446f78886166436987010ded03b6076896b04d22342076c25f04b2096c46e40e981da00440744503825e00d40a144ff8a06111c27f4f3786ca0fec19c464d8de6193279ac171036d3cce243814a9e6302fc0734f2f898a14020acc4a902b13cb61478eda9e570ab41fd82bc9e53086c793c7130cd31bf433441f583ea032a792c13302ea0082791c499058b0a9c1624f218076033278fc131094a11820aac4a500ae055232bc6f90cad3c76341869c9e3705cc0df46ab8dfa1aaa15bc2a5056d0b0615382c08d071bfc3414f1987ca0fdc19845738b9a15ca78bc2a508d20ada78ac52702e609522b9c57307f13c4e05f80cc8bdb108c14c85ec9e230a1406b81109e1f0a2404881129e1b12fc1b3856a9e17172c14985ec9e130ea4783c6170c813c1678289b9136a17c44db4f059e0a27ec2fa89f89e0b17e42ff89fc8bbb0ffc2ee40d38b92176c2ee857108fa1182067c0cf0012034a308c12f006212140ff81488c1f0014308860e859f018c1674f038b96166c2f583e70aed18be37e862e859f0abc1da84a7059d3c0614b85ee9dff04c40ab4efd8bc6144277dc0bf01d517be2e585ee9df30ab4097803d00411bd623f832b05791ba637f86e88c27184c37a4a9995362a641fc4ef78d8a1a02038c0ff00e13bd625184ab03813bce205841511f93b7614782a28c7b3b7431e4ef186963bbe30c86429ddb172c2f64eeb898a148a774c5fd11293b9e2e58159094a12a42f74ee58952055a771c13102b13b8606280e49dbf02fc0724edd8e1e1b1a76dc17303893b662538ed7855e0b3a76ac2af09560b3a769c13109560562366c4ef0d993b461fd836506613b3e33f86218df2188234ac70f0d291b8e37c86e28cc70fec198461d8c3a198a766c2751d9717242ee467d8e0219f2764c4ab02ad3b1e37186f90cfd3b1636386af8e1e1aba366c36706651a6631986c88c33186434c46b78d9a1ada30bc6170d653b0e1ff83369d8309bc7574ebf8cbe1bf431a45e98b9617a275ec67d0e021b6275dc4c509f53ae632f86fd0e0d3ade0b981c09d6b114422b85229d67111422385229d6304cc09a82549d5f05cc0ce4ead84f614aa755c6730c671c143194ea984e6065a32ec7050cb93a9e15882b307f13a961bd83a89d4707cc368c17304e60952295c1e1043514a6294844f0a5519de30e86768c1b183436884428ca71bcc329464f8e1e193a750c6711d3f1c3c31e46458d9a1912386c70f0e1918e613981988c37186c31c4e9d84ba040a74dc305065d3a66265824f07f1) (q (ReplayFast.packedGroup 6 0xe9265fc487007a0af265dc17d08c6051a65bc31f0d221aea653c47b193707f40a4447388e60ada62fc305099510ee19c8c3302da392a19cc0b318be0ce41758c9b196e366c7398029062a0ce472582df05ea3a0474a804f0aa6058c21d8e1b067a0cfc02b8ca6996f326c19c8e4b00aa0bac73982df05e20bd47408e931d2a0c5435285530cfe1a840b1835d1c360cf419f8ca79d2e18a467b46bd8d561af2312c48502910ce631283391b9a386a19ccca706723a52659c3dd077532c61398eae994f0b843124c9d810e0cca312cc5f1d0232743128df300620d4417b847b029239843128df303fa357264ece4b05da0b9c74a8e93015a33dc19f80b31936058c0378e1b18ba1bec74b470f867e1c3a312ce4b0c4a0bb40b48e948c4b39cc01584731c9602b405c80b319ee3a4c64d817f062a01bc3124c5f81723a4a380c48702911be624381468dab00c40a1433982c6392a199c33307c20ce2362c4ef0ac9026e05f809b1e6118a60de86d48b333dd41cd8dea82ab013c7b040998b06118204ac155012a10fc6898cb30b32329c0278099196e1b4c65f81f50d0e1a8437d8cbb0df232bc2a086288c4f04240944099887e02540aa8d1319661664653804f05ea0bac65c8cb10da632fc1d18f41013116660aa8c9d005e3c4a0aac09502aa10f602b8f4482ab025421f8599067e013436980b3087a37c462f849700de0b143438627012e06840aa8ded035636da21ec43f0b320cfc026848f058a1a0c36b86870dd6189c04a80b31b9e0bac36287010962123c19f843d08d2370c37d8dd28d8b02cc3624dcf887e0cfc026848f058a1a1c350862701660afc17b86c506ba0c34019804d091e0b1434186d70962118c15e46c58aa61b1462c815500de068404b4d0d80520c5421dc35d0d3e1a7433e8683087531760268ec903563d6a362c5530a7636ea2ccc095087e34341e182df1b9e166423486d30166377462e848d0d4a19f436c86c50961343604a8057087e344c6ec8dd70d8a343437d8de49a1b02546d8843f0df6376c0d58d0d0c513b560bd84609da734341ae4ecf88fa170a6f2ced51e2d378678e82c49b8706ac2894d63889e13e2689c09500ae3b52686c48b0d3a1a8437486db0a2610f42584cbd9e76358a2ccc5991bb20bd46eb459985be0b846f440dd9d7a12c204ac095195a32bc2cc8cb705ea03722ccc095195a10fc6868cb30b3232bc2aa8163197210ac1768cb1016630d418a83630d3a1a0c1c68f43197a169c65f4d0d995e0b8406ec163197102660598c34812b10fc06e833f009a02646ce80951b4e0bd41758da9091e0b1434286870c3e189c3508d12812b10fc04c8d9d01ba013419f80951abe0e6c16186850d0e187c31386a11a1a0bb4689c0b31b42315c6e1806f00520d7403d81cd012d343606e843f0132367404a8d5f0736367419f804d05861a1c3508da90aa618a204ac055016602541768d131b51025662b8da1005202540848f311a19344e026833f091e154c16286870d4218a6215836081330374026843f1da6344c0d3833f0d0e189c04c80d701ba013421f8ed31a26069c19f86870c4e025c0378f6d0c51372e0598c589a27344c17a8db505da36bc6d68da3871a16d46de4d1381ba10fc76986870c4e013419f8d13034e025c0b1806f0166317a689c0dd087e013419f8d131b6a0bac05987009a27037421f8db7057e0f0c17b80331da61a0c36b8499067e3df46dc847f08563794628c30d0579037621f80dd1b3a368c170805905aa31446d480b31b42154c6e18c5706ba3ccc3524c0588da01bc01481830c4b01ec76782b681bb10fc03586251bc20bb46e582a505ea375c6d881a7009604b40598c5d00de00a418a8c051ac6155421583630d3e1a74307862301ba024a602cefb1a25189617082d5016601647c48163034e012c6028dd118be01bc0148315012e1894311861f0d3a01ec0eb835c9f1301646db8daf18b212446db86a50cfa1b6423484b10a763dec6dd4f8782123e1621281289eef04240744dcf9b9e0b7c7bb4dcf9bae0b546e74de59bca3c741ad4f8387f610e27c0ceb50b493dfe1fe85d69efb11942a284b09ef7128c76b4f798cda18c27bbc2eb1b9536ae1fd832e98a30d0476b84a31b5530161a08ed7094637b2380cdb71b5e301462c46a580521c02314c0b318a10d7e04b835f0c521a926f5c3a31bd53dd66b383991ad535a66af8d6902c635827b9c3e708713dbe6e38d9f02c636b27a0c029091e1c047a082c6980b00a4380848f18093cee1cd839d1bb93cce350867e9e471b5c2584f1786820cfc6ed4f0f8846047a773c41b08713a66183807095ef2bcc57b83f8812b013419f8c571b42370c03780950c4a189c33e868708770adc21d82c49bc337646d181631b61370e62b83151b411c6e24782c48e1f123c2a982c50e0b3c741b04701862a3c5a37fc5c30ae2170237ec5ad0b6615dc23046f9867e0cf465d46f38a7606c4376c341128d1b562528ee28d8b36c42a98dd88ae73a9c2b946c380c2370a360c1311dcd19e62e78e988cdf14dc6f041f5854e3cea060c0c103e917562e285d4827704ac09d42c7854e0b1a2f2c5c70bc90b0e15382c28c8f19e4323463b8cf218ea30ac66f0c29196633786588c5319bc31446898d8a1a22348c6f30d21197e37e865e8c171c1430542378e0a) (ReplayFast.packedGroup 6 0xfdc05783ed07e619e412782470ebe070432c816702da1b9c19b8537038a008c005800d047e06740c1856d0cde1b7c18c8a5905b22e0236fc6e51b9a2e02337cb8d063223d405885648adb15b43928b8c8adb125415381830986127c4778aef16be11ec236866f0632118436f87690ada1832477c49f049a0fcc6ea8ee511de11ec7dfc46114c33efc2bb48ef87da0afc1f983c115e22b345848319074623c2373c00b001a09341f9803d15f61b9c5774659849e091c3af81c107ca0fb41fb83f30cf202bc005800d049a3f0c32c82b5118605a45158a170dcf127c23c8ee508c216d42bb46599f8628040c1823f049e0674123875f038a298429b83f707ca03ec19b8a1b0cde0c64373885f0cb2077604681a103ba23bc13f825d082a044c7e2c63f0c66040a7e1c24f048e1d7c5ebc0ad038929860568a329187230c01e80331415230e50d803115e11d7e3af88c314c22e1a54fc03b153d2e1e5058fc902da3b8c24f8afa94c3230c3af8fc902ce05a4771849f1455230e3af88c3149205a40ad8a69170e2932461c3e507ee02bc0198337047e093c0ce875f17ae3f0c0198fc515e20c6446181a914c22b9a7e2c03302d2056c7e28319171a2e1c58a4fc582b600bc5308aa097af2c0c0b4815b17ad3bde18c82b68ebf02bc018875f146605840b68bd7965a2f3c5c3c49f1dc51d7e1f283f701fe03f477c8337015e00c411f824f033a1d7c5008161149a3b8c24f816d14d11d7e07f80fb03061d7c18c88c314c2029c7e84a6191860fb41238ee3095217bc47c850f11dd1d7e50d8161162a3b8c24f816d17191c9618c86e588da157633786e51dee0ada057c23f049e06743b7855d047e093c0ce80fd048e03fc7e28b871f861dac39281c5038204c401082ad14c20ab45368aff17220c545d980af02ce28ba392cfc301fa03fc3af872517ae06a459481310042114c77147258ebe03fc07d80a701fa03fc7e8813100420ab43924fc39fa63f0c5364b879f8a157411f824f033a0fdc07e824707ca03fc19b82ad004204c40e08fcf1fa21d7c7e98b8714d93f4e0bf818315fd3f467e881ab034e2cb27e8c3f707da0f941f98a7d03522a627e7c0ff01f6029a7e2c55d047e093c0ce83f701fa091c1f280ff01f62d3c5288b5315d63f440c28337055a008409881c1161a1d7c0d880a71501157611f824f033a0fdc07e83e501fe15745a78a511f8a2bac7e883351f9e0cda7e8caeb030a03f407f876b062e0c645a18b3b1f9f0ab40108131161a0b9c7e6c15d14253f1611f824f033a1dba5c3ca4d147e29240d381810ebd1dbe07e80ff0edd15767e2823f049e067407e80ff0aba06040c18a490edf051c097844b0041157611f824f033a15747e28fcd07ca0fdc19b876f0ed629860588a588ed703f407f876b0eda008252cca61062e0c4c52c4a6194c20c645c3476f849e03f412380ff01f606fc3af872500421dbc3908fcf0ed51c9607d87710eda1c947e7c091150a0c6451f4fcd847e093c0ce855d01fa03fc77c8fcb9f8e0bb47e4cfc902b6059c5074fc995ce05845054fc79f8e05a40b18ae69f8f2bec0ad8b249f8b08fc127819d0aba03f407f8b291f8a00840978fc69f8b08fc127819d0aba2ca47e28fc782b62bfa7e2c44b028d15761fb80fd07ca03fc0988021055a112c19b855d14da3f140a38afe9f8b0ab45c8817f0eda0c545d981691796059c1798a2e8abb0f941fb82ad066e3f140c0876d1f8e15740b48a688abb0f941fb82ad066e06043b68fc714b20c4c2ae8a609f8f06041568319062e2e1c0b48b8d0abb15742a5877c9f8b112c1568fc503061db418c814715e13f160a38a488ebf03f407f875f0eba00827e1c18114913f0606c810e8427179410981b49f7f07fc0a24fbd89b6139c2304fbb86a601e40828ded1f1919d633486749f73173c26483f89f6f038407180209f6b10242e3860a9f670ab4158832e9f63139426c84609f5f101420489b28d6b0c0417c849d1dad063e30c86b48313063c11481889f570dec1e3839087b3096c0e58faa861f0f64187838e9f5b0a5c0e3c5a1083e17aa0e1c1c7048a070a7d5c17103153ea6275832e9f4f0dec3364fa58a3a3e7a7d1c5910bd53e8620d8f9f852e3bb27cec57f03dd3e6e1388eca9f330f7c1dd4f97829e06d20dbc655036d3e5624081449f2708dc33382168cab191432a4f91829e06ca32dc1ef0cd6196a7c7c171039a062a7c6c303063d3e2e2c485da9f1313a426e84609eb709dc7ad4f81810601f40104f7587d20cd27b6c30306353d8633486409eb70ff474b4f43894a054a79dc51d052e0704798c05d038937fe0ae8dfe9e2f027c0df461d8d5a18740f84efb8c761ab276fc4150122045275cc197090205221a6c30306993a5e2768eca9d2b13bc043819c9d27018c76f4e819dde0d32739c4a11f011c1e0f082650afe07bc330865f0c361c1c08385d500e613340ce4e619d7207ba725c2611c3701e40834df3814207126f8cddd01e537b634886368d6f1adc38a4deb890a05126f2c2b506353776319862c9bb700e40a14dd388f605126e7c8ff00f2270a6cdc47b1abb00c40a34c338532108c2f54629883617aa21dc05d0c510ce66ae843b1d2a398472583391866366c653c039194d370e19f82c29b37059c6f94d1380c23bfa101c039090a080c0a44cf78d62))) (q (q (ReplayFast.packedGroup 6 0x5f416b82d908ae1b7c01183f707ca0cc47af8b0316ee329c56246df945603f407f81670dbe2bea2adc1310ed1115e6e6872508ae00bc2ad8fc88ed311d412683f3098a11842da85af0aed1c9622b802f02c23f245888ca7154112362c185da88af0b5c017872514550b6622b82d705b228ac01781611b9a2c9222bc2d705b22e8416b82d908ae2f3c534802f168602c454842d9849e08fc246819705b203fc07e8ef914360bbc3b48a2685b300bc058845705b2127c24e876e85b300bc058824f08ae091c0e282d91dc61dbe0b084ff949a2cb458c8b4314f912361b480230abe08fc1f284ff0bb602c4246465982ce2bba246c0230abe11d427e844f091a115c017824f048e07140b08ee30b6a2c42246c0230abe12341b484fe8ab7285c6538a04891b08fc1f28a170b6a176a22bc023098a156c22b848d08ea13ec24d823f07da091c1f285230bb6169c2f5448d8046115c16b802f145613140b08167164a2bec5b78131094a12043b78659001a118222bc2d7005e115c2468a59094a1c9252cc1611dfe2c92246ca59091a008a59dc49b0a4512361f6849b0ab61314123848c94b3008c262855b047e093c0cb848107ca169c2ed88c386d213e222bc02f05ae008c11f824f032e03fc07e812f1456115c01080391409115e16c800d05de289c50f84810ab60fb41f9814908ae28ec1db8399104e076c3ea8223142d115e2d78a1685af00bc0b682d6875f115c28042d7967600bc52c8a1b1186289c50082d7075e288a59dc02f167628cc52c8a01095e287c5a18a0301620bea5a1c06f068e317259dc023098a280452c8a1b1186289c01783af1446156c1f6824702c6283c2528ee5091b17ac29143af8aa211a4352867d0db212c4244848d091e28ec50f83af1dad296601780fd01fe2cea461c02f01fa03fc4618a5914362cee77c8a6182d2282a52cc16d005d230e461802e91ef011c16348c382da230a477c0fd00720332461c16914161da61c68a05040628da32bc4c51e3d00fe05c82f6805f03f407d80e5005e19e4552402f805e00fa19bc16b15d500be568802f01e2284a01fc03f1696294407d86570ed22cfc2478337142600cc0188b3b15d6057c05c8b0d16861b4c3528f3916b619ec5688683009e0e8c163433782d60cda3b4c03f1696230c3b48a1291870b7c5a3476982ca1da23fdc13d032d1da66e68b0c8ebf05ac59b8c9b15d5195e32b803f169602e450982e302ca3bfc586467981fa033232bc03f169603f407f8657004204bc0988aeb02be2c3232bcb43007e2d2c52882ad055e2cec59f82fb0a9e1a9433f86a1062a02b41ae833f150100fe528802307ee03f41f280ff007e195c01082ad055e2cec59f875f16860cc418a87fb168e0bd450980470ed2156433c8b528ed32d1c22c8475047e0f943b484f88ff70f0c5a183ed07ca10e421587fa8ebf03fc07e803f0cae00841778b370dfb2d1c15686fc8caf008c23a824f047e0f94097845b032e195c5a3875f0abe13ec3b4c5b30bb51d7e32b8b47047e093c097819708b604c4011847514a20fdc1f6824707ca2d0c1748b3b06620c5427e855916a607047768793100a143c3f746578cae284c59b82ed0dfb2cec1c685b516ad195e0978aeb0262057458642e381fa03fc7aa403f804611d4528824f047e0034005803f00da1bf432b855f06d21d7c22784fd05c6065a3afca1316762d1c1b4855f08ea0b643b48b3f098a02c40238a8100de2a04127824716a607147b18ee303622c3232bc03f16761bf45a3800b001a008c23a8a5116863c6418a86570ebe1564262876988c213e42c1838d16ad1d7e5a984bf16862d1c1f683e5087210ac29f89ce8caf01b432b80ba8dfb01b4509803f1676002c0068a510046093c12382ef16863c6418a82dd167e011c37e849b093e195c5a98b0d03822a0419e81b1126d1bf623a824d07e619e45a984c50df919e619e853f1a19195e127824701fe03ec24d849f0382029a057c44f0a0100fe01d8aa4804702bc011803f167600cc509803d15d605ac0ae8b4b1e8a2c3201fc02314a22d3c057803f030a0cde1718aea807f008c057803f05c700e4552403f87ca0fdc15a8337004629445a78319015e08fc127819d005e00fc59b80cf0402177c47b8b56805f00bc5524023815e008c171806d145d0b8e01182e30adb05b45e542e382c23d145944023815e01b401141dd80de01ea011c0af0ada19e401182e30162280c33781dc85c7289c0c1823f049e06741fb83ed07ca0cd45118317087210ac47941dd943600ec5024023847e093c0ce80af0ada19e401183f707ca01b41718335144602ec0ee88c314360ba40b48a2a83bb060c18b80fb10be153407f846d056e19fc32b81dd014d0b8e2b680af00da19e417180b10cde280a171c0af0ada01b41718a1a8cf328040178a428adb19e42b6816d14d2126c0b08eff14991b9e07f80fb014e06f40b08a4c8cf315b405786790dce05b45488fcf037a1c960b08b248dcf05b43378b8d007a1b960b38afa8dbf3be417d46798cf201a47e480af0072058455046798ada126c77f466f8632301232cc24d07e63b94530456d815e002c006823f049e06741fb83ed048e0f9412683f30cf21d7c0e0865902ce05b436f856d16062f3c3378b768dbf09341f98a4914d22954337c47b093e3b947df456d87ca) (ReplayFast.packedGroup 6 0x3b9237bc24707da1bf47768b531baa2b44095849f026211d412683f316b61e5c2da84930bc62cfc1e08b570aee0a9c1d1856f08e21bda37ec49f02621da42dc86fc8def1bdc41984c108c11fbe7e48b0d1f9a2baa3cacad301e22daa2b6c7950ada28aa3cac795164a057457d479582ca05ac573456d941e057c50543f7890206540a3433980d600ba173c0cd041900be05c80b3005d06f625085268047008c5d982e715fe06f451782f3179605a45a741bd837a0b9e1fb802317660ce45e582ef17820b9c2b68b9086730b9c5c8802317660ce451782f117820fdc2b6c38d17b50fde1018ac085cf008c5d982e7145e0b945e5833982da2d3a033c0b70085008e0338023016629b2033ca2f00ce06f657f8167169d03fe07e80ff026201940104067804629b419c8b29169e019c054879480cf008c53680ff006a03f40338b4f025e00841578ba706722ca41278247152a06fc0de406780ce2b7c3f78b4e80cf15b419c80d507ee019c54a47ef86722ca402a879582c228ba033c08d00d6019a2b6c059145e0ce43f78b2886730ce402b8b4f0ada2dcc6538ac08adb15b4517433987ee03fc07e812f004629b401a8021055e0d445d38a95067e3be40598ee506721e546ea82fa8f2b0abc5d383ed07e60f0456f83a310190fde01180ab14d9008e0398023152a1e541fb8a2f0fdf05845a747959652017402143f780462a540398794804701cc3f78a2f07ee0cfc5d3805900450fde4778b29011a0d441fb83e500e60cd4127823f048e06745a781bf034e24dc03c88c491df1fbc517807300ae008a3f7c08d06a201cc03480ba8f2f375424f83ed07e601947728ed705ba0eea3cac05300451e4e79982b68edf12c475e86a48ed712fc2b4475d848e3bb2392cb5302c22cb2373c45706820cfc5d546df87a610e233cc6730539115e1fb83ed07ca0fcc5468a99067a2a22171c5b70bb50b66009801509361da216bc3270339067e188866c80f7010c50280070cf101162d083b6808700bc05c8042805f00bc0ab8043005e093c123807b00620b8c022407b808600bc0cf83f707ca04c403d83310046093c11f819700da03f407f8021089611642b484fc833f010c017824f048e127c022cbd71dc5000618a8000805f067c1278457005e008c12381bf008a3f447e384c51e95011601782d9048e093c0df82d7047e115c0cb8043008a1d740bf807915e61e4c16a8f18808b010c022807b81fa03fc15680330041011602282d700860fdc07e83e501fe0cc403d806d00410b6622b82d9005d0b5e22b802f05ae0b66526815b14910b5e123824f033e06fc1fb82d7047e115c0cb8045008600bc1f28fcb06620b6418a806d01fa03fc010876b0fde05fc19f8a7a85b32bc45428b1502fe0cfc0d388c485af067c11f824f08ae065c01183f707ca0ab41988045005e091c0df82d705b23f447af8fc688af0114021802f00460fdc12780fd048e0f9407f812f1df200c419882e3004201ec0cf81bf05ae0b647e88f4d0a5e156422b8a7d162a156e19f804d1a19115e0d3816315210b663ca8797062a0cfc54242d7949a28fc0dec33f034e1e5a0cfc0ad008501ee1578043005e29745c08315015a0abc58c824f048e06fc54481a70f29011658f802f02c6056c5d7843f16ce329c55a404385b2010c511802f05ae115c36f80fd01fe059c21f872516cd010e03d8043005e0b5c16c84570dbe008c2ad819f037a0c5452e80450dcd06f65c0833d067e2e5454284c50ab2126c29381bd02c22c520cfc04300f6156c01782d9061a0b5c22b86df00460fdc12780fd047e0fb41f283f301fe3be40cb8f5f033e059c57b419f867a067a373c6e714b9156e03d84570ab600bc16c82d70dbe059c5248a55194e290a2adc07b008600bc16b82d908ae1b7c18a855b02ce2bc45af8ca7155d156e03d802f05b2010c18682d708ae1b7c011824f01fa08fc07f8ef9032e3d7c25f8dcf0a82067e0b38b0280f7010c186802f05ae0b6422b86df0046093c07e823f07da091c07f80fb1402287c18a8a1b1df2065c5058f5f02fe28cc19e80bb1dda029c48181c10bc63b9451d4043804600bc16b82d908ae1b7c1fb80fd07ca03fc0218a010ede282c77c83311436156c0cf400180520d74686869f0002187c03d455b8936156409785550ffe1da450b419f943e00a407f80fb1466150419e84951686156c501869f0d3a029c33e86e90342067c15b476f805e010c5008457143e0b5c16c86df0046093c11f83ed07e604dc0bf81971f92285c098849f1baa3b9450483c114760e8c3ba876911f60cf45194043805e0b6416b84570dbe03f407f804302ce29243928a548dcf0cf45384045867e1b9c51f4043805e059c021802f05b20b5c22b86df07ee093c07e823f07da0f941f980ff008a065c57b8fc9026237547728acd07822c241d1877511e2008454f8f18808b0b6401782d708ae1b7c02280ff01fa1c9677c85b905f1156e2a0833d06b901164778aa8808700bc16c82d708ae1b7c2ad8047008a010c58c8dd515b1156e017817f05b20b5c22b86df0ab62bcc5b18ca71561156e01781d702c205fc16c82d708ae1b7c01180fd01fe1dbc1ae869d0d060b1424484950e4a0ab477c8ae71606156c577476f805e05840bf80fd01fe0cf419f87251df22b9c5818b87037a29ea392c02f02fe)) (q (ReplayFast.packedGroup 6 0xd43124f2384b6061a523c51f148d3c6625285229837305c2a78c1a9e1f001c0664bb39e262eca784c2090072081a780c417051a044277cc63b0d713b5601983329d8f0b2417f4ebd81b6035c4564ea5829a035410b4ea38fae17d44204dff826604c40e04df19ec2085a5d9c2051766051a6f3c747163221126eeceb3028d373e2cb85e49b4b173c7a34d0d889e13ea666cc0b00c206fa62ec26d1db929ee2e68a7a981707140ab81be980b09d47c54acf87fe177426f8ace97b7053c68c4bd787020fe25e7c5f912a92f2e3208bc18c5e03d25d9c205090a08225d7c06301d52eae48785f512212e9e0b88b8696c710441e38b629743133c2ea4b9d840e12045524b958c8218bc0794b918e2a17920c5cadf03152e36210811e96bf2d7c31a4b878a1a06da5abc63b16ad2e0614982a296fb0a2414588b896ef14642f44b7388463a9a477c41111dd03e66ee80f88dc71b8c6db8dff18351b8e5b9816502d6367236dc6e30db507e612581f903312b3e2e48c330bda108c2508ace94a317241398a5103320f940ff85de96e730040af8c0a806f0af465f8037032d2dbe22984590a452dae006801f01991636139858d09e617625b3c16d02c2381a1bfc37f0b3a161455e4b6386f623ba5afc62f01ed2d6e19e8ccc96af1c2c2ea4b538496065a5a7cf2716110e161c283f8969717c44224b4784d637c40814b438cca18c202ac05501d52cfe7a18f6b0bd1056602b81589667071437d81be965b015c77f462b8cca18aa54cc29715312ca61e180f8946713a45194b25878e3a9258fc0d704352c6620b8f10962b18347914b0d9ed632d40a8806107792c2606d859704390176211829900b92c1e13a8af6960713b43b44aff8942169254cc5210a3e2a6257dc4ef03351b962f685150dc92be611481b2959f3a9c069405d80ba2b3c2f74af789d61772579c14f12ad2bc609a8a9e95d705cc14b851d0dfa2a242548eb695cf0f747ba4ae184e604fc2c582068da3037c208829d1d4204420d7c233035e0862052c0fd03c61b42051c0a501450f661ec8adf8c9a18da56cc08d06551b161b386c495a73b1c26b46c1882a3c4202ecf670d8201741954ad1888a3d62567c43b0d82018408f4acd80e611ca542c24b047a093c5424ac1849608f410340a381460082193c2ff064e0bf255ec1e50aed2a9610382090072051a41ac8351072118254aca95154a1182554c1e50b0a3c0a552c5ff10692a862d08f00953f078c0104a9984e61b4475881e508c12a562ff8838836f378c14481b6952314742b44a8d94c2001c0198ed705fd2a260e08a8103892a167588ed504a92a0602e8efe94fb3d8410e4a7b83ca095253cc2ad055e0bda538c2551d6205dc2304a5184e62942536c13f033529a601b82bc94cb005c0754a6186020bdc02c8ed694bb015c0a84a5982e609cc0118ea3032d295611981b4837b30cc0de85ec94a30664526c1f304a9292628285ef88460a642f74a478a42118251fc17718bd28ee3238794946f1be40a38031060115ee2bd8680946709cc09f8a2f82e6066228bc5170a361182515c2671f751e5e202879687e7122c1f946e786a21b9a513c0470589288e1a98f8c943f10447e04a1b84c6040a50bc2671c351da613a876888e709ac082402b805611ca509c47b029114de02781f48a270d1c29b84950356130c28944ff890613fa07fc2af01fd1be601e86f8941f00f46f34a0b85263c2c7b885ea94133da470d4a0584d6040a501c3fb06d610e2500ce3901e235f249bc51d0bd923ee5338a6507f123be7848110918b104406c81108f2f0f14752479586060f6a3b4c5890bb11d7e122823909de0672392c4f70bb91bf614b851d0bd11bde2cf8f528dcb0a6421185ed0bd614647a9432b85323c3a191c27b0539087e191832b07f1087610f822d0439144626185108cb31054778810e89ff00ec15e43f388ca369219cc4c50946148a19bc3d10b810b9619384f885b300dc180424d868e2e720d8c0ab008501ee23f82fa8047008c020c04100f60b6424083f70086001c0d8814903fa09340b68abc849b093403d42d985b20cdc5a542d982da1b9203dc041067201ec5098a2b07ee2982126c041169605ac575848107ee010c003875f154906c65b7816d166d010617283f7067201ec12681b1008216b43ca424d8b5e06c602082e507ee010c19c807b049a2d6c0b08b7d16660b6424f83f280830ce417283f700f6010c030806300b6196416c87250086010427f816114a22a040d8806f1ec62cfa27fc4ff1619093619c82e507ee01ec021824d15a2291c0b08ad3159e0b64032805d15c22b645a18a78849b12dc17283f70086093465382d907e6085455043f3849e091c02e81c502a5093623a82e507ee010c0038149002a0ce403d812f049e091c12683f30cb201740a981c5098a11842c285768cb32c440b08b3687ef00d41fb42e586721fbc32c8a131baa0ce450b8a0907da091c1f283f30b7216d42d783bb144e28dc51d85eb073a0b942af8559144610e4519842b0bc627c2172c339144e0e741f683e505ca1bf451142e585ca0e3450d465986721fbc1f683f30dee2bac32c8dd5159a16e42da85af07762be45838b09073a12fc3b482e5071a2bc23b4caf907da0f9421f86fd8872155421589ec8def059c59b86fd0dee093c1238f6b1e62) (ReplayFast.packedGroup 6 0xfd42e683eb07c617242e583f1025e11842838bc307ee13e447d8b49061a00a429e80dd056d141e29884c30e3e214441385931629080e2e785cd0b9604bc23d8a0705de0dd41b483730abe12dc230852304062f0c5e28507179215ee2f1853310a1141e2e485a7178e14cc2e98848840704bc2e685cf08f611842e58523008e1724406820317ba2f8c24a82a70b9242742848507058a206438e86850afa15ea5eec38d172d080e1018be10b4e2f7a101c12f0b9a173c23d84610b92172c10185a717ba14cc5f1c84910a217cc41a420397c6080c565480d857e0fac2e583f10b220e641db90a1104e20cc284880ca1432e5c5e2838d17be080c563509d8b92172c4048857099e2e4c5e1838d1586080c5ee4a0788f6281c84dc3690abd281e5038a299b3602d612882410169281e84d8a39143a281c51e85ad071a28a2503ca07194e427284fc4b708c142762c882ef0b7d426e1018a068abf173c2e4855f09f10cbe1fa83e306620fdc19740b5816a067284cce1b025e121c8239097964e05845a644d7898614c426b50959422058c50a4e1b825e11ec70d50478b9e17341579046a127154c29d8b5485cb173c2e4852f0aa6151c51282e51461386e2e785cd055e386a848c0ad1515423e2e785cd025e0ab42438460973311a42338b988f270c4c236879306c542361118edca11709fc12c81e1053a40243385089882e0a2c6f1850f0c8a2e42843cfbb020542161b784ef0acd2e9e0488ba69533172c54c4f8b84ea0ff47c55083852617aa840c0d720ff2f2c788507d860a0cd2359c6b30759157618c80290ab941ee2a48e1ea0f3075414e50778bf6264a83acfcb053941ce122823d054541c62bf8992a0df02cc1994f0f80223c3a836c087033541ae08090698d3210b2833c26d040e0a8a832c36d20c70fec79f84389dfb09c42ec449389263bf2830ca0520bf3d24088505d94363d24462505b84e22bda82cc2970bd1408e09c843e98bf137c62f4b8781222e1a08ac28d02293ffe0a18145000e111477f470f809a1c3a1c1c25d2045093e13b8ffe83cf079c1c1423f849e008c266823f0339026e02d809a9413099c5044e13a0a618fa60cc16902b6384a603cc071831415e81086c6a0ab099c08250538c6640da811c2672045003e00780070115414660b815d1bf5307670181611839413e204840b080a22ca826c6331409412e24182bca09309fc462504789561182534c32d14d141166ef83b6a08705ac0ae8e12a083099c08145df84ea177a103c2430472081a061c0c3019940fe0ad8167181d40d60979034a07b0bec15682b908c140ee3718a4d169a285481cc165161d286650c8b38a04709ac4754a19943205b45b84b6796ce408a81bc25d020940d60998198a0671204280503188ee11ec10341f984e607e2610c26703aa282260ccdb51bfa057460c4b6796ce30840b18c0c98432d9c61043af88920eba608c4e509d60af2603d0311822056c603503182ce05846d3502f942e2172816c085004140ae226845b0a0135762408d5c815f11140574a7184e629c280fc1cf0dc529a623f8a68a03b407480f50298c7a0442526c1fb1499409e813902902be05ac6085029980e05946d350279bd230c40ae8e16a04b092c11e820ca04737d460a81651c41408674f8f10953f3ac454f8254a03f21bc0e4885c843309ec10c501d839e075442c4a019402305a80dc405074929960078a64a033286c80bcf491ea940261449008959f0a645675015847217aa56fc07909a62b7a809c14f1ad9404614488c49be30724808457581f615d408f4a559632190c329850b03a2053c52a8df0a02305c40da500f8272075c68745038df23e5428183329f870f947e18022a01b07847a38df102ba3fc27a3c1e104c62c647a381ec9be30a3406b8df0a01715e42ed4df19be22c62804ce9f0cca19ac08681ad042d2c7e1428b1ea00f11d475d45758aea0952802c2992007071c0754ead84f63ab2800c149002211240f44fff89e6161c2ec4deb9bd63e542eb4acf81f6172c7588ace8aeb03142ba4ffd878e260a2bac57503d1086e142821a9ff711f42c74ff98af2175a770c0611dc13fde0af8c2a9b9f0a1c6e74ff58af23cc27f9cdeb1f2a17627f8c287082e3fbe06b8b95972a04427f6c1e11e613fae12c81ee9fd315e41e18fe89cc339847ef4fe98b2216ea7f1c59d1fc53f9e2bc85ba9fcb16742d18f889fc7168c7de4fe18346085a58fc6410cd2078458f4fdf84ca175279ec4511e793f7631f8fdb8cba07ba246c27709193f6613b82549faf06b43354fd5832e13147e9c48109f13cc61318f3114353f4603981969d7f3afc50d4fcf84c63d2e7a58a1a9f3b098c50d8ebf1f390e0e1c185769e530a1c6e7859701b63ca26e7c40f1b9d06be0d785e49f9b15e42ea472584ee1c927e5ceab14353a8e751883a9f9313ac2eb4fbf87fe3efa7e3c41113e13f0e2668f9a9f8309c42ed4fbf89e23e3e2c385d681330ffc2ee85db09be13c404c4e1b893a118256fcf8f15be386a7ddcbc10c692ca60348b289eeb09fc14e4f7189023d827b3c1731d5e3d8e0cc803514253d8601881489eb313342b54ead9d5a19d633a829c9eab0a144624f53807a1c027a5c6350cbe07b210dc0df0822086c7b081109e8f197c3204f319d7e07ba5abc26b16ae11ca793c19d0332)))) (q (q (q (ReplayFast.packedGroup 6 0x2d34593816105b628b205ac12f01ba411c24082db0169037604d8b0f02ca02e450a409b82c605b405c8a1080b700045cf805b1b9a2c8202dc001173e386c5d881631689000e2e785c92065000602d80010136000c55c8ddb03fa2da204dc48116d2014e1fa8ab8800705f4029805b00020efc5d88469176a03745dc84c30a62000c531831915a6157a001c00100b62ed41df8bb101ba2ee429884c300a60f8c5dd8469091e0a9c0978035168a15940b68163144a2c843698bbd0ade0fcc36c86d70d021a0c001871f058e14dc7648ab9072e2b6c04d8a8e81bb000402d8bb500a60efc5d88469091e2d140b681630a8e289459086d3094a2ef468980dd15b50f8e5a2816d144a18445b443bf8002016c5b4800100b6329c55c40018b9e172c00083bf09361baa1dfc053077e0c4c18a860d179a0fdc53543bf80b60cbc15f85c9077e0d743068bcd169a15344e982fb16e218441f1460d80b60cbc1df835d00020afc12882410b9611b43778073033a0bec0188ddc88db173c12882490b96148c29484a5037d0efe00080530a5e11b430683f714d60efc52086ef8876144c3778b0f02da02a450846ef82ca058c0548a148a27294c0b18a4e877f11a424783bf0e3511b602d856b00a614bc240846d16e20bc61fa8abe80af2a4c541816314fd0006029800100ae14bc1788bd907ee29cc25f8bd108db123c234876e85e30004029846d06260bc451a8025056e19f436c851316f2329c563451397a2123c7be42f180a60c4c26680570002016c19785650a5e173c12885cd048204bc23d8d9b101a0cfc1788a9a80af000402d8053065e173c2e6812f06ba2f64189805717a211ec5aa854d0ffe427a02bc0530002016c197835d17b20c4c15f84af0a8a270c19f82fb153600c402b8445028e094412082f18152067202bc4af00b60afc19782fb07d60fc45aa8163165e344c36983c115c62f841d189c88003016c029832f067a1bbc000857d06ba2f3429d89c300b60cbc02982bf0dde0cf4000857d06ba0bec18a8a6f05e2111412882490a26015c77180a903890bc6029805b065e0d741788b7486bb173c2e48fd28003016c19780530dde14bc425805307ee1204000831514ae0bc61fa82f08003014c19e83f700b60cbc2e785c9090214040be800108d2230c15b867d06b900060008a6a918712041fb8029148a0fd452b435d867a1a7c1ae484b80b60cbc02985610ddf0cf42e785cd025e11ec37784610fe60c4c25f85cf0b9213e440a854116a11bbe23d833d0b9e172424f84b309f215f4289c25104920704289457d862614d44e1451396562d442a081a9128d014e02d832f0b9e17240298b8f08f615f40298b8f00b62e242e785cb0a2614bc29a8b3b172d144e02d8b8911ee2e5c19e88f7172e125402d851300a62e3c23d8b89065e173c2e6812f101a212c18b86ef14b61a241628047118523de28984cd00a62e3c23d85cf04a21734120812f093611840068147033a10ec58b8b3d02c2230e0548a1c9097014c5c7847b025e2cf442584890936127c5cb8b1709863d3a425c5cf0b9a118425f8814901b270c3f984b508c1144e0298b8f08f6016c5c4812f150e0cfc40686870a262cf2406c04d0b9e172c1628ec909122e5c375c4bf0a45144e19f85cf0b9a17242e586a10dd60d842898b970936118440c85f31039014e02d8b89091e014c543871b0d121b7459e816d0aa62d8450e8611173212c2029c80d091e016c5c48b3d02da058c2a98b61143a2c5c02986111dca2e645cd84b10dae1a0c1608537072e1b0c56b480d80b62e2419e833f172e2a1c21d871d962e058c59e471b809a0cfc38d457d8afa2e4a306c05b0ad515f625f84f88abf00a477b4511816629ba178c313062a2b0c1fb8a44840712fc53c405b80b60f0c10182bf01720bf205aca3102da2d4202dc203016a016c17885790b850bc617880b504062862283cec50859016e05a8b6d016a2dec05a805b0b522dfa05ac05b016a2b2c096c1fd019d02d62d88203057e2aec1fa81fd1bb6120405a82fc80b70dd402d40dd877e14da02dc05b040603745df8bd1169a080c2e785cb025a3c64593412d840604b21f1c5d317a504b60b082f11459037602d80dd178a0bc451a816d16a903762e785cb0a46129406e816302ca28541788b4881bb2c8c1788a1102da2c3a02dc0dd0a720afc101805b088a04b42c885c90b960f8c2de83f50bc627fc1e989fb0c0226f4111907115910fd601c8c9a87c70afc10183f5025b164417e85bb0c22170206ec20300b611145df85cf0b9203745e9812d11862f32096c5e30a6604b206ec5b716e1016e10180dd00b60f8c1fac5b70a0d0f8e09785cd0b9e1184006814904060f8c1fa850785e228621fac5cb03fa0fd429e8aa687eb178c42843e3801a05242c88abf03fa16f202dc48100b614cc10185391799016e101848108c6125c02d8bcd09621b5c3418ec901622a5a02dc48508c60374101805b17a6178c096c5c90b96174c4ff405b8986125c15385cb09621b5c34186e90a6e3b24096860d0ade2b9454e805b07c6164c28882f1034228e4771816516610f8e47b82f1147104b62f1884a81bb125c2c88203057e0a9c1f583f1177e2e2c1db846901ba12042428bc3178e14c4261856f09621b6436b86810d0604b429b8b231a262b7206ec4690b9e) (ReplayFast.packedGroup 6 0x353a254c49110920abc156812306e61d3417c8069008a209c06f8b468923124425488570bfe049c3f644a98be217e409387e68923212442885f5024e1f82245c06705b500fe15782ad007e0bf2242c7cd0bfe1ffa236c419076d11a61fe8ee687e303ec1f8446582d2056c70b40b5816a38c21dcc419077110d62f987e688630a3c78d43f3883210e21f8c41d07f10fae19787e10bf62142197c603065d0f8e06b80db0e810efe22c8453089611741ae8835169620fa1aec35d0bee17cc424435d90a217f442b432f8bee1fb2194c7e10faa17dc3f68045883e011218cc815103a17e43e842db85620acc16d42f185620ab4081810104ce01cc366878085cb0fec7d942db886a10c41fc42d984da4232022c2af0566011216bc6350d560e3a129c2530fe60d6440a425386a60d5c3ff4249886606ae2e5841b1d4d06a660e8e1c82fb106c501402d805a0b6205ace45074635fa02bcc8d087e05fc71c4053888a113c27e403182d2387a000c03100ae2da401880570002121c029405b8b460eda02bc0010df209441208cbf06520b5a018c001090e016c2e782ad0b9a3c7c0188b7907ea2b1a018c00100620b5402b833d0682424202bc3eb0002121c01882d505d60fc4847805b09520edc37c8057095e32fc2e782ad0b9a3c7c362909313b602d45d68be107322f1205ac0570002121c0188cbf00b6173c15685cd1e3e424c1868a5d03423b4a02dc001090e016c59c83f5154d016e0008057090e058c02d83f51545016e0b18b1280af00c4000848705da0bc4018800105da2dc2018c0010062015c02d90990002423c5d2849f1682058458e405b80ae00c416d812f0002121c82384af0632015e0008031090e04bc5108e1b016900c602b83510b9e000415685cd090e00c478f908f0952127c2e5856900b605b45e88bd50a8206aa02dc3510ad2172c5a68b5516ba424c0d5405786a2173c00082ad0b9a121c0188f1f211e12a424f8a2d146a28f4849833d0ad2172c0be40318002423c24381a9006228541728541145a126c51a40318352015c2a9854100b60004018908e80af06a4000908f1ea6092402b8b4c8493126c29f8b548353094c0d48b4d1672329c55341a98002423c1298249035100c624d8030849305845938b13194e2a8a0d4c251049228545088a2d0936070451a833d035212d44a3431980ae3d4a129c4af00023d4c02b9094816b28545169047016906ae19e817d8bc627a204dc33f067a2a6a02dcb5502c22cba02bc06904a2094c1248a1902da40ea001c3510ad500060008dcd0006000470d83bf212d00c60b08b268003000c034805b06a20bec00084c28007016c1a8832f0002173c12885cd048204bc001847b1c362e145108d9b0062015c5d4819d0626026c5d6880d0152037204dc5cf0b9a126c23084bf0ffd015e02d8351065e12fc1ae40318002000c70d8b4100b60d44197852f0a9a0d745d44003800200c45108001174a2d0418c800100b62e145d2800317522d0402b8a5f06a20cbc04d8bad0aca02a42be80dd86822a2a04dc00100b62e940018351087615ac236405788d215743378319175a10ec545400380022e14234805b06a20cbc1fb835d0006297c5a0852f02fa00a418a86a50cfe19f431086d903ba2a2c18c843b175a122c2584031825e00c402b809b146212048239094816b058c508409b816a026c28880b501ba026c2e78bd9094611a402d85cb0d4a19f436c8db3096212446e68b2a81370abc2e785cd025e120482384610946026a06ec2af0b9e17340978b93172e12042518460816b04bc05a8b930902411c38e40b58916016c29d846909621b6433e86a5025e14441fb8481208e144a02bc031055e016c1a8832f0b9e09442e68249025e2f345c78a2d07ee1204535904708c22d3418a8b2709462f440e081a905be0b245df83c7127100c60188057016a2e3c0568a9301662d343378a6a816b02d46e6871c816b373415785cf0b9a04bc04d84a308c2121405a8b3105be0e3459140b582c60f8a04dcb2f02c62d5202bca2d1b9a4252018c031142a016c0188a1d062614d428284cd06a20cbc128824901ba159449e8dcd038100c602d85350a0a13341a8832f01361194018856507e60c4c2ae82df00ae02a405a8a67090a0e3453a40578a0a094412481c5196a24f40d5805687e714d4282825104920fcc05481c5196a058c58b43f3899a0944120819d14b60c5c0c188f4806300c42428b3d07c72d6416f838d169100c6018805b0a6a14142668351065e09242e5812f208e051c59e85651d6e0c4c4ea893d0a1e270a05ac031028e05f4232805b016a296c18b83f30db6135a05ac031028e05f4245846500b60c4c26b86e10db23df204dc05b0a6a13345c78313169a2e3c282805b06a2159416f8bbf013612141c68bd28137016c1a8832f0a0a09240979047146e2c9c75b81a91279016e000805b016a133404d83e30a6202e451645319c3628a451043e3813600041f18ba50987130c6538ab2898700045b243e38136386c5a681611b9a2c9a04dc05b07c6130c05c8a151b9a026a261c001017228821f1c00105b637341dfc16d207103760d081a9196a284205ac001016a2ea424080dd144200c40a48b6503fa2aca18cc1631639037606e8ba505b705b45a040dd8902426a05ac12f1c3602d45e68481208e)) (q (ReplayFast.packedGroup 6 0x1bec20483e30be6151c3aa82030ecf415c2164547902200c417886fb08120f8c2fd845d04e22dac101872d0446151a101c3c304051cb621686c70d923a7c3198a1b1e221cb222ec045086a1f3410183c30ec61e9c8358b0300f21d9a229c7b702721dd21f1c6fb05e200c4408804507c62dac22983d10405114e229801f002a117407585a50fee165c06d8d0a87c70bc437d80310bf60fb40908b6b10220abc00f8015055a080c1e884bf01ca0f8c50c82fa9453088c2c4906694330ab40598c47062a340237dc2f110220fc440880450062202426686fb086a13b43c380451456207237dc811008a00c44048a191022011401888090df601e43c3812109da1d6c42b8a2588161882510c28520c11bee4088031008a003400d86fb01160484276875b10ae102c50ec60d08e51bee408855905e20abc1568c71191e0bec0b186fb18cd28661a9881c8f8716447f34781879641aa178c375102100c6408836f05e2204402282af055a0b6c21a84bf04060bec1e180690ad613bc018826b01f100c6006844b028e10fc3c081390062088c3e142f185e23c344084435886a215c30087ec886b17ec21a42f190220bc41a882db008a286442b85fb02421f9a50cc0450be6180409087ec85e320442ac8351008a10ac17885f30eb60abc156820307a20bec419806901b22d7c50242f1808a0d4416d88570eaa0a3410183d1105a23147a482f090232dbc40683d31021281e3b38a170f9923ee093880c89f7116422584fb09f923de203842c9187049c10d484b811a01cc05d483f8836172c00a8043107d21261339069020921160008198907f10cc753483984ce2b7a413c40908161d6a410c4d31455204601f821b0f622dba27dc3ff09f5203610d87b18f620a640e380450f620a64211845908a6007c00a80eb023e17b405085268fe70d5c3b147e18c66286a3d8c7b11f091cee3a683570e751ec6149879d0526011400f8015038e039c00680cb08a63bfc3d847bf84c6421a3d8c3e30f7a1f6c3df872d0f6e1ec478883c906ae18f23edc1e11f9e33f40ad8cfa808b0abc00f8015055a12fc1ba82fb008a108c14c9005015a047a022c425008a1bbe14d812881f303e408146dba09220b22aec2970ab91a6612e8329879610b434c8102808b0dd402241498532071a022c3290db6114c2258015001a1bbc1118eff029210fc02285b918322dac69646ef86521b6c225800d170209bc136814b087e12fc018c0311cb11b662d3856a86531b6439980fb0dde0ca461985ad0532108c15782ad0fb6047c05682fa8fb7007c00a90048db3080c08486d90faa0f0c3e884070db610b43638e9f1ea91f2631e8de28f7b101c205873a8ec710b434c8a1a8c7b18f4216471f8512417236dc71f06a2286c31a862f055e0ab436d471f8ec61c7c1a882ad09de32723b1c7bd0ece1db43b147bd84ce0d4415782ad0f7a10ac25f82f707a21eac3ea47bd84ce0a4c3b6842b038e1edc3d5c0db210d1db6136873785261d1a38fc3ed05261c7c39b876d0ede1eac3cec26d0e8d1dbe09c81e11f9d1cde3f9840702421cdc3b787ab0ee3183450d476f852609bc3a3c22305451c7e1f6829306a6048439d871f04de0a8c3a08a1b04461ec23a0c40b0c191c7e39d840b0ee2183450b43ed87da1f3238ecde3060602441a98e808ddf172c5b946eb84ee13b42ec466f84ee3a5a10dc21b0fb6097408186350c5e19ba370c36f05b70ffc16d439194363bec1c8466f8cde0abc15683750db712fc17d8b2905ed1b66157801f002a0acc20f85a101ca0f02366d04901b22f2a362c1cb036f05c404881b68d030d547c6466f84361f6c41c853184f6097408186330ce6076c14e449189220a7210dc45908a6112c00f8015001a1174298821b0f3a19bc41a80cb1dc607445ed466f8a62007c00680cb0a621ef40f0821b0f3a14c43de826308a6005433781ed1dc6053c68c8169097e348a337c5311d7e1ef2310ca050c1b4084318455d8a3a071210dc5310aba18344228811051e1ef4157801f002a071c41080eb0242036c206874703c2420468183990435183629887bd024240343a3457d81ae41822afc4ed145d157600f800d019514c6111826d003e003406685310a8f130c12182a28a6320fc50286311d3e14c229bc293038d14d606b8cfe8a632e040908de68a2730cc0944511882a0dec51d904889af0ffc60244c38b1209d410444a985620ab427b80871d851246755810287e312fc2b5432f89aa28aa194c03f0fb601143f083f10fce0ffc3e6835909220cbc194840506f610b43638e9f0d5e3d543998c330b22036c1d44491807e1f6c02283c506510fc602287e1007e17f43ed43ed86a61f42022c2af055a12fc1ba82f6807f00fc25f804485b70ac41568fa8808b005415882ad056601142e483fd07e23e2c03381ab07f2100c20c82db024e1ad403483ed10661d6c3f687c9091709fc82e43ed89160fb441385f90fa9122e3a685f90e650fb614680d917290b6e00a804507fa0b6c033c3ed00ce10e21f8c3fd0b920ac415983f085b7172416d4485890a0d1c19e8cc4890b385419f8cc8808b12442e580150916048c0938491083610e41fd84a9055e007c15682f9008a0154242881910061f9c3aa882d06aa076c06f8d7c890b2dac22c844b09f212a424284c30bfe1f42261c4cf06aa) (ReplayFast.packedGroup 6 0x2cda3e8c00b003a04d409780cd04091f3620d8fa48997102c20b841513c90f8626c83e11dda0f741f48ecb047a132a1f0c239048a3b2c1f084ca8f7b0d541a64459838a11640df47b7855e1b8424d82f68f6307146ff80a28f4f3eec502479f8b8a182a3c8d0490f0f18fc3bec6331d391cce39986308eeb05ec62f475d8b3e148482c40d381a617aa382cfab0e0a2312022c173037e3abc02281968eb709fc3aacbcb02211d361b984388e7709d42ed47339d3e378a396c0d916c51c163558640832737546e682f6832306440c982548e03106c29446f78bb60f741f285eb1d621172373c6f91aba0cca372c277091a093c76584e1055d034e2508ecb098a034a370c4c509460aba36dc3d3097e16ea32bc407115518f61bd8405074d17a62059029085900360068a708af700345784547801a2a7a299c00d1fc5145e0068fe48133003404c44fd801a291a051c00d014513ee0068a98895300345424461801a1b9222ec00d0ded11660068656889700347c44437801a145a21ac00d141510ce0068fb6885f00347d843ed801a3ef21f5c00d1f010c660068f248563003478f40d3801a034a157c00d08c100860068020855b107c2d085e684a71c1438d4185830a33cc19f8e7e830b0cf41a08ce8830700040c18aed14a606145a8424d800205a40b18ae8843705a40ad8b26841f000450681811461060e000820f03062c02107c18102fe29ba0c1c1831495080e0ad8167142106c60008b0f15da057450a41ab807a1be46588700831304e40c4409b801a01fc8164031879600c2022c00d0902195a01fc009041d00c61e389ac80371aac347401581420a5476d400d801a086c18c8015008a094c3e885fb1039005618c8375001a086c2038319008a0054370801b0bf6080c4048353003f41a474e401b86320054370800d0436101c12983ed08b90056006825304360c640228434801b0c64018845908960ac4156803f086610dc21781ab001a3a9c2e48015003602ac2b387a70662140200dc0310135005612987d109522072006c03f086610bc0d58437003e003406683190a5e0abc00a82ad00360fac0d8824d103a12a43708f5b14ee2ac45578ab50116156c52144a98bea20621f5c01f001a033412982af0fa212a4558833d156906ae01881aa863300c418c83eb007e10cc21781ab8eba06aa1f5c80d0633007c00683eb007e10cc21b842f019a094c15784a909f63a9c5588319156913ee12982af15722acc18cc33d063112a60188ac5158e3a9a1f5c25307d6086a22bc2951be5114e20d85e684a7049c10d87b1024e086c22985f704a60484413875b07961d9a229c2530242115c093821b0e9a102c47d885105670f2c31e8b1884a7115c15981270436094c254845288af00c41aec3750ed50ace1598375024e086c3d882b306d2048422c844b09fa049c10d82b306a20d743b483cb104e1cb2229c7b106b90efe14688c487433dbc2a3816902b6381a1b5c4bf0b810b9614985e885670b94159812704361df43d882b30f0e049c2fb821a85670acc1d082e506d50e8603983a1024e086c15782ad05ca205420390550c6218cc74f86c9077e02cc17c82fb102a049c10d8031024202ac39d8de30f3e0a3c0e285b920e50efe093821b079610b21d0c3a1056614bc1b58127043601cc29781210e76099c3a0810487430acc297836b00e6049c10d82af055a02cc09082f90f7a0f0c835436b85620ab419884fb06650ace225800d06d60acc0a3843e85670acc22c844b05ca13f41b58031001a006c04583a11d223a2c64885390ffe01e43be43a180620e8422c844b05ca13f47cd83dd1e160dac15682af05660bdc1e1812704360efc2a188510efa10240c28848877f00c474683bf0a661df21dfc1811c750e861728127077d0ace1728127077e049c10d836b05ca0e843d882ad055e0be46cd843f08b2112c27e803105663e6c3b48efd07ba169c1db8453078a3a14743857b1d110efe1df821a87430b94093821b07420efe3d883be8743116422584fd0b663bf21b5c1270436094c172c4bf006215a206ec2511089026e06e809b17720d1c54740dd80620abc5d680dd173d093601882af0dce115c1268bb685b7021c1984249887e40fc828403187422044124803104360dac17284ef05b60e0c1fd84cd004606ac3db803f0e661f9c3aa81030c623a7c1e786da8e670ab415883fb066201cc01f84730c623a7c39987ed0eb641241e788328e6700fc2fa8733051a23141e787d487c7059c0ad81691825092612483a18062230a124c2490062086c40883a10a3a1e443e881230e66378c31f8633140e3d6c3f38acd07c50e8612487b70e661fb43e68775051a105c2e38031043600fc28286310c763a7c38681110bca1f4418183db079a0e843ea47758062086c4088a071eb628143f342498062086c01f82490f6e1dd41e787f70b8e17d43aa8803105a144440c47f7901220cc3ad8857103a171428847a7807e10cc05587a68f6f00c4091821a8f4f00540218ea70482094400081968eeb00c410d803f085e10cc4088015001a006c2e48f5b1d4e022c0214249902200c410d841b06ee00fc1248247004617ac26685ad0ad51bee6cf8dad02c2300a2a3cdf502be38821f1c83f007d0bc61bd830f0cd900c61f186fb08120bc401888110bf61174090881105e2))) (q (q (ReplayFast.packedGroup 6 0x106400580190bea17fc0e3884d14062014045902b09aa01e463e41a381a208442c8817d04ba1fb42fa85ff034606bc42685790b6a3a7431d870b0baa13341b8856a842316640be87ef01a2068c0d782010b6a20220d1c419002600740a480e507760f7c0d18210901304c40978d5b1a4e057c68b47ef8b321fb60be841904ba004c00e827b0e920a740ed884702460ddc07287519f3210e23a4c77d0ce516660be80d10b4216ac0d7885304f616640be84190016007450187ed019a1cf20d7c419001600742fa81af140609ec40280cd18421cf43c14253867e094a39ec135025e3d920bec7510e7a106c091817d0fde17ac2c8827b0bfe1d2439688228fdf08e4068827b0016007409a812f019a08342bc85ff0e921c1441146d988361b6480a88088db3002c00e812f0db105f639e841b01a2002c00e812f101a08e413985eb02fa1b6606687ee82fb11541bb841b089a002c00e812f02fa10e48158f2b019a1b6410585af14c120361bb80d108361154226800b003a04d409787d1101210e479580cd041a16d453048098fa2002c00e8135025e16dc1734803841a16dc10247ef8b6216a410547518ea203423abc37b07211d46414873d0eae09cc1798751202e0974099812f1fa204123abc82904ba09ec09187ee8e7b115422f85a5003a004c0758131025e1cf441488530b2e036c6b58d7502b6360a39ec1230e7a17d441787570ffb036c20890608fdf1dfc3a881d50da11fb63bf8c2110011b7e20d86de8f8b102c78847c183960a72179c0fb05e51ee606b90868f470ffc7e44789839628223bdc51d03811dde0988133052a200a3b0c5b118651ca62f987e28e4f180c2fd884c8e4318042fd885285e7172c14c8eb0836317f43ee402f8362088c017823902390a860a780d71ad909362ac8dba843717c441a41b1805e0a440d8828f0e4e1c8410d8728836300bc147829303621f143c187a3043704c4097820f8392053c09c8d9c8363083c31990410361083e31f8b188407171c33587ec836300bc14982910f061d848068720830718c474f8b18805f0a8401785c90b9603440c1877f0f0617cc3bb4183805e04c4097821b099a060c05981b10406083c0b08ae8843700bc15080d105e6086c2d7824d0b92172c097878910a620ec3e085f70bc604e43bd88468f1300bc15080d105e6086c2d7824d0b961e243b787c48f13116c22a844d08be04bc2f985f10bc61ee441a81390ef72c042ac8b0485e700bc12082a2854300bc1208746849b04c40978b5d1616056c59a421b826204bc0658b4d15da057c58740cb826204bc126821b15f900be0058133002604d400c802f04e209540118043099a1774045402f81961e240998013026a0a8401740cb8f121fbc06582f30ef61dfc13680d10bfa1dda179c4bf026204bc1d040cb8f12032c098812f0742133405982ed05e612fc19987fd108e134c40047fd89aa13443fe47ef8266004c09a802f805e09523c4c789026204cc09a812f0fde0952065c02301963ac2401c0a1037d1dae6d381631bd1032e13682a1003a002c06581310ed604bc6884789854209b4005801d01961e223ffc6fb0fef30540ae8df48fcf04cc09a826f206a010412a47db89ee09dc81a47d59ab2178c6ab47b3835e1664429421188b611542f582110bcd1eb63f187dd0be21fa23c4c131025e1bec3b5cd2902b6346a3a6c3710ed51d0e2cb852a8e7b09fc14087568b3317e44234535878e1eaa108c2970a4d06be2fa85ff109903460918127003a002c06580d0824b168436d40d181a21e943948e9d0c623a7c78884150f5903460688fed0afe1d440988013003a039406b87da81a30f4c068812504c6040c3188e9f06e60ff421c84031e21049600e800b01960344091826307fa0494098812f0e7a0f1c68a8d2102ba03e20d6c3650871068e1b8843881cf166465e8dd681a3048c39481a30f66036400e801301ce002c06883c71a0d068e1fe812588321d3208ec7d50fa2068c09287a5023a3ac42e585c9035e1f1208ec1ad03461f4409287a5003a002c06582990f8a171c14a878904f609740988119023a3a7468d8cff193e18c41088fd6835f17d43e041ad8fa2068c00e800b0196004c07285350e5104963e881a3003a1f540988133002604d4092825505220a3c0728729035a1e22092c1af0b921f042e581250f8906be009801d01ca1ca406b8ad4835b035c0a78d6e834704cc3ea8135003a002c3e880cb155a09540988d1b04c6078400981a3035e06b40728cff01ae036c10a87570fce1cf20d6c2790262346c5558295053204743d18c9f035a069c11b8678835f06bc14882990fd106be009801d01ca33fc06b875705261cba0d1c01d00161f4406581330faa04d455682550262346c55581e1034606bc7ce87f6835f007400587d101962aac0988d1b02661f5409a8aad04aa068c13c826303c23fb42bc85db07fa286c3188e9f0e1a19943358b19035e0a4414a811d0f1a06b464f41af84f204c468d8013003a0394397874319fe0a3c2048215035e1c9a3fbc013003a1f8c14880e50a6a1d420d1c5fb03461fb63188a1a834717d414d827904c6078474f866b1632286c31a86330cbe19cc7f5829d0af2068c3f685db07fa04a414a87988fdb1d4414a87a08fcf16846a04125824a17cc3dc47d5826204bc5888aef02b6) (ReplayFast.packedGroup 6 0x14ae1fe84388a2f0a94155851385ae3a7222dc5f5085d10d617986b1074d10be09383f302461cc21f9c3f308b610bc1e9837308d210d21f9c42f07a60fcc27ec37308d1044e15382a9082a3bc408943f384fe0dcc22d842f07fa0f4c3c388c507e620c222dc3d3085e0dcc1fe84390832301422d44659ef2285a22dc417051a171c15582a90cda117c31880d9086f286c3da442f86e610dc22d85c505560aa42178a050c6219b420a880a885f104415582a9078e1e7c217444b842a15a221bc3d3083210e41ef845b0b8a0aac154844b086e118633686311409112e20c845b0b8a0f4c15282ab0a6e071c2d082790776035422f84150f9e3a7431a86ab0bfe0e4c225881288bf0aac15483db08bb191c088445b824e1f9474e86311d3e1b0440b4455882e1792217c6b1085d11362c8844b8af21b6a0d6c3fb035904962bc8124886f105420b881a886b049c3f5443385560a9c06f83a70d72191c7aa442f85560a9c06c83a687db11943b540a38146047a1f5c1731e4d0f9650d8b430a550bce15482ab0c150b9e2778ec0855f16bc2f540d3852609c41ff80d2807300e450942a18142070a005c00b10890a7e00586d881a7002c069421b8016203210ac00b0dc1084600587b68363002c372409b8016026a0d7c00b207905f60058532826b002c28b409980160262099c00b09f9028e00580a28263002c230412f8016117208ec00b089503be005843681a3002c21a40cb801610ca045c00b085d00f600583ec805f002c1f5402180160aba00ec00b004100060008146803300f4312400d82be3602005c019001620ec00682110536116c094877703790066005800d003a006405682110b31006637d800b003a1f740068131025e084400c876503ae1b8c41a85af0a25007600685c910821e0c14f808a803300340058131026604bc13b87db032e214c05b8248801704c40978215001a1dec017800b0449004e1e88db480170034005801d026a04bc2c4827505cd0036006802f04de40d42668023100a034410d8019023a12fc065801281a3049c006401980320034420808b81661bea00cc00d108204c409780190115019e6878d1902be34c200cc00d005e09bc81a84cd0046201425f87ed0435004e14f8782801b0064006801302fa04c409783a100ce1d940eb84bf0fb9019e06882730fa1004e098812f01de003615081b105e60a8400c8455089a004c22f813501a21c842e581af052e1f741f281d700ce00343b2472185420bcc3bb87e30fd20a1c39780d7082e4182179c2a102fa06c639081af03610a8600c82a1039e1e84300879885431e3400c81c90eca1f8c15087210fae1e94112863104e63a7c17987c50e5d0a86099812f03921d940988013003a03441398197029e048c059872f01ca035c6af816717e9006600c800b003a033210ac4bf0741068e7508f1081df0e8425f81b08033004c00e821500321c840778239200503be009801d05e6039200cc215026204cc009801d025e034407780e501d6107480283cf106a280c0be80190e7a09cc2da8197011702cc371401988b6113400580190a02022c42887650f9631d2077c0d1042a04c4009801d026a04bc1d082050416068c11c85b30b4e05f431488350542280c20e841901dd0a860058019011621446354215826204bc3d683a1054216ac10a42a18f5a04bc09886e3026604d440080d1041a08e40be80ad024606fc39782a10f19200609781310f5a1b8c39080ad10011eb669485b50b5e12fc09a812f03621eb4068841b202a083210ac1311a3234dc10a8cfc8b3320042cc484788323b5a420c133025e3d7401747cb8fc613543e5483b853620d62cc82110f592006009801d108e04a22ccc45b08aa113422f85990fae21042fc88348437200422d8455089a117c420821b107506c622d8455089a117c0d887d7152a20ea1ecc07907b2285a429c7dd0fae0d643e548518eca01e43e5484d88320f3c5014847a00a0caa0d8c8470c0206c2423c7e30c06211a390c7211d45200640088530bee211a400c5fd0be621323fbc3d314051f463e880d08fdb088c0684729852a2002390c7210e521fa237dc131025e1bec3f687f690933734822484584e2026241fcf431ed6179a419c569098a15aa2bdc13d0af520be0328f44905b121c1fa447788ee11d42eb462583fe1892004c009000e03aa36cc0fd07d608fa31ecf5306650f9636c80d083230f1431e400180020642033c3e500cd20a60e68ba6904f15648034115882e0452254c2450951090623d8f6081bb090406e482389c628fa40ec28314a920661138322902b0964756481180022932254c2510951203620f82710526034e0698f0a8f3305f43cc477b84ee1dea404c08715f5201609981350b960a4c12a48018b923f623d2c133025e11cc50d80731d521e923f7c29704a91ece05581968f5b1ecc3d647ed826204bc3f3c6fb02b6059c60647838fce00ba3bfc5791fd91dee2769034835f04c409981ae8abf09dc2af47279ed204122ccc7270fd217dc3ee42119f1603420d7c2970ef5068e09a812f04e608120bec17d079e068c0be8419001604bc00c80d10fa208e413981af04f61dfc0e388530bf2211c5018801011640ac03c8c7d1412060462d41af81a2068c3e88273047205f40e381af0bea1e0a0d7c0d103461f44139823902fa)) (q (ReplayFast.packedGroup 6 0x17f430089ae88bf286c4c24441921617dc48344378be618044d94435936217ec4fb44338bee27da217c8af0bee22ca1c9c39313ed0eb620a89d8872717f44fa436b81ae17a21a7c5f70be627ca18ec4cd07b108de31f8641046e19a47f042f3882a0bca18dc03d0ad50bce28680911bc63bbc3de42cf88120d4c1818de30122143c74042ab963e3c42154c08d0f79031606280eb80c203aa153c4a11e9a1da2152c36b097e15ac37f8569094204720c7c2bb0d69049625382ce822708541db40d1897615aa00dc12505560aa400d85c7081219b435381128037034400d8855031e1ab431d8a04831f006c06888550b8a118409284270e5d034606886350d560494089c3cb0e5d0346068801b024a0a941548a1b02261f1c3b48223180a162426683ff100e285c3c284ed049e1384427835906361a3c355872f07860f142df83211061044e22f81250812171c21740d18036063c09287eb0b8e102422f842e8037063c179801b0a6e071c1c98279052e0eb43c781130f9d006e09282f30bfa063c2198293054e1c8422f859d180a1da455483dd07fe03443fa824f06b21dcc03c801a854f063c17981250bfa0f2c09282a706b20d5c40b87f107fe0d3c60287ae854f10cc21a831d024a0a9c21685910d8e0b9434a85050dc21a5a219c435063a1f4c39884330e6a049221ac31d024a30cc2c881210fa60eb439a82a6875b1b6409242a7824a0aac153850720350c7618e8124872714dc0a4873085e7063c09282f3063b101420584070eca1cc429b873e85e70eb40c782f3086a0c7411885c5031e0e5c1c98720863b063c2f083ad05e610d42e286050e321ba40928697063a11043a985170e7a0d3c395431d863a20ac31f85170c6610da220c125088210cc7aa86b90856190c2cc861909261bea34bc12510161ce43b58432886b0aac15483db0c8e10d429b81c70e621f3c14b8758886b0aa415583db0c8e0c747aa81250e7a036c21a431d9e221cfa179c149186624dc098859f00ba12f416786b305e604843e942f3824a0bcc34b85ed0a0a30cc2c8831d08561bec3b546b3854a0a9c5c18ba3090e2c6c0af8af4859f3b5c167805f06550eb60c7812505560a9c15487df0a6e209420286b30b22036c1d686b10c66182c11581028d73049420282ab054e1e0a359c125031e1f7c29b8825080a0a9c1548c3305ca1d2c28284331eaa204c21586b88727071c14b82390292168428b8af70d660d3c50d83c30c6a1aac25f8fe707251ace09287af0e561e2c3d48353022516761a787b48a2f1724602876904ea16241ef83dd09ca136437b812f048615dc2f385190115117e1e58124869f286c31a86ab0e5d0c862d1859d0041063e09283cb0a2d0496359812508be1f640c788430b8e0a9415582a90bea17e441e8837069e1fe433686310d1a1a9c39187bb0ed22c0c266877900f20c82391c1251c961de4375857907250d3e092818f1086117c3ec85f9106e17d441e86b30b8e0aac15483ff09d6175c2bc866d069d118615582a908c11ace092818f0e46210a22fc125031e210c2e381210e8a105c14680d708bd0d3e3538392831f04943cc881f078e0494359883d031e1f6414982710e8e04943cc881f0f76286c80c880f0c620d3c3a2418f824a1e6440f818f0e8a10441e38432831f0494359883d04f61e843fc818f126e04c43cd824f0f121de20c7c125101e17b42828c33106e0d540c747a1824a1acc41e85ed18660ffc7df8c05025e1eec262879f9ff23fb20c7c1250f32207c4078591078e063a1d2c0531e990d3e20682ab054e0aa434a86af074e035419583a5011a1644524834e8f33168420f81250bd608e414982970fb21e6c3cc812518661d14359883d0bb60ffc3fc85d9024a1acc41e84cd07b21de43758837101e0d542cc4799824a1acc41e85791fda16243dd46bb8a2a0f82359c125101e1aec14c84230bd63bb42c885a10a0a1acc40f46bb824a1d1440781250d761f6413f85c505560aa420a860b08be18fc6f1879b052e04940e380df103d1aee2e2812505560aa429b881f0d761d14208860b0c7e3d5235dc1250a6e207c2f68c330a0a164440786b38b8a0aac15382a9081a1aec359861901aa2b641a746b38b8a0aac15382a90d650e4e15282ab07251e3621080cb023d1e0e06f8f551e0e0eb23bdc4bf0b8205f478647778b22420a3b5c3c910151d9614c81c710151d666f1878e8e7b0f1439f4735878a1f4a397c2a505560e3a391c413101d1c8641585370fc91bee15382a9080e0d22372c51905591b8615382a906ae0d22217c2a505560aa421746d986ae1f3a35ec6bd05a20b541698c308d7b1af461382e918511af617582ed1cf9116e0a7821c80370a9415582a90035063e15582a7055210341a4818f07490c7615582a708b5006e18e801b071d1ae677783488b330a24089443585560a9c21a453388320f3c21c44658ace160c077445b85e633da217c6bd071d0fce12e907482270244089412588b6049421783f3024617e43ac445b824a0dcc21783f3024616642348532824b048c22d83f30e960fcc21782a505563a7428b8635078e1aac39f81250725116e1f9845b02461ce222dc12308ca0fcc3ac845b0ea511961f982ab0552048c3a587591eb6171c20987230d72119439a46b989d63c322ccc42f0786145a299c5ff0ea5) (ReplayFast.packedGroup 6 0x180430189d3108a275a02dc73506a220d402d8429085617ec301808b0b0e271a045c8350bf61cd41a883d1036a12fc0458857108a25044bb8de304b23f1242bc73506a2211445041b58c0617ec44e893d13aa378c15686431d3e1414329867103691cd641a805b06a60d6439a85fb0c02279c4f58845897e0f4420f85a10bce16ec2e086e50a2a205e40282248e6b016c1ac835306a220d4214842b0bf6161c84088aa8b0f0f442d08587114e035c3ad43518e6a0d4441a85fb0c0205244eb473586a2108441a805b02920f4440b842b0bf6180c4a089d5097e022c74e80cf12ee18d41f9862f1a7603d40e580d50e6a23e240bc27d050225021a8c35100b60d4c41a83d98bf618040a489ea86a3052402d835906a620d41a885fb129627a41ec84bf102d20d602d8845106a24a444589971bc61904317842b10ab035c07a4835906a0d4c446842b2101211602d884502921f2c0a4885186a620f2422cf8510a221544d0840912520a2c42289970a1e0f4425f808b079625840678d531436098c31886350e1a197c2f285910b7615e407c816b03e1215602d8851108a0d4c21089ab1256171c14583d1097e0f2c0458963019e286c131863103c2421c69d866b01aa1cd40b888e2811716241bf87690b76168c045485386a60d644d3485180b6052441a885106a6213c4454851906a2234427c3cb2101211602d8843908626741a989a690870d5c1ac8996908314141ae41b584fa073c0a781b505391ef625f8fe68b0f12fc2dd85870f7920f64d585f31351016e02d8f848f7b160c3de4835880e102c44646cf942e286c468405b80b620d42fd86010d9e05244af46cf80b618042fd8835029227ac20383cb085a097413e86cf0cee20ee0e7829c906b016c0a485fb106a20dc4a5483580b617ec0a48835106e271a41ac05b029217ec41a883707b309f448181cb07b20fcc2668769130120de2038698906b180c2fd869907aa101c21389e90dd62c0c2bc839113010ede41a893280b7016c1db89a9029217cc4d543b780b60edc4998149106b17cc49a43b780b60edc0a487ca8e7317f44ce43b787960524203842d0d9218cc36386950e1a0c0c21083b70f6d016e02d8997080e1ce41e5842d0ec61b244b0863316064104470473980b626742fb81491341016e0a4805b1256101c39c83cb0f021d8c03c89191606230239cc9350bee24c202dc05b0292206c39c89ab11c620c6204882a8e73052421083cb0e7120961ba84bf1eb11ce61818407085a1b1c364870d0d2a18cc50b88ed076f0a2c2878fb50bca0d241bc8591057e0f441db405b82921ce4203805b104a20ae03c8780904b23a42fb88ec8e73269c2fb89aa80b70f2c0a48739080e10b43b186c70d9218cc02d87a5103f17dc4b4405b86fe30143d483df00b51ce6286850f1379016e34a8303080e10841a482bf07a2016a307c60f0e71206e27683f186ea0fc240bc4ed0ad5196e2e2857f03c2196a409c37f0b12139426c880f81160c84259880d87a216ea405c99d0bee2682403c915099e245a103c207100b0dfc2c5802081db098c0764801a002302a1b5c3cb06d51fe63f6843e8feb00cc15e44ad859212dc2d184ac869b101c1a647f18632065a3f6cc190fd91fbe6578cd302be33023f6cdfb02be38ea3f5c28307c91fa61ee8f3e8f1f2d9c65a82fe8a4f3d343c7852689f306743e784f887db0fb46da8dfd02be390a3f2cf6303391f8e3ed85c28fbf279c2f989e88fbb0f7c1ee805a8fb70bdc17f803320951f660b9826f1d723b023ebc4451ac51f4e2b488330a591ae643c85f310ed0ac6147826f1e5a10c435c8eb51d66369415846b9851e05cc6058f2d00221ae23e8c3210b811de61ef87791d260eda3e7c19d0902065a0f7c1e103dd1f2e4cf85f313411f1e4b685f312d51ef637286bb00411eee3dd86030bf618044ff47bb8f7617cc2fb89ba8f7726f42fe89be8f6f28144df47ad8b121eb426147b585ee1ec601982fe8f5f15a42b384b302391eb67848f128f531b843b447a5943625b2394c1730e511e862c785ba8f3703f45eb47598472065a040c759010200723ccc2ff05f211e415e478f82ee06723c5c5cb02e61fba223cc1f1c0a058470f41e9888a112422381e91e291e1630089d28f07114477f477987be32ca3b9c4f509c600823acc75900391dae2dd82010b811d9625b84bd0041028e14a80a28eb30c6474c475389da3aba3a5c14f042d06d611481b48e8f225c2f988948e8b1474550473d8e7a1cfe45e85fd117d1cf62f985f711751ce634282c68e6b1bac33785ab1f311cc6097851905c91cbe07785668e5703140df47238976223a390c83911c90fae13b84ed07d61baa1f0c51d07c23e941ee86fd0b3e166c37f808b1f1d1c66127812e8dff04bc82c448d849e06c424681330b3e416237dc5f913991ba62cd81328dc313cc27080208db31b6430185fb13e91b664d785f713651ae675a81e88d67378c4d144938502124a356c40b080e228a353c5f911651a5e140827f116518562fa890a8037006c30a400580360012221c01b0885183e00d860e86e30dc436f468f8bfe17d44fa4605882a18822cec57f1fbd037614a811e81130a5407d84ef04e605cc5198cb114f6037404480ef014a1ec22ccc3fb06ca1b7a283c2f7094e298225dc2f31345124e13e895288c3))))) (q (q (q (ReplayFast.packedGroup 6 0x27414f802f0ff6151a512c35913b5288e50a8de3106d067e1bd8103033e040250cca1b1109285650d8978940f286c4c349c784b6096446f49779456277a4bac35313bd252e12c81d502723c8c11981ec833f0e3c115819e90e31aa431983c906f604047da831186220e3a0c4c1d70311217e3b1891e906f286c44043eb86a6268a18fc6c920ae21c2108ca7b01dd016e18f805b1f5a08442fd825d07963a743188e9f0f8a228414a80a1171a0354843421180b63eb418f821110161f2c1f588e10796410431a862f138e20da429ca1b12c11ce639c899e906f3e14108c12100b60a3c18f8537042222843ce874f12ed084618f8211081310242fb884f11390846090805b0e8a0c7c10882d912ee286c3188e9f0f8a2282108c1210812016c16c831f0be620dc427821110bd20de16c84ed113e40344ba4657943621f218fc657140e0c7c02d8fad07b30d641a988530bf627a218fc05b140e195c1a9831f052a02845c680e101c60f644a5883701aa10ac506c267210d20de3a288e30bf6240a1ecc74507b220f2418c1490b0d195e18f805b052a02845c680e301c2281c32b84251f5a161c5068941106220dc30184d3142328ac4d54837937a20dc4f44a0d9db600bc13b8eb50089281e090831e8d971b2c4768601122d1b2e2fd85f311d5195e18f805b052a02845c680d502421d1432b86cb04b620ac21390868d97281c4154657852a02845c680e302421d143658a0d1206101c32b46cb88120f2c21686cb0c5e271a506c1731815282e26989ba940f101c20489aa828312945c680e101c605024e3c2950142271c5c6414184ee3ad40a049c781aa03d24a5c02f085125064a088ed0c0624524a0c5fb0bee23a247bc851085912d628d84b49187146c1ae408f86a6023a430c1c3016215a23e1c09d013e00723d6c25b122d0c7e18f8f848e8f1d1c2fd8601117d195e34c88ec863f016c14785370f3a0c7c46187ad117a0d6432b47ad881217dc1e588850ec60d4c453431f8f5a016c147879d0a6e0c7c3e183eb10c222243b7886a90c3016c1f5840910c2216c415835310fd2186204805b07d61dbc43083cb0b291f0e147879d0a6e22fc4438409050e22a41a98763078621043e147ad80b60c7c4a5840b051e1e7429b88f707d61eb247bc40b051e1e7429b87711329195e1e5865690e318cc42a47d5a01a25fa159c2b3085913b61388edd051e05cc37584ed0faa3c9a279c0a514a21334279802314b229ec017809f08b1215650d8a1710b51f562768a508e9f102c3b8431f80b617cc29b8a25063e21ac2e9c4d5145622aa18fc2d90a6e17cc5128889143618d432f86370d2209bc0b9874f045a22ac0f78fcf06060d4c2e981371fa20c7a3d6c60d0f53286c50b88de811f0d6445340778506053c6f840758f36007202dc05b0a6e01d402d8077128210241e58121210221c203bc07500b601dc047895d06b20f2c090875310f1023e2fb894b024221d203bc08f00ea01dc3b3c76712be17f44ae47678be617dc4ad407780ea016c03b895f0242289435c407780b601d403b85f302421ae458c863f0c66286c1ba83d1124a088c152475388161d9a307c4d513fd01d602d85370c1e01d402d875311f60a241b589d50f0b0d5c4e3460f80b614dc3ea860f00ea016c461885511ee0f040908784878330141ee83df04460dfc2c482710f521e742d182430b7a1eb424e83c091ef0f2c09086579112195c3b148c38796102c840485586a60d644f447d580b614dc3a9c08f0c1f183c03a805b0a6e275c51288fa8e7f413431f460f80ea016c29b860f0ea6048439f475380b6183c03a87528f03285c03c818a8ea70a2429b875313fe0bcc4f54753881615f2307c60f00b614dc03a80770a6e048445f82830e9e088c4558353140a18cc36488f707860dd4152474f824209bc29b888904ca07842e28a1b1f9e18c431b8635026e19ac348865f02de07bc0cb85d300e6288c455460f80b601d429b860f06ba141418c89ea8e3b210418c460f88160a242be459586a61d8a18cc40b0e390ace1a989ea84231dbc43e407580ea17dc02d821107960484159889d0c8218bc42a42b382422c6444e42118bc2023c02d81210be601d444f80d71e0219043178211085603d2108c0d705160f2c2f4407587a2016c03a82110242178429485f705660d4c21588a70632164458c814f01ae29f218cc319019e1f52159c5e10a522c3415983cb114e143c0a78e1885671024159437d87961d8a108c0750bc2023e1e8821080ef0dd446140758ea617cc14584090b8e0e5c4a5874f11520c0c1a9850f07961e04216807700ea1b1c38686950cda17941a6834906fa1654047860e9297102442747c38812286c31886350e1a197c2f281ef097e1f0a469ca1b11a523ee09088a0918712fc1f880af0fa5215e2748a6c908b09c42c4876916061e74111824317390c662c482230b7d050601786e1033a066c0bb83190282008225ac4b50ad120d650b886a8f63285c433478590d620e445e4211897e0dd41f8835d09ca3cf410882150f620af23a9c12100b51d0e30187848e6b17143ca4001890200021a6c353069907be13181ee8e63113c3984351850e0d422c3c7bb1e0910a613b875287d72c0c1f54211898a08421a8c0db0e8506d60e583f2811709f413f887480b71cd441a805b0bf6) (q (ReplayFast.packedGroup 6 0x3ac00182b3079217ec3158902803f016c0758003003e0ace2fd89750bf60acc48589df080e20aa159c5fb0dd61a64581857907aa109c1c88988833f206c001410584b609f43e0400381d6180402d8105145e30cc49b8591033e04c400183c9080a0acc21683531292240413d878885671b1c36486650c66285c15988cc800712e42748003003f0f24202801e8567036c22d419f926e254413e83e10f122422082c6010bf627dc2fd83c9080a180474e86330d920aca075c39300b603ac08283590ba610ba082c0eb0726041402d89af11d210141e4837c81d703ac1c9834f020a016c1d48359033e0a641e585950dee0b3a0cfc3cb1f5e067c36c43a981d60e4c1a7810500b626bc20283c907520a6437b896910861d8a1d4c3c9080a0ea44de40eb8726041402d8461080a0f240758a2d06fb285c31986c906f903ae1a78393020a10942c38c330b22016c23083c9080a1f541ac85fd085a1b1c3b180db0cca25ac075845b12651f561c9810500b611841e48a3913751ea631880db0eef1abc59246b19456276a1c9c121069d0df6421842c869f0d3c082842507260df4094442f91ca20844d1437d80b60df421786b106b2174c431882111451ac63d488ae885f1ac420587df1e2218fc3198285085e30141ee87770e591ac602d837d0faa102c48383cb142e18cc3648a2508590df614986b106fa1ea604785d286fb22bc1ac86f711021ab41be46b18f520a4c3ef86f70d611f7e06c83c914691f561ac875387961d4a3d4c3cb144a1d4a3a0cee911250e4e082834f07263e12230c46113611b3e28280768727016c1c983c9080a1db436787410c661b242168359147222ea3a0ca190bfa286c44346cf8792036451a86b1880a3c4431f8633085f0d641a98a1b12f90e4e14983f90f3a1f147a4839287f322bc2fe88b08727117c2fe8a0686f3036414685e8869f016c08283cb209e0d3c1ac8379072622f41d4c37b10e2036c2cb86b107510e4e02d810507960d3c02d835906f203641e5904f20fd0de61e5904f085e27d414680d70ea90d3e827819f209e10b43638e9f0f8a10ba197c7df0bee17f44f54235869e0e4a082c235020a0cbc0908c330b2217b428a893700b6145c38c83cb059e10141bc8353085a1b2431986ce86f324ac3d48962859f268c20382ce865f041411a85ed0a2a016c6198125024201ec532830b01aa24dc2c8842301f6172c21283e1065e10141e48379085a0d4c49589a911c6099c26a817103921e021bcc6c70d5e0ea41bc840107f101ee61985ed0a2a04bc25c832b016202b403d856a865f268c472832f13610f86619859b0bda146408e83f0861f09bc5c04235820a109411a876d025108d6082805b061e0f8411a874106a6174a3a0c3c90e8221fc3e4c0db0f7d1d061e484050e811ea606d87ea8e83036483f423587961ab411a83532102228a187c05b061e0f2420285d306a6420451c88a88ba70f242cac405033f10b436486a90c66067c363430f861e0f6e28e835c861f0c3c1a9830f06061ab411a83c307b61c74310895087b720dc31b8375097e0d741f886910a3213346f28a60861f277450a88a312f2250c2e2826b0c62035c0f0900885e30d4c3e442cf92ca16544d142358d5a217c511842c831b165c3964105859e016c1878121020a0f6c0c68769099a08d450888ec846b21c4358859701b61e5a0c6c3db00b60b3c18781211f5e0f2436786330d9210b431a86ab0c6e1934318837b05e20e3c2e3823504560c4c18a88ed12da04e40c643eb9456268a1edc05b059e0c3c09088e5142e18cc3648faf07d61094018842c820b3ebc3658a3d00f2099c1e481050c661b2447b430f859e3e1402d904f0ba60c3c42283db07921ea441a862b8c6a036c5e043dba09e213c459430f80b621143a087d5061d0c7e31580f4861f0f242e38855063e18d431d842d0d560dec18783da8fab0efc438863e8e831d04431876f11011d063a0874f11ad174e02d87d5209e21442e982d904461e7413c897710d622fc43c84d500f205c45ab8579147d25de1e480d91e2217a431f83530c66240e50b89028ba71ea443585d3117d1ea67aa863f0c661ea2428c9f7121613544bb47d58be6413c3ea8850947f099c8338137020218dc326818c90a3242445887418e82285a167c81b059d1ede2bf8faa859f28fc02d82cf024228f47d783c910a210b436486330f6d28fe02d82cf024228f47d783c911ee21c43644a3d886e26c251cc0db0f4d28de06d83e4859f206c16748ab8b2e036c59242cf9156016c21282cf0252016c8278a390fab0f2451b82d9147a1b1c21683530faa22a251ece9f0cca0efc1a8888694730f2445f8a3913d528de1e48a370d8e10b41a988a906ba0efc2828a3b8c8a1c546e74a379d3e1c341df88771152143c6e742cfa09e26c44fb88b11e2218fc3198a1b130e0b644a882cf13b922ae02d85f3209e22ac51b4a3981b20d4c51a48ab8be60f2451c842d06a618844554a39a09a1b2251bd04f0c4222ca51ac2850bd1216643a81d910b103ae14c85cb02e60294050832b01d606fa2f3c5830bce14640104a31826213a425c856b016e215a517c29b1f0928961a98a24945b23ac2fe88e894471b1c3648e9f0c66288a3a5c2830e951bde13985cb0b121da412784e10ded15762e58297014a05cc139855d1e76) (ReplayFast.packedGroup 6 0x160c57b82391f7e1aec0978b7700410d461338780863f051418f812106a2236443281e101ae0a141f287bf1e6216441e187bc86a30c7c09083510ede220c337898e86a3033c13885371fe63af4074845904ce0d4222cc13919f10c7e37788d911ce078413d8259143618c433281290e6a24442e3831f0cd624140b7845901420a540df8ea517191cd60a48c33120a164451b46ef8ede259c213c27b04b7096c213904086a3260c7fe87aa863f0d4406d83c7063d195e1ff84eb0f3d11961ff84eb06de3efc23285d688b32364464818984fa1d0a0a2c145031227ec4868459136a048433788b4831305144868459136a099c29b89ed02420f1c45a80d9210d051622c8189028a04844734145831204840a24203829e25120a2c14509ae195a0a2c189024211644b382030e6a266c04c89b9134a14240eb80cf201e34d47598144840711644b38261031224bc0b88839133607841418ebf03de15e4377820313711bbe1ff8c331f7e175c26f812e8caf116432b465186d20cca0c4c4590ca20624473886504e21bbc1118edd1222207446446ef9222403446c418982521bbc147879d0252062413888831fe6033c80746ef831221cc3778c0507fe20e444d46ef8ca2062445c88730a16073429480cf1a690626094818905b206243288c0507fe19bc4ac883913a106260948651031219be1be8b18831309c44c781e103120ffc7fa85da8313263c0c489d08ca3116432888e710ca0a4c33781c7120919be06b828508220f1c3aa46518cde0a4c3ce86508cdf1164337892f0dde02644cd46ef88b21cd2337c459112220a44d2465188b2194433788e710ca236447e826307fe3f042bc86ef01322322377cde303a22e1c31f82331fb519be328866f01321bba337c65107fe09840948fc10af2198609c81f10cc2186c82046518ca2219446c8ef30ee1194622c87490cae0a4c33782670ca2270420a8fc51e2119461ea8651083e0a1406b8fa307c919be337889a8e9325c41ea897a8313134c50b80790c6e19340c446578e6a266a22cc4590cae273c1ff8c0508b21d244fd890d13160a04217474988b2195c4e780990e91084e209850f0b8e1c3432782130cd51d2622c890d0e9225523c4c4cd129511663e087890f82116432b809911e511663e088c908b209f43e5c25d09211f060ec87a984ba09ec24847498e9204123bac275159d1bbe37788828a43105c7e3444f943e195479a43ad88220eb204cc2971f7e113c04c823b0a4204cc3ba80208a43160c781444f889e148437f46ef924220a44bd46578cae1ce448646578cae1e2412e86ef029214d44824797878e421a3c4c5f912211e1633883d72041195e0ec84d304b61e04117865688b3074c0e5890c83cb092c0f284588eef0c0c2f34743839e0fca39cc27b18411cd61ea89a48dd70bcc4d246998c76041a33ac3551ed9123614b848d07ba3e7c2f5851f0e3119be43283d51149194647e865113b1195e0ec8a088ca3405c50b462b80f2239a2f3c40d1f4d174e28e86fd0b3e2a222caca3b1ea913a625c84e90ad50d361a68de28a3309f441d44fb8cee1cd222fc6470e69114e1e985c0885f096c50d84278c6619cc83c43d987161cd218ec31d0ed10f562698079142e37b434042a78bda30cc07d858d09f60a9a123cfcb020907e60fc8f2681ff0a7c0038173048e0a7c07f8f16869b09ec74f867110750ace2d08452833f12e401040eb81ea000c02d80eb033e0b3c1e482b307b20a646198591069a0f2406d87bf12c21bdc47087971df24102167c9990c062722159c7430e71067e075807b81ea000c02d83d900f6145c6198591126e0acc09882cf0972139431886af033e03543cb8999127225bc47881cb102901ee02d83d901ea30cc0928591126e000c03d83d50c02097413d893f0813073c33a845a87ab000c075805b01ea0f64619812500f6164449b892907aa1944334845a80f7035403d43d99f0a03ae07a800300b60484075840507921db406d87bf20fe21f2075c899081603aa1eac5ed126e0f84282892900ee238207ac00301ea0f544ea83d90c0626821ecc3d5000603d402d89cd11f6036c1e489d5050a1e142f443d581ea000c1ea85fb10150f5609080f5000610221d4c28d03190e4e1df837d9e92410207ac0f50006016c2fd89cd07920d3612e87aa81eb0d3420280f500060df409087cb13422c0c470904101b6165c1c8c7770c610df61a680f5000604844d0896106a6214a1acc17900390d3607a800300b604844cc40f580060d3407a888b114221142f9889e81eb0d3407a83c9000603641ac884506f62684142859711dd0d661a680f500b6413c00187cb05b20d6431089d686b303641df85f30c8224fc334859708b50d3607a8003069a228432b887d06a718c43328350869b03d41e4805b209e4202167d04111a503d602d904f000603ae42788988007016c075800301ea0b3c6198591069a3a7420287a8869b016c075800301ea0b3c61985910bda141414c86030c0227cc13d834d0dee3084483434d88be261431883e50d2a0354195808d069a276a167ca2f01d503d614d86d9080a0a6c1ec8698803f14641ae4003803e000c07a80ea85671aec33786eb049e1c641ee85e681eb0a6c7c28131097213941e58e9d0c6a18bc07a80d5033f0cac058856a803f067c00f835300b6))) (q (q (ReplayFast.packedGroup 6 0x17f4301833b09ae071c3a0827906d60d5c4d443f387e6074c0e5886687e7224c0e6885c8757224c1ab888c869f037c2f4429b82a20eac436840b0bbe0a6c49285f3124e14dc48f80d914410a6e14d83ab0bbe0544436905b124617dc4938537123e08c448e429b8bbe0a6c1d58151069e246a118c37b01b20f2c2058357085a17a436386c904623a7c357860b07e6287a2efc3ab1232180c2fd86011246249c49285d988b203aa1d5c58d02a20eac2ef840b0f3a09e42be43ab8b1a05442ec85df01d60f043b6895f04da035c780863f0c661e741228e950755177e1e0822304da2e0435c45d987821db43b3458d82a23e122c4c5a10dca0ab425f8515100a16ea2b1c4ef07e10eae82088cc82fb24cc2fe893082a305440be83ab0ac6048448c45638b1204842b14589824224c426b85fd1265158e00189288757158c090817d02a2246449a80f509ae17cc499417d824205f21c8c00312e505f61d5817d02a216244b4858d0bfa25ac0a48acf12ca30cc12b83908b1305440be85890b1b000c4b045898abe0eae090817d02a225b440f812102fa054407a83ab02fa054407a896d051623440b887c715ee095c4b181030392084c318457592d217dc4b64573932617cc4c8452787421b545b3450f91ba17cc46f44f387a21f42276c3d10ef50eae39287c684eb04947bd85ee82fb05f40a88274874b0cf41d5427581d609d451883a4846708cc3a54275824209d421285631062118461983830723164420280db0722040a214c0b91da903461b380d0880f269c2fe89a887e70d0c0c8433b8f760ffc293417d82a20fcc21481210f7603d424886cb070605f428781030c620ca6327807682fb04843dd836f137e171419484bf020618c431d864f0e160cec21b83d102fa15e42ea84cd1e1905f62dd817d0d9e158219dc6af0bce0cec06d81908653101c1944429824220f2148c2910f3905460a8842909e603ac2af842902a213b2270c60320ed10a60758429053205442708603159e095c22c81c70aea2612270c42902a2180c300855f132110a607a825d04fa05442fd8601132a1c9408188df0c66072c33c415181d6054421485730eea180c27045738abe10a2293cc050f7510a626b85fb0c02257a1d2c08704e630cc2f684a10a4d0546214858d02a2163413ac51704ea16242ec85ed159e0e92200c4010ae516362b1829b084a09743018601106227cc2bac0db0792421a2b1c0eb0abf0dbc09884b909ce15aa214c3f3053610a43dd80eb092309cc277836f1d2a42142b58177096614b2214c29b0bf61b2c21481cb04fa1242285c3c520d113ce301892289db17ec49344e18c02256a26cc5fb0c022652261c601132110a612f87ac87e7135c07a43c1980a08de1ff80ea834b035c11b810d034e06947c9431f86de021c277863d10110ac613f86d085570a2476f42a986de140a153cf951ba6158a127cf4d088a3aea0b2c165195907e67e685ba828b04e443240c580da01ac00e4035828a1c9401a40bf817e3c8201ac14504ee172401a80c501f6093c0b9845701420a543948a7b008a06fc0528083005e129403086e1014607e41ee85de849f03140908145018a00d45818151006e1ea44dc89b5049e142c497424f93721da42708c050b1a16240ca89ad06fe0c8437083d10b7612743ee41958dde1adc6e7415196060a9a09ecd2f19fa03c45f640c5806a051413b85c9025203140b98c5d051e13ca062c145025200d4581876914520f04111879d027a32fc0ca80e91d7a090c26180cd002205446c28c531aee35bc06283151b1202e40f7c16117ed050612e8e9d1d56146209bc4a1004103164e781d1127500de01b81db039e255201bc92f03a226d201ac145006a00dc2768121091a04dc4b8898b110625ec062898e826f00dc01a814509da12340b9827703c2098c7a58fc3026e1ecc15840c589962c647e185090c860ac430c82a8806f051401a81211036033c01b80c50a5205040f7900d10e507be13181ef116a142c0e88d3483df0a1c0f085c701ae105c58c82ab046e178c69a414193f625644e888b905e62792062c537052603a475e8b3f19f6053c4399019129900de4b88921049e262a01ac145006e031409484290abe00d40b980fb01420a544008728818b051401b848d02e604a407d845701420a5439481bf094a0504062811f07ba06c201bc145103600dc4cd892f063e26e44b381e1136a142c79489ad0b8e098c08186350c76197c0f783d1019e14a44d28d5708260e2e1c48794863f26d40a284230dd6224201bc145006e206c490827b1316074c3e5424f87e6220a01bc145103609ec0a28627063e108c29484d9179e171c12c82770bf2273c4f081e108260c0c2878a1b0c6218d4127866b0cda197c067816f03de0e2c01b8d46863f0c7c439442384ee172414c842318661c6427081770aea02ac0ce431f863e22d226cc98f12b227ec13e831e87e70bcc4bd431f83a60fca0a2c145063e09d457b831f028a211426c831f028a239c3b4851712223a7431886af0dde204c48244d9863e051442284d9084e266a26cc66f00f2099c14381070c621abc3778145063e1da427284d90b121aec61089ac8ddf103c45546bb86fe203a337c145063e145c4e8807904ce041c3188e9f0cde048439c89b88cdf145c45c84cb1e2111661ff84eb0bae) (ReplayFast.packedGroup 6 0x36c2cb859506f206ec3204567880a222431089948a2b0f243e4400d801a0c7c075400d87b60dd41cb80ed0d5a048407480eb055214541e4800d0f8914560a983c90f92036c14d85e310b510b61e484050ec610b414d86c71d3e193c808807710b5003632086690d5a054c149800d063712fc293419f807a067a006c153050a037c35d831b0b72077c6b4821702b6003218dc5b70b723c0c18d419f8ace15ac28a819e81db03b407583ff15ee13ac12b85d70af2040c31a86ab1f55136626c87c681db1bac0758045063e1b2c076836f07920e5c1bd81030c6a1aac1c782b50dee03e403482a9097e0bec0ea8f510dc51bde37583c9008a1f243e346ef86de0aa481146eb9f0e1764377832f0dc21bac30080eb063e286c31986730abe21dc08288688dd7176437586ef885203aa375c397084a00c419787c90dc305443704125824a30ca0c8c33d03211b8643d8601110d1b3e001889c8d7735fc6b3815b02ce35c452e8bfc8d67167c5bb457592d617f44b4433b867615d2273c04520320e42143c287050624d21b5c36f09de0dac842437987920de2256c2830959034627380d085530c7c154463d810618f2290c40b0a410eb620583ac8d5b1114398465b85362482197c1eb065d06ce0f581b280070c34001426584ca196a33cc3dd0ef1086e46d88dd11ae17dc10d88de8cdf09c40058fbf0bba137c25b84f289ab1354505458d9b9a1b8a25dc4d113ad124646d835711a910a61b7851d0dfa166c24843f38d6624b20f2c51d1522079423a86fe874f0fcc42c43a59afa38e41cd8e2e86873664744839b1cf50bf66e68dd505f90a8640388f884eb0f14457423f86ae26aa0f2c51d0acd042e0858343074d027e14b86f6803b172c14b80a504e6021c00e823f0f1500761398173010e027431e819d0f9e027c00e41bb8c2e0e92022c1eb065e011416c8f848317099c0c59054813b05e404e830700fe01c204fc09f03c9028e20286ac81133a6c2914085842a0bea022c08503d60cbc02280ea810b03ac0f5832f04ea028414a808516660222042c0a104ea0dbc21484bb052a19e408f808501420a5413a842906de12ec3378679023e0f9c35d9025019a3c3c05182a10f061242051c4bb0a3606ec2c684b90b5e028a2c6c56b0ff200f42158abd0b620fb2042c3e907ba02142c6467980123c4c35d90248cdf12ec14a866f1816001c78786bb041512ee2c5858501de1242214c36f01420dfc25d8491010a146c05d803d085109d626b8121052a109419d88310bda2aa433c8133097a028419580091e2609d414a8ccd0d9e409235dc1470902034235bc4cf0d0119e62c581330bd912d665f867883cf3d445b340a383ce03ba044c36f014202ec04284bb01120a5425f86d50d6e028c18082ff0df20cb46e68565037e3dec125823d0d75028e25f85b1096a3c340f38abd065a0f9c05182fa8d6f028436a84bf06de02ec04284bb01120a5433781bf1ea20bec19683f08cdf092c11e8ac10d6e2e7437c866e8dab161425a40a3975e028a367c3690df20bec364c0b30dcd1aee787820c8977028414a8b8d01c603843c6809b09751ae68188aa48d6f3c245d9467980760832337c7e9023d084614a80fb02e628cc1398211002912d61b384b5007a0344397435986b2302a0bdc17b038919b66ca83a31ce91956125872a808b028414a80fb02e609cc00a808714f6011231ec17304e61fea2c6c0bb00660cc213ac06304e912ee0bc8e9888bf117c15543c1889211142d2432f836616340a8832f0535089e113874a865f0cbc1cb80db044603a40a78d6f1e860d72197c76d07821cf419780d905120f242f488c50c82185c31f863306ae03640c88a05067a16544ff443384ba14621a6c4bb0c061d020d9c1b308660d343ce852d01d5158e45885f311650d36219834d03660a6c0a884ed0ac6102c144857d121218661be87c48bc70724809456389da22c42f9876d116513b682d80ea886706cc1a684ed0ac2158c2b0876d0865158639280ea886717f421944ed82a20a6c0d9834d09da0f042b185fd0ac224222b1c26d13e617cc39b89f48ac320a42fe89dc89db13b4001889889db135c1fc434d83660d34276829b00b614dc29483cb0ac21744197873f1bc51586205822306fe135c1978de30c7e3a7c31986c7085a0d5c4ff908920820f442c889130b82208c3b24517839206da1a6c1b302a20d34276c05b044613b2248c5670ad212cc01e434d80b6135c29b873c836706cc001815105360d340d984910ac2145c30089ca8a2f145c2fd89cc8ac3223c4cc871d1345124602d81b3869a0a6c2f181b309ae124430089dd0f0e378a248c289134602446f186430ca6158c25688e48367178c1a6829b0ac2177c24881b28ac32c1c1448619107a12440488de30d96190c32984ad82e207247c841b38bf618041bf8b070512177c36589eb02e2072c0488de3036e190c28286530366053425f8367095a00f42b0461986fe1b94156803d0a2a034401045ef8caa01da2f1c34d02a22c1c2f1888f0c0222c22f1cb070e8e177e1e885888a5b091411c8e9486d714b424d856a869b0a6c0a8836b069a26bc30083c113e50d3602d84d70976177c300825d069a279a2efc33b09ae12ec20581c704f215f44dd44bb8e82180445d436b8c060dac230888f09ae12ec167436b80b6)) (q (ReplayFast.packedGroup 6 0x48400140138006003429b80eb00f6004c13881210132135c069800b0e4a1774201859f099a0b94282808f130a235c14d8881105225e2047c08f129e250c1e587f2811f023c4278862811f07240b882630272061c194864a80270034001853700f601140098a1b0c623a7c09087c507f101ee00180eb052614dc00684590d5a0dbc09084290f3a028c0cf831f0b36140c1728b3f0a0a01ec46b829b1102145c4bc407b80f61dbc463407b841e24243108862802726142fe89868007004c0a88003020a0114270400382a2180c001807b002600347d682ad029206cc282808f053622144be831912e61c940e541518026054408282f082a304140018013001a3eb40d9896912c6052443d83570ea5041603d808f002603ac392876f1281023e001807b038e08e4045c05b07fe1dfc2ed400380f6004c00686d90006022c301898503661da426b809f099a0b3c35889068117000c00680130db201ec4b281b30ed2135c04f84cd059e0fac4724003801a004c36c807b03d6022c3018003059e1c944838099048e253a045c00d00261b6403d89af01160264392892d1346239428681cd011e06dc447408b802600344d786d900f60b3c045892d091a268c1ea88e481171c84211872280f7004c00684250b0e01ec7d6808b036606ec3018574811710940098587001a01ec7d6808b0c0618040c4895a8117004c2128587001a01ec7d6817d10620d3450d86311d3e378c203407b88c2180c30089f280270544009846500f5004e045800d031a016c0828045063e1b2c26c86ef0552075409c842b002504160a8800d020a068c045804509b1068e0a8800d0346041623281048347022c0068a3d00b607ac18f876f0d95041602d810482a3022c00681b30346016c18f82310bf618040a8829b119e257c3d185791e6208b42174151811600340d981a300b60c7c11885fb138e06d40a8888913021ccc08141b5846200340d981a300b60c7c045865704fa06d436542318346016c04582310536195c1db4231801a06cc0d1805b063e08fc118887b0c322342118c08b050e00340d981a300b60c7c118423f81160a1c00681b30346016c18f81510463195c365826303c205c450d86310cd6171c2e289be834700340d9808b031a01ec57b831f0f46095c2bc81a30bf6124c4a98989036a242a0d1c9650cc223920c6c4370869022e1ed85d9011504160018998811700340d9818d05361b84045840b00b60c7c0d18601020a23720d1c40b0c4225aa0c6c00d0366063402d8149055a071c18f850504f208c43a7823e820b068c082423f8c0200340d9805b063e21a443b8105065219c2118c74f10de225442e817104c9063600681b300060634300895113960c7c1238908831b000c4cc8a1b0c623a7c1f9855f111d022e4b28601130d00360c6808b001a0e5c118828f0f3a048411f85f70a2a08dc4448271079203ac06c82a3019e03a41ff82e31a0d08fe045823102420a3c3ce818d001a14541c882370e4a0c72118c18d001a08c4301823f05e30cec075427587aa26aa11fc18d0462180c2fb81eb047e0daa118c00d031a01141188a1b0c6a197c31b864d0f7603ac392894107920ffc13a87570af21e242eb4275801a011413a423189c225a20c6c32f01160a5c3ce812105e214540c685fd110e08c44bf432f85e2180c28a808b001a0634022857485e3022c28a8297001a101417881210f3a25f41c88885079202644c8810b84d6171406c837b020641843188e9f0d5e179c0858a1e85e31454045800d008a06ec04c83908377130c4b4418d813203aa07bc88d07aa2172045c0f7065e022c00681bb05e20a6c0a8818c863b264c442839311b50636138818d0bee2224075828307fe402c382418d93262214145818c85e3022c0dd83c504e203ac1ff900b0ead06ee07b832f001a06ec11bc5730bfa17dc4ca41bb801a03dc3b3808b0e3e0646090873c81ef14540a8829b01160cbc00680f701d61c94005859f05ca14142168491032217bc3e24191910a0d5c43f40f78a2a0e5c0a880e9065e022c00683c901b605440c887c50c8218bc14d8293167e053c6b78d7101ee16e46b6816d1ae5064644385fd1109022e202832f0116180c2fb819112da0f2411f8762832306ec0458603001a064419782f10ac208da178c515053508de11b887b12c620a44684237879210143b1871f075506460dd808b001a0e5c047cc330b3e17b4301832f084a03ac7a683ff0062033c2eb85a90b4e35542a18d5281170cbc0dd800d05e217ec04580eb12ba1384392827d036a2502045c191046e1c94045808e846f139c367419182a230cc2f6859f032215e47a682370bad0bc6197800d04eb14544b441cb8d8a236a0c8c3c50ead023e43a90190535022e045808f09ae09d40c8901912f906466f1863f0c8218cc30b8a1b11b6037c0e581b7078a06442f4427584ba022c1d390751109023e0458405072e023c80c827512fa23fc18e89c284eb10146f186410c2e0f14178834f11ea037c0e58191036d023e13a889d011e41a43d8436b880a142c3d242af8512113a0ddc00d065e0f240dd82af0c061f244c842af87921f242ba41bb879217f430087c912d103b6137836f1d2a021c277875f02ee2b9c2b582a3055e0daa006c04501da13b40768121001a0f2420285150ace17cc443897f0f8a) (ReplayFast.packedGroup 6 0x122c21581b2871310bc4ea822d0a560e22217c42d113a10bc7d6893d1d3a18c474f8de3138510be116812313920f1c06d889d08221d6a216c123045910ae7c583898bea274a0d2c035071100360d2800c83a70ff439d41cd839a0a1c0e983a68853076c191442586560a640b98ccc8847048401a840b8a5e161a0e6c1cd03b208c2203c3d306ca14aa1ebc271080e219a138c90704e21e44474427187ae06cc136822304e209e4151427184e20f5c0d98f8b12261ff44834407824609c21ebc3d72032241a1ebca1b0c62098c06b8e9f1e0224547d688cb03c23c441eb9008880b0a3482e400d81ae00343c2908a87ff111468640899dd60222150c2a107fe134c25d43ff8c1e27521fcc41520410fce0f0857f1cc107b60f081ec87db097413d86d1041d0fae19f835a87bb11e423f856a847709cc12a85470af6020c11d43db86ae17fc1a742e59b520584604423b84762d4a101c449033d06de04384ef06de0cca0d9c2e50366048c44241b3836625a474e86311d3e06dc78840038006080a01bc003006d05160018144806b000c01a43cb800618aa129c00304a50f260018792878b000c75e43bd80063ff21dbc00316f90eae0018af28753000c387435f80060d7a1d3c00311910e4e00188728723000c4ab435b80060d6a1c4c00313f10d8e001836286c3000c1b04387800618221bcc0030c0d0dae00188ac86cf000c4d64357800627b21a7c00313dd0d3600189f08677000c44d432f8006220a194c00311210c9e00188b48647000c4db431f8006266a18ec00313690c6600188d885e3000c4c142e78006259a172c00313150b8e001898c85b7000c4c742cf8006243a156c00310c90a6e00188fc850f000c473427180062432132c00313c5098600189e0848f000c4d2423f800624ea11bc003129908d600189448463000c497422d8006273a114c0031149086e001897a841f000c45b41f1800626e20f7c0031171072e00189fc8377000c4ac41b9800624420dbc41512f906ce0018127131506c61e380f8822705cc7ea8eae8117000c4db81b1079a0dcc20c8f83000626dc0d883cd022626ec1b9899f011626a41aa83031a962adc0918895082a06cc79c8f110c7e182c1c483871aa2412c6a241b3800626dc091889506e6035c682408b9352000c4db899f0246225406781b1079a106408989bb0116105417989330c7a3c4c06183bb0b2216841428f11137e19142848b908363000c4db83d3000626dc0d98003136e26c40d8841b02260dcc21c800313620f1c06c89bb136e0fec4cf8f771b2a0d544d441b1937e06ec1d488948117267c4dd88eb0706022c03c86810d321a4a089c003136e044c0d9418381de12a40e241138006060c4df8113136e0dcc0d88533136106c6001828d036d060e0018113136e0dcc36f4113800626a44db83fb133e06ec44a8113136206c44df87cd12660a240dc4113800626a40dd8895136e060c4df87cd1266378c31f86330225060e0dd88950306044e00184bf136e0f341ee83df06e6040450d810300e625ac1c1837f10ae1ebc1f888330642044a0ddc003024626da0dcc003036f26dc396844d0e0906d623a8d648363000c4db81b10367048c44a41b186f6103c2e3828d0f2a191c46241a3912a17c44494189936217c44d741878b9a173c010417d84ba0ac20a8cd6f03de35da097c123025e12f407a84bf024e05440be887710ea17fc437417d82fa24cc4a4827b01ae105482f8e9c82fb05f431084150bfe251a0bec605125505462cc84bd097e12dc07a8153025e0dcc1e98ee7024e12bc0a8818702fa10546f182f31d3e19c431081888323097c0e78f74831310cc4dd417d82fa05044d4417d831205f44d34189899e09ac14481030c623a7c46285ff134616841568679029e35946924187830e270c4cb85ff1389061e6f1863f0c66061c6f18e9f0ce21904334899d01ae1d2c0e78818830f07445c38229020505460c3818902a2063644585ff1139062644685ff114d061e45d889503a21ea20a8c151112605f612f85191d5628120a8c1d1099e0d542868557209a1bc2097c3d309f904160a78e0081eb02c406940eb87fa06c2069c2970c5102c63748fa081470fec16d409980062eaa047c5590fc9022e4dd88eb09a6267a03dc5ff0bea22f202dc4d1099e238202bc08705cd0116043817304de067427181970f9e0074149812f0bd61f647a983dd07d2001c19880b11815004e01e83670669003612c8322801702b404a4003811e01ec00980030116016c00580450cde08da005c00300f6016c045808f0026003411182370ba21724138800b0e4a0ffc7e18ff30bba168c2ed82e30b6a028c58684a509560a3c09083bd1dc209540dc8327017202cc10d80990796061402b4099930217dc4be408b8132000c138808b00f5028e03d805b07da10ac1b487f88133286c3188e9f011e004c00187c50321023e001807b00b6416c0098045011e0c7c287812106fa02642f987c5110d02663e28888811f000c022807b00b60c7c82d8013143618c474f876f02421f1443585f310d101ee0098003001a01ec11a8271008a023c07a83ff0bb6286c2bc86350cbe1c942208261027207c2047c9850bee262203dc013000601ec82d80f480f700340098045011e286c3188e9f00f6413c7888562811f26242f9898680f7)))) (q (q (q (ReplayFast.packedGroup 6 0xa540508655000208f4666400181420a54666825101f60a5412a8179023600c40c5821101420024083805508020fc4000820c820f0dd408380bb0dce1b541064107897e0dd446183f1065a0fdc4018a60801b078413f82590019039676680ce81bf2824117835081a71ddc31840cb87be3dca063c4190ea102c62e8852f01e61d3401a80b107a612fc06384e509d6032c2c182150fb5032e05883d3019602b425f846907fa176c2dd8239047a128436981bf0fa5032e06384bf01620f4c22482ff06023dec0038c10818f12fc2b580b186ee00d2052cf7f006901866548d871b1a0ea46c4401580c2005477f4055861613240bd401580aa00546ea8ec680ab00546ea86d31a2601544248419084202941118128814b00d422284510f41015603080c701ca0054689844514ba37346ea87b50326032c04e82bc802b3d446ea82ff1baa018402a8b2d14ba03a40ab80fd018e005409182f7006200d40c584570aca0944057811b043d027e29780f280fb1aa43198103078e0dec11583110c1501c602f8f7a803b02c403e81270c7a172c14b80a50f86027c00e82730aba3b6c089807300e2022c13d89e704ba076c3934071816201f4093863d0b960a5c05287c302e606fc04f801d04e61574038815d00c20cac76d811300e6034c23986310bfe3a7c4468f551f5a268a069c8a708e618c474f8fad1eaa276a058c01d0b960a5c04f82730aba18f405287c31db6044c03980b101a6105450e40d38162027c03e81270116105414b863d0b9602943e1801d04e6157476d811300e6183481b40b180fa049c31e85cb052e02943e18173037e027c00e82730aba01c40ae806106563b6c0898073029a037c045889f1176034c2c880b1027e066426680410d021e2c34681df0cca086206fc07d024e18f42e58297014a1f0c0b981bf013e0074139855d00e20574030832b031a157403e8127003a09cc04f82970c7a172c05287c31db6044c0398173037e01c40ae80610656053406f889304d605cc13980d30b2202c409f819900821e2c0ef82190cce18cc08340df899e1a04349863b08e501f631e85cb052e02943e18173037e027c00e82730aba01c40ae806106563b6c0898073029a14140c582d9071201f406f85ff065101f60c5832303b63eb403e40df8316037c2ff831e81bf171420a818b099e0d5418180230d0232dc2ff878b0d1a3eb40ef86950cca0d9c142834901be0e7c110415d853e08ea0a0c3cb063d049612f8269050d0466131825d05cd03ce01a80dd824a0c8c079820f031603741a781190396050417181e110823ca20a0c25d108209ec6e787130e2e19a433b8b09053a0eac10881ae823309741a780db04f630cc49b859108120e4208bcaa9033d0376079820f024a0c8c0a480dd0232038c08b81411816109c0b982ce8283035413281cb0646097413d8391039e146433886650466084a06ec4210282028406e4141864605041c8412581e600d4090820e81e7062c0798125006a0b8c0f080d7050a09941318415172a3c4431f86410cba19a40f6815d042d049601a826d097e049439b81ca824b00d406b8285082e2c6432086450cd21c5409285910b2e0d3c1118336824b00d422d821d0bca0e440a6850510c103ce0c58035011603cc0d2827b006a05bc1a788c50c823a7c3348671024a073c0ea839115d60b3a092c0d704f600d4092829d044e0e420b7c0350e8a0e440b78264834b00d4045827b03962c6474f8671034a097414e41a5806a022c0d281af83aa0b3a0d2c0350116072c01a81cf072228cc1ae850501de16541bf834e82df073c0b740f3806a022c01a82e304b2078406b827b0efa18b4333867301e6085c0b08f74831706940c5832701ae0a140d7418b8242062a0d7c261082a41820c5c18b06ae00d43138831064d062e06d81a5063a097c3cb417187fa00d2092c745024905be1c88de31d3e19c412e8f74824b05f41a741058062083a02ec3150d4a3ccc1b14037806e08c414581f0806f0a0413e81ba806306bc0908125046200dc1438171085213440e680350a5e20e40c5831f00e6102c41885ed06ce0da4127803106660dec82082b505ad00de0908037085206bc2f881f0806f06bc01b81250a5e01742f6803507b501762148121006e0c7c2678125046214bc02e4037824206bc214852f024a021c11882470a1a06f48368a050c62193c01b81051ea60da464e410584e606740b782831f2d017601b805d020906f62978423024a138c0de41af8bfe10a2092c121006a14bc2c38429024200d429785ff106230cc2f6875d024a091c2cd851f02661d94212828707aa0c7c1b482b9035e141c0598b2d0dce1d841d0442581421092214c429024200d43d48322885300d40908428889310641e7852a888317e445f44378be2268221acd89183e03c472b443393ce17d44f4442f87a60bfa0b5c4f5085d05960b28be9198e057465c416582ca2f9c0af8be482cb05ac0b2442f85723cda216c33f1bc20faa1b6c43f20863fdc60740a386da028a208c4110c4110ae06d80d711310fb60ca81f087b72b446b24389848e17fc132430980f622ea0bac27b04620a24194407d87b617fc1f6407182ea01f4038830909f108b61168389024e26721c4c389085a227411683cf0f2227221c4c22d06e610bc4ea822d0712106420e89c9113a) (ReplayFast.packedGroup 6 0x2b40598caf18b20c540d781a51b620b8402341a5809a0cfc0d282c2835f02e421f855b00ba36c41708db683570e5c00541a181960ee2012c02501530dcc1ba804080a3068416240478a9e36da012c0471b620b7c012858c808f011c01282bf05f6002c0238025057e0bec1cb8daf087e36dc0288caf009a3d046e54051872e00946db848f015231643528f410cf601443418d9d058210ec19e8dba808f36b41758c0105a236c402380251b6e123c21f85b107a216dc6df81ab1b7a119c2a784b10dae1a0c16383a31ac21b0c37141ab887e32bc12980bb0a8a29a46dc4025804a0bd46004025804a0bbc21f41a59e3a0d6a012c3d30049068634386a106c1009602082dd1b620ba46d7852f004a06846dc84950499068629780251b7215646dd833d06c23c745134189831216f20cec269027215fc30e87b683130f0455240f5833a06242fc80f4833b27dc34789b2826f1be46d583f70cc5030e061879d0446090c57083f109ba12fc1ba85c30b8204dc2b440c384de1e74093809f0446090c13c830f05220b641f8835d01861334282811d0b7a164409a83c5140a18c474f870d033a1794780840f06d504762bc826b0baa1c2430d8a04818716cc2d684b304123c2408e80c31579067e1e981ac820b00d408280f2833b0d340f790110375064e20682ab0122064c157419987260ac411b41938c7e190c3058653068a12b2076c37b01da091a09bc571026d063e6428c8d073631520c6c2730339060e7198e0f02b637620bdce091c56056c6e840459dea0112076c41508bd015e02b80ec804b00941e4400b8172002a0bcc559036905be0e9803482bb048c01841459f1600d20a1c2970ba5001e003818e81eb1a3c4f9401d940a27ca007c8af001a003c4d7400d801a16840978337003a14dc112400d9f5a003404f8040801b003407a825f0082052400e832f104a0fca006c0f504be0074006865b046a10540f08f110afe3f72006c0f50b8a00740068de31d3e19c40c8400d801a086a07ac0f50a6e007417381c70472091438340f5803a14dc1128041003a1b940a9831a803b177c00e407780ce0a743388e9f0c9e03d41568077072503d607a86c1046903d66f180770535019e0ea81cf074d007602085a1079e0074097876a803b0f3c20f81ad0b4214dc1e78fad0b12071c122814905663e2c033812f0b7617042c580f51aca18e400e901c80cf071c11c82431f5a107c0a1820d040a16d441f806682870f3c2d080f5025e170207ac1ff025e16ea00ec589038e09e47d68f8b003a1f2c0ed8142803b14dc07a83cf003a00d4135832281eb042429b81290212168429b812f0b763e2c04583730b32031c06a8f3920960c040348b46803b0f0c3dc400f831605740d080f5097a003c0d9801d0289003e06b8285001d057612e8e9d0c6218cc74f86731e22105428c8946828b0a140a2825b119505161428fad04b609c20a1c14312b6188420a89468287073c14287ca808301040c540b5816a0e6c1cc8d82827f35ec05a839d1c6d034e191831f048e0d9c2e280d308e5047e1d883b3043d01962558065108d038e21f8c1f02ce387a05bc0e306e600d2017c02f0fe1018e03180b6823733fc08ccd3b01e22fba089c17104ee176a083c127006903ee6a58d0501e22fc2071c0351f16038c093822481c700d439280eb096e038c253845281c70f4c3f1406381c6018c70f40e38aa614f472d40e181c215442a78e1e81c339642aa8e20816f396429f8e5e81430924312844681331534189822c80c714ec71140459ea23d5c0df4041808200c40944041806a010402282e3013200c4107853720320d3a022c76d0131010604c876d00620104197853701b9010629785370526172c018803501421d741e280e900c6373477f8b2d1502004400380e104de05cc0228edb0fb202dc0208f6703323d4c17d4041808207a46b240e180623ffc06e8145055a075c6b040638a5e14dc01880a101d20f1401a806301ba051415681d71ac2376c67e4063886201140558062814314dc1498031078a03a459f80a1072603761d68620814307448094099806a00c404c81cb03de0a1406b84cb20c1026601880350be202641078391201a0a3c3ce82e2813300c401a85f1103a083a031c173051e09bc76081130fae2a22004c1ab0335000600080a1052a2e3407080e3024600c40c5837507a212fc004802d06b1003e3df8fed1fd20f92004c375017601b41ac4001824600c40c58375052a0284000811f065604840918031031600d40048211001e09ec12d8098801f0f9c00783670a0a0fb2004c123024200d4004808b06ce0b9c0318a1a80130284091812100020cac08c8009017601a406e85f503620d3206ec069006a06c41a74009814200041958121024600c400480dc80c7018c31a40dd806a01cc06e808b06ce07c4173835308e5037601a80dd00e611cc2fa8635069a0b6c031c6ab0f6d002605982950142000408f83e70656048c018818b0422062c007800901e5003e0e28569049608f425984b90306161455e85af0d71002603980350a360fc4266882716ae15e40048abd01de00f41ee800f1ef60bea004c82715fe0ebc19682fb1ea22d9c2d883008003048c018818b097e00247898121024600d40508295199a00040b98225028634a468881691a7901560318f7a8003)) (q (ReplayFast.packedGroup 6 0x97408180790c6221a41fc8900836301e45a380d7044d02be05883f106ba02bc1d78f2f0b4a11f40ba400b8372017c03981c507d2048c03480b1011e1be40058105080608a40bf8383036208141154229820a100c114822f0116036c5a3422f84ba06c2114c22b04ba09ec14e82290ce2277c1fc88b28457022c310888e8453097413d829d0ce217d474f8f111161017e03984bf013e0dd417f80bb06ba08a402f81b91ef508a604f84bf06ea0bfc18080b107e20d741ee83af0429089e43585f510b9088e0cd8cb1142505de0bb818c8327027c0c942219d0639dc1cd8d968227036c06b88ae814b044c7af80a48427087c07a42118bea2282107c20f0a9e1524108420f8426083a10fc0d900ad08766a685511a59086e4ff807d11750866090811d01d9085e05b808a842702a42a1854b1c7508462aa8e46841f02a471e85511d1508364a781db1259081e09081a2840b1854484420381ba2b9c07641f19baa16bc0634165a03e07c40b241ff9262075446541f9850217d4610891283ef07dc2ff85f913d507de04585f1135507be06e833107d203b20f2c1310459074e36e84b0826304c42ff8436824b0d8c799802a8007049400141b7836e000a0e3c1d30005067e0cf8002834306840014137826e000a0e2c7f7000506be0d7800283830ee400141bb838e000a032c065000506e64268002835b198c00141a3835a000a065c0cb0005031e0638002833b11240014199880e000a0b5c16b000504be0978002832714ac00140eb81d6000a051c0a3000506461b880028317166400141899dce000a0bac6db00050586380800282ab11a4001414fa0c6000a09cd065000504a65018002824f3cac00141239da2000a090c419000504761e680028213106c0014105883a000a079c365000503b621c800281bb0fec00140d3882e10544ef405382aa014a061c5bb044a08040fb80c8813f0f4c001408f824e000a044c00307f6126c044407b88da000a03bc1230005016602c8f7a80af01ec0d14041838201c40df4035815a2d9a001c003008100c63f387fe8007034c1ba800306ba01dc29780310a0a00d407983c500ae088c06e83b7013e023c1b5900d05e1023e0a7808e813f00c40f7852120c1023e5a78dce80af00d402b80c304da1e7412184bf06ea15ac0c484cd0239015e03b8f4306ea015c13782a3048a023c084856a80af01dc7a1850501da149a01ac50507e213142ac803500ae088c090403587e2131401a809f0186088c3ce8501015e1204103409f87e214140828f95013d04261d08f7116cd04161f881350ab2203429780f304d60fc426685790baa1c0c3848e9f0c360422076cdd3013d015e1548057013f01dc04f80ed0372403418c409f813e196c2f78104813f00c40e28139013e0e4a03bc3f106ea01dc06982d90a5e03cc2668a050c6218ec74f870b0b3a0412090c3d11d9e13ca08ec52f023a03ca084ca1b020b00c416d8b19065d034e0188128806f3fec2dd403182120414018812104d600dc1e881fe806f048401b4031824200dc0698109020a09ac018818b06ea00040ff8a050c7612fc1f8870b0fa613342d181f8806f034c0848105000200da069c03101a6062a042c0850ad1054e6be854f1b01052623f87f4828732fc0cd847f1ac905061bd83c70a2504c64cf85f913ad04961b283fb05da0bd421c80b307d23b42076c1210559037632d81bb024240341c9409f9e8e06ea01bc0370bea06ec0e787ca80fb0f1c1bd840f051a0efc82e872d0e0a18fc2c986330d5204041c7807d08de00a415b86130b01019e14687fc80070fc4001876d00ce01de0a184c703c9019e076809f024a003406980770462019c0cc407781a605d4076809f024a00341e280dd108201da06ec5c506520d9c143824706f607240c9400381a604a4098800d0526033c076809f01a60f140748cfd0006147437e82a70b5e33e40b48d08800703a41e280cf167e33ec001832f077a196c1d682890ea9000e001814101ba0daa0a0c40d0c4206741564131819e003406983c501d233fa08bc3e31ad103b6069800d013e17145758117026205040ba83c501da0ca4114836b0676097c1bd840d09f61462076c3ad02223a7c338819101d905060a0823081db0d9c076831e828308dc1c9823f0a2208d2098caeb01a6003407483c5013e0a4c3ce86ad019e054c67e8b4702c233ea069c0350242052409883e104060504069420387c2000413d80670f9507fe29a8366827f12d415e40b5816a04fa0f8c9a70122224a0f6c0d7111d07a62b4807105f507862ff85f111da09d44d041df84b20ac20e9c3d305f101ee03d84410611068e0d18896839b10cc4d341cb8d4e22ba0dbc4191b9a21241dc405b8116016c47484d109aa08b208bc52d036e2024359836f022e3d4a098c2990062062c09886b306de080a0e2c1c90389071e26f8f7e838b04e401241bd892a0cf42a080508013002419941b5868619b41ce83991b2506be097842e83572fdc2dc8bfc82ab02dc3eb40b988ea41ba012c047180202e46b0802501e236d205cc0251b6a36b40d58daf0172368c6db40b98356011c01284af05fa1b8a023cd0f019e36b402382d51b620bb46db848f017210fc0128db5040236f423381af1ac2055434486dd0a9e12c20d7c0bf008d06ae05f8d0e808f36bc0d580b9087e) (ReplayFast.packedGroup 6 0xd4016801100260b5400484ab01e60db4164830d002e174401784f70dc6026c1b186a30d7e0e1c01bc1d507ad00be0798ae70331005e01a82d1005a03cc101801107fe00b4009803505aa12ac16682bb094e128c1688009007a005c0178273006d00f607980a50176029c0b987591d6d00d6016812307d2067a00fc15f1bed004e1698123060a1d92008c02d01e6004416982dd03dd0046016801f0572004c16484ab0021004e06e8021060a004a008c01f05aa00242b682b9005a03cc01a8ae70022128c2b24035803e0ae4079844a803f00b40798651007a0b2400f812307d20b7c0d1402d816600b403a80f3006a0c04196856a806b00b403a80f305a20344042856a805b027c004808700ea023c05980f301ba0c0401682b9064a01dc03f80351ea21b8c04d80ab02ca07fc0e180550226045a03ac08f05ba0b4c24e800901e6037403a80211d36137c26d80fd00cb01940d140fd83160b7417080f301ba301c051c219078e03d203ac2dd05a603cc23a814e806b048476382cb030e01d2004c0350df2021c01a86f9057203cc00c82c9059a002200cc0dd00421dcc83e4009806a028c00482d11db200642dd4035814600240798035088a0b241fa80fd07ee048c1f78307013e0c040628f7100ee078c07480c881fb03cc07e403581e600d40518021090203f6328809f022900d606e8034814703cc06e849d05a611ec0108035860a3a6c1fb81ac801303cc07e803500121e3c05183e90345046e02e8e1c806b1be43648300801303cc043800902d61dcc10a84ab006a070a07ec2df023a079a051c0f3026e0b54051409b86da1b8c1f1855305c9010e07e809b00850456059830081ff03fc08a8999080a268207fc00b045a02a407f4115801608b408a81df021a17e40ec80b711f1045600586fb0459043e60d85550aa230aa086c08f020b02a4005822d03ca003407fc12f02ba10ac07480f982a615542a88d9681d704f400a8d28802303740c38ed700420044182838481cf114476b40df9c4a0e6c6bc40af815e14fc2a78e48815f38ec29c8e3e814b04140d1405b8152152c2aa8d4e808b26ac47689bd07aa268201cc0a9097e00e47af804502e205140ce80a501ca37ac2da8d3f0152016c2a5907a80b70f5c68881811a51011601c808f097e04bc0f280450542016c2fa85f901cd011604f812f097e023c0f280a900ee015c01c8f5f015e022c0228e5d0b5e03e43d34045813e04bc25f80a9011e01dc065804501aa084c07c80f1038216bc1708c22815f09fc05780e70bf2076c06f891681cf07e44ff40af8bfe17d46108914808b04bc25f808f008a12fc09780a1811e01dc02b827f1d3a3d247808111082a07dc4f4404580ee015c0458a050c623a7c78081e1137900e625f812f0a52027c24d80eb097e039c05782bf02f2023c09780a90a0a00040b980390b5e032c07f80cf1ece08e412b804502420eec0f880d5037e023402b80a1020618c474f8115021e10544d540a184fe0434050863f0fc206ca07fc09f007216bc24d80eb097e039c05780ff02e6000415f8179011e04bc2828639031a2044653807304f202a402b80a1039a105407c81110c7e18cc81b8621137503e606a80c70425020e181841501060d22050c0a903ee04c41818355082a03ec1a480d50107117434d403982e6000424d80eb097e039c05782d302f2023c0978039010602ac0388273105e06fc12180a11e26015c06b8150814302a46948209014206a42aa822d062634fa038ca13019e34a4688816717dd00e60b9849b01d6027c25f812f097a066c0388cb100723ad408d858f076a16fa073c49b01d605e425f812f00da02cc24d819b044609040bb852481a737146e483991b8102c6109808f097e04bc04f80f5016a039c0b38bff17f20e640d54071815202ec0cd818d00e23d4c0e340af813e02a40e387990106050a00fc1e90175002e1ba800b0322007c00684bf013e0fc454686f514c1017e15a814080170dd402f81b9001612fc058809f011e0fc403b835d099a1414069847f08fa13a4180817500d21644057808b0b8a09ac0948ff1111622348178b5701f2104c31d838a8253225c14281290af902be13d80af026a3fbc094c205025104d64358c21114104a645f841513d502be2fa80af0bca115420988a881a70d741f881b90162034c79740afa0a61c4202fc00b06ea027c25f80b1038a164403b835d0a0a017c2018507056a02bc13d8129026a11cc3188e9f02823c444594135917e1cb44fb41298bca065438840af86ba141403b808f0162022c0d8813480bf01dc04f812900be02ba0e2c07702ea15e40058229045602c42fa825d04220714458422982ea15e40058229045702c404783f1011613345ab422982ea15e400580b107e213340ca863f16ae22fc113d04913ed065631981008017002c03b805f8162023c1ae850501a6017c045819513ee084612e8534832b09740ca81c59f8a2c620cac1951161017e069835d0a0a023c058805f0bea06c60d88195111d06c620b85950455017e069808f00be04d64d98411112d017e12f827b01a6017c29a88b281a7027c1ba82a5097e20cc1ae83f1011e032c09a817500f6128c40b405f8ffa034c310400b8162017c034800b00ee023c0d881c5040a0844445420581ae2d1a0e2c89f1fe2275a0d8c1b10116))) (q (q (ReplayFast.packedGroup 6 0x12c405e80cd0439005e4168f530df207cc65f80c90101001600080a900d602cc0478c79190a31c40b18c670da60054063818f007a0d1c0ab8c92800302a405980ad0006000400282f700ee023c00b8c3b188600ac0d08cbf002a30d40af8c36805730fc61c806b00920cf4622815702c630da00bc0a9016602b40018001000a0bdc00b8c8918de058c63286d3189e13fc2dd401780da02a40598003000201dc047804d067e005c6398c7b0aaa012402881a109323c4c00a8c48802f153c12940058152023c186801103460424573802b06c61a743418005005a30e4639825318dd00166438c950e363102000c0a900060bdc05680b300ee023c0348005061a00440d1810915ce00ac00b8001005a002c023833f030a1af47758163094a3832016c00b078e26bc07a81d5016e241a000c017015202b40018005061a068c08480b315ce00ac0088077011e002c054806b008e00042288eb5008600b2023c9e913b6269c45385f500f9010e19e8cf502c63bfc242402d99d6058c77f8cc2802f001418680a9015a000c0d1810901662b9c015801100ee023c000800b1d6a00b402a8b5b002d00b60548eb500aa0d0400b402b815214bc2a78555015e38cc6698eeb091200b2002c003015a0014015854f0aaa38cc19f8cd2805700ac02380b70016010c1164047805602a400182f7001604340598043197e05240cd404380f20f5a01cc1d5056100ae054800305ee02cc0368069043206840b88127197e052406a810d07ba083c0cd8079168e244a002c0a900060bdc059800b000a08640b88cbf02920434107819b00f223fa002c0a90016000c17b82b5011e00142aa803d0282269a002c00b015201dc0478055041e02bc23f84c500a635940aa8522800702a4056806d011e000c023800500860c54082817108ee02dc01c8219028e0254092802b0a7e155433f8e3519aa1a841f54043808e000c05480ad016601dc036808f00ca018c0d080431e263132032c065187e0cf401c8c4480cb0cfc1a080391915018e02480550a7e00e463b40558016269c453817d13b501260058555007a269c4538e1320910016023800305da02b4059804900aa001463f8c3d18da01340de8039190501567268cd71c3a01340de80391ca501267148e6519c201340de80391cd90016021804700060bb405480ad00da01546538f13012a033405e80cf040200140b78cdd199632ac086804f062e06f4672817919cd001602481eb04020012024c04d0092363a002c06f004e04ac002801b0d16018c71280df1b85018e34e8649004e15540bf836102760cfc2388e6680ab010c03b808f01d232846958d011a860e6c19f803c808f0bb405480471cc6393c0218d4505da02a471380ad19be39a4001806d011e3c4c6c8839b007a0d1c01c8e6a808f02a40568047194602a4056804719b233b41c680cf040233c2023c06d00aa02a40238e751caa35241c680cf040239e202ac0a90342010c03140478152000c036808f008e395c02a80639e2634e202ac0a91c3e36241cd803d068e00e472d4047815201dc04780e9044a002c0a2812f0b5e06d407a403d801600f44ed40438152032c2d7807a807b076c4d1403580ba006405740338da6031c7a8403189463b5c0068338805f039c000402d809a10b2011c0110602016417b40198aa60172004c37d1e01000606e80f30432002c047818b005e051407a809f00ee084c004800105fe0be423c8765096e006437c8023005a0aec07180311e260f1c6c54031828a03d417f80eb041615542bc85a707ae086c069818102fe2d5a017c0090002023c005809f01e60bfc17c8479031601dc3b284b700321be401180dd043200b415d8070805b16d42d78dd5037602c2011c001013e002407982f905fe11e425b80190df21d94005818b011e03740188c070b6a06ec0514019810e006200ec1090345000603b800b0002004400e808f0046076c0eb81d11256083443788c1078e103405b810b0115008e0548003003a02bc0548001013e03740b080ec803b004407480090002004404f80a900060bdc016802f003a0e9418683630d3a1a0c1e38e431c6202b438d8cd0803b0c344ed88af129e378c011863f0df218cc05b801c805f05340ac80b513b622bc4a78de30512024431f86430c66194c57c8102805b0004008802d13b622bc4a78de3039e18fc4d78633020e0072016c18b011e00b41eb81c903fd00b605b821b04d6044c3cb40179c7e392471a825319a9004604f82068003002c04e8001002e002400880a9015a0bac062802d038600bc0198381036d00ce0748063022601846bb402f815a004400b808f005a070c59682eb016600cc05486d3044a00d411c8245005e18942dd402f828a065c0174035828a070c59682eb1db600be1ff8202805b005c17580a9019603740048017013a0bac15c80c500d6010c099802d000203a40ab8e73011e004401a802f1ea500d607480c3074100be0f1876b019100b609083811f720c8403d4023815a011c3fc87ef034a060c0af8df8803f036c0f6401781520024008809f05ed004e00f817a802302a417680b9002202b421e81c2802303bc0998088801300d415c802d002600240088021060a0b4407982b9030e0aec03280dd066a133401182d5204e1b8c05d83e31eae048408f879b022e03340788bea8023) (ReplayFast.packedGroup 6 0x5540e580050bf221aa009c01100ee097429a88b0802301dc297808f015200340ce80568013222c05b80f6800f001c008808f00ee004c4478009011609ac06e80a90f2e027c0058189043d004e0088007011e0024045800b0026178403380f48027002c0088007011e0024045826b00ee062c00c40098022001c04780770152027c0aa8013003e0022009c09f002a13ac003808f00ee02a40098893078e05140678d2f0aaa352a009c09f01b202a40aa80b70ba2001c047807d078e28344764009816e001c0478077111e239400489b2800f006c00a80770152005c05b84eb031606741eb80070d2e096a003c017028a02dc00a80a9033a006c27580cf07ae001c0ea8d2c800f005c00d801509d6027c054819d0316051406780b709e20004003814b07ae097400e80390025007604f830d024a0f1c68a401783160374054821904ba023c03b800b002e03d200dc18b003614bc06e808f00ee02a474e86311d3e17fc2fc80570432089a00dc0dd016e006c03b80a90bf2086404f81890d2e242c0ec87ca803703742fc83c7016e01dc054809f03120014366886a802b027c0548203002a023c03b8073010e04043188e9f003a008400d885d11da0efc00888e48043002c00a801d00e604043188e9f011e01dc44989bd077e00444d7401b801604e400a801d01ba023c00d808b041e0394169800300b61524699401b84ce023c03b80a90ba217c410c80199366005e1098796802b04e400580dd015203b45738087056a02a410c80ed0212004c13f84030002023c0a08e9d0f9603d431886350ed2175c0728e9f0d56283c2bc8111072a046407885b517d62fcc0878181120d004e03b81410395001603b83c703b20e5c002803f1e2634ba002c1d9000a000409e400580023c3c1cb80a900be1ad2001c005000602a40008c1e8007027c054800300020bfa001c001013e001400180a905f211e400980fb17f600ec653804f087e04ac06080cb002a303c2da849f0b5e30b4617857708e2125c0fa856f00421a242608442802b02a40ad8c168027027c00b4005815201a404f82ff002a004c00b8d7d01f6329c0024017815201dc0748f3900221e6200ac01300d202a422380151c3e05b46ea8e58802b02a46c4401380d202a406a8013013e10d2009c01301aa01a4054809f1401004e04f80a902ce10fc06a806905fe329c07d400582ce10fa001c09f015200046128e7505f203c46c980bf1a91000604f80a900da02cc056800105c20b54001800501c231ec72c8e5119b60c54014812506c6371c34f867d0c3e0adc65d81dc800b000c00082d505c201ac05480b3011e004c00280150ad202bc1168011005d005616a82e10035004e05480b3015a00046e6800305aa0b840098c8f190231a46218555034e005c01180150ad6026464b4017988602a464785691932070c376401580d60064000401380d602b40008dcd00060b5417080150aaa005c6718e0900de012c0d3802500260c5c1a08e6f003239c2012c00300020b8416a80a9015a338c047835f068239c400dc02300b206740824017802a155405680011b9a000c1708069062a00a409283630d3e1a74351867d0c461afc15b846f0036009400b8ca4804b04b406782011bdd006e691812d1b51005e30f806f03ba012c0d381d501263fc41bc40158002373400182e10152005c6a640138aaa0c541b08ce31c121a74037804b034e188c04b4005815238ec63983151c55000e05980011b9a005416a80030a9e0014625805d1a55001605480b3015a00040028dcd002a000c16a82e1025a00940098569004e00d400d4027838637dc66586f31c59004e05480b3000200146e6801505aa04b4012800305c2008c02c821902e20434009801b82be3182009c315002500560598015000a058c0b48c57025a312200cc00b0061005600082d5000600640b1800502d236840968d1c800b000c2a7800105aa02cc002801b002a00640b18e028037046c635401582c6318a002cdcd0001000e000806b0006006c2558efe800700040548005006602a400082e10006005c68f400380020b5400a8002802f033c0fe87f8802b058c0548e271c720e3406782011c81000e0548002800b02a40368f13002a000e69680a902c6347a000c0a9015a01dc036806b0196000c17b8001000a333c6778cd902d2005a002c0010152000c17b80ad00ee01b403580cb000a39640138017887e121c093821901d2005a013c003000202a40028e59004e00543f640278006000405480b3000a323c72c8e771c760bdc0368221004e16ec36987ec804f05fc013804d090616ac7478497058e1a1430f8c5103b9001600080a900060bdc056806d00d6032c0028e571c7205a40b1843f1c22121c4168f530df218440f98015019207ec040813e800b0004054800305ee02b4036806b019600147178e5502c6382c00a8169002e10fa002c0a900060bdc036804d091e00141cb8219058e049c37a868908c6083c0e94005800202a400182f7015a032c002801b005601b403580a9002e1fe2015c07701d1006e0548e1f02c63812002c0030152001400a8ddf0b810016026800500de00040548003015a01ac047801b1c3e01841cd803d068e055c72d401b891e0004054800305ee02b4036806b01961b4c0da82c70d161a2436e8017012a04ac013846b0036)) (q (ReplayFast.packedGroup 4 0x461aa8003057e001414685090105003e002808f13560a342f8905d011605144b1400d80020024047800f011609ac29a40018012001404780a90022003400089a7135e105408e8155002500360088009000e023c0548999023a0554086400180220024047801507aa000400688e480030d5400182bf0606001420a808f015202dc0458001140a18c431b86950d220d2c42586b6802b0044004808f001a268a008c009000a023c0548011134e26bc20a821902e2004e310808a8023001c04780a9002208640b8808b021a09ac081863b0e1618dc3488005011e17c42678ba1135619d420a83d88023001c0478999134626cc1ea85f1042e2392004c5310011003e08480a903250026004800d015208640b8801100090026004825d000a003c4fa80d90f2d003e000825d000a001c04780770152027c09781af0226003c07483011b9a0ac465f81168013178400280a900120674008c0d7014100262f080050f22001413f808f01ea1f2c05b8036800b001c0478077015200140048e9d0c62002c1168011117a015c2e3819d115e1ddc45340118016002412e800500ee003429a88ae8013001403b808f0016224a002c0050a5e023c03b80a90012015c006812f01d2007c07c4009800e01dc0478009000b027c2978077015200442ff8013016e) (ReplayFast.packedGroup 2 0x58005000e023c0048001001a000c11689bd051a0efc31f8633142e23a405b87fd0115000e0068007000a00041cb8009011e000c07f8961028a04c2001c009000200340078007000a03641cb808f05e60c0c1aa8003057e3d4432c808d0022011449a81730386010428282790105))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28116 : (runProg 6 (evenMask 217) (s28116,get4 s28116 0) p28116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h14 h20 h27 h42 h64 h72 h80 h88 h100 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u91 := (R u27 Z1360 27)
  have u28 := (R u27 (R u20 (R u12 Z1421 12) 20) 27)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u106 := (R u42 Z2136 42)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28116 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1349,Z5954,Z1349,Z1349⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6794 u88 88),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u64 Z3280 64),(R Z7573 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z283,Z5241,Z283,Z283⟩,⟨(R u29 Z1557 29),(R Z6122 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2555 113),Z6995,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,Z7789,Z3639,Z3639⟩⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R Z5486 u103 103),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u100 Z1870 100),Z6384,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2785,(R Z7178 u10 10),Z2785,Z2785⟩,Z3868⟩,⟨⟨Z1108,(R Z5631 u103 103),Z1108,Z1108⟩,⟨(R u109 Z2122 109),Z6534,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2968 u60 60),(R Z7337 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4676,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1386 27),Z5996,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u109 Z2421 109),(R Z6833 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3375,(R (R Z7637 u28 28) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u72 Z334 72),Z5284,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u80 Z1644 80),(R Z6182 u10 10),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2612 113),(R Z7043 u10 10),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3691⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5516,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1949 u46 46),Z6420,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2831,(R Z7220 u10 10),Z2831,Z2831⟩,Z4194⟩,⟨⟨Z1148,Z5724,Z1148,Z1148⟩,⟨Z2205,Z6578,Z2205,Z2205⟩,⟨(R u124 Z3031 124),Z7491,(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4414⟩⟩,⟨⟨⟨Z88,Z4706,Z88,Z88⟩,⟨(R u93 Z1488 93),Z6032,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2500 49),Z6894,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3463,(R Z7664 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z440 65),Z5420,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1786 u36 36),(R Z6214 u10 10),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2681,(R Z7095 u88 88),Z2681,Z2681⟩,Z3738⟩,⟨⟨Z928,Z5558,Z928,Z928⟩,⟨Z1987,(R Z6460 u88 88),Z1987,Z1987⟩,⟨Z2850,(R (R Z7246 u10 10) u28 28),Z2850,Z2850⟩,Z4232⟩,⟨⟨(R Z1196 u88 88),(R Z5791 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2241,Z6634,Z2241,Z2241⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7513 u28 28),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5214 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1505 29),Z6070,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),(R Z6959 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3569,(R Z7725 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z551,Z5455,Z551,Z551⟩,⟨(R u100 Z1854 100),Z6278,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2769,Z7130,Z2769,Z2769⟩,Z3811⟩,⟨⟨(R u20 Z995 20),Z5599,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z6496 u28 28),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R Z2887 u128 128),(R Z7308 u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z4318⟩,⟨⟨(R u29 (R u27 Z1255 27) 29),(R Z5828 u103 103),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u109 Z2315 109),Z6696,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3211,Z7540,Z3211,Z3211⟩,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1356,Z5966,Z1356,Z1356⟩,⟨(R u45 Z2385 45),Z6800,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z7591,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨Z292,Z5246,Z292,Z292⟩,⟨(R u29 Z1567 29),Z6134,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,Z7003,Z2575,Z2575⟩,⟨Z3649,Z7801,Z3649,Z3649⟩⟩,⟨⟨Z724,Z5497,Z724,Z724⟩,⟨(R u109 Z1917 109),Z6394,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2795,(R Z7182 u10 10),Z2795,Z2795⟩,Z3878⟩,⟨⟨Z1118,Z5642,Z1118,Z1118⟩,⟨(R u42 Z2139 42),Z6540,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u124 Z2985 124),(R Z7345 u28 28),(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4686,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1470 29),Z6004,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u64 Z2443 64),Z6850,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3390,(R Z7645 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u72 Z380 72),(R Z5290 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6190 u10 10) u28 28),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7057 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5533,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1963,Z6430,Z1963,Z1963⟩,⟨(R Z2837 u103 103),(R (R (R Z7227 u10 10) u28 28) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4202⟩,⟨⟨Z1155,(R Z5730 u103 103),Z1155,Z1155⟩,⟨Z2212,Z6584,Z2212,Z2212⟩,⟨(R u124 Z3081 124),Z7495,(R u124 Z3081 124),(R u124 Z3081 124)⟩,Z4435⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4716,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1492 93),Z6046,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R Z6904 u10 10),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R Z7674 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z455,Z5426,Z455,Z455⟩,⟨(R u100 Z1799 100),(R Z6224 u10 10),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2719 113),Z7103,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩,⟨⟨(R Z933 u84 84),(R Z5564 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1998,(R Z6468 u88 88),Z1998,Z1998⟩,⟨(R u64 Z2854 64),(R Z7257 u10 10),(R u64 Z2854 64),(R u64 Z2854 64)⟩,Z4238⟩,⟨⟨(R u20 Z1202 20),Z5803,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u12 Z2249 12),Z6648,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7520 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4468⟩⟩,⟨⟨⟨Z141,Z5220,Z141,Z141⟩,⟨(R u29 Z1509 29),Z6078,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2525 49),Z6965,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,Z7741,Z3575,Z3575⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z5460,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨(R u100 Z1858 100),Z6352,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2773,Z7138,Z2773,Z2773⟩,Z3818⟩,⟨⟨(R u20 Z1002 20),Z5604,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u100 (R u72 Z2069 72) 100),(R Z6504 u28 28),(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨(R (R Z2891 u88 88) u128 128),Z7314,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,Z4333⟩,⟨⟨(R Z1304 u91 91),(R Z5834 u103 103),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2319 109),Z6742,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3259 u128 128),Z7546,(R Z3259 u128 128),(R Z3259 u128 128)⟩,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4632 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1374 27),Z5980,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u45 Z2395 45),Z6811,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,Z7605,Z3320,Z3320⟩⟩,⟨⟨Z320,Z5263,Z320,Z320⟩,⟨(R u93 Z1582 93),Z6146,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),Z7011,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3675,Z7808,Z3675,Z3675⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5502,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1931,(R Z6406 u28 28),Z1931,Z1931⟩,⟨Z2809,(R (R Z7204 u10 10) u28 28),Z2809,Z2809⟩,Z3882⟩,⟨⟨Z1128,Z5648,Z1128,Z1128⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),Z6550,(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,⟨Z2999,Z7354,Z2999,Z2999⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1476 29),Z6012,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2470 80),Z6863,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3451,(R Z7653 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5301,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6198 u10 10),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2649 u36 36) u60 60),Z7085,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5538,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1972,Z6440,Z1972,Z1972⟩,⟨Z2841,(R (R Z7232 u10 10) u88 88),Z2841,Z2841⟩,Z4211⟩,⟨⟨Z1167,Z5741,Z1167,Z1167⟩,⟨Z2230,Z6608,Z2230,Z2230⟩,⟨(R u124 Z3088 124),(R Z7503 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩,(R Z4440 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4720,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1497 93),(R Z6054 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),Z6918,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3539,(R Z7691 u28 28),Z3539,Z3539⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5432,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u100 Z1846 100),(R Z6246 u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2749,(R Z7111 u88 88),Z2749,Z2749⟩,Z3765⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5575,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z2030,(R Z6476 u88 88),Z2030,Z2030⟩,⟨(R u64 Z2858 64),(R Z7269 u10 10),(R u64 Z2858 64),(R u64 Z2858 64)⟩,Z4246⟩,⟨⟨(R u20 Z1208 20),Z5810,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6660,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3158,Z7525,Z3158,Z3158⟩,(R Z4524 u103 103)⟩⟩,⟨⟨⟨Z244,Z5226,Z244,Z244⟩,⟨(R u93 Z1530 93),Z6086,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2531 49),(R Z6974 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3614,Z7755,Z3614,Z3614⟩⟩,⟨⟨(R u12 Z574 12),Z5475,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u100 Z1862 100),Z6362,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2777,Z7149,Z2777,Z2777⟩,Z3827⟩,⟨⟨(R u29 Z1044 29),Z5620,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z2073 100),(R Z6512 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2921 113),Z7325,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4340 u103 103)⟩,⟨⟨(R (R Z1333 u10 10) u28 28),Z5856,(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,⟨(R u109 Z2323 109),(R Z6756 u10 10),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3266 64),Z7555,(R u64 Z3266 64),(R u64 Z3266 64)⟩,(R Z4591 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4644 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u27 Z1382 27) u28 28),(R Z5988 u28 28),(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨(R u109 Z2409 109),(R Z6822 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3335,Z7614,Z3335,Z3335⟩⟩,⟨⟨(R Z325 u8 8),Z5279,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1595 93),Z6154,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2591 49),Z7023,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3684⟩,⟨⟨(R u80 Z756 80),Z5510,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,⟨Z2818,(R (R Z7215 u10 10) u88 88),Z2818,Z2818⟩,Z3887⟩,⟨⟨(R Z1143 u88 88),Z5719,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2197,Z6560,Z2197,Z2197⟩,⟨(R Z3020 u60 60),Z7375,(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4696,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1484 93),Z6020,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2482 u128 128),(R Z6889 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3456,(R Z7660 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5306,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u100 Z1750 100),(R Z6204 u10 10),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u124 Z2665 124),Z7089,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3724⟩,⟨⟨(R u20 Z894 20),Z5553,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1976,(R (R Z6452 u28 28) u88 88),Z1976,Z1976⟩,⟨(R u64 Z2845 64),(R (R Z7240 u10 10) u28 28),(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R Z4223 u103 103)⟩,⟨⟨Z1186,Z5746,Z1186,Z1186⟩,⟨Z2237,Z6616,Z2237,Z2237⟩,⟨(R u124 Z3098 124),(R Z7507 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5208,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1501 29),Z6062,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),(R Z6947 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3551,(R Z7706 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u12 Z519 12),Z5438,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u100 Z1850 100),Z6258,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2762,(R Z7120 u28 28),Z2762,Z2762⟩,Z3794⟩,⟨⟨(R Z988 u91 91),Z5580,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2044,(R Z6484 u88 88),Z2044,Z2044⟩,⟨Z2867,(R Z7276 u10 10),Z2867,Z2867⟩,Z4251⟩,⟨⟨Z1216,(R Z5823 u103 103),Z1216,Z1216⟩,⟨(R u45 Z2306 45),Z6676,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3206 u128 128),Z7533,(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4535⟩⟩,⟨⟨⟨(R u14 Z267 14),Z5234,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1553,Z6106,Z1553,Z1553⟩,⟨(R u113 Z2551 113),(R Z6984 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,Z7773,Z3620,Z3620⟩⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),Z5480,(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28)⟩,⟨(R u100 Z1866 100),Z6374,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2781,(R Z7174 u10 10),Z2781,Z2781⟩,Z3854⟩,⟨⟨(R u93 Z1082 93),(R Z5626 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2083,(R Z6520 u28 28),Z2083,Z2083⟩,⟨Z2946,(R Z7333 u88 88),Z2946,Z2946⟩,Z4351⟩,⟨⟨Z1342,Z5864,Z1342,Z1342⟩,⟨(R u109 Z2328 109),Z6770,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3273 64),(R Z7569 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩,Z4603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1353,Z5958,Z1353,Z1353⟩,⟨Z2382,(R Z6795 u28 28),Z2382,Z2382⟩,⟨(R u64 Z3284 64),(R Z7578 u28 28),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u72 Z285 72),Z5242,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 (R u27 Z1564 27) 29),(R Z6124 u88 88),(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u113 Z2556 113),Z6997,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3642,Z7797,Z3642,Z3642⟩⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R Z5487 u103 103),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u45 Z1873 45),Z6386,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2786,(R Z7179 u10 10),Z2786,Z2786⟩,Z3873⟩,⟨⟨Z1111,Z5638,Z1111,Z1111⟩,⟨(R u109 Z2128 109),Z6535,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2973 124),(R Z7341 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4366⟩⟩,⟨⟨⟨Z35,Z4678,Z35,Z35⟩,⟨(R u124 Z1452 124),Z5998,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2424 109),(R Z6834 u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3382,(R (R Z7639 u28 28) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z340,(R Z5286 u103 103),Z340,Z340⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6184 u10 10),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2613 113),(R Z7045 u10 10),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3692⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5517,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1956,Z6424,Z1956,Z1956⟩,⟨(R Z2834 u103 103),(R Z7221 u10 10),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4195⟩,⟨⟨Z1149,(R Z5726 u103 103),Z1149,Z1149⟩,⟨Z2209,Z6579,Z2209,Z2209⟩,⟨(R u124 Z3033 124),Z7492,(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4418⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4707,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1489 93),(R Z6034 u10 10),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z6895,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R Z7667 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u65 Z441 65),Z5422,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1787 u36 36),(R Z6216 u10 10),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2682 49),Z7098,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3741⟩,⟨⟨(R Z930 u84 84),(R Z5560 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1990,(R Z6462 u88 88),Z1990,Z1990⟩,⟨(R u64 Z2851 64),(R Z7248 u10 10),(R u64 Z2851 64),(R u64 Z2851 64)⟩,Z4234⟩,⟨⟨(R Z1197 u88 88),(R Z5792 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2242,Z6636,Z2242,Z2242⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7514 u28 28),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5216,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6072,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2522,(R Z6960 u28 28),Z2522,Z2522⟩,⟨Z3570,Z7733,Z3570,Z3570⟩⟩,⟨⟨Z556,(R Z5456 u103 103),Z556,Z556⟩,⟨(R u100 Z1855 100),Z6280,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2770,Z7131,Z2770,Z2770⟩,Z3813⟩,⟨⟨(R u20 Z996 20),(R Z5600 u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z6498 u28 28),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7311,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,Z4320⟩,⟨⟨(R u93 Z1286 93),(R Z5830 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2316 109),Z6704,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3216 64),Z7542,(R u64 Z3216 64),(R u64 Z3216 64)⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4627 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1357,Z5974,Z1357,Z1357⟩,⟨(R u45 Z2386 45),(R Z6806 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3317,Z7597,Z3317,Z3317⟩⟩,⟨⟨(R Z298 u78 78),Z5259,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1568 29),Z6136,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2576 49),Z7005,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3651,Z7803,Z3651,Z3651⟩⟩,⟨⟨Z741,Z5498,Z741,Z741⟩,⟨(R Z1920 u103 103),Z6396,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2796,(R Z7186 u10 10),Z2796,Z2796⟩,Z3879⟩,⟨⟨Z1119,Z5643,Z1119,Z1119⟩,⟨(R u42 Z2144 42),Z6544,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u124 Z2987 124),(R Z7346 u28 28),(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4371⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4687,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1472 29),Z6006,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u64 Z2452 64),Z6857,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3432,(R Z7646 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5291 u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6191 u10 10) u28 28),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),Z7058,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1967,Z6432,Z1967,Z1967⟩,⟨(R Z2838 u103 103),(R (R Z7228 u10 10) u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4203⟩,⟨⟨Z1158,(R Z5731 u103 103),Z1158,Z1158⟩,⟨Z2214,Z6586,Z2214,Z2214⟩,⟨(R u124 Z3082 124),Z7497,(R u124 Z3082 124),(R u124 Z3082 124)⟩,Z4436⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4717,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1493 93),Z6048,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R (R Z6905 u10 10) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3527,(R Z7680 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5427,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u100 Z1800 100),(R Z6228 u10 10),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2731,(R Z7108 u88 88),Z2731,Z2731⟩,Z3760⟩,⟨⟨Z934,(R Z5565 u103 103),Z934,Z934⟩,⟨Z1999,(R Z6470 u88 88),Z1999,Z1999⟩,⟨(R u64 Z2855 64),(R Z7265 u10 10),(R u64 Z2855 64),(R u64 Z2855 64)⟩,Z4239⟩,⟨⟨Z1203,Z5805,Z1203,Z1203⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6654,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7522,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4518⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z5221,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6080,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2526 49),(R (R Z6971 u28 28) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,Z7744,Z3589,Z3589⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z5462,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u100 Z1859 100),(R Z6354 u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2774,Z7139,Z2774,Z2774⟩,Z3821⟩,⟨⟨(R u20 Z1005 20),Z5606,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2070,(R Z6506 u28 28),Z2070,Z2070⟩,⟨(R (R Z2892 u88 88) u128 128),Z7318,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,Z4334⟩,⟨⟨Z1307,(R Z5837 u103 103),Z1307,Z1307⟩,⟨(R u109 Z2320 109),(R Z6750 u10 10),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3260 u128 128),Z7550,(R Z3260 u128 128),(R Z3260 u128 128)⟩,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4635 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1375 27),(R Z5982 u88 88),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u45 Z2396 45),Z6812,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3326,Z7606,Z3326,Z3326⟩⟩,⟨⟨(R Z321 u8 8),Z5264,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1583 93),Z6148,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2586 49),Z7012,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3679,Z7810,Z3679,Z3679⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5504,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1936,(R Z6408 u28 28),Z1936,Z1936⟩,⟨Z2810,(R Z7206 u10 10),Z2810,Z2810⟩,Z3883⟩,⟨⟨Z1139,Z5649,Z1139,Z1139⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u46 46),Z6552,(R (R u42 (R Z2161 u10 10) 42) u46 46),(R (R u42 (R Z2161 u10 10) 42) u46 46)⟩,⟨Z3011,Z7362,Z3011,Z3011⟩,Z4386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4692,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1477 29),Z6014,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2474 80),Z6876,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3452,(R Z7654 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5302,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6200 u10 10),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2659 124),Z7086,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5540,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1973,Z6442,Z1973,Z1973⟩,⟨(R u64 Z2842 64),(R (R Z7233 u10 10) u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z4212⟩,⟨⟨Z1169,Z5742,Z1169,Z1169⟩,⟨Z2233,Z6610,Z2233,Z2233⟩,⟨(R u124 Z3092 124),(R Z7504 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4730,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1498 93),(R Z6056 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),(R Z6921 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,(R Z7693 u28 28),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z5434,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u100 Z1847 100),(R Z6250 u28 28),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2750,(R Z7112 u88 88),Z2750,Z2750⟩,Z3767⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z5576,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z2032,(R Z6478 u88 88),Z2032,Z2032⟩,⟨Z2859,(R Z7272 u10 10),Z2859,Z2859⟩,Z4247⟩,⟨⟨Z1210,Z5812,Z1210,Z1210⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6664,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u64 Z3169 64),Z7527,(R u64 Z3169 64),(R u64 Z3169 64)⟩,Z4531⟩⟩,⟨⟨⟨Z247,Z5230,Z247,Z247⟩,⟨(R u93 Z1531 93),Z6088,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),(R Z6976 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3615,Z7761,Z3615,Z3615⟩⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z5476,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨(R u100 Z1863 100),Z6366,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2778,Z7154,Z2778,Z2778⟩,Z3830⟩,⟨⟨(R u93 Z1070 93),Z5621,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 (R u72 Z2074 72) 100),(R Z6514 u28 28),(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨(R u113 Z2927 113),Z7326,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4347⟩,⟨⟨Z1335,Z5858,Z1335,Z1335⟩,⟨(R u109 Z2324 109),(R Z6759 u10 10),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3267 64),Z7559,(R u64 Z3267 64),(R u64 Z3267 64)⟩,(R Z4592 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4647 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u27 Z1383 27) u28 28),Z5990,(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R u109 Z2411 109),(R Z6823 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3337,Z7625,Z3337,Z3337⟩⟩,⟨⟨(R u72 Z328 72),Z5280,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1606,Z6156,Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z7029,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3688⟩,⟨⟨(R u80 Z757 80),Z5512,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1945 u46 46),Z6415,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2820,(R (R Z7216 u10 10) u28 28),Z2820,Z2820⟩,Z3890⟩,⟨⟨(R Z1144 u88 88),Z5720,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2198,Z6564,Z2198,Z2198⟩,⟨(R u124 Z3026 124),Z7390,(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4403⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4702,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1485 93),Z6022,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),(R Z6890 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3458,(R Z7661 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5308,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u100 Z1751 100),(R Z6208 u10 10),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2666 100),Z7091,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3733⟩,⟨⟨Z908,Z5554,Z908,Z908⟩,⟨Z1978,(R Z6454 u88 88),Z1978,Z1978⟩,⟨Z2846,(R (R Z7241 u10 10) u28 28),Z2846,Z2846⟩,(R Z4224 u103 103)⟩,⟨⟨Z1187,Z5748,Z1187,Z1187⟩,⟨Z2238,Z6620,Z2238,Z2238⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7508 u88 88),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩,Z4451⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5209,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1502 29),Z6064,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),(R Z6948 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3563,(R Z7708 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z5439,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,⟨(R u100 Z1851 100),Z6264,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2763,(R Z7122 u28 28),Z2763,Z2763⟩,Z3795⟩,⟨⟨(R u20 Z990 20),Z5582,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z6486 u88 88),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2869,(R Z7281 u10 10),Z2869,Z2869⟩,Z4252⟩,⟨⟨(R u20 Z1219 20),(R Z5824 u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6678,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R Z3207 u128 128),Z7535,(R Z3207 u128 128),(R Z3207 u128 128)⟩,Z4536⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5236,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z6114,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u113 Z2552 113),(R Z6986 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,Z7774,Z3632,Z3632⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5482 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u100 Z1867 100),Z6378,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2782,(R Z7175 u10 10),Z2782,Z2782⟩,Z3856⟩,⟨⟨(R u93 Z1083 93),(R Z5627 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z6524 u28 28),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u42 Z2952 42),(R Z7334 u88 88),(R u42 Z2952 42),(R u42 Z2952 42)⟩,Z4354⟩,⟨⟨Z1344,Z5865,Z1344,Z1344⟩,⟨(R u109 Z2357 109),Z6771,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3274 64),(R Z7570 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩,Z4604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4618,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1354,(R Z5962 u10 10),Z1354,Z1354⟩,⟨(R u45 Z2383 45),Z6798,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R Z3286 u60 60) 64),(R Z7580 u28 28),(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R u72 Z286 72),Z5243,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z6130,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u113 Z2557 113),Z7001,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3644,Z7798,Z3644,Z3644⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5494,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u109 Z1905 109),Z6388,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z7180 u10 10),Z2787,Z2787⟩,Z3875⟩,⟨⟨Z1114,Z5639,Z1114,Z1114⟩,⟨(R Z2133 u106 106),Z6536,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z2976 124),(R Z7343 u28 28),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4367⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4679,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),Z6000,(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨Z2435,Z6848,Z2435,Z2435⟩,⟨Z3384,(R Z7643 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z343,(R Z5287 u103 103),Z343,Z343⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6186 u10 10) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R Z7047 u10 10),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3696⟩,⟨⟨(R u80 Z813 80),Z5519,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1957,Z6426,Z1957,Z1957⟩,⟨Z2835,(R Z7222 u10 10),Z2835,Z2835⟩,Z4196⟩,⟨⟨Z1151,(R Z5727 u103 103),Z1151,Z1151⟩,⟨Z2210,Z6580,Z2210,Z2210⟩,⟨(R Z3051 u91 91),Z7493,(R Z3051 u91 91),(R Z3051 u91 91)⟩,Z4426⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1490 93),(R Z6036 u10 10),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z6897,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R Z7671 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z446 65),(R Z5423 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1788 u36 36),(R Z6218 u10 10),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2708 113),Z7099,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩,⟨⟨(R Z931 u84 84),(R Z5561 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1993,(R Z6464 u88 88),Z1993,Z1993⟩,⟨Z2852,(R Z7249 u10 10),Z2852,Z2852⟩,Z4235⟩,⟨⟨(R Z1198 u88 88),(R Z5794 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u42 Z2243 42),Z6640,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7515 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5217,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1507 29),Z6074,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),Z6962,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,Z7734,Z3572,Z3572⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z5458,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u100 Z1856 100),Z6284,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2771,Z7132,Z2771,Z2771⟩,Z3816⟩,⟨⟨(R u20 Z999 20),Z5602,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u100 Z2067 100),(R Z6500 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2889 u88 88),Z7312,(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z4326⟩,⟨⟨(R u93 Z1287 93),(R Z5831 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2317 109),Z6734,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z7543,Z3237,Z3237⟩,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4628 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,Z5976,Z1358,Z1358⟩,⟨(R u45 Z2393 45),(R Z6807 u28 28),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3318,Z7598,Z3318,Z3318⟩⟩,⟨⟨Z300,(R Z5260 u103 103),Z300,Z300⟩,⟨(R u29 Z1569 29),Z6138,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2577 49),Z7009,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3671,Z7804,Z3671,Z3671⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5499,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1924,(R Z6402 u88 88),Z1924,Z1924⟩,⟨Z2797,(R Z7202 u10 10),Z2797,Z2797⟩,Z3880⟩,⟨⟨Z1120,Z5645,Z1120,Z1120⟩,⟨(R u42 Z2150 42),Z6546,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2990,(R Z7347 u28 28),Z2990,Z2990⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1473 29),Z6008,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6860,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3433,(R Z7648 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5298,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6192 u10 10) u28 28),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2626,Z7082,Z2626,Z2626⟩,Z3715⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1969,Z6434,Z1969,Z1969⟩,⟨(R Z2839 u103 103),(R (R Z7230 u10 10) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4204⟩,⟨⟨Z1160,Z5738,Z1160,Z1160⟩,⟨Z2215,Z6588,Z2215,Z2215⟩,⟨(R u124 Z3086 124),(R (R Z7501 u28 28) u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4718,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1494 93),Z6050,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R (R Z6906 u10 10) u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3531,(R Z7688 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z5429,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u100 Z1801 100),Z6238,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2734,(R Z7109 u88 88),Z2734,Z2734⟩,Z3763⟩,⟨⟨Z936,Z5572,Z936,Z936⟩,⟨Z2001,(R Z6472 u88 88),Z2001,Z2001⟩,⟨Z2856,(R Z7266 u10 10),Z2856,Z2856⟩,Z4240⟩,⟨⟨Z1205,Z5806,Z1205,Z1205⟩,⟨(R u100 Z2273 100),Z6656,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7523,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4520⟩⟩,⟨⟨⟨(R u100 (R u72 Z180 72) 100),Z5222,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨(R u93 Z1527 93),Z6082,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2528 49),(R Z6972 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3591,Z7750,Z3591,Z3591⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z5463,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R u100 Z1860 100),(R Z6356 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2775,Z7145,Z2775,Z2775⟩,Z3823⟩,⟨⟨(R u20 Z1008 20),Z5607,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u72 Z2071 72),(R Z6508 u28 28),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2893,(R Z7320 u88 88),Z2893,Z2893⟩,Z4336⟩,⟨⟨(R (R Z1328 u10 10) u28 28),Z5853,(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,⟨(R u109 Z2321 109),(R (R Z6752 u10 10) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3261 u128 128),Z7553,(R Z3261 u128 128),(R Z3261 u128 128)⟩,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4636 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1380 27),(R Z5984 u88 88),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u45 Z2397 45),(R (R Z6818 u28 28) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3327,Z7608,Z3327,Z3327⟩⟩,⟨⟨(R Z322 u8 8),Z5266,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1593 93),Z6150,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),Z7016,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3680,Z7835,Z3680,Z3680⟩⟩,⟨⟨(R Z750 u13 13),Z5505,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1937,Z6410,Z1937,Z1937⟩,⟨Z2815,(R Z7208 u10 10),Z2815,Z2815⟩,Z3885⟩,⟨⟨Z1140,Z5652,Z1140,Z1140⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),Z6554,(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,⟨(R u27 Z3017 27),Z7370,(R u27 Z3017 27),(R u27 Z3017 27)⟩,Z4388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4694,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1481 29),Z6016,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u80 Z2476 80),Z6887,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3454,(R Z7656 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u72 Z392 72),Z5303,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1712,(R Z6202 u10 10),Z1712,Z1712⟩,⟨(R u100 Z2660 100),Z7087,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3721⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5541,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1974,Z6444,Z1974,Z1974⟩,⟨Z2843,(R (R Z7234 u10 10) u88 88),Z2843,Z2843⟩,Z4219⟩,⟨⟨Z1170,Z5743,Z1170,Z1170⟩,⟨Z2235,Z6612,Z2235,Z2235⟩,⟨(R u124 Z3093 124),(R Z7505 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩,Z4447⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4731,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1499 93),(R Z6058 u28 28),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),Z6924,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3542,(R Z7697 u28 28),Z3542,Z3542⟩⟩,⟨⟨Z512,(R Z5435 u103 103),Z512,Z512⟩,⟨(R u100 Z1848 100),(R Z6252 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2754,(R Z7114 u88 88),Z2754,Z2754⟩,Z3773⟩,⟨⟨(R Z985 u84 84),Z5577,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2033,(R Z6480 u88 88),Z2033,Z2033⟩,⟨(R u64 Z2860 64),(R Z7273 u10 10),(R u64 Z2860 64),(R u64 Z2860 64)⟩,Z4248⟩,⟨⟨(R u20 Z1212 20),Z5813,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2302 45),Z6668,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3183 u46 46),Z7531,(R Z3183 u46 46),(R Z3183 u46 46)⟩,Z4532⟩⟩,⟨⟨⟨(R u14 Z256 14),Z5231,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1533 93),Z6092,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),(R Z6977 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3616,Z7769,Z3616,Z3616⟩⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),Z5477,(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28)⟩,⟨(R u100 Z1864 100),Z6367,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2779,Z7159,Z2779,Z2779⟩,Z3848⟩,⟨⟨(R u93 Z1076 93),Z5623,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 (R u72 Z2075 72) 100),(R Z6516 u28 28),(R u100 (R u72 Z2075 72) 100),(R u100 (R u72 Z2075 72) 100)⟩,⟨(R u113 Z2934 113),Z7330,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4348⟩,⟨⟨Z1336,Z5859,Z1336,Z1336⟩,⟨(R u109 Z2325 109),Z6766,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3268 64),(R (R Z7567 u28 28) u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩,Z4599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4648 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u27 Z1384 27) u28 28),Z5992,(R (R u27 Z1384 27) u28 28),(R (R u27 Z1384 27) u28 28)⟩,⟨(R u109 Z2412 109),(R Z6829 u28 28),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3339,(R (R Z7633 u28 28) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u72 Z329 72),Z5281,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6160,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2604 113),(R Z7039 u10 10),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3689⟩,⟨⟨(R u80 Z758 80),(R Z5513 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1946 u46 46),Z6416,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2822,(R Z7217 u10 10),Z2822,Z2822⟩,(R Z3942 u103 103)⟩,⟨⟨(R Z1145 u88 88),Z5721,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2199,Z6570,Z2199,Z2199⟩,⟨(R u124 Z3028 124),(R Z7489 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4703,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1486 93),Z6024,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2491 49),Z6891,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3460,(R Z7662 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z406,Z5309,Z406,Z406⟩,⟨(R Z1763 u106 106),(R Z6210 u10 10),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z7092,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,Z3735⟩,⟨⟨Z926,Z5555,Z926,Z926⟩,⟨Z1983,(R Z6456 u88 88),Z1983,Z1983⟩,⟨Z2847,(R (R Z7242 u10 10) u28 28),Z2847,Z2847⟩,Z4230⟩,⟨⟨Z1193,Z5749,Z1193,Z1193⟩,⟨Z2239,Z6624,Z2239,Z2239⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7509 u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5211,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6066,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2518 113),Z6950,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3564,(R Z7713 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u27 Z524 27),Z5441,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u100 Z1852 100),Z6268,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2764,Z7128,Z2764,Z2764⟩,Z3799⟩,⟨⟨(R u20 Z992 20),Z5583,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z6488 u88 88),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2872,(R Z7285 u10 10),Z2872,Z2872⟩,Z4314⟩,⟨⟨(R Z1225 u8 8),(R Z5826 u103 103),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 Z2313 109),Z6680,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3208 u128 128),Z7537,(R Z3208 u128 128),(R Z3208 u128 128)⟩,Z4538⟩⟩,⟨⟨⟨(R u72 Z276 72),Z5238,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1555 29),Z6118,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),(R Z6987 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,Z7776,Z3633,Z3633⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5483 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u100 Z1868 100),Z6380,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2783,(R (R Z7176 u10 10) u88 88),Z2783,Z2783⟩,Z3861⟩,⟨⟨Z1095,(R Z5628 u103 103),Z1095,Z1095⟩,⟨(R u45 (R u42 Z2090 42) 45),(R Z6526 u28 28),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u42 Z2963 42),(R Z7335 u88 88),(R u42 Z2963 42),(R u42 Z2963 42)⟩,Z4356⟩,⟨⟨Z1347,Z5868,Z1347,Z1347⟩,⟨(R u109 Z2358 109),Z6772,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3278 64),(R Z7571 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩,Z4606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1355,(R Z5964 u10 10),Z1355,Z1355⟩,⟨(R u45 Z2384 45),Z6799,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 (R Z3289 u60 60) 64),(R Z7582 u28 28),(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩,⟨⟨(R u72 Z289 72),Z5245,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 (R u27 Z1566 27) 29),Z6132,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u113 Z2558 113),Z7002,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3645,Z7799,Z3645,Z3645⟩⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),Z5495,(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨(R u109 Z1906 109),Z6390,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2789,(R Z7181 u10 10),Z2789,Z2789⟩,Z3876⟩,⟨⟨Z1117,Z5641,Z1117,Z1117⟩,⟨(R u42 Z2138 42),Z6538,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u124 Z2983 124),(R Z7344 u28 28),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1469 29),Z6002,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u64 Z2441 64),Z6849,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3385,(R Z7644 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z352 u103 103),(R Z5288 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6188 u10 10) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),Z7054,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3707⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5520,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1962,Z6428,Z1962,Z1962⟩,⟨(R Z2836 u103 103),(R Z7225 u10 10),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4198⟩,⟨⟨Z1154,(R Z5728 u103 103),Z1154,Z1154⟩,⟨Z2211,Z6582,Z2211,Z2211⟩,⟨(R u124 Z3080 124),Z7494,(R u124 Z3080 124),(R u124 Z3080 124)⟩,Z4428⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4714,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1491 93),Z6038,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),(R Z6901 u10 10),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R Z7673 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z447 65),Z5425,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1789 u36 36),(R Z6220 u10 10),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2714 113),Z7101,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩,⟨⟨(R Z932 u84 84),(R Z5562 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1996,(R Z6466 u88 88),Z1996,Z1996⟩,⟨Z2853,(R Z7253 u10 10),Z2853,Z2853⟩,Z4236⟩,⟨⟨(R Z1199 u88 88),(R Z5795 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6644,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7516 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4467⟩⟩,⟨⟨⟨Z139,Z5218,Z139,Z139⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6076,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2524 49),Z6963,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,Z7738,Z3574,Z3574⟩⟩,⟨⟨(R Z560 u76 76),Z5459,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u100 Z1857 100),Z6350,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2772,Z7133,Z2772,Z2772⟩,Z3817⟩,⟨⟨(R u20 Z1001 20),Z5603,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u100 Z2068 100),(R Z6502 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2890 u88 88) u128 128),Z7313,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,Z4328⟩,⟨⟨(R u93 Z1299 93),(R Z5833 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2318 109),Z6735,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3258 u128 128),Z7544,(R Z3258 u128 128),(R Z3258 u128 128)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4631 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1359,Z5978,Z1359,Z1359⟩,⟨(R u45 Z2394 45),Z6810,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,Z7599,Z3319,Z3319⟩⟩,⟨⟨Z319,Z5262,Z319,Z319⟩,⟨(R u93 Z1581 93),Z6140,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),Z7010,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3674,Z7806,Z3674,Z3674⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5501,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1925,(R Z6404 u88 88),Z1925,Z1925⟩,⟨Z2807,(R (R Z7203 u10 10) u88 88),Z2807,Z2807⟩,Z3881⟩,⟨⟨Z1121,Z5646,Z1121,Z1121⟩,⟨(R (R u42 (R Z2158 u10 10) 42) u46 46),Z6548,(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R u42 (R Z2158 u10 10) 42) u46 46)⟩,⟨(R Z2997 u106 106),Z7353,(R Z2997 u106 106),(R Z2997 u106 106)⟩,Z4379⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1474 29),Z6010,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u80 Z2468 80),Z6861,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3434,(R Z7652 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u72 Z386 72),Z5299,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6194 u10 10),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R Z7083 u88 88),Z2628,Z2628⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5537,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1971,Z6436,Z1971,Z1971⟩,⟨Z2840,(R (R Z7231 u10 10) u88 88),Z2840,Z2840⟩,Z4210⟩,⟨⟨Z1161,Z5739,Z1161,Z1161⟩,⟨Z2223,Z6606,Z2223,Z2223⟩,⟨(R u124 Z3087 124),(R Z7502 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩,(R Z4439 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4719,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1496 93),Z6052,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),(R Z6908 u10 10),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3536,(R Z7689 u28 28),Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z5430,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R Z1817 u103 103),Z6242,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2748,(R Z7110 u88 88),Z2748,Z2748⟩,Z3764⟩,⟨⟨(R u27 (R u20 Z941 20) 27),Z5573,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z2003,(R Z6474 u88 88),Z2003,Z2003⟩,⟨(R u64 Z2857 64),(R Z7267 u10 10),(R u64 Z2857 64),(R u64 Z2857 64)⟩,Z4245⟩,⟨⟨(R u20 Z1206 20),Z5807,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u124 Z2274 124),Z6658,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7524,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5224,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1528 93),Z6084,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),(R Z6973 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3613,Z7754,Z3613,Z3613⟩⟩,⟨⟨(R Z564 u91 91),(R Z5473 u103 103),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u100 Z1861 100),(R Z6358 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2776,Z7146,Z2776,Z2776⟩,Z3824⟩,⟨⟨Z1042,Z5619,Z1042,Z1042⟩,⟨(R u72 Z2072 72),(R Z6510 u28 28),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u49 Z2895 49),(R Z7321 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4338 u103 103)⟩,⟨⟨(R (R Z1330 u10 10) u28 28),Z5855,(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨(R u109 Z2322 109),(R (R Z6753 u10 10) u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,Z7554,Z3263,Z3263⟩,(R Z4590 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4643 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u27 Z1381 27) u28 28),(R Z5986 u28 28),(R (R u27 Z1381 27) u28 28),(R (R u27 Z1381 27) u28 28)⟩,⟨(R u45 Z2398 45),(R Z6821 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3333,Z7612,Z3333,Z3333⟩⟩,⟨⟨(R Z323 u8 8),Z5267,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1594 93),Z6152,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2589 49),Z7022,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3682,Z7844,Z3682,Z3682⟩⟩,⟨⟨(R u80 Z755 80),Z5508,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1940,Z6412,Z1940,Z1940⟩,⟨Z2817,(R Z7213 u10 10),Z2817,Z2817⟩,Z3886⟩,⟨⟨(R Z1142 u88 88),(R Z5717 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,Z6556,Z2189,Z2189⟩,⟨(R u27 Z3018 27),Z7371,(R u27 Z3018 27),(R u27 Z3018 27)⟩,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4695,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6018,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2479 80),Z6888,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3455,(R Z7658 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5305,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1735 u36 36),(R Z6203 u10 10),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z7088,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,Z3722⟩,⟨⟨Z883,(R Z5551 u103 103),Z883,Z883⟩,⟨Z1975,(R (R Z6450 u28 28) u88 88),Z1975,Z1975⟩,⟨Z2844,(R (R Z7236 u10 10) u88 88),Z2844,Z2844⟩,Z4220⟩,⟨⟨Z1172,Z5745,Z1172,Z1172⟩,⟨Z2236,Z6614,Z2236,Z2236⟩,⟨(R u124 Z3094 124),(R Z7506 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4732,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1500,(R Z6060 u28 28),Z1500,Z1500⟩,⟨(R u113 Z2515 113),Z6946,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3547,(R Z7705 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z5437,(R u27 (R u12 Z518 12) 27),(R u27 (R u12 Z518 12) 27)⟩,⟨(R u100 Z1849 100),Z6256,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2757,(R Z7118 u28 28),Z2757,Z2757⟩,Z3793⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5579,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2038,(R Z6482 u88 88),Z2038,Z2038⟩,⟨Z2863,(R Z7274 u10 10),Z2863,Z2863⟩,Z4250⟩,⟨⟨(R u20 Z1214 20),Z5816,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u45 Z2304 45),Z6674,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3205 u128 128),Z7532,(R Z3205 u128 128),(R Z3205 u128 128)⟩,Z4534⟩⟩,⟨⟨⟨(R u14 Z265 14),Z5233,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1535 93),(R Z6102 u10 10),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),(R Z6978 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,Z7770,Z3619,Z3619⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5479,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u100 Z1865 100),Z6368,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2780,Z7165,Z2780,Z2780⟩,Z3852⟩,⟨⟨(R u93 Z1077 93),Z5624,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u72 Z2076 72),(R Z6518 u28 28),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2942,(R (R Z7332 u28 28) u88 88),Z2942,Z2942⟩,Z4350⟩,⟨⟨Z1337,Z5862,Z1337,Z1337⟩,⟨(R u109 Z2326 109),(R Z6768 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3272 64),(R Z7568 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u27 Z1385 27) u28 28),Z5994,(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨(R u109 Z2420 109),(R Z6831 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3373,(R (R Z7635 u28 28) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u72 Z332 72),Z5283,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u80 Z1638 80),(R Z6178 u10 10),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2605 113),(R (R Z7042 u10 10) u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3690⟩,⟨⟨Z776,Z5515,Z776,Z776⟩,⟨(R Z1948 u46 46),Z6418,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2828,(R Z7219 u10 10),Z2828,Z2828⟩,Z3958⟩,⟨⟨(R Z1147 u88 88),Z5723,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2203,Z6572,Z2203,Z2203⟩,⟨(R u124 Z3030 124),(R Z7490 u28 28),(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4408⟩⟩,⟨⟨⟨Z87,Z4704,Z87,Z87⟩,⟨(R u93 Z1487 93),Z6030,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),Z6892,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3462,(R Z7663 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z434 65),Z5312,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1765,(R Z6212 u10 10),Z1765,Z1765⟩,⟨(R u124 (R u100 Z2671 100) 124),Z7093,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,Z3737⟩,⟨⟨Z927,Z5557,Z927,Z927⟩,⟨Z1984,(R Z6458 u88 88),Z1984,Z1984⟩,⟨(R u64 Z2848 64),(R (R Z7243 u10 10) u28 28),(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z4231⟩,⟨⟨(R Z1195 u88 88),Z5752,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2240,Z6632,Z2240,Z2240⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7510 u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩,Z4456⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5213,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1504 29),Z6068,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),Z6953,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3566,(R Z7719 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u27 Z531 27),Z5442,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u100 Z1853 100),Z6274,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2768,Z7129,Z2768,Z2768⟩,Z3810⟩,⟨⟨(R u20 Z993 20),Z5586,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z2054 u8 8),(R Z6494 u28 28),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2878,Z7307,Z2878,Z2878⟩,Z4316⟩,⟨⟨Z1254,(R Z5827 u103 103),Z1254,Z1254⟩,⟨(R u109 Z2314 109),Z6692,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,Z7539,Z3209,Z3209⟩,Z4539⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z5239 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1556 29),Z6120,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2554 113),Z6992,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,Z7778,Z3635,Z3635⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5484 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u100 Z1869 100),Z6382,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2784,(R (R Z7177 u10 10) u28 28),Z2784,Z2784⟩,Z3866⟩,⟨⟨Z1107,(R Z5630 u103 103),Z1107,Z1107⟩,⟨(R u109 Z2121 109),(R Z6528 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u42 Z2965 42),(R Z7336 u88 88),(R u42 Z2965 42),(R u42 Z2965 42)⟩,Z4362⟩,⟨⟨Z1348,Z5871,Z1348,Z1348⟩,⟨(R u109 Z2363 109),Z6777,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3279 64),(R Z7572 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩,Z4608⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28116 ok28116)
