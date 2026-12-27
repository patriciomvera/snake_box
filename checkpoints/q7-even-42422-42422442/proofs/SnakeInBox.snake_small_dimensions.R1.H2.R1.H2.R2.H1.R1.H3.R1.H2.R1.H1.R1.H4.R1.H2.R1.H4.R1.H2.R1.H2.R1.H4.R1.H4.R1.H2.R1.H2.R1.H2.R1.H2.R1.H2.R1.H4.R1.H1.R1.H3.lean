import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s25604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 109963377180726) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 9002749773083725561864) (lf 48933166964745) (lf 48933166964745)) (lf 9298240007368015970476)) (node (node (lf 79791760605864921497911300) (lf 16913031292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189365801) (lf 8264925065921484406828) (lf 26941189365801) (lf 26941189365801)) (node (lf 16175079629) (lf 1153012775078117412) (lf 16175079629) (lf 16175079629)) (lf 1144050110474928310)) (node (node (lf 9346855575561) (lf 1144009971319988270) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 137998104920076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1108004263508508720) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3482023)) (node (node (lf 4362313745) (lf 138548129792016) (lf 4362313745) (lf 4362313745)) (node (lf 12685058221) (lf 138001997414448) (lf 12685058221) (lf 12685058221)) (lf 16443580645) (lf 3227973))) (node (node (node (lf 1597579) (lf 878307490117713936) (lf 1597579) (lf 1597579)) (node (lf 1044936279962452104) (lf 123158724870216) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638012101) (lf 8560262102494514708488) (lf 15638012101) (lf 15638012101)) (lf 16040911023)) (node (node (lf 909820592747806859) (lf 918820090991370268) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 62125695639569) (lf 8855256906177794457646) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832836757) (lf 8560262117887677497380) (lf 14832836757) (lf 14832836757)) (lf 1693417238545760312)) (node (node (lf 1204243) (lf 900825483422752832) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 1130537656418992142) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 7969885253729721565240) (lf 16980386013) (lf 16980386013)) (lf 3457297)) (node (node (lf 88255274414894044026257412) (lf 98966515908636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 1130537659237564472) (lf 17114341567) (lf 17114341567)) (lf 7986798663) (lf 3424599))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 139654083887216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124504285601153036) (lf 7969876222341210996748) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 17248952559)) (node (node (lf 95117487743109) (lf 918841537642201128) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 9371909859828724056118) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 8707691956389057855526) (lf 65426915254295) (lf 65426915254295)) (lf 9335178535360133824700)) (node (node (lf 12147925139) (lf 963880282359513160) (lf 12147925139) (lf 12147925139)) (node (lf 499755) (lf 137998776008726) (lf 499755) (lf 499755)) (node (lf 140752589652184) (lf 1153051260133146692) (lf 140752589652184) (lf 140752589652184)) (lf 3227943)) (node (node (lf 88858040197222780681601030) (lf 131952670539816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441922748) (lf 1130537660177088582) (lf 140750441922748) (lf 140750441922748)) (lf 7584161893) (lf 3211625))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060943) (lf 9371720700947792756776) (lf 61026184060943) (lf 61026184060943)) (node (lf 1958031) (lf 8560181040999756775438) (lf 1958031) (lf 1958031)) (lf 1135041812513980596)) (node (node (lf 1215980696489771014) (lf 1080958479508570156) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 134702322458773) (lf 1130493675550572552) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270018969750) (lf 882806686598234160) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304224686273)) (node (node (lf 237595) (lf 1080987068958376032) (lf 237595) (lf 237595)) (node (lf 1126004373065187498) (lf 1130537657895387172) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925283) (lf 9076870070726705397868) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 57727112241189) (lf 109962840309806) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495621) (lf 1108015258624950299) (lf 13490495621) (lf 13490495621)) (lf 1941613) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 10939924496) (lf 155659) (lf 155659)) (node (lf 101716168335497) (lf 131953610063926) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 9002758780282980319240) (lf 57729259970569) (lf 57729259970569)) (lf 62129856929839)) (node (node (lf 110512261177481) (lf 756694358065217564) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416622121) (lf 7896017206044386557996) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101141137) (lf 1062939679261065252) (lf 15101141137) (lf 15101141137)) (lf 7986913337)) (node (node (lf 26939175854089) (lf 900827139937992756) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669479) (lf 1130522263121756172) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 1099008059235991600) (lf 1728715) (lf 1728715)) (lf 3211529)) (node (node (lf 158333969596432) (lf 7379454313390888255504) (lf 158333969596432) (lf 158333969596432)) (node (lf 16980091053) (lf 129750627352624) (lf 16980091053) (lf 16980091053)) (lf 15906676933) (lf 3211591))) (node (node (node (lf 1089541) (lf 1008895936393117712) (lf 1089541) (lf 1089541)) (node (lf 7181033515) (lf 123158993305676) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 1153002877862707212) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946225)) (node (node (lf 42333143965709) (lf 1080949679992627228) (lf 42333143965709) (lf 42333143965709)) (node (lf 91882494582086001678942224) (lf 8265006131814288850990) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16443482309) (lf 1153051257985663012) (lf 16443482309) (lf 16443482309)) (lf 2089211)) (node (node (lf 12013707411) (lf 963877535526600768) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 1130494775867523092) (lf 3825639465) (lf 3825639465)) (node (lf 1810589) (lf 9003074058645175894072) (lf 1810589) (lf 1810589)) (lf 3277079)) (node (node (lf 125906229469349) (lf 112160655638556) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564847) (lf 972885277557686299) (lf 1564847) (lf 1564847)) (lf 16577798375) (lf 3440987))) (node (node (node (lf 13221601413) (lf 11678277678) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 7084333436405832597532) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480325) (lf 8560262104693537964044) (lf 15906480325) (lf 15906480325)) (lf 17248952553)) (node (node (lf 95118293049477) (lf 1134999476013858856) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 8855401031261475225664) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 7969876236634862157862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14093884496544902398014)) (node (node (lf 12147925125) (lf 1144024267454660680) (lf 12147925125) (lf 12147925125)) (node (lf 417835) (lf 1130534358420930582) (lf 417835) (lf 417835)) (node (lf 843843) (lf 1153040265150922822) (lf 843843) (lf 843843)) (lf 3375405)) (node (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 1130533263338471512) (lf 581699) (lf 581699)) (lf 132506789404841) (lf 3244397))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 6715425583125804515368) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679561) (lf 1062930883168043028) (lf 1679561) (lf 1679561)) (lf 7986896951)) (node (node (lf 9731956875) (lf 1144008874291871788) (lf 9731956875) (lf 9731956875)) (node (lf 9002839869819446395028) (lf 1130511267736879112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 140749836845104) (lf 6510288983) (lf 6510288983)) (lf 1157564759124345024)) (node (node (lf 1946329101) (lf 85771570872336) (lf 1946329101) (lf 1946329101)) (node (lf 4362575901) (lf 1130504672680280102) (lf 4362575901) (lf 4362575901)) (lf 8929278100447367282850) (lf 3359035)) (node (node (lf 31338833174537) (lf 131953073193006) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 1130537662861443182) (lf 1630279) (lf 1630279)) (lf 62129722466349) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 878287698908119056) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 112163071557696) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 140746615554056) (lf 128106595147973) (lf 128106595147973)) (lf 132507192090799)) (node (node (lf 900812293645844612) (lf 783712101566103580) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446959) (lf 8265042159511796252716) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761491) (lf 7305739405685070168100) (lf 1761491) (lf 1761491)) (lf 7852597337)) (node (node (lf 3288473613) (lf 1144013269854871604) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 140754333827084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 140753461166128) (lf 1810525) (lf 1810525)) (lf 3195149)) (node (node (lf 1368227) (lf 6641602564839673528336) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 138005219033136) (lf 4362592303) (lf 4362592303)) (lf 15369543845) (lf 3342663))) (node (node (node (lf 4630585349) (lf 1144003925214478352) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 123159664394326) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 8707610877302113878028) (lf 128107668906121) (lf 128107668906121)) (lf 1657386792662171696)) (node (node (lf 81000833945388945089052676) (lf 1135014318951071772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 8855446057362144362542) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854691476) (lf 972868784883105830) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 14020088513050675347548)) (node (node (lf 1220629) (lf 1080969471201927232) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 1130512368053829652) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338135) (lf 8560181070686570725444) (lf 6510338135) (lf 6510338135)) (lf 3178789)) (node (node (lf 8412526040113757855906) (lf 138548935098396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575929) (lf 1130534361507938372) (lf 4362575929) (lf 4362575929)) (lf 16040911047) (lf 3440993))) (node (node (node (lf 1105927) (lf 12080144436) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674252) (lf 7527136358968959959068) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906480269) (lf 1153051256375050252) (lf 15906480269) (lf 15906480269)) (lf 16443662515)) (node (node (lf 6346382602072256233604) (lf 810742501865848876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987297813) (lf 8855401035659521736776) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 8560181054193896308774) (lf 135804250415303) (lf 135804250415303)) (lf 1153061709118554302)) (node (node (lf 10256777044238822162438) (lf 1080976073842098252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 137999715532836) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 1153052359779008582) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 6715398561535624495238) (lf 117659287601196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 140754334449752) (lf 1630403) (lf 1630403)) (lf 1080992019110461608) (lf 3244399))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 7379517376979811090472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1843401) (lf 7305658333195195957270) (lf 1843401) (lf 1843401)) (lf 69826975260759)) (node (node (lf 11745239183) (lf 864786790463569966) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 1130533257969762312) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384969) (lf 1062957271447273520) (lf 14564384969) (lf 14564384969)) (lf 3162371)) (node (node (lf 120958896808084) (lf 98965710602256) (lf 120958896808084) (lf 120958896808084)) (node (lf 8389107765) (lf 1130531060959739942) (lf 8389107765) (lf 8389107765)) (lf 7047258181) (lf 3350935)) (node (node (lf 26940786647049) (lf 105565196386356) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736550504384708614) (lf 140754334679156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 132507057823917) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 810737552788455440) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468516) (lf 138551351017536) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906183) (lf 1153029265873731592) (lf 128107668906183) (lf 128107668906183)) (lf 16175194287)) (node (node (lf 9597722763) (lf 864776894858919964) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605713) (lf 7379517380278345973806) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564352149) (lf 1153029267752779812) (lf 14564352149) (lf 14564352149)) (lf 1693418338862825560)) (node (node (lf 9731956877) (lf 900827140072210486) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 1130512367651176462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 8560172056890246201400) (lf 8389369933) (lf 8389369933)) (lf 3162383)) (node (node (lf 29140078370853) (lf 8855337954478412857360) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 1130522266074546232) (lf 8523341871) (lf 8523341871)) (lf 7047274567) (lf 3457357))) (node (node (node (lf 4630683653) (lf 10940022812) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 131956428636256) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 1098955282677366796) (lf 1663115) (lf 1663115)) (lf 141303419363565)) (node (node (lf 95117487743115) (lf 900812289282998307) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170899) (lf 7896107283534492270646) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 140748628820006) (lf 1761367) (lf 1761367)) (lf 141304224719085)) (node (node (lf 1243022085866012676) (lf 1144019869408149568) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105565532897448) (lf 1130534358286712852) (lf 105565532897448) (lf 105565532897448)) (node (lf 1585320401457348696) (lf 8781623064364780814404) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309861)) (node (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 1130522267014070342) (lf 141300197728441) (lf 141300197728441)) (lf 15503777959) (lf 3195235))) (node (node (node (lf 4764803079) (lf 12886237248) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 9298167905236374257692) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663175) (lf 7305793436785970806798) (lf 1663175) (lf 1663175)) (lf 8389566579)) (node (node (lf 7527046286980775231620) (lf 900827139401121836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 9371954913417183887446) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 1153040263003439142) (lf 135804116066455) (lf 135804116066455)) (lf 141304359002305)) (node (node (lf 14429642887) (lf 1080981565829988419) (lf 14429642887) (lf 14429642887)) (node (lf 2056383) (lf 1130522264732368932) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 9076861052532334362712) (lf 1892547) (lf 1892547)) (lf 3244337)) (node (node (lf 1384489) (lf 139649520484396) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 1130538761970434152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1080992018976014504) (lf 3408241))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 7896107275837910876200) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843345) (lf 6789149506826970382372) (lf 1843345) (lf 1843345)) (lf 1144050111280365782)) (node (node (lf 11745222791) (lf 1080959579020197934) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258023) (lf 140754333794312) (lf 65424633258023) (lf 65424633258023)) (node (lf 761883) (lf 140750776483888) (lf 761883) (lf 761883)) (lf 3260675)) (node (node (lf 1228942) (lf 112159850332176) (lf 1228942) (lf 1228942)) (node (lf 12953559221) (lf 1130538757541249062) (lf 12953559221) (lf 12953559221)) (lf 7852564549) (lf 3522881)) (node (node (lf 57727112224777) (lf 131953475846196) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964805) (lf 6124994647185017716744) (lf 48933166964805) (lf 48933166964805)) (lf 139104127393965) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 101716168335525) (lf 112162400469046) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 747672308155727880) (lf 57729259986953) (lf 57729259986953)) (lf 9298226494919463764140)) (node (node (lf 9740205152082650513412) (lf 17046986878) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737416622125) (lf 8855220876281263800364) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101173905) (lf 828752495148138532) (lf 15101173905) (lf 15101173905)) (lf 9372058511608756486326)) (node (node (lf 1140973581) (lf 864790095440904244) (lf 1140973581) (lf 1140973581)) (node (lf 93696104703966975552176150) (lf 1130504670935449612) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810643) (lf 140751984590896) (lf 1810643) (lf 1810643)) (lf 3514795)) (node (node (lf 6509797393) (lf 139647641436176) (lf 6509797393) (lf 6509797393)) (node (lf 12685058205) (lf 138003205521456) (lf 12685058205) (lf 12685058205)) (lf 15638241477) (lf 3293509))) (node (node (node (lf 1335443) (lf 900827137522073616) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 1153040260990173192) (lf 13490495625) (lf 13490495625)) (lf 9372026984762366017710)) (node (node (lf 1155085) (lf 918841536836894748) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 9371765740242601426990) (lf 62126769446929) (lf 62126769446929)) (node (lf 16443449541) (lf 1153040262869221412) (lf 16443449541) (lf 16443449541)) (lf 1024123)) (node (node (lf 1543675923) (lf 918839888039215168) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 1130538755930636302) (lf 4362543159) (lf 4362543159)) (node (lf 15101304989) (lf 8560181064089500958776) (lf 15101304989) (lf 15101304989)) (lf 3424531)) (node (node (lf 99517413531813) (lf 100066027552796) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 1130538758749208632) (lf 12819292335) (lf 12819292335)) (lf 7986798631) (lf 3490135))) (node (node (node (lf 13221568645) (lf 11544059948) (lf 13221568645) (lf 13221568645)) (node (lf 90673421184014633310388236) (lf 139654889193596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939107644646129676) (lf 8560172032700990390284) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 141303419347177)) (node (node (lf 95118293082253) (lf 1008898686447255592) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 9371954895824997842998) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 9002839861568947552294) (lf 65426780905495) (lf 65426780905495)) (lf 2089087)) (node (node (lf 99516339626117) (lf 963880284506996808) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 1130504671606538262) (lf 516147) (lf 516147)) (node (lf 843877) (lf 8560262136579375169606) (lf 843877) (lf 843877)) (lf 3260711)) (node (node (lf 88859811120685952419553314) (lf 138549740404776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140750441922744) (lf 1130538759688732742) (lf 140750441922744) (lf 140750441922744)) (lf 7584161865) (lf 3309929))) (node (node (node (lf 4764917767) (lf 13691543628) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 6715398561528040243240) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681671) (lf 8560262105793049591822) (lf 16040681671) (lf 16040681671)) (lf 2023543)) (node (node (lf 9961448974183116652550) (lf 1080971124496269356) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 1130494775062216712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 891813885987192880) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224555201)) (node (node (lf 221203) (lf 1135030264486920288) (lf 221203) (lf 221203)) (node (lf 1548349) (lf 1130538757407031332) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1153052362329145452) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 31339370061863) (lf 112161863598126) (lf 31339370061863) (lf 31339370061863)) (node (lf 15369609413) (lf 1108015258960576620) (lf 15369609413) (lf 15369609413)) (lf 68726792478765) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9664225296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 138550679928886) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 1044909887320358920) (lf 57730333745161) (lf 57730333745161)) (lf 62129856897071)) (node (node (lf 756683911430455428) (lf 774708756574732316) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189333009) (lf 7379517379178834346028) (lf 26941189333009) (lf 26941189333009)) (node (lf 16174882961) (lf 1098968476816900132) (lf 16174882961) (lf 16174882961)) (lf 7986815065)) (node (node (lf 3288473615) (lf 963877534721294388) (lf 3288473615) (lf 3288473615)) (node (lf 135802102669463) (lf 1130531059214909452) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056403) (lf 1108015258624950320) (lf 2056403) (lf 2056403)) (lf 3293449)) (node (node (lf 303139) (lf 7895963147455695224848) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 138004547862576) (lf 16980091037) (lf 16980091037)) (lf 15906676901) (lf 3227975))) (node (node (node (lf 872488965) (lf 1080953530431176720) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 131955086458956) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 738667307924226060) (lf 15638143177) (lf 15638143177)) (lf 62129856913457)) (node (node (lf 42334217707533) (lf 1080971123422527516) (lf 42334217707533) (lf 42334217707533)) (node (lf 91882494649641645491191824) (lf 8855337970971087274030) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16443285653) (lf 1153055656032239652) (lf 16443285653) (lf 16443285653)) (lf 2056435)) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 137998641790996) (lf 4362543145) (lf 4362543145)) (node (lf 16980353229) (lf 9076861034940148318264) (lf 16980353229) (lf 16980353229)) (lf 3391773)) (node (node (lf 99517413499013) (lf 117658213859356) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 1130522266879852612) (lf 17114325167) (lf 17114325167)) (lf 15638257863) (lf 3318163))) (node (node (node (lf 11074183301) (lf 11677491246) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 7895990175650529263644) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758931085) (lf 8781713105571002810380) (lf 13758931085) (lf 13758931085)) (lf 1153054011731837160)) (node (node (lf 112710479093893) (lf 1135014319756378152) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 9371909865326282195008) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 8560172046994641551398) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 14093884496544365527102)) (node (node (lf 810733704834072708) (lf 1144024269602144328) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558540946620442) (lf 1130538756467507222) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 106994141370981130044981282) (lf 1153049061244076102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391789)) (node (node (lf 127004935774343) (lf 105564659515436) (lf 127004935774343) (lf 127004935774343)) (node (lf 614467) (lf 1130534362850115672) (lf 614467) (lf 614467)) (lf 128108608430249) (lf 3309933))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 7084360464600666636328) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1843405) (lf 8560262109091584475156) (lf 1843405) (lf 1843405)) (lf 8523800663)) (node (node (lf 9731956871) (lf 1144008871808360492) (lf 9731956871) (lf 9731956871)) (node (lf 9002857884217955877012) (lf 1130512367248523272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 891820483057057840) (lf 5973401673) (lf 5973401673)) (lf 1157564759124213952)) (node (node (lf 85837127663780156267462668) (lf 92368640737296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 1130511269750145062) (lf 8389140541) (lf 8389140541)) (lf 1876069) (lf 3391803)) (node (node (lf 57728185999399) (lf 138550143057966) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027664485213765386246) (lf 1130538762373087342) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 68726792233005) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 756694357259911184) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 117660629778496) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 7305793433487435923464) (lf 110514274869385) (lf 110514274869385)) (lf 132507192058031)) (node (node (lf 900812294115631238) (lf 810737553593761820) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 62125695688721) (lf 9371846803936382615596) (lf 62125695688721) (lf 62125695688721)) (node (lf 1990867) (lf 8560118002699601379364) (lf 1990867) (lf 1990867)) (lf 7852597305)) (node (node (lf 3288473609) (lf 1144021519816441908) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 1130494775464869902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 140753863868464) (lf 6510321741) (lf 6510321741)) (lf 3244301)) (node (node (lf 1400995) (lf 7379472327789397770256) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 17181925424) (lf 8523358271) (lf 8523358271)) (lf 1892455) (lf 3424585))) (node (node (node (lf 2483134469) (lf 1143993478645571600) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 972854491231944716) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1657386792662138928)) (node (node (lf 81000834017446539126980612) (lf 1144000075715338268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691405331) (lf 9371954891426951331886) (lf 3691405331) (lf 3691405331)) (node (lf 1098997070428668052) (lf 1044926379994775590) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 14020088513050675347516)) (node (node (lf 29139004465171) (lf 1080971125838446656) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288703145) (lf 1130522263658627092) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523620447) (lf 1153030369411907652) (lf 8523620447) (lf 8523620447)) (lf 3195173)) (node (node (lf 8412490009117514285188) (lf 139648446742556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362543153) (lf 1130537660042870852) (lf 4362543153) (lf 4362543153)) (lf 16040911015) (lf 3490145))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 8855301932278463594524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 9076545759876487626766) (lf 130305886822541) (lf 130305886822541)) (lf 16577880275)) (node (node (lf 7526974222789667537028) (lf 819749701120606252) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593337380) (lf 9298122893429356281928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 1153030367398641702) (lf 119311441649815) (lf 119311441649815)) (lf 1148555360443678910)) (node (node (lf 12282159251) (lf 1135019267223158860) (lf 12282159251) (lf 12282159251)) (node (lf 2056381) (lf 1130504672546062372) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 8707908156658962727000) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 8486285992611741450374) (lf 123156845821996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 1130533264412213352) (lf 1663171) (lf 1663171)) (lf 8855486620552901755048) (lf 3285391))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 7896026211044618059816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1974473) (lf 140747555078166) (lf 1974473) (lf 1974473)) (lf 69826975031351)) (node (node (lf 11745222795) (lf 878307492130979886) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 1130534357481406472) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272265) (lf 140750642249776) (lf 15101272265) (lf 15101272265)) (lf 3187075)) (node (node (lf 120958896808076) (lf 100065222246416) (lf 120958896808076) (lf 120958896808076)) (node (lf 4094009373) (lf 1130533259983028262) (lf 4094009373) (lf 4094009373)) (lf 7047258149) (lf 3375425)) (node (node (lf 57727649128485) (lf 112162266251316) (lf 57727649128485) (lf 57727649128485)) (node (lf 118210990497927) (lf 140754334695542) (lf 118210990497927) (lf 118210990497927)) (lf 139104396091597) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 819744752043212816) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 139650862661696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502125705) (lf 7969885227341442498568) (lf 119310502125705) (lf 119310502125705)) (lf 17114718443)) (node (node (lf 11476770955) (lf 900805692213452828) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446957) (lf 7527091332868290822190) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443400389) (lf 7969885242734605287460) (lf 16443400389) (lf 16443400389)) (lf 1693418338862825528)) (node (node (lf 9731956873) (lf 963877534855512118) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 1130522263255973902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 8707746009480191049784) (lf 6241755165) (lf 6241755165)) (lf 3211535)) (node (node (lf 88253503491431971867082756) (lf 92369446043676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575607) (lf 1130531062167699512) (lf 12953575607) (lf 12953575607)) (lf 7047274535) (lf 3490125))) (node (node (node (lf 4630814725) (lf 10469531676) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 138553498501216) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 140746883989516) (lf 1679437) (lf 1679437)) (lf 16175194349)) (node (node (lf 95118293049483) (lf 900812295390167080) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308936883) (lf 9298059833138968330294) (lf 16308936883) (lf 16308936883)) (node (lf 48934106587207) (lf 7231952430489609371686) (lf 48934106587207) (lf 48934106587207)) (lf 141304224653533)) (node (node (lf 1243022086335799300) (lf 1144019866924638272) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 105565532881064) (lf 1130537656821645332) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101305049) (lf 1153040265016705092) (lf 15101305049) (lf 15101305049)) (lf 3326245)) (node (node (lf 30239724216359) (lf 109962437656616) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115624304824) (lf 1130531063107223622) (lf 106115624304824) (lf 106115624304824)) (lf 9076870068535266164902) (lf 3309923))) (node (node (node (lf 1543626759) (lf 12885450816) (lf 1543626759) (lf 1543626759)) (node (lf 34637904994343) (lf 6641602578033813061672) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663119) (lf 7969876223440722624526) (lf 1663119) (lf 1663119)) (lf 8389566565)) (node (node (lf 7527046286980976582788) (lf 918828892922937388) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716973625493) (lf 1130480481410842632) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 1153049059096592422) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 141304358904001)) (node (node (lf 14429905047) (lf 1135024762163740739) (lf 14429905047) (lf 14429905047)) (node (lf 1466539) (lf 1130531060825522212) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 1153051261475323992) (lf 1892515) (lf 1892515)) (lf 3309873)) (node (node (lf 26940786663461) (lf 98967723868206) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940559313576148996) (lf 140754334580840) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449976939) (lf 3457393))) (node (node (node (lf 1122313) (lf 16912449571) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 8855337967672552390696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1974417) (lf 7969741127546529169444) (lf 1974417) (lf 1974417)) (lf 1144050111280365750)) (node (node (lf 1171591) (lf 1080959575597277230) (lf 1171591) (lf 1171591)) (node (lf 65424633159703) (lf 1130484879725854732) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 1044953867785797680) (lf 778315) (lf 778315)) (lf 3293443)) (node (node (lf 1556630) (lf 117657408552976) (lf 1556630) (lf 1556630)) (node (lf 12953559213) (lf 140754334040102) (lf 12953559213) (lf 12953559213)) (lf 7852564517) (lf 3547567)) (node (node (lf 31339370061833) (lf 138550545711156) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259987013) (lf 7305586267904576503816) (lf 57729259987013) (lf 57729259987013)) (lf 9298240007368016167116) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 92919941079177) (lf 117659958689846) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745221) (lf 7305658325498614562824) (lf 57730333745221) (lf 57730333745221)) (lf 9298240007367613317292)) (node (node (lf 9740205152083120300038) (lf 17046683715) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941189365777) (lf 9371729710346070769708) (lf 26941189365777) (lf 26941189365777)) (node (lf 16174915729) (lf 972867685371478052) (lf 16174915729) (lf 16174915729)) (lf 7986913385)) (node (node (lf 26939175854093) (lf 864790088998453300) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 1130511268005314572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810635) (lf 1062977062656868400) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 6510092317) (lf 6346382602065745772560) (lf 6510092317) (lf 6510092317)) (node (lf 16980091061) (lf 138004279394352) (lf 16980091061) (lf 16980091061)) (lf 15638241445) (lf 3342661))) (node (node (node (lf 1597587) (lf 918813493921603600) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 139651399532616) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 9076861008551869251592) (lf 128107668906181) (lf 128107668906181)) (lf 1974385)) (node (node (lf 24740957888523) (lf 963856087936163868) (lf 24740957888523) (lf 24740957888523)) (node (lf 91880723694654925561987088) (lf 7379562416274619760686) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564237461) (lf 1153049058962374692) (lf 14564237461) (lf 14564237461)) (lf 1040507)) (node (node (lf 82814444134824463330082835) (lf 918839882200670272) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825655849) (lf 140754333843470) (lf 3825655849) (lf 3825655849)) (node (lf 1810637) (lf 1153030368606601272) (lf 1810637) (lf 1810637)) (lf 3195157)) (node (node (lf 95119098552453) (lf 105563585773596) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564855) (lf 140754334187576) (lf 1564855) (lf 1564855)) (lf 6912794663) (lf 3359067))) (node (node (node (lf 10000375941) (lf 11543273516) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 8264916049926136627228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980293) (lf 7969885229540465754124) (lf 13758980293) (lf 13758980293)) (lf 16175177961)) (node (node (lf 112710479126669) (lf 1080956280485314600) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579237) (lf 9371846814931498893376) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151174) (lf 9076626837863919976486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14093884496544902529118)) (node (node (lf 10537312389) (lf 1080973874818842696) (lf 10537312389) (lf 10537312389)) (node (lf 516139) (lf 1130522263792844822) (lf 516139) (lf 516139)) (node (lf 876645) (lf 8707836089169320017990) (lf 876645) (lf 876645)) (lf 3309863)) (node (node (lf 88859811084653856798556166) (lf 95669054717996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441906360) (lf 140754334302278) (lf 140750441906360) (lf 140750441906360)) (lf 7584161833) (lf 3342697))) (node (node (node (lf 4765048839) (lf 13690830915) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 7379481348182792060968) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040648847) (lf 1153040261392826382) (lf 16040648847) (lf 16040648847)) (lf 8523800691)) (node (node (lf 1215997189231337482) (lf 1135001675037114412) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 9002857885867424759972) (lf 137997836484616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 972878680487821360) (lf 1777753) (lf 1777753)) (lf 141303419248833)) (node (node (lf 221195) (lf 1135039058432458864) (lf 221195) (lf 221195)) (node (lf 4362575925) (lf 140754334023716) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 9076897092324469669996) (lf 1990819) (lf 1990819)) (lf 3473719)) (node (node (lf 26940786663433) (lf 117659421818926) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931077) (lf 1130538762238869612) (lf 13758931077) (lf 13758931077)) (lf 68727060930637) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 139650191573046) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532526851584983048) (lf 1062924286098276360) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 69826572574767)) (node (node (lf 900799099506311300) (lf 878296495806578716) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695688745) (lf 7896026213243641315372) (lf 62125695688745) (lf 62125695688745)) (node (lf 16175079569) (lf 140748494602276) (lf 16175079569) (lf 16175079569)) (lf 7986815033)) (node (node (lf 1140957193) (lf 1008905283517022260) (lf 1140957193) (lf 1140957193)) (node (lf 135801968418967) (lf 1130533258238197772) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 140753326932016) (lf 2056395) (lf 2056395)) (lf 3326217)) (node (node (lf 319523) (lf 8855193839290336739344) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 138004682096688) (lf 1564735) (lf 1564735)) (lf 16443547845) (lf 3260743))) (node (node (node (lf 1409359877) (lf 1080971122617221136) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 138552156323916) (lf 11611234443) (lf 11611234443)) (node (lf 14564270217) (lf 9002749775282748817420) (lf 14564270217) (lf 14564270217)) (lf 62129722695729)) (node (node (lf 42334217805837) (lf 1134996726765027356) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491159056) (lf 8855401021365870575662) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098999269854691524) (lf 1153056755543883812) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2056427)) (node (node (lf 14161207443) (lf 1008913531800387648) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 1130504671472320532) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832738461) (lf 1153056756886061112) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 125906229502117) (lf 123155772080156) (lf 125906229502117) (lf 125906229502117)) (node (lf 2089151) (lf 1130531062973005892) (lf 2089151) (lf 2089151)) (lf 15638257831) (lf 3375457))) (node (node (node (lf 13221666949) (lf 13087653934) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674276) (lf 8855220867485170778140) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906611405) (lf 9003074034455920082956) (lf 15906611405) (lf 15906611405)) (lf 7986913395)) (node (node (lf 112711552835717) (lf 783720904101576748) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 8855446067257749012544) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 1153029267886997542) (lf 119311441748167) (lf 119311441748167)) (lf 141304358953199)) (node (node (lf 1237015) (lf 1008918479804039244) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 140754333909014) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 9076861042636729712710) (lf 1892581) (lf 1892581)) (lf 3440941)) (node (node (lf 100617059360903) (lf 109962706092076) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 1130537661385048152) (lf 680003) (lf 680003)) (lf 132506789159081) (lf 3162479))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 7379508369780556333096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1974477) (lf 9076861015148939018260) (lf 1974477) (lf 1974477)) (lf 8523800631)) (node (node (lf 11745239183) (lf 819750800632234030) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424645268) (lf 1130522262853320712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 972885277557686320) (lf 6510288969) (lf 6510288969)) (lf 1157564758318907584)) (node (node (lf 103364630315148) (lf 94567664025616) (lf 103364630315148) (lf 103364630315148)) (node (lf 4094074925) (lf 1130512369261789222) (lf 4094074925) (lf 4094074925)) (lf 7315726437) (lf 3440955)) (node (node (lf 57727112241161) (lf 139649654702126) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736542807803314182) (lf 140754334629998) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 110016382146554406048989228) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 774708755769425936) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 123158187999296) (lf 128105521160329) (lf 128105521160329)) (node (lf 14564270279) (lf 7969876220142187741192) (lf 14564270279) (lf 14564270279)) (lf 17114734831)) (node (node (lf 900812294115631236) (lf 819740898585133084) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 35737416605737) (lf 8855446056262632734764) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 7305793448880598712356) (lf 1728659) (lf 1728659)) (lf 7852466233)) (node (node (lf 10035244958226898321416) (lf 864791194952532022) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9076653869361651925142) (lf 1130504671069667342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 140753998102576) (lf 8389402717) (lf 8389402717)) (lf 3260685)) (node (node (lf 1466531) (lf 7379562399781945344016) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 1130511270958104632) (lf 4228309039) (lf 4228309039)) (lf 7449944167) (lf 3391821))) (node (node (node (lf 4630618117) (lf 1144021517400522768) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 138552827412566) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679563) (lf 1062926485121531916) (lf 1679563) (lf 1679563)) (lf 1657386792527921200)) (node (node (lf 81000834017453136398098436) (lf 774711505823563816) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7717969971) (lf 9298239972726016966702) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269451923604) (lf 1062940778772693030) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 14020088513050675216444)) (node (node (lf 29139004465157) (lf 1135012670153392192) (lf 29139004465157) (lf 29139004465157)) (node (lf 105565532897460) (lf 1130531059751780372) (lf 105565532897460) (lf 105565532897460)) (node (lf 8523604055) (lf 8560262135479863541828) (lf 8523604055) (lf 8523604055)) (lf 3227941)) (node (node (lf 8412526037914533249156) (lf 94569274638376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238779568176) (lf 1130538759554515012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16577781959) (lf 3514795))) (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763625100) (lf 9371810766343270563868) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629901) (lf 1062927584633159694) (lf 130306960629901) (lf 130306960629901)) (lf 16577880243)) (node (node (lf 7527046280383705464964) (lf 864785697394393132) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 9371909869724328706120) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 8560262118987189125158) (lf 135804250415255) (lf 135804250415255)) (lf 141304359002353)) (node (node (lf 14429642899) (lf 1135019264605519939) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 1130511269615927332) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 8781695132953935151192) (lf 1925351) (lf 1925351)) (lf 3178801)) (node (node (lf 8486322021408760414342) (lf 131952938975276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728707) (lf 1130534363923857512) (lf 1728707) (lf 1728707)) (lf 1049465172316979368) (lf 3342703))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 7379562412976084877352) (lf 131403384971407) (lf 131403384971407)) (node (lf 1646737) (lf 9076861016248450646038) (lf 1646737) (lf 1646737)) (lf 140204310421687)) (node (node (lf 1171595) (lf 900827139535339566) (lf 1171595) (lf 1171595)) (node (lf 65424767508519) (lf 1130537656016338952) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687688) (lf 972886377069330480) (lf 123159866687688) (lf 123159866687688)) (lf 3195139)) (node (node (lf 990895282651824268) (lf 105562780467216) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8389107757) (lf 1130534359494672422) (lf 8389107757) (lf 8389107757)) (lf 7315693637) (lf 3408193)) (node (node (lf 31338833158153) (lf 117659824472116) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 630578717843881992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104396091565) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 864780748316999696) (lf 1204363) (lf 1204363)) (node (lf 8560118005452542083208) (lf 112163608428616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 8560181037701221892104) (lf 128106595147913) (lf 128106595147913)) (lf 140203773485231)) (node (node (lf 13624254603) (lf 900827138327379996) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672337) (lf 7896026214343152943150) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832836805) (lf 8560181053094384680996) (lf 14832836805) (lf 14832836805)) (lf 1693418338862694456)) (node (node (lf 9731940489) (lf 1144014369366499382) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 1130531059349127182) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 9002893914660080746552) (lf 8389369885) (lf 8389369885)) (lf 3244303)) (node (node (lf 88255274378863047984037892) (lf 94568469331996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 1130533261190987832) (lf 12953575599) (lf 12953575599)) (lf 7449927751) (lf 3359063))) (node (node (node (lf 9463472261) (lf 13087506460) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 139653010145376) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 7231952416195958210572) (lf 59928551661581) (lf 59928551661581)) (lf 141303419363561)) (node (node (lf 112710479093899) (lf 900827139132686376) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388627) (lf 9371846809433940754486) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 7969822193439333613606) (lf 65426915254343) (lf 65426915254343)) (lf 9445872513900345000124)) (node (node (lf 99516339626131) (lf 1144021520621748288) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 140754333892628) (lf 516157) (lf 516157)) (node (lf 17248821469) (lf 1153049061109858372) (lf 17248821469) (lf 17248821469)) (lf 3162407)) (node (node (lf 30239724199943) (lf 112161460944936) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151800) (lf 1130533262130511942) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1908841) (lf 3342691))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 7379472340983537303592) (lf 26941189316623) (lf 26941189316623)) (node (lf 1958087) (lf 8560172033800502018062) (lf 1958087) (lf 1958087)) (lf 8389566517)) (node (node (lf 1171471) (lf 918841537910636588) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1130484879457419272) (lf 134702591025317) (lf 134702591025317)) (node (lf 972895731106496662) (lf 9076861025044543668262) (lf 972895731106496662) (lf 972895731106496662)) (lf 141304358772929)) (node (node (lf 118209782145159) (lf 1144031961552699459) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056371) (lf 1130533259848810532) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1153052360986968152) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 31338833174565) (lf 100067235512366) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940561512599404548) (lf 1130534364192292972) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040960235) (lf 3482023))) (node (node (node (lf 9740061023700435124228) (lf 16912769148) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176664260774) (lf 9371846801737359360040) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101173961) (lf 8560036937906308562980) (lf 15101173961) (lf 15101173961)) (lf 1144050111280234678)) (node (node (lf 1433743) (lf 1080971124630487086) (lf 1433743) (lf 1433743)) (node (lf 93694038668630720082395158) (lf 1130493675819008012) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778267) (lf 1062968266563715120) (lf 778267) (lf 778267)) (lf 3350935)) (node (node (lf 1556622) (lf 123154966773776) (lf 1556622) (lf 1556622)) (node (lf 12953559197) (lf 138001057775664) (lf 12953559197) (lf 12953559197)) (lf 6778560549) (lf 3178821)) (node (node (lf 57728186064937) (lf 139650057355316) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 738665108900970504) (lf 40136939708425) (lf 40136939708425)) (lf 9298240007368016167084) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 128104447402149) (lf 123157516910646) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166948361) (lf 7969741112153366380552) (lf 48933166948361) (lf 48933166948361)) (lf 1957999)) (node (node (lf 9740205152083120300036) (lf 17047249022) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 62125695688749) (lf 7379508371979579588652) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079625) (lf 1044925280483147812) (lf 16175079625) (lf 16175079625)) (lf 7986913369)) (node (node (lf 1140973577) (lf 900818886352986164) (lf 1140973577) (lf 1140973577)) (node (lf 101717107859607) (lf 1130512367516958732) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 140753058463792) (lf 2056413) (lf 2056413)) (lf 3178761)) (node (node (lf 6510092305) (lf 7084252365015470014480) (lf 6510092305) (lf 6510092305)) (node (lf 12684992669) (lf 129749620228123) (lf 12684992669) (lf 12684992669)) (lf 16443613413) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 963849490866397200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 117661435084876) (lf 3154468875) (lf 3154468875)) (node (lf 119310502109321) (lf 8707502790911056789516) (lf 119310502109321) (lf 119310502109321)) (lf 62129856946281)) (node (node (lf 24740957921293) (lf 1080953531236483100) (lf 24740957921293) (lf 24740957921293)) (node (lf 91882494649641645491191848) (lf 7896071250339426730030) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16443449493) (lf 9076861023945032040484) (lf 16443449493) (lf 16443449493)) (lf 2072827)) (node (node (lf 10134659219) (lf 963875879145463872) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 1130493676355878932) (lf 4362543157) (lf 4362543157)) (node (lf 2072797) (lf 8560262128882793775160) (lf 2072797) (lf 2072797)) (lf 3277077)) (node (node (lf 99517145063557) (lf 109961632350236) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325175) (lf 1130512371275055172) (lf 17114325175) (lf 17114325175)) (lf 16040927463) (lf 3391835))) (node (node (node (lf 11074117765) (lf 13087637548) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 9371720694350722990108) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832738501) (lf 8560181039900245147660) (lf 14832738501) (lf 14832738501)) (lf 17248952557)) (node (node (lf 112711552868493) (lf 1080971124227833896) (lf 112711552868493) (lf 112711552868493)) (node (lf 29140480991253) (lf 9298077853035035983936) (lf 29140480991253) (lf 29140480991253)) (node (lf 103366625961301253300994070) (lf 7305793449980110340134) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 14093884496544902529086)) (node (node (lf 12147990677) (lf 1135017070347386952) (lf 12147990677) (lf 12147990677)) (node (lf 516123) (lf 1130531059885998102) (lf 516123) (lf 516123)) (node (lf 827459) (lf 8781623065464292442182) (lf 827459) (lf 827459)) (lf 3326247)) (node (node (lf 88859811120682653817520134) (lf 98967589650476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 1130531064315183192) (lf 565315) (lf 565315)) (lf 108807456308923179341512744) (lf 3195245))) (node (node (node (lf 9597689991) (lf 13691805772) (lf 9597689991) (lf 9597689991)) (node (lf 34637770711055) (lf 8855220874082240544808) (lf 34637770711055) (lf 34637770711055)) (node (lf 130855441318030) (lf 9076861011850404134926) (lf 130855441318030) (lf 130855441318030)) (lf 7986896983)) (node (node (lf 1215997189231337478) (lf 1135014320024813612) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 9002857885867424759956) (lf 1130504670667014152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 1044936275599491120) (lf 53332287348809) (lf 53332287348809)) (lf 1157564759124345056)) (node (node (lf 1286173) (lf 1135039060579942512) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 137999849750566) (lf 4362575917) (lf 4362575917)) (node (lf 1597603) (lf 1153056760375722092) (lf 1597603) (lf 1597603)) (lf 3522871)) (node (node (lf 57727649128487) (lf 123156980039726) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412634141899923931268) (lf 140754334613612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727060930605) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 734172510832263184) (lf 1138821) (lf 1138821)) (node (lf 101716168319113) (lf 109964048269376) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 1098953083654111240) (lf 13490512069) (lf 13490512069)) (lf 13503521126143666995246)) (node (node (lf 7379454313395251101828) (lf 783715955829489692) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622097) (lf 8265006130714777223212) (lf 35737416622097) (lf 35737416622097)) (node (lf 1080987069563076752) (lf 7231952429390097743908) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 7986683961)) (node (node (lf 26939175837705) (lf 1080962877555081268) (lf 26939175837705) (lf 26939175837705)) (node (lf 135801968320663) (lf 1130534357749841932) (lf 135801968320663) (lf 135801968320663)) (node (lf 137453719142602) (lf 1108016358136594480) (lf 137453719142602) (lf 137453719142602)) (lf 3178765)) (node (node (lf 1351843) (lf 9371702673355143708688) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 138005084799024) (lf 4362592311) (lf 4362592311)) (lf 16443547813) (lf 3293511))) (node (node (node (lf 2483101701) (lf 1134996725959720976) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 139651667968076) (lf 15772000427) (lf 15772000427)) (node (lf 15638012041) (lf 747674507178983436) (lf 15638012041) (lf 15638012041)) (lf 13577312605488510992432)) (node (node (lf 80999653353768227677749252) (lf 1134992876326379548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645356941328) (lf 9371909855430677545006) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 990910679371776148) (lf 828753594659766310) (lf 990910679371776148) (lf 990910679371776148)) (lf 2072701)) (node (node (lf 945853788350218387) (lf 1080969474624847936) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107974313) (lf 1130511268542185492) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980353181) (lf 7969885260326791331908) (lf 16980353181) (lf 16980353181)) (lf 3277089)) (node (node (lf 6641602578041397330052) (lf 131951865233436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 1130533261996294212) (lf 1581121) (lf 1581121)) (lf 16577847527) (lf 3408225))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 7084360458003596869660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832738445) (lf 9076861010750892507148) (lf 14832738445) (lf 14832738445)) (lf 16577896691)) (node (node (lf 112711552966797) (lf 783720897659125804) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 9371954901322555981888) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 7969885243834116915238) (lf 119311441748119) (lf 119311441748119)) (lf 1153061709118619838)) (node (node (lf 1252047976952643590) (lf 1080976071694614604) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1548467) (lf 1130494776941264932) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 1153051260267364422) (lf 1925349) (lf 1925349)) (lf 3457325)) (node (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 1130538760896692312) (lf 1614019) (lf 1614019)) (lf 1080992019110461640) (lf 3211631))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (node (lf 91277957880799342247591950) (lf 7084369471799921393704) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679505) (lf 1153051256911921172) (lf 1679505) (lf 1679505)) (lf 7986667575)) (node (node (lf 1187983) (lf 864786796906020910) (lf 1187983) (lf 1187983)) (node (lf 1499191) (lf 1130531058946473992) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1044942872669356080) (lf 15101272279) (lf 15101272279)) (lf 1157563658807279808)) (node (node (lf 120956816359564) (lf 95667175669776) (lf 120956816359564) (lf 120956816359564)) (node (lf 4094074909) (lf 1130522264866586662) (lf 4094074909) (lf 4094074909)) (lf 7852597349) (lf 3522875)) (node (node (lf 31339370061861) (lf 100067638165556) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217821732469624815622) (lf 1130538762775740532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507057873069) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 774698305241579536) (lf 1138823) (lf 1138823)) (node (lf 828755251310133384) (lf 131954281152576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512009) (lf 8560172030501967134728) (lf 13490512009) (lf 13490512009)) (lf 140203907735727)) (node (node (lf 1006739467) (lf 864780749122306076) (lf 1006739467) (lf 1006739467)) (node (lf 26941055115281) (lf 9298167914032467279916) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134419) (lf 7969876235535350530084) (lf 14430134419) (lf 14430134419)) (lf 7047159865)) (node (node (lf 79724190736521) (lf 878307492667850806) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076626847213796245654) (lf 1130511268139532302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 7305793459875714990136) (lf 6510321693) (lf 6510321693)) (lf 3293453)) (node (node (lf 1351717) (lf 9298023783451228373008) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 1130512370469748792) (lf 8523341879) (lf 8523341879)) (lf 7986815079) (lf 3440973))) (node (node (node (lf 2483200005) (lf 10469269532) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 139652339056726) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 1071933684510490636) (lf 13758980235) (lf 13758980235)) (lf 132507192107241)) (node (node (lf 86321394720907) (lf 864783498371137576) (lf 86321394720907) (lf 86321394720907)) (node (lf 12282405043) (lf 9372026949020989390894) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269854576788) (lf 1098969576328527910) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 14020088513050138345532)) (node (node (lf 1243022086335799314) (lf 1135012667535679552) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 101717040857256) (lf 1130533258775068692) (lf 101717040857256) (lf 101717040857256)) (node (lf 1843297) (lf 8707836088069808390212) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 8412526040113556504708) (lf 95668786282536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 140754334285892) (lf 141300197744825) (lf 141300197744825)) (lf 16577781927) (lf 3162467))) (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 9298077833243826683932) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 7231952417295469838350) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007157)) (node (node (lf 7527046286980976582794) (lf 864785690951942188) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740197) (lf 9372081006510169096264) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 9076770953051996094502) (lf 118211661586583) (lf 118211661586583)) (lf 141304359002337)) (node (node (lf 12282159239) (lf 1135019269370642508) (lf 12282159239) (lf 12282159239)) (node (lf 1564843) (lf 1130512369127571492) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 1153049062452035672) (lf 1990887) (lf 1990887)) (lf 3211569)) (node (node (lf 8486322024707295297670) (lf 138550008840236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336097181701) (lf 1130537662458789992) (lf 42336097181701) (lf 42336097181701)) (lf 1080992019110232232) (lf 3375473))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 13355901063) (lf 13355901063)) (node (lf 131404458746023) (lf 8265006128515753967656) (lf 131404458746023) (lf 131404458746023)) (node (lf 1974497) (lf 747687701318516772) (lf 1974497) (lf 1974497)) (lf 140204310323383)) (node (node (lf 11745222795) (lf 1008901984982138926) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508503) (lf 1130538755527983112) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 1044943972181000240) (lf 778333) (lf 778333)) (lf 3219847)) (node (node (lf 12751913102) (lf 109960827043856) (lf 12751913102) (lf 12751913102)) (node (lf 8389107741) (lf 1130537658029604902) (lf 8389107741) (lf 8389107741)) (lf 7315693605) (lf 3440961)) (node (node (lf 57728185999397) (lf 123157382692916) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 8707493781512778776584) (lf 1646665) (lf 1646665)) (lf 132507057627309) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 864770297789153296) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468488) (lf 117661166649416) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14564270277) (lf 1153030365385375752) (lf 14564270277) (lf 14564270277)) (lf 17114718439)) (node (node (lf 13624270987) (lf 918823944650850332) (lf 13624270987) (lf 13624270987)) (node (lf 35737416572945) (lf 8264961095818015064110) (lf 35737416572945) (lf 35737416572945)) (node (lf 16443482329) (lf 1153030367264423972) (lf 16443482329) (lf 16443482329)) (lf 1693418338057388088)) (node (node (lf 79724123619464) (lf 1144021519950659638) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558581) (lf 1130534357884059662) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843421) (lf 1153029269094957112) (lf 1843421) (lf 1843421)) (lf 3293455)) (node (node (lf 88255274414891845003001860) (lf 95667980976156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581247) (lf 1130534360702631992) (lf 1581247) (lf 1581247)) (lf 7449927719) (lf 3408215))) (node (node (node (lf 10000343173) (lf 11275624488) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 138554572243056) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153092) (lf 7305793435686459179020) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16175194345)) (node (node (lf 86321394720901) (lf 918826693899681832) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308953267) (lf 8855401025763917086774) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 8560118003799113007142) (lf 48934106488855) (lf 48934106488855)) (lf 9445872513899808129212)) (node (node (lf 10537312403) (lf 918844288233209928) (lf 10537312403) (lf 10537312403)) (node (lf 499763) (lf 1130494776001740822) (lf 499763) (lf 499763)) (node (lf 17248821465) (lf 9076861041537218084932) (lf 17248821465) (lf 17248821465)) (lf 3211559)) (node (node (lf 56628540203047) (lf 123156577386536) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231151800) (lf 1130534361642156102) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7584161895) (lf 3178857))) (node (node (node (lf 4764852231) (lf 13422362691) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 8264916056523206393896) (lf 61026184060967) (lf 61026184060967)) (node (lf 1630351) (lf 7969885230639977381902) (lf 1630351) (lf 1630351)) (lf 16980549813)) (node (node (lf 9961448974183116652550) (lf 1008900885470511148) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 1130485978969063432) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068054) (lf 1153051258119880742) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141304224686305)) (node (node (lf 963870385950048390) (lf 1080987066810892384) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 1130534359360454692) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 9076861061328427384936) (lf 1925315) (lf 1925315)) (lf 3424565)) (node (node (lf 22542605918217) (lf 105564793733166) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758963909) (lf 1130537662727225452) (lf 13758963909) (lf 13758963909)) (lf 15906726091) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 16912449603) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664260750) (lf 8855446054063609479208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174915785) (lf 9002758795676143108132) (lf 16174915785) (lf 16174915785)) (lf 1112522164304265398)) (node (node (lf 1187857) (lf 1144009973803499566) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1130494775330652172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680011) (lf 1098997064119550000) (lf 680011) (lf 680011)) (lf 3449251)) (node (node (lf 12751913102) (lf 131951059927056) (lf 12751913102) (lf 12751913102)) (node (lf 16980123837) (lf 138001863180336) (lf 16980123837) (lf 16980123837)) (lf 15906709733) (lf 3195205)) (node (node (lf 57727649128457) (lf 105565330604086) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745223) (lf 7969732104954111623176) (lf 57730333745223) (lf 57730333745223)) (lf 8855504637150434525356) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p25604 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b0e24a812e9d830e8436d83c09d7f048c01c81389d2706340f28e928c9f193c33c43eb87920faa75ec2f31d293aee01f808c9d1f01947478e94896f06446db44b38966140c25b4e8f9d1e1d1a75cc37b0495002600480de829f017c1e484bf07de053c3c580090fbe1c7406f4eb782be3ad61d2817c9d3b16940328e0b812e39b23bfc77f0fd6019474e42ad838a0ab439ece0b0e793ace2d6820d1d3f10a474f4eb18616057a757c2f3038d3a9e1e780491d4d3ab612b860e810f06340434eab8bb617b2733c4b90aad10662d583d10832399a754c3c905f639e474a8e879d0e1e3a753c45307cd378e1e885a90832378a752c59d07d93a8e02c83ec9d43016474647b98fd61ee42a541d58322075274fc5830ba93a763c48e1e9c4f063402b80878b46389a042c0850002021a74dc30903a93a5e1e38e969c2338443bf4e9980623a0274bc03107b53a560c685a5038d379e2d68de69d2709740e24e918f1e3a1c0e24e8f8ee21e4470f4e8d8792168425e83ee9d170eb40bd4e899b721e2273fce7f0e8d3a1e3d58744899f133c2874e859bf21efa741c25f03893a061e3857907b539fe3b8879107d939f6327858d0ad139ee17d8e62829f0f241f7814f0e521e3273cc5a109860fba385c7ab0e1539de0348090863316d403683f4862f0c5c1aa83189ceb00f408b8e469ce716042ea4e63831a398a738c15f002239be077808c9cdb063412e81c51cd7037c3a08e698fbe1c72733c4d307e939960c681e9038a38540414e638b3601840e34e61831a048c17981c70e8705443a187298fa61ca2176c2150862024a174c2ed069e0ba26dbc0791b6d397e21085830b9d18160c78047035d1806093814a8a9f18142a786009cbb1a8c28c80ab1be217ac1228e5b8fea1d3e3ee874e8fb719743ed86b29cb316440db4e578a5205ba72ac5dd0c45394e32786609ca3193c727c58d0cc1393607a802683af0e941d481d69c9715342a786229c930e7c0be4d7b84e21a946bd47c58ee21f12379c6f30f7d06760c58033047e0672723c09901a91a0635486a70dd519f604c817c8aaf19f42ab8680825b04b42874e33827e38ca722c1911c8716dc0eb4e41824e05ea71fc37b1c7b0e7c1e0476f86961dec3b74e3b860220043b1c7e50ec538e6337866b141938de2d786cd0cf538d61cf83ba9c6714a40b84dc187523702718c67b0cf20c3c26e4e2f861613726f6cded030e060c4d24e2d8132034a715c193045a009a704c0591c1138a66b6814a9c4f0bd40e34e25873a0eea711c059005e38223c3c7070de71bcc3c383ec9c4300642b44e1f8b4a0fb61e483ec9c3b05f40bc83a502bd386e02684b09c330f2403283ee9c2f06442d985689c2b35f43834e1381021cce3998e118fd61c223acc7df0eb1383e2e381c51c1b35f43df4e0b8fd21d52704c3c907da381e04087870fd21c1a702c6851721380e115827a96772e841658b3a8ca715a435586530a1d38062d385d08343062c6d881a09bff0e441da47e38fe61a7437fc6ff0fc537f61b586b287b30f1c1ec4dfb8e6237e63f487869bef0bd45384df583160672359c6a30d6526566c189949be701a404646b18d461ac206dc65f0d79035e1d686d0801f035c00780da9be30dd42f586b69ae714642f28d728dbb1aa436e8def87421b426f6c9ad0302285235fc52b0d7d0f1635386bd0d7e193c2c385688787063c020858f05ba083c0da4095878a0d341e14093812a003404946f78e121bd600586f70de937ae6b787ac9bd3161410385d29bcf0644183820b03a937962b9819c8e770f4439d4de389a20fd26f0c49b0952143a6e7c30f1b9d331615f8360997b32f43458cc499af1a5c3468cd69bbf0adc1894ddd870e0d826edc12702bd1b4e35486d29bb312442874dd78a4a143a392c7eb0e491f363f487cc9bab2c7c2874dd38b22013c1f347838f561e0a6e8c7eb0e65373e327867e8e77134c20a83f48dfb1bf439d4dcd834a009a6e5c45f08ba09fa6e4c19103ad371e291872c9b8b051409f80269b870694125455d8aba19826e0c0fd02f936fe0c885b903ad1c4e3ef87129b7b0dfc1e047278fa61c9a6ddc6a70d7d36e63f5877e9b6f16e40ea47c98f921f7c3c0479d8ffa1e723a5c7f10e951e8e3da87a29b6b1bfc3d04db38a5a0df40b94db18f061eac39c40cf8a5a033a6d6c52f1b5936be3bf87eb0f811a6635082f50d3136b61c581729b5719741b886b49b5317742fe47fb8ff618c22ecc22b04f9175e2eb854d0bb1369e2d7867a8ff71fec3fe87d68fb71fd431887018e021f6a6c6c3731b1936966b787ec9b470dec1dd4d9786de365a6d0c0cb02e5367e0c9819506c1367611582509b371a9c1c485f90d8136662e286329b031a8c6c04d978d46147432e86b48e571fc43954d959b0a0ed26c9c0f902f904b6096817a8ebb1fc43ae4d9187a60f542874d719ae218d26c7c5e70489363628e85e70d6d362e15b8d8984560e041b04d878d460c9c32e83b50d6636163f787749b0725dc0c089a69b03147435a4d7f8e6235f63f4873c8ef3201c1da87058e0a1de23dbc6f30f6e152a6bdc6cb1af3200c3a9c7dd0ea535de13887d70ea31ff43a84d75824e009a6b9c6310d6e35c63ec87ef8fe21fba6b7c7fd0ff535b61998d6b86f20eea6b4c3810499033e067872d870e05ca381c7030e59) (q (ReplayFast.packedGroup 6 0x3ca61fb8f4d00c206e47948ca71a163cec10a8d5f0ae636347a7c4611ac13d0e18b8c4f00ce320e01e808c9327169c64144e1841a337218bcd591e86319c18b84e113263ca610782131e71264e7a580670146342c653824f0472264c79a8d3f0e6f010c04641398e6e1c9c09c498b8afa37d46d883da89c3019c0518d0b011e010c0208d3f194e093c11c8f35097f04444c943179e9a356463a83171e960fa425f84e1131610bc6af8d0b03fa07cc7944f4b8222342a18bcd0b022207641fb8c751a163d2c66e83171a56083c10a8ca71abe00cc11c87b50e623c547a6c4171a990c5e18e82f3062e25ca7a5c0a31a160814653824f047225b21d1c5ad0b0a07540e981b5074606ca7a4c59103693d1e10a8d2a9e8b0a0c4b64f4381ba05e27a0c0430846023a79fc59103653cf6034808a9d7f11746b0400b80720f1c091800b1d7d3cee272814d07d2138425f8cdd1a560c5c1798a049e733cb46af4f37829a05e23bfc77f07b53cd61fc8f2e9e670c7418b82f314e53cc629f8d669e5f117c6a64e75807615cc2e387c11b7237441ec8df5087608cc73a4f2d8d2e34aa795c03b07b53ca66538d2b07863c9e3488d649e4b166c0f681c49e47015c0f68ee49e431694032825f1cb909e613c85b31b9138c613c8e308943054c013449989421262771c0631dc5373e2db8dce9e3f0adc17140e78b6e074a072c4ab05c9001e073800701c93c76130860e9e37078c3dd4f199b82279a31bc5a70afe18dc2e84eaf80c23aba78bc4e912f53c566fc8e1e9e27071c74383ee9e2309740e24f0f8086160c1f34f0d856e0b92785c5a90ba93c260bb83a507520742783c37d02e13c1601c8e8099270e940bb412f857204ba641c63d0b9d193e2d4864e98fb31f46498c7903ce320a781ce7309693c06387871901c13bfe74483ee9dfb0f9c2c684b0886f10dc0504efb96ae143a77ccea90ae200e476fc7c11da736e41ed4ecb89d2287a75ec05d04ba166c0e24ea98ae2171a38ec05d04ba1c740e24e939d0e3a52748c05f1cf1397672e8e1e9cfb02dc0134e799c3e169412e8e5c9ce31b9404a4e65824e3ada72ec7910e8e071263ece5d190e078c63e4e5d83d607f463b4e318b66074a707c3ad02f9002e393800a9be316e41fa4de58b560fd26d5c5b71c61368602e8e6c9b2701bc7384d8f80ae39926b9c6a31ae536362cd8e0e99af15b47694cbd8b3a3a423fec3751cb91fc666b8cbc8fd70dd46c74351879e0d423f4c6291d951f9602b8e928fbb0f3c73e47d380ca3aa23dec3c91cf11eee0328ebc8f6b062c6f247b38d4637c206dc6a701b51eae2968da08337062c0cd419f8316067a0b5c16102d50f761e383dc839306340e441c1831a07021f7c3c907dd07160c681c4838706340e147a78752364a363c6a50d8d1b2635286c88d8b1a9436247a58d4636323cdc6a31b551ad635186b487e30f241f846b78d461ada365c6a50d951dee2028ef88ecf1dec3b347998f6a1eca3b8c7b50f351c363b8870c8df71eac37d478f8f561e3a38fc7ab0e3d1c5e3d587168f2b1f743cc47218fba1c82092c7e502491e4e3f287928ebf1f943af47238fe21c8a37cc7f10df11db63f887948a031ff428047618ffa1d82397c7d30e5d1c463f587108de31fa4378454b8f7a152a3b5c7bb0a9514063d285008e471e9c280434b8eda0d2a37cc76b06950496391812480171be400546f18de2002a37dc6fb00153a9602f8ea49d2b019474a4ea188023a820ebc19103ad39660c78e58833b15dc0ce4e1f80ca387a35fc6a70d7d368e1ce8da29bdf1aa46f7473b80ee1cea6f4c5ad1bd11b3e35486ce8da31aa436841d38322074a0dbc18f036d06d60c781b48363063c0d841b3831e06ca0e8c19103a11af635386bc87eb0f441fa42c1832a0b020d7c18f035d1b0635386c09b030ddc6c043e7879e0f9a730c5b51cc1379e03a8de681af1aa406b4dbf80f236fa6e9c3cf1ba5366e2958d9a86a3112c1f3425584123b7a127c24f06a2095277cc0391dc1383e0f38e0e88c7106c03683d10b620fd426684631d4f127c287431988360f4426883189b17162475343a38746362a74dc06b04123a6a3a3c7710e8d3b4e0fe8ed29d5f07ac7574ef785de12e40af4ef5812e0382776c5af1dd9383e0c6825f0c56383a706ce0d0b8d109e02184271ced39fe2cc8e7e9de716643794e859d0a171a74dc1911d353bc616181389dc70f2477143db878e0f6a0e3c18d038d3abe0c6859b1d5d3a460c68ea504d23a42777c5990f0d3bb636686789dd704040404e4380ea06441878e429dd316641f64ee78006020276fc1911dbd3b96016808281ef03dc0134ee3897e0fba741c18d1d0536de0c883091b6d3b861e3857107b51ea626287a18a021e843f287a89dbf0c1c6db4edd813a143a76dc5710b2a18ac2e34ed9821e020276bc06f02f93a6e2db8e9a8bbf177c28747c58e1a1f142e34ed58cda2892769c62d0b8d054609181509da3385403e4ecf8e8e152c3b887bc883301dc20c44998932143a730c3d100ee13641fa47df80c2398238ec7410fbe1c7407347c78fd61f1a766c0e30e331fa438c47d18fbe1f42765c23d0aea10f4755474380b2048c3a14ec98e7a0aa23a1c2fb09861d0c74a42ad831a0ab2763c03f01211f5630787470ee21f523b4c7fd0ed20d2a762c3f70121) (ReplayFast.packedGroup 6 0x83c6538c4f006608e43da87311afa3c4463381c504be3d3a02dc0af18ea313c00580e11a56342c216809301fe046c633809700b60624006806d00d6353466e825d0b4a037c6d0871f03b6079c3a2875b194e357c0e485850bae0bbc0d98625067208cc1d782aa8313002c21680930236319c07f80af18ea313c6858ec7012231b40208189194d02be005842d189e002c20c84271a7e00d40348d0b1d8e024c73b8c6d01fe01046538f43047215f44c987350e26046c633809702d202ba20cc0e11a56342c0ec820f042a08246538d5f19ba15cc2cd89930e6235f475e8c67001610b408d872f1e5d0c5e01e89b883c705a44ce40e180163cc4685831719ba078c00580e10862118c5f2849f18ce017478887450f1e13d425c83f11a9a106422c8c7509321f7c636449f9a160c5c66e81e300160384218846308be11846a68d6100ca097c0e287450f1e0fc425c84f4862f002c07084311cd903860058be51abe1a4c6b28d67094634fc216853f062e35341fd80e100be319c27a849f08b6376218bce0b19ba01ac6af800b085a1a4c6b28be51be2133422c8ea681c3382c66e806b1abe359c005853f085a1a4c6b284a31a7e0c5c68581fd08c6038408d8ebb18da117c01c8d4d1cd23a141f640e19c1633740358d5f1ace002c29f842d0d2635942518d3f062e342c0fe846318ce1e2c0708ebb18da00e477c8e698c4a3ca42478d4d08760fb474483d88f171c7c73487c30f163aa41f68f291a99038608e8c4f012e03fc0704e7987b236bc2e34e0b9abe002c3498d65094634fc68581fd1c163afc028806d00ce353463383fb1cf1382e68581fd08c603fc08e811b189e319c02e8e0a9d7f357c00586931aca128c69f83171a1607f475f8c4f1dee35341fd80651b1a35842308e7918cd3bde68581fd08c6117c633828980ba0a2275fc00b085a320a4dcc1170119118e0058be51372357c34985950b3235946b084631a9926e6005843113723374736c20d0bae19246b349b98b4a167c75f8d4c932700cc11c8df48eff264c6b3472f80ca01a4685808d0052010401e8ca7189e08e46fa87311afa37e474a82ef1b261c5e25c83f08e1f018417981c6862f002c2b8856f1a7e128c6b24289812e0414736414f8b1e06d2005c14f082e053c03682890016329c154c04101210a260058ca70426357c6ac820f1e59053e14483171a9a002c65382a91ab2053c1fc8d3f08de374a0a7c00b194e084c0208317029e319c0338090829f35345f2800b194e1c3c66e85a50426010418b82a901fe3564685825d029e39dc63a470f8426010403583a28a8f3c9c6ac43179a9a002c6538041055235641fb8089062e046c08e842f18ce313c6af80970a8e06cc2c78f268a8f166469f8c4f006a002c6538041055203fc6ac82330a8e06d42c78d651d021df43c08df90e263b8c0578c7502ce05a43008c6c8a8f002c653838104a20d5c2a383c305b612ca2a3cd0b1a560eec0fe83b3137113862bc80390efd0c5e21482899abe002c6538d590d22359434b83c31a55002e154811b001509566e887c10b8d002e00582a901fe342c6338f3718ea3d0c08e8c4f006608e41448d4d062e357c79487b50e621cd46be87591d7a0abc66e83b304a90c5e211846f1e1d0a2663382a9023a313c04b8d0b047200cc0cb824f0016108c79b8c751e8601a402180ff1ab2017c1448d5f1e1e10ec059870f0e2e35f439c8df50a863c44270809085130ffc4e6425584aa34aa0c4c097047200cc02d818b024605a4057870f0e2a1c5c38c86f10e5e1ce406f854703120a246fa400b83160aa46858d3f1dee31d418b81d903e6076c6af8cdd00d616b408d811d085e319c6278ec71ce6016c04b8c6d1aca0b4400549b59ce612ca18bcd3f007615f40cb82a91a160474627824f047237d44da873101121c6418b89cc9def34fc1548ef7023a313a79ac21501213bde6858f43007615f411c8df50e621ce438c878307b60c5e15480ff1ab2342c1fc8f351a9a319c22e8d6104c2001a154cd591a160c5c1548d4d1e9a3d4c6538ef70052010c01e8d3f189e0fe411c898a9def0c5c0348ef707ee023277bcd59062e0aa46a68f531ea2357c6538ef70afa3d5c69f4ef79ea2357c6538f4d00d23d5c77b8d3f024e00ec63683db0f0a1bf40cf82cb1e8e022a7acc0650b4a3a0a7aacf150e613bde7a680691eaa1cfc3c4808b041a337403285a51d2a3bdc1f74f5580d236e47958f551a7d3d5e0348f55885202327a8cca71ea23d547964f519a1600a4021803d1a7e313c11c8f509eab0ffc2cc8f4d00d2342c79e808d041233740328f55084634fa7aac03b0ae63d441ed877d1b7235f43e081c5050e171a7a9c3171ab201047a98d5f0d2e34ac1078f3c9ea7010418b82131e793d3668581d91e86329c0208f3c9e8707cc0ed81ef1abe33746f38d2a85530c5c0348d591a163d0c0148043008200f469f8ca7189e08e47a68f511abe379426b82a903b2024a154c2390afa2f944c58df51e6a1cd439c8c670eb21e0c22c845d020a0f742878d610876098428f82a90c4a123a7a8c1f3080a262a7a6cd0b07ee10744c581f31abd3d0e18b84171be53cee02e825d0b360ab2794c62b1d7d0c5e18b8f289e7334fc2c183509e533cdc63a4317862e313c01e8067011631d46ac8f431e523374104820d1e71))) (q (ReplayFast.packedGroup 6 0x2c612810903ca08442c2802d00a601f438487071afa1c64788854900121c940058c25005a09dc66e818d18ce014c37a8097189e011c77881b484ef002c6128c6700a6000c6858109099e1e1c6af87c51a56382c1058d671aca09dc63687331c02329a399c1f10af60b4403e8733033d09de3c38d5f0f8a34ac685800b184a1c7c65381f104ed1c7e02582aa84ef1e1c6af87c51a56082c70584cf001630946338d0b0212014c13b87390e161c7c04042778006133c3c38d5f0f8a34ac6b38d650af6382c6fa87871abe1f14695820b099e342c00189c1050e26dc13b87871abe1f146958de702ed1f163c38d5f0016309468581fb0f8a329c0178c6700a604243ef87091ba21d6c6b285811b72133c00185b31ac20b2c63685cf07ee12ac69f8e098afa3caa3e2c7871abe133c3e280029c0316147004d678b02082c70046518ca20b026b0c00b184a07ec017810900a601f43848dd10eb635942c087071bf2067c2a1857d1a7e173c266c00b184a014c26647c58b0a1f12266c41107ee13323e2c2071c011e1e3e2800b184a319c68581ff02121e1c4b58475137531d603a830703a91f160058c2508061f125f2c04b0b1e0b840da47878f0e1f162238d4c8f0f002c61284030b32319c0298d0b02121e1c0ec800b010a3092267c0030c82359a223c45d00050d462b9899282731664201802f0ae61272091c45d1a99016e01880828007358402d80031abe048c627813906a2329c68584458ae61654315825513250e8e01580531dd50d4609c800b184a048c627802b0006357c3e287091b720d447708d3e86a30e8c6ac8d670a7e0d4463a8be5083e374c2238445099e13d21d1c7c50e0e35f46b0805b001630941d18cdd00ae385468543a387461f1438587c3027235840018d5f0b2a016c75485c71a7e15ac2b78697009e359469582dd040606d23e2c1390246313c02d800b184a15160868084899b0fb46a643518016309402a81391ac2000c6af859506a235343c3805b0272002c6128123189e01540158082893b1f140404351801630940918c4f021a002c61280550272048c627802b00b60204383871908be3bd4633413986a204e463a43518246313c0018d5f001630942018d4d081635647a58d610e7616e422f8cdd18ce015c13480971cd6388a09cc123189e002c6128f4b0056016c02a807d001630940018d5f081234fc2058d59080635345f287071afa0d44266849d08b204e21a8c0031abe35840058c2500f201cc1a844cd801630940018d5f080635341fb8d611be2117c1a8ccdd1c46319a09cc4cd0a1d048e0018d5f00b6002c612835107ee100c20584091a9a356469f844b0a8e374c2b5854d0b1a329c252873b1aca00bc6368c7505a2048c09c819e86a3382402d800b184a0d4463380530a8a0204739c1091a1515161a88c671ac2000c6af859500b61c1c38587cd0f86342c31585c70a8a3c72736c4ab1ac90d461a88f2e9c4709a47924e0986a235340058c25005e00c46538d3f0b22151e20780488747000c6af8d610c56342a1a8cd610016309402c80031abe16541f6800b184a016402d87910e1a0d4404081131a150d460018d5f001630940178031005a329c69f8c6d0b22012420f84ab0a8d000e0058c251a16044c00140af8b06108402440038006342c02d8d61001630945f28e731a9a01641d183f7015e10041fe8c4f1ab234fc01584a518da382438487071ba235f470a8cdd0b5a01c41a88ca70472264c0cd857b059635947368d2a9c13002c6128c4f005601f21d1cd611ce63534685805b07463c8466e43a39c1234fc6b08e731a9a16740058c250006016c5f2807106a2388c6534351809e0e8a024c04906a138266b08e731a9a16740058c2500b600c47044e7388be000a736c20b1ce539a62bd89928747081c1d14e158b3e3a0a001c00318cd382e0058c25005200bc0168ca718da0aae1088585000f0b6c0da400380163094685810900b635841558c4f000e00a4001802f0062329c69f85851c161c1c04283f706a1382e0058c25021209840298ecc8eb70b343ad49b98b02173a003cd0b1ac2016c130800b184a042402987df0e0e1c6400342ab8016309468581091ac20984029805b0056025c15587df801601f4612478b8afa0f623adc57b033d1cbe15b83148e3f0fdc2eb471d8f0e020a057c00b184a02bc1fe80491a7d10962c184250ba9127e1798a70893338540e241c98392020a231c5850ba9106621585d685573b3438341c99da61c22070c5b903a502be0058c2507ee0ff479c405b8016309402d8ca703e2342a02dc00b184a016c66e81e51a15016e0ec800b184a342c0ff8d5f0b0a16b42e884730ba9002e005842d015e076402d811d012502be005805b015e3534036803d0836037a057c05b007a002c0708d2b015e16642d28d5f19ba10c410a818980d60242057c05b007a002c0708d2b1a1602bc6af843105da085407f81170122319c035871d19b902be02d803d001603846958d0b015e005c035806719ba319c75e873f1ba210b408e8093041e329c0c483fb1a7e112c06a84a5046631b401b87b48313002c68580af00d633740338c671d7a10b43a2878f00a20fbc25c8f3109e902be02d803d015e037e08e808c815f10b4005405b80b607640708d2b0412337468580af18ea018410a8d5f0b36) (q (ReplayFast.packedGroup 6 0x5cc04c8dc49f4f05140ba46a18a6a1a827d2c3a901fa05fa7d1c6db1bdd3e86584850e9927056c6494f9f9ade1b2c36384fd05f21da27cec2911bfd3e6e3708dbc9f3303bc0be4f978726183414887329f2b0eb43674f938c2a035a1adc35b069e068c12645f78bee09427c8c52d02e53e3e2fc86be9f1b0eb40bf4651808e09240db43058b0e3d4a0e4c0310ae20722181c30506860c0a0ebc1d702f504a609486509e4b015c7924f8b882e00f27c4c525086a37627c3c0691bb53a1e7718e870e1d3e1626885569f071ae47c0c53f0dcd3dfe168819e9da700ec7694e0d9c1a07127bec4490bf53dee2b884051b1936c62be8db09ef3031c2fd4f77862a36fa72ec0651cb936c601d8db0997b019465e4f75807615f46fa4f738bee034a710c01b1c4136c61ec8db11be93d462108f509cbb169472e4f7188761b362b883d88c73177436686390c453dbe2078f6d8892374a7b5c0471ed53d862bf8f609ed7162c12481b29ed316a474f4f6787fa0fb201ec11d007a023a7b2c56d03da171a7b1c51d06ee1ada070c07901c13b2612f8ec91c293d362cd82888b13162402184231e993d8632185d09ebf119413e4f5d8b5a1742768c0571da238522aec55d0bf9381e02c8e071d4104e602c81389eb701946c6435183e60d427abc05907dd3d4e2ee8e169ea316247a64f4f8b12107c7a6c44907cd3d2e02c8f4783ea020a7a1c1e901053ce632284189e631554301410585ea29a2059c097020a02ca797cd7f0339127602c862d0ada07fc201859909391f2e3e5878307b11d5e6e887569e5b134418a4f2987a2119a6eac25f1ba93c9e044821a84ab07cc12a87b481b7149c1c280da9e2716242c384ac9def064c0c8827a813f14a404f80990a1e0d4c0b94ef59b5a01147114ef1830a25a2775c15502b2009a766c5330d4a058428b87229d7f124427884ae9d4f0e940ad817a959714c42998aca848f0e940ab81768487091c1a082429d130e7c1d686ec9d0b10d422b46bd87161af2685c52f1a153a0e3ba83b49c4714bc711474d864e1d32739c367050639ca3d9c5130ee21eca739c225048939b623b86e89cd712343744e31818a36b2711c38b02e105be062816e9aeb14846ba4e138a2a1e6a705c225050a1ff2700c07103a136ce21c80a09b2b162c0d94d758dc636ea6b5c5190d6d359e14387a29acb129c2a04d6186f20efa6afc7e31b0106c66468d0d0b1606c2266c51f0999356640087f30ba613dc35b4d4d8c1a1b1a69fc0c51b6534ae11282870489342e1c58dba99bb14643d9474d86ce33743ba83b5068a0d0c12282d50ebe1d3266ec74b0eba09141a482d48df71bec3b545ef8be217bc2b44c058a6a30123f0c3930d911c963f0869e81e303c413d44fb8e6618c427d87250fb1329e19883ba8eff14cc2e940c187121dfa05cc0c1017131c630686ca817302e40134c6d9b2a1ad2223c447087d319e1588bf986e22fe23bfc5210efd313e30c827c984b077c659477f8dbe1dfa602c66b0d912fee3f6879a97f30b543af87f30d691ac66b886b097c7068c1724be1892213723fdc0c31b591f7e0dd82fe8f8b030c0b647a38c1a1cca3c3c7530ec91dfe2fa8dba8ee31fdc3cc85388e671fec36547258eda11022a1c3a90a851c663ff87ef0f35051e0a381708d3b1a7437f88008deb148c78346a18ce61b222e9c3970cda1b222a4c2b10ed1150e076817c899b13bc2a044bb8f462012223c7710fed10463f986ff0d410e8e061817286e70e6c1968d6a835f012c0d7434b8a4605ca155c2ab069601940318bf886970aac602806117f50aae02a805700b231c213cc57d132509de2c28267808206ca131c053021201f2004c06f1ae9000e0018461001104962d281c4824701c413c4107805e043c7098350820318fc2e9407f89720bbc789404d8b22107c024400b80e238c2004c00b184a09dc66e8009009a077c03f804b194d0136083800b184a04046338053009a34fc01880810e1236e41ed8101001630946338053009a34fc018810701021c1c6be827719ba150c20841018006002c612804d1a7e0ff4091404d801201342528d5881631da43a4824480ff002413b8cdd001630940ef81e903da329c69582ab1abd0136026807f1abd013602680af189d01fe00486911cd90136004804d1abe12ac6b2807f0d22356203fc4a500110136633800b184a0404015800904ee337402984a51ab2111c6a685a50802013426687910e1a01fa026c009094a35640058c25088e3534200827719ba16941e485830006169c6338101012e00ac0268131031a014c5f08be307ce10ec31f85d303b20e8c38487070e221bd46be8df9016602c40e28e951dc60fbc1b9826304ce0acc25d81250695133e02381b288233c4468540099a1631b40058c25001234ac13b8cdd03d200b463380530006042403e87071afa3c442d28122801331b40048d5f0822342a083c10718cd104613b8cdd001630940f6802d18ce014c0848ed11d7906d631f8e5e801309dc66e800b184a002465381df005a319c02981b51ce601f20dac27719ba002c6128009194e077c00185a7005a319c02987090e0e36e46be8d0b02123c4439985430b4a35946a68581036a0fdc31f85ce836b002c612802d00060f6c69f84110efd00260048d0a820f002c0838c248013319c13b8cdd04ba) (ReplayFast.packedGroup 6 0x6646f68d79019e28a41d28dc113ce2b345598fe29af337040cc8a8f13a636a44f34d619b0a37fa52cc4fb1ae618c408183411aed066671f8198948b35e41374273828e27da0ccca3904e61be41cf81990d6727dc150c379078106664df89d305420b0c0cc4273873e09cc4fb83331ac109ce37c8a3914761acc04a831d04e63c62359c331012909ce1b88a07205a291413986b28edf40843cd42c58a520e1c0648fa684e713f43f641b1873e05ea0ccc199036209cc2f38a58846f0db411b82cd058a1dba359c5e70d6540a61b282d49d9f063476781c29fbf0dac6b943559ade1a941aa8fde9d770dac35b44fd86e235bc81484fd0ba5194e2da86528df30df471e46b38cba1aca164c42d1d7509063a586f90592090281bcd9f0a5a1eac21a812d1fc13e3e1c48f8e95630e241b04aa995622b34554503588c2383a305c58b0bf516fe30585bf0c6515261ca85489def0ac416940fd875203f477b444f889e3642819c39b194d40a61589028a0630dc46b5502f831e064410c4acd95620a4c566502d86de058450382b11b2e40a43f6502b86f60f02814c6a50cda3f7a813c327142940962d58568959f35bc6384ac381ba324a559c39107322b3a54fcac3153e0e5c5595023872e19cc71d86a08edf1dbc3fc86b28abb161c2ae427398761814646426f84e60d1413750219b4a30127a4c04f1e91407e2c08660a03b14745fc414f808e053a80dc01f0026034a80cc3d5079e12b280bc6ed01b53fae8098feb01a940562b9819e848b0d9c1225013802e003406a4d2d8aae34b2808cfcf14293fde3e6860e8e37374438d44379fee11a47304231846202f421b4fbb88a2153a547cfbb151e0a7456647e78b0e17f23b3c7670fcd3e960c9819104f92a561ba829d0bce1fac72d86b294ff162c2fe43df892213c429283df0959055e0ab84a094bf03f47d281d500ea09ea15dc6ab05750a861508a5f053a29fa150c29705422a520eac1d504fd0b7e16f86bc9fb714bc6858fdb0bba035a262c491096a12c42788d8a897712ec26246bf8706050c35f4fe19b223f824a6cd910a5a2532806cda51fdd133e80684cf05c5403e28784d70c82119a806c2e30b1e0b9a725c3a5062536a63068da91c9634426d4c5e70c1a34346d48d109f5f0adc7d74243815617ac121500b843208840358dc88be7149c2f986c08df71a9c7c4426d87321d4413641bf837e06f437d4fdf872a35bc3b08fdf0ed105060a082e68cbf0e8432f4fbd873218341384fb78b8618d2643c5b50cf52b0e1ca8399158531de2db867a8def1bdc0414a9783ee32ca52cca97014e2962612c50b0a0e12ba32fc6db0cbd074e2d381d285bf0b7c7114c0b9f7a05ea27dc2930732183427d4a779f6e29dc1508acc97fb14bc71182df0d8118863108c87184a302a310cbfd03da07e463b41d58c42075413d4fdb8d4e3e5406b85af1fb53f367e68a149a9b18346874c11872a3532601cc111972077c6464bfd97fa07846015009870206ac7f250078b66188a802c0bb0141400e7268178a003086432180949ee73dcc1254ed79dae05ea7ffc381028603240b64ffd9c9a05da7fdcff915ce07f45774ff995ca2df41008b849fef10d423341d38b521b4a038c5b700e2074a7fac5a90cf53fce21785d69fe3170c3194fef873230127f1c60d0bca35cc31883410fae05f43a88fe29fdb1d8c1814feb8022057a7f4c1cf04f93916110821900d639127f3c53518e1184e2f886129fcb03241254fe381ba09c2364c36b0d690d5627e86c885730d5415c8fe19c9a05f26a6c66d1a993f7e1a486c69fbb17841224fdb9b220f1235fc1a705c504de2938385026d1826114860904e1197e30a86d0827717cc35f41378cbe1b02002c13b000a04da281c5030a12115a7cfc1950ced08be356822f06c109b67cf826c9fb3019c0474fd78bce08941204be38cae2f8a726c0fb1c990d261a4826505fd362615c8d8881ef03e407b4fd587be3afa7e9c5291b211f2603a81d28bdb1f242f64fd1827a050c0134fcf8646281a7e6c32b137d3f2e038817c95630a3c1518ab09e530f4c7944fc992be25842b446778572009a33ac6770ce93f1e0b88173008a03527e2c17302e201147234fc38346086a15dc2bb06c10b5e1c082d69f8300740af41d180d607427dfc34904d93ef60a683009f770a8c14c8a9485af093416b83609f730eb43694fb7853e0a8c53f46758cea15a27d4c5291f513ed630386329f670c2c0bd4fb181ba05f27d7c3a506c13eb63a78e72828f0e0c0a34f7f8bca35c46b5c5e51ad5184e1c081ad04560932308c6110c2615a26b3c3991acd07261fd81c89d0f16947434ed183ca3b427b2c59b1ec93d0e02b8f429e9710047a54e078802381a083c1f3020d3cee0f38f3a98e30e64638457b8af63dfa7b3c0591ecd3bc60c38ef097c70e045f14f2388163c8a222c1f3088904e60fc8138931700ec4c54ecb89da3b2a788c05d1e211a861cb86a09f1701b47c5478b80761e2a31cc5af0c71049603281249d33101c74c43a3870e0e8a0a3c529028d373e26a8dce9d7b079c75e47bd80c61ef26c3c36b1b0d3cfe314859d04c219462ed860e85b3162c328412985b204a2787c04f1e7d35d61bf8d748d7b14bc35e4277842609da214c4291e1d37c603c8df09cb3013c72c4fab82e63bd406a4fa982e2)))) (q (q (ReplayFast.packedGroup 6 0x1df48288b8516fa1a4c5c786971706128c5bf857107b6129c01c8b2aa0a31efc1078205042607641ac835d205a2e6c5b890510cc60bd41898b9b06a60d641dd83b313fd4146109820503b2083c3df902d20a22eec82b8e5d16e1415e1098bd920a22eec1028b7103b21aac354825f17aa3a3c1778da6a0ab1ab4355818f079e16442b450518426081410786ad0a1a141c285818f07a2104c8288bd90ca60c64829c58f095941461098205041e0f445cd86ad0d560d641ae818f0cc60c4c81f85690b1e1a245eb504f84ba119458e503f96e20bd41af83590b6209f45ea825f13b9104e1e88b7117361ab41af850d0d560d64283835d031e164420986530ad22f6418985b105ea09f45ea825f153140b6356850d0a0e063c81683d1208e1644329903ea08f1ab41af83590d52411c5b48b950b363b6c7548b9f0c4a16c46e58622a08f0f44356850d0d56141c0c790470ca615a42d8904f0d1a2ed2827cedb209b1a345f5504997ba3b6c5d750478b16163c823859b0d262dda823ccd70d262f7a816c35f06b240b4823904908c209ea824d04b20922e5c5b484611d222c52825c5990b362db2824c6ad0d52335c82485af0c4618947548baf0c722eda824c69319ae1aa4346800317de1a5c5e78f8317e5411e35686ab031e0f3c2c885690b5e40fa822cb6920871a345bc503fa07e410634b868b174540fe81f8b991746128c3428ba0a07f1a4c81dd03b207b1a345e7503b89461a345f7502da05a2e5c5df8edb0d261a5c5d38bc109462ee2816c599205a2e7c66b869317ba2fa4354869717963e0c5f6502d8b3218ac76d85c70ade40b47908b6aa05b3c8481650398b122f22816cb6916ee1a5c2518b6ea05740ac58c8b131eb62c7a815cdf91afa3af45ba8ea516d9409e5dd8bad07fa2bba810c5710ade2eca80ec5a503b63c446bf8f749ff71d5c1534ff99ff20fec1ff8c409ff330fc2028c449e77042c79d408f80d60104102808e9fcb37d4157c757055d0fc603184c307e138362cd8e0c9baf10d46eb4e87806215d41ed41a18afa068201ec42d0079053e16e814e984707747434c1f80d23b1a60ccc191846307a6aec4611ab93f8e78880b30e261d02789c2ef1d293b666818cf907f233ca611cd33080e352260ccc1918460ff469d4c1987f2100460c473d80ca097c70a873d054d38660ee8cb89a9f0bbc6be8e949a8300ac0f28ed89a4b015c0f280809a3f169470c47cb887a00d43e587e899a734941fc8d1e999b35041fc8d4e992337e41f84c8f991e0fe46484c9f99a60fe466643dd9fb2119a0d0c1a107b9326664f83f91931177e78985fb0d5a177a7efc37f0dc60f027edc7e30d913f4614d83b49f830dfc370813a9f7f0c9c3594f838c8e3e0a0e4c05903913d2e0178f4a8af700dc2bd4f33829a3cca250c06f09410fd626983f49f4f0e4c1c8838f1545039607282e287eb01dc1fa4f9f8b7215a260dcc15183630823f0c5330fc1007600e801101a937760c78ddc9f232034712c18710b90ba629786c085733e447fc414986f238920a0c38102820b94174819502920ae20a0c38101f603d40c781ab1c9a3e7c0a04f9789da25da7c8cffb03f607fc5cd4f8f87aa158c2ac867b09b53cc67e881709c8713b453e4da99b5234d41fe8d429bbb064c1264dbd9b52305460dc3fb183536a620184091a5d36162c5860296132ee45848aed17921afc5e34d798a5e36b404c8faa9a2316042c282e49337060c4cd4c7b8a661eca603c3330dd52ffe37f869e83af16dc72181d6842f063c10b46db8c3a1b6a5fdc5530ac2180a133c58b04cd2b3e2a68f3094af145428b851314ad1b6e36d8acd828e2a3a10bc191042d2b1e0368041011d2aa60208fd8953f2a7c55481e103f2301a554cbff03da31ea54fcca11842077c66a4a8f8a6e3bc46f6897494ef13540bd49639b723a5a22cc4911bb2116426e494d8a2a144c56346778706367c33b83608ef303147c846bf8056043c24e45098a12119a00bc0171f811ace1c98779180918163028d2a8cab0e947cc461d81de383a302cacf0e910e8e6388da51ad50d6e32e901c858314a41d14275873e3e620ccc605035e05b20a9c58f0cc104ae32a86f9033204ac53b83ad02f63e543598fcd061633a2095c199075a05ec707865512c21be406b8f950d52054c5548a8f0c3a09d41c380cf1b3e0d84160812b1ffe0d6c72685510bf5054e0a986b38caa1be48088ce9061b051c19a415383320eb40bd86550df23e54354830d02a62aa4547822b1bb9054e32a86f9033225847ca83ad02f60c340a9830b1c1e035c30386a9129a33a435983830d7e367c72641a5834a3f924b0c3ad0d520e2c6cf8fda929b25344b189611fbe24b23edc30b06690b0618682c08d67409c4fb46559bda066435986548f0f09bc3c383028d670e8481546559bda06641d08dbd0d650b06095865505811ace6f68a3b1472274c0cc83a10d66035c30385e7053a0dd43ed4199947a2b3454f81991bda28e435e8d0b1b5a0a8c2c385e1014637044f38bfb1f1e28a427d84f71f2d2fee51c860d1a22177422885fe959b2a7c50a47df83760c947df87de953f2a7c0cc4ab38a4e12b254fc37f1c7913f627e8bfa94b31de43504199947628e4559819905263c620ccc1991bda35e40678a291b82179428c89e7153e183452c4ab39472) (q (ReplayFast.packedGroup 6 0xff448c8bc3157e418426d49198802410c027835f06a60d745e884a509463d4405782e704a239621fed04312862f12155c18f0b0a409403f905105561ab435590550ad20ff45d3803112320fdc2e7891f8c922f1248cc1d90d561aa448c867902b619ea48ccb6d1786389c3a2870b1e850ff6827803107fa41bc6c7835d06b20c4c0ec86a9123e414c2e6894b0cda2462829d04316f5247e17a891f0cd63a4a6c7c1d917222de42d28d8f0b9a414c7908bea9b1f173c6c78bf304be18f45f5506fa09e0ff40ec86ab06a60d6435386a90cf219ec25c82ef1d2621842e6903f16f53a4e7498d1ea09f2edc551c649208501fe8279051055601840c78aef0b0a40945758aa320aa01fa551cae30b4a019457281d906be0d64354835d0b52169c1898af704fa2bcc04382f504be1d14551878f0e2d01fe8128aeb15c61aac354906f15ee01fc81e907189aa19e203fc5a500ca076435586a90cf201fc33d506f95d62b8c0ec82f51d1e0fdc2e7906d8c922be2812c6ad0d560f44812506b8806016477950698d5a14342838bb5174e0f443294afb8d2e1a4c5e6402b805600b457d50678d262bd2832c5af15e5418e34b8aeca0c3128c3448bc0a0bf1a1482b84a3174141468288b9520aa413c5cd85c920bb410c5d250598d4e1aa47c09056a0a3018410f806115ce41445cb83fd16d207645be90590b4e417282ccb7d16d2076482c905d9e422e7a82cc1d920a618f45d250538d5a1aa431182571cb9414635686ab031e0f448278b9b0b0a4092827c0610b7a087a770c4a3178d2d2e5dc8bab179616c482a4b2388ba2bca02dc40900b52b0602b83d10d5a1aac354818f20aa15a42c78ac11dc21a0c26886ab0d52142c33d84de95832b0435586a917b22eb45eb86830062020c2688709178e36e474c4ac18d561aa45608bd9175a1a0c20384d1178d2b0635586a9081610245da8bab09a21a0a48dc40308122e9a1f8cbc708062bb2155c35d06b20c4403081d90a16087c816891b0b2617242d385ab09c60aac8218bf285570aac1ac835d06222c8c1f88abf86be0d6413e86a917022db45df82f504be2a8a1f8c35f06b209f435483f1167e2dd417b84c315462b043068abe87e31aa404382f50e8a1e3c1f88b491546097c5a04aa3953a19ac5514b2386be0d6413e835d06222df45b48b43172e2e7c17d84c31645250e5db83fd15f1246e0c7835d06b20c44030821f0b0a40b435686ab20aa15a410f850b07a2138c1ae835906222d2c4a1904f12362bdc5e183fd1769246e354891b05ea0bec5a1504f95c62db41fe8b6a96970f441ae8359062207641fb85cd1696410c5bd850b07a2138c3548bf305ea246e48f866b1235410e1a983590d4e1aa481fc3bb0dd12d2e5b48b43172e1f4c5d149438a160f44271835d06b20c4435489191286252c3398ba316f20bcc5a5503da07a2bb45dc83fd175540f681e8ae908022e9a81ec3f9080e2baa816c6ab0d523fd2789cb9907fe2e5a770c69317dd2c8e12f8a9c80c301843f844d9974a1a345f941c1a082070220dc4810d02192a030c04100c20fdc6f983590827046c0be41c1a07a2e62044c08907f60ffc5d54089977210145d34061841e081410981d906b20d748288d7d01122e6c5b88b8500c22d1c2098bbb03820c6420d8bd9062640fc1fa44138112084c82882051e2a2dc20e0c089042607648288d7d041e2e6c1028b71170a01845a386ab0d52104c58e825d00ba3c440e080870b260bbc26c8bd88827084c102820f01122e1420983d103b241446be8b9b16e21ab42868507031e11945ea859f04be070c59182f50ca62f62591c5070a16414a030c0610f760bcc70a8bbb0382413c5ea408981121fc61ac817a81130764102820f20a23c4c81687c11b7202242c9859b0fe2412a044c1d9040a083c8288f131afa1aac35480891dc23af40e382ef1646410c2da84d989b21a0a821cdf903b235f470a81c705de410c35586a920b21a0c2d78e1f177d416625c84d507de411634b8bb8a0871aac3548b9f0b5e1a0c25c84d907de2e5a591c1d920a235f470a820f16462c545cf84651e2a2e5a591c1d920a235f470a8df9010e2c8c5f584651c3e2f0a770c089040a41446fc8ee107da2db2770c205041e2da477090428fe30d741ac8205041e3b8418983d10d5a1aac283850b031e41542b48b6b0b1e2ddc7828b291f0e134c25640898fe20224770c4171cc102263f8800103b2081410790511e2640b43e08db91afa022403290591dc2411412f905b88c22efa822ca9906a60d641dd83b313bd3b861af835904fa16bc82a8ee1174d0226102820f03b24144789835f06b22db402f8b130112118413e408995320d4c1ac83bb0766277c507808912ea0a4c2398a168fe3081410787f12089416675e80651631411654c904300ca364e3468bc295332e5c0328b688fe308141078a991ebe0d641ae83131b261fc46c9904520ae2e8a822cd9305ea1a5c5e74f5f86b205f254cc205041e07648288f131afa2a648228ebd16461a3458a4a9986ba0d64102820f06260d7c82c8f5f082e2a6282cc1d9040a083c8288f1320b22de412f846517d541661ae8359040a083c1898d9320af1a343458b989e2735f47898b669b27106c2698d929e272df47578b410d521a345c8869717060c6426a8b811e26155a828c20f0426) (ReplayFast.packedGroup 6 0xfec1ff8ae903922bb203ec3e9009e080c103806106a60d740d3807d0802409c5e381c9894612941738b1680fb013c10381a704062e6c02c81c920aa16dc5ec83eb0f221c3403e802d166a12941f6c68f178d0fae0e490550b263a8a0e4c04f040e069c02c8bad0062072403ec04f040e2e14089807c839301643838df903922f642d083ec85b30d4c1ac81e38a7e0eec34041c980b201fc25c83ea834f013c0d390550b6e072434986972075072602781a720aa16dc101905f1745069e201859900b2013c10181d903c60b645be8b95174215140d381a30ade0724754456f80621f043e18db90e161b34040843b01fe043c0848b031c8e2c5216cc2d900b2076402d87091b720cba2a2c6ab0d4e054a16cc1e317662dfc201859900b207641f687910f1e1c343e180830a8a335c0168b05175e2cbc17082d884231aac35485b7061e1a0a0f1c04f0406078c3498b9483c7076402782030806166402c86f303c501fe35586a900fd078e2cc8ea90d260726312905c80ff16dc33c404f80c2076403f81e3009e2b8c1088b6b0ade07245b6456f8ade2dbc2dd8b770a8e1a145bc45478d561aa42a3456f87a21ab42868507031e1a2c5bc86530b1e15ba108c04f00fe078c1088b6d079e063c2c885070d5a14343298b790b76107e3428b768423013c0f18b6700c22b8c20f8b6f042200b459484ab0adf1a445bb4211809e2d9c0308ae30226013c03f81e316ce0184571841f16de415410886ab0d4e12745b984490d222b3c5bb8fc302a5107e2c8841f00923db457f86bf16e50aae35586a9190d071e1fd8f04809f071c3df8d7d00c201fc0278ae503c607642dd8af50d0a1a4457b8aed05560bbc1858e6315bd0aae35586a91f0a369c5758f5915e5071e030807f009e078c35386a9038e2ba42dd8af50d222bb457c853f180e2c5a0e3c06100fe013c57281e30b36071c57a869115da1aac354868515ee2be415583fb15d6151e2da84d10cf10aae0ec86ab0d4e1aa47548edb0c4a2bcc37483311b4d071e2dd807e809f078c0e3804f0806015c73f404f838e35f43df873f1b72078c03f804f055616ec8108b2117661a445d5432f8ae22c82155c6ab0d4e167c2a382ab065e103c5c045479ede2f0420dc69117710cbe15583f7081e389c5de42ab8b220d7c1a985070a16012425882510555013e0e3873f03c601fc108831d06a6141c0c784e50b76151c1e7804f0b2241542b78b17083e3d3c026832f05b60ccc6e981751c0a396420d845d0b5e19665e086851785106e316859b031a0d7c1ac86a70d5209f420d8eef04be176c47d8ab7149a2ad455087b90cda19646af4e598d5a14342838bdf177a194c34280028a8f01fc2dd81c70e7e36e40f190210a8e2c862048e968a8f1a9c3548ba717661a145db8bb50a7e3e1419886ea838f015c0f1807f03b2071c20584090806151c2dd8e5903523b9c5bf8ba71c2a2c82773c3cf00ae063c7028ebd1c2a3bbc22e8ee69ddf1ab4286850717d22efc3298e918d0a2faa702c6ad0a1a141c5c08b8f0ca6381272cce59162e2dfa72cce15162e2d2e5d38b2188ba2ec258bce590b93013c1af83530b9115be2b6856f17be3dbc5e04547970638545a541c780fe1aac353859f03b201fc0f185471cce071c3e1870b162e00c40898d24962f015c0ec807f03c6151c73387bf1c2a3af45d88b1708ca3c545d341c7a042076402b8e151d7a166c0e382ef0b8e2c843428e9100623c941498d2512c61c22748c6ab0d522ed46d38bb096432fa42308b209ccf166c5bf85bb171e3a442b889630f8116ee35586a70b3d151e0f1807f03b21ab428686ab0a0e1a9c0c783cf0b2216ec2a3865317221a142cf8b8e8a8f151c2cd805717023a445c78eef1ccd3a4635386a90ade1a442e38b830c4a3e045c94e678956128c5958f231705151e3e1870b0f7e02142a3810d1601151e2c885471e2a2e026c7c7071bf2399c68f4d4180de376a2ddc1d900ae38540f18ebd20aa16ec3df87c30e1635046c785b11d223b9e2308b189d23078c02b8ef30b75363e2c88b0f0a8e3c545df45bb83b2015c70a90550b22013c0f1807f0422018435686ab0d4e389c2dd85af17ba3d3c2248bcb0c061a447e1815317d116ee71380571c2a3af482a85910d5a1a9c2dd85b11b1e000c31d8f7c8b7741542dd8f6f17b9389e3168f649b1f1a1482a86ab0d4e16ec2308b210b3f0b740a943fd96e2015c5c28bd51c2a1d143858d4116161e3c2c885471c3e2eea155c2db1cb1078e0f1807f042201845778b71170a0764131c05704c62eec22e845f17aa2c742cf8e1502121d146d0870b1dcd098e7908e9105562f520f1c07f042201845778b7100ae2e140ec81e3175a409c018845d17aa38543a2870b08be098c58e41e387ee01fc108806115de2e141af83530a0e16441fe8bbb08022f1c25280491eda2cd4585817517a6094411e81e28b9718a476443fda0aa01fc1088b7100c22bbc5c283fd0b6239645ea82db02262cd40168ed08b9301347a7825087fb16441fe854716150ff61af835301463dbc12842ab88c22c7210fc6ab0d5219e433d84b905de3a4a03ec1d900f901fe03f8061043d01fe03f905100c20d4c1ac835d055617242d485cb0b4e0c4c1fe9043077a246255fc66b17e524665008323141d0ff61ae83590626063c2c290250a16))) (q (q (ReplayFast.packedGroup 6 0x1401585f70f562b3c025c4e10b7617dc03280051dd21e246dc804a959f2eb459a8a1d9e0a1df46fc8a1d0b6e387c5b84a1d8d561aa433c867b09720c2468f8b708f5700ac002804f000e0b6c0d7854d0b160cdc18489630f562bbc5b8821f131f07945c24963885a0aa404947ab95f22dec3b5c1ed043d138604783e9000a013c35586a90a162eac5e785bb179a138459980070a9a19e4717867a89c30fa4355850b0d5236ac2708b6e893b044c24e46f18a0e142c25a408f811e1eac01586f1162e16ec2d0804f0fe229344b185710d0a2bd43b587bf1bf2263a3b5c625000a171c0ff876a931f16847b3496380561fc40278a4d0b7616841e485070a162f5c57785790c9a258c3be84b5000e15342c58c7517a62dc40c687b70bb62f54320872692c715e40028e968ed71a145c746f180562b3c5e3408f8056023c82b8bc6811f00ac04787ab0de219045ed46f1811e00ac02787ab16421bc450e8a4d15de00145ea8b8517b6191c5e98575131e176c23988b912c616841e486710ed61e3c7b349638aea16847ab89630f1128765cd866307d20d641ae850b168e138c18a84c305ee29ca4c7c6a914fa122c216898f02262bba378c02b0d1b013c1ac82b902cb29340bd408f96421eac01581650d1a28742b880050c8e19045ce8b7d05722e7c3e58f5b085a2c0c5b4811d011d059631285a1000a013c75487bf1bf21ef43468b43149a3d9c573416382c605943784b2180562c5e2b78bac95f71a142fb8afa960b0c4c0f48df6949b01042168e76943b198c39385bb09b11eae5268acf143a1eaa025cbf1176e071c59e40078096001a57dc5bb17992b3e3428ab788c62f32526c02b178e17dc5ed4a1d8b76246e331905909b11eae01587aa904717dc5f347ab8bee1c9e5ed86878d0a2fc22fbc6a70d523e02233cbdf17921a1c001402b805610ac2858507095a118e0278be51849106659b8be517bd00ae0158467009e175c0278585017a0014356835f0d560d640c7864908c622f42b48b930b5a09f420c8b7a88c7192423185ad16f607945c944678056013c2c280bd08ce00140c78b8d0d5a1aac0898989104607942b485ad16e9119e1ac8f988833097c532402b8b0a00ac38a864508d2013c2eb402b805616141f4804f0a1a10bc13b80bd05522aa423342a986be0d4c50e402b8b0a013c836802b15ea175c2e8842b0b522bb43438af68057013c5f28419184900161fb807d055200140158dd3207a17dc02689428e2b1ab435386450bf5118e02784628bef0aa41fb802b1ba601f4002903d020301345e2402b800a0fdc02781010bae02bc0154101800a0aa403e835306b240f408085f70782013629f804c8bef1a9c3548bc50c921ba2080c04f000a0aa403e903d0202120420c4101855200140268942817b169c08040b595d62efc5c08bbd00ae18a40f281131d91013635386a90c921b9a015c04f0a1a141c0158f0f0c8a115a015c35f06a617da002c0bd055201f41fb804f204e2bbc5dd8f0f1e92374c2008233058610ec1f8804d094a2c2c59a802b021a05a405a80050e4e1c5205ec07d055206cc1fb8dd3017a1eac57583ff15da14fc57c47ab8806102c5dc853f178906ce48d8aeb07f62ba205eca4d06a60d6405e846d07821a9c35486e68333191c1e040bd809e0d4c1ac8507031e2ad40b880cf02e61eac05e8199036604f42a88ed7004d2ad66f68a8f12f9293603e82a907ee013c1af8353149a40f47878dd3018e3db41284a4d8552293420183fb0b922ba2526c07d05522bac20485c9174d287608e825085530d64154806700d205fa2e4c04f0b923c3a154c3f7009e0aa247dc2f3076629ba2b7c68d0d0a2e542dd8bb285c31a145f4420795da128c3428af48407012412841c981fe2f2c08d8b1b17062dbc31581e700ba3b220d4c04f0121069e0c785852049021612f8a6280fb117c7af4061896e3cb46f8404f86be0d641ae8061009e081c101808507ee01f42dc8df120aa06a40e48aef080e069c5e341c987ee37c42dc835f06b20d742048405034e2bb20d4c3f71be216e41af835906ba2ba45d6840b1756069e6e583f509a23dda03ec08500fa013c103806115d62eec2058409177207245d3408580fa013c10182070ade2e5c5dd8085035223ea042ca4d143a0b84027820700fa15bc5dd8b81034e076455a8bbf010a3b6a55ac6ad0d56385c550882d08ea2512550c6411789293650e807d0ade013c5c0820717761ab435586a70c4a18b43158bbd177e162c2fd8f5308de11a44114a1d8ade01f45c08113034d23ee35586a70d26054c5e046f380aa016a2b7c04f031e0fac2c7856f0b721fc4283850b0e7612b235fcafb0b3f2e843488b9885c315bc03e804f0406081c0c78ba7172a2eb41f5858f05c115be03e804f0406081c0c7859120aa0fac2db8b971b262eea2a2ca23143a17ac4e640858f861c2c04243eb8d5a1aac1e88f9e85c31a4c5d941a780fa013c101820700c21ab4355818f15de2b9c57583d10b720fac2b4407d809e080c103806100fa2bbc57381a720c5092635686a714fe17ec124843b15b600d436641a780fa01840e48ae9034e013c1038aef0b32080c57381d90d561a9c3498af515f2054c170904315ba189477c43eb8b1e419a0e4c04f04060d4c1ae81c8834f013c103806100fa2bbc101835306ba) (ReplayFast.packedGroup 6 0x1f342ca85db0105099e1f58b2881070d7c1ac860f08be372c12f808283d32634239898880a70d7c1ac80ff02323494040827f00a6020e0708b1280e300a4303856d000600145d387cb160e01c476d87c10f7e36e40418e8715d5020e0018ba7005215b4002804f010600f45dc805b0ef62f94598408380ce01ac8154071800607f40f381ff172e2db41338aea8053000c0278029174e2ef47b58b07170200d40418bbb03d22bac03881fd03ce2e5c5b682679d360f0c32c42498d0a2f02038c04f1ed62c1c01a808317762e041248bbf000a3b6c3e08db90d9a10ec03886471789092602781e915d6099c1198f6b160e00d40418bbb1702001435386a90c7601c421d86cd0f021c4c0598b1902362aa423e86e7178907a60278f6b160e00d40418bbb1702162c00286ab03fe043c0f48edb177e18ec038824908762db43668e111a4909267a98469117907a62b8804f1ed62c1c01a80051dbd020e5c0804f1ed62c1c2c580050d5a1a9c38a8645087629fc119808315d607a45b684691bd107a608781e500ae349438487070e2235f40598e1520b62c62041c04f1fe500a6002804f0d5a1aac0c783d1034e00a45d68bd31ed6162c58583eb0ad22e1401a8b710b2616c45ea825f01062bbc020806d082e0242041c1e5021e015c24c8d2480531174027835f06b200a40a9804f06b2023c5b381ed01062b92047c04f06b2079c0ff8ae30107105c2098ac6805309240478083171607a46d780288107001402786ad0d4e0b6c5ee8f6b14fe099c0418b0f15e611fc242810f13110b6e002804f1db61f046dc802905b600c401a8af11f162c3216dc571000a0f6a014c005009e365404180291ee10926001818f175e162c2b79068811f0f4400286ad0a1a141c0c7808f03d2412476d858b07d6194c8238beb0b760b820f4c3d1000a1ab42868507031e2e345c585950b163aa432986251722246c5c9868b15f5023e002804f0f8236e40478b8b1ed62c0401a86cd087601c43238b92811f1efc6be818f011e2f742c583eb16ea3af422f8b1e811f1f046dc8571000a013c315808f14f6105420b81e90b1601c4124843b00620f620f4c04f17921dec3488418811f1efc6be808f038f013c0b2c35f06b2054e6e580e0811f013c1af835306b209f4047864704a22dcc7c5825f1e4a2bc2047c005009e2dec12f8f2514ca105c57c40838d5a1a9c6c240718d5a1a9c305402b8d2200aa001c00309ca118c00184e500b7141c28584ac809704740b9402b8d2e2e82001c003009600ac02d86931731016e015804b0006016c00182d880b71a4c5d2402b811e00ac5ec8bc70d560d64354805b0a9a29dc33c405b811e00ac5ec8003178e2eb4025804f0d5a1aac0c7805b00e216dc2b4868d108101c65cd8005009e0d641ae8b7100e22bbc2168a4d168e0c44346849e80e3019401881e9043e16bc5ea8cbd163a01c4383808280e335f46fc87bb1d2a347c5a382ef0972350202dc6570de1012e001808f0056001402783590d520d740258bad178e2e6c5eb8bd917ca2cd401c805b17a615d41ed877d1bf201c40a98b7103d2347c57784b90939054e2c786ab000a1ab40c781c680e3012c0158003178e2f5c35386ab011e2f6402d8bd302a6013c5f28bad000a2e1459a80390aea0f6c3c087590efa37e41a9835d17b614fc2fb86810c8218941d78bd50f963a945858b1d099e08cc153825704be01c45b8405b8d523e0c5ed404b8d52012c2b8856d20422eac5d78f83176d012e027835900961f043df87c31b7237e43858ab700b62ecc16d816515e90b6e2cc8f6680b737e40478005009e063c2c78be505b6016c5da8b2f09c210b457480591dc913866fc86ad0d5622f42b485b71c3e2daa02dc00507b60004774404b956e16640018005009e0d640258be505b6171c31285f7176e2cf401c83db0f0a1c3402d816515f1016e02c805a85b7013c5f285990006023c00282db17462e54596803907b61df46fc84e11b9e01fc5a184b900c60fba270c59907d2001402783590d520d7454c8b6907de07b425c8ae7093b155c526831085b7013c1ac820103d60b6c0b28ae285b7163c00286ad0d56063c0d78af7038f16dc03f856909e22182025c00517420b6c0fe8b8e8007023c015800509c216ec0018bd717de1664810876b16ee012c3df81c705b7171c31285f717e1071e0f38b8e80971dac5bb80650b321aac3548df907de12e433c85af17d23d6c5c7400389c2023c015804b17b22ed40d78af700622fcc2fb86471722127400141af809e0d640b2404b89c200ac002804f00961dac0e38b710f562cd400382db035e15342c58963043e263c57747ab943a2eb20e3c76b0c4a16ec1f48005009e166481081c716d61eac5948f051df21df45bd86470c822dcc5b38b750f9607fc8158aff15c6046421680928f57071c3b58b6b009e001c16d81af0b16258c5b98ae316ce00c424e476b8d561aa42db83090cf5071e2dd9021000a013c3d586470c822c5c3b581e71eb6087c5d8854d038e001c59c476b800a013c5bf81c71656001c16d81af0a9a258c3b58ae4962f0d64354877d1bf2347c567c4b91f66155a3d5c5bb0a0e142c3d584b48097138401580050d561aa42fb87ab159e166458b86790cf612e426a830900962dac5948b3f1e0a018c77f4b1789c217dc2db8b7b09c2)) (q (ReplayFast.packedGroup 6 0x20b21e1c31d07a2047462283b3047224cc6d188e286131d5c15241eb87a2170c0f58d42851335fc1a8415387a20b6c0ec82670426350c67a859b02a6046c08e8c5f051231120a9c15307a20b6c13382131a8633d41078d2117720fdc1d982a7105a24cc0888095188a07f4227848e854f0f445dc862d1a9235140fe848f089a36420a9c3d105b6099c1098d4319ea083c69081d90c4a054c1e88d430b360a9c1e88cf50c4a0f3c69780150042352432086471a8e351412f85db08da183c06a87cf188a1f1c3f442a787a218946908cf51a860ecc2cd82331a9219043238d471a8a097c2ed82a71fee1d520a9c11b02a6317a170ccfb07f633b216ec37b1d810b6e00a801b1d8a099a15ccca10476354a13bc025002a0f3c1ea82da84cf0f3c1e8826704ee0fdc2ac85510b9e0f3c1e8826704ee192460c42779b52100420584071a61099e13382dd0c9209dc15c42dd879e0f4460c427787a20f3c13b83f907fe305a16dc4ad0a52052a0d0c03b03410ae61e883cf18350aa61e783d51565099e2a8855907ee099c1e783d11b7a173c61042678aa215641fb83d105520fe413342a9879e0f441fb85590aa2304c60a83ff0b9e305a069c0150042150429180d284ef304c2028c1c84cf10142e78c1c8407157c2a885410a4217ea100c5db0bd907f61e983d50a7a143a0e1c3cf038507ee32485ce83db019412f87d51c2907ae1fb81e98ab215442e741c78a3a111c7b141c3975636420d7c6a91b2106a63158ec8834f15342aa85fe83130bd412f81c282a70ecc79d410980d63b1a02ac055021101062cc80ff023a046c6208ced18b6025c02082051b423322020cced023a310408d8c5b012e166402080ff08ea316c6d081891991053e2b985c6821300bc7a3408385861982029c3750bce145435b404f847a172a015c4490952126c32386b90bbd001e11d81ef1be900162da87dc8003013c00085911e1e0d7c1a981090002001c015804f1e920b745f29055000a108c210840f00a600042108423029e00ac0278f49000e0b7482a80050d4e1aa4041868f0d2e1b9c3208bd915de0ae42db83fc829f013c00280011e92001c5f282dd005611ac6e98487081e1084211905506a60d6435386a900a640fc04140538d522cb45cd8ae7172e41042db8b691e4607b402940bd974a020e34b8bda8057013c0008f0f0056013c0038be501062ccc0008f4905ba2e6482a8593000a374c2118421081e2bb45e38bb9005a080402c871c80570d7c1a9844b08920942003c04f0002020c0158591000e141c28584b08057020c000814f084200ac2cf8b9a805700040a78421010600ac04180bc80571a4c0158bcc817b02f45eb414f809e00041a985911e1e0d7c084cf6d040502f634a8bc681071724000407197921a5c5ce405b80b62d9c0f58b7c80c32efc5f584bd1795016e0f381fd16d1014e3838d4f1b1d00a626c8bda80073b1c25a4001800600a42f0800100b601845dd805315dd01860278585034e2bac2178277017a0aa40388bbe80b700040148003000a013c02d8ba717760f1c2ba858500c21c7c2dd8b3117823c143be8083178a040632485d08107164c2d385a90b5a2efc5e18b6d0bb619340c687b680c3000c5cb8101177201842d4868f178501860018061172e1614014804f0d5a1aac353818f0ad2020c465891f118e179423488c08107000c0fd8b8080c32e5c2c28005009e1ab4355818f00c215a45c081fb117901865cb835906ba16a42d68bc3160a2db202dc1a700020014027835f06b2016c0a98b8504c62dc202dc1a7170a07940e38b708003000c0008b4b0002016c001806101062bac5cb81af20890186030808380a62c8a030c5bb00062bac5e081af0835016e000800300c22efc041814f0b76042402d414f80062efc03d85bd000a013c5cb8201029e10cc5508a7a829f2efc084caa10bee2f12041c029000618b45c04061800200a4002804f00c216ec22e8be9010618945f685f70d222f2a041c10916ea020c7b24109896e0c24748408f83da015c70640618002042422e84150b7a0014027835906ba2e7c100808f0e7601841888b4916ea29c417b8ac08213000422e8bcb0d2e2e7a047c5b520990006014856d0b7a001402785db0c4e1654000808f0212053c5bf8ae516fa0ae41e380310352171c6dc87c30e161bcc5a0826717061a443bd8f4303d22e3a133c6a9082a134c53e88b91cc229e43dc8671172107a6027818f0b1e2f9413341a98b2a189c2ed856d000a013c3e087cf0b8e3d9410081a916d1053e084808f029d06a675680e0829f001457281c716ce07b4733410980062e02047c00300a62e02038c0410c0e013c28683dc800301c40008053808201b420b81a8800301c42ca80290c4e15b4002804f06be0d640008ae903fe171c3df8d7d00a6054c5b5405384be3c92000c071005215b4002804f0f96014c0848adb029e2bd40008db90f823b6c04786850ed62bda000c005009e3a04342800115ee36346db8ae2821300140ff8edb01071f046dc8e8680a700a4002856d0f9601c42de804f05723b6c3df87cd00a6020c12b825f01c22bfa041c5950052189c3284053800a16f415c8edb0f7e1f3403885950052189c2ed804f00a6183c12b825f01c22b8a029c04f000a00a43138edb0062181c03887c30e16014c0f481090f7e) (ReplayFast.packedGroup 6 0x1762f285e711b901062388861006b025c02083f70ab2154401a80df00b900d601a80e307f20f3c1ff8097175a07f40694097806a13b44394041808200d404b84770a3e15041e983d5035e143c35386e881c7099c07183f70aa215642ea820d042607642e7863f0c8a19243128149008200d41e883cf19323b646668d51193e08ec02f825f1ff5052607183f70ab215441e883cf0b9e192469940e381c600541fb801b04ce010404683f70036005404883d1079e047461f811b18b233ac07f8d310ab2006c0ec8149192a0d4411c87310e6a35f43ac8ebd054a331c12b86551b9105260ec83cf07a231646758d31040a3d3466340e3808200d413383f70aa20f4400d8015080a023404880ff023604740ec8cf718c2311c0718cd104ba054c64e820f10ba21346d18149036d054e11c830904f1038e1e88c4719ee08241028c9d04722174423837b07760d5c12540b3873a380a04bc4ed1259017673885ce8083025c01a80e307fe017405983f70ab215441e7804103f60ecc677404184ce047408d80ff006a038c1ff805d01660f3c16d81d90082037c1048cef18ba310c74e8cca8083076408e811b07ee15641e883cf008230f462b8ce10c92084c10689b9191e32ec68e85a51e2235fc73440e384ce0fdc00d801501220f3c02e83d101c634c413381d902a6345c107820919d63254663859b012e046c08e8c59051230fa0a9c3cf00ba0f441d98cea81c701741e883cf01be33ac1d98d1680bb017404bc01507ee006c046826680bb02cc01a83f9080a0fdc2ac855107a201741d981fb19ed017602e8035080a0fe41e88ce301be33da02ec267023a046c07f8035080a0fe405983f707a2054c06f8c4718c2025c0e181d9041e082464e8cd104f2017412e80e28387006c00a809081bf099c10a80de82a710141fc83f70ab215441e881fb1a4502ce059803501a6037e1fb826700363b1c2ac83cf136902ce01a826701660854069c3cf01bd02ce01a83d1079e034c05940df81be0fe41ff8d3c81bf0f441e78d33080a352a069c3b31db102ce1e883cf19a501061e7804107f20ffc68c404187a20f3c69184051a2d00d605982db04ce00d41098ca301a6070c03280df01660b6c0a981d9079e34ec6ad805f00821cc46328d7d1c2a35720e1c0b304ce0b6c01a820d19b1037e16d8267006a085410680d303b23394658806501be1cc46be8df91d2a021c1778d011962169403285590ac61c5c33f40df85b6099c01a8213190a054c67e81d907ee006c00a819d01be30ca059c03507ee15642a881fa80bf08ec7ba40418476407201ac15301a60b6c0ec8267079e07ac01a8625008234d46318d530aea0a9c3208d5519f616742ed82611e7e070c0f687cf19aa0f5c6e88209040a349c0038ca0808300d40f5815301a60f3c1fd8c5b1a6e33b402083cf01a60fec16d8267006a07ac62d81531a6e017c64b83d103b20fdc00d80150e6a067406f8ff880bf16640ec820519da3324788874100831f4479f8d390c8234ea01ac26707ee006c00a808d03d6054c0698267079e03fc08e82e1008234d46318d531892017c01a823d087a025c78080b28083034c16d81d904ce0f441e783fb1ff234dc020823d0c5a093c47141ed9aa6176c0ec81c30c1e33543e782050f8e0ae475541eb802a0fdc00d8e6f04cd070e2ce81ec82a7099c1fb8153023a11440f541538386054c32286471aad054e1e98153089a0f54287855f0aa21a9c1a9835f0002092c2fe41c382a6113406983fb0385054e06982db03b2099c1e883cf040603fc08d81530c8a18ec32382e11aae0fec7fc80411a72316c64b805f012e09841a880e38e36038a101c3f703d707ac1018647054f355c06983fb079e34ea101c55f0aa217ec353820283d7154432287150405054e0f5855f0aa217ec2ff87fb07120a9c125835702a6328a153c2db04ce034c0ec8025002a0f3c10981a302960a9c1fd8040854f31246358169107907ae2af85510bfe17ec1c4819704960d5c7cc41538abe15442fd86a70ace009400a86bb1fc1034e16d81d904ce157c2a883d1079e34bc0a98ccf041208141068d2119ea326c6a1803b055e0f0c39a871301a6046c08e81eb18be31143168239016635246a2843b0bf61ae415440d384ce0b6c1e88153199e33d41028c9b041a350c1578bb907ee0a9c1ec8d450476238c12783db091e07f406943db87a22ee422743d987ee0f4413382db02a6333c67a820d1a860abc153882d1772080c22881111889080e24781fd04050f0e1e883cf1a5e15f401d801500420d443da8007188a08cc1ec42af87a2099c16d8153199e08246908cf5040a326c1068d43002a0fdc00d81d90c4a02340f5c0ff023a31141d98239055e0d420a9c3d105b6076413383f7003600540a98c9b03d6348410a8cf51a86166c046811b023a317c622828985123c420f5c1eb07a2054c16d8cf5063a0f4464d81b9079e34bc0ec8219076618942be803b0c7e19146a38d4504be08ec7fd800683d70f445dc826707ee157c2ac85510ac607ac1e1811b105a35240fe848f1f92060c6c8852d11550f0e1e883cf1a5e054c64d803b05b6076413380150042317c1e18d21042a33d46a18ebd0e7e37441a887b5188a08cc11d83d9823a03542288d4487870f4467a83d118be07ac0a98c9b04ce097447e83c30216))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc2d7821f0b5e0ffc1fc8bdb036a2eda0a9c00116ca07bc0a98bc50b4a01947888e15164a11845f6415380022d940f78e6117e6168c0c48f1117da11945924109894a2cf204bc5af043d012e5c981d900022d940f881db15f204245bd4041802a094412680991b9900d600a80bf1cf9005604b8873002a148c0208d91006a218429f804a806b025c1444015806a20f400a818110b900d601a880c812f00d400a8f9080bb2d342618bf2806b00d423c8872806b154423d85630a6e00d4294814700ba07b4330815280bb00540f686ee806b0054154885c802b09d400a402585260e643d14015806a017400a855f0aa2033c43c88671b8221340f685fb110217940d7805d10f2025c01288870dce18346b1420f865a377a100c53318e107a61ce85d881bf030c125405d88f6025c439801506f60ae437c8647021a3f4a01ec1490efd00e636c8dee802b09d400a8035812e0f5200ac529002a3642018cc7d006207bc0f981db197d00c613b81dd152d00863cd84e90ee1006e2f48d66802b1a9c35480970036005401a8873004211a446c89471296251429985e71ace370447a40218d4e1aa404b801b0abe15442fe805d0061006e239846d002a00d4353894711b20a9400d855f0aa2180c010893f0bd6037a00dc01b0d4e025c2af8551061217f401c846900b900e635386a900631b9c5f3401b802a00d400088d903d219243228b6517ce08ec5c940158a0e156400a842b009a0c244dc8152802b0d4c1ac86a70abe154400a81990bf90056153843b054a141c1e8801b002a0f4c1e7845702320b6c01883f7041d00c621d8001004a0f3c0188bb116fe2d545d686270476238c23f88d88063000401283d1007200c45df8b571702189c2ca83da807315d40008bd516b62e14314878b04760802018c5750002009400d859900622d445c6803b0c4e39e40ec81f9007a2b92018c575000218b41ed80311cf207640ff803d15c100c6000803100722b841648b2685b7000401283d1079e2e2c5de8bdd16ba2ebc5e9862b03e6167401d857d07f639e2153c2a70abe1a9c2a88603054a0c2401082db072e1a9c1e883cf0236122c173893f11b217ac4a34397854e11cc1ac83d1002a0f3c0bd8df305ce2182184c35306b219241e042db81be19245f340df879e2ebc1e88bbd004a2f4c1fd80de80430054010811901a90a9e2af86a70aa2180c02e8822854b0094794420f811a0b9a04bc0410a7e025a086c35f0611025e020853b012e11dc0208559003600540a984f313720434046886107a20f3c152410d8ab201040a985510ac613cc4dc866107a2006c00a83cf0906083c0868091054b0b9c6c841b79b4a33720a9c1b702a5009616d802508ee21ca144c87309e6010213bccaf03c2339a06cc39f1f35034e25382e2804b0b6c1538277004a24f423d818710690096299827707b20b6c320863b01b20a9c30383d1004a3a9c06986cb100a1e6429c84e51f1d034e1c98397122d00962998277004a0f6416d86410c76036431f82890a72034c1528187030a051c1ee42a589d224a2144c2db0c0e1eb46b783d684ef00941bc840e81b30a946858288804b0b6c31d864107b20a9c303802504ee2172012c2db0c820f6429b8025002a02542038337081e0d341bf80d8881f0b6c3208e3c81b30df471480d8880f14dc012801507363e6c1e0837d029603621fecc8d194a079c64043dd9022122c44e427790ce221c289853307261b2c15482771a16220213bc85306e20f3c3ff88050fde1e6435a85390cae139413b84b287b715c401d81f31cf10f6623682da87af1b2c1c983990c3223ca0eac0ed03a9017602e896711ce17a44ab42b9857220f202fcf150e62017a1eac83d057221ca1e1c28d1b310c26000824c85cf06cc81342e180020d7c1a9824c85b715642af90351b82188a15cc18310190abe1b58d6a854f0a9c0d7c529035d0a9e1538187030a187440842a9830a20f2153c47b0c2a3e8c7128820854b145428989568513145c28988a284cf1b8437c42058ef21fec10242138bea3eaa107c333012908162ff8d0a83d70de40f5416f8a5a05ba101c6ed025507966458c7f03ca30020fec36b18d907b6353852f1b2107ae15b832d05cd03662af8551002a008443381eb107a05a40f680d90c06314442385eb110107ae433855f0aa207ac45881fd0c0622342f58c6e83d7219c00a802103da03640f58c2883fb20f40f6c873030a38fc42e41eb815a211a0dbcd91036e40620e1c679157d06de1e78bb700022d9401d857907a22f141a986a906ba1564012801b0ac60f5425a81b705860b940e183f709e23cac33c877d0f0a2fcc6fc86fd0f7a067c5a6872702be0c1c2188b7b03be2be20e1c86107a22f141e78bb7003600541fd89431e6a2f6a0dbc025002a052c0db81c309e2012c48441c38d52244c2ac85630cf22afc48541b780022d941e78bb70af20f445e286a90ab2009400d8563059a2e940db83f709e23cac33c877d17e637e43de8b4d02be0c1c70f8b7a836f1a9c025865d128d012e1e88bc5079e0d4c00d80151286012c046415387a60f545f8850e829337ac29c410d927e25142af855107a60f544a385fb0bca2f9c28740e381c604340898c3481c730340888bf681bf00045ae8bd317ba2c342228b8a812f14843538d9080bb01744a885eb11c5) (q (ReplayFast.packedGroup 6 0x16603e8bc500aa2f4435586a90a1601645bd8dab00aa00a45e84059805200045b281e107fe025a02ac07d178a00045b285730b7a000c35586a900ee01543b58b7b00b22be405e83fb176e16245c98be70c5a034c6d382ef1d2a1cfc6e8806f0211034e0008b6517262f9c11d835f06a609345bd835917da09f4325825f150502f600180550ed62dec03b800116ca15cc03e8bc5043e16bc5f680819eb62e4a02cc00300aa1dac5bd807700fa2f142cc800116ca0d64354802f0806087c2a685af17da01645678f5680b300045b286ad0d4e1e243c78dd10f861ed40a782330c4a189c2fe8be680ab01dc03e8bc50b3200045b286a70a162fcc02a8af9005e016420180bd169a138c26187bd15a61e243c8878f1ba21c343e18b9306a21ed40408685029e08d454a40bd80fa2f1402a8af9080600045b2802f17e601dc2cc85730b7a0f240c586a70d5202f45bd906b029e1c9c083862505de034c74a8e9317ce1cfc3a3866b0cce37442a58ad70bc61ed2083c07d178a100c0008b65005e16642b986a9020e057433781531eae37ec6fa415d9d2619ac55e4153846616f4393840300022d9401785990ae60f240c586a70cde19a47ab87890f1e37443dc87c3033e178c0a782c317ce18942ae41078d4e1aa456b866d1575039e549866d1515034e0008b650d5a1a9c3f382330946262c5db40bd80fa2f14001830717260054201859900022d942de86ab017a053c393862b0c5a2fb41828be6817b100c0008b6500b2041c588802f0b321f043df87c31ba237e438587b51eae0204119823b097203fc5f3801708a23faa03cca7d0cda29c202acbf300ee000c1af835900f201a402a820900e70c1c04981d503a1015603e8bc516f601a403b800116ca2e4c0398055176e01445888f5504f101ce03e8bc50b7a0fec0398bb680f32fcc03e8bc500022d941af835306b20d742858b4d09c6130c03c8b7b06361f4c17d83fb176e16245c9824d17ce08ec546407980fa2f14001820900d629e404883fb00862eda03bc00116ca07cc5c9407389461c9a037c00116ca00dc35586a7033e15ec1618e4f17e10156251868680a3047464140298d162fca001c003174a00a48168bf30d121a3c5f880d317a100a65d280010d560d4c35386a906ba2f6c05e869309b22f445f8867b0a9a06ba001c05100aa2f146f8800317b602f426c84d117a1000e028819100aa2f141f585b900522e940008b6500062be40fa802f06b20d742c0858317e22edc3ad87390f063a645e88de307ea0c5202ac01500a206440018ba500022d94356835f0d560d4c1ae805517b616b42b485810b0615fc6888bf112862f9c5c9824d059a08ec543405587d201445d2800116ca000c57c81f5005e1aac1ac86a906ba142c201857300de2d3418a80550e1237446d58153033d01be028830f09b101461778ba500022d940018af903ea00bc1ac86a906ba2dec18983111cc22f1474a873f0e8a3744385875b1e962fc45e8815309aa067c327857317b500a65d2800116ca000c57c81f5005e0d64354835d00520bbc028806f16f60c440ae8077178a3a5439f87451ba21c2c3ad8f4b17e22f443278153202a2f6a037c3591f9501461ac835d062601d418a4029974a00045b2800315f207d435686ab0a1600a403c8075178a2d340288bf309c60bdc2618a731572072c4a184031c42160c5ed40518d561aa463b402980522fcc02882ab178901465bd8ba500022d940018af903ea169402887450e1e2d340378b250fca2e4a028cb7b0b4a00a45f98ba500022d940018af903ea00bc35586a90e161e0c7a58bd100a22fc43ad87311afa04943878b4d00de1354592868304d216bc5f64051894640b45db832f17b500a65bd8051174a00045b2800315f207d401782f5010e1cfc3a28dd10f1e1d6c5f8802900ee2f140398e8e80532e940008b6500062be40fa802f16f60144043873f1ba21d6c5f887450f1e1c2c5a6805500e600a45e2407395f23a844a184a317a100a61ac807302fd000e5d2800116ca0d7c1ac835d0a162e4c0f7800300ce01ac0368069164a09ec5bd8bc5169a0c4412e82f303da2fcc27184c31539000e0738029036a141c28580d304223acc106800284231aac1ac86a906ba0c4c18885a920e1034e00086ab06a61a9c1ae80d2836b00a4073800106a61aac353835d036a034e069901e836b40b45f98ba50d122fc2014cba501ce054c01441af81a6394a0a9c00116ca0b341658bf1094e2cf2014cbdb01ce00a418c8bc500022d942b98ba5172607bc0a984a3176e00ec1fd819f0e721e0c795415397b62e943498bf081cf2e945e881af02a62dec0da835f06b208441068dcb01cd084605e8bd0836b1aac354850b036a36ac26d41b597a21fc45d28211035d062600a81910d5a1aac1ff83f917b62edc2d685830ad1054e5e8800116ca2e945c981ef02a62d340c48bc51e36308c39f8dd104a106261ac835d03720c441558b4d03722f440008b65174a2e4c0f7850b17e6137c2608de504323cca0a9cbd1174a054c73081ae82a72e945c98bd102a61cfc6e881b900022d940f7835306b20ef41af8bc5036a06245f6827d04be09441d98aa484a300045b283ff07f22f6c5db80af0b122c440ce8be683db000435586a914c63fd472241b597a22e940d7c68f17e506260008b651726) (ReplayFast.packedGroup 6 0x1aa4126805f01cd020604b8aea80c3000c03c807500e61dac057806080eb1dac1af83590a1637c46e58dbf060e0cc426f853f0d010186001876b06b205ec183806100fe044c35480750bee18940408ed5140102060008b6302722f0a03ac50b09b6287a030c3530a0e0d640bd830700ea12e46ed817102fa048c03f81130006012c039876b00020d7c35386a900c21b9c27a8647049a25dc08c8b09009a3b2c54840618d4e1aa429f80610c56020423c86e513310206374848d132901e603f807306b20204041876b06b212dc03c8113015e05f44c480ed1c0102be205840303662ee45e184a3049101e625b80830ed62bdc5758079012f06cc1ff820680f31aa403c4083800207cc0ff8ae080e70d640bd806b04120d7c1ac807280ff012c001835f06b201fc5b3808315ca082403580730412024c035811b1e11020e3b58b910b2e020c1af8359012e17dc29f86250d0202bc2018b811b9636fc19880e0815f07e41ac817b029e1efc27a8df90972134c7ab8b80812f2e443458b8280ff00040dc807f0436020c03f8ae503c2025c5c1840b1375025e041807f15ca078429f809717020d6427a84d302f5025e20189ba80ff020c0f0859b0d4e1aa404b80af017a1b9c3238b8b01a62e0c27a84b9020e2e0403283fb16fe128c2528b8f165601fc2bd410783c201b42a384d300a22e445a08b011e5e39ea069c6a707fe1014345869117022dfc5c88b8f05560cb472840bd8a7e11e45c183ff080a2e045bf806d0e6d02be35386a91cda1a0204bc35306b2141c0be8067023601440468b0102e600fc5958169134d020e0008b5081030c1c0bd407783e6076c5b8406f8a0e142c77e40638a1a141c285825d1ba9017e0008ae104762bc2026c00100be01345ae405f847608e4586405d80020d7c1a9824b1b16043202acaf300022b840f9857100aa3b6a02cc62d0aea00ec11d825480ab3b4c3e0404d847a2bf2025c0030a0e142c02585ab0c92013472f89b90959012e001804d0095013e0008b6716a2077c572404b80020d7c001804b00aa0d4c35486a70d5a013c12682150d56192437386e908d60ccc80f8059207a151423340598a0e142c2c18e1b07cd015632485d6809f15fc32185fd0bf61144125404ba05a00a618587f0800700a45ed8003009e012c0ec800116ca141c2858b9303b62dec2d68f028007013c0ec802917b600045b28003084a16b402a4003802a01f45e2802917b6013c0ec80030b063c2c5f985a100962cf40008b650d5a1aac2858bd109b612f402c806312821e342b487290b5a2dec0ef806515f2010c73b8b4d05f6054202ccbd1009e01f45e2800116ca062402acb7b03b62e4a027c05500522f6c03e8bc500061aa4285804f00b201745e8840115f208542148f690bae390c24084db09d62b6202ec00300fa2f140148bdb00aa01640008b6506be0d4c28386a9094a2cf45c980af1622092c0ba823902d2291a02cc00116ca0d7c1a986a9176e250c1fc821517a23ce45c9824d17ce08ec530404f80aa00a45ed807d178a000c0008b650a16016402785a90ed640b402f8b7b05de0c2c2d28e9509ba1cfc03b8dd11e1610942bf894317ce0bb40ce811d1621013e02c805500522f6c03e8bc500060d642858bf30b42017403784db09c62dec03b804f1286104c176404f80ca109421385a715f22fb479c80af17262f9c588810f009d01de03e8bc500ca01540148bdb000600045b2821515f2250c5c9802f0b0612940248b3d162208e403b807f99221cc203bc00116ca1aac353857b0336020c5f8405d97e6016402a802917b601f45e2800300ba2d3403b8bd100fe082c10a8b7b15f2250c3a1810880ff000c03e8bc500522f6c02a805917e6017403b8bd106b20d742eb866d14e60c6c2d6842512860bb424684f480ef2d345f9835906ba10040c48af916f60c6c10a82fb14e5017602c805500522f6c03e8bc50006379c5bd805d0bae19b474a873f1ba201dc5e8840104a22be203bc05500522f6c03e8bc5000613d403b8943091a0bb203bc00100ee2d9202ec02917b601f45e2800300022d941af835306ba085457c8943172610042c18bd1094612940248bf1167a0bac588824b05a208e4544405980aa00a45ed807d178a000c0008b65097201645bd805f17e612f4339805d17a23a5410a873f1286374403bc4a3094a2fc42bd8b3c80bf1aac35485a90cf101760148bdb0bae01f45e284b9097a2f4423b84f480b312e46f3807f00b901560148bdb00061aa402a84b900b22dec105807f157e29f202cc01500fa2f140148bdb00aa1ab435586a900b22fb42d38b9300be15a44a484b90d561aa40e1405f80022d942c1857f176e017c5f3405980fa2f147908b9280ab00a45ed807d178a000c02a805917da167403187910e8e01bc5bd80651c2a2e4a037c50b00dd018e68f83ef16f6018c6f38b4c80b3005402a802917b601f45e2800300022d9435686ab0a16169c02c88bb0ad215ac2c18bb71da61e2468f8b7b00df379c3b584e280b3169c35686a904162dec2d280651a3e1e443a381c504ae18fc311405580522f6c03e8bc5000600045b28a79041608545bd8af9172616940328d1f005e1e443a3870d038a38546928bed052618fc568402980aa2f4401480030ed62dec03e8bc500b22fb402a8bd107fe00045b285730101))) (q (q (ReplayFast.packedGroup 6 0x1cc53540638646010e5cc8b7d080a018c0218f41090a01ba02ec3590052000402585bd0432016c02e802900020d4c1ae82e314da01ce039805480eb00a4821800280e71aac28386a70a1619842c684ae80db3944257406b97320b345e6406186ba0d641898b9916de01845e7406795ee00045708ae706b20d74571831300c30774082404b80c2012a031c3b317290186001802915450156000805516a62d841678b2680ab2cec16682d116590136000804d16a22c0411f8b8a80a3190c2fe404b8052000c02a804b00020d741a982e3170a2e6c1ac83bb076627c2025c0510002012c10c8359007e01ac209808c80ab00045ad8b9b00a2012c817821900d60b0c1658b35007e0d4c1ac850702f6049c300808d006a05ca025c05100022d6c5cd8b8503de0d6402a8bad0096018453682cb00ba2cd2030c05100020d4c1ac835d05c6017660f817a80ab00045ad8b9b170a07bc1a9835d00aa039402e405580022d6c16682cb17ae12ac59a404b80962eec1a9835907f2078c5e3404b80a200045ad8b9b170a07bc1a9835906ba015402582cb166a307c5a3816507762dc418888fa80ab01b4000835306ba3b1c171404b80022d6c5cd8b8503de1aac1ac86a906ba05940258b7117360d641ae8bd906260412028c00116b62e6c5c281ef06a60d745778221005e01541728bd7059a1d6c53687311afa014402e816505cd01765c2800116b6017452d823b04720182028caef00022d6c5cd81ef0d5a1aa45b88057010e38545ec8bd500a216bc5dd81250c82095c311405580aa00045ad822117362e140f7835306b2018c1dd83b314e90156000822106b20d7402a816500a20c4a02ac00104422e6c25b805116e22f6417a805480c72bbc5dd82e708023b8202ac00104422d6c5cd8b8503de0d7c1ac81b900aa19045ea827d010901565cd85f707d9014635583590d520d74025ce610b6a0c4433d40298006012c014807d177601545778b851ebe046c033800116b6024c028808d03b20824585804316e208e45d680651eea1cc46be8e1508c22f5202acb8500022d6c01781f100aa1dac5ec8063177601cc5e385f70a7e1894323868102262f4c1d7823b0aee3f92039c00116b607c401781131c0d018e03a816480c32c2c6c58bd280ab2dc40008b5b005e044c02a8ed117a901560008b7116b607c422e8641177617dc5e3840104c500a6025800300021a9c354807f00aa017c014807b0436018c03086410dce11e4089898880c3017c1af835904fa29940308a75022609d44c4406380f600041af83530806102403c85f70a7e189432086470d0209341d7806316da02bc05a406380be151c031807316f1018e2cd808108be018a040c05702260ab203cc4030816017c000835f06b22d645b78bb900ae044c22e827d179618ac12f81a914ce08ec3238bc880c30d4c141829114ba29ec323810c805301f4001807f00c2038402a805f00020d7c1ac807901020ffc041827d00522bdc5bc8b63179e2fac069806504be14fc31581a91502061c39e4029800601e4030807f00aa038404083ff0106012c35480290aae1fc426a83f10112025c0e480690e6d020e35586a90a1619042fb8bcf1b4e38bc77640818d561aa42858bc3010219046d38eed0bee38ba040c0af16da0d7c1ac827d177e097c4e24079800601fc03080e100aa412c02f800106be0d64354808100f2020c5ab8573015e02f4320864704fa2efc5de85db04be2a14467866d0cca3b3a05ec5f70d162ee2057c00116ae1a9c11d8239177a2c1c3238fba8107198c03f80030a160ffc04180bd012f00045ac823b015d020e1ff800300fe015403c80e12096017c000809716b21a140414097800601fc02a807901c2017c00085f70a7e18943208681012e0ebc39e8b5e81c30d4c086805d0c8e17dc04440d38a1608ec05780bd8bee14fc32384f5009a138c0348050815f40e4044409787f60ffc001807f00aa01e4825805f0b861a1404185f70a7e190434083af0e7a2fa42518bb0810714341a985070a1602245e680430b1a12ac037804902e22ccc21d8fa1006e3f8c08881691636046c4c2407996da0ffc1fd8b6f00e72dac251841e80c301fc02a805f0096000c000835f06a60d640308073012e01e45a7817b02fa01a408d80510496020c57f409780020d7c1a9835916ae05ec0be8069023601441258b07010708e425f407980ca198c02a904b00fe017c00180010d52142c03c866d0cde347c56a87910f1e136c3a387c30bee38543128641029e2d7a03cc663000601fc02a805f06a60d6428386a70d520d740ae8e93063619ac0348a7d00a20cc40b986810dd22b142468d8280e700043548ae304362bac53e866b0cda3a4a030c05f000201845718ae115ee2bac2b9821f1eb64192030c05f0002018403c80730ae615c42b68b550b122d7203cc0010d560d645a7817b00d20c2c0288e3715fe11145ba407380021434283850b00e63bec10f8f5b0b5e2d7a039c6ab06b201cc0bd80690616014471b8b07088a2efa039c359043e3d6c2d7817b02fa01a418b8b0f1eaa264a030c00106b22de45b18bc300ca15cc0be8d8d08c22faa02fc00103e6079c5a7405580fe000c3b5807300f201d40308af701021dac57b800115c20d640bd817d060e048c579844515b6017c02a8d8b15d1017e000835f06a6) (ReplayFast.packedGroup 6 0x1b9c28a85330b9a1e6c81787ed066235bc2e988d280a335b404a835307760474196883f012a014435488e90322064c0488297050220c407888fe80a31594354855b0cf6154c2e88191031e02440288b7b03b62d92028c6a70ac2154c0c88193031e18f4028827d024a2d7c5a78b6304be19b447641258322076c5bc8b730cda08ec46940918ab6154c2e881910122013a08ec125023a0252092c333205d047641f80778322063c02f8b8516a207845b3405f8322063c02f807716b504460a988e511c2179446d4095824e154c2b280950222210c6cf837906fa1984009818f003e0384092811d01a1024600980190122122c045415d8ab6154c2e8415382a625942f4895282a717ac2f3894e824b049411f823d19150496616823b1871044604a8111024a054a0abc191031e30bc5fa81df185504961bc85530aca1984070818f1a260494655415382220f02092c23b1085044604a8193032a0d841be83b9042e04440928889119222d42f585e7117e231424081831185049610b855b0aa606440c78101006104461dc8379032215940c781250062407c0c78191022200c410b855b0aa617542e8848b028104961dc8217107d04460f28125196e077c607410b82be06c2071c191031e0ff204ac09504ea202205ec031107d02566cf837d0026007c07f80d106f2064400c8023031e042c08880e3186a322465a810318aa055c67880951a0a166c0f080bd1c520234634815307ee3be204ac55b0aa6004c2178fd9042a07ec04a415780260064211808c822315842a981108217367c1bc837d02ae004c00f80ff01a215842a9810b022317f42368bfa8217042c0888c2708c206440888c31032609f4625825f11ee060c44741578026007c07f80d10aa61594330815302ba055c0888c4d08ee053a0aec5610aa611dc2fe415782a6154c2b286610026007c07f80d1186a34240a780e50156029c240889e82a7154c2b286610026007c07f80d10ac218942fe8153186a342407280a71126197445641538ac2154c31285fd0aca1984088829d01ca31320a8c193032a0dec1b0414f921e19744b24141905e197440c4139873e049e1bf8d9e824b07c40ed8c0882470dec0098193031e007c7b98ddc82371fd43fc874f0e0a09141a283b482332164087c18110710436481892f2062248a084c14d2045041e2b08553019e0e1c2fd8ddc820b0a6415188e081ef1a9c1c58d9e81cf1bb46dd40e591a2197447240e1909e197443e40d38722361a05ec8b5014e222205cc6170da502d613f8fa500b902be1cf8fde812f03bc0bc409387520022047c3651f7d02261418dfe805300a4367408586fa148c1a5808502e1021e0be8ed700b102160d880751c91020e1cf90368103118406b407f8bc204da004c17d001205ea03ec5210d9e00a436840798cba0c9c7ed40278c3e186c013407581320114004407382fa0d340b940718a420e2c0b8834b1dea05f40bd8099001100a62d78dbb0bba00a200ac1191c8d002600a800880df0054798406d802a0502035c0150ced01a600a815680cf00548014063802a3ff2030c0151c99017600a80f680b7005433a4059802a3ea202ac0150bdd012e00a8610809300547754043802a371201dc015017100be00a84a0805700547154029802a0f12013c0150ad1001e00a8026800b1b9c09540039b06283a000c00300520b6402580290d5a00ac0c8800103821afc00280428003001c0158191009600a4000802f16b22e645d581f700860fac01d87c117063b6c22e8bca807700045ac803b173207dc2b98dd11eea067c0358587179208ec5c1402f8056012c014802f00871aac354850b1b560702017c04b00520004017869716a500be0158007009600a400186ad0d5200bc5be804300920154312862b200e2e7a02acb7d172a01543208b9f0b2a191c02c8b9c80ab07cc35686a9200e2aac5cf82610b2a111458a8e75160501261af83591b95010e2de800104420592017c6970095001e014804b0056001c32b86be800f06440038b991e262e8420283eb0b1a2e52003c697032200045ac8bcd0ae600bc0448bab07d6117401d845f0b0e2f2c58d8bc90b2a189c2ed80430f9e37440038b8280873c745c1402f802a064435686ab0b1a15a42db81c08057012c2de8029000600041af835306ba016c021821d00aa0174030802f00ce2b845768af5080a2ba42c684ab005601241718add15e22b6c129806280cf00041af850d06a6141c1ae850b081610245ac8bcd17561634255802b00920b8c5998bc904a63e84031c2cb047e296a030cb9908162b9a02ecae308162dba017c00106ba0d4c32b82e50b7a087402d8359005e2b8457682cd07fe019c5758e6106222b7c1798a68805f00041ae83530cae0b9402d840b08062d645dc802f00d61d6c03087311cc235f47578b4480ab012c014800100861aa4353800306a60d641ae81c10d7e017402a903e80bb12ac1718e5080ab189400080550d2e2e0c5ac8b6f1756166c02c864700e101560e0800117322d4c5be8ae716d22e542b9808f0b36015c7bd805904ae2e7c31c8070808700a4000804b0b7a086403a805d0fe2307c034835906a60eec02d806300aa010c1d9869717050156000835d06a60b8c1ac85070d4e142c5378a6b062601b402a406386a600041ae802905c60d641dd804b00c6)) (q (ReplayFast.packedGroup 6 0x210c424828302d1048e087861d021e03c41d780b30ac2156c2b2867b029e123404a86231092220c43a81731a99043e08783af033e048a0efc0f111dd07760b281c483b71b6c7c941d58532017a0e8c48d03863e620e0c193031e3ae402641bf90fa210c2f58862837308947de40c5818a14b40778072832b0e1c6cf4169910621a42ad81910aca065433c81690d6506be19381fc83530ea40c441998926375a0afc5150cba1f8c3cd401187160ba2006c011001a057a083c0b3020d031e14380c6807f00fc79e407181ee01c205cc3ab017106361cd820e83170db41204153847e08da0a0c18d037d04ee1ca87de82731a941364017802e3faa037c38300dd04361d48a5e818f0dd47eb4039872a0d22014c37f07421b64014803880fb1b5c03e405f9086017c059c1a90331017e02f88430322064c059810d069a0dec1c38c4f018d048e40e880f02ca0702086c8491bba06440c983a90c7609f207ec14110b102ce02f8843020e04340e580fd1092041c059410d820e0dec07ec0fd018f223c477818502ca23da02fc8430322064c0c7812300be04e406f813b031624bc44b81610332072c49a836307021a8c28e8153035e093c05180c7124604342f287ed0fee337c654870304b2096c0b582c70ed106be0cc8935031e064c06f8897125e15842a985e10bf63d8c3f68d6f090624ac30e82011271062e148818b0332059209dc18f0326210c09c80df024604ec0e241a9871206ba09dc843091a04e60918859024604e423b814080bf048c02f813903520a3c09d880f030a20a406081648353048c02f8139023204ee1c386471bb9046608c881c8273095c0d4892f0276207202fc05f033204e40e54199832606540e1818880bf017c09cc34d1f31017e0c7819301be048c2ad81910aca37741258105035e1784321805f071a0e943758165112e24e449a89150cf63d8c33687ed1ade1b1c12f826101de314a02fc191031e367c02f817d022e086c45b888902ca0614461412386f63774091839f0331048e1bd8ddd0bc2075409c81cb020e048c0e88f630fda35bc0ed882b03720a341cd8ca71025076e1498874837320ac0dc883083ab064c0ca86a907420d82091c123105e0a4c4b241d1901e048c14988a683530a3c148882a83131a9c55840b384ae06440098193031e07a40d4837b01660b84000824b1c5a0fdc21d845308ca06240c8818f03a239745a78db116d507465ab8db1174d037e1c380de839715842a98193031e092c7bc8ddc83930d9c1b4888a83870eb40cf8139038611e437641c3869a070c09c819f08f20712071c19101c6072465c81e11a0d07260ed81f319b507160a7885882a3054402641c3833e15842a982048383061441441b99822206a0cfc0bd1011066e5fe8334824f17843768d0a817b066c07b83a5017a04e4093892b033603dc0dc8903033e1ffc1d483ad11de24e4100892f08da07020dcc1470335067e3ae81b90cae02f4093819b01ee070c0cf8e891a15067e05e8139024e24ac0cd80f70bc2067a0e1c139122a0ac40cd8e230262070406788d506da0c8416a41c183360e2c29780ff003e06bc7e341b983360e2c29780ff003e1b040dc85f3042506e60cd852f07161b042f080bd0272049c49580f7033f0ea41d6819e824f02f409341b58cda0d520d9c31f056240a20d7c5f51bb906a61ce8150833f24e4477892f033b14cc012413b85460a4c47740bd81fe007c290819b071602f406086df02763eaa05ec19b01ee0ea40cd80f7074a066c0ce8147075e03fc2ad818f066a02f410b900b085e023205ec55b0aa606440c785d1017906760cf86e30dae24e436f892f033603dc2b0855b0aca0e941d489150cf623bc311819d0cda0a4c687419f83361af429088591aca1bd20cec92f11de183449c419b823204e635381388317229c0c2895e82a7054c48140779bba3d8403b418986f607640c881e9073a37740a8863700ed05a618e831282a7054c0b2c16910720ebc0c088090c3a05920b4c1691072060430e880882af029c0ab4169907205a42b2855b0cf206440ca8189063a392a0c4c87d110621a41c983690326063c3598c050ffe1fbc7b18d810bc2060407088091ad2150c4218175850621220b4c169064621520b4c883072605a4602886882e719b442a416990720da41c988070e0a0ed43ff87ef02d205ec1a683a910fa21247b182830bc2377442141698032008c0af41659cd613320a9c893030a24320a7c839030a21ba0a0c809024f061c437412591be0a0c47b40f18322064c1d480f0823b1a94112860d04d902362ad85530322004c00c818f011a173c10d41058d520eb46cf40e581ca041440a829b1055039640e892f053a235204ac095119a23bc14d88f8812b025446a829111c102561418287125d02460c8818f191a3864674405184761ada026c39f0026007c04a86a90d4e0d4c048805107821b9c00080e5009a11fc13a80d481cb025435386a906a60f0402886470dcd014604a8353078202440288553012a1a9c2b086e5000217f4072846b02a503962a985650d4e19845ef8b8b029e0a742448140812301442a98565012a1a9c330856111ca03945f880910dca17f44708bdf0bca11ac46d4091831e01442a98565012a1a9c33080e516c22e3c0c88b7703b622d447286a911d22fc400088d111be) (ReplayFast.packedGroup 6 0x20940598816824b395c1d68ed71c1e124404f802e8247044c42d83ad06fa018205cc0b90ddd01f603e8870823333741418d60822f125c0aa813d025d04460bc80eb81d603a40034069907601f443881110a2a21fc28988651c6201f443881110a26219428a887f0d4e202c089806910b5044e03e818710e1044604888851d16053403e88710a620f341e484c71b6a1ec429c410f81d6091a083c1071bad042e2f5844281a30e2c0684107892a013a082c527002504060178e5681fb0e2c072c3a500c103861be80d1873e018205ec1bb0605024e7458dad1c46019c7074091817a0d1c068407d81c2216c03e888501171b742308e4880fb01f4072808b012206c402f814d114a024c6da88011b823fbc44840e581c2216a045c0910a6a017c452407d81c201f4045846b1249022e045816103620534072851d015e21fa045c09110d501f604881610a360404082851f00fa03f42a0895b0dca022c4ac4105820203940a681b08203024407084711242249c27580bc81cb1a941e683cb0a6a1e8404940bd8d4a0f341e483cb0a6a19ac3d4407d89ca146c0b080910362053443586a50a6a01f2048c4ef0122017c070810508ee038407f846b124a11c40488523000224c405e89371b5a3bd408080bb0062116205ec0e11b8223c42918519017a382c072836311ae24141a581711ffe02ec09e803100b103961b880bc8123038442d846b01fa024423b887710fe022c432409181ca11ac04884711136228423b88a9020e17842f28d75115d041e2e183c707920f2c21f87970eda1e4c3ec840d02263eda082c479103d03f629086e30a810246288854101c2024437188990a362492048c091115e146c4aa407d879a0f2403e40e188d6038443240f1806205e2070c0e108ee21da032c3871b8e02ec0b880c900c9038607080f108e203f444d80f71166370444882910c1a170c31987d71ade30447f388951d4e229207bc0f71c1d03f60708071075a03f444241019dea388c6d6838b0d4e404c00e80291f8e016473284391bb103f607080710752212c03883a508e2215c0a3860d05220c8c6088803100e1c0438286331f3a170c1b2890681c3038443f40f78dae0202078c18101cb11e440540e38a460e1c6e3806702e103861b585190179037e1f08ebe81a30f341e4866b180a14d425d40bd878e0f2c2f284471ad501f603e879f098d02ce66e85eb0fea1e54221408b878e0f2c0454093879a0f2433584ca8123147428c88a0811b17947b1408b8bca071a043c22b069e0af41268d9d008e001a042c5f50daa342a041c39503760a2c135407d87960f34391407786460c844f8407580b605ea037c3671fa101ae28a87190efd01a61be808280530e2c6bc4013802600a2033c01300e9009e009802680cb004c049400980260022031c01300f90186009808680bf004c04240418026010201ac01300690176009806e80b7004c03440598026019a02ac01300c501460098fe0809f004c030404d80260172025c01300b5012600980588087004c02a403b8026012a018c013009100be00980428047004c01d401f802600ba003c013000d00660c0899e8027007c0c780190326004c0c8805103b2008c018804d00ee0194046808b0c42013c0ae833b01fa0e9436f806b0ab601440ec80230062063c032819100260064046808b0c423d840c9804d067635a40b2805e811b195403b40658062013403240778062013402881d9067100c602881d90322063c018855b0aa60404011405f8026007c068805111aa207444b829702ad0136011805103b2156c026837b00ee008c1db815080470234026823300be008a046c02300cb014402f8295052e0a040ef881c804701440c8818f180602440718cb9191a07642ad85530032008c2ea8e9f07ee10c420e8cf31a0633e470480650b4a1df46fc8ee307de3a3463984b91d623452028c83f017a03dc04680e501be187405980f100be05d429b86eb00be24d432a83750a2a24e42ad8565031e19ec48a877f0cda1ffc65687ef00a1037e072808d01ee20fc05e8193031e037c2b0855301c204141c187790c0606fc68641058aa61594330811681c314dc05985530aca1bac3778105020e0e0c33080e10c9240bc19a8ea709ea3b2c67f40e5811a14dc41f80bd016603f204ac3991af5023641f80bd0166023404a892b01ca075441440e58326063c06f80f10231025641f80bd01ca02cc0c9818f01be03c42468094820f06440c785cd1e4d039641f80bd016611dc08380e4811b21bc23b883f017a03dc059810702161ba430e883f08e20232085c5530ac217f46868111090611f404640f7907e02f40598191031e03dc1c5810b074a043c685819b0c920862087c83f017a03dc1d280b3021e0c348174119824a24aa087c6450217070c07b40b38aa601340598565020e042c19986610466017c087811781c2344a087c5530aca198402683b7032a03845c7410b809a0dec6ee8191031e400205ec10f021602f4059804d103a07440e2410b821e20fc2a98013032600640118565031e045c08c804d03820dec126901b08aa048c198833302961984262810a8247043c08b8119009a0dec71a4117907e06440c78123009a07041cf815106f638fc17081cb1c92190c08b821a82472164087c3af03ba02cc0e4810f024603c430e83a51d4e)))) (q (q (ReplayFast.packedGroup 6 0xb8416b411987220e3c54d40b38166337208bc28313a9044e1608a56812f181c04b4111933e27ac04689e8812f17a40d2403d807a3a9c0898187034204440408ef50052026201ec113030a2a3c30e89b3012e05344cf89a90a263a9c4d1839106461dfc01e8123100e13b419f8705134e3e7423989ae81130d9c0444111810225bc4b9896d12f2260419180f186d60462039c7051f3900c608b8031017e02dc07580f08063045c0a18111006203ac03941139d4e067c089861d1435050e1c1814302d9069614386308227067c0d285170a2625340898a50834b27fc01e84ed08ea283a0d0c0ef1f32025c1ab815502b200d46d98100833f067c4ba403d8a6600f20cfca8f0102272c0cf81771dea02620cfca8f030e00a44e581779422277c7058a18826b0c8c4ee407382fa0d5c09a8072814308ac050410b8306267a050c1cd06c20afc0e7810a813f05dc0aa809f087202820cdc5150a2628b20cccea712e5064e11581a8831f024c3774173851e0a8c4f44077831e01dc19389ee8017002c0b9418f80ee27fa0c5c387009105ce15b831a81430564018802b0141051605d80c9006104d628280a0826708ac1c381a4825f1af400885f50dd901361d4817d02f6055402640fb865217142084081810204bc1c380fb009104be1628098809f045c7ff8059009e0564018802b028902066e08ea7046602040ec8a8f06f639241cf80dd1dae05ec6b683bb029a055418e812f030620dc4cf89a313420e54158812313660b7408289af13620a4c28a879b0cba0dc43f687f30fea2fe43a887610ebe1bfc380860906020bf416985bf0cd2064c34c80370b821ed437e8172825f25a41bd897112e625bc15883950246260c0828981025e0b744bf412f85620d6c09981350d460e541b781611b2e1fb43fa87610ed21c0418082fd0446089c114826504b219a402081410bc2170431741238cda38ec3bf40d78c1a0a440978f9c81032a3c7538e49073e03747008ed702f605340aa818b05ba02044b9896b12de25fc19281bb051a048c7ca80d70cc6181c3c3412392d625fc2e28973064a1aa411986d91302048c19b8cb303a63d842e88cb505ae16142f2802b049e03344bc40819d4e0e7c724817b029a062c16e8e010306266c4cf89a3135e0a2c0dd85c5010226bc36c89b11966175c0e98f610ba232d42c085e507be26a20c5c37b031e0eec18e898312e625ac4b7866d03161dfa0c7c1831336267c4d989a30cda063c3bf418b8376062a0c8c28d0c1a2914100414f824a14bc06086a7073e3c1c77a80519c820142060c97b032204940a780c11b5a11ac014801d20263872060c97b01820646509818113550306092814f071225ec0498045018206540c88a3313ca281451b860d1822200c38086330b8611c450f4195875201c20a7c97b029e28c2048c0cd0121064e331868b1f6a3ee20c8c191154e0a8c5564191851e0a4c564418f83760c940c5cfed100102d61c980b4804f1aa46eb849503320eb401341698f4a052e72d87ea825f0d0404a4125946a04944bd8157025e11ac513412f8a3206044d5812f13a201944f28169051e01d40a5412f9c1604ba0b1c6ab19890196291806480ab01540b1417580aa1bda0a0c055028105ce02a854a82df037479b416987220e3c5258a9d070e01120abcdc1024a11dc0928a13146611ac4f2897b144e392406e815702ba181c36e8a3682cb1794220415d8c1a055e2f282931ae618c41a0833d1aed04960928a3082a31fbc3518ebb1bfa13e40c54125824a25ec0a7c1871425052e0a389f480c30e1c1d68060816b0e44557405d84560e1c1d486130576402401d827f016a03e4079805d1b11051621c900480bb141c02e413f81960402097cdc113c90496518897b030603844d54123997e074c2e8857f0b02160c2c28cc1198632ec63c85e50cba068203ac65d035d0116291834b02e201141d2867d00e9042e0218086816736943bf40638712018a048c52b1b3610d42fc850f1bc2140a03ec537202d01a61b582911ae50156034807d030a216c02a806900fa060c1cf80911f3220ca048c09100fa0f341e580691d9a1ffc3bf88571d4e21aa048c06900fa145c274809080ab1874034807d0306202a013c3e307ca009c0838055086e3ee2034c06900f9027e018817e80d320ec059887f00d213b408584e510be027c711410b89d221aa06fc52902b200c401780de816701a41e383cb0a2a14a40a38851016613b4274879b1cae05c442f886b0fea028c1c38fd50f2a211408588648167139427684e910be21ac04fc491027e051404c809f0062001c1f98be081331244294817902fa01cc01883591db901a6034883b013201f4091886b0166202c0c380e110b502ce0598125108a0e1c3e24125816605bc63d8864816714a409f814501d605e40598072824701a4435887f013201f441d81230df614cc35283c7079a0f2c43285130a721eb43d785010eda10fc2f080110956129c5d441239c4620ea04cc0691076026443f883b01262212089c52f01de05e40398ef5016702dc0184099813202cc070892681672574089861d104d026603e80990a2a02cc419818701c224ea059cea7123a150c480839504ea24ec19182c1028e23ac48882830cba07f204cc07d0246187428a83c707963a2c70781250146026401880cb0192) (q (ReplayFast.packedGroup 6 0xc74110401786d635ac3fa874f0bca047c1c88e0b01e239cc06380a3017e2e1c1a58153010d005623c801c801f003c50b8a3f08f225fc0c08017135d003e23c800f1422273c5168979023e0d9c0c089a9032a01c404989e3071a0e94517813500aa280a007c479001e28644eb81a51302060405589b1002a290c0aa8dc113d5005629184791c1e3f141c184791432047c7078e8b13f6370450c89d706ce153c4f58b87171230d41c882250162019c00a8c69008e0b1c644400f801e272c4ba85e9015603dc50d8dc102aa277a007cdc1001e25b40c080171339003e02e800f0032005e03880291b5a3bd40bc83a50132005a007c5e9023e01a400780bf021e30d430681a71caa30da034c5e90a421a9c038838b005236b40bc83a51f8e028c00b809d1ce6143c3a584d70fb2025c284405d823e1b5c4b0800f017e30ea02ac773064601ba01dc03b022e285a01dc291050e272a01bc7750111008e0a389b0803b28a4011801d007628ec01b82dd147a09d44be8f19073e0dec1dd831d0a320e640be817b01ba053402a8a070cda13f44fb8d6d137e02f43b287630ea6020c1118341024617846ac40559d4e0dcc518876f13ed00de01d8a3b1452274c01b806912f900ee00e839f1f36008a00ec0231452007451d8519006e2ad44be803b00d2274c0308a3d142a281c1c78a3b0dd640443368055051e0a7c4f389bf00ba04cc19a804d1a59015603a8272807725f428c8a151d4e28c40398a3d00d2274c01d89e7051e0152039c3a512fa383c76b80690316274a034ce0b1e31015650a839306d61acc6028075063a3f343ff89f70fde0adc5f186c8803b2854011801d0bea11ec55a897d010a3bd47118011147a195c07e8a071f9e04a40c989e7051e04c403487730eea35bc3ae86a1036628c402789f6803b274c3538a15004628a401b8ab512fa0e2c0148dad1dea14bc71180ab0532007480980d50262026c04e80551a161af42f086570e9a27dc7d782df1f9e33a202ac179201e3ada01bc47b004728a401180ad00e625f40958a391e3225f41bd823310da0a4c0a18a3b0d4614640818a3d074204e44df90331ada0eec50389f7063a0e541b890310cba0ac46b98f7f0fda1fcc63386070b821d843af86d31dee198c01b8df500720bfc3988769037a0152081c5190bca057408184fa8273171409c8f7e82871b6451e860d02b226fc1e187d71ade0e7c0a141598db228f41cc837b2066281c608866d10021d8c1cf837b2066281c1dd8d6d063a27dc1588c0a82873f9c608815902f504e61b8837713ee051c4d640ad9b8228e451489d30bd2008c4f3807312fa04ac0558e0b14761b640aa8a3c80e709d4011cdc100462ad44be80498092080a034cdff067e0d944fb804f027a28c408480588093063c0954023942a28e44f38291015a28a430e8a3d00d226b41b4802300921fe43828dff0caa4042011ca151472279c51e8069147228f44f38a15135a0da432a8023202201cc40340698c1a1fec0348a3a815b370450a89d306ce28e414d8a2913ce0894056816d147a18340a1813912fa1954503416d93ce274c514861d156a25f40498e0b147502b650a8367147217a43a487ed1a56012405180ad1b5a26b20b1c9a30ce626aa0adc66b13c900c60a389b2805700c401541599462056c5034143815617a40a18604804728541c98c051462008c75389e71822281a0aac025028713dc27d41358ea235bc112860d027230140d08a031586289a08fc29b054625b2087ca1b01f326cc0c0898281d7277c19589b681d304d44ef401993be00644b740c38186277c0b9896e81870a441498974817f02fc05580a9133902fe4b480ad12d902860dd8a02810f0e0c4b8405b9b8205da024ca3914760abc50a40358cde057a017c10f1d6a03a40248101005e0d3c05f803500b63b0a015c387018600ac0a1816d027a03ac08f403b874a0e1c115803a80970dec005832d1e3d010e1bd800b065a3c32005c1a30d520e047d7822d074e0adc11781ad0356012c02d8fb900163e32015c0c3070e3ffc396816d021e141c09e802b1f5d00ee04381630be2010c01d8fe8810f08ac1d283871b3a0b8405d80a106c209ec07c808681cb0e1c072412f8cae04ba028c6a70a5e3bd40288e22823f05e47c3811e821b051c03b40ed9b82292205bc1491fdd027e6d680b71c46043c0174023875203b40bf815902aa324c1158023013e0e246e1810c836b25b40c389ca807b0d9c1b289908037370401e81b5003600f40e080e1020a073404081b90386144c1ba85eb0d6e382c3fa89690e9e02b469581d38cbe075200dc01b007a06d60e08979030606d20e7c31d0179006e00d81ce816728fc4bf8e0b13a9006e01e80e1007a074c0598533038202040dc801b03ab26bc0c1897e83a726cc0c18275130507461bb83a2816702cc0e7c03d038203840e6c10b12dd072e4cd896a839326840c18970816700f406c80b2838f26cc0c18982837325b40c1899c816700f40dc8ea704ea038405941c5828e27f2059c1c3016627647058982838726c40c18980816702cc0c18e0b133902ce4b980b312d9070613a803c837f14cc0a486c4837300f413a8080836b03844d441af8dce0efa0d4c5b30f9106962f285e913ad059628c816483430a1c0dc419f872a06d20a9c6a302a5046e1b3811a8247) (ReplayFast.packedGroup 6 0x4140a38065030626c2032c1db0372060c11282850ffa26bc027c9a900a6179c3fa87010c6a170c01cc469134d0036006810680631d843a8828b064a04ec01c80828047003c011803104ea051c4d2403b93960e6450b803b00c900c6011800f0062013c1cf806700a226ca033c04f006214cc068896900ce006c4d489ab0a263fbc015814880cf3f044d7807f0339013e0188537134a25d450d852f00ce11b450b804f0bc20672033c53300362844060851309d202da02bc5e7033900c601880570002006a02bc147024a0e6429989b1180a00ac28a81488047015c0338275004601f2033c057001e019c034406d8d4227fa034c0630a6609d450c8a1106ee0e8c23d8a1680cf11bc02b406384ea286a02bc51700ae006c0c1897b130614c478b80b680af059c29b846d03062a3c4c1897f073e0de41cc860d040205f440180dd0ea606840dc8d6d03960a340c881bb04e225cc11182b7065a06240d740019f1211a4000400f80ae003c4ed405780ce015a02ec4e90cd606fa02bc00f00ae0ebc0c2805d003627cc4fe89a113ea018c7f789fb100e027c3fd870500ee02244e340678c3a015a032c5330c1a17a439940638a660dac1d1847b13f1017606289a0801f003c0c28147133d003e0078056805713a44d5400f8c3a0ebc29b800f08f6405a011c1370c8e036a007c00f08de061401881850a66008c1b5814700b9003e1c8800f00561214089801b030a26cc4d58c050a6613a40a4400f872211bc00d8185028e26a44d889b3133a003c4d5405d935e0e8c4d4405780ba015a02fc6a7012101760a38ef080b70a3c7a24057830e25c202ac32d056e34442e88f5d0b520632027c38501cd01162378002808319ac34e8fee806f0dac18f81511d0500961c98a58803b0e9c6ef872f03521b4a00ac75d006d000e00e8003002a0094724851f08e2116c0008dd8805b0a4c04a402588ee02bc0928025145625e4516808b145e14d472480dd073e017c4d48dc113c618341498fe7012a1ffc40182250fde1d4c4e78d971b0209bc4f986571ada01b44de832d014100960578125004a25fc51f85190116290402f89af0152015433581b1029a39241cf83771b8227a47f787ff10021cac3f7876302d6365c6c0813113f2195c6b681eb00da27040e78a08804b02bc027805f004a049401681030362053429a8dc1133e04440ad80a90fda1fd43ce879502ca13fc26484eb08e22782016c5351b820112012c1250a6a26c41cf8e491dae370406e89810152146c43d89eb004a18341498c71012a17840d287ff1006088c1a0822706f61cac39087530e0205ac08a826f078618cc01680571386170c0ba81210081013e02f808b1306290c4d985e506ee35ac3fa87011b8227b41498fb708e22892022c96903a225ba012c981004a27aa00cc37706ea267200bc37106ee2682007c1b71809000e0018477003900262f58cdd1f5a1fd2001c01d001e000c5158a11002e25e40c089a9142225e415185231b8e01944f18387008a280c0b880bb019200241d68a2f023201c200bca2b0a86278c1c882910c3a195451780711405000e00e800f002e005450b8003143637044ef80c30c1a013c0608ea713fe0064608404f94360e6450b860d180a006640187010c66170c2388a0e8007285c7078e8b075a038c03189a51432179404687f50e0237040618002802f0074007805b002a005c4bf8a41030226bc29180651b8e0e1c0b889e902e603240228a0906460064519804f13f20d941588dff033e1dca00cc3230d660cfc1b2902300ba27e200bcdc10186005c060806900ce0062034cdc11d4e3e9c034806700de01c61918c11100e1c14401875310021d8c3368f9d06820cfc7de816f060101a607c80679b8e0e1c0a280c91c66016200bcdc10186005c4f680190a46371c1c380c9008a05c44ee80e90d660cfc1b2902313b601760a6813d00b1005e6e080c3072201746028535100e1c1400b806700d20c8c037c9730302268a034c391180a201c38285350d66035c19f836901ba268c084817880cf04341c88c05100e1c1429a86b301ae0cfc1b280dd02f20534811814713dd005e30683a502fa05ec06e80e301ae02541d8832704460e8c00b86a707123ebc4b88181134101766e080f9070e011402e83650389017650683230722030c238805d09d601742e186b3076a28343bb866f17fd017651289190d65016e00e800f1c1e3a2c07183ad1f32016c4bf8181135d016e7078e8b01c60eb40318f99002e0dac6e080c30bca35ac3fa870100073edc2388002802f26c40c08980801f00740078015002e28ac02ac6af016637044f44017801e1abc00b89cb008f016c4ba40299b82277a00bc00f0d5e153c08f8017139e25e42f38181135200a43748d0c8053148c4e785e7023e383c7e2838313e6034c6e089e2802f003c014801713b225b40818dc11389005e357854f002e37041b58d6b0fea1d3c2f2811f0d5e153c4b780ab1efe090c08d8c350b7a065c0fb8471063a404c6418221136d00a6007836b1ad61fd438087f30ebe179408f86af0a9e383c745802912da06047bf8d73133a181c2918fc51f720e0c4e387db0cba361c7db85c5064e34a41a18e5105a6262c68d40299c1e037400b8dc106d635ac3fa874f0e42179408f896f01563dfc08a8243023616f403d819701d6))) (q (q (ReplayFast.packedGroup 6 0x1b9c15040058d860012019cd711ec5002e01680210022008c005802e8013002402240038012000a002c009000900c6004812a805f00244e9402d8012279a015c00913ed00a60048a30804b00245034023801228f2010c0091471007e00489ac8037002451d40178012288200ac009137d0046004897c801f0024024400b844a00b2004c0230022061c1d78a8f0012053c00d800b12de013402387a7027d002e0088187075e2a3c004814f00362b344b88ea712e60c7c040803d036a003c4c1805b01121dcc08e846d12fd00266e08011030e003c4c183af001625bc1b280151302005c0da802512e600440c383a512de0ebc547817d1dae05ec07a8101003e028c065800912f1005e00883af151e0e1c0058187001e260c1628e3301ca01640388972802b00440c3896f001612e40078983075e2a3c29b8f17011e0c9c02d812f008100460088543002900460058015004200a413a8011002e059c03b8ea700d627fa014c0690029008600a800f00c500566e08017030625bc0b3800b001e071c008801500d606640ab40118022005c13a80208023005c0108011030600d2010c167038637040b38a8f073e3e6c0c1896f001e059c0e3897f0402200c3a9860d151e0e7c0108fb100a500860b3800f038e060c28b808100ba25ea00bc029002e00846e082750016003c4d9899f0d5e01ac00a806d1345008600b80ed002e2a3c0178029002e019c527800f14aa14cc28a8a530e3231c200bcdc101c200dc00580290d5e00c4010846d002d0086015853300521454357808100420492018c9df0052002c1b8802b0062033c0148975036a015c50b40318a6600a450889df0746285a014c031007e03fc0148033038600c401f8029006614dc06c8dec806700e4133846d0036284407f814f0a66003c2898051074a00cc402879900de14e2014c03f01fe00a40e1803981c22862014c03f006200a46e089af133e0804306829310061c0401d8ff1007100ee306804f00760172014c0d1007e03fc0188a8f0052285c0078537024e067201fc03f00aa09d44b44055807e008c4c3403f807e015403a898080ab00fc01b8996807f034401f405392fe06844b6403f807e25d2018c00f006226ca027c01b1355011e0798230806b11bc4ba4031801e00ac1cf8051148500ae50d800f801e019200bc0470369003e30e8017001e2a3a00bc093002d008e2378010802f005c030800f0c3a2a3a00bc61d004614540078537151e06d47458e0f0056061c70983270ff21c14044896f00aa03cc3318079002e037c78b402b801e06d45478023008e10d42968515001e1aa42878491018214c40104023801e28640c38e0f01de2602007cdc1001d005e4c08f9702bd003e082827501c2003c040801700620494298800b030600aa00bc1d30016003c4c08081024a0dec78b8035002e25cc81981ca802f384c32e80fa801f0384007899f030601ea007c275001601f40398067002e06e41438023017e003c0c1804e801f014c3f682250d4625a44bc81610a9225cc7538125001e11a44bb407380ce005c351865f13aa26bc1128161030625fc0348a331d4e28240398d9680fb09d40e1407b84ea25ba03acd3f002101ce2a487ec80db3a9c092406980220314034806700da09d44f8406d80d2019c0c289a080d318741618275005e12e4039403f9c62004201bc0c5002100be24280119b82002c23d8275002100ae01089b08023187403482c1005e004401b853108ea00fa008c2c1005600bc00d8dad1c46028c098806d13ca27440088a0480db00bc03a801b0a6e01b2015c02b13bd01a623a806880ef284c0c289aa80e714dc32a806d8dda0cd403b8e391a5900de00d89e51426274451a807d016a281411285eb050600da01fc03f145e28944ec8073148500fe03d803f0a72139c4f08a23139a283c5008375004901a601d801b00da0614507807f159601a429c87ad1ade1954019406d8076006c4d989ab134e269429984e70a721eb46b7865500d901ce298807280ff006c509407d8036289a03dc19b000501d6161800a801f14c4007407389ce1eca038c2b1063e0422007c4e7001d00568068e12802308941418365063e005404481b30eea195c3a58fdd002100d62748034804b0a0c18f8024806b0c8401a406d830a01b43f089b280df13a4509406d830a058c4d9406989ce284a01fc7ad0f5e35bc3f786a1007d019e16180659b82002a02ac0b91f2900fe50189c919ba282a01dc5170a2626a2019c06d143500c628a8517136100ae508803b1435008e11282870296014a007c5150ee2014a005c00b04ea003a005c00b13b625bc0a3810a801f002c00789de8017008c13a800b001e27c2011c00b0392003c00580e113e100762f086b0803319bc018400b8046187401183ad159a0de40ed801901023a2c76b8d6d029a00744bd8f1712d625fc2e2802b001625ca015c66f064a02f43b3869e803b383c06e83ad1ada3b5c745808103b60de40a38183039600ac4d789ab0b8a00cc4d1800b865a002c0258043003a0154253803f03ae2a7a019c66f064a00c439240198046076c56681051c1e03740a3837300ca25fc4c0896912da25cc14380530d4600640b08225072a1fb43f987f50ea21da437f874f0c1209ac15a82b305e2031c3f582f9006602940a085c10cb61a6a032c023159a) (ReplayFast.packedGroup 3 0xe7c0708dc1003e00b40be83770a3a037400e802f002e35b400a8027000a00fc00687ed0fee0064381802502d604c4025400d8d52038400f80031b02195c021800c800b00140084027873e0084008801b01c2007c6e0802d1ada005414980a3004e1b0c01a40278042000c01f85c5006617842928038802f00ac01080110036038400f802d003a00bc1498031002e1b0c37340178a3a000c01f86a90cba041c6eb8027002d00760538040802f11a40668017003a140a010c03b00410106112828702d100fe01d8022807b11b400140178b86005a007c00f1bd9005e00b803b88d6000a01cc0271d0900de0048010806b)) (q (ReplayFast.packedGroup 1 0xf40d88009000600ec014843500420014353852b0026008c29a839f1b8200b40be8ed7025a183406e80f5000e017c00540058076006c00880290042) (ReplayFast.packedGroup 0 0x1846b006e00f4001800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25604 : (runProg 6 (evenMask 217) (s25604,get4 s25604 0) p25604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h64 h76 h79 h80 h88 h103 h104 h106 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s25604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,(R (R Z4992 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1827,Z6803,Z1827,Z1827⟩,Z2784⟩,⟨⟨Z164,(R (R Z4116 u12 12) u76 76),Z164,Z164⟩,⟨Z1202,Z5426,Z1202,Z1202⟩,⟨(R u104 Z2070 104),(R Z7500 u64 64),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R Z3050 u124 124)⟩,⟨⟨Z354,Z4419,Z354,Z354⟩,⟨Z1383,(R Z6056 u88 88),Z1383,Z1383⟩,⟨(R u45 Z2312 45),(R Z7671 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3335⟩,⟨⟨(R u16 Z791 16),(R (R Z4749 u12 12) u76 76),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1531 93),(R Z6460 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2550 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4008,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1041 u88 88),(R (R Z5016 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1856 104),Z6863,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z244 u77 77),Z4155,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1220,Z5528,Z1220,Z1220⟩,⟨(R u106 Z2175 106),Z7546,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z406,Z4515,Z406,Z406⟩,⟨(R u60 Z1417 60),Z6160,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2358 109),Z7698,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3395⟩,⟨⟨Z908,(R (R Z4908 u12 12) u76 76),Z908,Z908⟩,⟨(R u93 Z1583 93),Z6524,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2589 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4060 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1117,(R (R Z5053 u12 12) u76 76),Z1117,Z1117⟩,⟨(R Z1948 u40 40),Z6994,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u104 Z2874 104)⟩,⟨⟨Z285,Z4280,Z285,Z285⟩,⟨Z1304,Z5697,Z1304,Z1304⟩,⟨Z2199,Z7583,Z2199,Z2199⟩,Z3209⟩,⟨⟨(R u106 Z495 106),Z4566,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1470 29),(R Z6248 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7762 u64 64),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3501⟩,⟨⟨Z957,(R (R Z4948 u12 12) u76 76),Z957,Z957⟩,⟨(R (R Z1656 u80 80) u88 88),Z6592,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u60 Z2639 60),Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4084 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1158,Z5326,Z1158,Z1158⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7139,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4354,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1353,Z5976,Z1353,Z1353⟩,⟨(R Z2240 u111 111),(R Z7633 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3305⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4696,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6392,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2517 113),Z7844,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩,⟨⟨Z993,(R (R Z4969 u12 12) u76 76),Z993,Z993⟩,⟨(R u106 Z1753 106),Z6681,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2734,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3974 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z4998 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1834,Z6815,Z1834,Z1834⟩,Z2791⟩,⟨⟨Z186,Z4126,Z186,Z186⟩,⟨Z1206,Z5437,Z1206,Z1206⟩,⟨(R u104 Z2074 104),(R Z7507 u88 88),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u60 Z3056 60)⟩,⟨⟨Z359,Z4432,Z359,Z359⟩,⟨Z1395,Z6076,Z1395,Z1395⟩,⟨(R u109 Z2322 109),(R Z7679 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3352⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),Z4789,(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u93 Z1535 93),(R Z6475 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2554 113),Z3644⟩⟩,⟨⟨⟨Z35,Z4030,Z35,Z35⟩,⟨(R u29 Z1057 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,(R Z6916 u64 64),Z1860,Z1860⟩,Z2844⟩,⟨⟨Z262,Z4175,Z262,Z262⟩,⟨Z1224,Z5537,Z1224,Z1224⟩,⟨(R u106 Z2179 106),(R Z7560 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z440 65),Z4532,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1428 60),Z6184,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7724,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3427⟩,⟨⟨Z924,(R (R Z4912 u12 12) u76 76),Z924,Z924⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6541,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u113 Z2603 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4066 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z5104,Z1140,Z1140⟩,⟨(R u104 Z1962 104),Z7016,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u104 Z2883 104)⟩,⟨⟨Z290,Z4306,Z290,Z290⟩,⟨Z1316,Z5739,Z1316,Z1316⟩,⟨Z2212,Z7590,Z2212,Z2212⟩,(R Z3234 u64 64)⟩,⟨⟨(R u106 Z505 106),Z4586,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1477 29),Z6280,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2497 49),(R Z7781 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3527⟩,⟨⟨Z962,(R (R Z4954 u12 12) u76 76),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6636,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2661,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4098 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z5340,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z7233 u88 88),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u60 Z3003 60)⟩,⟨⟨(R u79 Z328 79),Z4366,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1357,Z5992,Z1357,Z1357⟩,⟨(R u60 Z2248 60),(R (R Z7642 u64 64) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u16 Z682 16),(R (R Z4733 u12 12) u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1503 29),Z6408,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2521 113),Z3589⟩,⟨⟨Z997,(R (R Z4975 u12 12) u76 76),Z997,Z997⟩,⟨Z1765,Z6692,Z1765,Z1765⟩,Z2750,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,(R (R Z5003 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1847,(R (R Z6828 u64 64) u88 88),Z1847,Z1847⟩,Z2817⟩,⟨⟨(R Z191 u76 76),Z4135,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1210,Z5468,Z1210,Z1210⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7513,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u16 Z367 16),Z4467,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1407,(R Z6100 u64 64),Z1407,Z1407⟩,⟨Z2329,(R (R Z7684 u64 64) u88 88),Z2329,Z2329⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4800,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R Z6488 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2558 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z6966,Z1864,Z1864⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨Z269,Z4184,Z269,Z269⟩,⟨(R u29 Z1255 29),Z5577,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2185 106),(R Z7571 u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z3179 u64 64)⟩,⟨⟨Z459,Z4539,Z459,Z459⟩,⟨Z1444,Z6200,Z1444,Z1444⟩,⟨(R u45 Z2383 45),Z7735,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3488⟩,⟨⟨Z931,(R (R Z4919 u12 12) u76 76),Z931,Z931⟩,⟨(R u16 Z1618 16),Z6556,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u113 Z2613 113),Z3760⟩⟩,⟨⟨⟨Z88,(R (R Z4071 u12 12) u76 76),Z88,Z88⟩,⟨(R Z1145 u88 88),Z5139,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1966 104),(R Z7030 u64 64),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z294,Z4318,Z294,Z294⟩,⟨Z1327,Z5775,Z1327,Z1327⟩,⟨Z2223,Z7599,Z2223,Z2223⟩,(R Z3261 u111 111)⟩,⟨⟨(R Z536 u12 12),Z4608,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),(R Z6356 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R Z7793 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3536⟩,⟨⟨Z983,(R (R Z4960 u12 12) u76 76),Z983,Z983⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6652 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2676 u124 124),Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4103 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,Z5353,Z1172,Z1172⟩,⟨(R u104 (R u103 Z2061 103) 104),Z7323,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,Z3011⟩,⟨⟨(R u103 Z336 103),Z4379,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1362,Z6012,Z1362,Z1362⟩,⟨(R u106 Z2270 106),(R Z7647 u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3317⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4738 u12 12) u76 76),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),Z6428,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2525 49),Z3613⟩,⟨⟨Z1001,(R (R Z4980 u12 12) u76 76),Z1001,Z1001⟩,⟨(R Z1791 u39 39),(R Z6708 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2773,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u88 88),(R (R Z5010 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1852,(R Z6847 u64 64),Z1852,Z1852⟩,(R u103 Z2823 103)⟩,⟨⟨(R u65 Z221 65),Z4147,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1215,Z5522,Z1215,Z1215⟩,⟨(R u106 Z2166 106),(R Z7530 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u104 Z383 104),Z4476,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1411,Z6136,Z1411,Z1411⟩,⟨(R u45 Z2337 45),Z7691,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3382⟩,⟨⟨Z894,Z4864,Z894,Z894⟩,⟨(R u29 Z1568 29),Z6508,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2578 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4050 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,(R (R Z5047 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6979 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2868⟩,⟨⟨Z276,Z4273,Z276,Z276⟩,⟨(R u93 Z1286 93),Z5666,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,(R (R Z7577 u64 64) u88 88),Z2189,Z2189⟩,Z3195⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4550,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6220,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7750,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3495⟩,⟨⟨Z936,(R (R Z4941 u12 12) u76 76),Z936,Z936⟩,⟨Z1645,Z6576,Z1645,Z1645⟩,(R u113 Z2617 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4078 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1149,Z5185,Z1149,Z1149⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7128,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R u60 Z2947 60)⟩,⟨⟨Z298,Z4332,Z298,Z298⟩,⟨Z1343,Z5856,Z1343,Z1343⟩,⟨Z2235,(R Z7617 u64 64),Z2235,Z2235⟩,Z3294⟩,⟨⟨(R u79 Z556 79),Z4679,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1492 93),Z6376,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),Z7825,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3547⟩,⟨⟨Z989,(R (R Z4965 u12 12) u76 76),Z989,Z989⟩,⟨Z1735,Z6668,Z1735,Z1735⟩,(R Z2680 u124 124),Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4108 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,Z5376,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2065 103) 104),Z7490,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u79 Z343 79),Z4406,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R Z6028 u64 64),Z1375,Z1375⟩,⟨(R u45 Z2301 45),(R (R Z7659 u64 64) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3323⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R Z4742 u12 12) u76 76),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1527 93),Z6444,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2530 49),Z3619⟩,⟨⟨Z1005,(R (R Z4987 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1820,Z6766,Z1820,Z1820⟩,Z2780,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1017,(R (R Z4993 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1828,(R Z6806 u88 88),Z1828,Z1828⟩,Z2785⟩,⟨⟨(R Z165 u12 12),(R (R Z4118 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1203,Z5427,Z1203,Z1203⟩,⟨(R u104 Z2071 104),(R Z7501 u88 88),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3051⟩,⟨⟨(R u16 Z355 16),Z4426,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1384,Z6060,Z1384,Z1384⟩,⟨(R u109 Z2314 109),(R (R Z7672 u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337⟩,⟨⟨(R u16 Z792 16),(R (R Z4750 u12 12) u76 76),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1532 93),(R Z6468 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2551 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R (R Z5019 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u104 Z1857 104),(R Z6868 u64 64),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2835⟩,⟨⟨Z247,Z4156,Z247,Z247⟩,⟨Z1221,Z5531,Z1221,Z1221⟩,⟨(R u106 Z2176 106),(R Z7551 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u1 Z408 1),Z4518,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1420 60),Z6164,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2359 109),Z7699,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3405⟩,⟨⟨Z920,(R (R Z4909 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1590 93),Z6528,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2590 49),Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4062 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,(R (R Z5056 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1949,Z6995,Z1949,Z1949⟩,Z2877⟩,⟨⟨Z287,Z4294,Z287,Z287⟩,⟨Z1307,Z5701,Z1307,Z1307⟩,⟨Z2209,Z7585,Z2209,Z2209⟩,Z3211⟩,⟨⟨Z502,Z4568,Z502,Z502⟩,⟨(R u29 Z1473 29),Z6252,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),Z7776,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3503⟩,⟨⟨Z958,(R (R Z4950 u12 12) u76 76),Z958,Z958⟩,⟨(R (R Z1657 u80 80) u88 88),Z6596,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u60 Z2645 60),Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4086 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1160,Z5328,Z1160,Z1160⟩,⟨(R u103 Z2015 103),Z7152,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2999⟩,⟨⟨(R Z323 u39 39),Z4356,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1354,Z5980,Z1354,Z1354⟩,⟨(R Z2241 u111 111),(R Z7634 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3306⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4704,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1500,Z6396,Z1500,Z1500⟩,⟨(R u113 Z2518 113),(R Z7845 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩,⟨⟨Z994,(R (R Z4970 u12 12) u76 76),Z994,Z994⟩,⟨(R u106 Z1755 106),Z6683,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2743,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3975 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1024,(R (R Z5000 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1838,(R Z6823 u88 88),Z1838,Z1838⟩,Z2794⟩,⟨⟨(R Z188 u76 76),Z4130,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1207,Z5444,Z1207,Z1207⟩,⟨(R u104 Z2075 104),(R Z7509 u88 88),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u16 Z361 16),Z4448,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1396,Z6080,Z1396,Z1396⟩,⟨(R u109 Z2323 109),(R Z7680 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4793,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),(R Z6476 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2555 113),Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4034,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1861 104),(R Z6947 u88 88),(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2847⟩,⟨⟨Z263,Z4176,Z263,Z263⟩,⟨Z1225,Z5547,Z1225,Z1225⟩,⟨(R u106 Z2182 106),(R Z7565 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z446 65),Z4534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1431 60),(R Z6188 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2363 109),Z7725,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3452⟩,⟨⟨Z926,(R (R Z4915 u12 12) u76 76),Z926,Z926⟩,⟨(R u93 Z1594 93),Z6544,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2604 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4067 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),Z5109,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1963 104),Z7027,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R Z2888 u88 88)⟩,⟨⟨Z291,Z4308,Z291,Z291⟩,⟨Z1321,Z5742,Z1321,Z1321⟩,⟨Z2215,Z7591,Z2215,Z2215⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z506 u76 76),Z4588,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1483 29),Z6288,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2505 49),(R Z7786 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3528⟩,⟨⟨Z972,(R (R Z4955 u12 12) u76 76),Z972,Z972⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6640,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2664,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4099 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1169,Z5341,Z1169,Z1169⟩,⟨(R u104 (R u103 Z2058 103) 104),Z7272,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u79 Z331 79),Z4367,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1358,Z5996,Z1358,Z1358⟩,⟨(R u60 Z2250 60),(R Z7643 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3313 u124 124)⟩,⟨⟨Z696,(R (R Z4735 u12 12) u76 76),Z696,Z696⟩,⟨(R u29 Z1504 29),Z6412,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2522,Z3591⟩,⟨⟨Z998,(R (R Z4977 u12 12) u76 76),Z998,Z998⟩,⟨(R Z1787 u39 39),Z6696,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2754,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,(R (R Z5006 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1848,Z6839,Z1848,Z1848⟩,Z2820⟩,⟨⟨(R Z192 u76 76),Z4138,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1211,Z5472,Z1211,Z1211⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7516,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u16 Z370 16),Z4468,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1408,Z6120,Z1408,Z1408⟩,⟨(R u45 Z2331 45),(R (R Z7686 u64 64) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4803,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z6492 u64 64) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2575,Z3654⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4047,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z5043 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1868,(R Z6975 u88 88),Z1868,Z1868⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨Z270,Z4187,Z270,Z270⟩,⟨(R u29 Z1266 29),Z5580,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 Z2186 106),(R Z7572 u88 88),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3180 u64 64)⟩,⟨⟨Z465,Z4540,Z465,Z465⟩,⟨Z1450,Z6208,Z1450,Z1450⟩,⟨(R u45 Z2385 45),(R Z7740 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3489⟩,⟨⟨Z932,(R (R Z4920 u12 12) u76 76),Z932,Z932⟩,⟨(R u16 Z1623 16),Z6560,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2614 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4072 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,Z5144,Z1146,Z1146⟩,⟨Z1969,Z7105,Z1969,Z1969⟩,(R u113 Z2933 113)⟩,⟨⟨Z295,Z4322,Z295,Z295⟩,⟨Z1329,Z5777,Z1329,Z1329⟩,⟨Z2224,(R Z7604 u64 64),Z2224,Z2224⟩,(R Z3263 u111 111)⟩,⟨⟨(R u79 Z550 79),Z4614,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1488 93),Z6360,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z7818,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3540⟩,⟨⟨Z985,(R (R Z4961 u12 12) u76 76),Z985,Z985⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6656,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2677,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4104 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1173,Z5357,Z1173,Z1173⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z7342 u64 64) u88 88),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,Z3018⟩,⟨⟨(R u79 Z340 79),Z4380,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1368,Z6016,Z1368,Z1368⟩,⟨(R u106 Z2279 106),(R (R Z7651 u64 64) u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3318⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4739 u12 12) u76 76),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),Z6432,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2526 49),Z3614⟩,⟨⟨Z1002,(R (R Z4982 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1800,(R Z6712 u64 64),Z1800,Z1800⟩,Z2774,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),(R (R Z5011 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1853,Z6849,Z1853,Z1853⟩,(R u103 Z2827 103)⟩,⟨⟨(R u65 Z226 65),Z4151,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1216,Z5523,Z1216,Z1216⟩,⟨(R u106 Z2170 106),Z7532,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u104 Z386 104),Z4492,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1412,Z6144,Z1412,Z1412⟩,⟨(R u45 Z2338 45),Z7692,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3384⟩,⟨⟨Z904,(R (R Z4905 u12 12) u76 76),Z904,Z904⟩,⟨(R u93 Z1580 93),Z6512,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2579 49),Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4051 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R (R Z5049 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1924,(R (R Z6981 u64 64) u88 88),Z1924,Z1924⟩,(R u104 Z2869 104)⟩,⟨⟨Z281,Z4274,Z281,Z281⟩,⟨(R u93 Z1287 93),Z5670,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2191,Z7578,Z2191,Z2191⟩,Z3198⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4551,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6224,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u104 Z2472 104),(R Z7753 u64 64),(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3496⟩,⟨⟨Z941,(R (R Z4942 u12 12) u76 76),Z941,Z941⟩,⟨(R (R Z1653 u80 80) u88 88),Z6580,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2626,Z3773⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4079 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1153,Z5314,Z1153,Z1153⟩,⟨(R u104 (R u103 Z2007 103) 104),Z7130,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u60 Z2957 60)⟩,⟨⟨Z299,Z4334,Z299,Z299⟩,⟨Z1347,Z5956,Z1347,Z1347⟩,⟨(R Z2236 u111 111),(R Z7622 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3299⟩,⟨⟨(R u79 Z557 79),Z4687,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1493 93),Z6380,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),(R Z7826 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3550⟩,⟨⟨Z990,(R (R Z4966 u12 12) u76 76),Z990,Z990⟩,⟨(R Z1736 u42 42),(R Z6672 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2682 49),Z3829⟩⟩,⟨⟨⟨Z141,(R (R Z4113 u12 12) u76 76),Z141,Z141⟩,⟨(R Z1195 u88 88),Z5378,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z7494,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4407,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1380,Z6036,Z1380,Z1380⟩,⟨(R u45 Z2303 45),(R Z7667 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3325⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R Z4745 u12 12) u76 76),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1528 93),(R Z6448 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2531 49),Z3620⟩,⟨⟨Z1006,(R (R Z4989 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1821,Z6770,Z1821,Z1821⟩,Z2781,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1018,(R (R Z4996 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1832,Z6809,Z1832,Z1832⟩,Z2786⟩,⟨⟨(R Z166 u12 12),(R (R Z4119 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1204,Z5430,Z1204,Z1204⟩,⟨(R u104 Z2072 104),(R Z7505 u88 88),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u60 Z3054 60)⟩,⟨⟨Z356,Z4427,Z356,Z356⟩,⟨Z1385,Z6064,Z1385,Z1385⟩,⟨(R u109 Z2315 109),(R Z7673 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3339⟩,⟨⟨(R u16 Z793 16),Z4753,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1533 93),(R Z6472 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2552 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,Z6876,Z1858,Z1858⟩,Z2840⟩,⟨⟨Z255,Z4167,Z255,Z255⟩,⟨Z1222,Z5532,Z1222,Z1222⟩,⟨(R u106 Z2177 106),(R Z7556 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z429,Z4519,Z429,Z429⟩,⟨(R u60 Z1422 60),(R Z6168 u64 64),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7704 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3413⟩,⟨⟨Z921,(R (R Z4910 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6532 u64 64),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u49 Z2591 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4063 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z5097,Z1119,Z1119⟩,⟨(R u104 Z1951 104),Z7002,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u104 Z2878 104)⟩,⟨⟨Z288,Z4298,Z288,Z288⟩,⟨Z1309,Z5716,Z1309,Z1309⟩,⟨Z2210,Z7586,Z2210,Z2210⟩,(R Z3232 u64 64)⟩,⟨⟨(R u106 Z503 106),Z4576,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1474 29),Z6268,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2491 49),Z7777,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3505⟩,⟨⟨Z959,(R (R Z4952 u12 12) u76 76),Z959,Z959⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6600 u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u60 Z2646 60),Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4087 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,Z5330,Z1161,Z1161⟩,⟨(R u103 Z2022 103),(R Z7157 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z3000 60)⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z4362,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1355,(R Z5984 u88 88),Z1355,Z1355⟩,⟨Z2242,(R Z7636 u88 88),Z2242,Z2242⟩,Z3310⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4714,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1501 29),(R Z6400 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),Z7846,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3577⟩,⟨⟨Z995,(R (R Z4973 u12 12) u76 76),Z995,Z995⟩,⟨(R u106 Z1756 106),Z6684,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2748,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3976 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z5001 u12 12) u76 76),Z1025,Z1025⟩,⟨(R Z1841 u40 40),(R Z6824 u88 88),(R Z1841 u40 40),(R Z1841 u40 40)⟩,Z2796⟩,⟨⟨(R Z189 u76 76),Z4132,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1208,Z5448,Z1208,Z1208⟩,⟨(R u104 Z2076 104),(R (R Z7511 u64 64) u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u16 Z364 16),Z4450,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1402,Z6084,Z1402,Z1402⟩,⟨(R u109 Z2325 109),(R (R Z7681 u64 64) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4795,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R Z6480 u88 88),Z1553,Z1553⟩,(R u113 Z2556 113),Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R (R Z5027 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1862 104),Z6956,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2853⟩,⟨⟨Z267,Z4182,Z267,Z267⟩,⟨Z1226,Z5573,Z1226,Z1226⟩,⟨(R u106 Z2183 106),(R Z7566 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z447 65),Z4536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1440,Z6192,Z1440,Z1440⟩,⟨(R u109 Z2364 109),(R Z7732 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3456⟩,⟨⟨Z927,(R (R Z4916 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6548,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u113 Z2605 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4068 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),Z5111,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1964 104),Z7028,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u49 Z2895 49)⟩,⟨⟨Z292,Z4314,Z292,Z292⟩,⟨Z1322,Z5743,Z1322,Z1322⟩,⟨Z2217,(R Z7596 u64 64),Z2217,Z2217⟩,Z3242⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R u93 Z1484 93),(R Z6292 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),Z7789,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3530⟩,⟨⟨Z979,(R (R Z4956 u12 12) u76 76),Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6644,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2673,Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4101 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1170,Z5342,Z1170,Z1170⟩,⟨(R u104 (R u103 Z2059 103) 104),Z7285,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u79 Z334 79),Z4374,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1359,Z6004,Z1359,Z1359⟩,⟨(R u60 Z2259 60),(R Z7645 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3315 u124 124)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4736 u12 12) u76 76),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),Z6416,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2523 49),Z3593⟩,⟨⟨Z999,(R (R Z4978 u12 12) u76 76),Z999,Z999⟩,⟨(R Z1788 u39 39),(R Z6700 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2757,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,(R (R Z5007 u12 12) u76 76),Z1035,Z1035⟩,⟨(R u104 Z1849 104),Z6841,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u103 Z2821 103)⟩,⟨⟨(R Z193 u76 76),Z4143,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1212,Z5499,Z1212,Z1212⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7522,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z376 u40 40),Z4470,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1409,Z6128,Z1409,Z1409⟩,⟨(R u45 Z2332 45),(R (R Z7687 u64 64) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3376⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4849,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z6496,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2576 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1096,(R (R Z5045 u12 12) u76 76),Z1096,Z1096⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6977 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨Z273,Z4254,Z273,Z273⟩,⟨(R u29 Z1267 29),Z5582,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2187 106),(R Z7573 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3181 u64 64)⟩,⟨⟨Z476,Z4546,Z476,Z476⟩,⟨(R (R Z1462 u76 76) u124 124),Z6212,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2394 45),Z7748,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3491⟩,⟨⟨Z933,(R (R Z4937 u12 12) u76 76),Z933,Z933⟩,⟨(R Z1628 u64 64),Z6564,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2615 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4074 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),Z5147,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1970,(R Z7113 u88 88),Z1970,Z1970⟩,(R u113 Z2934 113)⟩,⟨⟨Z296,Z4326,Z296,Z296⟩,⟨Z1330,Z5778,Z1330,Z1330⟩,⟨Z2225,Z7612,Z2225,Z2225⟩,Z3292⟩,⟨⟨(R u79 Z551 79),Z4615,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1489 93),Z6364,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),Z7819,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3545⟩,⟨⟨Z986,(R (R Z4962 u12 12) u76 76),Z986,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6660,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2678 u124 124),Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4106 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,Z5363,Z1190,Z1190⟩,⟨(R u104 (R u103 Z2063 103) 104),Z7390,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z3038⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4384,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1369,Z6020,Z1369,Z1369⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7653 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3319⟩,⟨⟨(R Z722 u77 77),(R (R Z4740 u12 12) u76 76),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1509 29),Z6436,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2528 49),Z3615⟩,⟨⟨Z1003,(R (R Z4985 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1815,(R Z6719 u88 88),Z1815,Z1815⟩,Z2775,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1039,(R (R Z5012 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1854,Z6850,Z1854,Z1854⟩,Z2828⟩,⟨⟨(R u65 Z227 65),Z4152,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1217,Z5526,Z1217,Z1217⟩,⟨(R u106 Z2173 106),Z7533,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u104 Z392 104),Z4511,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1413,Z6148,Z1413,Z1413⟩,⟨(R u45 Z2339 45),Z7694,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3385⟩,⟨⟨Z906,(R (R Z4906 u12 12) u76 76),Z906,Z906⟩,⟨(R u93 Z1581 93),Z6516,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2587 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4052 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,(R (R Z5050 u12 12) u76 76),Z1111,Z1111⟩,⟨Z1943,Z6982,Z1943,Z1943⟩,Z2871⟩,⟨⟨Z282,Z4276,Z282,Z282⟩,⟨(R u93 Z1292 93),Z5671,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,Z7581,Z2197,Z2197⟩,Z3207⟩,⟨⟨Z491,Z4552,Z491,Z491⟩,⟨(R u29 Z1468 29),(R Z6232 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u104 Z2475 104),(R Z7758 u64 64),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3498⟩,⟨⟨Z953,(R (R Z4943 u12 12) u76 76),Z953,Z953⟩,⟨(R Z1654 u88 88),Z6584,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2628,Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4080 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,Z5317,Z1154,Z1154⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7131,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u60 Z2959 60)⟩,⟨⟨Z300,Z4336,Z300,Z300⟩,⟨Z1348,Z5964,Z1348,Z1348⟩,⟨(R Z2237 u111 111),Z7625,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3300⟩,⟨⟨Z558,Z4691,Z558,Z558⟩,⟨(R u93 Z1495 93),Z6384,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),(R Z7829 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨Z991,(R (R Z4967 u12 12) u76 76),Z991,Z991⟩,⟨(R Z1737 u42 42),Z6676,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u113 Z2708 113),Z3830⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4114 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1196 u88 88),Z5381,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z2067 104),Z7495,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4408,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1381,Z6048,Z1381,Z1381⟩,⟨(R u45 Z2305 45),(R Z7668 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3328⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R Z4746 u12 12) u76 76),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1529 93),(R Z6452 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2532 49),Z3632⟩,⟨⟨Z1007,(R (R Z4990 u12 12) u76 76),Z1007,Z1007⟩,⟨Z1822,(R Z6794 u88 88),Z1822,Z1822⟩,Z2782,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1019,(R (R Z4997 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1833,Z6811,Z1833,Z1833⟩,Z2787⟩,⟨⟨(R Z167 u12 12),(R (R Z4120 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1205,Z5433,Z1205,Z1205⟩,⟨(R u104 Z2073 104),(R Z7506 u88 88),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u16 Z358 16),Z4431,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1394,Z6068,Z1394,Z1394⟩,⟨(R u109 Z2316 109),(R (R Z7677 u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3351⟩,⟨⟨(R u16 Z797 16),Z4757,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1534 93),(R Z6473 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2553 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4027,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1056 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1859,Z6896,Z1859,Z1859⟩,Z2841⟩,⟨⟨Z261,Z4174,Z261,Z261⟩,⟨Z1223,Z5536,Z1223,Z1223⟩,⟨(R u106 Z2178 106),Z7559,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z434 65),Z4531,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),Z6180,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7712,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3417⟩,⟨⟨Z923,(R (R Z4911 u12 12) u76 76),Z923,Z923⟩,⟨(R u93 Z1592 93),Z6536,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2602 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4064 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z5101,Z1121,Z1121⟩,⟨(R u104 Z1961 104),Z7003,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u104 Z2880 104)⟩,⟨⟨Z289,Z4300,Z289,Z289⟩,⟨Z1315,Z5723,Z1315,Z1315⟩,⟨Z2211,Z7588,Z2211,Z2211⟩,(R Z3233 u64 64)⟩,⟨⟨(R u106 Z504 106),Z4584,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1475 29),Z6272,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2493 49),Z7778,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3506⟩,⟨⟨Z960,(R (R Z4953 u12 12) u76 76),Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6632,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2651,Z3811⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4088 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1165,Z5336,Z1165,Z1165⟩,⟨(R (R u103 Z2029 103) u111 111),Z7165,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u60 Z3002 60)⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4364,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1356,Z5988,Z1356,Z1356⟩,⟨Z2247,(R Z7637 u88 88),Z2247,Z2247⟩,(R Z3311 u124 124)⟩,⟨⟨Z671,Z4716,Z671,Z671⟩,⟨(R u29 Z1502 29),(R Z6404 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2520 113),(R Z7848 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3579⟩,⟨⟨Z996,(R (R Z4974 u12 12) u76 76),Z996,Z996⟩,⟨Z1761,(R Z6688 u64 64),Z1761,Z1761⟩,Z2749,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3978,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1029,(R (R Z5002 u12 12) u76 76),Z1029,Z1029⟩,⟨(R u104 Z1845 104),(R Z6826 u88 88),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z2810 u39 39)⟩,⟨⟨Z190,Z4134,Z190,Z190⟩,⟨Z1209,Z5459,Z1209,Z1209⟩,⟨(R u104 Z2082 104),Z7512,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u60 Z3062 60)⟩,⟨⟨Z365,Z4454,Z365,Z365⟩,⟨Z1406,Z6088,Z1406,Z1406⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z7683 u88 88),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4798,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R Z6484 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2557 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1863 104),(R Z6959 u88 88),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R Z2862 u64 64)⟩,⟨⟨Z268,Z4183,Z268,Z268⟩,⟨Z1227,Z5576,Z1227,Z1227⟩,⟨(R u106 Z2184 106),(R Z7567 u88 88),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3158⟩,⟨⟨(R Z455 u77 77),Z4538,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1441,Z6196,Z1441,Z1441⟩,⟨(R u109 Z2365 109),Z7734,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3472⟩,⟨⟨Z930,(R (R Z4917 u12 12) u76 76),Z930,Z930⟩,⟨Z1606,Z6552,Z1606,Z1606⟩,(R u113 Z2612 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4070 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),Z5116,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1965 104),Z7029,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z293,Z4315,Z293,Z293⟩,⟨Z1323,Z5746,Z1323,Z1323⟩,⟨Z2219,Z7598,Z2219,Z2219⟩,(R Z3260 u111 111)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4606,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1485 93),Z6352,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),(R Z7790 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531⟩,⟨⟨Z980,(R (R Z4957 u12 12) u76 76),Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6648,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2675 u124 124),Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4102 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1171,Z5352,Z1171,Z1171⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z7286 u64 64),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4378,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1360,Z6008,Z1360,Z1360⟩,⟨(R u106 Z2269 106),(R Z7646 u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3316 u124 124)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4737 u12 12) u76 76),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),Z6424,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2524 49),Z3596⟩,⟨⟨Z1000,(R (R Z4979 u12 12) u76 76),Z1000,Z1000⟩,⟨Z1789,Z6704,Z1789,Z1789⟩,Z2764,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3991,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u88 88),(R (R Z5008 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1851 104),Z6842,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2822⟩,⟨⟨(R u1 Z195 1),Z4146,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1213,Z5501,Z1213,Z1213⟩,⟨(R u109 Z2122 109),Z7524,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3072 60)⟩,⟨⟨Z380,Z4472,Z380,Z380⟩,⟨Z1410,Z6132,Z1410,Z1410⟩,⟨(R u45 Z2333 45),Z7688,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3378⟩,⟨⟨Z883,Z4857,Z883,Z883⟩,⟨(R u29 Z1566 29),Z6500,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2577 49),Z3674⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4049 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1101,(R (R Z5046 u12 12) u76 76),Z1101,Z1101⟩,⟨(R u109 Z1906 109),(R Z6978 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2867⟩,⟨⟨Z275,Z4270,Z275,Z275⟩,⟨(R u93 Z1281 93),Z5583,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2188 106),(R Z7575 u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4547,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6216,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2435,Z7749,Z2435,Z2435⟩,Z3493⟩,⟨⟨Z934,(R (R Z4938 u12 12) u76 76),Z934,Z934⟩,⟨Z1639,(R Z6568 u64 64),Z1639,Z1639⟩,(R u113 Z2616 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4075 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z5163,Z1148,Z1148⟩,⟨Z1975,Z7118,Z1975,Z1975⟩,Z2946⟩,⟨⟨Z297,Z4327,Z297,Z297⟩,⟨Z1335,Z5788,Z1335,Z1335⟩,⟨Z2230,Z7616,Z2230,Z2230⟩,Z3293⟩,⟨⟨(R u79 Z555 79),Z4616,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1490 93),Z6368,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R Z7822 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3546⟩,⟨⟨Z988,(R (R Z4964 u12 12) u76 76),Z988,Z988⟩,⟨Z1725,Z6664,Z1725,Z1725⟩,(R Z2679 u124 124),Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4107 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1192,Z5368,Z1192,Z1192⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z7489 u88 88),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3043⟩,⟨⟨(R u103 Z342 103),Z4402,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1370,Z6024,Z1370,Z1370⟩,⟨(R u45 Z2297 45),(R Z7654 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3320⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4741 u12 12) u76 76),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1510 29),Z6440,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2529 49),Z3616⟩,⟨⟨Z1004,(R (R Z4986 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1818,Z6726,Z1818,Z1818⟩,Z2776,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4007,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1040 u88 88),(R (R Z5015 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1855 104),(R Z6855 u64 64),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u103 Z2830 103)⟩,⟨⟨(R u65 Z233 65),Z4154,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1218,Z5527,Z1218,Z1218⟩,⟨(R u106 Z2174 106),(R Z7538 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4512,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1414,Z6156,Z1414,Z1414⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7696 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3388⟩,⟨⟨Z907,(R (R Z4907 u12 12) u76 76),Z907,Z907⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6520,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u49 Z2588 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4058 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z5052 u12 12) u76 76),Z1114,Z1114⟩,⟨(R Z1945 u40 40),Z6992,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u104 Z2872 104)⟩,⟨⟨Z284,Z4278,Z284,Z284⟩,⟨(R u93 Z1293 93),Z5694,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,Z7582,Z2198,Z2198⟩,Z3208⟩,⟨⟨(R u106 Z492 106),Z4556,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1469 29),Z6244,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u104 Z2478 104),Z7761,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3500⟩,⟨⟨Z954,(R (R Z4947 u12 12) u76 76),Z954,Z954⟩,⟨(R Z1655 u80 80),Z6588,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u60 Z2633 60),Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4083 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,Z5322,Z1155,Z1155⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7138,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u106 Z2991 106)⟩,⟨⟨(R Z321 u15 15),Z4350,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1349,Z5968,Z1349,Z1349⟩,⟨(R Z2238 u111 111),(R Z7626 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3304⟩,⟨⟨(R Z562 u76 76),Z4694,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),Z6388,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z7835,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3566⟩,⟨⟨Z992,(R (R Z4968 u12 12) u76 76),Z992,Z992⟩,⟨(R u106 Z1749 106),Z6680,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2713 113),Z3854⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4115 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1198 u88 88),Z5408,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z2068 104),Z7498,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R Z3049 u124 124)⟩,⟨⟨Z353,Z4418,Z353,Z353⟩,⟨Z1382,Z6052,Z1382,Z1382⟩,⟨(R u45 Z2306 45),(R Z7670 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3333⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4747 u12 12) u76 76),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1530 93),(R Z6456 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2549 113),Z3633⟩,⟨⟨Z1008,(R (R Z4991 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1826,Z6799,Z1826,Z1826⟩,Z2783,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25604 ok25604)
