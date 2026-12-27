import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s33685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522835) (lf 7231862345302922264590) (lf 57349)) (node (lf 122058542669966) (lf 954875276826345507) (lf 1153051260938453072) (lf 122058542669966)) (node (lf 864796144030826654) (lf 1135019264605519912) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810635) (lf 138546787516494) (lf 1810635) (lf 1810635))) (node (node (lf 9740061028098481635332) (lf 3293509) (lf 1153051257046138902) (lf 9740061028098481635332)) (node (lf 11068532865973856059428) (lf 83568118530072) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 963864885774172204) (lf 110514274869385) (lf 110514274869385)) (node (lf 106994141370981130044981282) (lf 90168208162848) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1712269) (lf 3506545) (lf 1108019656671526944) (lf 1712269)) (node (lf 101716973740197) (lf 8265096191712208519192) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 9298059832039456702516) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 140754334302278) (lf 1941613) (lf 1941613))) (node (node (lf 118209782145159) (lf 864785690951942188) (lf 140753058971686) (lf 118209782145159)) (node (lf 4362543145) (lf 900806794409476126) (lf 4362543145) (lf 4362543145)) (node (lf 119311441748119) (lf 12885540928) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928128694) (lf 8707691939896383438856) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1597587) (lf 3277089) (lf 6051207677487115059220) (lf 1597587)) (node (lf 1400995) (lf 13087146062) (lf 1153052362329145452) (lf 1400995)) (node (lf 581699) (lf 917544) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 1135030259722092640) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3490125) (lf 972868784883023904) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 6715398552731947221016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769540) (lf 864786791201767470) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876069) (lf 138005219033120) (lf 1876069) (lf 1876069))) (node (node (lf 46732801155093) (lf 3506557) (lf 8781478931584518651940) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 954849988058611742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 9298122882434240004148) (lf 15101206729) (lf 15101206729)) (node (lf 62129856897071) (lf 138005085749364) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48929945346057) (lf 95668451000366) (lf 1153035866164822072) (lf 48929945346057)) (node (lf 499739) (lf 7896161313535881281566) (lf 499739) (lf 499739)) (node (lf 1777753) (lf 918844280381472840) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 1071984263790706696) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 1044943975133790228) (lf 13221568645)) (node (lf 56628003282983) (lf 123152819290147) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713432342661) (lf 9297969755648862617644) (lf 112713432342661) (lf 112713432342661)) (node (lf 6375989279) (lf 1130484879725854732) (lf 6375989279) (lf 6375989279))) (node (node (lf 1155205) (lf 3539285) (lf 127556502716448) (lf 1155205)) (node (lf 16040452239) (lf 810731503327019032) (lf 16040452239) (lf 16040452239)) (node (lf 51132727140421) (lf 963865983540903982) (lf 51132727140421) (lf 51132727140421)) (node (lf 15369543845) (lf 1130537658029604902) (lf 15369543845) (lf 15369543845))) (node (node (lf 12147925125) (lf 1134990677303123992) (lf 9002902910864219226148) (lf 12147925125)) (node (lf 105015777091751) (lf 7527055295275178770462) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 112162400469046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 1044912088490803208) (lf 7986913395) (lf 7986913395))) (node (node (lf 119307280507029) (lf 963870381587218467) (lf 1044949475913236548) (lf 119307280507029)) (node (lf 1466539) (lf 1008900880973791272) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 117661166649416) (lf 6510288969) (lf 6510288969)) (node (lf 141304157438144) (lf 127552744325132) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 7674584207470803320854) (lf 4764917767)) (node (lf 1333096278779019300) (lf 6420178589958019465240) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8486466154191170060422) (lf 7822320301741961707564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345490641) (lf 1130534357884059662) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9961593105863866925062) (lf 3440993) (lf 1071971067906097184) (lf 9961593105863866925062)) (node (lf 8929043885775664726162) (lf 7896107267041817853976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 7527091336166825705524) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 972885277557686299) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517546408279848181766) (lf 10603749406) (lf 140753058955300) (lf 84023517546408279848181766)) (node (lf 35737953558581) (lf 7084369466302363254814) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406084) (lf 7896107289032050409536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706483601589) (lf 127552475889672) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12617678988) (lf 13087801408) (lf 1062977068696698950) (lf 12617678988)) (node (lf 16980091061) (lf 12214255656) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627905638552) (lf 9298122895628379537484) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178761) (lf 8707691942095406694412) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 1044925283033186318) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 1008918473160097859) (lf 9076861052532334362712) (lf 53330676293663)) (node (lf 11806208975238779568160) (lf 138546787237928) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2056415) (lf 117661971955796) (lf 2056415) (lf 2056415))) (node (node (lf 9740205152083657170950) (lf 3227975) (lf 828752495148040224) (lf 9740205152083657170950)) (node (lf 11068532865973856010252) (lf 1134990677302902808) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502125705) (lf 9298167914032467279916) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876163) (lf 138001863180320) (lf 1876163) (lf 1876163))) (node (node (lf 1543675923) (lf 3408249) (lf 7305658340891777351716) (lf 1543675923)) (node (lf 134702322573477) (lf 963853890657894424) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843434569) (lf 7896125296833490157620) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792429613) (lf 1130534362313244752) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7896026202252887867526) (lf 954857684640227372) (lf 9076870032243798425638) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 7822338308443889827870) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 9298113881832055013440) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913369) (lf 7305793433487435923464) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 828743699054985236) (lf 1409359877)) (node (lf 55528357437477) (lf 1597518) (lf 1153055660998295662) (lf 55528357437477)) (node (lf 1630403) (lf 7822203208151649861676) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 1130480481410842632) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624270987) (lf 3457359) (lf 882806686598234144) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 7895990173451506008088) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769480) (lf 105564793733166) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564549) (lf 1130533259848810532) (lf 7852564549) (lf 7852564549))) (node (node (lf 10182981059645284720644) (lf 878288798956634136) (lf 7674728330355460833316) (lf 10182981059645284720644)) (node (lf 31339772796967) (lf 10603528222) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150867) (lf 1135006070466281524) (lf 14430150867) (lf 14430150867)) (node (lf 16040935654) (lf 1130534364192292972) (lf 16040935654) (lf 16040935654))) (node (node (lf 48930482233365) (lf 864790088998453300) (lf 1062977067757174840) (lf 48930482233365)) (node (lf 516123) (lf 963857189192777758) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 112163608428616) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050138345532) (lf 9076861008551869251592) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074183301) (lf 3522863) (lf 828744798566613014) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 15033172035) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 7822239236948668891180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 1130512367516958732) (lf 1843297) (lf 1843297))) (node (node (lf 1679501) (lf 3473751) (lf 140750642249760) (lf 1679501)) (node (lf 1581231) (lf 819738700300075032) (lf 1581231) (lf 1581231)) (node (lf 59928551661581) (lf 954858786031042606) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 1130517868027969592) (lf 7449927719) (lf 7449927719))) (node (node (lf 1237015) (lf 774706001822973982) (lf 8707800041680603316260) (lf 1237015)) (node (lf 135802102669479) (lf 783713204097630238) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 12214452278) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662547) (lf 6789068426640514777096) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094446217) (lf 12214362166) (lf 1153040265016705092) (lf 101715094446217)) (node (lf 1548349) (lf 1008901980485435432) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 138551887888456) (lf 123709622509781) (lf 123709622509781)) (node (lf 3187075) (lf 6789140486433576091660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 8781388851895389683734) (lf 11208302727)) (node (lf 3020251147) (lf 7526983234382605828120) (lf 3020251147) (lf 3020251147)) (node (lf 48933166964805) (lf 7822338316140471222316) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345441489) (lf 1130517865612050452) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10671480967) (lf 3539297) (lf 1062968266563715104) (lf 10671480967)) (node (lf 64324987412517) (lf 7822338305145354944536) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 7527136372163099492404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541542600) (lf 1130533261996294212) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87421443301511) (lf 95668450738216) (lf 1153052357497307172) (lf 87421443301511)) (node (lf 35737953558569) (lf 100066161770526) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 918839882334961728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 1044925282630533128) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 120958896734348) (lf 109962102161480) (lf 9076861042636729712710) (lf 120958896734348)) (node (lf 4362592311) (lf 105560632983592) (lf 4362592311) (lf 4362592311)) (node (lf 778333) (lf 123158993305676) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 9076861010750892507148) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1044926382544830478) (lf 1335429)) (node (lf 10625756967207516225560) (lf 1135019264605519939) (lf 1153056759033544792) (lf 10625756967207516225560)) (node (lf 12953575609) (lf 1135023662652096552) (lf 12953575609) (lf 12953575609)) (node (lf 1126021967398977738) (lf 1135023662652325972) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 10268778629) (lf 3408201) (lf 972867685371379744) (lf 10268778629)) (node (lf 130303739125901) (lf 774702704026288152) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 6715425586424339398702) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892547) (lf 118753161642011) (lf 1892547) (lf 1892547))) (node (node (lf 10134659219) (lf 3539321) (lf 8707610890496253411364) (lf 10134659219)) (node (lf 101716973625493) (lf 123155503644696) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 1008905279020580916) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135037413930598604) (lf 138004280311896) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 18143619768341) (lf 94568939651116) (lf 8707746009480191049784) (lf 18143619768341)) (node (lf 864792845495992472) (lf 9298077834343338311710) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122609976533143) (lf 9298122889031309770816) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716105818168) (lf 1044943974328483848) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 1107966880112705556) (lf 2483134469)) (node (lf 810742502000967812) (lf 1008922877850550356) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 6715425585324827770924) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810637) (lf 1130517864806744072) (lf 1810637) (lf 1810637))) (node (node (lf 1207006482449645572) (lf 3211601) (lf 127555697311776) (lf 1207006482449645572)) (node (lf 11142328850567594819598) (lf 6715425574329711493144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5167996939) (lf 109962840309806) (lf 5167996939) (lf 5167996939)) (node (lf 16443580645) (lf 1130504672680280102) (lf 16443580645) (lf 16443580645))) (node (node (lf 12147925139) (lf 878307490654584856) (lf 8781532974780047196196) (lf 12147925139)) (node (lf 65424767508503) (lf 774706002561171486) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 864791189248278582) (lf 1744981) (lf 1744981)) (node (lf 16040902830) (lf 1130538762238869612) (lf 16040902830) (lf 16040902830))) (node (node (lf 31338296188937) (lf 1008905279020490804) (lf 9076861034940148318264) (lf 31338296188937)) (node (lf 94905178124558540946620442) (lf 9298167906335885885470) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106505241) (lf 109958679609416) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345131196) (lf 6051171644292049518604) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1006706695) (lf 3473717) (lf 127553415413782) (lf 1006706695)) (node (lf 1035927981531652258) (lf 1335408) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98530627489893313900199942) (lf 7527136367765052981292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738600517712) (lf 1130534357749841932) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1171471) (lf 3391835) (lf 1062958370958917664) (lf 1171471)) (node (lf 3691421747) (lf 864774696573861912) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 9298122879135705120814) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 1130534360702631992) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836387863) (lf 918821190502998046) (lf 1153035864822644772) (lf 47830836387863)) (node (lf 135801968320663) (lf 7084360459103108497438) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007239381) (lf 117659958689846) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566579) (lf 1044917586049024008) (lf 8389566579) (lf 8389566579))) (node (node (lf 828746454143238280) (lf 107215269249088) (lf 9003074065242245660740) (lf 828746454143238280)) (node (lf 4094074925) (lf 954862082686615592) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509721) (lf 1135019264605536332) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 7969732107153134878732) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 8707691947592964833302) (lf 13355835527)) (node (lf 11611234443) (lf 711652311524687896) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 112161729380396) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153045214564909264) (lf 1130537656821645332) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9597722761) (lf 3244397) (lf 130857453862944) (lf 9597722761)) (node (lf 64325255864341) (lf 112160387203096) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523139655) (lf 864790092018352180) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 140754334285892) (lf 1925227) (lf 1925227))) (node (node (lf 118207768879239) (lf 138546787147816) (lf 8707691956389057855526) (lf 118207768879239)) (node (lf 3825655833) (lf 7822284265248361283614) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 918839884616663104) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 1044926382142177288) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 86441664369572614550798358) (lf 109964249923656) (lf 1153040265822011472) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 954873077803057192) (lf 4228309023) (lf 4228309023)) (node (lf 778323) (lf 116555749425230) (lf 778323) (lf 778323)) (node (lf 3260685) (lf 828740400520101902) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 8781713106670514438158) (lf 1335431)) (node (lf 352291) (lf 117653516173347) (lf 140753462165614) (lf 352291)) (node (lf 17248559289) (lf 123152819290152) (lf 17248559289) (lf 17248559289)) (node (lf 8389402717) (lf 123159664394326) (lf 8389402717) (lf 8389402717))) (node (node (lf 1138699) (lf 3375437) (lf 140748494503968) (lf 1138699)) (node (lf 12684992653) (lf 774702706307989528) (lf 12684992653) (lf 12684992653)) (node (lf 128107668971721) (lf 819750794927980590) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925283) (lf 138004547862560) (lf 1925283) (lf 1925283))) (node (node (lf 14161207443) (lf 3391869) (lf 7674674287159932289060) (lf 14161207443)) (node (lf 134702322458773) (lf 819741997224230942) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078771784) (lf 8265096207105371308084) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298226494919463764140) (lf 1130538760896692312) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18143619768329) (lf 1135001672419401772) (lf 1044949475107930168) (lf 18143619768329)) (node (lf 105565532897432) (lf 1008893184392675358) (lf 105565532897432) (lf 105565532897432)) (node (lf 9076798002144061571222) (lf 123158187999296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 1153035862943596552) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 7969732111551181389844) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 14227767363) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 810742496161595436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338127) (lf 1130534357481406472) (lf 6510338127) (lf 6510338127))) (node (node (lf 11610988683) (lf 3391829) (lf 140749836845088) (lf 11610988683)) (node (lf 12819226791) (lf 810731501045317656) (lf 12819226791) (lf 12819226791)) (node (lf 1053954476615417994) (lf 918829989012013102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676933) (lf 1130522264866586662) (lf 15906676933) (lf 15906676933))) (node (node (lf 12147957909) (lf 107212584894488) (lf 7969885242734605287460) (lf 12147957909)) (node (lf 93696104730989123407757334) (lf 774706004842872862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 900819986267308086) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657386792662171728) (lf 140754334629998) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 84628054252200188107210772) (lf 12080144436) (lf 1153055657374416952) (lf 84628054252200188107210772)) (node (lf 2056381) (lf 138549069316126) (lf 2056381) (lf 2056381)) (node (lf 53332287332377) (lf 954873079682203720) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224555201) (lf 828739301008474124) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 6125057705276382412822) (lf 1543626759)) (node (lf 31338833174565) (lf 16912449603) (lf 31338833174565) (lf 31338833174565)) (node (lf 118210990497927) (lf 864785693971841068) (lf 118210990497927) (lf 118210990497927)) (node (lf 12986944728738332016672) (lf 882783600545136654) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 25840603750407) (lf 3539291) (lf 140750776483872) (lf 25840603750407)) (node (lf 12148170899) (lf 864774698855563288) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 1135002771931398190) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577847527) (lf 891820486613844036) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447049751) (lf 1008893184392585246) (lf 1153040262869221412) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 8264952079822667284510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 138550679928886) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329300565) (lf 828737101985218568) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 972878684850651272) (lf 105564055928896) (lf 1044949476047454278) (lf 972878684850651272)) (node (lf 1581245) (lf 12080021544) (lf 1581245) (lf 1581245)) (node (lf 119311307448473) (lf 954875278705459276) (lf 119311307448473) (lf 119311307448473)) (node (lf 3416479) (lf 9076536751577721241612) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 1153040261929697302) (lf 7305658333200028598407)) (node (lf 1417261) (lf 810731499300388888) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 8265096202707324796972) (lf 48933703852041) (lf 48933703852041)) (node (lf 827459) (lf 1130511268676403222) (lf 827459) (lf 827459))) (node (node (lf 14026924169) (lf 3375473) (lf 1108015258624950304) (lf 14026924169)) (node (lf 93091568025198314593337364) (lf 83570400542744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028197523471) (lf 900818886755680308) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 1130533262130511942) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782145171) (lf 810742495423397932) (lf 1153035864956862502) (lf 118209782145171)) (node (lf 31339638497305) (lf 9298023791147809767454) (lf 31339638497305) (lf 31339638497305)) (node (lf 103366625961301253300994070) (lf 963875879145553984) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 7231952413996934955016) (lf 7986667575) (lf 7986667575))) (node (node (lf 122606218043535) (lf 13423370312) (lf 140753059315792) (lf 122606218043535)) (node (lf 12953575583) (lf 1135017065582231592) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 14362001486) (lf 680011) (lf 680011)) (node (lf 3211535) (lf 1107963581577822222) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 7305649321597894688782) (lf 90117)) (node (lf 999903581552427150) (lf 954875276826345539) (lf 1153052360450097232) (lf 999903581552427150)) (node (lf 1581121) (lf 13690830888) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 917582) (lf 2056413) (lf 2056413))) (node (node (lf 9740205143286557491204) (lf 3342661) (lf 1153052356557783062) (lf 9740205143286557491204)) (node (lf 11068532857727317475340) (lf 963853888912687128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013063) (lf 9298122878036193493036) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892581) (lf 137999849668640) (lf 1892581) (lf 1892581))) (node (node (lf 1712265) (lf 3252619) (lf 140753863868448) (lf 1712265)) (node (lf 101716973740181) (lf 954846691403137048) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412365) (lf 109963242962996) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 1130522267685158992) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6715326495144419672198) (lf 900827139401121836) (lf 8781713119864653971494) (lf 6715326495144419672198)) (node (lf 4362543129) (lf 9298059819944828796958) (lf 4362543129) (lf 4362543129)) (node (lf 122610110881991) (lf 7896161332227578953792) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 8781478916191355863048) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 6789077440436839301140) (lf 7158066364012550996100)) (node (lf 1466531) (lf 138546787237955) (lf 9076897092324469669996) (lf 1466531)) (node (lf 614467) (lf 16912449576) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 15033303136) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 3539277) (lf 127554489204768) (lf 11476770955)) (node (lf 1433647) (lf 7084333434206809341976) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 7822284274044454305838) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852630117) (lf 17181925408) (lf 7852630117) (lf 7852630117))) (node (node (lf 10182981044251920580612) (lf 3539325) (lf 9076626836764408348708) (lf 10182981044251920580612)) (node (lf 9002857884217955877012) (lf 1008893184392364062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 117659824472116) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856700463) (lf 138005219967094) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 48932092846103) (lf 1008901980485607470) (lf 9002983986652628320312) (lf 48932092846103)) (node (lf 1007677) (lf 954849989938020382) (lf 1007677) (lf 1007677)) (node (lf 53332287348821) (lf 7896125307828606435400) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347548) (lf 1108013060809736200) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 1044949472692011028) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 123156241973344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111478853765) (lf 98967589650476) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321431) (lf 76974068596748) (lf 15101321431) (lf 15101321431))) (node (node (lf 11610988677) (lf 3359063) (lf 1062957271447273504) (lf 11610988677)) (node (lf 131403384971431) (lf 9297969744653746339864) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 1008901980485697582) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 1130538757541249062) (lf 1892455) (lf 1892455))) (node (node (lf 14295408773) (lf 10201096216) (lf 9076689887159191650340) (lf 14295408773)) (node (lf 105015777091735) (lf 783713201815928862) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762089264516544363790356) (lf 1008906378532208694) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679251) (lf 1044913188002447368) (lf 7852679251) (lf 7852679251))) (node (node (lf 101715094462601) (lf 100066497790006) (lf 8707800059272789360708) (lf 101715094462601)) (node (lf 2056371) (lf 94565516541992) (lf 2056371) (lf 2056371)) (node (lf 53332287234073) (lf 123158724870216) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248813248) (lf 1062926485121400844) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 7969732112650693017622) (lf 4765048839)) (node (lf 10920724715757726105608) (lf 6641539518842936737816) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1035945575395639430) (lf 7896107278036934131756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709890961617) (lf 140754333843470) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9961593105864873598982) (lf 3473761) (lf 1107999865461932064) (lf 9961593105864873598982)) (node (lf 1482805) (lf 8265042148516679974936) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 8264961099116549947444) (lf 130305886822541) (lf 130305886822541)) (node (lf 15503777959) (lf 972885279906660420) (lf 15503777959) (lf 15503777959))) (node (node (lf 87421443301523) (lf 13087522846) (lf 9003074047650059616292) (lf 87421443301523)) (node (lf 31339772813353) (lf 7527091324072197799966) (lf 31339772813353) (lf 31339772813353)) (node (lf 8117540287063797563540) (lf 900825486107148352) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 1071931485487104008) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14765162636) (lf 918844280247222339) (lf 1071984267951456326) (lf 14765162636)) (node (lf 1548461) (lf 918839882200645672) (lf 1548461) (lf 1548461)) (node (lf 977398781112287384) (lf 117661435084876) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211529) (lf 1044949472155140108) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 8781388847497343172622) (lf 1106053)) (node (lf 53330676293657) (lf 112161125695564) (lf 1153051261475323992) (lf 53330676293657)) (node (lf 1441187619047702560) (lf 639016) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1728715) (lf 1008922872280514644) (lf 1728715) (lf 1728715))) (node (node (lf 9740205152083657170948) (lf 3260743) (lf 882795691481792544) (lf 9740205152083657170948)) (node (lf 11611234469) (lf 10200875032) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 123156845821996) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876131) (lf 108856349032475) (lf 1876131) (lf 1876131))) (node (node (lf 3422740499) (lf 3424633) (lf 7674593222366639472676) (lf 3422740499)) (node (lf 134702322573461) (lf 9298122867041077215256) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192783) (lf 918833287546896436) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792233005) (lf 1130537660848177232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026205551489900678) (lf 1008900880973791267) (lf 1153052357631524902) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 7896125284738862252062) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164807) (lf 116561118134336) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913337) (lf 1044942874816839688) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 891794094777696276) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 963886874261880899) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 1130494775062216712) (lf 16980353237) (lf 16980353237))) (node (node (lf 909820592747806859) (lf 3490127) (lf 891813885987192864) (lf 909820592747806859)) (node (lf 11142328850567594852390) (lf 783709905562746904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262142083443753096) (lf 7822320302841473335342) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564517) (lf 1071946878649925659) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268876947) (lf 774702703288090648) (lf 7969876235535350530084) (lf 10268876947)) (node (lf 34638441930791) (lf 6641602572536254922782) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916691) (lf 12080513076) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 1130537662727225452) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759285257) (lf 918833285130903604) (lf 1071984267011932216) (lf 31337759285257)) (node (lf 1007679) (lf 9298122870339612098590) (lf 1007679) (lf 1007679)) (node (lf 6510288983) (lf 954873077803106376) (lf 6510288983) (lf 6510288983)) (node (lf 114852565098911132447113276) (lf 1153051256106614792) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 891795194289324054) (lf 13221666949)) (node (lf 100617059360903) (lf 15033983072) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 8264961094718503436332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690018337) (lf 1130517865075179532) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11610988677) (lf 3490135) (lf 936857579513495584) (lf 11610988677)) (node (lf 1581229) (lf 8264961083723387158552) (lf 1581229) (lf 1581229)) (node (lf 100344827939109294114947140) (lf 9298113871936450363438) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798663) (lf 1130522266074546232) (lf 7986798663) (lf 7986798663))) (node (node (lf 17044108140563) (lf 810734798842003486) (lf 8781587017975575740452) (lf 17044108140563)) (node (lf 135802102669463) (lf 9297942726354516951070) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400518164) (lf 116560447045686) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662515) (lf 7969660047360073564168) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280490633) (lf 13087719478) (lf 1071984267817238596) (lf 119307280490633)) (node (lf 4362575925) (lf 1135002771930857512) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764553) (lf 954875276826361932) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195139) (lf 7231862344203410636812) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 9002749780780306956310) (lf 13355786375)) (node (lf 3154468875) (lf 711652309242986520) (lf 3154468875) (lf 3154468875)) (node (lf 40136939708425) (lf 7896125292435443646508) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 138004279754772) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11745222791) (lf 3162467) (lf 1071975465952673824) (lf 11745222791)) (node (lf 33538930286629) (lf 7896125281440327368728) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854109071898132620) (lf 864790089736650804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108541542600) (lf 1130534361507938372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615985504407) (lf 112163272884264) (lf 9076897052742051069988) (lf 100615985504407)) (node (lf 35737953558553) (lf 7379562407478526738462) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834291348) (lf 7822338327135587500096) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980596) (lf 8707601867903835865096) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302559) (lf 109956397858883) (lf 1153051260267364422) (lf 1302559)) (node (lf 4362592303) (lf 1135012667535654952) (lf 4362592303) (lf 4362592303)) (node (lf 761939) (lf 1135019264605814860) (lf 761939) (lf 761939)) (node (lf 3178765) (lf 1153055654421626892) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1153040261392826382) (lf 1597573)) (node (lf 1297089473536073752) (lf 13690830915) (lf 1071986469256413292) (lf 1297089473536073752)) (node (lf 17248559295) (lf 14227767336) (lf 17248559295) (lf 17248559295)) (node (lf 1810525) (lf 14227996756) (lf 1810525) (lf 1810525))) (node (node (lf 13490004101) (lf 3424585) (lf 127554354970656) (lf 13490004101)) (node (lf 12684992677) (lf 7822194189957278826520) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906181) (lf 8264952088618760306734) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892515) (lf 118755510911008) (lf 1892515) (lf 1892515))) (node (node (lf 12013707411) (lf 3187075) (lf 1153012775078117412) (lf 12013707411)) (node (lf 134702591025317) (lf 1134990677303492632) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192777) (lf 98963563331636) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135037413930598572) (lf 1130533263338471512) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13745439023113) (lf 94565516730412) (lf 7674737348549831868472) (lf 13745439023113)) (node (lf 105565532897460) (lf 112160789856286) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 117660629778496) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862694456) (lf 1153030365385375752) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 7231862348601457147924) (lf 4630618117)) (node (lf 1026919682631049378) (lf 116555749425219) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042086981) (lf 7084360466799689891884) (lf 55531042086981) (lf 55531042086981)) (node (lf 2072797) (lf 1130522262853320712) (lf 2072797) (lf 2072797))) (node (node (lf 9887797121270128132100) (lf 3244369) (lf 1062950674377408544) (lf 9887797121270128132100)) (node (lf 11745452199) (lf 7084360455804573614104) (lf 11745452199) (lf 11745452199)) (node (lf 15772262603) (lf 918829986730311726) (lf 15772262603) (lf 15772262603)) (node (lf 15638241477) (lf 1130511269750145062) (lf 15638241477) (lf 15638241477))) (node (node (lf 14295408787) (lf 900803493190197272) (lf 9002893903664964468772) (lf 14295408787)) (node (lf 65424633159703) (lf 7822194193255813709854) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369477) (lf 8265006136212335362102) (lf 48933972369477) (lf 48933972369477)) (node (lf 131407344877742) (lf 140753326931995) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48930482233353) (lf 98963563241524) (lf 1153051259327840312) (lf 48930482233353)) (node (lf 1564861) (lf 123155906297886) (lf 1564861) (lf 1564861)) (node (lf 5973401625) (lf 1135017065582280776) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 1044916486805815308) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543577607) (lf 3522869) (lf 1071939182068498454) (lf 1543577607)) (node (lf 1035923583015338118) (lf 917571) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 864785691690139692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106389051217826615441096736) (lf 1130537656284774412) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 25840603750411) (lf 3440987) (lf 1071965570347876384) (lf 25840603750411)) (node (lf 3691405331) (lf 7822284261949826400280) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939107644646129676) (lf 117659421818926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577798375) (lf 1130537659237564472) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447000599) (lf 86866653634590) (lf 1044953871812329508) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 7527082316872943042590) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237781) (lf 9298167919530025418806) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566549) (lf 8781325793804024987656) (lf 8389566549) (lf 8389566549))) (node (node (lf 972861642219094152) (lf 954868679756505152) (lf 9076861041537218084932) (lf 972861642219094152)) (node (lf 8389107765) (lf 963869282075574312) (lf 8389107765) (lf 8389107765)) (node (lf 119311441666201) (lf 13690847308) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293443) (lf 1044925282898968588) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 8781478923887937257494) (lf 11208417415)) (node (lf 11745452171) (lf 9297870665461944008728) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 1008900880974069804) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153045214430691536) (lf 140754333892628) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1171597) (lf 3309933) (lf 134155988795424) (lf 1171597)) (node (lf 64324987297813) (lf 954846689524039704) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806791) (lf 9298023803242437673012) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 1130517868967493702) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782161559) (lf 138551552344104) (lf 8781478932684030279718) (lf 118209782161559)) (node (lf 35737953542185) (lf 7896071241543333707806) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254295) (lf 9298077853035035983936) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 8707610875103090622472) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550798350) (lf 1135017065582231619) (lf 1062977069367787600) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 963880277192015912) (lf 4228243487) (lf 4228243487)) (node (lf 778315) (lf 1135023662652096590) (lf 778315) (lf 778315)) (node (lf 3293453) (lf 891790796242812942) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 9076861011850404134926) (lf 1597575)) (node (lf 417827) (lf 117653516173379) (lf 140753864818804) (lf 417827)) (node (lf 1153027620231151800) (lf 1135030259721961512) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241820749) (lf 1135024762163953750) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739467) (lf 3391821) (lf 828753594659684384) (lf 1006739467)) (node (lf 15906349229) (lf 9297933715856727310360) (lf 15906349229) (lf 15906349229)) (node (lf 119311039013001) (lf 819750797209681966) (lf 119311039013001) (lf 119311039013001)) (node (lf 1990851) (lf 138004682096672) (lf 1990851) (lf 1990851))) (node (node (lf 945853788350218387) (lf 3416479) (lf 7969822192339821985828) (lf 945853788350218387)) (node (lf 6936804533563976614036) (lf 864777994169024542) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 954862084565925940) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135037413527748780) (lf 140754334449752) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 31338296188951) (lf 11544059948) (lf 8707800052675719594040) (lf 31338296188951)) (node (lf 105565532881048) (lf 86868935426078) (lf 105565532881048) (lf 105565532881048)) (node (lf 9076770979996205891734) (lf 1135012667536048192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 1044953869933281288) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 1044925283435839508) (lf 9463472261)) (node (lf 1368103) (lf 14228676692) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7822230229749414133804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338079) (lf 1130537656016338952) (lf 6510338079) (lf 6510338079))) (node (node (lf 13758472331) (lf 3424597) (lf 891820483057057824) (lf 13758472331)) (node (lf 11745419407) (lf 7822230218754297856024) (lf 11745419407) (lf 11745419407)) (node (lf 1679437) (lf 9298077843139431333934) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 138004279902246) (lf 15906676901) (lf 15906676901))) (node (node (lf 14295441557) (lf 954846689523949592) (lf 1044943976207532068) (lf 14295441557)) (node (lf 101717107957927) (lf 9297933719155262193694) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 7896107283534492270646) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317723713616) (lf 1130538762775740532) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84628054252200188107194376) (lf 13087703092) (lf 1153056756886061112) (lf 84628054252200188107194376)) (node (lf 1564851) (lf 900814488306286632) (lf 1564851) (lf 1564851)) (node (lf 5973385289) (lf 9298113886230101524552) (lf 5973385289) (lf 5973385289)) (node (lf 17249042656) (lf 882782497342226444) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 6789140491931134230550) (lf 2617368583)) (node (lf 22542605918217) (lf 16913031292) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 9298023798844391161900) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 12986944727638820388896) (lf 1130511268139532302) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 43433863667727) (lf 3318163) (lf 972891874627551264) (lf 43433863667727)) (node (lf 16308936883) (lf 9298023787849274884120) (lf 16308936883) (lf 16308936883)) (node (lf 112713566560397) (lf 11677859886) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047))) (node (node (lf 84022336846697872777953286) (lf 89620801781790) (lf 1071984265669754916) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 810734801861902366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 7527172407557188288576) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 891787497707929608) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 253979) (lf 1135012670153392192) (lf 1153035867104346182) (lf 253979)) (node (lf 16980123837) (lf 900819985864507432) (lf 16980123837) (lf 16980123837)) (node (lf 123709622395033) (lf 9298113888429124780108) (lf 123709622395033) (lf 123709622395033)) (node (lf 3449251) (lf 7231952416195958210572) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1062977065475473430) (lf 1122313)) (node (lf 24741897609229) (lf 864774695634141208) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101460473106039095364) (lf 954857686519414828) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 827427) (lf 1130517865746268182) (lf 827427) (lf 827427))) (node (node (lf 1712271) (lf 3408241) (lf 140753326932000) (lf 1712271)) (node (lf 93091568007182266614972436) (lf 1134990677303214104) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 100948774286038799349235726) (lf 7822320306140008218676) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 1130534361642156102) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488007) (lf 819749701120606252) (lf 9002983976757023670310) (lf 100615985488007)) (node (lf 3825639465) (lf 105563719991326) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 1008911876090347584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798700558169410289718) (lf 7674674271766769500168) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 104464276177038) (lf 112155421147171) (lf 8781713142954398154832) (lf 104464276177038)) (node (lf 12819292335) (lf 13422362664) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608356753915930) (lf 123152819290190) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244303) (lf 140747018076174) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 7674584203072756809742) (lf 155653)) (node (lf 35736342749209) (lf 954875284275494988) (lf 1071984269159415896) (lf 35736342749209)) (node (lf 11806208975238779568160) (lf 116553870327848) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827027) (lf 16912449614) (lf 1827027) (lf 1827027))) (node (node (lf 9740205152082650513412) (lf 3162439) (lf 1153055655092715542) (lf 9740205152082650513412)) (node (lf 11068532865973856059404) (lf 1008889885857480728) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 117659287601196) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925349) (lf 107756703186971) (lf 1925349) (lf 1925349))) (node (node (lf 114358739894408) (lf 3309943) (lf 140753998102560) (lf 114358739894408)) (node (lf 134702591025331) (lf 9298113859841822457880) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434573) (lf 918833285265195060) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930605) (lf 138004280246352) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7895918115861830975622) (lf 918828892922937388) (lf 9076861025044543668262) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 109961766567966) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 8265096213702441074752) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805122822326) (lf 9002839845076273135624) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1044917586854330388) (lf 1089541)) (node (lf 1351717) (lf 1335374) (lf 1153055660864077932) (lf 1351717)) (node (lf 680003) (lf 7084333445201925619756) (lf 680003) (lf 680003)) (node (lf 16980386013) (lf 138553498501216) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624254603) (lf 3359055) (lf 1107976775717404704) (lf 13624254603)) (node (lf 61027123585063) (lf 783709903281045528) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560226109437932765320) (lf 8265006131814288850990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693637) (lf 1130517866685792292) (lf 7315693637) (lf 7315693637))) (node (node (lf 10182981059645284720658) (lf 3383707) (lf 1153022670682914852) (lf 10182981059645284720658)) (node (lf 9002857885867424645268) (lf 86868935114782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 9298167918430513791028) (lf 5839167571) (lf 5839167571)) (node (lf 61030076637231) (lf 17181925608) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 18143619751945) (lf 11678277678) (lf 9076770962947600744504) (lf 18143619751945)) (node (lf 516147) (lf 9298113863140357341214) (lf 516147) (lf 516147)) (node (lf 5973401685) (lf 918844282663174216) (lf 5973401685) (lf 5973401685)) (node (lf 14020088513050675347516) (lf 140753058725896) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 9076861015148939018260) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1135030262339436640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 7084369473998944649260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321375) (lf 137998104789004) (lf 15101321375) (lf 15101321375))) (node (node (lf 13758472325) (lf 3408215) (lf 1098986069003108384) (lf 13758472325)) (node (lf 8781505959233624260750) (lf 98966247473176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 95665028448302) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986864231) (lf 140754334040102) (lf 7986864231) (lf 7986864231))) (node (node (lf 14295670933) (lf 13087473688) (lf 7969930278730879074340) (lf 14295670933)) (node (lf 135802505339063) (lf 7822203200455068467230) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 100063074959414) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 5534689829625983565832) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307280507017) (lf 1135007172595253302) (lf 9002947964452679057476) (lf 119307280507017)) (node (lf 2056363) (lf 1135001672419213352) (lf 2056363) (lf 2056363)) (node (lf 6510288921) (lf 1135017065582559304) (lf 6510288921) (lf 6510288921)) (node (lf 141304157438144) (lf 1107962482066194444) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 1044925283570057238) (lf 9597689991)) (node (lf 1400875) (lf 6715326495137909162008) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9298059827641410191404) (lf 1646665) (lf 1646665)) (node (lf 141302345474265) (lf 81366008160276) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10671480971) (lf 3490145) (lf 140751447654432) (lf 10671480971)) (node (lf 31339638579237) (lf 109961363914776) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132676) (lf 100067638165556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541542600) (lf 1130522266879852612) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615582834835) (lf 94568939094056) (lf 9076861023945032040484) (lf 100615582834835)) (node (lf 31339772813337) (lf 7822239229252087496734) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406036) (lf 9298059838636526469184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 1107960283042938888) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14765490324) (lf 918844288233209928) (lf 1108013064970485830) (lf 14765490324)) (node (lf 16980091053) (lf 963875879145439272) (lf 16980091053) (lf 16980091053)) (node (lf 1008925627905540248) (lf 1008918474234003532) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227913) (lf 1153040261258608652) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 9002749776382260445198) (lf 1138821)) (node (lf 1297071879269629976) (lf 112163273179212) (lf 1153052360986968152) (lf 1297071879269629976)) (node (lf 1441187619047669792) (lf 1008922871206674472) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 2056403) (lf 9298167936022699835476) (lf 2056403) (lf 2056403))) (node (node (lf 10268778631) (lf 3293511) (lf 891802890870751264) (lf 10268778631)) (node (lf 11611234445) (lf 7084324427007554584600) (lf 11611234445) (lf 11611234445)) (node (lf 119311039013061) (lf 11543642156) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925351) (lf 108859906113568) (lf 1925351) (lf 1925351))) (node (node (lf 5570224147) (lf 3449251) (lf 7969741127546529169444) (lf 5570224147)) (node (lf 103916265447589) (lf 117657945423896) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395977) (lf 9298077846437966217268) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016382146554406048989228) (lf 1130538760359821392) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551422750854) (lf 1008900885470511148) (lf 7674728341350577111096) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 8265060166213724373022) (lf 106115288719513) (lf 106115288719513)) (node (lf 118211661586583) (lf 8265105220901695832128) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986683961) (lf 8781532959386884407304) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 972858889278324756) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 963886881576763476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 783720900679024684) (lf 1728707) (lf 1728707)) (node (lf 1810645) (lf 1130504670667014152) (lf 1810645) (lf 1810645))) (node (node (lf 1155085) (lf 3539279) (lf 936849882931986464) (lf 1155085)) (node (lf 11142328842320922066958) (lf 9297942723055982067736) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5302231115) (lf 8265042160611307880494) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 1071946879522947108) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 810731500307120152) (lf 1044942876695887908) (lf 99516071190675)) (node (lf 31339772698647) (lf 7084324430306089467934) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 138550545711156) (lf 14430134419) (lf 14430134419)) (node (lf 131407344877742) (lf 1108015258624950299) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48929945329673) (lf 954862082686738484) (lf 1108013064030961720) (lf 48929945329673)) (node (lf 417835) (lf 117658348077086) (lf 417835) (lf 417835)) (node (lf 53332287348761) (lf 963880277192065096) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719085) (lf 9076870015751124008968) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 936831191234117654) (lf 13221798021)) (node (lf 127005338427527) (lf 138549404860528) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172895966150788) (lf 9297978762848117375020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332555800657) (lf 138004279689228) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13758472325) (lf 3539287) (lf 972886377069330464) (lf 13758472325)) (node (lf 12886327468) (lf 100065759117336) (lf 12886327468) (lf 12886327468)) (node (lf 100344237589254090412032012) (lf 116559910174766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798631) (lf 138004280049720) (lf 7986798631) (lf 7986798631))) (node (node (lf 17044108140551) (lf 864777994370547742) (lf 9002947946860493013028) (lf 17044108140551)) (node (lf 100617327796375) (lf 95668115193886) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771155) (lf 8265105215404137693238) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880275) (lf 675614713043927048) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007061) (lf 900827140743299136) (lf 1108013064836268100) (lf 119309428007061)) (node (lf 4362575917) (lf 11677319208) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764505) (lf 1008918473160114252) (lf 119311441764505) (lf 119311441764505)) (node (lf 3219847) (lf 7305649320498383061004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 7231952421693516349462) (lf 10134610055)) (node (lf 7181033515) (lf 7822131139562495524888) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852103) (lf 8265060173910305767468) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214564942040) (lf 1130533258775068692) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11745353871) (lf 3195235) (lf 1108004263508508704) (lf 11745353871)) (node (lf 31339638464533) (lf 918817894384107544) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 7822284277342989189172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638249672) (lf 1130537660042870852) (lf 15638249672) (lf 15638249672))) (node (node (lf 118208171548823) (lf 10939383848) (lf 1153055656032239652) (lf 118208171548823)) (node (lf 4362543159) (lf 7527136360068471586846) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 7896125303430559924288) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 8781388844198808289288) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 18144022421519) (lf 109964249645128) (lf 1153052359779008582) (lf 18144022421519)) (node (lf 4362592287) (lf 12885426216) (lf 4362592287) (lf 4362592287)) (node (lf 761931) (lf 13691125836) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 6051207674188580175886) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1062977064938602510) (lf 1138823)) (node (lf 303139) (lf 13691805772) (lf 1108015266275442796) (lf 303139)) (node (lf 12953559225) (lf 117655261069352) (lf 12953559225) (lf 12953559225)) (node (lf 6510321749) (lf 138552693194836) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490135177) (lf 3457353) (lf 1098968476816801824) (lf 13490135177)) (node (lf 11611185293) (lf 7895981166252251250712) (lf 11611185293) (lf 11611185293)) (node (lf 119310502109321) (lf 9297969756748374245422) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990891) (lf 16846225440) (lf 1990891) (lf 1990891))) (node (node (lf 14161191059) (lf 3219847) (lf 7231952429390097743908) (lf 14161191059)) (node (lf 134702591025301) (lf 10201464856) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632502292552) (lf 1135006070466002996) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1067481769849749676) (lf 1130534362850115672) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759301653) (lf 107213927350316) (lf 1044943977549709368) (lf 31337759301653)) (node (lf 864792845495992472) (lf 954849988058923038) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061571270) (lf 1008911877164236864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716105588792) (lf 1044949471886704648) (lf 206716105588792) (lf 206716105588792)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 7305649324896429572116) (lf 2483200005)) (node (lf 1026915284114751620) (lf 1135023662652096579) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412128261) (lf 7379508371979579588652) (lf 46734412128261) (lf 46734412128261)) (node (lf 1826911) (lf 138004279656456) (lf 1826911) (lf 1826911))) (node (node (lf 1207006484530044932) (lf 3342673) (lf 1071957873766367264) (lf 1207006484530044932)) (node (lf 11745452175) (lf 7379508360984463310872) (lf 11745452175) (lf 11745452175)) (node (lf 13758980235) (lf 7822338317239982850094) (lf 13758980235) (lf 13758980235)) (node (lf 15638241445) (lf 1130512369261789222) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 900827138058944536) (lf 9076680879959936892964) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 7895981169550786134046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158341) (lf 9298023804341949300790) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946257) (lf 1130537662861443182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48932092911641) (lf 1135006070465912884) (lf 9076870042139403075640) (lf 48932092911641)) (node (lf 1548467) (lf 1134993975838375966) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 13422411848) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445872513899808129212) (lf 6051207673089068548108) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 1107967979624333334) (lf 2617319431)) (node (lf 1035927981061849222) (lf 1597552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 7822284272944942678060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517664) (lf 140754333827084) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 43432789794827) (lf 3473755) (lf 1098987168514752544) (lf 43432789794827)) (node (lf 7717969971) (lf 7896071238244798824472) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114897932) (lf 1008901981559586862) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257863) (lf 1130538758749208632) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830836371475) (lf 107212987547678) (lf 8781623046772594769956) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 810734799580200990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 123157516910646) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566517) (lf 738665108095631368) (lf 8389566517) (lf 8389566517))) (node (node (lf 972878684850667668) (lf 1008911876090232867) (lf 1153051260133146692) (lf 972878684850667668)) (node (lf 8389107757) (lf 1008905279020367912) (lf 8389107757) (lf 8389107757)) (node (lf 123709622493385) (lf 7896161338824648720460) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326211) (lf 8707601870102859120652) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 9002893895968383074326) (lf 13355901063)) (node (lf 15772016811) (lf 86871619387416) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 11543363628) (lf 44535120437257) (lf 44535120437257)) (node (lf 843877) (lf 137998775877654) (lf 843877) (lf 843877))) (node (node (lf 14026924173) (lf 3285391) (lf 135255500439584) (lf 14026924173)) (node (lf 93089501971846011145191444) (lf 963853888912998424) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523106831) (lf 105565196386356) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960235) (lf 1130522267014070342) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488019) (lf 1335336) (lf 1153022670817132582) (lf 100615985488019)) (node (lf 35737953542169) (lf 8265006123018195828766) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426780905495) (lf 112163071557696) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896983) (lf 8781397851398063046664) (lf 7986896983) (lf 7986896983))) (node (node (lf 86441664369572064459407374) (lf 1135017070347386952) (lf 1071984268622544976) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 1008916274136809512) (lf 12953575607) (lf 12953575607)) (node (lf 1007711) (lf 14227767374) (lf 1007711) (lf 1007711)) (node (lf 3326221) (lf 972855590743441422) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204363) (lf 3211553) (lf 1153051256509267982) (lf 1204363)) (node (lf 1351843) (lf 117660831105102) (lf 140753999036534) (lf 1351843)) (node (lf 1597507) (lf 15033172008) (lf 1597507) (lf 1597507)) (node (lf 8389369941) (lf 14362214486) (lf 8389369941) (lf 8389369941))) (node (node (lf 2885804043) (lf 3440973) (lf 891803990382395424) (lf 2885804043)) (node (lf 15906218125) (lf 94568200896536) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035209) (lf 100067235512366) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990819) (lf 135247849324571) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3441021) (lf 1044936279626022948) (lf 1220629)) (node (lf 9002857885867424759972) (lf 918821190502776862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 9298113875234985246772) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 138004548878444) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233367) (lf 11543273516) (lf 9002947957855609290808) (lf 48930482233367)) (node (lf 516157) (lf 1134993975838097438) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 12885819456) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 1153040260990173192) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3440941) (lf 7969822183543728963604) (lf 10000343173)) (node (lf 30239724216359) (lf 14362001475) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 7896017206044386557996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054863) (lf 1130538755527983112) (lf 6376054863) (lf 6376054863))) (node (node (lf 11610988683) (lf 3473749) (lf 936856480001851424) (lf 11610988683)) (node (lf 16040452263) (lf 7896017195049270280216) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921925) (lf 112161863598126) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547845) (lf 1130533259983028262) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235077) (lf 954870333587488792) (lf 8707755005684329529380) (lf 117108257235077)) (node (lf 101717107957911) (lf 94568603549726) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610133) (lf 109963377180726) (lf 64327403610133) (lf 64327403610133)) (node (lf 202317723697232) (lf 140754334679156) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 84122774184073) (lf 918834384642531382) (lf 1044943978355015748) (lf 84122774184073)) (node (lf 1564843) (lf 918828887084204072) (lf 1564843) (lf 1564843)) (node (lf 48933972287513) (lf 116561655005256) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249042624) (lf 891789696731185164) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 7231862349700968775702) (lf 4764852231)) (node (lf 31338833174537) (lf 711652306692849688) (lf 31338833174537) (lf 31338833174537)) (node (lf 963880284776317062) (lf 105564659515436) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123710025179345) (lf 1130517865209397262) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9961448981879698046982) (lf 3375457) (lf 127557308121120) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 105563317338136) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871693) (lf 138550143057966) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911015) (lf 936856482887630916) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517438318590189256710) (lf 1134996726899245086) (lf 1099005863434027044) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 9297969747952281223198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206549) (lf 900825483825446976) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576213) (lf 936823494652723208) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 221203) (lf 1135012667535679552) (lf 1044953874094030918) (lf 221203)) (node (lf 12685058221) (lf 1008906378532012072) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905638600) (lf 116561923440716) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3482023) (lf 7674674273965792755724) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666164741) (lf 3195205) (lf 140753058840598) (lf 22541666164741)) (node (lf 59926403915789) (lf 900803493189976088) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 9298113870836938735660) (lf 119310502125765) (lf 119310502125765)) (node (lf 843843) (lf 138004279771158) (lf 843843) (lf 843843))) (node (node (lf 1155209) (lf 3457393) (lf 1108016358136594464) (lf 1155209)) (node (lf 93091568025196665124454420) (lf 10201186328) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100949364644900102929465358) (lf 7896107282434980642868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1130537660177088582) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532423) (lf 819749694678155308) (lf 1153040263003439142) (lf 118208171532423)) (node (lf 3825639449) (lf 7527172388865490616350) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 105560633098304) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928259798) (lf 7969822176946659196936) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 122056462221454) (lf 112155421147203) (lf 9003074071839315427408) (lf 122056462221454)) (node (lf 12819292319) (lf 112155421147176) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 1135030259721961550) (lf 1827037) (lf 1827037)) (node (lf 3260687) (lf 6125057700878335901710) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155659) (lf 3162391) (lf 7969732108252646506510) (lf 155659)) (node (lf 53328528793625) (lf 963882476215304259) (lf 9003074076237361938520) (lf 53328528793625)) (node (lf 1441187619047702584) (lf 123151745400872) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827019) (lf 9298122900026426048596) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869319544422404) (lf 3211591) (lf 747687700647411744) (lf 79791760605869319544422404)) (node (lf 90673421238057828838834188) (lf 83570400231448) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906183) (lf 1008900882047959084) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990885) (lf 107760394469408) (lf 1990885) (lf 1990885))) (node (node (lf 1204243) (lf 3375481) (lf 7231871364596804927524) (lf 1204243)) (node (lf 99517816152213) (lf 116558433779736) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 7822338320538517733428) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722466349) (lf 1130533262801600592) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026205551489900690) (lf 918841537910636588) (lf 1153051258119880742) (lf 7896026205551489900690)) (node (lf 94298575369917379513745432) (lf 918821190637289502) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 119311441649815) (lf 954868681635692608) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 1153022668803866632) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 872488965) (lf 3227941) (lf 738671705165398036) (lf 872488965)) (node (lf 29140078370853) (lf 639043) (lf 1153056760375722092) (lf 29140078370853)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 1843421) (lf 16912449648) (lf 1843421) (lf 1843421))) (node (node (lf 11476787339) (lf 3408207) (lf 140748628738080) (lf 11476787339)) (node (lf 61026049777679) (lf 7822203197156533583896) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 9298023799943902789678) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693605) (lf 138004279885860) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840614172431630340) (lf 711652308504789016) (lf 7305793448880598712356) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 1134993975837786142) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 123157382692916) (lf 5704933395) (lf 5704933395)) (node (lf 110620845065368920025317422) (lf 1071986461069115419) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31338296188949) (lf 11677491246) (lf 1153040264211398712) (lf 31338296188949)) (node (lf 516139) (lf 116558836432926) (lf 516139) (lf 516139)) (node (lf 48934106603545) (lf 9298077857433082495048) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020088513050675216444) (lf 9003074032256896827400) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 738672804677025814) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 1135030259721961539) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 819749695416352812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038111) (lf 1130511268005314572) (lf 14967038111) (lf 14967038111))) (node (node (lf 1417357) (lf 3424599) (lf 1107993268392067104) (lf 1417357)) (node (lf 1433773) (lf 7084369463003828371480) (lf 1433773) (lf 1433773)) (node (lf 59928820162573) (lf 11677581358) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927751) (lf 1130512370469748792) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230218758660702340) (lf 774708756708950046) (lf 1044949473765752868) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 8264925058224903012382) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 1135007169977630774) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 666607513789169672) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007063) (lf 1135007169977540662) (lf 1044953873959813188) (lf 119309428007063)) (node (lf 1126004373065187498) (lf 11543085096) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 5973286937) (lf 13422690376) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 6125057699778824273932) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 8707601875600417259542) (lf 10134560903)) (node (lf 3154485291) (lf 7084261376612771282968) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 109962706092076) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345474257) (lf 1130512368053829652) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11745222795) (lf 3514795) (lf 127557845057568) (lf 11745222795)) (node (lf 29140480991253) (lf 918817892102406168) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117504253868195217548) (lf 7379562419573154644020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638249700) (lf 138004280148036) (lf 15638249700) (lf 15638249700))) (node (node (lf 118207768879251) (lf 107213926793256) (lf 1153051257985663012) (lf 118207768879251)) (node (lf 3825655861) (lf 8264961087021922041886) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 109964048269376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 7674584199774221926408) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14765490316) (lf 109956397858851) (lf 8781713137456840015942) (lf 14765490316)) (node (lf 2072765) (lf 1008911876090232872) (lf 2072765) (lf 2072765)) (node (lf 1008925627771322520) (lf 9298167931624653324364) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293449) (lf 1071984264059142156) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 9076536752677232869390) (lf 1204357)) (node (lf 1297089471455674392) (lf 1135019267223158860) (lf 1153055659521900632) (lf 1297089471455674392)) (node (lf 1441187618913452064) (lf 116555749425192) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 2056395) (lf 123159530176596) (lf 2056395) (lf 2056395))) (node (node (lf 13490004103) (lf 3342663) (lf 936838887815544864) (lf 13490004103)) (node (lf 15906218155) (lf 7527046284777389129752) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035269) (lf 138550008840236) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990887) (lf 138002668584992) (lf 1990887) (lf 1990887))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 1044926384021225508) (lf 82814444134824463330082835)) (node (lf 103916265447573) (lf 1008889886931681304) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418185) (lf 112162266251316) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639757) (lf 140754334384208) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1253401) (lf 1008900880973979692) (lf 1044942878038065208) (lf 1253401)) (node (lf 106115288703129) (lf 918821192918990878) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 963875880890449984) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852466233) (lf 7969885227341442498568) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 127553281196052) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 1008922871206674499) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 95669054717996) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 1130512367248523272) (lf 16980353229) (lf 16980353229))) (node (node (lf 1206988890263601156) (lf 3178833) (lf 972878680487821344) (lf 1206988890263601156)) (node (lf 11142328850567594852366) (lf 95667712540696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7181279307) (lf 900815590502498350) (lf 7181279307) (lf 7181279307)) (node (lf 15906709733) (lf 140754334023716) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235091) (lf 864774695835664408) (lf 8707745998485074772004) (lf 117108257235091)) (node (lf 65424767508519) (lf 7527046288075924013086) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 7527136373262611120182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040935598) (lf 1108015258960576620) (lf 16040935598) (lf 16040935598))) (node (node (lf 48932092846101) (lf 954870335466537012) (lf 140753059119160) (lf 48932092846101)) (node (lf 1007667) (lf 1008893185466564638) (lf 1007667) (lf 1007667)) (node (lf 5973401673) (lf 1008916274136858696) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131228) (lf 1153052355618258952) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3424565) (lf 972859988789952534) (lf 1105927)) (node (lf 819750800901554310) (lf 138546787516483) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 100067101294636) (lf 1630279) (lf 1630279)) (node (lf 53332287299617) (lf 1130533258238197772) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13758734477) (lf 3359067) (lf 127556636950560) (lf 13758734477)) (node (lf 1466419) (lf 7527136356769936703512) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 963865985285799982) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6912794663) (lf 1130533261190987832) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650343447) (lf 878307491057238046) (lf 9076734923155465437220) (lf 30238650343447)) (node (lf 105015642742935) (lf 6715425577628246376478) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 963870383332311094) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 6789077433839769534472) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007049) (lf 918839882200670272) (lf 140753059217476) (lf 119309428007049)) (node (lf 8389140541) (lf 864790088797028392) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509769) (lf 112157702864972) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 7674584201973245181964) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 7674674279463350894614) (lf 11208351879)) (node (lf 11745468587) (lf 7895918115857467949080) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 9298077842039919706156) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214564942032) (lf 1130534358286712852) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 783713206178758790) (lf 3309923) (lf 140751984590880) (lf 783713206178758790)) (node (lf 64325255864357) (lf 9298077831044803428376) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 8265006135112823734324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638233288) (lf 1130538759554515012) (lf 15638233288) (lf 15638233288))) (node (node (lf 100615582834823) (lf 138549404860456) (lf 1044936279760240678) (lf 100615582834823)) (node (lf 3825655849) (lf 864777995108745246) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 8265060184905422045248) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 1153011673687425032) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 34636696838159) (lf 954873077803057219) (lf 1044953874765119568) (lf 34636696838159)) (node (lf 4228309039) (lf 918844280247222312) (lf 4228309039) (lf 4228309039)) (node (lf 761883) (lf 138552156323916) (lf 761883) (lf 761883)) (node (lf 3244301) (lf 738668406630514702) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1071984264193359886) (lf 1204359)) (node (lf 319523) (lf 116553870327875) (lf 140753327947884) (lf 319523)) (node (lf 17248559293) (lf 14362001448) (lf 17248559293) (lf 17248559293)) (node (lf 6510321741) (lf 1008923971792142422) (lf 6510321741) (lf 6510321741))) (node (node (lf 900803497552822404) (lf 3539273) (lf 1107975676205760544) (lf 900803497552822404)) (node (lf 15906218149) (lf 8264916047727113371672) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 98967723868206) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925315) (lf 129750627352608) (lf 1925315) (lf 1925315))) (node (node (lf 12013723795) (lf 3375485) (lf 7305739405685070168100) (lf 12013723795)) (node (lf 103915996881045) (lf 138548666662936) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716465226540220488) (lf 12080234548) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1135037413930401964) (lf 1130537661385048152) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 48929945346069) (lf 1135001675037114412) (lf 9002902921859335503928) (lf 48929945346069)) (node (lf 101717040857240) (lf 963857187447881758) (lf 101717040857240) (lf 101717040857240)) (node (lf 8191327264458147414166) (lf 9298167925027583557696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206715971371064) (lf 8707800026287440527368) (lf 206715971371064) (lf 206715971371064)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 7674584206371291693076) (lf 4630683653)) (node (lf 1026919682161262724) (lf 1135023667417153620) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943860034904130) (lf 7527082324569524437036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510338135) (lf 1130533257969762312) (lf 6510338135) (lf 6510338135))) (node (node (lf 1155211) (lf 3375445) (lf 1107986671322202144) (lf 1155211)) (node (lf 16040452267) (lf 7527082313574408159256) (lf 16040452267) (lf 16040452267)) (node (lf 15772246155) (lf 7896125293534955274286) (lf 15772246155) (lf 15772246155)) (node (lf 16443613413) (lf 1130517866820010022) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268876933) (lf 918817891968114712) (lf 7674737337554715590692) (lf 10268876933)) (node (lf 93696104703966975552176150) (lf 8264916051025648255006) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 46734814781461) (lf 105565330604086) (lf 46734814781461) (lf 46734814781461)) (node (lf 202317723713644) (lf 1130538762373087342) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 48932092846089) (lf 1135014320561684532) (lf 1153052358839484472) (lf 48932092846089)) (node (lf 1548459) (lf 10604118046) (lf 1548459) (lf 1548459)) (node (lf 6510288981) (lf 8265096218100487585864) (lf 6510288981) (lf 6510288981)) (node (lf 9335178535360133824700) (lf 738667307118886924) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 140747554947094) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 16912769148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 8265006130714777223212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738600452128) (lf 137998239006734) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 43433863536651) (lf 3490139) (lf 1107994367903711264) (lf 43433863536651)) (node (lf 12282405043) (lf 8265006119719660945432) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 123156980039726) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 140754334187576) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830836371463) (lf 954849988058832926) (lf 9076770951952484466724) (lf 47830836371463)) (node (lf 9076653869361651925142) (lf 7896017198347805163550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 12214730806) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 747672307484590088) (lf 7852433461) (lf 7852433461))) (node (node (lf 972878684850667656) (lf 1008911876090257472) (lf 1153055658179723332) (lf 972878684850667656)) (node (lf 12953559221) (lf 1135006070465789992) (lf 12953559221) (lf 12953559221)) (node (lf 123709622493337) (lf 8265096220299510841420) (lf 123709622493337) (lf 123709622493337)) (node (lf 3350935) (lf 8781388846397831544844) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 9076770944255903072278) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 783709901133512728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 7896161321232462676012) (lf 48933166948361) (lf 48933166948361)) (node (lf 942181) (lf 882787998591647766) (lf 942181) (lf 942181))) (node (node (lf 1171593) (lf 3309935) (lf 17181769760) (lf 1171593)) (node (lf 93091568025198314593337380) (lf 1008889885857792024) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028331806735) (lf 7527172400960118521908) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 138004280164422) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532435) (lf 1597480) (lf 1044949473899970598) (lf 118208171532435)) (node (lf 4362543157) (lf 864777997390446622) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 954868679756595264) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 1153012773199069192) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014031999119) (lf 13422362691) (lf 1108013065641574480) (lf 105014031999119)) (node (lf 12953575599) (lf 109958679560232) (lf 12953575599) (lf 12953575599)) (node (lf 778267) (lf 117655261069390) (lf 778267) (lf 778267)) (node (lf 3162383) (lf 127552878542862) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597579) (lf 3244321) (lf 675621310113693716) (lf 1597579)) (node (lf 1368227) (lf 123151745400899) (lf 9076870070726705397868) (lf 1368227)) (node (lf 565315) (lf 138546787516456) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 138552827412566) (lf 8389369933) (lf 8389369933))) (node (node (lf 5033287691) (lf 3457357) (lf 936839987327189024) (lf 5033287691)) (node (lf 130303739076749) (lf 6641611576436974796824) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 7527136368864564609070) (lf 128107668906121) (lf 128107668906121)) (node (lf 8929278100447367282850) (lf 135248185573408) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46732801122323) (lf 3473789) (lf 8707691955289546227748) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 86866653413406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 116560312827956) (lf 15101206733) (lf 15101206733)) (node (lf 62129856929839) (lf 138004683096174) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 31337759301641) (lf 13087637548) (lf 9076734934150581715000) (lf 31337759301641)) (node (lf 499755) (lf 10603839518) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 138551351017536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 1062977064535949320) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 1044942875622146068) (lf 11074084997)) (node (lf 25841275035655) (lf 14362894422) (lf 25841275035655) (lf 25841275035655)) (node (lf 117111747322053) (lf 810742498443296812) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 140754333794312) (lf 6376054815) (lf 6376054815))) (node (node (lf 13758472331) (lf 3490133) (lf 972885277557686304) (lf 13758472331)) (node (lf 16040583343) (lf 8264952076524132401176) (lf 16040583343) (lf 16040583343)) (node (lf 59928551710789) (lf 954858784151945262) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547813) (lf 1130534359494672422) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136316053) (lf 963853888912908312) (lf 8781541981979301953572) (lf 117110136316053)) (node (lf 135802102669491) (lf 7084333437505344225310) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 7896125297933001785398) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 140754334695542) (lf 1990771) (lf 1990771))) (node (node (lf 101715094462613) (lf 954863182198366262) (lf 9002902928456405270596) (lf 101715094462613)) (node (lf 2056383) (lf 963864884028997672) (lf 2056383) (lf 2056383)) (node (lf 5973385241) (lf 8265105225299742343240) (lf 5973385241) (lf 5973385241)) (node (lf 141304157438144) (lf 936825693675978764) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617434119) (lf 3277113) (lf 7305649325995941199894) (lf 2617434119)) (node (lf 31338833158153) (lf 6346391613663047041048) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035937878814244998) (lf 7527172396562072010796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345490649) (lf 138004279705614) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9961593097067773902854) (lf 3408225) (lf 1062963868517138464) (lf 9961593097067773902854)) (node (lf 16308953267) (lf 900803493592891416) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323589) (lf 7084369478396991160372) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781959) (lf 1130517868833275972) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517546404981246148614) (lf 1134993975838007326) (lf 1108013062688784420) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 98966650126366) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 7822320312737077985344) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 972852292208558088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12684796045) (lf 12885450816) (lf 1153040265150922822) (lf 12684796045)) (node (lf 1548469) (lf 100063074762792) (lf 1548469) (lf 1548469)) (node (lf 8265118743802991411352) (lf 963882477960216652) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3547567) (lf 1044936278015410188) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 9076861016248450646038) (lf 40134926082057)) (node (lf 11068316684945203691532) (lf 918817891967893528) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 116559775957036) (lf 128106595147973) (lf 128106595147973)) (node (lf 843811) (lf 140754333909014) (lf 843811) (lf 843811))) (node (node (lf 14026907785) (lf 3482023) (lf 140753461166112) (lf 14026907785)) (node (lf 93091568025198314593222676) (lf 7896161310237346398232) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 8265042163909842763828) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 1130538759688732742) (lf 15772246187) (lf 15772246187))) (node (node (lf 118209782210711) (lf 864785697394393132) (lf 1108013062823002150) (lf 118209782210711)) (node (lf 35737953443865) (lf 900806792127774750) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804250415315) (lf 1135012667535769664) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805928259766) (lf 1044936277746974728) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 122058542669974) (lf 112163272900684) (lf 9076861048134287851600) (lf 122058542669974)) (node (lf 12819226783) (lf 954875276826345512) (lf 12819226783) (lf 12819226783)) (node (lf 1810643) (lf 15033172046) (lf 1810643) (lf 1810643)) (node (lf 3326223) (lf 6789140487533087719438) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p33685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223c41a934108aa091427c856f0546452c8a786d927671e1c9d8c6950e654ebe1a5914ea75b02249d5c1b3211d4ea638986950ed1167620f86a90a7210f22cdc59b0c0a1672954c07725514e9e35e8555263548fe213923ea74b066484753a38056009c7e753a1884211540ae938b11154e7e365857508a94e76043939b91b61f9a9ccc1c5272f019c04b435b8dbe01ac230435986b20eec1ad539590624e4e48187faa723161c230538f801606129c6c21704ba0914998808688b710a422d538b91ea2022192c07108bd0c8619283b506414e2631093878c8619aa943c077250d4e1609d862d0ac94e0e2c2845aa703123c9bfc6b30dc942be1e783cb079a3102816c18b205206b4857418b835606dc81641878316005c0c3537d843a0114118537b87da18ec978537986f20d8c1b98ac6a6ef0e141c08ab28ee318843b6c5d50cd51c6e3b886870ed91c5e38d86850e2d4dd631184eea6e7247c41fc8ff107d4dc63aa87571b114dbe3de8670a6db099c157536b8d8208e22a7c54f0c210d1631287bc867f0d1419f83c684af0ff41ff8256a6d30fec1a95367822206129b2c68326c71a14395422d842a00c413e822ca6c304440a3535f8f361efa3c2c7470edd1e063c0868f0f09496e92d8610a6b304cc9ac46738dc2095a338c6730bfa19c2434c3b110f221a242cc90d10b14d763bc8acca6b7109c35e844d0c5a157c0f253598c5a07929abc6830e554d56322866a84e308841388022a6a74c8c044532780ae4c9a9a8c0a509714d3e3688728a69b0cbc123534b85461cb29a4c0190d3d4d1e3679340a68b0af49a1c6dd0e594d062108452a67f0afc395533d8db61ca299dc42100c6115299cc2c10e5d4cde16b83c6a66b087c36e869ea667091c998c7310fc1160608c85810a5d4cbe0428825904a4cb648a87e2a6574c649908084a6534c1c45753278842114c992c08526472214990c9130fc14c7e2a0931d923a22ee48688baa4771e6491d531b884e1254020844a8e9b1a7c3ce874d0c214c662108217105a2214123877908a94c5e24986e4a62b1b4437353138baa1f12988c3eb080d4c3e46f8654921724743c987db8fb6242a986c3cf0f494c2e30c87a2a613107c21d530792262212982c21504591e963cc87a4a04706940cc81b120451e8e3cc87a2a6071b4437247498f3a1d22182c305078d4c0614783c68e931d2430852ff8ece1eca97ec4ad0c2e1332921c3fd24854bc69788654a5f718a421f84e6a5f3076c1f8814f03e14bde0ed83f301b607ca967c3eb259d1d763b1875d0d3d4bd61ea870b0f514bce32b92f18816135647288e710e9133e26785ed09a94bbe30a85b50ca14bb630f870324754bae2bd92e9a4fa2052973c21d007e1afc1898236a5cb012c22347cd80121f343e546fb8df612e2231c07508c5202e486880a88c710a42c986df08c54b8e3598444a5c31ad437452df843e4b7a95ac42925694b7e1a38254a5bb15642f052db890a1bb296cc21f0dae094a96bc6b10dcd0b7e16f83c6a5ab18a427552d385ae0d52968c04b028d4b3e1e7840aa3ef46648f7878d23ed4b36088818890bf23d442f445d88521172965c427043a013401152c98a521842963c47f256d4b1648a8802a587398430852c18d82013422452bf91b6220295ec91510494aee3a3878288bb161c241845ca573121495bc6d525594ad62c3848308c14ace08983c69057012418c81468faf1f5c41552b18156008a93fc2b905660f1a408d27f10214abe214845ca55b10a422f52a988524aa294fd29f1021205e3ee8816a5574a2c48b52a98dc6117a953c6e104a94a9628d866aa547189c91752a187c61032452c8a5253f249446e529d828604cc011413d825e04f4011529b8d2a1daa206c62d08194a663148562a52f10a42315295a506195a949c4290dc6118a948c21f0dc6095a947c6230a36139a946c87f0fdf240c3f7528b924a2292402c8f5100923c648188f090a7188c27347df8fbe214a3dac79b0f694a2648a887ca50f1b8c12a528591e2240c43f48c391ba22a649288c28fbb1f74454483b923620ea941d23911bd4a06461927f924a245a465c8e7119549f63ed88c690b7232c473885aa4f718c493cc3d903cd49de44088db105148c63189230a4eb18cc1f381e6a4e71d541e987a6a4e31bd4389526f8da61b92377d0b10f1e439a376c6ed0d061bba936c227211149ae34786950e5149a634186850e51246636c877e8fb3246438287d911f61cf2933c6d10dd923f63ee88fc87830d741e082c4a4cb088411183c6a4c70ddc681526187d2491a92fd24d081149769268406a4b704640ff484d9236213292cc42b085a184292bc5a50a4a151292ac5250af5494e3828284a4a30b5c137c26f07ba0f1a927c79906ee1d5420387a5249b48e4437524b87be04e40f2524983ce078c1ef8146a48f0b4419a5245827e0762921c16b03fd490635886e4a47f1af422548eb90461cc6489882c8e5f1cbc346873090ef1f7c43b48498fbe21223e4c7c911d61a02422c8ff1089210e4928842a47b0444011523b8e721ea447d92399236246291bc86d246b2494408481991ce2062919c5ed09f948c6067922f87c6079a207c50b0c72195a206c13b03c90e76207839d081948b60ed863b07da07c232dc7230e75196632d85e90cb148ae1b583e90819) (ReplayFast.packedGroup 6 0x15c8a484532232246488582110d1e1a0c36886d322961bcc9f5818f00fa4f7c9a89401a75645129efc18f27fd4d468a486d122961b3c10b8421064e4d44443888d122a236c43e883504920a9c8029403225210ec26480f31f9d4d4636886d30d1a1a4434786cf084211542b694032252452c9a3914f273e418419391510dda1bcc3678217084210649a8888110fa236c48a88f3106a50041248fcf05461c8c26482cd04f21c329a8cea527be10ec2ea865f0cca12ec26485810c224d447e7540389261bb29f5d14f0d9e085c02b842125be45149e68887110a245448988ed0fc21a040418741005a00a48a69129206e157c18a876ea5bf453c367821700ae10849ed80830fc61fa448a886b11da223ca014211842245149d5805727d6246488586cf280a4b7c3bf5405a7560c9c02b933f20c20d2c9f5d14f279a221448987e1010600b489486b30dcd4cfe02b84210ae21154442888b122623d43f0880927d508468a48211031e4cfc9ffd3bb07314cfe8a48211031e4f6c48c910b0d9e085c02b8421064e4ffc8a786e70d121a2c34286b30d6244a48a68741267e220446d88ef106a1a0412486f328094cfe8a7914d0e820c9c88586cf042e10848a4843b087a132429f8fcf206e4cfc34088ed122a20bca008249280b4d2c8a5533fa2923a94379914b22a2010c99f841907360b5c187835d078e04440518022a8071a043ba8454a8031b3c10b882f04920a9c0799004a7ff0d2c935d3a520c108469ed891922161b3c02b842101061f8c3f487e70fc21f9448a886b11b6244c48188ed10fa1f2c4478835100e207c9a384550ada49ac96f8783229e4e7c83081c70732061c9ef840303d61924108908ea5bf1a1c373526b842e0c9c12482a324d641841a5914f0dce1a14358872d229a452c3a086f30d0149ae2b6926b0212055481b81cd27be1924107908e9233015c210821f0dae4b7c12a9061064e0d248a7939f0aea2214445891311ea1f844048919228a06849f5c083000a057a48cc05727b64e940414453a26e015c210825d2216087c36b825327964fac15d82a3229640143638453110a222448989030fc21fec0708003275a020a39fd14712321cfc9fec6d5269b1abc37346cd842e0154045c6cd2699022637a871480030224000808aa7f70d2412a53f9883e00b421e52cd837e4b329e7c6d10e591cfe8a3873f12314c6621393ce8e7f44dc35793f322161cfc9ed93d3105b1b4c373473f8d9e085c02b882d048a0a8c2108085264e1f8c3f487e1122a21ac48988ed111e4c648a786d327aa1a5439f86810e4a1cb48a5482d80ae108441b882d10d6244c44787e108aa022404285b327b645129f9c6af27b94f9e3c1835120c124668a3914912324fb48a293e7221601549f9911927f61f8c48a887d27f24adc23f9129083e00b421e843b0b3a14ec3c285310992453481b914f1f9e0c54199804320c206fc9b04785883e1e129fdc6d508523a940448085034206b4012802d2746418481b912908fe1acc225844908c214a42ad84db0b2218429fcc055042e1f8c3f3891511b621f441a82470cfa1b348a792b708fe44a43c2c02d087a167429d8785229a0c5481b53f3a7da451402a81b701121f8c48a887d0fce236c41a80550f1a453c9f98327065a4fe42c99060a7e7085c12382430d920a8c397914aa7cf4fb48a286d5043e4fcc88c82550692453c3c493e684eb09d41e353f98daa10a4230878308fe1d1c89493f522994fde23f845ea65b4cb443e53f5805a16723c2c02d087a1674298914d0d621e129f9d3ed228a4fc63c793e6a7db1b54214848708bd4d4e0f6908e9233451c89b9353228e015c9ed80850fce236c41a8919064e4f1c88586d727da1b1c8a593efa4d21b9a9f6c057228e4f6c04287e711b620d448c8327278e442c9f69326a7bf17842f2853109264f7a9f6d1470dae087c12993eba7960aec8a584f920094fa63a3877ca79f012c9e753e7a29a4f9635893dd8dae1b9a9e3c2170d9e091a48cc05727b602143f4886b111e10849ee9061273e453c48c910b0d9e4f1a9eec7e112264f729f1c6d725bd4f769ee914f0d964c64885821f0dae09529f0c5310aae4f7e21e9128a4d7056c00481eb01320354077900492331b5c48c93df0d8e49ac8a553df88424f1e9e38454a7bb16243c053db804a00b401490372252155c21386b3279f124c2255333842e067c196933301114eb60d8908ea6a744dc02b9149228a4f6488c93532216087c36b92df04aa41841a481a1229e022499193cca6a7451489b805708421b3c9e9935327b2446402b834b275a1b4c9e753d98f1a1e3c8a7914d27af1b4c96b491988421e0c48c856d22961b1c22a53d58842085c367824708aa0c9c2b68782a6a741842b881a126a611529e7c6cf042e10843f187e90fce245443588db11da223c41a8455048a15b415193cea7a744dc8a28057229e4f3444289130fc24eb29e8c88d277209129e7c7830d2a1cfc39686810de6452a9e6c4210d9615bc22a53cb857a4b629e4c327229e4f1e2b68780a78b0c9c1cc53c38016006c35e855508950a3614c828d078d4f06153914aa77f21ac44753bd8016005c2ac8315028d4eee20c9150a773236c41a53b7831e073c0e49145206e15c408493a0a76b085c36784710842401484781b301121fa43f3886b11b6)) (q (ReplayFast.packedGroup 6 0x4f6c09186e70d661ac4147912881ab3d9c3f3804f00e601bc88c807320c24b7c8a2806f200a1f9c36b9137009e00642b881a11d4a0b6c06a8003206e0a6c1cb839904a20c0c18783f705460f1c161914b271b13e49d5815c85370c9c1a4829b229d4b7e0399061274a1f9c9ed806f200a01cc83086d7226e013c00c82db88423a9404187e910d6223c9cf815d229e452c1a48397073209441eb83f705860f1c18182db206e1e0c2b680d4a233401483086d71ece44dc88c877a81ab00a408480d5010544660c793db039a40dc084808301aa15b42ba914f06921e023f3d2df0fcd201e24f86ec8fcf446489b804f1ece201c8a281b7271a442c12e93ad20c201b489b86cf228a3d9c210804f00021fa43f3886b11b6223c41a8455278e15b419393b4a75b15c49d7538da26e3d9c403914527e24462403d119009e201c039806d221640149ed93ad0d9e0974210938d010e0a8c15387e90fce452c43588db0da2223c41a845501164f1c2b6914f064e4eca403d3db2232013c83093bb100e442a9ddc19f2775201e88c9061033e4f6c027806f200a423c0f680830fca240c40f820d041e100c32487c322a11f2e35780888cff4c049f0415d8d8e13e49a040d58fc2244c40387e910d6223c3f189150f96108422a815d08a219fc06a8008a75f108412e93aea777097404393312729246635986b1225224648a653af8d9e4f4c9cac32d278d042e3a3877e80fb01f47b3914702164a1e21486d50916117a7e7c21f250d21469ca80e08ad706f404b45678ab2179a17dc5670bfe15aa085d13700fa3d9c8a392df0216214483093e322161bb424f8497228a44a43678063031e1084049908f035240dc08882fb08aa221c48a887d01fa3f3c019859d229a0c541cd8147157b18b493c485190a2127c8a2819d211d21460c78097007a40dc0c8908e85f715b42b793af0311042e8a3807d1ece44dc96f86ed092e44a424f914501fa3f3c019810b27c6442c36780f72776452c36886e70d0a1ac48a6859d26964f22131c6b12629042e8a3807d1ece44dc96f86ed092e44a407e8fcf0066024c04a849f228a108483080610ae2042c3678455110e222c48a88f510fa200c404859d229a098c81b8315072e0e6c193815f020e051c2ae927884c700cc084853b0245042e89b914520c215c4030914700fa0d7c210910b043e1b5c12a83270692453c2cd939f1506222c131878911ea20e48a6880911fe057c428810b02120bec81b831515794efe3678217064e0d2c124914f106e4efc9e653c98d9e085c802805d0842220443d88db122620d4442824908aa4f349e453a18f02453a3fdc05d084215c40f684552742222400389030ff60372225c42708954f4e21d8454a777018c07e80f71f9e401404d84f9054e4ee69a093ab81c24e8e9c98888a5bf4b7c88c53918c5a078a96fc6ed093e4b7a9a8c6d7092e4dfa995c913100d0ad6213804705694c062ab8559260244a28a4c3150ab21dba482c30f06060f1a045c21701151e16379870c8ef71b9c37686b3094519e624386ec8cef1b5421484872721162e15d92d888774ee444642b589c6112214ec58b0c210a3e29f914c80fb451c03e86a108761e148a786792656442c12e911900aa1a8433a807b226e19dc9a6868f0d221bb414e825d223219dc37686a1092644a4354914d0ef64542053c2b5051e029c13b477b88324c4a33bd14f00aa19dc33a91490d461a948a69129280645149e6856f111a221446d8913120a1f843bd914f00aa0c9c19993df20c2020c0149037062a06fc1cb47858cf24cac885825d22321a8433a86d30f0a1bac8a486a30d4a45348948747092611fc8a29137280a1dfa995c6a127b94c06354914ca4d7015c9e6473f8e960f1a33cc67927fa19d489b80570e7e49aa96fd3d9228949ae35086e68cf345243529129084e19e436a93f68cf319d489b80570cf21cfe36b86d32216453c9e993db265519e602b91490d4a44a4351914d0d424c5c8a2873f0fd221ac44793cd229e1d1c33c473fa756000233cc6790cea1fa43f3886b11b6223c41a845527aa15b42b893e7221501f68a3807d0e7d24660d0805312310a6e0d086cb267d01f603e86af053610ee36a86e6853701f43c2914f0d5e01ec89b80570d964d34348868d0dae1b44885825d22321bb414d829da28a128c9e6888d110a236c48988350fc20a749dd83930732063c041802500524e8c81b84e3027e113214ed145042e0c9c12482a327760b3414e93a3280d0a6e12e9119229e0a6c21d833320c2071c9ff443ba7be4b7a14dc6ed092644a49ed8217229e1b2c02b84210d5e3a9419392df24d60a8c1fd8249105e20dc48a886b10fa223c21d939f0976418438a833d05364c02935d26b22a123b648a88ed0d0149ae0c78ea508320b341cd829b051e0b5c1e3834324d54b7e9ed82172296453c365805725be020c3f487e710d6236c4478835268e1c9412453138f5a4c4c3b447858d5e20b2229c21f04a901f603e86d508a645143c2914f0dce1ac43c4914c8f0b4fb4894802d228a4d44885805504ba44643c2887d122a1f8ca03d3ab01054d4636a821f26a209529f6c6d527d711fc9bf5351a28a0d241a8911920c206dc02993dd0d661ac4894914d123300b447bc59d0e4f4cb40414453a7da01f2108c88d0e4e236c47b407da26e) (ReplayFast.packedGroup 6 0x49845fa467f8032246c8a586b3089212ec48d914b0d6603f4981867f0dae1ba233fc67f2212400c81a8fcd227e016c04d802f054e13dc989467fa29a11b48059007221a40e47e89155013600bc33f531381c202c43f687f8a5ff02dc01152fd82224d9c0c483fd25eb191410052ed8c4e0f7c0f3527389ea4022930c62703c5402e27a84f32015246e48d9152a4a70af436e8252a297452c89c84672255452e239846d224d21461538851049143ce32485e4924b2014004491b88da44ea230c6e308c1245636a84609227034c3e64119a4b20462486c6b72625240e104937a91ff1e64976455b8db2156a440c6c7110123d603193ac91df0f5492946ef8dde43ca473c42722952396210939e91b7018c9ca418b8362062a46cc79925e9235e3cd92fe91ab140c97e41f383b607ca3d5c7990f5508ae10a822a845f08541174437883e10da21cc41f0871234e1b0926083eb076c0fa41f183b607c2124c2170491090e10b824288ab108422a4245842e091243cc79924e51e9e3cc87a688a3108422844578842115a3d4c7990f51043e43c810e90bb21e442e481b90f2206a407c879101d218e4738862917f239c47248ab91ce22fa450c8e7115521ae47388a0901b239c40647d590d61f523ffc86b0ffd1fd643587f48fd321ac3f447d391b61f4a446c8db11191fce46d87f2913f23fc44f489591fe225241cc8ff1071224e4868892909f24344274801923620023e8c91b0fa1226e48d889a90cb24944324855924a2152410c8f5104122ce48188b2903f240c40f47ed922a1fb23e3c9130f8d1a0647786808bf723642fd48d191a617ea467c8d50bf5219646785fa90c7235c2fd480191a217ea1d8c86507611f4643183b0821f200408740098fa200223e7c7cf00111f1e3e380088fa71f4c00447d58faa00229a3c7ad0d6e4ea299fc6950e254cce3678063264313d49a053198db6116a0aec05d02b94c062e49388a5ef018c9e3526b88e249aa192c42906494b9610e936a845b1a9c1164581885a1602971c063268d1bee21586faa5bf190497b52c1884e4b9222ec07508b94ad621392e2a54f01d495a52918dae4b8213bc22104ed094e10f825284a3087c12844b9885612e2916c209245908e610e8238846f087411b4233843a08ca11ac21d0469093e10f824e888f109c223444d884e11323d9c79b0f651ec63cd87b08f5f1e6c3d7446188521182170c22305c114be216852e8463087411847b78f361eda224c42708911116213844486a301cc1a845938dbe164a928c07327c5029e11080a68b1701bc2c5515180ee4a428a7c4272581453602e80631ff9452e2708448a28f008c3488252a28b058c011513781ca008a894c48925594466035929690cf17ec1d8886711ad442e36d92ac86b71224214858506b50ad635c82b4a11f0fec928486791ce219a830c2e3028d1fde03487f6906f21ac41b503786760f1a802c6d90ef93d9e020849527310d4610f8351254d095e10f825703f53a96151818703d6038a12ac21f04aa094c19d927e910b221448987e101051fde10f87f692331b7c9c148b991be218648d88b88e93108443041198e92184408c852e8ab74ec43be454f8ab6153a21ec41f0879091e10b8246814f1be405348c787c20f1a445c3470731220610b815d054e4f42339c073043e0d44339487d805206b404348618ae21152404c557039a178a401c5fb118e243446947fb814a18423fbc6e127f51f9e99087f68b1f4cb4043429b83920a6a14ec58f053900668a3830f003119de03a86768b2710a403a859308c11dee314856488bf1b54214806b08bd1bc60f581848cff02c415387eb01c2154e48987f6861f119437642db83960a6e01e8096837f1acc0df428d88ca1b92003c00702b506fe2ab931880fb249443083b08033451c03e801900d63d9c03a90610daa19e48a289190dcd035612e9332803301f40279147226e10843f3801900ce01a403290612216401436780d5100e45142b88455111623d4404908f03da06740b0832727fd048e0ce87fa81ab4d4c9db4019a28e01f47b3829b2802451c03e87e71ece03548859137037e048c14d806d009e00640058017002a423c0d29037277a453414693fe856f1a34373428d9ece4f6c367821708423a94193834306960cf48a78741056e0e2420a8147078e154c980867f03ce220414688db11de20d434082490de20a8c13b42b7a00a1b3c10b8ea507360c3c1e382db049220dc435888f02ba452c36882b70dfa1cb216dcea505460b34161c28d02090a6e091806d200a06fc06a910b1ece1f9c02782c30536221448987e1228a3d9c89b8083005a44a4359915108320e6498a93c1277d0a6e8a29137279a0a6a161d13727b6020c3f4886b111e05748a5828f8da24fba091cf6720c24e9406a90612216048c89b86cf228a0b0c7b341239ece4f6c06a807920c206fc89b910b0d9e1084027800b002e020c3f187e9122a21ac43e8803111e4e7c22a914f0ada048c81b867f0bc2189c0799248837f063c89b8f670fce013c14781c702e205bc0df9145206e00a404187e910d6223c9e693a0851f44dc06a910b1ece1f9c0279061051e3d9c89b86cf228a063c161d33f06660a6e8a786d30ef50a3e0c793db0106073481b9061031e10843f187e9122a21ac401888f273e453c091c6d30212))) (q (q (ReplayFast.packedGroup 6 0x454c244913a838b07148a94321a0b2411c231910f003200242d0842f094201ac07e832108ca016c3ff44638012168482c9047085e1284035801908c60c84887805b042e03f437844638012168482c9047085e12840e18462a0b3006427a906b20b643cc84390590ae2067457a50f38012017400c84f508ca4ccc444939301fa40869d49020a0d7416c82ed10f0032017427a84210012119410b93331112223c9c987d4a0b702540045047a25a0024240913a8a2b4b8c9948514a07714ec21c5033a5fa2bda7dac037013636be26280b09b5b3f3401990350a7602c494684388fab019c07e8fd30136037c0f5818526ce041c81d802f0fa92b7e2d08019211a417c0f68fb494d70edc0f348b5867a06223ffcfd32752424c04d84c50c9e037c3ff85148de31bc47e947f58a2a02c43fa88b48de31314019809b083e1bc43fcc7eb01611bc62a987c701be041c378446388c649ca33fc62309c90c8627b92970db6456a004cadf0032002419087f900d219fc7f68461200640249e5900b14d52b7e3fc80690642002433f8adf012e010401d8461003236bc9e5913f14d52b7e3fc806908c20c84004867f0032419456f913a9a7304d408d4adf89ea29ae5358ade954b1aa421e47f98dda1fe2535cdad02a6054469c89e916fd1fe680493b500324e0c887801900120c849da87f901fa29ac56f8059266622249c98aa52043037c04d8fd2954b0c840a88dac94d701648468fcd03da026c56f80df032206742a99035227222bc01e913d21e614523fcc67f20c90c863fc86ed064201a4230800900324d4c02080968ffb0ecc1ae445780821acc22443218dda4ed400c867f00120c8422b911d20ca424c9c187fc9013181c33747fd8ffa03f47e947fd83da01649a9809b01be1ff441085e51012192481d8191041d115e9a98041012e005c887906500b20cb407e913b2752424c7e984f50336026c06f87fd2716056c084903b0aae177c31392488643002400c832108ae402480393b308da400a190c3210082246e034809688af002400c867f276a246c19086b308ad1ffe3ff88b488af00648ae914d03da016448d930301fa44fc9d8809b01be4e4c44488311f6a11b488691550d9e0a9c22b824902a629ac55283ff03f53ed689c93bb033a2bdc9e08a6a94cb07b4532400981fa00226d1c3d903c932661fc81fa93d30ff40fd49e785b2046a48accc102b2326212bc0690dae095a004c0090ff31bb480441558c62078a004c67f001224540e58019031e368c9da8daf02aa3f347db84f503da27a44f68b7f0122023482d4155803219fc00489150396063c6d193b50ff2107c6d78059013600cc262815509ea40d408480b10fd61fbc3e3887f0cf719ec9844155883e01646d689e713d227b4048808d20b62dfc0f68155211a1f1c3ea887b111e4e7a3fccdaf00b23f2c819908b224e026c084802f03da108427a80df0ff2279c3e64dbfa746037a6d7cfb520be417404d8033098a13d402e80b10fd61fbc983887f273d368e6d1900927664e526d1d3b51b4601646d7846709ea3f2c819908b013600bc0f680df0ff21ff43f68821016214341074daf80b2449c7e6908d0066131404d81ed01621fac3f885531042037c283820e9b47417c233905c922b002433f8daf1fda401c48a90030ae2402400c832120023ec42628da3200e3fbc810864f0d5e4dd46df491580d624548044dafa2964ecc00c8009064219fc6d7913920c6424427a81ed1b5a2dfc2ba81fb22ae0ff43c04daf8032452c9d98009064219fc823906b211a4eec0f68daf24ce44fa6d7cdaf27822dfa823c0191f6a411c82f905d0c9e13d42628daf1b424ef631184e7274b181c335536b80d2494a958c2a304f2100c166514b803219fc0048321276a4ef2835c4f50ae236b2813c8b310fd0c868a5806b122a4dac8a94009808200240e5939103c618c422340098642002480486b32043401c33f8fed2766400c2b880192606402c6d643218dda002402084270cfe00649da93bf0396073c9d38321278e13d44f48cf9011a408482d8b7f274a07b4813505b83fa18149585021a042416c178906aa04f409c1789094a78f0c847e69117206a450489e82f103c618c467b53c18c8a07f29dfc67f00324ed400493bda27613d46d691530ae241929ddd1390c9e423289fc4f709ea44fa9dbc55f247d4ed603592aea4e749cc88e53b380d624529d8cfcd08da3f42958c1fb03fa0eec1de860702364ac2004c6ed00114576831846d20bd002633f801922ba01ac03490090012424a8aed0090cfe0064957891b2126072c0e793a7223a0c84004906503da4ebc89d915d207613d41788b54a75f07ec15c83fd049d4eb625a80aa8013246c0e7911d0396063c89d842100ba41947e9910f20760cb408481ed013600bc10b815b271600221e0c3fb07814ea683281ed21254e9682d81ed21114e862629308a73f4c2433a9340a72b400c2339000a70713d489d467fa706019c33f800f031206141fe803b007a08042fe81e2a7132fd45f7851117ed4e0e048867ea6f73f1c26291069f9344542628fc8a6a74d4c89d536b88e644b2570c5ab0b8a2b829a9c46722594c4e2628438a27b12ec26284c7224e44f435c8448a4e71e348af514da12211b4846467f80ce4abc9cc8097037a19fc37692af003244ec9398db4a073) (ReplayFast.packedGroup 6 0x47fa459c53b08792146356930524ee10f2410c6d70d6a1fd62298253046e423c11a44578d8208da06fc10323fe20849048457230a4dac90f80f7203613dc3fa806901be411407e90f91fd221448e984671f6a48548f487eb25b219dc2a982a301c641fa428c457230a4d4490a48218fea11946df47f588ae46149b5921f00d203dc80d87f523d201740ae84f911124e4c07e8fe9013636b23facfb1020647fc22b91850dc601a487c87f50c9e44a490447f581be411407b901b23fe115c8c2936b243e13dc017809b015a1fd425d84c523a601042409391088d115e06f904501ee406c6d788512412040c07e91ff21f23fa40d4864f005e3f1c8f48fc9116641fc22b81ed0fe220841074fc981ee406c6d7810323fe43e407e8fe910a2482406f90450352193c0178fc723d222cc22b87f11042084c81c8fc903860e048d84fc9a4c22b8a22bc0df208a03f47f4802f01ee406c04d810323fe3ed405891d30976115c90a4fc78136016c99984f5110e22243f69393103e02bc07092b104253ede14a8234915f10649134851915e21427d8c0fd1fd13a9601f82309b7f11b490a845f23d136be23288518dda485228ac4f70d92214206fc03d0a2a48240e580df23d201ac244809681bf1454904803d01ee406c02e810301fa47fc87c8fe909ea36bc6df918526d6037c0ae921e9b7f1454904810323fe36bc07b901b09ea03f47f490f900ba00f406f93329b5f119c90a8a19837e474a06fc09b11124e4c06f81ed20fe4e64457c49f2429145607b901b007a22bc83f81bd143247a402e8067020603f48ff90f91fd2193c23684f501364e5c28a918526d6487c0ae8889272636b607082a325b2485228ac4f508da145426291d3092e485250cc067012e22ce2459214915f43e4457810323fd22be90a80f7203607b407e8fe9013622bc8f488b180d64a1a457c05908da13d42b88dbf08a1222e09c83df0fff18c40f24749807210f4117853120c113be3f187e1257a1cc41179305048a091c1e882e704ce0fbc3e88857066913a6274860109dd118e01b903a8423044489b936682b704240ca815a838b01843a4419d8422071400c8daf2006416c3ff8fed08c6401c2b8936b20162bd40ce8fee88c7002410884628fff08440e280090ffe0d44807900924a21e347ff429185221be405145178066131428b482d8caa200446f45178a2e22c44579289260e4e7a3ead39301c119ee08892d08a330b5c18d42578dc2094a108c1c5001208443fb8257212e424c24f90910f1219ea12bc1c504221fdc4168069001211943ea849f0dae4944129825705464f2c00c84f50a32455c45990628fab08443ea81cf001207143fb8019105a01a4232915f00ba13d4365934111124e4c44593af11664192445c3471d4a093a3eac1c504221fdc00c882d09ea01a43ea915722b210644459063275e22ce0f68575172d222e0e1888a8fab071410887f722be20b402e801909ea10840048465279a15bc444888f14324e4c04a80fd0faa4082108c1c5001208448449093093e42443c7867ba7ca4252108c82d038a0024232867b093e084228cd34d0a31084603486d704a60a8c00c9253269a08441a88dad0a3313d43278fb111124e4c45980e30a3241a439a90669f6301740ae84510ae241a2108c6d7269a01a492982530546017427a8fb12236448c890911f279a1b2c39a86f304213ec67d891570f1e4f948b54fb18f1a36b233dc009038a01a44168fb1092a006402e84f508421194929912d22b605744438889111e4a249c9867a9f631194929915324e61b841a882530546456c83286c7024536b603486d704a60a8c02e84f51b5a0574444939301c2026c07e8fd08cf7119404a80fd20423f4c3ea8033098a19ea6d6d25322a92b7e2af844c8147028c13b40e380b2038a416c009105a2b7c89d849f22712b7e244848b22a520b600c8009038a1684034925320b636b4846913b227e125c56f9251105a06d488b44bd897a21926d7c1c51b5b01a49494af78b8a16ac584482d80324eec8199127227200649dd90350a762bdc57986210ee218142b143218da24d32071c1ed01c507160e2800906421ffe8038463893e4022190c1c51ffa002400c832120063fbc327846501fa3ec480484972002131428a900b262a1a1c358900d0f12401480743218012122c80441c5803200240e2848b0642442427a8497220e127c8868465210e193c07e937b1f8e026c01987f4864300240e28497093e119400c83212666221c3f68463225603f47e8809b006636ba231d05b0012119400c83212666221c94481c5092e03f4231864f0b6e422c7db80332625118e999888f106e22249c986cf09ea016c28a84bb08c61ffc26284c31faa1abc98a86e71fae1a34153871504920b2c9e247ff80b63f2c04d84c701c244bc15386af262a44c2231c7ff1f92131426184628fff44543c7878d22664f5c89a44639faa1e34357882d1fb10c8602d8009038a125c245849f08ca00648469139224e4eec190911720b6023c07e8fcd013600cc2628dad08c6417c56f81ed227e1b4498a86a10d0a4c24396887b0546154c06e44638032449c7e684c526ce4bf49668343040217f430384e71bd10c863c7878d22824f5c8a141c5838a0c84879910e86430c8423180088de3409c28b41c5864200240e2905d08c7)) (q (ReplayFast.packedGroup 6 0x47a23fac6c1009a1fd282dcaf90a062c3a2bbc8c50aed416602384468b23164494b50478d820134226503ba62a000a81cd363000540d600182bd201f1cbc001500b8d2a1a143b75001804e02127e5c04906323f2a7ffc313046d160e026844a8afb160c2be86108007000c90a4ffd836e00027ecc557258136b6359848f11cd2f6e02688209433012c9db48e7808e239a467c4d1113e233a457d2c723a5222606f8fa908f211d450c92088fcf1acc80544c18d6a0c96188823682470bbc09142998d5a4c220afc6d50649027636480270139048e355822e80071bb414c91650fce119406f8fa900063fa4013815f0246487c04287e32512154c26091d28aa71ab49d0429981be3ea40018fe90246487c18785370d861b548f482990aa647fa3f3d1ff061e12148f48553a43e1b1c06f8fa900063fa40138123264e13e47ff45378d6a1b9a260c47f23d20c36363829885cf123c3744299804e36b212ac2d706ad08ae44187e90109057e06f8fa900aa01448c2858b2035000e080800281c31b241224007836643e2001d1ff0246487c06f8fa9000e46c411591850dae162c80d805109ee057c12a9209036e00043f187e125124c1c2a9815d23d201dc96c82a301c2000c96b92230b3a4fac8e9425581be3ea42c5901b00a21b5c091921f04aa474c01680850fc24c1c0ae867923d10956359931682bf037c0af8fa8845746c4091921f01be3ea402a86c901e6406c27b82a7048a20c441a939327360384001809f010211d423c81ab23a648240df904483df0d641968bda82bf11bc80791e8800f22bc8ff830f243e037c7d48f31000e0a5414c91650056057c8c286d70b164944071901b20fe3f648f4415f81be3ea48ff830f000e0a548b2802b04f2048c90f80550d92021406f8fa900aa00ac3f187e1257a1cc4115824705c640d2003c00702be09547fe81ef2309095606f8fa9004a00ac11a916482bf0c3c0038123243e037c7d48f310d061ad48b2802b200247a4071815f2309038e03b8254800f048c90f80df1f52001c1869165005640048f481ef230a162c9288077203641fc96c888900a213dc87c82a3010e1f9c07141ef8246487c06f8fa902bf027c079901a813f1b2402a809d854e02149988244800f0f241d983b506be048c90f80df1f523cb4797800b004a011c022804323a6459482286ad200247a436a9003000e461402a86c9010e1f8c27792bd029208bc1ae82e30725001e3568215083e037c7d48f2d1e5e162c96c845324a2406c151832720fe014408480870fc61f8494492bd0f9a4cac0039309087a08bc04f809d02be18fc0f784c10a6e0b9c43350018246487c06f8fa91faf1b1c6d6c4f3264d048e90f80df1f52048c0129215061e36b47f48047008a010c8e99165208a096c12f86ad230a46c436b858b24a2406c83f80511fae020c14687e323d24a2421e88b30a7e48249118487248136be23b92089b5b4854012800b01be3ea46d6918504b64594026804923a641146d791e9200247fc7f681a521f140066d691851b5e47a406f8fa9206648240d69000a06b0c9c1c9503389321bb2192c485064936be80180df1f5201546d78082a04f1b5424386eaa007037c7d48193035a41fc33b92089b5f1f8c94492b9256e47fc24384c508c648226d6c0df1f52162c96c901b0546014404d938d23d2222404187e10aa636b2444c0df1f52222406f8fa924a219dc8d881b72411048e90f81231fd236bc80150218daa1ba2807c0df1f524fb496d91d308ea47fa806c0df1f5211bc23591ff200f4e048e9500381be3ea480192150602459412d825f230a46c49288889911241fa180c0df1f523cc435a8237046a0f74803907f0686461412e91b105160c021a1c07310410c06803907f031e3cc418083c708220d0c1cc500781be3ea40cf819323620c44822500381be3ea4013900323d2401c80d805101061f8c3f087ed0aa6403490a430d85260c34118500d81be3ea404d8051201a459412d918500ee4b641518dad81c213dc6d6500d8daa037c7d480270d6a08d413c80b30976402c8e984c523fe1214374500b88fe1122803c0df1f52009c90a858b230a096c02a825d22ca020c8d886b50fc608dc944831324461b5437593ed090e474c2ce9208a00b1b8c129500381be3ea47f691ff20033fbc7ffc0fb20353fbe013828c9fdb1b1c02b802709e622149a04fd99fae0a360288fd88247037c7d48fed22ca096c8c292150b16406c028825f2362494483f802b243e048c35991d321f206647f782a3020247fc27b847501c61f9c041412381be3ea42c5901b00a2494483f86d7243e43e40cc81ed1fde0a8c0918453064e001c3f0828d01053fbe928907f01be3ea40cc858b25b201dc7f791e89ffb494483f858b0dae487c798825500ee47a47eb8fefa036037c7d48051020247fc2378fd89faf037c7d48889833243e2091d21f0b16406c03b91e909f21b1c06f8fa924a241fc36b82a3024647fc237815d11124e4c7eb41238dd2119424c90f9024648227f6d215052a03727ecc88502b91fae3e387eb01653f5e07190f89fab00dc176822e9fa7017c19682469fa3161c9da4fcd917623427e5c6bf046d3f2616b83fb06ad3f1e34192ac9f6b059c08d4fb1807e01a441040dd8d6a08d2003c0590aa64cac00380dc9b7f18143354dada572) (q (ReplayFast.packedGroup 6 0x12b427e5115a74a13aa886c7530eaa33ea884c921117e1942883c61d10f143e640b84fca1e719149214845a6e60a021d8c2d1047a0ec442282aaa0770ffc81d50918b561962847c6df08b5423634686e4a0ff48e443c506b8c3a1d4c3d35067828a079282fc8bb0a8115362a68610a0bb189c6d150458c0a158281dc0ed25e940e68b990358dae094280dc8491159403e4358920a01b1afc1195007923a1f6c3cb5003897218427f4c91f113e13427d4c0c703cd3cc602482309e5b040453b4daf8a421bb2552c6b5046529de313927894cb189c0f3491380ea4aba473c3f5071a106a463c05508e21b3c043932308a922260de936690571ad4395c03f046919f624593b28ceb06ac7ea84ef904a0002260c039024649dc2ce440180da48f2180c6cf0489084e3b7876905ae231a107c865116e15220c1c11305c1001e2ac882a8007001c00182c1201d0586038910a82b700b40db80df8b1e167206ac53f154902be360848d11cd001e06f8fa9206a4614057800704b6056c0249164800f037c7d4800723a600b4057901b00a2000c18080850fc64a2406a8161039a48242ce922304c648520b0d215206a461406f8fa920360144180800723a600b404287e10e620584123832701aa1f8c95e80af20c645941cb86ad05c608ba0b0c0d50602037c7d4901b00a2001c8e9802d010a1f8c95e80af0cea48548319165045e0b8c1cb80df1f52001c8e9802d0602406c0288085206a461490a86c30fc21cc41938243054640e437340d5a06a0354193816106b1035610780d50426060c1008183015e044418080df1f52406c028800723a600b404287e10e6240d48c280030c8e062403a91e90d9e10041224213815e03548d8818f038243e490481610602037c7d4901b00a2001c8e9802d010a1f9440f87e32512167491184ef087a16dc1b6821282c302bc18080df1f52406c028800723a600b40428111041e1f843989035230a3cc497b91e9242a10a403a8161257204120b0c04303be499497f40d5a3620c0406f8fa92036014400391d3005a02143f0932b0e6240d48c2907f11b60cb406a91e90d8648540b091b1206a461483f832d01be3ea40cf820f203643e40fd8a64841f46c418080df1f52406c028800723a600b404287e10e6240d48c28003041e41fc196824308030a8c397420f841e10040c183ff201d100600183fb0e5d083e8d8830101be3ea480d8051000e474c01680850fc24cac3989035230a083c83f88db065a03548f486c3242a058687c818f03da075c0b084870ada116a107c18f0cfa0c0406f8fa92036014400391d3005a02143f2881f0fc21cc43f19289015e40d48c28003038243e4904859d244613bc2608daf1112083c0f582bf08020c9c12386c3242a1cac35888af8d2a1dba200c003057e1002444c6490f86489a0c1c0af02220c0406f8fa92036014400391d3005a02143f09307206a46140c1818700ea15b48f486cf08a91306277830101be3ea480d8051000e474c01680850fc64af405782e3098119f606f8fa9236243e40d884030602406c028800723a600b404287e5103e1f8c94480af041a084c0f682c920fe19f409d8139038248242ce864f244647fc08092750e3519f680d8a7701b62a02277c00723a602bc3568fcb22c91306117831922c90c0606f8fa9000e474c90a847523fe11dc8199208800f02bc025815b000e48240df921482b702bc81a918501be3ea412d825d22ca46c42609214800f056c7f480af242a36b48ff88890602037c7d4800700010c0690a87e1260e056c7f480af206a461480d80030d6636b48ff8889266613bc8f4415b82b64852173d34b0489056e80d80df1f52009c057804b206a461402881bf24120b9c8f486cf08e2056c24791ff20ba13d444793270fd2096c041830122c9056e359815a85cf1acc23f815ba606000a057d035230a037c7d4901b00a2411401482e7236209740d580810fc6056c944907f015e19d436791e9242a01d433b9209115e0bc60148477116502be80d80df1f52014481a9185208a00a417391b104ba06ac04087e3258a485405791d30006037c7d481ab00520bc4131922285e314fc1788128815f411481a918501be3ea4014901b05ce46c412e80510356020490a80af22ca1acc00186d10fc24c1c796905e815f1acc00186d101be3ea40148051035602043f0930720be037c7d4802900a206ac04087e30fda04047f4809b015e09e4797415b8fc24cac39887e3042e3f4c19681090cfa090c489815a9e5f1b0402682349e5b1f8c95e80df1f5200a400182ed045e485435686d1200d19e6022823485cf411417392148b071b042c142e781be3ea433c900323d240d48c2906b22ca096c00186d10052406c028900d05ce021233cd035230a037c7d4906b22ca096c014901b00a20b9c187808689df11fc98142e7861e000c3f093070e621f8c9449035230a037c7d4906b22ca096c368835f0052085c80d80511e5a3cbc33c91e908421b3c99992e3048a47fc15180d70e5a1f34342810905ce13bc35691d28cf340ec33c9208a077037c7d4802920761a843599066a0d7000c834c6b52629419e45991d2a0cb20941175063809213023a4c6ad0e91418632382009b5f037c7d4802d0a6215646d7843c8e971d2c170505fa3fe1b9482ec0df1f520144232847f2642) (ReplayFast.packedGroup 6 0xe429fdc61924be1ea29fbc62d0152028430883b903cd4fc693a804324c54fbe0bb817d00454fae29485cb0ac54f9e213842b09c94f8e30b92728ebf1d7c3b2869e82ff0ff4323817f03fd4f8631b8d92a7bf1a3c341876ea7b712ac25186d5252d4f661fe816b03f54f5e323816d03f94f56323816d03fd4f4e1fe817b03f54f4694f8658a79b07cc144d29f0ca90a0e144839f05054f162e68c5ea76f18ec5bd5353a3823e5423591d89253082449452c588ea3e92004cb8526a608140048ae4a2ab0f9c3d94fe98a4a169c2a2483d8c3e3fa496d4009907a2e1400491551acd4a4e31992c4a4c718cc9e2522786ee4a4a8c2c3cd25f9457e3e09224a21b18cc9134d0182764e42656c3df276d236630b910911b1002641e8d6722be2e1431393cd277e4f240ed926318ce340c6e083cd0c7e00241f393c5278e103408e8da91b7a186c3ab85250b4a151445b88c10fbe0be41d78865095a36d2004c627279a4efc6e093c91a0632b49318dc90eaa3404004813b230a36f2680d15f170a4f246e48c67079a498c1f685d7221a3402931d3c924c545968b288d8a79b36d427f8b8507da4f248af851f18ce340c6e38da9079a0ddc3838407095a493c4378dc911360f9c93a840d015a36f430d84d098bf04ec2b145338a662192004c3cb170a0fb49e48627195a20f48af81d903c600ec07880ff0462317c0048d0118ca089c5fc4cad995a4f26313924aa44f04e49e24cad907a2e148af8cad278e489c6338da90e0e371a9e3c0c924e9489e9138d66a78b0f9c0f252278c4a340c1e583ed06be319c1f39275081a079420380ad1b7a04744378757244d32b641e8cad1acd4d4e41e8d669b4b1d541ea87050f4a247448f884f107e4d4a656c35f22be42bc6568dc91a03457c6338b8507da101c681886f247241ac313875525b636e49e28da4995b457c5c283ed06be20f462fd0af18be3404632840710e621c447e87db195a4dbc2d085d71b761e5a656c4ff0a3e32b439e4c5fa15e101c437887124721f6c9e38c3510f21d543cb861f0b42317c28f936ea78f189c857910d0bae4dbc886813b0202078a886c705080e21bc91c910d0f494f1609d93c18192078a9dfc6430ba219aa9ddc70b249d36ee3aa87571b7520f641e8dc69097215442553a98c4a4ea29d0c6e104a14dee30c8878a653089c1bd84192239488e1ed87b911cd48261ed87b4907b488c5c2915f107a319a80ac3d7071e106a67fc06f049d20f641e82c919fe1bb498b4cff99fe32c2157c26701b60aba41ec83d0f72372420c86ed059240545fd8cb1241234f41b7823d271645ba904ccb104ce0fcc0a481731b8218fc9bd8db4a0f7164c2308354a02b1c14376883d0f72482480a927b0e2d405683d81ed202948260798a769b4f482448e4cff8e4636d2656c7071b4d20f61ec8c67274220f493d8da8995748543cb483d907a32ac31981e50272340a655c40d19fe02b46e483d50c3e236448f8921107e22fc97e8cad26520b246554cad859232b2994c63b0a224ca267fc40d03c2079c09c86131a0233ec67f83d520d618ec28885b7221120f620683d1107a49d40f0811d277636ec3aa92db123a213c17f8bf0a7770b8c38d84bb0e2e4efa41ec2e3081a12ec056883d023a079431987170e364eec9dfc75727114eee171871b1b761d549c4c7bb244920f61e882c927764bf441e8841109e22fc6de84bb0c361d5c9c482ff87a2089c1bd82fea7132fd49c4863b26514eee6568cab0c76144430b85b70eae194446f889b10c213442fc9312a76f04e40f053b38d7608d29d8c0db20370abc80d84fca75f1ee43d987b5115f1adc4578714a7531ee43da5223a2be2e146e38ae5040e488a9d1c61f0f51488e9118c67274349ec9cfc7071b51488e6e183d90c4e079453b927b24464e7c6e452238f721ecc0809222a73f02b41648cb118ce36a413383d50c3e23bc9b987a8a72b02b49a5537b81b61c8c9bd539390320aba9c5c073049d4dee9bd82aea7071aec119537b83ea206640c8846855308f4154537589a217cc3285353844e0a049a8c3ad05ed4d2e08e81e0a6830f6420d5331923e23f439b532b8c2a4ca62db8650a6431afc35d87b6a4f7032493d53178e5e4862989c5b70a894bf61338284a5b71c2c30f87aaa58b0f9c3da52b78c3e2362958c3e708194a4e3ab928d879a489c4378407074e0e9414282f9109e20f2913c83b109a489a943c407074a0be293bc11d0a8549ce25684d0a48714942d2857aa47b190c3375227850a0eb417c52238cde19c4321921f8ab2178a90ac7df1221482645d8544a3ff092c9b4515fa2be2e122adc35306aa05cc2ad46dd864e08f41b7916f0dba46aa8afc2cb22be359a8f4c0f70155030e28f86230cd502e606180b8a3a70dcc20340b98172008a8d8c60709d546162d2871b234545ce273916b8d72112a8b2c8631241457e89a915491a71de4469515da4ba1e9a8abc7df118145561048dc2a2a70b443ad9130a29b101c8a5d24d0f51450e80784caa28312b4265513187a644c242cc859102944fe35e84488dbb1b74128513d91da221a89dd25d220d196e282865aa26b0f8c89a51398a56046a89bc877122144d63138fa8a267190406d81f4a2630be4427891d0f4d44be09c831ea25b14a42cb512b818e49d2893c0c703c1448e7968670a22f))))) (q (q (q (ReplayFast.packedGroup 6 0xab615883a7055951761f8945caa431a0c3b54457809a115a42cc1590c7e0cd442c81f09a671ac43b54ce3aa42338c1b98d32aa430d8c1b48ceea99b0f84a66841aaa3f3554a8ec7791c31546e1e68280aa330f34142551787c2537c3db551587c21d9c31587b696030f7c5804db7a9d600fc18d4b01827219e46564ae395c6171c2df8db695c72c042dd8ae2aa1f543c835500f899e403c95b55138d621da4a88c68f0dcd51ee34886d928f6008aa87c5bf0ea6401aa86c70b1bc9542e2f5857aaa1309cc05fc0bf2759541e1f48404aa0b3cbc27447838d2a1a343c154e78e0a539a94cc5cb0a52244621f929890bb21744885503a6e61e92a75c31b29d608d2a80c6bb0e2509d63cf8274a9ff14a42e58629087e1582a7ec6af0dce53ee3468712a9f305ec0ba8022a59318a496454f79aaa307411e8cd6a99b53348aa4925924a53caa7ac7510f9153ce1e6840aa9e3205440581b8a9df1d4ca734679a9d619e418d54ed922e41aaa75c31b0d7e0c7aa74c0750311539e1ea82850f574dcc3d5546385ae518aa6ac26729a953960dc94e3823a498aa70c61f0e061eaaa6fc31d0d765212a6ed24d0815536e2618298a9b30fe410054d78dbe1dfaa6ac7232725534e3bc85250b4a05642bd4f579eae0d5aa68c60d0c06158aa5fd4bf2161533e0a481b8a99b0c5493154cb89a217e42a252eb8c7e4baaa49c63324c60c543db4acba9262b2c5f354c98d221a5c39454c787f2106a565c36f070a2b2aa62d0a7065e42e2a61c1ff00da0802a60c3dd0282032c0f05087a63a1e8a7abc6e100de094a7aacf5504be09748434f559eae09647aa54bfa14609747b054bd8f76106aa5dc7231bfd444e18383c69eef45d47bb825f222552e63818d6ea96f019c0c454b580d2114a92ac5a724a951ae316946aa7434e848a8824f00e6166aa59c3e906d61022a58c2d902220c6aa57c3cf0f4d52b6436839ca9571cbc87f4925924a4612094c1c703fd04960b884590b3500160948005024952a61c0839ca94f088ca3f54a5899246328d8c5fd2361528e309924aa94321ac267514582d24512a3ac3cf28ea102aa4fc70504ce0a02a4ec1632271526e38087a4a70b17342949384844b089418d5499887e4faaa4bc07304a54a16942870ca92b04c40a08022a9270e0c1b68acaa9230e041b68bdca8db18a4a36548f87da0e0ca0b9440a91b102ca45d23703e552260569184a90f04b40115485863a0c7c0248234a90723f4439480d8372203443a54818e0a31b2a3fc2d900454e4e96f83f3272551f6a128322a8f709cc162547987da0fa45b35477808a0372a3ac86f247250da413c8f1104d51cea0b92f8a8e3011c22648eb91d608ba88cc4ab22321282a37c069049d51b621f84e4a8d705140f4544f8c5a513aa34c3e924bd519e43b840898bf176462f546590ee102aa31c3fd078d51860a481d4a8bf206ca1e4fb7808a3eda833c3df20cd51760ac863f03e1516e43b9444a7471c0c9d1545986fe0e72a2bc86b108150261ef81e48a2f119c28b41c58d9e07129fdc3cf27f5501e02a9408a7c711c4a0353138c2a4c4a071c6e301c54e3602e938c813b016c04e53c58a524f12897c50327c536961bd8da49fdb0f7c8974ae188de3fb22a9c0310aa5214601c8850916700dc45948b5822e22d20eec5c115c1043e0ee810e853300e414c430180c60c029fac47727e9035601b80d48b231b6c2c8488980ce222296dc3d525b53ea61f18fa8a0cf18b4833491988522462472c06111c951561fc92f4a49f0f3c927474b87b2103214fc6bb053d0c2e185874a95bf1af456f53a987b64ea28aac63322a9118603b8460a5cb0134972545387f24f52a28c6170a22195aa27c1e503ce028494e544d828607a2a25c0c7195951260648d00a88f053c916543f8a1650faa22c38307394bae97581f0a8870f7c2064127813600bc09354418c7e05440f8543f841616b432c543d895a186c2fd543b82d60ff41a9543984020022a1bc3cf20d50ce631881e6853f011414f8238866f0ce41d283368e97044c3a54749a5124af43a44adf80962b7a22fc49708bd50d601c86ad087910ee0338111037a06220e2c1c508763f4aa19c6690f7550c6171871a9103018c44042e78d9e018c39882e6a85f00e43569304a693006c9a4540b891e502a9cecfd503564e7441446758d5a19d27eac6ad1fa94c9e27a9326a52b4a543d444df89be453aa12c045284950b620c87bca85701249d95421809a4eca15bc6af056e5082a14c0ef0209509e36b9414a84b1aec14f8234922b0a9c27c891516854ee627c93b8a84700fc9d954218d5e1c52810c6af20414ece14b93b290fb4cb443e4fff8d7e3ffaa08c6bd2821507e3568039265f4cbc9824a1d8aea2872a0ec25b0109506e7ff823706221592a0cc5db0ba2116aa0bd2370811401603b9004924b20fc439430d88de0c32093c925024d505635786e891eb11c447a53cf8dea4f3aa09c1ab05da2ad2a08c48d28214a6e94d8712a11b1abc846871488ab015c9928454a823155422253b980ba4ee222ac05708a9503e2138429094d502e35c940aa81b0d243bf540b89be1122a03c05704be501aa04c25d280f06dc0435405904a0202277c4ef04594f3631d93cca80316141ab53ff87da102246bc62b07c2235a3fac6e300ee1fd29fec1450276) (ReplayFast.packedGroup 6 0xf1430783c30c1a03e407f8e5f1c9a02ac02d8023253e041c08d8e6b024e4e6429d8f10a67b087435a952288bb11dc23a84651e0a3c44ae68f2308ba39f4aea8fcf1d760ccc99e80fb1cbe3aec1e283bf1e3e0b141538c9cabab57341df83c325520d72a00cecd077e0f0c73e94011d760d4c12e832d17c150067e7940108c1574ea3b8e94a55b12ac95654718f3e1e742149470ab27160c2ab9592aba31e3478855cfa646114214fc319053d57363ce95cca9af1e74a6b55cd8dbe16143be55c38f3e570a692c79d0f360c4c69255238f3e1e7421495228b1f163c9fc55cb8f3a1e6c3b45501804e00a4720485f852e3be2419c4c926110e1e366883310be0cbc3cd838708061ef479242978f3e1e6c14b533d8f3e4cf214bc2972a015726778846b1c7d571e2c38912ab8b1afc3b455c38db61cca7e8c4891fa157063cf879d043a109c360869e886f1a8c29c84c3086d56fe77b8ee708d638d2ad5c3db2b5556f6343852e8df71bec30852958a221c0c94a55bb87b20782adcc6b5052e08ca386c7350de609f438655b788320b32adac3ed0c764bcaa6ac0db29a956ce1ea87052529541e31d861916c151de0ff8008a3e30db4a8351df8c8a0fe40ff51db805a1a9421e41c584b207122b5c067007a15aa7c9d2bd02452096412812290631fbc4184f779eee3e4c8ef846f23e13e4e238847923b53dde7ce8f9908da3e4a7b7cf7704ba09647b7541d819213a299dc02b2839447e14a8f2ea2230a54a3b509b8d9e4cea1b1c3631a693e06844909b04b63d627b9c46106a531ee63d870b1bb13dae8888f6b1f0209647b95111a23e097c12e9110a23f447c12d9170ab6301a41294bc58e0e2f12ad7c5c50cb156b60a783f1051156ae3dc87b2ab53189c0f455a7921652ba25fc5b70ea6187c3cc85250c6e4cac46e88df10c248e42a087a70f460e8425f8864ab4b0f3c382914b29e5568e47e88e2ab43102426a8658921f232c48750f981b643e2acfc6370b5619526d3d1070eb6369aacec06f25b1566e118823300161a0c229559990ee0e72a69c63f29a5317e3168c5ea7c700ac9f15591840a5642aa5c3f12a955276097949c8b2301d42c853bb87aa4eea1d8c3ef07614ebe31293ae8dbb0a8c36e421180da084294ac619252941ee03a907aab2f0fac1f48c9c929f081c4a75147863a286418d4551843e451a096c12d0aa1565631d86371759564e2aa831eab230fb4a20536780e64d9a8b7d16f0cad51c6371869ea32b17142e08ae489c7138ca38435186a216528bbc25b22ed463e8c7846b2329563eac08f9aab1b1964ac5c4d507393efe2648fbeab1318cc3db546b87be51aa16cc52b05b1561e216869b0d221dfc2ca5585a92a0792ac1c42d0d361a443bf859eab03471c23591dcaaff185c30a8d6a8aa314b42a8557d8bee0e72a42d4850d1e1da2abdc6b10d6a0c72a52d4a5088d55e61f09492aaef186430a8d88aaeb48dca7955738b723332569d57315a616b46c155738b72168c56a50778ef241da455c8ab10e955c62d585b71741281630b8615140955be2d585b71c1152961ef8141008e0782339c6730b2935862e08d609f6b2cd45d5870b171534e6062802285b30b6469c455185b23ed22a6c5510a99522ea52919aa90f010ca4344458d721112a38c6b928e14a7e01e9487012d2c661af84088bef17dc1c0836d1631443e2e2910ea2df4a7c0f842898c760a240f8511d87da522a887c5ab0b6e2bfa7b8c6370ca93da67b4910f04b2097c7b8510fa2de096c7bf4f69a23a443c12e8f68aadb17142e08a7caad716ac2db8d82a95b48d4a5655698a1a2362ab3c6190c2e35caa3fd26528fe0f1aab2d24d0739558e31d8864aac31a3c3418768aabf17142db8a6caabb16dc5d254dd879e5374a57433981920ce292fd437079e497aaadc63b07da2d8632b929f03e52c6ea0b81f28bef2c6c1b78b608beb21b42fa85f700f955661f592cf29e62ceaaabc5c10b6e357aaaac6190c2e18546ed55538bfe046aaa8c5c50f29553e61283d5194d20f638583d5107955363168fa8aa9718fc0ac81f4aa93143c39e55478d361a243b7554587da2eca425c84b05f1550e0a885b307e6550aa85d50b10f10aae13382aa8ebb18ac3ae87b2a6c74c543689362aa8753c4a2054b9a6fa3cc40f052bb881a1dba706c5d90e35349635f876a8e8f1d1c3b58683257521a64348e0d1a4921a63aa8868a78b18b49e2539d805a4e72671cd952972365a5eecce317ba2f541b08be6aa83032c09b81e0aa7f089c88e485985a20fc442c544d844e2f9a066c631026e0332806d24d2621346631683e301965132434c7531a3109ee1e8827b05de0b9443447b1a01a4e0c3d8553d815a49d27dccfb926fa42223d2c7050f4954ee1e582f8aa731c1492740cd819a078aa9bc3cb081554d61e787a88e9b1b7c3a65533915215e2a98c26707a21f423d2c7550f4954be006801d028d543693193f1028d0ba641d87d105d20a02a40d4811bce32243838e20a90354343819480aa1b543464343e587ca0f1a35dc6bb0e2154b63bc85a50f250cd61b283349c1b1d5c706552b8d261a6439455298eb618740909130aa4f0f4c9d1543ba876335aa92c3e91aa9548e36a869ea87752ec711529b86c23552434c86912461e927abc6b7253505ae9ec816b1eae50ea158c6b5046d)) (q (ReplayFast.packedGroup 6 0x4d3c7754295846e3b7c1a48eeb09e60a521a4cee70d6a08dc76f80af0f3e1e7410e86d10d3e0d2472384c714190d268888ee6852b3b9c35a82371dbe02bc14a8dce820f041c7738107046e02bc3cf879b0d6a0d2435dc7111dd10d2611b81070d6a3b7c0578c03052b131c7db8e46820f08dc057810717760d2435a81070d4a0a5401b811d046e02bc02d86bb2b9614c4a68843d1a4a21ec4418ec9260e1fa436c8e31007e127c9cc926f1cf6239478646d980ae1b6235dc11d0c061e6c30685691e1614fc72d8c110e06303a1a4c107046e02bc5dd8f04820f08dc057879f0f36041c35d8f06820f0d240838295023a0d24a688237015e113c02d8dbb1ca614fc5f884a11c8a39721a4c295046e02bc1a48bef1b76391472e8f1c9b7713145ff853f1e5636ec1908f2097df1e743cd95c4869308dc057805b18062fec2ea8c1d0a06302a14ac237015e0a541a484c518050d2614a8349046e02bc5dd8bef1c81394e79594251ca52fbe0248e571777130c601429586923f2c3068603052a158411b80af00b63c1435a8e711e0e2eec2648fb71c952eee3cd8bef0cf317543dd8f0e852b0d247e58237015e113c02d879b0cf23c2c73682951c9639a42528bba9cd33f2c785879b1ce239a47834e718d6a2fe63cf879b0e210a5611b9425052a3c1a5ddcbf10ea62fe214ac237015e113c02d879b1f6e0a5435a84a517f22fbc3858bba9cdb19e411b8e6d01fa392a736c679046e02bc1a48e451e0e3f2c785879b1cd3132472dcc010ea62ffa419c033106539163cf879b0d7519e61a486790986131472d8e449cbb1ad47db8e4e9cb7012472bc6b51f6e4ecc7274e45898a130c720ce4d284a3c7271dc5251f9a3fa26ddcf3509e62ff233cc2370cf10d2611b8e69069219e60578c028693130c2628e6d284a390211bc2371dce19e42d0844f0206129c02d86030f36183408385611e4236ec3c785390f1233ec7668f2306220d247354bdf81fe079a21dc3270ada10ea24dc05b0c120efc24d4805820638d236cc1ab010d0d2677386a9100a3aec03186cf042e1084301879b0c1a047429f80d50ad221ec39893070692426c97186d90ada3c7c3c0832704921c94a7a8e14900b1e74370940c86931e743be877f0ada0d2484d8eba820f1afc083449b89362014ae949159d761dcc1df83c31d9a0d5412e832f17bd20de3cf9344900b00fc24d9398864b01241924679846e0c7c78842378cf2126411b86b50842180c3cd860d052e4c5437393dd0d861b4c40281070ac238ec37988371c8a24547778f3b1e323b0c29c93f5042e3844a7a887a9c8b1a943518eec922b1bcc304844f0c1a1b4c2ca86c308421e6c7228eb91e2e085c3a08f1b11da24543de4e458ade387271dcf2b1e261e2400148378cf2126430686030d6a041c2b08237052e4c5437386d3100a1b0c9ee80b908421bcc41b8eed1dca3acc77786a3042e49ac3a0913c906f1bcc35a86e70da61b0c9ee84210f361a9441b8f171e323c6c75c87410f7a085c4768915883220bc3668eca906f1ad437386d327ba38ec79d8ec1122a49ac831888f1da620dc366c25d0d9938ee3cd85391bba1c0c70a49158c12113c306859500f61e6c79d8f3d1ce215bc3de853b035a2bfc20c81d8820f1e743cd8fcb020d201602d8eeb1e2a3ca479b802d0d4a49ac44392890b3a22cc79a8fcb1cdd19e607d86788fe336d43918dc68cf31ad4981805b0c120efca1c92e102024a443618e9b1cae3914741809b054e4ee211bc2370b3f127437642378d6a08dc71d86ed0dce12643698e330f1238f211bc6b50f3a1e6c7e59033020f53443b440f9816a3c0202dc30f00b502d633480b48173183c3018297222213b205ac79b0f7502be307860309ce5094272405b8172016c23295bf1c6a3bdc7978457229e160c238846f04f20b8c25d85311e223c1405785571c9a39aca8080059d2a069405a8005100a1fc205cc3bf017201943048067040601a402d8465078a0f0c3068103020e049c07c86b524de4c0c1ae859f058a08dc2338e5d1d6e39ec48a8f08846f0f141df82c50c12080c7598e5b1cf22454775412788ba453a083c05b08ca1bb477b40b9807e016c23280970172109c3448691046e040c23283b90786049c0839241070f3bdc07ccee708ce3c1205cc465007e025c1e2860f07720f0c1c380f901723f1c94f84568173183c1e28465007e0e1c07c801d012e016c1dc83c3043a049c16d81cf23d202e433c8230a3d3183c1e291e9070d03e607f80f901550e1e01f84650786183410e802328660e1a7e3c46500b61bb47888f0508da3bda1c3c05b08ca183c3019423020603f4275914f024f049c1c38ef508ce3c0a1c3c47308d23bca093cedb1dbe11b4772405b88ca016c1c38fc7024d50ce9cc82db02354a7e9d381069f8f4cf4773914f020611721c3c05b267a1194773914f070e117630786032842447c2754387a67a016c773860908520874301879f0c1e1b043a68f2328e23aec22b845d1e220e1c3c48f20870f0b8c7e583131cd63b340d6825d070d117699e831f8f3650cc7924127a67a38d2083c2db039e0c7a02dd33d08ca117471a806b1f8e4cf422e8e3508ca01ac01f8429078a183c1e1860d043a51c411a82371d76016c78284731e224e6416d811b004602e48f4405b842e0b8c04b818f083e) (q (ReplayFast.packedGroup 6 0x9e405c805b0d820c94301860d0aca160c248848f208e12ec27082e31cd63c847888e351c9a14f4014800480b700fc02d848f1d9a00fc02d848f0172049c790405b81720a5401f84df020602e4ae086c300b64cf436886d30dae0a5c7168ec71d9e3b2c7688ed51d621084379926b042e221c76986a30e8223b214bc3c3077e1b4c36b8355061a0a5c5fd430d8c1218342ca8e2b1c7a38bc719832f0ade34ea14bc6d70da6097475c878d1d850a567908ecd024f1e3c78840b9807e115c1dc83c3024e02e42469592824f0a5401f84932066049a14ac03f08ae3cbc88f86c1064a02bc17182791e0a39ac726848d093600bc8a785831c6a12ec2988004817300fc057879b024e117433c9046815f0a5405c803f015e125ca108f1c852b0a5c05c8294852f02e401f95c1223e508471b8e4f052e3b3c18f8f29061a097478e86d71d790c7e3688f1c852f02e401f942109fe11748238127078a124c78e41078c921eea05cc0b909fe00fcae08127223e11740838497267a1b447178e291c72131c39a84f31b9d041e01f84ff08ba411c09386090c061db43cd829681730c7c03d84ff007e5704093845d208e0f1405c8735087212a436d810688731b443698f371e2a1e3476840b9863e00fc27f845d208e0f1488f81272b821b0421386090c06087421c933d0da219ac05c443980f61e7c30786090c0612a4a38874d122a3c8a21bc3250ef50f1601f86c1009a180c306941a863f13fc01f879b015e124c22e90470baa0a5e3dd8f24820f1cd478f40b98f361eec72a80b9098e373a05ccf3909e63c02057c4ff024e00fe02d821d017213fc057803f00f6041c99e86c7052e4014371807728e21a8435f925305764aa494b84ab0b0a3b9c7908f1f1cbe3c8c20f802d09864c2437986c509ee1d0495f89fb0d010a5e3638107267a00fc03d80b909fe02bc02d821d1dce3aec01686a50986085c02a930910f6220c3f4808504ba3b346928f21078a3c7c18f86c9052d0f16214879f0f3a1b6c934869e863f397c75d83c5077e3c7c16282a709ee32ca14bcee70d4a107c27f8071052e3c7c37987c90e823c8c36f95cd25590a5e16095c2820f041c77b803f020e3b6c01680b900b61ad418f8ef90d4a130c984887f11e20a5c13c8349262a3bea1a4c7350f090a5e0838edb01720c7c77c84c3007e00b402d86a5261221ec39886b5083e1e7c3ce821d154a0374009869f0da61b5c41b8eff1d6a3bf436683131d8d00fe01f8107267a38bc41582791db61ad405c84ff015e016c3cf821d1c8a3edc77c8e490d4a130c419887f11e20d2439a829686931e7c3ce87851df61b44506869e807f041c01f8ef6863f02e427f8348807f00fc05c84ff015e1aea01fc429017213fc057805b0f3e1e74301860d043a00fc71a8ee71e3e130c36d869f0d7e3c8418f8f110ac214e478884ff0c12180c74a866b0c9e375a18fc609077e12240b08237a8723a5201fce35007e02e439a86f300b63b9c35284c3046e08d47db82790872393211bc06b0d061afc8948f2101723b9c26186a5083e1bcc27f80af00b6180c3068f110ac214e421b8a0110f608dc3e486c90d8a1e3c75d8f230fee3b3211bc5390f361d446ed40b9820e08dc05c8805267a040c71740b9846e1b1c083805b063e3b6c77b841f0d4a1ad405c90631a4a399c77e80d510f61b9c41bc6c30da21b4c36b8efb1dfe3ad43798741042e1f2205cc1071d8e03e477a80b90da61e3477f40b9820e3b1c35a86c70f3e1e7410e869f106e1ad40838edb01723edc4b584c91c9120de10e879d0f3e1ad434f801301ba008400f9349020e097475a82c70aa10c7e11b933d1dce0c7c42f8ecd04ba3aec3718837267a401415d8e5f00a20874a3886bf1e423b34016805b036e23da42fd33d1e4a1b663cd942c863f4cf477382370d8e016c36c8d25063e3c8477386030f36183478885610a722fc46088f250832303c3e087030a362ffa36cc02d0d4a4cf402d8ecd10be3aec02a86d91e22501c0ad87e31e424a2435f8fcb106622cc7db8fb28db3016c36c485fa67a3b3402d821d200a1b8ca3882bb0d7e397c790805102b620de7888483254e500236cc48317f51b1e0838295852a217a14bd34f1df50a5699e82971e3908de0838ef3267a3c12083c237020e0a547824439a50a20ca14ac237015e1ad45fc86b5020e0a5411b805b0f3e1e7410e8f0708723c2436386f30db21a7c36986d71e1a3adc41b91111c9520de10b86a5084220cc43d93070f921dd484d46d9820e08dc78382950d6a02bc7db8e4b0992285221cc79f269d041e3cf8107269e041c14a8237015e391478e9339106e3aec352805b1cbe49a49998fb7110e39349448832869302bc7224107869208dc14a8107015e3c7c35a8e451e52130c352805b0f363edc7288033106621fc44187ef0fd210e471c805701061b64730858b1d7e097476890631cde069474d46d989ea026c6e78dd10e0a02ca21cc6b51f6e394430786090c061834415827901ee4b0c04d80b2869308dc14a80af09e610e41a486bb9c8a3c7221cc4f30f3e1e7410e86b5087228a434f44398d6a13cc02d879f0f3a1e6c36b871106923af4971888725123edc7278033098a10e498485310d521da4795434989861cd46e74295846e02bc3cf879b1dce1ad435d8ee7046e3b7c3cf82950e6a) (ReplayFast.packedGroup 6 0x3e2272c42b09ca02d473144e59452532427c842b016a3ce2215c79b0d2e1a2430184270856199c38984e48ccf0c0c52586618d2e1e6c34487190c0634943c48f068607532434b86890852128418187b90cca197c33482cb0e26199c3c492591df23ca43308f068607189c1814a55882210541648bf88f0f197492c430387b2079453b86970d12007c89a927b05921c5413b93a9020219bc30486430f0e0fd41e39341060625dc52a8a5b133e36944dd47878d1249ec89a86970e2a4ea43c486910d361e1c4e58002900b187429281211b4d085610a8804928b200c92a48e5942a28fc51d894512c6296c514879911c927fe50a89f90a0228a235fc4310d7d27b671589ff0a1a27b2715c5030a0e2792714c639145125ce4a2820b13c115a6213842d027615a20c2c0ed030925ae26284c31f8524f6215842712791e2e1f694f28a7f486c90e878b235d0bce179853e92cf259c4b588d912e536ee8aa855924c5368685e8fbf21bd272e4e58779147d34ee96291ce927b18c449e494f879e4e8a498d591246e4ffa3a6c74d21b924a64a789291261253e105894e9a4b10ac21384ff09ca16125fcc697003e0f1c165827691ef032493a88f697e310a4213935297df227c4714bdf913644ba5ddc4650bce14f226ac4d5081128de281865694631944516d07f11bd288631c863b12a928761c4841a90670ce48958832940310a4323816d02fe560a4fdc75724ad26de8c78f7e935f0ddc3aa83cf10f244c449183a528cd265613380db272524f606484e6922b141493948f78d2e1a2421584270c6203242768fa90e2523c6064946a91db49349ff48e58c82076c292945f2b21217e1f3876a906f44dc3cb48338e2a4a4a415c3e703d115a631685688e8318c49e04733a7461c0c48f889f099d1c961eb838f202a0eec16594ea8dc70f3c8ae46cb87a644ea33cc09503b1165e3cd863324b10bce3a982f28ae30f3ca59456185ae0e241fa8352868f140c46c43238dc643da10ac21524b10bce3aa89ae842b0f0c1dc80050ac208541918347000a3abc2138ef1085a39cc2b482f2868f001475781cd1dae0bbc4dd43238646073418e4215842a1e6c3a98a5a842b158451d84271de2001475780390d5210a478083b907861a44010801b0d360854171831d083a11942e580b90efa21ec4418f3f260e1f5c472822f1cfe3c940c48347093e3b1412d8e3e883b27e42148f01084e006c00980972b9108564dd80051d5e08542138ef10d5210a478086970d221074010801b0d360bbc76b857108ca172c05c877d10f64afc79f8731260e1b2c3a088e50d0239fc0c48347064e3b14031824925c60a8c39287331e7115c63cd85710eaa27d22b8c4291e02109c77883b908ce57245ef8f0e8ac3109c778842d0942158478d8539146215c478d84a1146210a421685970cf12016215842d1e7a18423fbcf551f011f4646f9239220d165e2cb81732b0d128635084a08f0b18943cd842b085a1e123b6c50523f5128621484270eda1484250478994b61e24506870b13291e263818705130d1db629e89f88ea30fe4830453d8eda14f423287510db61e2229ec75108e611a429e846508521b6c08191d88f3f1914313866c8f1310a421391bd08da47023c2c6450c211db6081853c8ea314f421484270dc6477408191ef08ce471a29ec427085214f437186f5ab0211c423b91bc8d8f11a47c5453f946e1d5c4db453d88ca1a44344853d0dca3e6a179c53f05e626ba29ec6890d22119421486c708d214f2363c6890d22119421386e51f1514f63728f90866718ec1f8916e830b0ffc100403f8c4e1e8429e81850ade1a4434480210036004c34d84270d8e1aec2ea85db0b9e0f0c1dc803f0ed21df43de8ea103ca051c18e838908a64b344e58e83066639d2363c53d0ade19ac32186c6830b0c34872867113f210a486c8ea30d2e1a44010801b08561a6c21685db0b9e189c308877d0c8a4414394818521fe415c2798a1c8ccf188c9f3466189e628a229ec53d0adf0c344fc453d8a3628543d0851b0d2e1a24388853d0e06295229ed0fb1d3215ba186c30d0dc63a52186c53d085610b42b7830d0cbe1994308430d88521b8c186456f885610b433086670c2114f629e842921b21bd4234856f21dd14f629e8429084e3a2486490bb08da1aec85f474d8852109c8608467219d1bd621484272192119c86c46e388ca1b6e34886890dc91b3610c821b0fa115be2b78e8f0d764392363c6910d12109c37391188a7b1b1c29e84270cc2199c74492588d8f109c85e46bfa38a19a48eb46bb8cca197c92c46a18d221a24373469f898e430a33cc5ab145918362db8a3a8b0b16144ff851114411616281850b141915c62e2893c8adf19a432e86631d46496229ec427219113861a0903689bf1a0c346871489371b5c9bf449380d20a6a246c0530919124602b802b265d1236015819f04be021a244c09b271911761ea87050c321ea221ec3d9289d10e63528832861b0c3487343c5878a412c2b990d6878b15c42b79054863f14442858da0861b437423690ce852f18843354295917e1952093c6f526ae1c4205cc039087902be31295aa800b02e405780051e0600fcae08457052a3b241898f0b0f12049a14ac78d024f3c343698f0480b71bb47924005800a3f2c1dc860303c9001601f84571e5e)))) (q (q (ReplayFast.packedGroup 6 0xbb60028ea71d9a0ee4a588111046f504c735408b802638d477b8057000a3a9c12f8609077e3b9cadf939d1cd604440458e4d0086008c74a80a12871022e0028ea704be022c10180fb1e09080e2a9932d2001022e30483bf046d017e2b78609077e0cc402f808b01ee246c08192a900820e1c11b408b800a3a9c7668ebb04b24e5c007803d008239ac7738fd510461cc49838203296e0bb4791808b00c61e3477b8fd11e210bb62b685930b123bdc78884692135080e76680051d4e3aec12c83bf07860c9c1aa92f70b263bda02fc331000a3a9c2b78ecd07720efc1e18e7d04060b8c18e831b143200f4773891b0d5a00e41a98ebb04b2017c11788230e62022c46d8f2329ae3bda101ce7d06620014753856f1d9a183c30483bf0c060f0c1ad82ef05da3c847358a19007a3b9c48d83531d760cb408180f701fa3c1472f82031d2a393427381ed098a2d8a1adc3310ade0d6c034936b02064aa404b8f050b0a01041c38cf886b739f476683bf07860d4c75d832d1562066c74a43318772180c19881bd03c90cc61df8e950c1251dc0ff8e7d0ade040c78280051d4e3b341dc860307861a2477383311e2219ac0ea864f14320c7479082ef0cc22d62198c56f02063a5430483bf03fe39f478280051d4e3b341dc83c303960c6c73582ed06623bdc07b8e5f09ea07b45aa43319cfa3b341df83c306b63c8c1ab833119c91a2673e8f05000a3a9c76683b9077e0f0c2178473070e3c441ad81cb1e460d5c18d8e6b06620bb45a7866183da03dc72f460d80aa4cea2c2cf1f09e63bda2b7c6d900b515a67828e3508de3bda2a8c22f0a6250c2264cdf919a61c8c70e4081833e020208ac11524b60ecc0f244a186ea24c20f4c1e90ac6159402386bd09b61122216c227050502ee00980bb1a71109e00980c125fd0c8e19190491eb2064c8144323a0463d240c88f4e863f0c7c53d837714f10c7e1be8383179d0b8656982e0861b003c9c7430389761434281831f1b610b866c28d8d0b4e2b5a10ac373073900fe1e591d2802700fc52584a10f120854213842d05c2004c52d861918be183426492830cc1004e1708215084e10b462f82e1007e292c18187890026258c1f684a1042a44344dd83cb0c1a1984179c37709a90b864fc803f09420c8a01fc569094215ba009c551042a004c886803f2a8e0b848aa4013842a00fc50080130942085434886890d361df43df8769220a440c4e582f305ae0e2c7f6403f894215a401f8785061a27d2250c2150d221a6c2a885850942174431393c92a8e1df435f90f30c8a1e144e5925905e63cea35fc5850ad200242a882152792551c2508427147626ec47b8757142a27fc35f45858f12292c1048963042a280451f85510b0a168c51d45858aa223dc5028e290b0a194446f923910c215443c4821514761324292910d24c626ec08e8757262515a62b482148d7749dc931469781da4f622cbc8bb113915a62ed84a08aa3419c10a86890d36103442f85688a7b0f2c1ba8408899328eca1b8a5a883b0f3c48143338c8e0612181ca050a3a24f210ac55113f2132452584a10d22154434486e5042a3a543a686630f0d08562648a4b0942154410a879b0b2e1aec32e8718842b154434484c914960ccc250869b0606178c3b486430c4e0852181c4c91496128434885510d121b9400987bd083a197432291f90606142449e850114191076310841d24b113262a8868900261a6c32484c90a7a2eec2f283231252191c316906705c2165c3b582148647004c3e183228993004c2a889cd126a082c2e283830992004c32486910d121b943e290f689931a5c344869b24ea0f9c931912b0c6603242648715216643a48a487b68e331284312866f0c86498c90f91548aa31c6429084a10b9e175434b8689116a10a43139135127a496438a92930aa122d625080130cbe165c3de471980261f0c52586910d121b9c38c90f68f13004c4f04719802625ca333c6270cdd1546009864513c224f447244298c061824337433380261ef2181c01313a224e4102895485c31f0c009c2cb002504a609494c6803f0fd400f425587124b4a07cd0a521fa0a9c7fc4021829e0cca00fc38904a9004e21480130037040493a40138606292c38c82e1085213fc07c86970d221a24010801b0026007c93d80fb02060b240808667046a1b9c13b85512b76503c0a385a10bc21d4451089671ed210444824719885218b408092788dd73e9412d91808db722d41e346a190f216ac88442e180360084009801f0592154421481030d1208d407c86910dce25dc010869b1ed20e341c782e114a9199e1818522885349ec21446619c521952215c5c50ca910a61818a4b085227b421486910d121bac34b86890e2a47cc21584290db510ae214842b17e213264c189e50e0e27c2215c427238210ac00c8719130e1324333442b8d12004c11a44298d12004c2158429046a0062214c429084e1a84252842b0cc2267c38cc27d0ccf03f47f146618d2e1a2438a842b0d4247ca272cf9904b645e2215c3030b0a292a07cc303149603e4301879b0d2e1a2438993e70cc103e607c853d085627e4081940e885703ec36d849d08564f943cd83030c12180c3dd821488571e6c18180f90a7a1eec00294c90852398c71f8eaf1e023ce4762825b110103e607c80fb085503e621584e50852) (ReplayFast.packedGroup 6 0xf2c2504355800a0d5248dc00517b50d0e00283428a77246c29d425587ea095202fc49f00bd13760028fb0814b13740524a29800a3aa2174c3d105d109ee13e827a94431b84a3d4a1587b64eba492c3eb124914561ef8514941f0824aad47a587a21e92506c3d5293d19d612f86749417419ca524a058b861962500c619184527fe1f585e90bda13f480d88ad073e519226ac4d50ca91af635e88dc87cb1e6c1f249f98a42176c9aa49f5913624524f8c6330f6e1a2c34e949325760e524f6c5210bb619c24f2c9e50826246a4f2c3db10671a64345883293c30d84168953a916b0c541ca452f8a5e400a388c21f044222d2150c3b30442087438880c705411b1e3638f908e231a64345912b24621c4249cc51f1271274632281fe939b0814a4749cba98a44124e2c61d0ea61694ad348ed8c3208241e7837711da21e24bdd2832b3d06d60da897a8c43173c3384297852e1884822493192620e94a9449c385a254a24ddc619295d26862d987790f25267e2db856e930f48e49bd49838c7617144bbc6190ca91b662d986d892e716e42b7482b8c6620aa4b3c3d52529258e4aa899713221c0c4c2495592aa29343838a0e92ab1c2c3828a0a836b271438289c283532914382898c834f069c7a2418b831606a40d981b51e91062e0c58f7d034e3d2a0c5c18b034a40f21d3c91f124620fc43b9519074e101a49ec22722cd24e63119114926b3d84851825b212524c6883924d0a791b6631f81510db124a60ed8641095a233a48dc79b07ce4992482c2a7134123de31d86411bfd239688e839c916b0fec162433585a20cd243ec505222d217e324885f20b62bb242fc50b0a222b9a36dc3f90c8a530c8ef94550f360f6c9d487b90836029c36d482382b20d9c3bc83f1248d2086a0b81f08feb0b5c8ff45638c4210fc94785d50c16158a3b4c01500161da23f5c7990c3a20023c6c4cd0bf2150a3c4c6450aa11e1e0a885ad05111e161ff80ed03f51dee30b820907da1c2c36f476ba46e4b7a3b4c645070e03a40fe47618b5a19523afc6e71ed11bbe1ec862714ca1bbc0f2475d8402530c1ad474d8c6e15ba38cc7570a891bbe8ef868928a91b7e1e7914b08151b6610283ed29e207c2360c383079e1afe10289308d7b48d496f46a3a1f24b7a34dc5210ce11a4623a82028d13028402180128cf711dc7fe46618402164e1d981e68a77189432283e703ca29949f892f503fe028400940b98d5a14ec05c42ed8d5a0bb499680b88b0b01c4957456f8c2a1952250c205094115a629286370af11546311851f0cdd100602384e3089a1af43db40a58dee029425c40138026100221ec01308791456009958489b3004ca5344d7802651fa259c0130eb9115e0099486886f004ca4a43c3802653e21c3c01322890d6e009944e8693004c9f7413d802604f2192c0130ebd0b66009929c8423004c1084271802609c2011c013004504fe23a94da8103014c04041358692182c8a7858308ae0b6409a9245027e0c4c3bd41358d8204d49f690cd05b23d6c192914f09b6135c865847914fa0e1c082858b21390c960d681b720560c94855413585b2453c25a858308ae0d6c09a92cb219e453c26b84db07850d6e16c86070b06453c26b82970c16115c002877b0626491486787f5297e439cab68bf50b8e2a1216cc013229e12d42c18457009a0874376835b012e008c16c812d1226433a1adc06b219d0d268a784b509ae136426d860b0976160c797827908ae15542ab84371ece0b64965806b00ca432c7de90d121aa40ac7f986a3005e026c05987f311e60d2486986ed06b510de2c1914f096a135c26d84570dda433cae382d925960f0e0388104870f08ec8a784b509ae136c305804d0b06115c360838707864fb47ad825d2156418c7ff877a870f087421b804f00ce0e1c035806521963ef482590cf1fe60cb404d93030a2a434a21bc013012e008c16c812d12261bb486743c3a97e3ffc21b438780d642ac973843686b70d6c8a784b509b63cbc2c184571ece155c16c92cb009e01ac03290cf042e12ec13c842120a23fdc8178fc1013600bc08487ea86b7453c25a858308ae0d6c7b382d9259601a4851435ba29e12cc2c184570d820d6c50c83250ddd0d6e009877b0ec24cd48514355809220821a9c87d05e10cc62ab81c10cf50cbe292831d8c3a369a18dc041088d095e12b8357049d0bb60158053010d08de08881bd007a1d2205ac0b5046e30dc3818c3e846f1c2c3828d0a816b343462087071a51016e376805a81172e441ea8b2e80bf01a416d405b800a3a9c2b78ecd00b60efc1e1805f1c6a097c0458ebb016a0bb411b8f2306aa0cbc5f042378f3a0efc1e185930dbe0d4c3bf40b58ade3b3402f80051d4e38d412f8bfa811718241df808b2ba638d404582ed046e3b9c23a8477016a3c1211bc21f28e23b3473e819f00a60014753802b04be1af479094050245022e766808b0b2611842c395d11e45022e039821f000a3a9c71a802b1d9a097c3cd8ef700ae0bb4045818f010e1f8c94492bd02463c8411b8ee70d5a15449fc4237800a1e741dc879b0786286435e831b0ed5022e76682ed1c6a08dc04542ed9dee38d42388569016b02d47884237800a3a9c76683b907860bb411b8a19063a3c841778ab50096051c0db85571e2108de0028ea71d9a0ee41e1831b046d)) (q (ReplayFast.packedGroup 6 0xb40cf825f009a123417691010fc614c494492bd027e117c9824039805215b436b807300724a5c86b403980e60d5484b9251216e1b5ca4b80a902220004863803521c611d4016807b089e015c3488fc50086017404284a30fc607043a4403580521b5c00090c7006a3d9401c8499090a43b486b83c500ae4944a4b90b70152056c96b9100807300e481990ec809b123412f8824807300d47b28001218e00a42b6846121ae11ac36b94150006087c1e2925100e6525c85b8355009a02a40db90971ff213bc24d4035805215b402f849d0cfa43b42b583c4805300a48319097006a00e47b2849d092500e600090c70072494482a805300c2220c3f4903321da11dc0d0808280c30004863903327ca43b49fa9100806b0004863802920c6425c87180612b3a4b648028ff9009e01a486b84f51eca11ac2288887251204fc01a4061a1c60004863802920c6425c01c925120aa01b47b2805f092643b4232848b21ae01842c58ff909ea114444392890b3a03be9f2910080db00a4831909700da438c03bc001218e11d415e90fd09ee00d426194db0e6a1bc202ed0e30002431c23a9427057a2fdc001873521f900a601486ec809b42dc05482370dae0004863802d08d60af497090fd0dd2425c0ae86b1110e3e4c880402980523d9485b8465009a435c243848500ee401487683550152425c2c58001218e130488086ad1eca06dc8718ff900a219eca0f858f0fc609e42989289027e10ea026c4650002431c0148f65005a42dc36b844f00ae0134ace92d9292e09447fc905527a6067c02e80ef21c5017624c81d70b362aa453780db15e901362c590b700523d9405484651ff2017402640a99d42097c84b804901ba0ac415c830704dd01760148f6500ae119485b8001218e1264876805d08a2221c44792890fd24fd49f191011f96425a02ec4f9057a43f2026cff91eca015c00090c7005a438c27a95cf010900a610f8069007a4b6415180290ad60444232849d0916008c07390e321ae02647fc805d09ea4eac228402980d24b6436b94b509ba425c82a8fc90052119424e848b21c6435c030804d00db162c7fc404d8002431c27a8451110e4a24a6d8035a7e6000a014c06925b2137484b805f21da000486382c7046e113c234859b17e633f41138c62800300a487a81bf21da00047b280f702c1009e07b8ff8800343d402690550002435c03a92c6800300a487a8135212e418c85b804b009a41541a190a504ba04440df90ed036e08747508471006a3fe4036868900263f1404c80a9004e000446387e30fc215b43f6873125ee0c9c0c681f90a9e411c25d80b0806b04d484b90f50052012c02690550686429436781bf21da11c483190b704ba220487e86d122224e047e290e3004e00d2026c02921ea06fc8768135212e418c85b8149045a435c47a90a506aa01bc026422d805243d40df8135212e418c87690b708fe28640fbc78f220104d687a813527da435a09ac02b005243d40df90ed08e207dc12d825f214a42dc2c586d724a23fe49c0905521c6068409a828c83ef00a487a81bf21da11c402b844f005608b485282ef20aa0f140d080870fc24c1c228858b1ff213d40fb90e285df08b4852802921ea06fc87684710056494403990b7036e0bbc8808a19091e438c2c5828d1ff108b601490f5037e43b4238804b045a438c6d6940b1f8a000c353827d092108b601590f50d9e00d41168ff885df1aac01593e305de097c832449b8d123f12014c02921e9117e13c843b80064d1c88242c182023f1211bd2a921ad00a6a018028806b11bc9934029806a43b40148f6502c3040c7fc845f21ae1acc24b930321fa438c23680fd1f8a122424d80f8805343b401a9031005206b40b08ff90d6608dc6d6848f26064fb47e290fd21ae11c47f742379ff2438c23c8237051b014404187e1260e4ccc14690a5279643f20b0d03121da06b401480351ff201440b0905500ea01cc86b90a508e207dc8718885266507de3598dad091e4c0c7e28fef21f9058681890ed035a00a401a807b0292074c03d90ed009a425c09a90a500f2096c36a847f14fa4e0423c90e2826b3fe402886d700ee4e0486b83c521c611c4077c4f52b9e020a026c00b00f6444402680790dae4e04082404da2224ecc22786d508fe1f9c9c08583026a4b5201ad031006a01b4032807100de41547b290d7214a064c014940321da2b4c23881612646426a01ac035280643b201acea1006a425c96390d712364294026903101ee3d9401481ad08e24ecc88880dd0562000c7e2827905260a2c0b087e30fc21fb4983909b078a10ec8718ae1098e43f405982c1013203bc0fb84d68877123c376416180aa020a01ad031006a162c852403581ee3d9412d803521ae11fc0b0815f21fa438c0798fc5104e40840014035806a08b407d90e2845b03dc7b2825b08de03cc3068fd71f8a1f8c87e92bd05824f3c1168002846f4b1c86b40638d9e018c11b882f110e091c21d909a95a701b403883c4956b002c9574a7b8e16403a494c7990e0624a2485c6190eaa242c43c4a7986fa1d5480387a494b70f9cac4459383fa07ec2fe85928b1f00b42c74a5588ea000206fc02d08ee037a0adc47702b52936007800b0311209e26386a7045a209c3864a4b87aa55943d44a3f86ee135251dc50b2b5d15a62d185688943) (q (ReplayFast.packedGroup 6 0x4a1a02fc3a5080d01765148ebd04b23b3a02cc70512c9015e382922080a70ddc37140518c321b7a026cfcf06a100e631787b6806f173c9c34035a2f61eb48be402d869e0d341e34029821201643e34001800243d2013c0e31269001e34a8714800300048638029214a001c7b2830f005a425c0139031006a03dc7fc80390536040c0358036807300a4852802d212e001c7b280f71ff20c3c00090c7093a122c01bd0e321ae4ccc44392890aa603f47e24035804e40c40169097061e001c7b28029214a000486390b704b200dc87680350916435c0e2806320a900d601690970052429485b8259004e40c418780071eca15ac01a4037805a425c01490a5216e09640038f65004e40c401e830f093e4e6401ac1ef20a9009e01490a5005a425c18780071eca0004863803521da02e443d93070dda127424590e321ae4ccc0134035800e201c7b2402d800e3d94016880721d900b6016903120c600d2016c0071eca00b429b86d121fa001c7b288b121ae0c3c01490a50002431c27992e3110e4a2402b8462806b42dc7e581f6805b167c87140078002431c003847708ea00d487640078052429400090c7006e00b40039031007241a484b403980aa1ab412d8352800f00b401b8007216e00a48529063212e098c00090c722024fd444187e90c1900b601b8007216e00a485280550002431c01c8003009a00b4831868b0d62425c880825b0a724fd406f885110f6068413e873120aa3f143448050805b43f401c80030de6000486386a5005242943648037000e42dc02a802d042e107c74e8e9f009a418c84b825b00a6440429c93f501be214443d888303421cc43e487d7048a091c3a2822f054a54c442b833480a700a48528007216e0134831909704b600e40018001218e1a9402a9511062a34cc3b785310aba163c0c7839b08324822026c0370002431c01c80030d4a40c417888830fd200a485280550002431c0168037035a020a01cc037000e42dc01490a500aa0004863802d0072096c84b90632b7240c418981ad22021c9c06a4039806e001c85b8029214a015400090c70072425c831903106a61aa488083132b7100e601490a521fa00e487181011f8a027407d8ff8807300a485280550002431c0168203013e014c7e240378052429402a8001218e00b48768037212e096c81990e304063f14026803880a703cc7fc404da1da00a48528037212e40cc871825b0002431c3688321262a000c3768685027e121c43d82e721ad00de87686b5204e435c00390b720c640c435a8029214a015400090c7222240cc7e290e3262a43f427992e30a2e221c39a92890dda1b9c001910501aa1a3c20c890d220100d681990e2800f00a485280550002431c0168e9d1d3e097401a9097009a00dc417883525124e6c4469407010e43b40c781ab033e40c482a81110cee001c86b910121364b8c354863d26124fe4256861b0a6a2512026c035212e0004863846508d6435c36a92e0806f00a4852825d00aa0004863802d045600d484b8001218e00b401b90d7009a415433b807521da4ae49fa90e32202014c35280032b720c648188463222213147e240538002431c98488b3098613148188003053e3f12026c035212e00a4852825d00aa0004863832d1fa6090c36482a321fa4f3c001843922223f1201bc029214a097402a8001218e00b49928029214a097497b832906020a8c46d8035212e426c971803700064f3c87e8723184100de31e80550002431c01682171d3a3a7c35291db2612149430d84ad006e23443f1927d280e15ea01bc4ad0c7a415410e8001218e107c74e8e9f0a4a10cc30d88d124fa15ec459903100a601243e6809901ae004c7fc40358052429412e80550002431c0168e9d1d3e1ab401a80370fc61f8494492bd0e624c1c14c9435285e08bc091861b04f20b94175804d21c601740af90d706024bdc84d92e304ce0cac292863d095a219a02ed1010d6209e400090c7053212ec398802900a2022400184390581014e293810f2879014685290fd01f20382026c001218e0a6425d8029214a01540168203027e3f1400187cb007303cc87e809f1ff100de01490a500aa0004863803504ba00b404240358052429412e8001218e00b4232846b08ee435c87686d50cee41549209101024620a49cd80808053013401c80351eca00048638029206200dc2c58ff900a2014c3f1928900c1014e1878082809b00a48188001218e00d47b290e308ea013485b8675212e00e401b858b22223fe47e280510136131404187e30fda02c2026c0351eca494482a80530002431c23a8039005240c401b80830fc64a2406a80ee807300d47b28029206206ac0c990b724a2415201ac001218e00a4818803709ba01a484b92d9054603f47e2858b1ff2026c2cf90e3098a4dac87e8035016609f4001942708ca122c24490d6806b131435687f30fde23cc43f870d0aa6000c232942680531b5c10f8ea1005215b401a8f6500be01a4a5a803d0cfa43b496c83fb078a04440de8889069a008c108820104e6181c1e381df015500d601a90e30002431c016847500724154029804d212e418c7e590b72202067c35480830fc64a2498480578986131400194251f89013601c9055006a438c03d86d71d42013485b858b1ff201dc12883410676441416195b6809b000486386ad08ea) (ReplayFast.packedGroup 6 0x134a067c0cf12c10a6e067826f836a25820cbc6450ccd033e0cb80cf04de14844ef87b90ce1065e29080cf04de189401b8a3d032e250c14d841f07ce103493a93c7147210042d290be8537033c31281db083e109421182bd144e0a6c4ef8205128614841f3840d226a49d49e38a531472267405684011426141430d87071dba233a14dc0cf04de0a5e3dc869a841f24bc95889d28347076c21284230bf6206c0f840cf819e29620cbc63f2b2216cc40a927d048d033e15e829b04de076c21280cf032e189c93c80ad14a6289c1078a39052e284c30f85051251065e14d89df079e1e6413781db084a108c31381970fd6087c30f829f0346054417382b1140d0b9e175843f0c0e0324947429f8c4e280c2908339006e0f7c51584a11359068e1f6820505f5065e1f6820504de204c43781f1060e068c0cf841f08420b9a067c79904de076c2128423023a065c14f831305e2204c91c87eb043e187c06783cf07da0bee1c18820819f274c18789cf0a3610fc48880cf05f6182c4c0874f28da0f54a4d43138f32076c2128423040a189c0f19135019226044e7861f22c9065e137841f0842065c0c8819305cf433417390be861f274c2b189ce860f0f3c9ff42f183e20fb44ef42e789023d7a161c61f0e061b7a14dca5905ce0a6c13781db05860bac31a82f120ba047414b8a39041f1e6420f8425084618743a9820e860324fc2d2893a852f48c417586070a36419c21f946d1eae0a5a178c26f0536296417382c30a364dba161c2bd05e217f432189df03b649e482e9135015a0c0449b8a070b4a0b0a180c799083e1094211861f10ca226448b84d3256e1c0c4c942f18a4209bc177c6270cd50b9e173826f0d350bb643294ec85d7188c95242e788061ef216cc09503a50b0e064813b14050b0609d8a328563148401b429b853628f429082b0857b190451342b18c4e00da152c41f084a1d4c30e931f286d0a6e4a1863f053629640ed8423084a1e64431892104c621e415293c913590a9614c92b727924a844bc42a1823a074a14dca5903b6098c30f8a3905335124509426f8bb609bc4a142638c3a098a137c5cf0b4209bc4308a3d0c7e091c466881b2b220a6414d841f13be02bc3a7822f053f047482e429b8baa28e214cc5cf0baa09bc51e863f1472076c21284230fd62962146c7530c3a1502137c5cf04de190431f8a1a84df23142d082471479098e20f842508461e643a98259a0be2342123c425084205442bc42458c8e44b211bc3d7266d08be2a385eb0a9508b62e2958c845754543b3947c844746bc7d2825d230108861bb8930843f108c2128800843b16e4883831d124217c445f8972842f0db41b88367156508461e79469295d03560d68a6b015502a605480d4840704ac0d641f98c8a056c0ff41f7879a101a0f7c63b174d045608a861083bf3eb48da825d2311071613980aa837f44ac9e384df252500460088688837b00443b441b780221d720dac0110ddd06b600884268177004405d40138022004a0d4c01108790686008851482c30044259415f8022115a0aec011086d056e00883c2827b00441c3413580222882091c01106b5043e00883488213004409e40f980220c92077c01105b1038e00882108047004401140e1840e56b204fc73f0f6502760f081e30766021e2fe81fe810318642e086390a0e28c2036c779000101762e292f080b30f843b7405787be0ce2008c6990d261a2c10f821d013e0b24165872d14a20174008805701c201dc04087130dd202744b187350a3a139400c405780ba294434c8693013e0b2439682cb0d1625944b689690e462794389805712dd004602e8a510d321a4c04f82c90e5a0b2c345810301ee2794389806d002201644b7406d843e4804910901d230e13dc4824011813e0b2c345869913ca1c4c07e810300ba1a4c10f869d12c6004427586070cde01b420883f507f206d4043877f139501b6081801100ba027c16589e512c603f434586990e2613ac303866f0c1e03dc10f821d24ca080420a80872172426412c90a68023027c165868b0d32279438980fd0206258c27480f700ba00442fe86230c52112c24b90f729b2021a02eca510d321a4c04f82c90e5a0b2c3458419082e104c4f2806d0e2603e4077810301fa499434586990e26087c30780e300b903e64b7896512da25a438287231e524992077c68b0d26087c10e875e81c713ac4b140e193ca027e04f8a5081af1c1406b40df8a161c8c06d89ff141d035e2858619247502ce10292f8813f035c06f80b30442088c166809f07c9035e06f952b0d321a4c34582c70dce25d493a93c70e2a035a06fca252a561a4c34587bd01be269439186e72431037e52b86990d261a2c16386e713361c4c382921681af087c10e80fd01e63da438883e713e103564b58fba817334ec8fc40b387ce20ca054cda112d61a7a04fc41305420b3204ccf6f22ea449412d8f86810f02644cb8991010e1c0c4bf927b1309026604f89550132256c104927b13b10266382809924f6276a04fc1a91485027610f821d230e459c12d8faa81332914104895c811309648c04087928e08244c64083a2fa456412d8f9c8103087c10e918b22d2096c7d7407b87aa4adc385884480ef1bac8b0406d8c064992035c6192212441a034c5a325e1018e2c0861080c32474491884f10ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e44b08153029229644e4806513d10c66105841f084a108c3cc8619079e20b404383191d0a3a440ca85571cc901961f39263024601c40328324835318644bd8878810f109421184d507520eac416406f87b205440a4806f03ca18b41aa895680df054431b841f084649ec037895712a218b430b9279015a0cd41a7865080df05240a8808702a6326403781a91471021e1ec81430086255c0f383f9010d0d3e5f784cc80df052400b807100de019419281470ac226fa192c41f08420d3c0cc8324869f107c2108f890aae3e3a192d0bb0aae4332178c2e704de0bc421084250c6e15e493e88e1118a48e444d832504160d3c4ef927b142649d405693f124c60f9c3198421084a18dc2bc88c5113615b4067841f0846185c26987010f6e4d6c96e8ee31dc20ac21a7c41f08460d3c4ab895f129a18b430c927b2a9a49e44a88949015a0d4638584d2869f18dc1a789d313ba419c30c954d135219444c083d309fe4adc3d489cf0e020ce40648329076646c4100434f8c6e0d3c328835124f6280c2818a16869f185c30c834e86a3553493d8a130a220d42192c2e704de108421286370af249f447086550c2e18641928353142249ec4ee43538842109431b857924fa238432a861707ca0d4c4e943e58c6e1084212857924fa238432a86170cb2233440789df20ce498c08e81b907ca142c93d89fc87cb0df44d9432584de18dc21084250af2516c46642f18842109431b8579119a206c0ed820703e20eac1588617040e0c9417843c581de4e421e1c60701a90ca60748328836f0f641fc81b6870f0f9c31984011056012c56f844d0d72296a18cc0cf083e10847488e8b06323a121aac3f9010e368a19bc86124ed0cd60678959061f140c4a942e7819e2924173841f084a108431b820b0c2a277c93d8a13144e140c32888dd11be22a443085790322150a173c2e714b2033c1878a48863311f42ef430f8c6e15bc46f886105190bae11e833685cf107c212863307ce09bc31b861505d62184987426f819e2922123c1210669033e13780cf0632091c3138a771b460f64056811d05420ce450942a1883e1094211835484df0b9c12340cf819e27dc513850914a5091e150824713bd087e2128421043d091e1c38a39019e1d2c833830f0f722964137894313ee26e42d7837d0eaa18fc123890f0f2d0c3e3a58627019e1084211830f0cda19c4137894313ee18d427f85b1048e289c46487dd09f6036c16489a6861f419c3a586271b460c3c067841f084215646dd855704de250c4dc8a5902a21d5483a8913237d0e1e1878a3c86b716bc004432d8a3e4d52187c319061e0c9693d8a12861f0c9427f8319065a17242d08643019e189c53b8da3226a19bc056811d0f720c3c4f7850f14650c3e20f84250846186c2a188bd1176227c48e84d306a21c0c1874351949e4adc4c94325864a0d421aac61b065713342cb8542864b0c6453b80ad019e12ec1ec832d0b920c9420f913506aa19a43dc87172386294c195870713310d5618c8a770c4e190c080866e86a30cb42d080cf083e10841a888bd112a0d5423d89e286ab49ec18c435186320cb42e4835106a749ec50143518632189c6d1811d065a168420f84250a8608bc30e874f015e0d3e93d8a10851b107c212828c869b492c4a1434994061d2c49b432d8c860cb4313866b06320d045098a77015a13fc52c8a530657108c20f861f099a227c48f8a7b0e061ccc3d183d30ea644d41954343883e108c30f9143256d0d0631287b90cd90cb632180c286330a844ef42b1884a108415842a18542284c18c8341065a0cea1a0c341289228e21a0d23114a60c644a185c71472267483389b914f20cee9e38a58866b1d5c117432d8b760a92195c97920ce2622194c0e501de1d02193c15928ba4ba42bc4325a5824164ad44321883e109488383138eb64c7a173c0cf0b7627da10fc21f0aed0a861508a52857b3f342a142a1857a0b9c18983190542107c2108321128208141c185c708f6566444b432186320c4c15e82e705420fb49e489b506ee0c8451a92a113321c1c0fb94830e790c8620f84210c3616ec187847b11262272189c2bd06320c8415083ed0976033c20f842106261c043838a5b2a2a26743b189b91a320f2c1bb8449080e21cc44a847b0b5e171c51e93c512850c4e15e841f064a23ec44d8312864b552418c4321883e109421084231472186c2dd847b1122226c43084cb0a821c043a78a5a8633033c4fb4313aa7a133a173c41f08460b9a150c2a124ea02b44b0853b07fe033c89a841f13ee269c4ce850f0e0e0f3497e94a110810a861508a58861f033c4f9850f083e108c26584cd0e0e02b495189988543033c20f84230e06187c1e793a3123e227c15084ca85f721ac48042bd819e0a86287850513d50a6e1e7850505f5033e290829b08060c1c51e8521019e19143b8829b0542148406786450ee2061414d8403060e107c212862513f20af44d38a3912860fac1c19135278e498c4ce8a13023a07dc30d88ab0a850c1e2e78037068a19c2180c8cb10e90bee39188fe85d749dc0f242a1883e109452c8a390c3a0a94a1b87530b4216942df891d147a250c45d809502da0a842a442e7879e187c173406d8f0201b2173c70322864e8a15ec5b306010ac610f88c50af10a6e14d89de853f4adc385891f113e) (ReplayFast.packedGroup 6 0x4fdc087802308b20912146c6470a5218b40fe82010cc2043c1df87fa84df1c2c1a142598b6e24ea0b6c3e3224d02760b693d527ae02741dd83b301d20794aa981ac81e3191c1a781fd05621982043ca2d0ca901be052857c80cb033c524806f0c2e284c0328087067501be032808714b209bc212842300de03c40ce896103b618ec41686330f36107c210927524c63a4c7438e8d0aae15f426d847d25810676323875107f249d49318011802207fa078c19d1286081c0788960833b498c08e9275083e514c3a589611472076c31d82bd24f60964101406f84de01bc4ef820904160f9c9e3828d124e25442068957061e0672146d275016e4fc49318647021e250c0fe80e9040509661c38171051a39da037c9df04b218cc037838306990966152806f84b201ba158c0b7021d0a961bb89b884df019451e4087810e28f2131c639068d021e137808712c218640bf89c90c8e06144d383ef01e2277c152836d1472419c4dc87550dc503c693d80f11425021e30c879903b618ec04382b104c6277c4a1874b14710ac6212842303b618ec103882c81e3033c524841f084a191c1fc8751036e07fca618a2701a228e40bb81ad0a0603c4add8337114d0a7e80692b684b318e4513420f8a5a05dc09889e6833b185c20f8423033a54f4266419d883e109444e88bb0d75021e31d8619010d03c621084230c7213ea032c31900ca033c107874b0276510c95892a1081a34041da83b3018202dc10f80f1033a284430b8a46833b033c30c861f141103c605680cf083e109421180f1148e28244ac898f0f32076c31f870b10ca226426940f1815a1094211863704b2076c0788799010e219444c833081e318dc2b689dd04120c9c4e3829f02de0744078819c82df05940b781ac833b26644da80ff1d4a06741138970853f0d7c0374259853e257a10fd49d069e04f40fd420f80ca0c64107821f04b209bc51c9263023a107c2128543117a227c93a80ad083e289c46a8a1284b3033c1d48a2f0c36282210fc0cf043e184c2f485ef2aaa492c12c8a46843f296410f811d083e109451c8543116e22a414f8139019e0ac419089b0856304e40958137023a10842b48149066a0a861a78592843f033c2128421043e28bc51a8957140618dc14f81e1013a0f8c0a489890af24a0495b421f819e0a845238a0912b20b0406080b70562087c4eb42c1819e107c2128cad03c226c41f1875b131e150498e92da8563033c20f8423015a030405b80c7027a263c3c2870b1346134ca2b91848543296431b842508420a7c65681e107c60a84462857902920274190894a8543107c2128861247215043ad89ab256e25e214fc0ad018e284c4ce841f08460a7a10fc13d06a9083e0328319083e109421081db0c7e087c15883a9041e0eac160834914220a84add80ad05fa15e4462889b11aa288a17ed5bb029205644e3838d01fa0742150c41f084a108c08e81390a860af44da88bd11820e8c1d7889f0fbe0c943ab82a1099609f417e434985620ea420f842524ea498c1c3811d0406150c1e188b68583083c18c806505620ea410f818f083e108c51a834924ea498c1c380ad04060f0c44c84cd0a220b021e1c63f03b6109421084231152219414685788757087c1d58a35225626221d5c2b10752087c31f81db083e109421083ab24ea498c1c3811d0406150c15e828d2a6622da1d5c2cb1331083e18c806505620ea410f863f03b6107c210820f07860f8c063912b03c228d44ee811d026e08241d582bc8787076c20f8981133226241049263070e047474382bc8753185430b8a02841f019418c82b1043e18fc0c783a9116e23741078a1113ba08241928652841f107c2129263023a150c10782090ca90ea6158821f0c7e076c20f84250842108c45488650af20f0c1d489cf142208241c38e868787107c210927513ba08247438e8d1d26390c823847d1d02111413e8e968753107c21080c10752498c4ee820907573a1c7468e9308fa111a1d4c0ad023a080c1468387064a0a8451a43258a06288a146c41f08420a32158c21f0c7e076c067841f084a10842118a47145e282493a9263070e186c101811d0a8622dc45488650af20a367438ed903da01c472c421f8c7e076c067841f084a108c3cc828d249632b4a258613015a219410f82b11132245c3b9814902b20c941988087131e0d445044331883e108c4c08351139d021e3cc8086864b007c4de92b712f90a363d087990c7e076c212842304b255541928865116e245c146818f135a0d241e982cb274631ec3d44259819e28bc12c89b0863301940678631289249ec064924b03ce49d43a080cd076a0ecc0958353066225645238319145e26c40ed825886630474198833514b10d4e0f383b3069e07ec3308169078604f21a7c0e901ca008a19ac42512ae0c744a543318c6e04742b6841f0842076c1928a3513ba0af41048e871d1a3a4c193847d066207347b989c6864b076c3cc8619010e0c92193c42508420c9a192c9d304b226a2190c61d06410c66067863d143d09663cc841f084a108c30e875b04b10af620f84250846185415e406580ca250a178c2e707fa18b40fd820102ea181c0d680d507890b9e07493d2810f109421181db041220b2037c4250846195404388dd07460e84432406585e20544137863705ce15b403789df0632)) (q (ReplayFast.packedGroup 6 0x16ec2a2c3eb29e514b608a854481eb03d4296460f8e4617ba306cca90bf71cbc32487c301e243fc6c087231b3917be38387388bcf191c58b85e7047203a40728123078a0ecc060810f03fd179e08a817f06c20a7c5668ac5160e2a743ad82d107c6031c9a591308b074aac8834217879a4c42078c0f10412082c53a80f1041619240bf801d022a085c1ca87bf234203d42f3858281eb191c294823927ee03a407a83c48bcf1c6c8dc87550ea62aea2c1c71b0c922b0c58287570f8a46e200ec649003a029214fc3cf053d0a36a1b9283091d093e1ea88fe847318b4323828d01821982107c24f1ed10456323820f022a030405b834f021e07f208ac647041e0454150810f069e08e20becadd040e2dea078c0f115ba081c5bd8649003903c656e80f11aea081c0be8b7916de171431c88d9165a0f8caa684fb96e2125c5bb417daace36042c18d9f0c72194446c88df18ba48e47d480c709f6180410794c105420d3c0be411587be05040f040f195ba081c5bd80a58c8e1e6c949863324ea4fc4052811501e1007632387bf26be18cc1f3927524c64fc4078813126b2045400e80a50a5516ee1168a9c8b6332343818c8e8b3f37b422e8dee893308b457843bd845a2bf211cc201077a1264330404584720124022882a8b3b0fd450e459ba2a219ca2ccc1a30dc9165e31c911685bf0fd416f45958b8a29d2044d1af011245822c9c19f1e8d06be8168f471eb206bc7af425da15a3d7412e909e8b1f186430b8aee817b008c05e80aa8b17202ca6745838b8a2b722bec5b71b0d150e06d85428aef16dc6c5456f8d7a103a2b4d45b11d1158e2e28af08abb0fa45b445538bce436a2a7d1072506103a2a4c5b709a9151e2cc859502e2442a2a2c17f072a085c85c42a7854e42822a1c63b16c114b610b8395215914ae8058a5a842f14b410b852a8a6f16dc651452d842e14b2299c18102f2008a296c38306ee2ac2295cac706fa337a293d37119e61d4c676451ba78a44fc9c2451785ae0d721d0c3a10fd514563a98544800b0014889417d82fa043c13880aa86c313bc5668361158913ee67a937b1b3d13ce1e78d2c89df0dac1ba8ce489b7136c68b421d8242087224cc6010155007600e852d2005032e0b88498817b02f406544eb8b6e35da274c5c515f913962db85c5160d130630a84c085e70f2c179865689bb186430b8dee89b735246fa830b1c09135e1de94c304e1134e2db8b70899f185430b8b88824b174c09244c18c2e3772259c75b171108461b0875b0421125e2db8496893b12b429984ca89371434977449982ce008a24bc5110c2e1d4c381930b123a247c49088bb113e22fc32885f30be213449ca931289271164251448f8c72140c995448d8c72140c035448b914a4caa244c5f1063912163918afc86170d944e141838b6e3622003c30b0306296c3438006828f005c0058146890316e4704447fa21e386223dc5bb0eae1e5a231c24b0781117e1ff853a8663443c19844578b6e31da228c6150c2e3752065c0cb00450cd62df8334858314ac160444d8eae0484989444b8e464db2224c757024254ea220c72310f910f6a8e8d4c88771a1c99f44399a461d6c704440187c655021f2c3e5080110de30c865725064ada149c81125bd0a2e1458293078d109e1ea8326884b1c0c3828c6a88471874a9a442187d2354216fc79d05bd107e08d802280cb0fb45d6402980ca00a220ac0650f9d1006032868087cb01943e940a9815236821e1d059258249821dfc3df01410ba691c87992a6a4c342f782e887570dfc1ba8bd287530fac66943a38c722bd206bc3d501ad0d561e9929486a718e46fc434d869a42621a8c36b28e50d3620c90888693171407043478b8a4f32029c75500a505ae16b816a86870bfc1bd8caa8677542401141f9803e4d9c12a40a18c4e29940f2804307fa07e405092f4866f190439180db25be205c43e433582421c62198c5e121dd04a632283f907b61ee436d8129068108b61c1822c85fb186417e4327a0d64a0c4cf432587d64bca190c50b2b650c661f9850b01b6541a187c86d11ba245c20489770f1e26ea17ed2b7250628da160c13312210af63dc94cc855f11049ed40cf8e460fcc1574065819e0194524401187f2191c00887508533455c4f0426f82b607ea12cc3cb23e1050e36981a30dcd01960a182bd00c9068e35886af14b5050e0a1806503464ac452c41a38b8a250a0a1c065083e108c30c81a304b218b483385c5125a050c2e085ab10f24e440f28933127e247c05683e32932227c4958351126d050e12c90670c321e642d08425084624b42e085ab10f224cc49f89170286249c0ed956284b3171412c421f8e0a292a0d1c0650346087c14c82bc843f193c32586190f32107c212842304de087c43288990581087e327826f03b6087c15e42c1899a02b46808cad147226e44ce83e326960b020d1c1a300c90b0620f84250eb6441c98e85488347068c15ec5b71471068e3a589df081a0f2409d86190f3216842128423057a076c31d83ed034621940a4886d1632075215ec40d07660af49ea8960857b16ac51e421fa5421034680821f12910ac62068d01043f0ed41d980c1016e087a152c741019218c4066812b06a5091609c812d195a06b40b8808d03a5027604e93d7026e04ac1a741438c8e14a40998143051a) (q (ReplayFast.packedGroup 6 0x310a315c05d0c5e17ee1e68c8e863f0e6c85c831f06f24dda2cdc2c90039160e47e873c8ac71c1c39e453987b22af49ac81ac8a6b081c31d84db8c2e10aa127c51111b1035e39180d6836f568c32841b38e0e010a0d7c7551079010e288859910824bf2012c3ef035d00760218025003a2bc41038b93033a0454323817f1bde343c0db8d41061637720d7c23d0555010e012801d00862abc1038b4d033a0454323817f19ba325c0db8c9d06163332024d1410a6a4c2a021c01d0092010c3a880d1162a191c0db8b07033a2c5c08a8afd158a1c8c2c181ae8087012458a851114ea18ec021912b153a2bf40bbc26707e612b439193b08087012458a8511162e010c54e8485049d010e0248b17162a29d4aa68b0715fa1c0c288863b0c2e036c02188a70fba226c91c88e322824c2c29c86508093007401285630ea203441fc864703fe05dc0db817f2986067430b8115035a0d3c39784db2b7649e431c850325a200f402485ff02f21c8c43e87dd2516238c47c86510bde16840d985c30b72166c7c68f751eda17ec6a541799c4e05e4709848d1a5517ee11e88508ac70094103801d0ac62edc8958b3d0e0e49d405685110b2a16644808597173d166630b88bf10d64dd22b1c207176e14445dc8563167a093c3918b9e8ac72ee45db83d92a9a125c5d34543a4c61e6c1ec83f5046e4acca8644fd8b6a01aa241c263173d0d1e2e0865084bb140c5cf410f8e16389a083c26729cd00960128cbd004a00740838ded021e1d4406885e90bda374c285872309fa1f7447185630cb1043e2f485ed1ba6142c39186a31725041e0128dd3020e142c6f64107803a0094083810f1ba61d446f6872f0e4603ec870410f804a2e4a083c3f3020e217c2a18ae6820f0fcc1a38dd281532e3c2858b86804b17ec012404b97724adc59e402584ba041c012801d05961c5c24183f90c8e1d4407281ff01f603cc08780a9009656ea241c2cb0906557c2cc8abd0606040486f44838596192424144f9976a4adc59c44838f7643bc87290fb09061cbc07d830321b243fc7fd84f9173516662e28a7089d3337495b8c2e84bb097431d80250b32171455684e90b6e419c5534599804a19243dd90e521de40cc87b44e995560d5454f425d84ba185c31d865711ba48d496f84e884bb18ec30b865711ba48d496f88df2472009400e82cb04ba185c31592b70b31097631d86170cae237491a92df0c920fd412e864b87ae0e24a5e425d91be48e412e462b9a8e038457d4599988e0384548425d9a2e4dec702410784ba009408342a79fea0a9c87545678dfe09da2a9ca99256e2c4a22ac7030e0e2a6a181c7030e0e2cea12ec6490a464392012c025232a009418186490a46007412e862b1f52368c86d856714b6137c2cc90dc84bb0c0c324855282f32c542dc8e12804b17ec012801b21c9009600d8024808721f43918aae804b00940bc85c500862bf446e81818c720c5a0bcc1790b96436a0bcc01d004a196446e804304ba1064856927501fa3d740cf904d030205e40d6425d8c2e196446e8043246a1cbc12e90e108aa1a2212ec64b04ba4b7c5db4689993a03845a644558e462e7c0708d4884bb2d240708c9a808748d45578afd25be29d2012c01d0e5e11943cd83f90c8e43843a881ff02fe0394087802501263d7412e845521b613943158529088618449f584b90dee010c05444558ada16242c3800121961b1422a425d99fe106412e46679bde199c5c9460f971e144c5be45978a0a183a05ec271017911261c1844881bf082406f422b87c208aa18bc617146d07a630581e8835f140c2cb418b831606ba002c317000916fe2d1874c864318e419042478b7e091a116c20b045908de1fa82368d0f169c4024681840e260a2aec3ed0ab909ee3cc827a874f0f341d3467d87da20820f4c60103d119ee10495b48cef0dc44d04675840e1e1a339c3eb07da2d02330c3eb07da2d322ddc3eb07da2d22078c3e91aad00762dd801d01e21984105820914d1199e31d862f8c3218ba329c6190ca519860788dd30c7203c42dd86610cce32f41c180db11c9199e0788af08cc303c400e8b928ca70f3c26a464b973635146f885b901c1191630b805c8a5b0f3402e401d8b7603c400e820b15e1007600e86490f7e14b2317c3cf00b918361f58cbc81e303c42fdc5110a06380a1a3c0db068d16ee2dd8d7481f30f8407c87b28b7703c428185111af910d621a8d710a0635f221ac50b0a2235a207ac7032a6903c630680f501e216ea07ac5fb01ea03c41164433886a10cc1f240f581ea185c57840f595ba03d453a8a0f01b62bf2028c70300a118b669a92b718890ef61f985428423185c30a8ae881eb0ef430680f101ea32f41f58af1042218b46e842118c72084431786570c3237ba317c8e910ee151463842118c72084432b84f391d221dca2c8c0284235534aaa40f5877a1834078821101ea331c31c8cdd086e30ba07ac3eb022a13cc0bf80f48bcf0f34a59421181e218341de86172a9a04540bf959709e608442f38875117e55cc32c45e78a7a32442b88c9484232ab45538a9f04222a82279c17f022a185c2f384db0c2e18e451b836111d221dc29e84f3081118b61e784998b8a0e0cad043bd8c1a0ef40788498877b03c430683bd0b7708b455743bda256183407883bd0c2e18e451b88e910ee) (ReplayFast.packedGroup 6 0xb2465e434d9a1e0df4687912b24ea31c4601937d0699108600e805d1bc637bc30c83ff11be48e42cf82cb18e10f1609186990f09068631992752256048c17382c9016e150c14880a3034214aa1a6c22706990bc61f8877925d5048e17382f101ca048c1e280ef076a03040d6815b22710ffe31b8760877b144433d435381e649d2198c3eb0a7909d61f5805084570b5c0a2822b28d5088632483308403140c1de41b78a0612fa0bcc27308550386330853c80bb06dc1058617003a01740708179044218dc2d6865511ba23844749235101621dcac8827506a60ffc2d6820b01da07ec10081490bfa502408e838303710d4e59e85e716d109d631b820b0b5a195447488772b2e0c5c1b58274862f313c2a28c9c84eb18dc10585ad0caa238440584d5079a0f3c6278c8f02a65392110cd51190a0dac1e6831706a617ba0bcc179044213bc1058617062e18dc2d684d50caa0fa42ae88e110161e146a481490a06539413a4317841610846a8840910da21d491a88bf288e2eb40c28df90c6a0c5a0bcc22109de082c30b959702f218dc2d684d484430f341e58c4282f3565c1058d51190a348c66982d1079a17bc12c82670be9038630b817909a20f8c10580c701c218dc2d686750caa2384474880b10ee0884a6081e1023a04c41508149037248ac1bf8be08443082c9158b6881c3031ca3583e30416354470480e106d616e48958e1f298207842b8811d026221c42c582a082f31344277820b0c2e05e431b85ad09aa0f3c1e5912b1a5905e61058d232256553470f82211c1101760db820b0c2e00740bc8437089a15a4642835300ba0196076818505ce1e142fe860702ea03540d0405d879a082c30b806500b911360bc820b0c2e113431b85ad0caa237446f88e9246a48e443b95910c8a0b9c274863324ea02dc0d044e9841613a42a292cf191d11361058617190a0ea41a9852c886f00740db81790416185c21b86370b5a195446e88e9246a21dcac8820b0cee158c076878505e205d4a86839d06fe11322b1c20b0ac62d7a33bc20b0cee158c64b467787d6151429e8c428c8b2cf42a28b4c886f05e41058c8506a617bc322806501da1e146fc82f102ea140ca8684371c3d19161a983cd041619122f7c3cd0416185c1d4805c82f3082c30b85ef0c6e16b432a88dd11d248d443b959102f2082c33b8271818e0f8ca60922f03c20b9c301813104e2518a33bd459165105e616385ef0c2e18dc10585ad0caa23a443b88df2472082c0bc853d07d644acaa68cdd044233320bcc617225655346968d1701ea05e22f7c20b018e0d4c33b85ef1a4651ac704897311d221dca2c8c168cef0b1c1d445ef841614f443a88bf062e37e22b4c6370b5a15a432a456386ea0e72268c2c72b2d12061e582272a360eb417a444d97b230841aa8c2287431de45f041b7803a06dc9f08d931b3a16b46c086170a22194446f889b095a0e8462e870711b244bca9e8d9e874348e4895954d1b3e362c9d18525074106de00e8481089a0b2c0db82c90c6e16b430b85ef0a22194447087db11be226c46e88a90ac649d405686770e0e44bc2688d490bf21a760a987790af519de63a8677189d17be2d686370c2e355c7018c8d0a06098c3288e2711be238493a889b0fb61a720dbc2cb0592387464287071bf2334c0db8597157a23ec0568bde889b0b2c17382c90a7206dc31b85ad089a1a942b1c6170a22194447188fd11be48e427485630b2e2364702456398ea16c43918738889b16b431b85390596185c7018c8d1c26140c13185250ca2389c46f927524c6218405b815d089a34aa0dbc6171c3a37e42648c851c12144431c85ef0b7206da240c01d0c2e0b2c34f82c92b2a144430b86a70b5a1944470880b11c623f446f92390902498c08e86af0ac62cf2357c5ad040e054407c81b9070a2f32240c6170902012a353c5112b2a2eb464282070e0e51442c1c58311c51a7e70e82c90d3d1a9693a92630a8602dc13b829102ba14aa34fcbb701f2336a34ec0ad0cef44bc3808a5b0e9e19da34cd3f10d31177e2ef90ee8d334d84931448181f213a2070c4811aa203845d646938c6e0d4a07cc3f30ce9007607c801d15e11a2e28986588d131864ad2466787da2e4a323c3cd079630da00ec01d06661a2407c8647225631c41e6820b172637b46e983ed0ccd191e344820b0b3603e4323449984161262344c59b01f235d2333c50b0931191e6ba8b9307da199a315d28308b916564c388de8a6b562c20744db8e0e366a07cc0f90c8e061400e42758c720c5c13a88e907d20daca334435879e4a5207cc43501f229d221ac435041203e400e82c915b910d62cd863b01f2007456e8b1528a223a443b878b058e2a72215c3fb266d09d66ac8437189d097631c8b9c81f309d4105842b01f209742ca8658885709d447488770416511213ac59b01f22dea075c0e701d6008a07cc6170c76081c21580f9040e18ec46e923525f2355c288822d01f2166c103863b11ba48d497c8d3681f314d400e8275058e0fec2cd8649086a0f9c07c801d04ea0b1c47488770c2e1a2221ac2070c760fb416386170c5509d6345859b040e18ec21a84da81f30b5c13a87c30c664a4c26f80f8886b238c47e912b086a36742b18c5c8d17081c31d859b003a36746cf85112b660b1c62e4689840e0fb429e863b0a5a)))) (q (q (ReplayFast.packedGroup 6 0x6c62cf81b103363d4a2cfcf83033241ca2b8c5711765162e1c482d72af61b9c9ee86d304a915ee052927b014a0b24052857b034202942bd83f907b61e6c9319275008a001c1e380a3072e1a1434686e704a203f47b48c1c8af72ecc645857199ae37fc0bb8de884df52ec66b417b998608f4603417587fa09ba05dc17b02ea02ea052c0a51b3111fe2d9847e86a30fa410283508a87089c59144f7812a1474082440981da1022085c0ed27b2042a268c38b02d510f69888cd688134f6458842ad81a20ab218fc0db0e46552c40c936c855b55d40f9410b86ee2afa059c3830db102961f383391bd2100c3e184bb03ea0ab4059929322aa137c08591550806063c5658bb3014a498c96e88b52376469c2d9843c855b12ec05984030f861e6c94991550d6e1c5434a86f917660ff409182128167100c25d81f5040a0ab464583ed29e621b447b923501663552156ce231916100c25d81f5081223dc3e1831f07da081438394f310da21cc91a88fd03e61e6c1f3929322aa1adc38a86f908560ab46884409840a13441e6838308110c7e20184bb03ea0b8c3e18205031e100c18f404587ce18cc99080448813335c0f584091bfd13bea6992e92a9510263b5840884a7094c1ae439f8e5e4882172c38b0a8507d60fa8de8855b1cf427b8736817b031c1a782a102d202f2136c13703c509ae0b781d084831eb4a6f423f8f8613ba0fac2e51b3104363918505095a1c0c30f879903b619041f9887d2036229c456839f04d609b444d92391002206c4248915228253840fa82ad00661aa43a1810d047e09041f242eb8ef20dbc0ac94d310b60baa296d3df25ad0b96296857105c915ce1b986ca8ae30b1c7128e2319ae0a6c6ff456996460da45b342e58a5a09ec38b94811c4a388c3e08c8b079e187c9d18f33124621dc1728cd7183a15a45d986971aaa54941b4914c8ad330741e783ed229a00fc1af83691a4e150c6aa42e5879e4e8c48f883f122e1e641f58267053e4bf4506807d015a0b946568d268ac7040400c455d811a008a2a1c2d7160114b6895852c8883036c220452d9c4609ec64587070c6649d4931924b256202b408e8d27244e383a28ac377262113ce319924b256213be94988af22a9134663983371855115694d8d2688134ffc20483eb168d086e3cb85730f21086610c821b00f909ee13d8b11036a0b2c58a8af1059229d454e84f3155d10de292851485db149417643a78702101a183c3eb00a509ee13d9135162109ee5888307074e09ec56c903b15560fac5768a990e16187c2a1427b96220c1c81d83a704f62b3c5468437154509ee5788b11060e0e9c3d08717153a0f3c9d1891f11fa20fc381903b0c4e1cbc55783eb053e1214793827a874f2c545788add074e1c1c54e43a7962e40ec54e8aaf07d614ec93a83fd015a0f3455792fd107621bc47d81f70b2e1342183c4ef16220c1c5768acf151e29a438283ed249e2adc1ef906714ca2ba40569437074e0e0453f430789de0c1c54c8a7115b20f3c1f692b7124621dc2968406860f2b742778307162229d43d0871708aa2a741f6861f01ea248c43b891f11fa07dc2ae84ff0e7915763d0936f0c3e03d448f88fd113e014caa48381001217542ae83df14ca02b448a8a808abb1e8455c871b157614143a991fc8a87014ca9a8ac1123e0f7c41f948914c910de95b891f11fa10da13dd2fd141a165c056827b03ce0f7c55c44ef89de2bc2296c381150d13be58b8a75162a2b7454e83ed24ea02b493183cd0e0e2bf42968ac520ce2c1c30d8915114621dc27784068a5b04741e6870706ee101c437883b109a1204545421786ee085a279cafd02ef14143208176889b0f7ca048131035a079a183cb11089a13cc183452b88220c141cb44f3962a0b243dc84f2860f11342958b1515ba2bc454e83070e0e49d40568925155d0c1e56e8af108be0f9c3cd9275015a2a7453a87070f1621b44378873246a20ec47e9519050655241328ae50a420c1c586945d159a10ac5628227151514ae58a8add058e2bc45578a8b295221cc47e865b15f911de8e091ef08ee3e52279c72f21fe1214557411989720462277c381151513a625586d509451346564836d15a111365888af1089a2c5458b82cb14ee02b43818a9d07aa4adc48f883f25fa0b24557444d96222b745788b15162e0f3c9d1892310ee4b3c55782c307da40ec53a44378b2e2b42210c77912150d960a9815116c50d361e689cc84571c1422e9373085901b602e801d1bc616b40368d7504160d341158d4102a60dac1f3863303ca0e7408e880c8457017400e8de300da0d346ba820b06ca08ac260856886cb017400e8de300da35d41a68365041616b431b8d0f07960dd409183c50982183426a43659726199c25086751a1e08ac260434d9aea082c2d686371bde13cc4bb406d80ba00746f186370b5a37b403682071726374c285834d1a82054c1b29067098237743bc86511186490a1b2c05d003a01b41038b93069a0b2c6388d0f07a235041b282d11bc618dc2d68ded1ba6142c2109263023a054c3bc84370ca217ac2bd88c5109a0bd41138c02886f1de41b288e10fb65542210cdef0b3e1864884434d9ba637b40d082cb059237bc63880d7197901b600e805d069a35040368de2869b007402e8421069a06845c9434d9bc60d3411584c101f2) (ReplayFast.packedGroup 6 0x1b45758b0915aa5144474887729522a0a333c6190c2a37ca317cb090c5e386a116c66717522dcc33a8b35289608b233ac54510de48e422e8bab221a08b6537822d0a162e5a333c2cd0c6b512c31a465ba21a18d602b801c8bdf07ec64b45378b6a19120fdc5ef0c6a14dc0fd46458c32117428991088a6f1e8428cc649027256ec06087bb0e490a2e925860302720e3c1eb83f505ae0a2c28c41fb8c6a17bc02181fb0a6e0824a21888b168a2d041468b428a6f0f7c8338339289614dc64f8c2504c632820fdc0430bde18d45a6863b0f4219243e2861907be04e4a2187ff289607ec38b83ed079e43ec1938c7b2b4a30a231ac5ef221a3372318c40f1685134630c8615199507ee59f863b03f5107630c841c83f7328c653954f064d010e02181fb0c62325c2688ca928a60e3c3c08cd30b562f3466d8c9d198e0dbc3bc850b234a46b4819919e8c6307ec2f7c5ef192d10063c09210868f1a3ca9041fb868e18c40fd84010596310a200cd171a561c8c285863928a6348c2d58bd90e7623e4480884309ca009406893d919c907ee318834724f61002099c123065204cc0fd94b7020918c61a3804319e918b6918806c8c1b1a1413b45fb90ba1e521a3c0e9068d17d66fc8e1d190a035c70f459b8b563582272c8bf114248cc32844bf8c5a34ba1a3c04309ca419c08a927b00da2bf45838b0d15e213042818347097e2c5a272cadd00ae01b2205c7231b010a7e31b829f0ca100462cd86311b4600440f343478c722c54242850b0e76240445f83470ca22b9427285ab0ece2c34a7f859a868f18e42838346853f16b42d18b0680870a7c0218c96853f010c20186490f8617d42058d17053e02f4279440b854a17d21b6c36d081517d602184011a2e4f1c2fa820b158917d631c83eb158a18bc696440180da2b1214fc09d0c72343c6918d2d017a140c62188d9053e16842d185a906be347c681813b0cf102f60b68fa9080204ac30080bc8087010c07485ef80ae107a2eeccbf1992332c1908c28808703a402145b98dda4862268c3fd09a1010e2dc912b008616e22e1c5030ca116e602b806d20ce2bc457e8b17051a2c1a2b8c5c30d150e8e31b83a280874f1c036801d15e22a7458a8b0d079a419c3839275160e02b42d18042885b38143918e2681d3492c65680c1016e03a220fc06d155d102e3bc89c4881318e42858324880b17042db8dbc83bb19240ee85e521dd0f961e785fa86f30f3454d42e98eaa1e4c4838909115248e4a85423387e644ca0fac82310ba54b20f8cd01027609aa0b5c3d126a208ca093c3d92971042e04881c9083d02963d58280805f08142024029824e49ec6cc8d270072389409392310052049c166802f06ea042c5ee402f8796388c64587050e8204740528407074a549401795290ae10296437883b109a120460e402f88125492014c0292462049a014c02906e63072014c0292a8a049c365816a805355141e5840b10de48e4883802f1c4600a4052402f805e049a014c1272a8a12ec1e58799081621bc0ed86cd10da48d447b81f103e63074645884d10761c1401482e882d705ac59b8c79040a07d20b5c1270c620f2c203886f109a20ec36583790e0a05ac1d682e886f330642b98378814b54e459b402984d200a2017c0a506e60f946064029890210b401780290ff105ae1e580c903c6047417a8481181a51240b58a8486f3382c1bc9449161d167e19482388ae3048c707443d8c3a0bb21f2d449150908cea81828083eb512454b4127983a08cc09382cb1915049e6938233024e0b1c6454127859a10f40fa80a500721f041f291b307ca07d405280390f82049ca1d91b6887b07d4052803919c60f2c21e886f2472167c2b88de88b3f00e471245718e06441caa68e0a846700e413c87172902167c16482331a4e00e413c94810e2e089c3dd9166846708cc9b2943b0ae1167e01c827929021c5c3e0859f22ce089c693459f954a485a2b8caa52425156e2398f9a8a870ed43fe447f801e002c0c6447388ee11cc23c8f8a86f336541028bae814b0de40528be682d705ac23f8205289a315a23fc543166d11ee006800b28510f961f281f4811f024c047802287cb063c1cd437986f20dfc67743b190d246e2120c18f08fd07f6292880329a5057e0ea81d1012a177208dd21508f503a609e85ff0bfa07fc0fe83bb01d20d3c0af811a833b52a41c08836807344ac01c412f9b6e074206cc2dd025e44e2069c0d901a60f920b5ccef040a2d62052c37517a900e671180a50592335c1378039014a06741d8838f183a3554a7b836f0dba4d8c81c403999ae322c052819d07620e3c137872f07ea0f6c4738c1d05ae09040b5858b0f362ecc2b88dff0072036c2cf8765202e156c7db80fb2a09156e16b83f5071e156c8ad459f85ae0fd41c7859f0ab7156c9a186fd046d167e8d5921304be09f47d080fd1fcd0ec664580a507b6167c20c87b10762324c5e482270e5e09bc8b443b1814a0f6c2cf84190f6206741c6872f04de3074693826707a2089c7558ead076235522bdc0950af5167e6458d27183a089c1bd872f04de46ac55291208af717640ec419d814a0b24052859f04de1cbc2bd8633278e0674833926324ea06842268131070e17840748c9900ea52dc2dc85e78202128a2dcc6ed15c648122cfc0a50592322c052927b0ae1)) (q (ReplayFast.packedGroup 6 0x81c83380570412367c62e8d750aee098c6c042078272012c833820703d60b8c324851900e20a2493d801d221e17842f5822485130fdc32541398272012c1048207221a2b720afc7070a22160c328413985c6443407ac2c900e1012e025944300d1012e17180f5017218dc2b6804303f61a2c09c95710cb6195447488770096556419d404b85c603d40218069017218dc34581391116196c2b695710caa237c91c804b0d7504e617180f5017201a4a5185ab02be0b8c07a81fb07e61a2c05c863700d2195414488df11d2056491c887702721d0417284bf0a8a1a5a0afc2e301ea02e42d582e300d2528c07a81fb07e602e42b686490512052409c815e86770cec5bc415f871e057a143cd9105e234d207ac069288601a417281390e821a2c07a84030c5e0a1c32487c50e2e43ecabe806902721d044378875247222fc35a82450b42174c32c860f0a2213e235ac65b2ae23dc47da40f58c5e0a1c34582c901ea2de226cc08d09b236da2d8c5b118e11a5e6269437189118be31785a100d20914ab7462f8d2e1a2c16486c70d6a18ba363c63b2aee195446f92391b3a11746cf46978c761a2c164869718b91a7e30c861518f91a5e63f8c8f07ca0c9a345d10d00d1115e2d584568d132e8c2d18ba88c9b142c6c046338b6e18be1e689028c5b35741908d628c5315f419086a68a2f361c1908d76884f16dc366433b96e2109c59642e18b6e304a153c5b71641097e7d291af04be4582143c0e900d102ee2db8d6a80d30b8c03482c70175088600e85ab0d1504b61fd824b0a2d03d6596869f16e102ee05d8057003a0884036858f050e18dcacf88df11d248e443b833b025a0b84153878b153603d4547433b94d229cc95b8a5e850f01b400e868b15d61a5c54a8b0b0c76259a110c057003a04b414340e784422c32058c831016102fe13980e7017d090e28e92fa80ab015412d88eb04850aee15d824b0675164e38189148aeb563c37a86c68aa711bc8ee4195832a164a273d3530a26141c57c42218ada1e049ae800083bb15b43c0935d0c92178488792108177419c05d40dd8446037404c40bb83ba02ec2b6822086f31c54ade861083bb192409687c2817702ec096c2e3059201a205dc575025a0de42ba86490f8a02ec0ee90ef1bf2147457b850b21c902ee171806906f215d432487c50bc21794314851d087e06143c290e51bf2181c2a980bb09cd15d6171833300d1154e31c850b1b1e03c4317437985c601a4199828681f309cc9d640718172010c034856d20ce443c32485e100e203e42a987bb14ea0d240c3837920f103e62b69067221e19242f0857500e2154c07c85eb830e1e04566859d82b241da2bac07114e9154e53a84ef84122b7220ec0db09dd01c6036927b0416081c02b805d16d901a603480b9008601c41c483f507ae1924a5e856d01f31e6c1c482d7059618cc11b927524c6545c05180f903f10a9e2a98aec80e302e42f780430ada1e040c3864920ce17848878221209e00042ba90cd22a21eec319844d00e21cbc153437982b22b32178d45d02b248d446e90912b3e17ac32682f086930f5c2ce43199746117459940f98d1a4fa2034c0b90bde010c07c83490c5a0c64833806906f22c4c58185a308390de606f83790b462bca1bcc41d160a16fc4748877073a0e04544406987d618dc32d8a7314da0f3c034431995b2299c56d831915a103e605c85ef00860d2407c86cf07e618dc2b682e106f2419c34443798c6e18542d192f1083a0de2344cb0516061a2454942e18c922b645468adb2b66144430c845d159e248447888bf05c2195207cc6cf20ce0fcca20923511ba21b407c85bf0c3255dc2a28c7c8d9f1b3c5338a5f14e229cc1f586888d9f1b3c833865a8d9f0ffc46f88e9247221dcaac8b77165a11745bc4349817215b4143c6490f860a1a112d06724f611441a4868a825b01b458640b9825a02e42f78043175a089410386cf28960f5c584906724f644ac57f8aeb092e2c2a367cbad040e1b3c28c8bad040e4434367ca95161249ec575817715e9089605c82cb0bde010c05c812d175a0fcc0ed83d70d9e12ec368838f221a1c5c3698c811c36099c3cc8139195a02b411246d3990a144438390df020232b2368c4bb00ba2c32367c0b9025a49ec6f14349961a0d246a8428791ae0882112d2b707aa1c2c112412d81720a1c1c7812c8d9b1704630412d825a04e465680b7018206b4065808d03a11b263ec845c8d8b02442ae46bd973e1c8c5db46bba21a1d2c5c8808b064e2e22167c5b717450a1e05c927b0039089648b891f00fa20fc1678225050d1ae62db89028553099c15440259032009235ac6190c2a3852359c5b718f91ac62db8c7e8d5f17046b246a79afe35dc2138c528d4b16dc599469f87aa4edc193469780da2c22345c06d14dd19e6a30922c8cef186430a8e1081531444054465b8c3218545d2422da5de002205cc043045a02e410582090cb62ea4537944311160f7c8868ba11716125c5d540b98c9219dc5bb8d8f040e2b6488680b88cef196c5b9820715aa510c44583df221a360c6b684971b21196e324865b01731f1405c410d81b6043205cc64907be419c19c801d025a32b412280c1035a174c223808d00121bb429180b88ceb15bc6c046359b024b7c28593d0845b010c2f7822d0c760b3431a80572896) (q (ReplayFast.packedGroup 6 0x98631b82ac847f1c5c5da87c50e0e4892103c373090102a604e959500be02a410392b1047e09846f1423f813a017c05492b102764e4411f9595009613741f6813b05120aec95b82631242168414a42bb87da4ac41e68d2d055b16ac51f4289a56237bc4768d0e84c74adc385891727f648d41af8678845b37b43828dee840f02a404e83cd00be012c324820704c6114411687bf0e36440c21c86b91c0d098e025805f0152130404e8207079a16ac4814207ab2a133cab8865511be081c4309263023a2eb45af89fb174d098670f82fd1bf108fe0568bb917264adc385891f113e44bc5cf420791be48e45dc92b7137612cc5a940a984120274aca805f0c9202a409d92b127221f0438b823f176e09842d085d9040d0986382920b0202193c900423f85122e42054c209013a017c11684cf0a6e248445f80a8845b017c0b440a9845a02a45d3422d899e2e3c3448263173502a6aca80a90ca2168c5d641f3809614620b0d5371871035e1f392930e1e0582030c7d10b7d017e0259449278e017cabb806101ae30cc6298c5b18aa441c49088bf081e316206bc061278e512402f9577013a4edc025851703e608b406b9107124222fc3148654845b2de42418d9a83e7017ca248061278e145c04e93b706720edc3a0812b019a0324025864901d613dc2a4842109fe3cc411f84fd17d6089c3e2909880c303343a0812b01920ce41db809d2892017c0308c55276e4f1c62d804b1866441c49088bf045a152407582cc82cb1d6c883931d0a95018603082cc81af33c406b8cea80c3017c04e93b706720edc1d98741025603349e380c9289203ac27b8549001213fc11f806109fa1b246c3406189fe03ac6cd8d8917d608b411388e3107223f439d871d058a08ec15d836304c1017e19c83b707921d0409580cd278e0324a24806100be18ec1f681f30d3e059422541f386720edc1e48741025603349e380c928920fb431d82ad0c32112c06880eb03e6204c91a923910da1e9c2a285dd0eb617ba156c3ed0c760bd420482ad0897152427f92f2881319dc33380df09a10bd602580eb09ee152427f8f310cf618545008d1d04db089c376909280bf01843a0811d278e512404e804b0cb6017c59589af1675017e04e9449278e196c0308339076e0f243a0812b023a0334064805f04da2e745da8409169509b6025831905ea1394490875b117e09b4a6e405f813a03ac27b854909fe017c5bf8b8106422e0a030c209278e512404e804b00c22cac59c8b3116762ccc31c850b0d4a01aa030c09d28924f1c104865b06720edc1e487410256047406680c90096157406880eb08960c6417a84e50eb60ddc03044e596b62d5406bc0d70bdd08b627f851d0459112e1048b9d176a2d2c31c850b07d61c8c22588472aba13922aec09d041213dc2a4800909fe017a17acba3172a035c5a2405f8cb6012c02f8319124222fc17a85b525de17c431c831d16a90bd63648ba280bf2e745ae8ba5164e18e4977822706e6237c474884d10ee017c17a4549a75a15740824319809611743d383190eb62d6a29bcbb708ba2ee228bcd890a2e315228cc99f18750596068948c81b3059406c432f8c760cba100cd730402329a27cc617040112fe5a9818116a9123e4768c64891b052433e44839afe535465344218c5a35921d3c09d16790d3e2f7856f19d50a7e37690e6848b0274122426d87d618c42dd42638c72170a122c04b16bd08fe0258ced19e633c429b8c32842f012c62141af895a06ba0dbc5a90c890276158809c82c70e9c32840d5823a0c7204ec0d5054a0274260829e81ab085c04e956f036e027434982a5047e035463a82451c0903560db861501aa010c04e8693054a058c281848d0ca2238c47e85971c4d08fe6388def1ba6035c6f641b781aa0a9404e81b719a5085e10b80d500860274152926327e249d408e812b016e0d3c09e8c990c2a364c6ba84211b01085e04e82a5042e08fc70a8c7f1bea3774ab78262842f0354021809d054a085c22b823f02c631d210bc26d01aa010c04e82a5047e1a4cab783eb0c2a120c10b80531c09085e30a82168907014c6f74421891e0e9e45c89fa84db035404e82a5047e06dc6608cb7051a33420dbccc7197a06dc66e423f88060a940b4c04b0c9208fa0b1cc8f091a31c206ac1850f0a03b42fe860702d2058c0d680d504da008a14fc29f1c110cee3ad94dc865f0ddc2a442258b56089214fc6370ada377463f956f02be384a10bc5030ca223a443b8216844b0d9c210422198fe37d470980d71c2907766cf8d930273168c19740c59b3e36046ce80d718b9012e02586150c2e089402b806d20ce2ba2025c22500ae007403681390096297c5388a6f044229a431b815e8097089402b82e300e20194324804b0f86089400e806d20ce07745864093818a14740498104844b03a41124245849e380a112c13920ce09141124289976a0a243838101240109162d082452ae10896112888b221a04e45dc8b930272120a144cbb50a222e4207ac3cd074d012e171804b01e907ee58a8b17153a18ac14f40b980da29d2025c2e30512012c09c838f05c60b2405c81fb0ada16842d49571248a025400441fb82722edc17182c9017218dc0fd81390676194447188fd0d7a1cea19dc50b173d0a261648042844b04e459e42078c8a002209cc04b0272) (ReplayFast.packedGroup 6 0x21c0458dd91bb636945ff408b808e19240fa83d924f61eec4738d40810f18ec93d95551a163434683845d0c8a245c48e8cf7115222ec04a843729a6047467095bb071a09aa040c05f008e49ec38b9555080602740c7804b16a6022c5c78b8917222e2c3ad8525063204e438280610c6e247408e820d00d622ecadd881f0c1e150405687e5012a08ac52a871b1f4d017e0239263023a49ec02f8de324f6377493d86150eae27ec46087df05fe300a02fc04b008e49ec6874047808e3174040804700be192404380a92562032c38b87c501ea43ea065c5ab0b8235b40658d5a8153021c040804700be0274ab5955709a605a4092863b03060bf4353408780be02a409d93910182021c065851a810f012c04e805f008e020405492b1010e559c09d939102c2195446f9239256e2de4679828701b205bc0d6808d03a617645f5937d04d9021eab38b6d19d235cc31d8086815302a43248081008e012c293871b0f8a440a054c169008e017cabf8081013a012c9319275023a02b40b58125015218ec32a88df113621840b98d87042a357a0b9c2bb1ac6339c38385110eae532a0b5c05f008e55fc040809d0096058432a88df109a21846c59263023a33d44fd875705fe2f920b4c081008e017c04e804b16da33a46b5863b07a20c9c0b48d728103011c02f809d009619240b987a101021c2c0ea81f101961c6c293816a83e300240f882452aad07c695b891f113e248445f870b05ee143446c85990c7602b46808b7083ab027402381730102075404a8161256e247c44f891710aa1c2c3d0805f00961c5c0f885a12ad604ec9c881d3015a05bc8978d3116de33ac4118d7883e31e8432487c50e16093c9058cf10bb21d5438d922483ab0584004859b2ad102060b9804700be02740258649010200240f88d6d019635ac2db81d483e30254025805f008e02745b68ce907aa089469781f11ad604ec9c885d902de074a0f8c6190c761a842d5937b123a1f6c48b88a90eaa076c3cc82ed0272149408e8d6909e215e40a481d106be086a0eacce90eaa1e846b887170f8a1c149058e0d2449020667480811ad105ce023805f009619240b981f103aa08fc065818303e508fe04e804703aa2de431d81f10c2e05cc02f804b0c920024357850d0ca2237c44d8861047e3624122c13b2722030428d423f99e614c421887570e3615042fc84cd099609f43df91d725ca45b20f9c7170f8a03d490585cd03e507560f88173008e017c04e92b124c649d4092811d015a075400442158c2e143432888df11361c1c8978d7683e3011c02f82631ae5046e3ab837b02360bfa0b9c17303e107d63ab836703e905ce025805f008e05cc32482891b221c5c3e280f50b56482c2ec81f38e36149c91241f18096027402f804702e600246cf92b124c649d408e80ad03ab0aec6c5417399d235cc6b692b124c655fc6b5811d0eae27ec46087df05fe2f8a0b0c6370c762dca07ac70b09b502a65b882bb16d5011e0b980a900be012c0b081f303aa03d4023861707da082431d81f111da1aca0f8c04b215e28fa07ac1d50c2e012c85782090c7603d443a88bf0cae195428685a108ae08fc24740f581ea075602590af07da082431d8c41064e0c3c61d923502764e44916814903aa30f417885ab1862194c06c835f035a02340f841f3986e23b4637416182e60fb4104863b0152017c95882450c2e05841e581f3024a109c51f41f387960fb4104863b08ae28fa0b0c05f015205cc95882450c2e498c93a80ad023a0fb4104863b009607cc61d821511be23a4092889b10c221dc61e92570e9e296c380912f02c109160258647186e31a430a82d8847f025409d857b03a60d7c2464215809630ec15d8c3482e702a41d340cb82764f140ea9391088602dc06540f587da0824a9b40a9855a012c17980a901ea1dec30b83cd077a08241bb93ff10ea22fc0c08e0081eb185c1e683bd0ef634a2054c2f3055a017c04e804b01520cac19792b71242248c45f88770302085458f40a985e60ab4054809d0096091407a823e82d71c5c8af40f5a56e2474427870b01ea07540b98b2106ee1d54113816a82e74adc48e884f052a0a3458f40f5a56e248c43b816702e605c42fb8393035a340438d82a716422d941f480f4854f4adc49088bf123e227c48e884f0e161d4c14a82f7054e00242e991a2847f091417982ad0152017c04e804b0c920d8c11f81d582761734294840d272207540e983b5016e02340854363813a0bcc12282ad0152017c025864902ce05c40d68d01047f2e9438d8757047d0cbe593821510ea22fc0c08b9c86572d7495b8921117e12fa189c313256d0bde28686170862126c2f984ca85e70ab430b80a9079a017c02592b105ee0494195832f05e614342818daa85e70fb4104863b05e50cbe30b82d88657185c1e6832b19f61704481432b8c2e18ca17bd26324ea02a4056811d25620ab402f809d024a2e9c17ac2bb1709049693192750406023495883870ba6049422c8143094d0aee30b850d086216d415d88df0ca217cc2f8832a8577226c430878c855b02a402f80470096027402f82891726082431d83cd2aaa0ab415d82d987da082419742bb91da376a156cd0d064e341a023c13b0b9a4f149c88047016e146c06582d8852b1d6c1e6822706e60bdc1d286ca8513017c131d2b102d1))))) (q (q (q (ReplayFast.packedGroup 6 0x99c113818100f629ca003c04900da2bc4024806d059600740258007042a0124036801d0596012c0038169024e14c455e8539015a040407980fd0422006464c842f286a01d423286ed09cd001e0b483f907b20b24165879b24ea498c0d083530202001c64c83c70d32028c14886850d1a1e0c52d83970dce15648fb406b80d60b1c0258049003a01b432480b90f0a04e434c806d02c605a400e81fb1619060693a80450ac504e616381230f0a0e44526816904622b1454e8a8b26f2089c8928019020249d43e0406b809201b40b2821b14ea012400e806d0272060410b8aeb15d22bbc31b85a302d201aa10bc049003a0856887804900da00741d18169042a2c5a0c0c04903020f2c036816300e2007493a93f106a602dc0ba83a302d22abc10b910f0ca1085e474887706c24c4209cc049003a01b40b6912b023a04e410b421baa9a0b3210bcad516162bfc1d485731505085603588d9152504e658b8139160d084658b83d314f61ccc54c4201a6ba2c320d9c06d162906060368adc8173012405c4161803a01b41d1816115fa140c00e806d161a1a8458b416580e2010c53140bb8176141c2858dc4817736cc2898e00816b141c2858cae80a732a433a8d9c80a3082458d4049808e0b2c0238049017a031c7d4944b058e0f8c89581e1254248c4309811d00a2014c31d80bb1b0e33c405a8d9a817718ec1a780bb06aa08046bf405396a22ddc5bc8b6d276e0d52028c0471f52184c91892a122560b1ca25804900a2014c0b283ed0366060427c8e01067637c20c0ccc519b233243e88180836732e46f58dd91b9e0a4c88341658bde342c27c8d1280a7014c1e583bd07da059406f8dd10676372a0b2ccbb196a153c65940538c7617bc06f8d15086a3412028c047018e0f8c0f0811d1f52184c895944b017a01240288b5b135e2ed2028c0471f52184c918912b058e512c05e81650796014c28881b307d60c94028825c8367011c95083e3043505962f78b5d04ea2d4a054c5ed03650126023864903ea085489580c71f52512c16383e303c24a84309811d02ca012410b863b0152361c6cd8d71220e1d6c09c89211b1e22fc24d8d630ba61f1438d857d241d02a631d81db008e44ac063944b058e4a847d4861307c60784024811d0176144405482112a4e245c490928b117e110427586508423144431d8d7f1b12122c22040a98a22329c65187990e06549c0548917123e227c24e8ca0817718ec3248d731ad61d6c09c82111ada356c2e987c50e3602ec907421783ea0854023912b25420f8c0b28b7909f62db2024cce916a233cc6788ced0bde33ac381863b03b614442568441114e226c91c80490fd5059602380c707c6078408e92a1058e512c895821503ea19241048217044a2ed45d18b8f0eb60b3c3e2871b02ca02a42628fea844b011c895944b058e4a841f1821704123ea4309805304360c1c5dc421b968a125c5a54053972219cc029421784122d4c5ad8b5d0bde0a6c5aa4215817a011a108c51309f907d6918804682cb18740b24055805601520f9c5b30d3900be1f6802e83e30f5c2c541ef80ca0f120eac61d086d06de30e915283671904351418387de0aa2008c3d9002105ce2d0847282d70f2c28a416990be09ea0b1c21104f505862c7827a82bf063c034407185c601c202ec4bb00b901b60c7806c813f1e7404f405f8e0e08b2023c0470e96017a092c637036d046e5dc8da51651032e113837b2235021e113932922c1017e02f808718fd02d61e98326810f021c025871b016a017c023927b0c921d5c38b87bb0b624892043c05f191a011c93a80ad24c6047405a927b00be31c435885110576021c6338125190902d602f82168153122403540878c2a18dc0b140838d7a2d32040c47f03a1017e02f85a1008e012c93d808301961c6c38b8127010216dc7088d1b18f6021a040c08100be16840238083019602a405a40cba4f613cc20c9263025649d40d68387012a075c03a85e6816b012c68f40a985c2369470a408b8a1637d2041c40500bd02062db805f8102017c023809d0096192493d83d905921c5c3dd88e7024e02a431d80b50106022c11391590ba61bb4065408b81163082041c3d10c921eec08d80950ba6482c9d09159010609f46008c1f03662f2a08dc6490f761bb461180cb844e458205ac6490f761c5c04e804b016a482c87d85d30012032c3228d2a819734a40658d0c815319243dd8b5f17262ee4385893d1651022e1278c028103020431d804700be012c93d926324ea0474056812501161304054815f1c260aec6e340a99bba36a408d8c02811749ec68f8d0f0576340a040c04700be027493d926324ea0474056812517260bd45d181ef0101021e6078755044e458a02fc1610c76022c02f861702d2021c46c8e1303b602a42928e1c810f05a40438e2682d3011c04382c902c218ec045805f0c2e1c1c288824f0ca2237c41d8cdd07a2099c611822705010586043805f013a56545dc824f176d022e025809d00be021c045863b009634ac065c24f1a5902a695b89170f3212f4189408b96ae18dc5ae824f16b5021e02f809d0096565404380811c3a498c08e86171c261d5c4fd88c10fbe0bfc61040879a56020630b815e80bf011c93d805f0096192438b8081010e34246ea8ddf1bc210943ad871b2711021e023927b0096) (ReplayFast.packedGroup 6 0x2edc70e82bd07ee0fd466d841d1aad09d62d083e10f661d3c3da87010c86173c337822f89fe3cb46be8d871ae2358c30d84312282227445d822f04df04740624007800e1152136c007287509ae003826e82f7001c0bd4039800e00e2131c0070ad10986003827a84bb001ca404259800e5492127c0071595093600394788493001ca484245800e262a11fc007168d08e60038a408463001c710422d800e379a115c0071b9908960038d528443001c6eb421d800e383a10dc0071c2d085e0038b8c842b001c5ba4211800e2eba106c00713a9082e0038d968413001c6b741fb800e36520fac007162107be0038b0e83bb001c62541bd800e32220dbc00718e506ce0038c6c8353001c62b41a1800e321a0bfc007178105f60038be682eb001c60d4173800e37f20b0c0071bf5057e0038d428273001c6034133800e3352092c007194903be0038de481cf001c70540e1800e2e6206fc0071761036e0038e2281b3001c6f440d79a0204ec06c85d7016e05bc36281d281a304ac0de81ac818b189ca0440bf996236a419b8db48177188c1964029800e00a205cd39f18cd02d63838b6c8163156c0b9847708ea471a054c0070e360ec204ec0071b85026e04d8c110eaa2f4204dc7530eae2f5a049c301080d023e30e81a081170b441b3884b104501ee3ab85a5241e07348dc4071a0161ca2036c63f03b61e6421e406b800e3892034c007176501863ab85a5068501760038c8a80a70a2c172405198f61c143818c688097001c6aa4049800e547a021c7050e06314201ac5250b4a0c72019c5a503a900860038cd6803b001c6cc40119af6001e01080070092004400e820b041229d4586807b00ae1d042cf817f162e2b1408e8b07159a0d840db40218092004400e820b041204e453a401d835200cc01083331b260074073806d246203240108033066606143038741023a012c3d08d9d0086317409282431acd00ce0d48007246200743d080c519510086024817d0021007603d81a91b3d004601a8051002200740af8d2b188634b41908d168023004400e806d0042100c1ba80530c9201443e0805d00662ee45db8619043e0b1c59e405d82461d049fe90b880a700cc00e802106ea00440298333174e2edc30a8535173d014e00e802106ea01b402880531c2638549188619043e31fa029c051003a063c887803300420f2c1ba84030c2a087470f8bb90c6e014c26a83e91ab101460b0801c8067007403680c900c2004431d802107960dd41f6805101a254249ff8875117e19f40a683510942100c0c7805d054619243e18069011e171432986590176035c415915525261b0c077874f0ab2157c126803280d3387451d8df880c3008400e863b06ea0f2c9ff8875117e25cc709808b2b5d00d6106801c806747247f280352026026c01980b10491014e00e85ad0ada01b40c780110c9202fc07681ef02ea1f0404985de804306a40298d9d00c234dc3268619003a00440348d93066600845bd4069803a01b431b95b324623172030c01d00a608746c5812303662dea029c01d00da06a406492751b3d010e6c581dd19e9007603d804900d22b140d4804900222c5c00e8add161a23b41998a74802306a4021806b00da00440298cd3278e167c030404380d601b400880530086336c6548cc7287e23a443b93c72462096418b812300c101ae0248011155d018600880530086337410e8ccc808f167c05c4011802201b493d8061008e18643d0801100da014c021806b066221d445f83ff0b3e48c42fa406ba4620312030c05300860044023821d0f4201b49188220808f011c008927b00d9011e008806d0c924f1c3e0842d2955004602980430022011c0038133065208e4586401180a6010c035800703ea2c1c0309107161a248c008887715ba15149188a9c80d7014c0039231013a01aa029c053173e01240388b5f14ea06a45bd8bb70cc20f2c0fd405380a6331c0248aaf0bde18ec00381a9195212840708cd310ea22fc4b98ccd011e02d45028cb080a706a402480710422085c029821501be001c1f9863b079603841ba887500a222fc06d8df91c06023c2b88db4811f032428e808e80a736742058d8100a6142c0544217809201c410b821501be0fcc31d83cb01c20dd443a8051117e036c4b98df4842b012410a42178352362c30a80528423084410b80df9a56037c68b42178092128410acb1501be2bf2108c1a90092367456e85ad0c690836918806c83f7142c24c4047a542011a047c243096a4a642e5843f0582023c24980ee8367165434041a9a4f6001a0d0c431062506069be8f3103c505a69e3912b09e5059648a8d8082c70fc418f4161a78e01b209cc0490266010c56282c7009504ce0998049162a2bf430c86370a161a82099c007009201aa073c04915b902e619c83b30e820324099407ba78e001a035d3c7162d00760d48b16800f0074164806d00922bc4024807100da2b140248161003a0b24024806d15e20124003912b00da107c0d98afd02ee2a7200ec04900da01ac56e804900da001c00e8b0d00d22b141e58af10c2e0fb4130406b809201b42778007809201b453a806b05920124035806d02ca00741d18007017201ec57840b98342039a03dcb1506aa2c5a003c06d009201ac20182cb0592012c0b2820d103a4a240038a6914c229c452f8a5d0a22)) (q (ReplayFast.packedGroup 6 0x4c408a8271054217f407184d7049e0094a5b94e9236e462c0828faf23da0c541888523245245a423286ab04b612420abc42d19b9054e2ff8dbe826745ac49c411f87062fb2078d051032640ba077c0ef212a1aa484540ef8d5a1aac86240e78742305a06ad191233613147f040d186ca053c5c5404ba26a012a05dd2af0d1e1a3400a80170a5d024e9a9809308ea119c7c840939f1611bc8de408f821a0822036d5610a7d012ea258028808f180440440378c4615448d8860722e500b630093a4804b00b49c5401f81b6009400f8047040a37b479685211b1e358c8338627226a190c6c3866d18b204a42de80f51b3e1d4c1174025803e081402380370692355c0a782c90096086c60a8ccf226a37dc2648c81004a08ca025d067003e081402380370592012c31380da809737b493c8fa9015a48f401c81e10266039c12e81a10c3e099ca77403783f6363c313923c803f08146ce841903d6063c023804b0f72007c6ab814f1c3a01b479683710c86189c177844d006e161c033800914161bb44db406d86e244d438b805f20e1007e1eb838905ae0b24165801f20ce417453b806d03f2028c3be401f85960f5c16b83891e5a190c980806d003e09542b0858905dd007e32182cb05920b5c1c483f5292e095c00f80150c4e0bbc01b857f00b608dc2b3861080db1a0ca424047840a37b4023804b1b3a01b48338e1280db1ee42d38e2720ba44d408e81d51176247495b8c8c808f08148338e13008e36740f090672246189c0948e26808f37b430f87990c7e08140ed804703f6031408e8d7d095a1d4c71d40479bda0d246ab861f0f3218fc0ed81fd095a380a01ac051012601b40f782610a3e4f1c023803514e101b6028806d011e0ac4108408f80da014420185d705624ac4a24954d20ce34045cd8bb526de2e3c59c8d2b015a13fc0d7406d81260144958803480a3036c028806d0b42024c20180bb0bb6384c047927524c603445db408f8a4a024c0548d2b226a035404790f31aae0db4713408f96722e045da808f171d0356152874101aa2ed205dc26114e21e24045d3c70f7901b602880db0126100c5db879f0f7a49d493180d10175014604981db0c7e01b401a80a9278e498c695811d1bda384c1bb83cb0a4a1d5c30d8e0324ae12b445b88c110ca1f7c1d782f8806b389c036863f07da07ac20180a91a560ddc077803501ae175c6ab936f02b21de442c852106b60ba201ad13508060f3c6958377006a0fb436583ed00a2493a01acd2b0eaa147c19c94490e824dbc1da83b30e3604740e585db039a070401a808b1f0a36e48ce8d5708de0d5c48c919681df02a4695840304c2147c3a0936f023a00d45818557283a1c0492740a9a79201ee02b826080db18fc0ed81ef007208c43cc83cf00da492c44594430c2603bc07382ed095a0582036c03904620f3c20187c5047234ac1bb875501e2039c054871b0a4a169401a89c50c3a50dc08f806d00f6483c3ba8777123a1d040e388bb01de42142a084b1095e055c21940f1807208c41f694492a9a03bc9dd81a08127024c078803904221b0411840f1812644d40789263023a02cc5db40f1976e0f944e6409381e205ec04983fd0a75024e0498d5702a60dac2d98e130ef2419c69585fb11a505ee20187bd070616cc078818f0ada100c0f181a71aae1de490891bb072a065c833817a834f15b40d3879e83c715b43c083fd13a20d2c8d381a7832e048c0bd40f18126063c2b6840301ce00e413d87c520ce048c1188d2b1aae0e543aa81a68127036c04983fd077e14ec69586871c4d024e2928d5701e244d464683cd06d6380c31e809303e5078601c8230834f1de48dd8747237102f632185d10681012e01c87ba807700a401c81ad007609ac16382c90f82015c0f3404183ea017400e81a7009500ee0098039035a1f0401d872f00ae148c0f09202807700ec01c87c1035a06143c283330bfa244c8f680411f5e03f42b581e2808311c4237920d243240cc901403b858e1e140c286070bfa49a401c87c1017a06b493881ff00ce499c04b8041007613b429181e123f107fe3c281850b2200e43e080bd035a07fc7bb80570a4507fe19985e4817b057405e83f900721eec80a8028817b06b40ae80390f8202f415281e784ba1c5c291920103c31424287822a836b1c8c6a441ad82ba02720d5c671068a19aa05dc0bb04c1069e38283d507d20dac8a6415d802605720c4d2750f7905ee29085e282bb40ec89a82cc82b700e40de41438286118a010c2c90041028e34a80a305bd04f634194fa822f045c616870b1971045e3828703184d043e191810f034e3d32087c1ab2046407a02fc5b100be043c6f640e586062cbc3828b908027004c0da8115005103060d890b48027045c00980e51931004e00980b701820b2c93d81b5027a0394a6c85fd1b460444a74818900e6040401c82c90e5e09b412e87172032460c8fd91e709ea05ec0af40e581e6004e1fc83d903c2079c2fe94d903fe039400981371499045e0da83d905ce045c0f081e70bfa5364072815d0051045e17382c907f203040d680c7016e056c08b82dd04ee1a54346877d04a5045e1fc83d904fa53640ff811700260f1c3018da284fb0fe41ec85fd0c124acc6d1427b870600720e1c50502e5042e0e1810a84eb0f3c8a6412984ea36747098e030252) (q (ReplayFast.packedGroup 6 0x48f41ed804711ae178c1c79015077602fc049941909be004c7b48bcc80d7019c00382c90022040c28f865d0cc61c5c26f879b07b602bc35b87150d2a1be437b806b0692235c1288bcd0c22160403d8f6928560c24076812f04c101ee208830480d70044003851f0e2e02bc35b87150dee019c3cd865d0a9a22ba033d123000d012608b81968063001c0088e0318ea00c468b8e0318161bb46d28e05024602bc2ea852c8063001c1648c0b02ba020c00881f11a9240d411e86ed06de00e43dc8419006253f48b840398a421a6c31085d51bf20bac6fa40319c0a1c1463a40299f2a131c7a0402180fe3e92009cf2f0cfe5094429400780d600440cd803904ba05dc38b80070042019a003c2a3024a00a4009803100d6001c10a80e90091001e018800701a2098a003c011033600c403581770c3a036c0358039000e039412682748063066c01c80110e2e097400981770062367c033c5310f8a1d4c9129513242d00c60098011033600e412e80db006205dc1f68067045a08940ba836903ee21cc47e81c30e79019e0f5853100720924047403183d6004c0cd81770a6200e400881a902b607740bf8369011d004e00980110072066c06d800700ce00840188245036605fc08681b6806300840bb80110072066c06d825d000e019c30e83d50f52245c42180cf0272008413380db0c3a0f543d4891f107e23bc506803103b61e641f9891700fa210c067821900f64cc438f872102be060c16982d501a5019e01081bd045a019c06f41a1a00a40d4a3780928017002c048820e8337015c014417782ee08720cbc717242d04960ac8029007204920bbd0670051054e38b871b0076026c903413381d6071207fc13302ed030e28f867101861814311817712721eb42b2916a8097065c0e4862703ca0ed493081cf01fe02dc0a9804a832f065c1c58028832f065c1c78028832f0e4c07e8cac810b119404240018a1200020cac5010001064e23a8000831716bc000418588e200020bec46f000105ee235800082f311a4000406988ce0002009c01300d105de28f93bc82e7187c2c9415d82ba001a0b6c00b055d00f63139261007a49220b0c1cb039e1362047c08f049a49740b0416b903208ca0b0c0db129e0974211822082b3004416640598f6a01643d7406782ee05ca031c6950dee018a020c067008105160ec818b04c1025e305829d0b1a0d72007c00f002e025a052c5d5274e156400093b50149038607080b08263020c0a884c882470a5c01c40b1816212ac00041158a1e0002085c4c7291502fe797914680ff01fc00040258952009400040b981aa3f6c2618fdc812712940498000813b15d4000408788620002004c5c70003002493d8000801300246e34053870a543a00dc1792a5d00060008d66801300040d680091ace2e1416480be8003000465881ad170a014c6da87f1132a042a000c11502160f3413c8053013a000432181231b921e6c31281311b8e02e400d93bf15ca1e2c43783e724c60bbc41d811d24ea4c0404380ad1b7a0a1491382650856340a098c123278e3722091cdc700b602740008643022a0fb40858053058654e4a3a8da91a0636f496483df028a17240f44115813a40ec5c2410f85060a1401582690faa1052050c6430ba206aa043cd3d000202742e48dbd0142340c3ab812106160f2c04389e11b920d444268b8510de117c0b58cb08143028400081150011028669e8371073a34f41b885a1013a02845c2814f10e2202c13781b88143045400040878be217a40908299066900060008053835a0022000c001013a189c6e080a11ace004c6d18009170a0474087809d0c4e014c0088d0303022fec376808718cd043e57282c917f632c41c2954281432fec04e86271b82043c1f380a1170a048c57291352496035c9e3926318ce340c6de8da9023a1d5c30d89fb22ae0bfa091d4e30165043e6e0809d1b92043c00490f3077e2b946818687024636f2087cdc11b9202741c08403021e2e1400090f30142189c1df83e31a0606041cd926d18cd043e1e7809d07da1afc31f925f15ca19f46de815901ae34f2085c01118cd03b6191810f03360652052d0432082119c81f40018f02029400040d9a076034600380da814b37043bc8d3c80f708a43ac87090149017602e8d2a80931e8408a906700f609042f087bf00921002047c3cf07aa06a2025c08d02150096012804b011d019606883651a7d01763aa87571c2101061868096807700ec0208bc5180101063828703177900ee6f68bc30e16307a00ed21923f21cd490b40078052004400380130072015c12e87170f8209b41cf4007800e004402e4007802600740c28607007601ac38283d504f203b406c87a9124621dc02093d901d2096400384068083004c03580650081036630e861f043a0364064824280cb0194014406b807201aa092c7bb0691038e8d49199098e3f7a070c6e709d21bb2063cf432022096c804408f811e3e6a00cc01922ee3e52047c025009611b47c8404b88f2154a012cf9523de11c48ec4011858e0b2c89a8039002209b439787c121fd004689a802907ba00e402582c70596009419c8261011e00440be408f840a038411f80df04220a6c10b4011802207ec106820b024a023c10a4025a26a0b2c01c82c704da1cbc3e08f3900520f74025827900ae53047d480c702da) (ReplayFast.packedGroup 6 0x3600382610016190c2e8815900ce1484081810101f6075c0b8816700f6003413981330c1612dc026806b058a0ecc532407b82ce05c401185d1026e051203bc0a9000d01ae15f8547026a1ca2033c00b0142001a02fc00b1b39014e00587bc8097002c5f640478016004462e404381aa042c05c4041800204546b4403f8976045403f8f97211a3e5201cc00b0022367c0218c590e0a03d46f6403187361bb47bf402980523e7a010c17923c1006600c8a75003b002c06c8158803300640088a9c8033002c56e8019162e0fb40058add151609840fa80c901520554562811d162a1c1401f886f107621341034019a78e0982009c6691f49002e00c80530042004c93d800b000e00c46ee8053003249ec00e8013004236948338d0e80631d4c30e806b020d008600c805300261c141ea800b000e4e8c48f883f0061004e93d801118e2014c009801124f61c5c00c800b000e0b2438183d914ca04043978c750e461db200ec013002249ec01d80190016001c00e802107aa00c603592fc804320fc48f92b7180500760088bc68033004c0088c8f0016014c0ae8013003205247028bb902d6033a00cd27b0032004c0088717003a001c20c8413082e014c0ae800b191e2ee4611805f07e62994033873701fa3dac47c823b10860aaa00ec0130592055a00cc01300a6002c00c87231c09006600c82c90e5d0066009800700322c5c4f685b88033001c00980530022006408180fd0ce2011c2dc849f092a214c38b801c8033420c87f81991f5d004e00382c90f3618941ed80af27521ee439786b7007200840208013024602642ea829100620064208808e8063001c00985210f72188401080390592014c0ae800b0e4604c4018907c8027010401080390026001c164872f0f721894029815d0dda01fc7d08f511ec2020c09881ed247a03ec7a14041804200e400387b900264ea405786b705921cbc1ed86250f36014c0ae8011020603f4a11923d0ce2011c9d38853056e137c38a95b10df2022403d80771429008601c818f000e1ee4057862500a605740088021020603f491e8671008e061c02093a7069217544298a14804300e40c780070f724ea405786b705921cbc1ed879b00a60574008802100fa14843108123013217540c3829107ea028c10940218072063c00387b9275202bc1ed805302ba002c16480110e4600c401085210c42048c2ea8187014e02fa010c01300a6002c0038723006200e43dc80208073004c00382c90e5e014c005804b0072027c376807d090a488c05e8781036a4e2c264823d0ef245fa04fc039000e1ee49d480af07b6014c0ae85210c42048c2ed85d504c2029c0c3407d815e1bb47d0807d0682481432181851226478a03ed5c723c605f40bd91f52396147ca0840398096004c029800b0592001c01c807c8097004c00382c90f724ea40578011020603f4a118671008e4e9c42982b709be0984ad8804b011100e63dc815d0e46020c2429223017a1e040da84c900720bac0c5859d0bae37d203ec0070f72004c164872f275202bc1ed86250f3601f491e8671013e02642ed85d50522138c13080a703421e04100852b03bd027e3768fa123ea064c0be91cb23c64f0c957407d800e0b2439787b90a4216e2009c0071e5a004a00cc1b101823d8c0cf90528027006400387b90c4a014c0ae800b002248f493d8013142a0d2404f4013800e4ea4008927b056e1ee43388625247a0b2439780af00a605742ea85550bae01f4009407780ee029204fcb2917c2302c0b18c16803300445e38007003229da04cca77000d023e03d809f0edd006600387b9275202bc35b82c907b618943cd805302ba004407980fd02020a44a128671011e104403d809f078e1dbc2ea85d70dda0e5c270833d126a0064063907d000207b4598408fa84a106c1fa808f0dda0ad40d08f68811f50942ea84e303420262033c0b7000e41741648011024e3edc306800480a7019c713927b000e00443dc80532245019e93d8ded0016001c03382670e160f5495b891f107e0a14035c0ad14ed019e0088c8c80a736ec312840302522852009c4df282a116c049400b8592336c003800b0f720b240098cdc809301fc7cd4013800e0b240088c2f179a0f546d28c9720ce02a40298ccc80170b24009800b0f420044024843b027a4d343be8cdb243a30bc5e68cd31b4a1de464b83491939012602480070a3e011c164872f00ce19fca01801d19b50126009800b0f42019c00382c900221c5c08b804902ba43ec6178bcd1b4a485c64b86ed093e0d242ed8fab030e09840cc908080930b2466d401380161e8403382c90022001c32185cf0aa21bb4024400b800e0b2400593a919b9002e008800b24f60ada005c2c919b6019c00382c90022057400983db015e002c29086210bb6175403580bf014e2abc098808e814f001c02386b7059200441a4876f01460b7c42980a72636041205fc261142a04c41a4808f830e41f2035c2c9262d004e1648cdc8017001c164806b0852011c0ae806700221894057923d0e5e1adc5e6801301fa03dc39593a710a61c5437c80ab0016175c03ec0a504c2010403bd07d032204c4878400b800e02bc1ed82c9002228542f1834900f6002c0b0401385920574003806b179a02bc03380110026401404982b50aaa11ec91f401380264e0c03b40138c4a)))) (q (q (ReplayFast.packedGroup 6 0x4ad400385cf0006004c01440198002001c2e485cf00324ad4222905901c637b200cc0070b9e006c00c90ad215201a485888b12155006600d80070b9e3d6400c90ac8037000400385c90b9e000c008801f003603f40168dec803f007c6f680fd002200b60218021a4ea1c5a00fc003031e00740058ded005a2ddc6c3801f010e008434c8f79033241b2016c01d000606541028b9a804b2fa41028b248003002c000815880373dec8c6819902f641bc2c391928033064c854401380264374078817d0b0e433a009c1a50332410c812817d0b0e4102000c00100060e1400385cf0dda000c000807f002600642e4800b0036003c0208f94801f000c0c7800f000d006e00385cf0002000c03f85c90035006600385cf0002000c03f85c906fe006400dc003031e002c02b87410062051c16d4019800e173c001800100fe0dfc2e4818f00160064018800f81fa003c01e40198006001c2e786ed00020dfc03f818f001600641cc8f7f01fa4bb200cc0070b92000c2e786ed000201fc009805b031e03140a083df25da005c505801b0a6603f404989190259004e00381030025000600385cf0dda0044000851f020219a493a807a8003012c00a80070b9e1bb42e48003031e0074005800121ba4664102839b174e015c5058b1d010e4702000c0070b9e1724001801d022a000458f8c0517fa08141f693c728ea302200bc62708990056001800b023d00361c18002800b0014001800d002a0d3402f4005802e000c0068015069a001400385b3031e002c0088025278e49d49318045020203f408e839b1aea2fb43838061007e00640654025802a005c001800d069a16cc0058a791b3d00662ea8d8a802f002c0028003001a00541a68cf4802b003400280030016004400a8c33040a0e0ca569590802b000c006837d008e0f2c35f400d800a005401a801d00222d7c59e811b0022007459e8b5f00060e0c0038627031e002c9e3927507ce498c0228017015a0474946874f0f6e0e6c59484df269a54fa002c01d001600345bd801d000e0034833805100ae2e9c00292ed015a2e4c30d8b9f0a0a245417d873c801b001400392ed015a031408e906700ae000c00580b3001a367c00c8753006618748434019801600446b58c551b0e0f549d1891f113e05cc6bb400d8006001c062811d0166419c0058d8b00ae35d430d85251b3a0e1c0a8863f000a4bb407e8101015a189c1ef85b3001a1edc00c8093089e15e46c089f5118900660088057056d00366c5861b1b3a04743a79257117a227c0b24005a0ce015c00e800b002200140068051002f2cf43838b92800b001c062811d00ae000c0058011016631746ce87071ae9000e00580030116001c00280190bae176c001851f019a032401b40058032001c0548004802b00740058b7a800b001c00186230a3e4efc0058005012a05b40ac8741019204ac07584f6800b1bb4003851f0ce2002c00280f701fa0244046815901fe03e408480c30f79001600386230a3e4efc00580252552244c2c281d702b200541c9400384c2000c00b8004802b423c98c89130781001600a800524ea008e00580071b5e4dba002c005000e002c08080f302de074c101828f02b2050c9b74015800a001c06b800b002a148402680b0802b001c313800b078602c404e810101f64aa45328159076a0ecc1db83b9058a442c98c80150c86025c37d4005800e03dc07e8103012202345328005005a008c1db80aa802f01dc001800704c2002c00885db0ba200e408181010cd2198c0ac86ed00d6060493a8a6524c21c5c1da81cd00b2005c12f803a8073001c130800300720984001806700c6001c2ed806b0dda024a035c0070bae176c1e14067800e189c2ed85d108c2019c0e681e5211e150a033c0070bb61744230908f06b1018e00380fd0396498202cc3fb08c241ec9b44039838205bc9304003800e000c054800b0725008638d80110e2e002c01c852700e9005e7d591eb02f64752006cb2d016a2dda002c12b24c1000e130800301fa001400681cb24c2001a006c00b02064dbc003400581fa49d2001c00d04c20074001847f026e0742001c021000e09842ed86ed003a00342eb806700d6024c3318669000a005c00184530dc201b2001c01104c2003400380210bb6175c03586ed003a019c04986690cc6001400b87170f02037400140178dda0074033809301f6002c0ac8011002e114c02c93b31ed21e0407391e5239a05ec7d140598f6a1ebc1d983b707c201c416240178d1e1a0c26f8058800b001c2ed86ed003a175c03380930cd2005c03981d102d21e0437680110e2e001412f80038076039c00140058016056415982b900220014acd4017800e176c376801d0bae019c04986630cd2197407d805b002201e400b822300f5005e00a807d00c6005c00a84b906f101f63da87af07c2402c08c407b8e2e00ec90b406b800e098401085db001a2ad41308007001a00842ed85d700d6118437680070022116c3418235015206fc7b483470136486a035c261001a008400385db00b6175c32f866500d501d68e88fa7032647f2035c0bb08b5019e22392c10101008613081d7001a00740a28111031a01cc03a800704c2051400886270152060409d80670dda0f0c0128f69020249d438b871b0076026c0a9802123a1019e003800b0a42128c026c38726dd) (ReplayFast.packedGroup 4 0x5469580070c4e00040028003031e002c0088159075606045e980131a421e6c93a926307ce54341cd80fd022649fc3fb4015801e006c1f68003040a001c31380090b4200040c7800b002204841ba853d10de21c441d884d10c2202c0dc81bb029a06042f1839b0a4242b4844802b044e02143f1824708924a2434883ad027e5462007c001000a00446424009802a000c004800f00320a7a007c015000a000400580030012003c376804917c9006600182050002001400e8bac802b006407e80070a42002c00a4019800e148400c8023278e068c1c380e0803f0004002800b1b25006e00080051c11006600385210ce2001c29080b10032002c06483870f7900660058007002b49d49b740138c3a087a000c001000e190c005862705de19b408081888003001c009810125da001c2e785c90002004c08181010032147c00a8ded0006063c00e800b000e0094607839b0786021c8544019802a000c0c7800b000e01fc976927507361c6c02e8f848027001c009800b0c86188c045866e802b005400140138006004c00ac3850029004e00385c90b9e003c00385cf0022006484680130126001c00887170c4a173c02d806f0041006600c801b000e190c31380530cdd006e001818f001655e41cd4013800237b400385cf0b9211147ec90590636)) (q (ReplayFast.packedGroup 3 0x419c00f800d015a000c0c7800b002200240008005182d0026113839b1f71001e00280010016364c00e800500022eb4003800f25da03f40798101015a0f7c00b86272812015c1f68003040a00242d08001000a063c00e800b0022178c0068013190231ac5df82c3033a320c3a7879b070e296c15b94252162009c049401382b2047410285a1079a00bc43788711076202c0dc81bb0292052c0a78013182a353c12587f500f20c442438934802705241e682a3009e0b8c009824b0fea04b403c8311062a573419f848708fa03bc132827f00aa428a009c18f073201944e090ad1fe21c1c282810e801f000c102801b001e) (q (ReplayFast.packedGroup 2 0x321400f8001000a000c00e800f003e0034003906700020014691800b003e0e74437923900120004002801d00261e945d540138016002400f83ed0002001470f9539003d002e00080051c390026000800500223214000801d003e0014001800b0012003e1028bac8017001c8338001000a348a004c00724ea) (ReplayFast.packedGroup 0 0x88001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33685 : (runProg 6 (evenMask 217) (s33685,get4 s33685 0) p33685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h52 h60 h63 h64 h72 h78 h80 h84 h88 h103 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3410,Z7085,(R u1 Z3 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z4593,(R Z7811 u64 64),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1604 u127 127),(R Z5388 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2315 109),(R (R Z5833 u103 103) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3639,(R Z7391 u64 64),(R Z162 u8 8)⟩,⟨(R Z1117 u24 24),(R (R Z4944 u84 84) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,(R Z5495 u120 120),Z1848,Z1848⟩,⟨(R u49 Z2505 49),(R Z6295 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3831,(R Z7486 u80 80),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1335,Z5037,Z1335,Z1335⟩,⟨Z2031,Z5615,Z2031,Z2031⟩,⟨Z2734,(R Z6600 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z558,Z4327,(R (R Z7622 u52 52) u64 64),Z558⟩,⟨(R u60 Z1431 60),(R Z5273 u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2219,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2219,Z2219⟩,⟨(R (R Z3048 u124 124) u127 127),Z6834,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,Z7174,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4636 u103 103) u120 120),(R Z7845 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2356 109),(R Z5864 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,(R Z7416 u80 80),(R u65 Z221 65)⟩,⟨Z1146,Z4967,Z1146,Z1146⟩,⟨Z1865,(R Z5534 u103 103),Z1865,Z1865⟩,⟨Z2522,(R Z6344 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z475,Z3878,Z7518,Z475⟩,⟨Z1357,(R Z5201 u84 84),Z1357,Z1357⟩,⟨(R u72 Z2074 72),Z5641,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2794,(R Z6664 u52 52),Z2794,Z2794⟩⟩,⟨⟨Z574,(R Z4390 u103 103),(R Z7711 u64 64),Z574⟩,⟨(R u29 Z1471 29),Z5292,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2242,(R Z5753 u103 103),Z2242,Z2242⟩,⟨Z3158,(R Z6870 u52 52),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R Z7259 u52 52),(R u65 Z65 65)⟩,⟨Z943,(R Z4693 u120 120),Z943,Z943⟩,⟨Z1751,Z5441,Z1751,Z1751⟩,⟨(R u45 Z2397 45),Z6036,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3715,(R (R Z7447 u52 52) u80 80),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u88 Z1184 88),(R Z4987 u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1935,(R Z5560 u103 103),Z1935,Z1935⟩,⟨(R u113 Z2558 113),Z6440,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z502 78),Z4115,Z7536,(R u78 Z502 78)⟩,⟨Z1391,Z5226,Z1391,Z1391⟩,⟨Z2157,(R (R Z5679 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u49 Z2895 49),(R Z6725 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z595,Z4489,(R Z7742 u52 52),Z595⟩,⟨(R u93 Z1493 93),(R Z5322 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2259 60),(R (R Z5778 u63 63) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z6940 u52 52) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z7312,(R u1 Z103 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4923,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1815,Z5466,Z1815,Z1815⟩,⟨Z2469,Z6156,Z2469,Z2469⟩⟩,⟨⟨(R Z323 u8 8),Z3760,(R Z7464 u80 80),(R Z323 u8 8)⟩,⟨Z1304,Z5015,Z1304,Z1304⟩,⟨Z1963,Z5589,Z1963,Z1963⟩,⟨(R u113 Z2616 113),Z6541,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z537,(R (R Z4251 u63 63) u127 127),(R (R Z7556 u52 52) u64 64),Z537⟩,⟨Z1414,Z5247,Z1414,Z1414⟩,⟨Z2183,Z5711,Z2183,Z2183⟩,⟨Z2982,(R (R Z6787 u52 52) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4552 u63 63) u127 127),(R Z7782 u52 52),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z5362 u63 63) u84 84) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2291 u124 124),Z5805,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3351,Z6987,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R Z7089 u52 52),(R u1 Z18 1)⟩,⟨Z787,Z4603,Z7825,Z787⟩,⟨(R Z1629 u64 64),(R (R Z5395 u84 84) u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u109 Z2320 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3645,(R Z7400 u80 80),(R Z166 u8 8)⟩,⟨(R Z1121 u24 24),(R Z4950 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1853,Z5501,Z1853,Z1853⟩,⟨(R u113 Z2509 113),(R Z6312 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3859,Z7492,(R u1 Z408 1)⟩,⟨Z1342,(R Z5043 u120 120),Z1342,Z1342⟩,⟨Z2036,Z5619,Z2036,Z2036⟩,⟨Z2752,Z6616,Z2752,Z2752⟩⟩,⟨⟨Z562,Z4343,Z7628,Z562⟩,⟨Z1440,Z5278,Z1440,Z1440⟩,⟨Z2225,Z5736,Z2225,Z2225⟩,⟨(R u60 Z3055 60),Z6839,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R Z7191 u80 80),(R u1 Z37 1)⟩,⟨Z896,(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7850 u64 64),Z896⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5424,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2360 109),Z5956,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R Z7434 u80 80),(R u65 Z233 65)⟩,⟨(R Z1169 u24 24),Z4973,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1869,(R (R Z5541 u63 63) u127 127),Z1869,Z1869⟩,⟨(R u49 Z2530 49),Z6384,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z485 u14 14),Z4056,Z7523,(R Z485 u14 14)⟩,⟨Z1362,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1362,Z1362⟩,⟨(R u109 Z2110 109),(R Z5648 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6676,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z578,Z4427,(R Z7718 u52 52),Z578⟩,⟨(R u29 Z1475 29),(R Z5299 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,(R (R Z5760 u63 63) u127 127),Z2247,Z2247⟩,⟨(R Z3182 u64 64),Z6876,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3543,(R Z7296 u80 80),(R u65 Z69 65)⟩,⟨Z962,(R (R Z4707 u63 63) u127 127),Z962,Z962⟩,⟨Z1761,Z5447,Z1761,Z1761⟩,⟨Z2435,Z6068,Z2435,Z2435⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3721,(R (R Z7452 u64 64) u80 80),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z4994 u103 103),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1943,(R Z5568 u120 120),Z1943,Z1943⟩,⟨(R u49 Z2588 49),Z6504,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z512,Z4195,Z7541,Z512⟩,⟨Z1395,(R Z5231 u120 120),Z1395,Z1395⟩,⟨Z2161,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2161,Z2161⟩,⟨(R u113 Z2927 113),Z6753,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z605,(R (R Z4511 u63 63) u127 127),(R Z7753 u64 64),Z605⟩,⟨Z1500,(R Z5335 u84 84),Z1500,Z1500⟩,⟨Z2269,(R (R Z5788 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3318,Z6948,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,Z7316,(R u65 Z117 65)⟩,⟨(R u29 Z1050 29),Z4928,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1820,Z5474,Z1820,Z1820⟩,⟨Z2478,Z6204,Z2478,Z2478⟩⟩,⟨⟨(R u72 Z331 72),Z3764,(R Z7469 u80 80),(R u72 Z331 72)⟩,⟨Z1316,Z5022,Z1316,Z1316⟩,⟨Z1973,Z5599,Z1973,Z1973⟩,⟨(R (R Z2677 u84 84) u120 120),Z6552,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z543,(R Z4258 u84 84),(R Z7563 u64 64),Z543⟩,⟨Z1418,(R (R Z5257 u63 63) u127 127),Z1418,Z1418⟩,⟨Z2187,(R Z5717 u103 103),Z2187,Z2187⟩,⟨(R Z2993 u124 124),(R Z6800 u52 52),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4558 u103 103),Z7789,(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1554 29),(R (R Z5369 u84 84) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2297 45),(R (R Z5810 u63 63) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3359,Z7029,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R Z7101 u52 52),(R u65 Z22 65)⟩,⟨(R Z802 u8 8),Z4615,(R Z7832 u64 64),(R Z802 u8 8)⟩,⟨(R u88 Z1637 88),(R Z5401 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5848 u120 120),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3653,(R Z7404 u80 80),(R u72 Z178 72)⟩,⟨Z1131,(R Z4958 u103 103),Z1131,Z1131⟩,⟨Z1857,Z5509,Z1857,Z1857⟩,⟨(R u113 Z2513 113),(R Z6321 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,Z7496,(R u65 Z434 65)⟩,⟨Z1347,(R (R Z5050 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2044,(R Z5627 u103 103),Z2044,Z2044⟩,⟨(R Z2781 u120 120),(R Z6632 u52 52),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z566,(R Z4354 u120 120),Z7692,Z566⟩,⟨(R Z1460 u84 84),Z5283,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2233,Z5741,Z2233,Z2233⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z6850 u52 52),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R Z7200 u80 80),(R u1 Z41 1)⟩,⟨(R Z930 u84 84),Z4656,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,Z5431,Z1723,Z1723⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6000,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3690,(R (R Z7438 u52 52) u80 80),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1173 u24 24),Z4979,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z1880 45),(R (R Z5550 u63 63) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2550 113),Z6408,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z491 78),Z4080,Z7527,(R u78 Z491 78)⟩,⟨Z1370,(R Z5214 u103 103),Z1370,Z1370⟩,⟨Z2136,(R Z5655 u103 103),Z2136,Z2136⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6684,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z582,Z4451,Z7725,Z582⟩,⟨(R u29 Z1483 29),Z5305,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2251,(R (R Z5764 u103 103) u120 120),Z2251,Z2251⟩,⟨Z3206,Z6887,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,(R (R Z7301 u52 52) u80 80),(R u1 Z89 1)⟩,⟨(R Z984 u84 84),(R (R (R Z4718 u63 63) u120 120) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1787,Z5455,Z1787,Z1787⟩,⟨(R Z2456 u64 64),Z6088,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z300,Z3735,(R Z7456 u80 80),Z300⟩,⟨(R u29 Z1255 29),(R Z5004 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,Z5575,Z1948,Z1948⟩,⟨(R u113 Z2602 113),Z6520,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z519,Z4219,(R Z7545 u64 64),Z519⟩,⟨Z1406,Z5236,Z1406,Z1406⟩,⟨Z2174,(R (R Z5697 u63 63) u127 127),Z2174,Z2174⟩,⟨(R u60 Z2947 60),(R Z6773 u52 52),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4524 u103 103),Z7760,(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5345 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2275,(R Z5794 u103 103),Z2275,Z2275⟩,⟨Z3323,Z6952,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7348,(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R Z4933 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R (R Z5480 u63 63) u127 127),Z1827,Z1827⟩,⟨(R Z2486 u80 80),Z6224,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u72 Z380 72),Z3813,(R (R Z7475 u52 52) u80 80),(R u72 Z380 72)⟩,⟨Z1323,(R (R Z5028 u63 63) u127 127),Z1323,Z1323⟩,⟨Z1978,(R Z5604 u120 120),Z1978,Z1978⟩,⟨Z2681,(R Z6568 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z547,(R Z4307 u84 84),Z7583,Z547⟩,⟨(R u60 Z1423 60),Z5261,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2198,(R Z5721 u120 120),Z2198,Z2198⟩,⟨(R Z2998 u124 124),(R Z6812 u52 52),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z747,(R Z4576 u120 120),(R Z7802 u64 64),Z747⟩,⟨(R u29 Z1565 29),(R Z5375 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2302 45),(R (R Z5819 u103 103) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3376,(R Z7071 u80 80),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7163,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4625 u103 103),(R (R Z7839 u52 52) u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1650 88),(R (R Z5408 u84 84) u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2332 45),(R (R Z5856 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z194,Z3671,(R (R Z7410 u64 64) u80 80),Z194⟩,⟨(R u88 Z1135 88),(R Z4962 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1861,(R Z5524 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2517 113),(R Z6332 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,Z7514,(R u65 Z447 65)⟩,⟨Z1353,(R Z5196 u84 84),Z1353,Z1353⟩,⟨(R Z2055 u8 8),Z5633,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2785,Z6648,Z2785,Z2785⟩⟩,⟨⟨Z570,Z4363,(R Z7706 u52 52),Z570⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5287 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2238,(R (R Z5746 u63 63) u127 127),Z2238,Z2238⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6862 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,Z7208,(R u1 Z45 1)⟩,⟨Z934,(R (R Z4671 u63 63) u127 127),Z934,Z934⟩,⟨Z1734,(R Z5435 u103 103),Z1734,Z1734⟩,⟨(R u45 Z2384 45),Z6016,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u72 Z276 72),Z3708,(R (R Z7443 u64 64) u80 80),(R u72 Z276 72)⟩,⟨(R u88 Z1179 88),(R Z4983 u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1920 u103 103),(R Z5555 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2554 113),Z6424,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4092 u103 103),Z7532,(R u78 Z497 78)⟩,⟨Z1385,(R Z5218 u120 120),Z1385,Z1385⟩,⟨Z2150,(R Z5664 u103 103),Z2150,Z2150⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6700 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z588,(R (R Z4467 u63 63) u127 127),(R Z7731 u64 64),Z588⟩,⟨(R u93 Z1488 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2255,(R Z5770 u120 120),Z2255,Z2255⟩,⟨Z3306,(R Z6935 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,Z7307,(R u1 Z99 1)⟩,⟨Z991,(R (R Z4731 u63 63) u127 127),Z991,Z991⟩,⟨Z1800,(R Z5460 u120 120),Z1800,Z1800⟩,⟨(R Z2460 u64 64),Z6131,(R Z2460 u64 64),(R Z2460 u64 64)⟩⟩,⟨⟨Z317,Z3741,(R (R Z7460 u64 64) u80 80),Z317⟩,⟨(R u93 Z1286 93),(R Z5008 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,(R Z5582 u120 120),Z1956,Z1956⟩,⟨(R u113 Z2612 113),Z6535,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z531,Z4235,(R Z7551 u64 64),Z531⟩,⟨Z1410,Z5242,Z1410,Z1410⟩,⟨Z2178,(R (R Z5707 u63 63) u127 127),Z2178,Z2178⟩,⟨Z2963,(R Z6782 u80 80),Z2963,Z2963⟩⟩,⟨⟨(R Z617 u80 80),(R Z4538 u120 120),(R Z7770 u52 52),(R Z617 u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2283,(R Z5798 u120 120),Z2283,Z2283⟩,⟨Z3331,Z6957,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R Z7382 u64 64),Z139⟩,⟨Z1095,(R Z4939 u84 84),Z1095,Z1095⟩,⟨Z1836,Z5489,Z1836,Z1836⟩,⟨(R u49 Z2493 49),Z6256,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3826,(R Z7481 u80 80),(R u72 Z386 72)⟩,⟨Z1330,(R (R Z5032 u103 103) u120 120),Z1330,Z1330⟩,⟨Z1996,(R Z5609 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z554,Z4319,(R Z7611 u64 64),Z554⟩,⟨Z1427,Z5266,Z1427,Z1427⟩,⟨Z2211,(R Z5726 u103 103),Z2211,Z2211⟩,⟨(R u60 Z3009 60),Z6829,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z768,(R (R Z4588 u63 63) u127 127),(R (R Z7807 u52 52) u64 64),Z768⟩,⟨(R u93 Z1582 93),(R Z5380 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3384,(R Z7080 u80 80),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,Z7086,(R u1 Z4 1)⟩,⟨(R Z776 u77 77),Z4595,(R Z7814 u64 64),(R Z776 u77 77)⟩,⟨Z1606,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1606,Z1606⟩,⟨(R u109 Z2316 109),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3641,(R Z7394 u64 64),(R Z163 u8 8)⟩,⟨(R Z1118 u24 24),(R Z4946 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1849,Z5497,Z1849,Z1849⟩,⟨(R u113 Z2506 113),(R Z6300 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3854,(R (R Z7487 u64 64) u80 80),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1336,(R Z5038 u120 120),Z1336,Z1336⟩,⟨Z2032,(R (R Z5616 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2748,Z6604,Z2748,Z2748⟩⟩,⟨⟨Z559,Z4332,Z7623,Z559⟩,⟨(R u60 Z1432 60),Z5275,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2220,Z5732,Z2220,Z2220⟩,⟨(R Z3049 u124 124),Z6835,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7177,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4643 u103 103),Z7846,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3679,(R (R Z7417 u52 52) u80 80),(R u65 Z226 65)⟩,⟨Z1148,Z4968,Z1148,Z1148⟩,⟨Z1866,Z5535,Z1866,Z1866⟩,⟨(R u49 Z2527 49),(R (R Z6348 u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z481 u14 14),Z3879,Z7520,(R Z481 u14 14)⟩,⟨Z1358,(R Z5203 u84 84),Z1358,Z1358⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5642 u63 63) u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2797,(R Z6668 u52 52),Z2797,Z2797⟩⟩,⟨⟨Z575,Z4403,Z7715,Z575⟩,⟨(R u29 Z1472 29),(R Z5294 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2243,Z5755,Z2243,Z2243⟩,⟨(R Z3179 u64 64),(R Z6872 u52 52),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R Z7266 u52 52),(R u65 Z66 65)⟩,⟨Z957,(R Z4694 u120 120),Z957,Z957⟩,⟨Z1753,(R (R Z5442 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u109 Z2409 109),(R Z6043 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3716,(R Z7448 u80 80),(R u72 Z285 72)⟩,⟨Z1187,Z4989,Z1187,Z1187⟩,⟨Z1936,(R Z5561 u103 103),Z1936,Z1936⟩,⟨Z2575,Z6444,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4119 u63 63) u127 127),Z7537,(R u78 Z503 78)⟩,⟨Z1392,(R Z5227 u103 103),Z1392,Z1392⟩,⟨Z2158,(R Z5682 u103 103),Z2158,Z2158⟩,⟨(R u49 Z2901 49),(R Z6742 u52 52),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z599,(R Z4498 u120 120),Z7743,Z599⟩,⟨(R u93 Z1495 93),(R (R Z5323 u84 84) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2260,(R (R Z5782 u63 63) u127 127),Z2260,Z2260⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z6941 u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7313,(R u1 Z104 1)⟩,⟨(R Z1013 u52 52),Z4924,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1817 u103 103),Z5467,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2472,(R Z6168 u64 64),Z2472,Z2472⟩⟩,⟨⟨(R Z325 u8 8),Z3761,(R Z7466 u80 80),(R Z325 u8 8)⟩,⟨Z1307,Z5016,Z1307,Z1307⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨(R u113 Z2617 113),Z6543,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z539,(R (R Z4252 u63 63) u127 127),Z7558,Z539⟩,⟨Z1415,Z5249,Z1415,Z1415⟩,⟨Z2184,(R Z5713 u120 120),Z2184,Z2184⟩,⟨Z2989,(R Z6789 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4555,(R Z7783 u52 52),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5364 u84 84),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R Z2292 u124 124),(R (R Z5806 u63 63) u127 127),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3352,(R Z7010 u52 52),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7091,(R u65 Z19 65)⟩,⟨Z796,(R Z4606 u120 120),(R Z7826 u64 64),Z796⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u109 Z2322 109),(R Z5843 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3647,(R Z7401 u80 80),(R Z167 u8 8)⟩,⟨(R u88 Z1122 88),(R (R (R Z4951 u63 63) u84 84) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1854,(R (R Z5502 u63 63) u127 127),Z1854,Z1854⟩,⟨(R u113 Z2510 113),(R Z6313 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3860,Z7493,(R u1 Z420 1)⟩,⟨Z1343,Z5045,Z1343,Z1343⟩,⟨Z2038,(R Z5621 u120 120),Z2038,Z2038⟩,⟨Z2754,Z6620,Z2754,Z2754⟩⟩,⟨⟨Z563,Z4349,(R Z7629 u64 64),Z563⟩,⟨Z1442,Z5279,Z1442,Z1442⟩,⟨Z2229,(R (R Z5737 u63 63) u127 127),Z2229,Z2229⟩,⟨(R u60 Z3056 60),(R Z6842 u52 52),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R Z7193 u80 80),(R u1 Z38 1)⟩,⟨Z904,Z4651,Z904,Z904⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2361 109),Z5980,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3686,(R Z7435 u80 80),(R Z244 u77 77)⟩,⟨(R Z1170 u24 24),(R Z4975 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1870,Z5544,Z1870,Z1870⟩,⟨(R u49 Z2531 49),Z6385,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z486 78),Z4063,Z7524,(R u78 Z486 78)⟩,⟨Z1365,Z5209,Z1365,Z1365⟩,⟨(R u109 Z2116 109),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6680,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z579,Z4435,(R Z7719 u52 52),Z579⟩,⟨(R u29 Z1476 29),Z5301,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2248 60),(R Z5761 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3183,(R Z6877 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R Z7298 u80 80),(R u65 Z70 65)⟩,⟨Z979,(R (R Z4708 u63 63) u127 127),Z979,Z979⟩,⟨Z1762,Z5449,Z1762,Z1762⟩,⟨Z2442,Z6072,Z2442,Z2442⟩⟩,⟨⟨(R u78 Z290 78),Z3722,(R Z7453 u80 80),(R u78 Z290 78)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4997,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1945,Z5570,Z1945,Z1945⟩,⟨(R u49 Z2589 49),Z6508,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z513,Z4203,Z7542,Z513⟩,⟨Z1396,Z5233,Z1396,Z1396⟩,⟨Z2162,(R (R Z5692 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u113 Z2928 113),Z6757,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z606,(R (R Z4512 u63 63) u127 127),(R Z7755 u52 52),Z606⟩,⟨(R u29 Z1501 29),(R Z5338 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2270,(R Z5789 u103 103),Z2270,Z2270⟩,⟨Z3319,Z6949,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,Z7317,(R u65 Z118 65)⟩,⟨(R u29 Z1056 29),(R Z4929 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1822,Z5475,Z1822,Z1822⟩,⟨(R Z2483 u80 80),(R Z6212 u52 52),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z332 72),Z3765,(R Z7470 u80 80),(R u72 Z332 72)⟩,⟨Z1318,Z5023,Z1318,Z1318⟩,⟨Z1974,(R Z5600 u103 103),Z1974,Z1974⟩,⟨(R (R Z2678 u84 84) u124 124),Z6556,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z544,(R Z4280 u84 84),Z7564,Z544⟩,⟨Z1419,Z5258,Z1419,Z1419⟩,⟨Z2188,Z5718,Z2188,Z2188⟩,⟨(R Z2994 u124 124),Z6801,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z724,(R Z4559 u103 103),(R Z7790 u64 64),Z724⟩,⟨(R u29 Z1555 29),(R Z5371 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2298 45),(R Z5812 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3372,(R Z7035 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7157 u64 64),(R u65 Z23 65)⟩,⟨(R (R Z803 u8 8) u14 14),(R (R Z4619 u63 63) u127 127),(R Z7833 u52 52),(R (R Z803 u8 8) u14 14)⟩,⟨(R u88 Z1641 88),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2329,(R (R (R Z5849 u63 63) u120 120) u127 127),Z2329,Z2329⟩⟩,⟨⟨(R u72 Z180 72),Z3654,(R (R Z7405 u52 52) u80 80),(R u72 Z180 72)⟩,⟨(R u88 Z1132 88),Z4959,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1858,Z5516,Z1858,Z1858⟩,⟨(R u113 Z2514 113),(R Z6323 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R Z7500 u64 64),(R u65 Z440 65)⟩,⟨Z1348,(R Z5052 u120 120),Z1348,Z1348⟩,⟨Z2047,(R (R Z5628 u103 103) u120 120),Z2047,Z2047⟩,⟨(R Z2782 u120 120),Z6636,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z567,(R Z4355 u120 120),Z7697,Z567⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5284 u63 63) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2235,(R (R Z5742 u63 63) u127 127),Z2235,Z2235⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6855 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,Z7205,(R u1 Z42 1)⟩,⟨(R Z931 u84 84),(R Z4659 u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1729,Z5432,Z1729,Z1729⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6004,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3691,(R Z7439 u80 80),(R Z270 u8 8)⟩,⟨(R u88 Z1175 88),Z4980,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1905 109),(R Z5551 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2551 113),Z6412,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4083,Z7528,(R u78 Z492 78)⟩,⟨Z1380,Z5215,Z1380,Z1380⟩,⟨Z2138,Z5658,Z2138,Z2138⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6685 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z583,(R Z4455 u120 120),(R Z7726 u64 64),Z583⟩,⟨(R u93 Z1484 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2252 60),(R Z5766 u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3207,(R Z6911 u52 52),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3570,(R Z7303 u80 80),(R u1 Z90 1)⟩,⟨(R Z985 u84 84),(R (R (R Z4719 u63 63) u120 120) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1788,(R Z5456 u103 103),Z1788,Z1788⟩,⟨Z2457,Z6092,Z2457,Z2457⟩⟩,⟨⟨Z314,Z3737,(R Z7457 u80 80),Z314⟩,⟨(R u29 Z1266 29),Z5005,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1949,(R (R Z5576 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u113 Z2603 113),Z6524,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z522,(R Z4223 u103 103),(R Z7546 u52 52),Z522⟩,⟨Z1407,Z5238,Z1407,Z1407⟩,⟨Z2175,Z5700,Z2175,Z2175⟩,⟨(R u60 Z2958 60),Z6775,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4527,Z7761,(R Z613 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5346 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2277,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2277,Z2277⟩,⟨Z3325,(R Z6953 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7349,(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z4935,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,(R Z5483 u103 103),Z1829,Z1829⟩,⟨(R Z2487 u80 80),(R Z6232 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3816,(R (R Z7476 u52 52) u80 80),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1327,(R Z5029 u103 103),Z1327,Z1327⟩,⟨Z1983,Z5606,Z1983,Z1983⟩,⟨(R u49 Z2682 49),Z6572,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z548,(R Z4308 u84 84),Z7584,Z548⟩,⟨Z1424,Z5262,Z1424,Z1424⟩,⟨Z2199,Z5723,Z2199,Z2199⟩,⟨Z2999,Z6813,Z2999,Z2999⟩⟩,⟨⟨Z748,Z4583,(R Z7803 u52 52),Z748⟩,⟨(R u29 Z1567 29),(R Z5376 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2303 45),(R Z5821 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3378,(R Z7073 u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,Z7165,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4627 u103 103),(R (R Z7841 u52 52) u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5410 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2334 45),(R Z5858 u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3672,(R Z7412 u80 80),(R u1 Z195 1)⟩,⟨(R u88 Z1136 88),Z4964,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1862,(R Z5528 u120 120),Z1862,Z1862⟩,⟨(R u113 Z2518 113),(R Z6336 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3875,Z7515,(R Z455 u77 77)⟩,⟨Z1354,(R Z5197 u84 84),Z1354,Z1354⟩,⟨Z2067,(R Z5634 u120 120),Z2067,Z2067⟩,⟨(R Z2786 u120 120),(R Z6652 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z571,(R (R Z4366 u63 63) u127 127),Z7707,Z571⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5288 u103 103) u120 120),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2239,(R Z5748 u120 120),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6863 u52 52),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R Z7209 u52 52),(R u65 Z62 65)⟩,⟨Z936,(R (R Z4672 u63 63) u127 127),Z936,Z936⟩,⟨Z1735,Z5436,Z1735,Z1735⟩,⟨(R u45 Z2386 45),Z6020,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3710,(R Z7444 u80 80),(R u72 Z277 72)⟩,⟨(R u88 Z1180 88),Z4984,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1924,Z5557,Z1924,Z1924⟩,⟨(R u113 Z2555 113),(R Z6428 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4095,(R Z7533 u52 52),(R u78 Z498 78)⟩,⟨Z1388,Z5220,Z1388,Z1388⟩,⟨Z2151,Z5666,Z2151,Z2151⟩,⟨(R (R (R Z2865 u24 24) u52 52) u64 64),Z6704,(R (R (R Z2865 u24 24) u52 52) u64 64),(R (R (R Z2865 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z591,(R (R Z4468 u63 63) u127 127),(R Z7732 u64 64),Z591⟩,⟨(R u93 Z1489 93),(R Z5317 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2256 60),Z5772,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6936 u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,Z7309,(R u1 Z100 1)⟩,⟨Z992,(R (R Z4732 u63 63) u127 127),Z992,Z992⟩,⟨(R Z1812 u103 103),Z5462,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2461 u64 64),Z6132,(R Z2461 u64 64),(R Z2461 u64 64)⟩⟩,⟨⟨Z320,Z3756,(R Z7461 u80 80),Z320⟩,⟨(R u93 Z1287 93),Z5010,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1957,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1957,Z1957⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z533,(R Z4238 u120 120),(R Z7553 u52 52),Z533⟩,⟨Z1411,(R Z5243 u120 120),Z1411,Z1411⟩,⟨Z2180,Z5708,Z2180,Z2180⟩,⟨Z2965,(R Z6784 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4546,(R Z7775 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),(R Z5353 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2286,Z5800,Z2286,Z2286⟩,⟨Z3333,Z6982,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R Z7383 u52 52),Z141⟩,⟨Z1101,(R Z4941 u84 84),Z1101,Z1101⟩,⟨(R Z1839 u52 52),(R Z5490 u120 120),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u49 Z2494 49),Z6264,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3827,(R (R Z7482 u64 64) u80 80),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1331,(R Z5034 u103 103),Z1331,Z1331⟩,⟨Z1999,Z5610,Z1999,Z1999⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z555,Z4322,Z7615,Z555⟩,⟨(R u60 Z1428 60),(R (R Z5267 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2212,(R Z5727 u103 103),Z2212,Z2212⟩,⟨(R Z3025 u63 63),Z6831,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4589 u103 103),Z7808,(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2312 45),(R (R Z5828 u103 103) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3385,(R (R Z7081 u64 64) u80 80),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7087,(R u1 Z5 1)⟩,⟨Z783,Z4596,(R Z7819 u52 52),Z783⟩,⟨(R Z1627 u24 24),(R (R Z5390 u84 84) u103 103),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2318 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3642,(R Z7396 u64 64),(R Z164 u8 8)⟩,⟨(R Z1119 u24 24),(R Z4947 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,(R (R Z5498 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2507 113),(R Z6309 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3856,(R (R Z7488 u64 64) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1337,Z5040,Z1337,Z1337⟩,⟨Z2033,(R Z5617 u103 103),Z2033,Z2033⟩,⟨Z2749,(R Z6608 u52 52),Z2749,Z2749⟩⟩,⟨⟨Z560,Z4334,Z7625,Z560⟩,⟨(R u60 Z1433 60),(R (R Z5276 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2223,Z5733,Z2223,Z2223⟩,⟨(R (R Z3050 u124 124) u127 127),Z6836,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R Z7182 u52 52),Z35⟩,⟨Z883,(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z7847 u64 64),Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5420,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2358 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,(R Z7421 u80 80),(R u65 Z227 65)⟩,⟨Z1166,(R Z4971 u103 103),Z1166,Z1166⟩,⟨Z1867,Z5537,Z1867,Z1867⟩,⟨(R u49 Z2528 49),Z6372,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z482 u14 14),Z3881,(R Z7521 u64 64),(R Z482 u14 14)⟩,⟨Z1359,(R (R Z5204 u84 84) u120 120),Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z5645,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2803,(R (R Z6672 u52 52) u64 64),Z2803,Z2803⟩⟩,⟨⟨Z576,(R (R Z4418 u63 63) u127 127),Z7716,Z576⟩,⟨(R u29 Z1473 29),Z5296,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2245 60),(R Z5757 u120 120),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3180 u64 64),(R (R Z6873 u52 52) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,Z7285,(R u65 Z67 65)⟩,⟨Z959,Z4702,Z959,Z959⟩,⟨Z1759,Z5443,Z1759,Z1759⟩,⟨(R u109 Z2412 109),(R Z6044 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3718,(R Z7450 u80 80),(R u72 Z286 72)⟩,⟨Z1200,(R (R Z4990 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1937,(R (R Z5562 u103 103) u120 120),Z1937,Z1937⟩,⟨(R u49 Z2586 49),(R Z6448 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4120 u63 63) u127 127),Z7539,(R u78 Z504 78)⟩,⟨Z1393,Z5228,Z1393,Z1393⟩,⟨Z2159,(R (R Z5683 u103 103) u120 120),Z2159,Z2159⟩,⟨(R u49 Z2902 49),Z6748,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z600,Z4506,Z7745,Z600⟩,⟨(R u93 Z1497 93),(R Z5325 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2261 60),(R Z5784 u120 120),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6944 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,(R Z7314 u52 52),(R u65 Z115 65)⟩,⟨Z1042,Z4925,Z1042,Z1042⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨Z2473,(R Z6173 u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u72 Z328 72),Z3762,(R (R Z7467 u64 64) u80 80),(R u72 Z328 72)⟩,⟨Z1309,(R (R Z5020 u63 63) u127 127),Z1309,Z1309⟩,⟨Z1971,(R (R Z5597 u63 63) u127 127),Z1971,Z1971⟩,⟨(R (R Z2675 u120 120) u124 124),Z6544,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z541,(R Z4254 u84 84),Z7559,Z541⟩,⟨Z1416,Z5251,Z1416,Z1416⟩,⟨Z2185,Z5715,Z2185,Z2185⟩,⟨Z2990,(R Z6791 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4556,(R Z7785 u52 52),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1535 93),(R Z5367 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2293 u124 124),(R Z5807 u120 120),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3353,(R Z7021 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,Z7092,(R u65 Z20 65)⟩,⟨(R (R Z798 u8 8) u14 14),(R Z4608 u120 120),(R Z7829 u64 64),(R (R Z798 u8 8) u14 14)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5398 u84 84),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u109 Z2323 109),Z5845,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3649,(R Z7402 u80 80),(R u72 Z172 72)⟩,⟨(R u88 Z1124 88),Z4955,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1855,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1855,Z1855⟩,⟨(R u113 Z2511 113),(R Z6315 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3861,Z7494,(R u1 Z421 1)⟩,⟨Z1344,(R (R Z5046 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2041,Z5623,Z2041,Z2041⟩,⟨Z2757,Z6624,Z2757,Z2757⟩⟩,⟨⟨Z564,Z4350,Z7689,Z564⟩,⟨Z1445,Z5280,Z1445,Z1445⟩,⟨Z2230,Z5738,Z2230,Z2230⟩,⟨(R u60 Z3062 60),Z6844,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R Z7195 u80 80),(R u1 Z39 1)⟩,⟨Z906,Z4652,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5427 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5988,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z247,Z3688,(R Z7436 u80 80),Z247⟩,⟨(R Z1171 u24 24),Z4977,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z1873 45),Z5546,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2532 49),Z6387,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z4071,(R Z7525 u52 52),Z488⟩,⟨Z1368,Z5211,Z1368,Z1368⟩,⟨(R u109 Z2122 109),(R (R Z5652 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6681,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z580,Z4443,(R Z7721 u52 52),Z580⟩,⟨(R u29 Z1477 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2249,(R Z5762 u103 103),Z2249,Z2249⟩,⟨Z3195,Z6879,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R Z7299 u80 80),(R u65 Z71 65)⟩,⟨Z981,(R Z4714 u120 120),Z981,Z981⟩,⟨Z1763,Z5452,Z1763,Z1763⟩,⟨Z2446,(R Z6080 u52 52),Z2446,Z2446⟩⟩,⟨⟨(R u78 Z291 78),Z3724,(R Z7454 u80 80),(R u78 Z291 78)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R Z5001 u63 63) u127 127),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1946,(R (R Z5571 u63 63) u127 127),Z1946,Z1946⟩,⟨(R u49 Z2590 49),(R Z6512 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z517,Z4211,Z7543,Z517⟩,⟨Z1400,(R (R Z5234 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2165,Z5693,Z2165,Z2165⟩,⟨(R u113 Z2933 113),(R Z6764 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z607,Z4516,(R Z7757 u52 52),Z607⟩,⟨(R u29 Z1502 29),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2272,(R Z5791 u103 103),Z2272,Z2272⟩,⟨Z3320,Z6950,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,Z7343,(R u65 Z125 65)⟩,⟨(R u29 Z1057 29),Z4930,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1823,Z5476,Z1823,Z1823⟩,⟨(R Z2484 u80 80),Z6216,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u72 Z334 72),Z3767,(R Z7472 u80 80),(R u72 Z334 72)⟩,⟨Z1321,(R Z5025 u120 120),Z1321,Z1321⟩,⟨Z1975,Z5601,Z1975,Z1975⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6560,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z545,(R (R Z4282 u84 84) u103 103),(R Z7565 u64 64),Z545⟩,⟨(R u60 Z1420 60),Z5259,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨(R Z2995 u124 124),Z6802,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z729,(R Z4560 u103 103),(R Z7793 u64 64),Z729⟩,⟨(R u29 Z1556 29),(R (R (R Z5372 u63 63) u84 84) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2299 45),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,Z7054,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R Z7158 u52 52),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4620 u63 63) u127 127),(R Z7835 u52 52),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1643 88),(R (R Z5404 u84 84) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2330 45),(R (R Z5852 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u72 Z185 72),Z3656,(R Z7408 u80 80),(R u72 Z185 72)⟩,⟨(R u88 Z1133 88),Z4960,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1859,Z5519,Z1859,Z1859⟩,⟨(R u113 Z2515 113),(R (R Z6328 u52 52) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,Z7512,(R u65 Z441 65)⟩,⟨Z1349,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1349,Z1349⟩,⟨(R Z2052 u8 8),(R Z5630 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2783 u120 120),Z6640,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z568,(R Z4356 u120 120),(R Z7699 u52 52),Z568⟩,⟨(R Z1462 u124 124),(R Z5285 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2236,(R Z5743 u120 120),Z2236,Z2236⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z6857 u52 52),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,Z7206,(R u1 Z43 1)⟩,⟨(R Z932 u84 84),Z4667,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1730,Z5433,Z1730,Z1730⟩,⟨Z2382,(R Z6008 u52 52),Z2382,Z2382⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3696,(R Z7440 u80 80),(R (R Z273 u8 8) u14 14)⟩,⟨(R u88 Z1177 88),Z4981,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z1906 109),Z5552,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2552 113),Z6416,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,Z4084,Z7529,Z495⟩,⟨Z1383,Z5216,Z1383,Z1383⟩,⟨Z2144,Z5661,Z2144,Z2144⟩,⟨Z2843,Z6692,Z2843,Z2843⟩⟩,⟨⟨Z584,Z4463,Z7728,Z584⟩,⟨(R u93 Z1485 93),(R Z5308 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,(R (R (R Z5767 u63 63) u103 103) u127 127),Z2253,Z2253⟩,⟨Z3208,Z6918,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R Z7305 u80 80),(R u1 Z91 1)⟩,⟨(R Z986 u84 84),(R (R (R Z4720 u63 63) u120 120) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,Z5457,Z1789,Z1789⟩,⟨(R Z2458 u64 64),(R Z6100 u64 64),(R Z2458 u64 64),(R Z2458 u64 64)⟩⟩,⟨⟨Z315,Z3738,(R Z7458 u80 80),Z315⟩,⟨(R u29 Z1267 29),Z5006,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1950,(R Z5577 u120 120),Z1950,Z1950⟩,⟨(R u113 Z2604 113),Z6528,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z525,(R Z4224 u103 103),Z7548,Z525⟩,⟨Z1408,(R Z5239 u103 103),Z1408,Z1408⟩,⟨Z2176,(R (R Z5701 u63 63) u127 127),Z2176,Z2176⟩,⟨(R u60 Z2959 60),(R Z6779 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4533,(R Z7762 u64 64),(R Z614 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5347 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2279,Z5796,Z2279,Z2279⟩,⟨Z3327,Z6954,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,Z7359,(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R (R Z4936 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1831,Z1831⟩,⟨(R u49 Z2490 49),(R Z6236 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3823,(R (R Z7477 u52 52) u80 80),(R u72 Z383 72)⟩,⟨Z1328,(R Z5030 u103 103),Z1328,Z1328⟩,⟨Z1984,(R (R Z5607 u63 63) u127 127),Z1984,Z1984⟩,⟨(R u113 Z2708 113),Z6576,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z550,(R (R (R Z4310 u63 63) u84 84) u127 127),(R Z7587 u64 64),Z550⟩,⟨Z1425,Z5263,Z1425,Z1425⟩,⟨Z2209,(R (R Z5724 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u60 Z3002 60),Z6814,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z750,Z4584,(R Z7804 u52 52),Z750⟩,⟨(R u93 Z1580 93),(R Z5377 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2304 45),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3380,(R Z7075 u80 80),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3470,(R Z7166 u64 64),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4628 u103 103),(R (R Z7842 u52 52) u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1659,Z1659⟩,⟨(R u45 Z2335 45),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3674,(R Z7414 u80 80),(R u1 Z206 1)⟩,⟨(R u88 Z1137 88),(R (R Z4965 u63 63) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1863,(R (R Z5531 u63 63) u127 127),Z1863,Z1863⟩,⟨(R u113 Z2519 113),(R Z6341 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3876,(R Z7516 u52 52),Z459⟩,⟨Z1355,(R Z5199 u84 84),Z1355,Z1355⟩,⟨(R u72 Z2069 72),Z5636,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2787,(R Z6656 u52 52),Z2787,Z2787⟩⟩,⟨⟨Z572,(R (R Z4367 u63 63) u127 127),Z7709,Z572⟩,⟨(R u29 Z1468 29),(R Z5290 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,(R (R (R Z5749 u63 63) u120 120) u127 127),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6868 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,Z7241,(R u65 Z63 65)⟩,⟨Z941,(R (R Z4691 u63 63) u127 127),Z941,Z941⟩,⟨Z1736,Z5437,Z1736,Z1736⟩,⟨(R u45 Z2393 45),Z6024,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u78 Z281 78),Z3712,(R Z7445 u80 80),(R u78 Z281 78)⟩,⟨(R u88 Z1181 88),Z4985,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1925,(R (R Z5558 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u113 Z2556 113),Z6432,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z500,Z4096,Z7534,Z500⟩,⟨Z1389,(R (R Z5221 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2152,(R (R Z5671 u63 63) u127 127),Z2152,Z2152⟩,⟨(R (R (R Z2866 u24 24) u52 52) u64 64),(R Z6708 u64 64),(R (R (R Z2866 u24 24) u52 52) u64 64),(R (R (R Z2866 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z593,Z4479,(R Z7735 u52 52),Z593⟩,⟨(R u93 Z1490 93),(R Z5318 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2257,(R (R Z5773 u63 63) u127 127),Z2257,Z2257⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6937 u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,Z7310,(R u1 Z101 1)⟩,⟨Z997,(R Z4921 u84 84),Z997,Z997⟩,⟨(R Z1813 u103 103),(R (R Z5463 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2466,Z6140,Z2466,Z2466⟩⟩,⟨⟨(R Z321 u8 8),Z3758,(R (R Z7462 u52 52) u80 80),(R Z321 u8 8)⟩,⟨(R u93 Z1292 93),(R (R Z5011 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1960,(R (R Z5586 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u113 Z2614 113),Z6539,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z534,Z4246,(R Z7554 u52 52),Z534⟩,⟨Z1412,Z5245,Z1412,Z1412⟩,⟨Z2181,(R Z5709 u103 103),Z2181,Z2181⟩,⟨Z2978,(R Z6785 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4547,(R Z7776 u52 52),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5358 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2289 u124 124),(R (R Z5801 u63 63) u127 127),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3335,Z6984,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z155,Z3633,(R (R Z7387 u52 52) u64 64),Z155⟩,⟨Z1114,(R Z4942 u84 84),Z1114,Z1114⟩,⟨Z1846,Z5492,Z1846,Z1846⟩,⟨(R u49 Z2497 49),(R Z6272 u52 52),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3829,(R Z7484 u80 80),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1332,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1332,Z1332⟩,⟨Z2001,Z5611,Z2001,Z2001⟩,⟨(R u113 Z2720 113),Z6592,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z556,Z4323,(R Z7617 u64 64),Z556⟩,⟨(R u60 Z1429 60),Z5268,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2217,(R (R Z5728 u103 103) u120 120),Z2217,Z2217⟩,⟨(R (R Z3046 u124 124) u127 127),Z6832,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4591 u103 103),Z7809,(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2313 109),(R Z5830 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3386,Z7082,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3422,Z7088,(R u1 Z12 1)⟩,⟨Z784,Z4599,Z7824,Z784⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5392 u84 84) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2319 109),Z5841,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z165,Z3644,(R Z7398 u80 80),Z165⟩,⟨Z1120,(R (R Z4948 u84 84) u120 120),Z1120,Z1120⟩,⟨Z1852,(R Z5499 u120 120),Z1852,Z1852⟩,⟨(R u113 Z2508 113),(R Z6311 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z406,Z3858,Z7491,Z406⟩,⟨Z1341,(R (R Z5041 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2035,Z5618,Z2035,Z2035⟩,⟨Z2750,Z6612,Z2750,Z2750⟩⟩,⟨⟨Z561,Z4336,(R Z7626 u64 64),Z561⟩,⟨Z1434,(R Z5277 u103 103),Z1434,Z1434⟩,⟨Z2224,(R Z5734 u120 120),Z2224,Z2224⟩,⟨(R Z3051 u127 127),(R Z6838 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R Z7188 u80 80),(R u1 Z36 1)⟩,⟨Z894,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7848 u64 64),Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3682,(R (R Z7422 u64 64) u80 80),(R u65 Z232 65)⟩,⟨Z1167,Z4972,Z1167,Z1167⟩,⟨Z1868,Z5540,Z1868,Z1868⟩,⟨(R u49 Z2529 49),(R Z6380 u52 52),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z483,Z4055,Z7522,Z483⟩,⟨Z1360,(R Z5206 u84 84),Z1360,Z1360⟩,⟨(R u45 Z2090 45),(R (R Z5646 u63 63) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2810,Z6673,Z2810,Z2810⟩⟩,⟨⟨Z577,(R (R Z4419 u63 63) u127 127),(R Z7717 u64 64),Z577⟩,⟨(R u29 Z1474 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2246,Z5759,Z2246,Z2246⟩,⟨(R Z3181 u64 64),Z6875,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,(R Z7293 u80 80),(R u65 Z68 65)⟩,⟨Z960,Z4703,Z960,Z960⟩,⟨Z1760,(R Z5446 u103 103),Z1760,Z1760⟩,⟨(R u109 Z2421 109),Z6064,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3719,(R Z7451 u80 80),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4991,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1940,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1940,Z1940⟩,⟨(R u49 Z2587 49),Z6500,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z509,Z4194,(R Z7540 u52 52),Z509⟩,⟨Z1394,Z5230,Z1394,Z1394⟩,⟨Z2160,(R Z5685 u103 103),Z2160,Z2160⟩,⟨(R u113 Z2921 113),(R Z6749 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z601,Z4507,(R Z7748 u52 52),Z601⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u60 Z2262 60),(R (R (R Z5785 u63 63) u120 120) u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3317,Z6946,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,Z7315,(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z4926,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,(R (R Z5472 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2475,Z6200,Z2475,Z2475⟩⟩,⟨⟨(R u72 Z329 72),Z3763,(R (R Z7468 u52 52) u80 80),(R u72 Z329 72)⟩,⟨Z1315,(R Z5021 u103 103),Z1315,Z1315⟩,⟨Z1972,Z5598,Z1972,Z1972⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6548 u52 52),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z542,(R Z4256 u84 84),(R Z7560 u64 64),Z542⟩,⟨(R u60 Z1417 60),Z5253,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2186,(R (R Z5716 u63 63) u127 127),Z2186,Z2186⟩,⟨Z2991,Z6798,Z2991,Z2991⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4557 u103 103),Z7787,(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5368 u84 84),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R Z2294 u124 124),Z5809,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3357,(R Z7023 u52 52),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,Z7093,(R u65 Z21 65)⟩,⟨(R (R Z799 u8 8) u14 14),Z4614,(R Z7831 u64 64),(R (R Z799 u8 8) u14 14)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z5399 u84 84) u120 120),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u109 Z2325 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3651,(R Z7403 u80 80),(R u72 Z174 72)⟩,⟨(R u88 Z1125 88),Z4957,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1856,(R (R Z5508 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u113 Z2512 113),(R Z6320 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z429,Z3863,(R Z7495 u52 52),Z429⟩,⟨Z1345,(R Z5047 u120 120),Z1345,Z1345⟩,⟨Z2042,(R (R Z5624 u63 63) u127 127),Z2042,Z2042⟩,⟨Z2768,(R Z6628 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z565,Z4351,(R Z7691 u52 52),Z565⟩,⟨Z1451,(R Z5281 u120 120),Z1451,Z1451⟩,⟨Z2232,(R Z5739 u120 120),Z2232,Z2232⟩,⟨(R u60 Z3068 60),Z6849,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R (R Z7196 u52 52) u80 80),(R u1 Z40 1)⟩,⟨Z907,Z4655,Z907,Z907⟩,⟨Z1712,(R (R Z5430 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u109 Z2363 109),Z5996,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3689,(R Z7437 u80 80),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1172 u24 24),(R (R Z4978 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z1879 45),(R Z5547 u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2549 113),(R Z6400 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z489,Z4079,Z7526,Z489⟩,⟨Z1369,Z5213,Z1369,Z1369⟩,⟨Z2133,Z5654,Z2133,Z2133⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6683,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z581,Z4444,(R (R Z7722 u52 52) u64 64),Z581⟩,⟨(R u29 Z1479 29),(R Z5303 u120 120),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2250 60),(R Z5763 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3205,(R Z6880 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R Z7300 u80 80),Z88⟩,⟨(R Z983 u84 84),(R Z4715 u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,(R (R Z5453 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2453,Z6084,Z2453,Z2453⟩⟩,⟨⟨(R u78 Z293 78),Z3733,(R (R Z7455 u52 52) u80 80),(R u78 Z293 78)⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨Z1947,(R Z5573 u120 120),Z1947,Z1947⟩,⟨(R u49 Z2591 49),Z6516,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z518,Z4212,Z7544,Z518⟩,⟨Z1403,Z5235,Z1403,Z1403⟩,⟨Z2171,(R Z5694 u120 120),Z2171,Z2171⟩,⟨Z2946,Z6768,Z2946,Z2946⟩⟩,⟨⟨Z611,Z4519,(R (R Z7758 u52 52) u64 64),Z611⟩,⟨(R u29 Z1504 29),(R Z5341 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2273,(R (R Z5792 u103 103) u120 120),Z2273,Z2273⟩,⟨Z3321,Z6951,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7345,(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z4931,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z5479,Z1825,Z1825⟩,⟨(R Z2485 u80 80),Z6220,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z352 u103 103),Z3773,(R (R Z7473 u64 64) u80 80),(R Z352 u103 103)⟩,⟨Z1322,Z5027,Z1322,Z1322⟩,⟨Z1976,Z5603,Z1976,Z1976⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6564,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z546,(R Z4306 u84 84),(R Z7582 u52 52),Z546⟩,⟨(R u60 Z1422 60),(R Z5260 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2197,Z5720,Z2197,Z2197⟩,⟨(R Z2996 u124 124),(R Z6805 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z741,Z4563,(R Z7797 u52 52),Z741⟩,⟨(R u29 Z1564 29),(R Z5373 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2301 45),(R (R Z5816 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3375,(R Z7068 u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7159 u52 52),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4623 u103 103),(R (R Z7836 u52 52) u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1647 88),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2331 45),(R Z5853 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3660,(R Z7409 u80 80),(R Z191 u84 84)⟩,⟨(R u88 Z1134 88),Z4961,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1860,(R (R Z5520 u63 63) u127 127),Z1860,Z1860⟩,⟨(R u113 Z2516 113),(R Z6331 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,Z7513,(R u65 Z446 65)⟩,⟨Z1350,(R (R Z5056 u63 63) u127 127),Z1350,Z1350⟩,⟨(R Z2053 u8 8),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2784 u120 120),Z6644,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z569,Z4362,Z7702,Z569⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5286 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2237,Z5745,Z2237,Z2237⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z6858,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z7207,(R u1 Z44 1)⟩,⟨(R Z933 u84 84),Z4668,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1733,Z5434,Z1733,Z1733⟩,⟨(R u45 Z2383 45),Z6012,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3707,(R Z7442 u80 80),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u88 Z1178 88),Z4982,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 Z1917 109),Z5553,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2553 113),Z6420,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4087,Z7531,(R u78 Z496 78)⟩,⟨Z1384,Z5217,Z1384,Z1384⟩,⟨Z2145,(R (R Z5662 u63 63) u127 127),Z2145,Z2145⟩,⟨(R (R (R Z2862 u24 24) u52 52) u64 64),Z6696,(R (R (R Z2862 u24 24) u52 52) u64 64),(R (R (R Z2862 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z585,Z4464,(R Z7729 u64 64),Z585⟩,⟨(R u93 Z1486 93),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2254 60),Z5769,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3209,(R Z6932 u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R (R Z7306 u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z988,(R (R Z4730 u63 63) u127 127),Z988,Z988⟩,⟨Z1791,Z5459,Z1791,Z1791⟩,⟨(R Z2459 u64 64),(R Z6112 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z316,Z3739,(R Z7459 u80 80),Z316⟩,⟨(R u93 Z1281 93),Z5007,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,(R (R Z5580 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u113 Z2605 113),(R Z6532 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z530,Z4227,Z7550,Z530⟩,⟨Z1409,Z5241,Z1409,Z1409⟩,⟨Z2177,(R (R (R Z5704 u63 63) u120 120) u127 127),Z2177,Z2177⟩,⟨(R u60 Z2962 60),(R Z6780 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4535,(R Z7767 u64 64),(R Z616 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5350 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2281,Z5797,Z2281,Z2281⟩,⟨Z3328,Z6955,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7381,(R u65 Z130 65)⟩,⟨Z1091,(R Z4938 u84 84),Z1091,Z1091⟩,⟨Z1833,Z5488,Z1833,Z1833⟩,⟨(R u49 Z2492 49),Z6255,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3824,(R (R (R Z7478 u52 52) u64 64) u80 80),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1329,(R Z5031 u103 103),Z1329,Z1329⟩,⟨Z1987,Z5608,Z1987,Z1987⟩,⟨(R u113 Z2713 113),(R Z6580 u52 52),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z551,(R (R (R Z4312 u63 63) u84 84) u127 127),(R Z7606 u52 52),Z551⟩,⟨(R u60 Z1426 60),(R Z5264 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2210,(R Z5725 u103 103),Z2210,Z2210⟩,⟨(R u60 Z3007 60),(R Z6817 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z767,(R (R Z4587 u63 63) u127 127),(R Z7806 u52 52),Z767⟩,⟨(R u93 Z1581 93),(R (R Z5378 u84 84) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2305 45),(R (R Z5824 u103 103) u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3382,(R (R Z7076 u52 52) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3471,(R Z7173 u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4631 u103 103),Z7844,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5413 u84 84) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2337 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3675,(R Z7415 u80 80),(R u1 Z207 1)⟩,⟨Z1140,Z4966,Z1140,Z1140⟩,⟨Z1864,Z5533,Z1864,Z1864⟩,⟨(R u113 Z2521 113),(R Z6343 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z469,Z3877,Z7517,Z469⟩,⟨Z1356,(R (R Z5200 u84 84) u103 103),Z1356,Z1356⟩,⟨(R u72 Z2071 72),(R (R Z5637 u63 63) u127 127),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2791,(R Z6660 u52 52),Z2791,Z2791⟩⟩,⟨⟨Z573,(R (R Z4368 u63 63) u127 127),Z7710,Z573⟩,⟨(R u29 Z1470 29),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,(R (R Z5752 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6869 u52 52),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R Z7251 u52 52),(R u65 Z64 65)⟩,⟨Z942,(R (R Z4692 u63 63) u127 127),Z942,Z942⟩,⟨Z1749,(R Z5439 u120 120),Z1749,Z1749⟩,⟨(R u45 Z2395 45),(R Z6028 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u78 Z282 78),Z3713,(R Z7446 u80 80),(R u78 Z282 78)⟩,⟨(R u88 Z1183 88),Z4986,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1930,(R Z5559 u103 103),Z1930,Z1930⟩,⟨(R u113 Z2557 113),Z6436,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z501,Z4099,Z7535,Z501⟩,⟨Z1390,Z5224,Z1390,Z1390⟩,⟨Z2156,Z5674,Z2156,Z2156⟩,⟨Z2893,(R Z6712 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z594,Z4487,Z7738,Z594⟩,⟨(R u93 Z1492 93),(R Z5321 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2258 60),Z5774,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6938 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3585,Z7311,(R u1 Z102 1)⟩,⟨Z1003,Z4922,Z1003,Z1003⟩,⟨(R Z1814 u103 103),Z5464,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2467,(R Z6148 u52 52),Z2467,Z2467⟩⟩,⟨⟨(R Z322 u8 8),Z3759,(R Z7463 u80 80),(R Z322 u8 8)⟩,⟨(R u93 Z1293 93),(R Z5013 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1962,Z5587,Z1962,Z1962⟩,⟨(R u113 Z2615 113),Z6540,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z536,Z4247,(R Z7555 u52 52),Z536⟩,⟨Z1413,(R (R Z5246 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2182,Z5710,Z2182,Z2182⟩,⟨Z2979,(R Z6786 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4551 u63 63) u127 127),(R Z7781 u64 64),(R u78 Z714 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5359 u84 84) u120 120),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2290,(R Z5803 u120 120),Z2290,Z2290⟩,⟨Z3339,(R Z6986 u52 52),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z161,Z3635,Z7390,Z161⟩,⟨(R Z1116 u24 24),(R Z4943 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1847,(R (R Z5493 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u49 Z2498 49),(R Z6292 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3830,(R (R Z7485 u64 64) u80 80),(R u72 Z392 72)⟩,⟨Z1333,Z5036,Z1333,Z1333⟩,⟨Z2030,Z5612,Z2030,Z2030⟩,⟨(R u113 Z2726 113),Z6596,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z557,Z4326,(R Z7621 u52 52),Z557⟩,⟨Z1430,(R Z5269 u103 103),Z1430,Z1430⟩,⟨Z2218,(R Z5730 u103 103),Z2218,Z2218⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6833 u52 52),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4592 u103 103),Z7810,(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R Z5383 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3390,Z7084,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33685 ok33685)
