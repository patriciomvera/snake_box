import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s22606 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 112160387203096) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 97318390292621) (lf 8855355995265201438784) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 891790800135438350) (lf 1712209) (lf 1712209)) (lf 16577880275)) (node (node (lf 112711552835723) (lf 98966650126366) (lf 112711552835723) (lf 112711552835723)) (node (lf 29140480991253) (lf 1071941932995690510) (lf 29140480991253) (lf 29140480991253)) (node (lf 794649) (lf 12349079608) (lf 794649) (lf 794649)) (lf 9408965512754617893054)) (node (node (lf 6641530511650192507012) (lf 139649520484396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548467) (lf 1130537662458789992) (lf 1548467) (lf 1548467)) (node (lf 133056612319460) (lf 7674737355146901635140) (lf 133056612319460) (lf 133056612319460)) (lf 3375425)) (node (node (lf 10478164998020038606868) (lf 7896071249239915102252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115624304816) (lf 891787501600555016) (lf 106115624304816) (lf 106115624304816)) (lf 130307900154029) (lf 6346382606463792283672))) (node (node (node (lf 10000343173) (lf 7526983236581629083676) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 131955086458956) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 1098959681529741332) (lf 14430150867) (lf 14430150867)) (lf 134705544077493)) (node (node (lf 783713206178758790) (lf 9371720695450234617886) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 13288824902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 129757942218856) (lf 2056395) (lf 2056395)) (lf 3482023)) (node (node (lf 118207768879251) (lf 1490998) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575917) (lf 7674485120582419595272) (lf 4362575917) (lf 4362575917)) (node (lf 15906676901) (lf 1098987169320435782) (lf 15906676901) (lf 15906676901)) (lf 3375457)) (node (node (lf 999903581552459926) (lf 100067235512366) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15436669062) (lf 78074720927756) (lf 15436669062) (lf 15436669062)) (lf 140203907735787) (lf 86871619387416))) (node (node (node (lf 4765048839) (lf 6641602571436743295004) (lf 4765048839) (lf 4765048839)) (node (lf 3288719405) (lf 16845438984) (lf 3288719405) (lf 3288719405)) (node (lf 134704470204565) (lf 8560226081394077073430) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943)) (node (node (lf 1225023082331226124) (lf 7822239229252087496734) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 101717107859607) (lf 1130534359494672422) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 882796795020214310) (lf 14832804045) (lf 14832804045)) (lf 3473695)) (node (node (lf 7896026205551489900690) (lf 131955086458956) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564735) (lf 114358336749576) (lf 1564735) (lf 1564735)) (lf 15638257863) (lf 3309933)) (node (node (lf 56628540203047) (lf 131953073193006) (lf 56628540203047) (lf 56628540203047)) (node (lf 565257) (lf 8707610877302113878028) (lf 565257) (lf 565257)) (lf 70926084202601) (lf 6715389545532692463640))) (node (node (node (lf 10201669766) (lf 7527136358968959959068) (lf 10201669766) (lf 10201669766)) (node (lf 131954281685166) (lf 882790748511567884) (lf 131954281685166) (lf 131954281685166)) (node (lf 135804116066455) (lf 108862791794726) (lf 135804116066455) (lf 135804116066455)) (lf 2056427)) (node (node (lf 86321931657363) (lf 131951999451166) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719541) (lf 891820488761327684) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 9002902917461288992816) (lf 1843297) (lf 1843297)) (lf 3506477)) (node (node (lf 101715094446217) (lf 6715398563727063498796) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292319) (lf 8707691939896383438856) (lf 12819292319) (lf 12819292319)) (lf 16040943819) (lf 3187075)) (node (node (lf 15772000427) (lf 9372026952319524274228) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 96766553096206) (lf 114912724082885) (lf 114912724082885)) (lf 132507057856721) (lf 98966247473176)))) (node (node (node (node (lf 1138823) (lf 117657945423896) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 139650862661696) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 1071934785230585870) (lf 6510223437) (lf 6510223437)) (lf 2007157)) (node (node (lf 112711552966797) (lf 1294366) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 792714901499109396) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 134153572876356) (lf 1827037) (lf 1827037)) (lf 70927023743073)) (node (node (lf 7822230220957683957892) (lf 1425454) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 130850474541083) (lf 1564851) (lf 1564851)) (node (lf 7047258149) (lf 891820486949388356) (lf 7047258149) (lf 7047258149)) (lf 3522881)) (node (node (lf 846763051944411276) (lf 9371864818334892130348) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940565911115702276) (lf 9076734907762302648328) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 130307497500845) (lf 7526974227183351070744))) (node (node (node (lf 11074117765) (lf 9371657643955939688476) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 123159530176596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 10067378198) (lf 14430134419) (lf 14430134419)) (lf 69826975162455)) (node (node (lf 95668115988614) (lf 95668115193886) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857884217955877012) (lf 16846225512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 135255903092846) (lf 6510321749) (lf 6510321749)) (lf 3457297)) (node (node (lf 100615582834823) (lf 139650191573046) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074909) (lf 81372987424776) (lf 4094074909) (lf 4094074909)) (node (lf 9003074085041038983332) (lf 1044949471350030416) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795)) (node (node (lf 1315106070263595045) (lf 9371765740242601426990) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 581701) (lf 8559928838321111941132) (lf 581701) (lf 581701)) (lf 140203907735727) (lf 9371657641756916432920))) (node (node (node (lf 13355786375) (lf 94568469331996) (lf 13355786375) (lf 13355786375)) (node (lf 7583703087) (lf 1130511267736879112) (lf 7583703087) (lf 7583703087)) (node (lf 1098995421161226388) (lf 1062931984022339606) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577896681)) (node (node (lf 10134659219) (lf 105563719991326) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1130512369932877872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 8707908129171172032550) (lf 6510338135) (lf 6510338135)) (lf 3195173)) (node (node (lf 1253401) (lf 1835104) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 9127854088) (lf 8523358271) (lf 8523358271)) (lf 16040911015) (lf 3285391)) (node (node (lf 10847144912193109417990) (lf 7527091336166825705524) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7047094281) (lf 7305793435686459179020) (lf 7047094281) (lf 7047094281)) (lf 62129722695729) (lf 7822194189957278826520))) (node (node (node (lf 11476787339) (lf 112160655638556) (lf 11476787339) (lf 11476787339)) (node (lf 3557187603) (lf 698140415144149006) (lf 3557187603) (lf 3557187603)) (node (lf 1108003719927611542) (lf 108863462883376) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711438234930348092)) (node (node (lf 117108525670547) (lf 8855401012569777553438) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 1044942876092203076) (lf 12953526455) (lf 12953526455)) (node (lf 123709958095056) (lf 936845488106897456) (lf 123709958095056) (lf 123709958095056)) (lf 3277107)) (node (node (lf 828746454143238280) (lf 9371729710346070769708) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325151) (lf 8560172030501967134728) (lf 17114325151) (lf 17114325151)) (lf 7584194667) (lf 3416479)) (node (node (lf 1417261) (lf 9371810780636921724982) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 127552879132686) (lf 130306155323589) (lf 130306155323589)) (lf 1085498367919587536) (lf 100065759117336)))) (node (node (node (node (lf 2483101701) (lf 9371900836136794882072) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 9371900858127027437632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7584096337) (lf 101165002326036) (lf 7584096337) (lf 7584096337)) (lf 7852564533)) (node (node (lf 918828892453707914) (lf 139648580960286) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973740197) (lf 1130500273559961622) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810587) (lf 129755660517446) (lf 1810587) (lf 1810587)) (lf 8657969217)) (node (node (lf 47830836387863) (lf 131953073193006) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466539) (lf 7305541231908302716936) (lf 1466539) (lf 1466539)) (node (lf 7852564517) (lf 9003074065242245660740) (lf 7852564517) (lf 7852564517)) (lf 3244363)) (node (node (lf 8117414155484147122316) (lf 8855392013067104190508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 116561924366468) (lf 9076842994153359736840) (lf 116561924366468) (lf 116561924366468)) (lf 1080994217999302828) (lf 8855139800492854706200))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 131956428636256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704818709) (lf 8707655918795945803798) (lf 5704818709) (lf 5704818709)) (lf 13798700558169410289718)) (node (node (lf 5435940877) (lf 8855220868584682405918) (lf 5435940877) (lf 5435940877)) (node (lf 31339772698647) (lf 792724804284579878) (lf 31339772698647) (lf 31339772698647)) (node (lf 761941) (lf 8707745998485074772004) (lf 761941) (lf 761941)) (lf 3277079)) (node (node (lf 118208171532435) (lf 117660629778496) (lf 118208171532435) (lf 118208171532435)) (node (lf 499741) (lf 82472499068936) (lf 499741) (lf 499741)) (node (lf 7047274535) (lf 1108013060272865384) (lf 7047274535) (lf 7047274535)) (lf 3228003)) (node (node (lf 125906229502117) (lf 8855301942174068244526) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436399625) (lf 107761535320076) (lf 5436399625) (lf 5436399625)) (lf 1080995317913796782) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 7084333436405832597532) (lf 11208417415) (lf 11208417415)) (node (lf 7583834161) (lf 1130531058946473992) (lf 7583834161) (lf 7583834161)) (node (lf 7986667591) (lf 108862657576996) (lf 7986667591) (lf 7986667591)) (lf 16510779624)) (node (node (lf 14161207443) (lf 9371810767442782191646) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1130531061630828592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 7305739412282139934768) (lf 6376054815) (lf 6376054815)) (lf 3162407)) (node (node (lf 1677910025) (lf 131955623329876) (lf 1677910025) (lf 1677910025)) (node (lf 4228243487) (lf 8707610875103090622472) (lf 4228243487) (lf 4228243487)) (lf 1908841) (lf 3482023)) (node (node (lf 126456052433063) (lf 7527136372163099492404) (lf 126456052433063) (lf 126456052433063)) (node (lf 13758980235) (lf 8560226075896518934540) (lf 13758980235) (lf 13758980235)) (lf 111225898279995991998988336) (lf 6641611576436974796824))) (node (node (node (lf 1946263563) (lf 117658213859356) (lf 1946263563) (lf 1946263563)) (node (lf 16308936883) (lf 747682759824424974) (lf 16308936883) (lf 16308936883)) (node (lf 712789) (lf 130853695766576) (lf 712789) (lf 712789)) (lf 70927023792239)) (node (node (lf 117108525703317) (lf 98967589650476) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 936857584546742342) (lf 12416622745) (lf 12416622745)) (node (lf 15101296848) (lf 882806690624864312) (lf 15101296848) (lf 15101296848)) (lf 3211577)) (node (node (lf 253979) (lf 7822230229749414133804) (lf 253979) (lf 253979)) (node (lf 96718788228421268288241712) (lf 9076680864566774104072) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7584194637) (lf 3539325)) (node (node (lf 59926403964941) (lf 116560447045686) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 738668412804562958) (lf 121509793800333) (lf 121509793800333)) (lf 1085498367650955440) (lf 9371765728147973521432)))) (node (node (node (node (lf 2483200005) (lf 6346391615862070296604) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 8855446067257749012544) (lf 1433647) (lf 1433647)) (node (lf 131956429430988) (lf 135249863294996) (lf 131956429430988) (lf 131956429430988)) (lf 16443662517)) (node (node (lf 3154370575) (lf 7822194193255813709854) (lf 3154370575) (lf 3154370575)) (node (lf 101716973625493) (lf 1107970730551590934) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826971) (lf 129756331606096) (lf 1826971) (lf 1826971)) (lf 3260675)) (node (node (lf 47832447049751) (lf 1474612) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 78074452492296) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 8560226107782356140102) (lf 15638241477) (lf 15638241477)) (lf 3277145)) (node (node (lf 10551960982613777399822) (lf 7527082325669036064814) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 1062924287440945160) (lf 1630279) (lf 1630279)) (lf 69826438324271) (lf 6420178589958019465240))) (node (node (node (lf 1543626759) (lf 117658213859356) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 698134917183275016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 117112149942421) (lf 828744803398647830) (lf 117112149942421) (lf 117112149942421)) (lf 17114783975)) (node (node (lf 3288440841) (lf 7822230222052832739358) (lf 3288440841) (lf 3288440841)) (node (lf 65424633258007) (lf 936839992360697894) (lf 65424633258007) (lf 65424633258007)) (node (lf 761885) (lf 1044925282094219300) (lf 761885) (lf 761885)) (lf 3490077)) (node (node (lf 118209782210711) (lf 1671244) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 96766150443016) (lf 12685058221) (lf 12685058221)) (lf 7986798631) (lf 3342697)) (node (node (lf 125356406513796) (lf 8855355985369596788782) (lf 125356406513796) (lf 125356406513796)) (node (lf 663621) (lf 129751768203276) (lf 663621) (lf 663621)) (lf 1974385) (lf 131951596797976))) (node (node (node (lf 204809) (lf 98966515908636) (lf 204809) (lf 204809)) (node (lf 132504104607917) (lf 1130538755527983112) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426780905495) (lf 135250937036836) (lf 65426780905495) (lf 65426780905495)) (lf 16510681272)) (node (node (lf 29139004497941) (lf 8855355976573503766558) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 1107982275759226928) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101321375) (lf 9002893910262034235440) (lf 15101321375) (lf 15101321375)) (lf 3309867)) (node (node (lf 3825410057) (lf 139652339056726) (lf 3825410057) (lf 3825410057)) (node (lf 12953575599) (lf 7305703361494888349704) (lf 12953575599) (lf 12953575599)) (lf 131957033582820) (lf 3252619)) (node (node (lf 3154485291) (lf 116560312827956) (lf 3154485291) (lf 3154485291)) (node (lf 59929625501773) (lf 666610818766503950) (lf 59929625501773) (lf 59929625501773)) (lf 132507192107185) (lf 95667712540696))) (node (node (node (lf 5167751181) (lf 9371900838335818137628) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 1130504671069667342) (lf 1482805) (lf 1482805)) (node (lf 712729) (lf 108863999754296) (lf 712729) (lf 712729)) (lf 1148555360443678942)) (node (node (lf 99516339626117) (lf 1409068) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 1071965573368102982) (lf 516139) (lf 516139)) (node (lf 1990885) (lf 936849886153408568) (lf 1990885) (lf 1990885)) (lf 3473723)) (node (node (lf 1302683) (lf 100067101294636) (lf 1302683) (lf 1302683)) (node (lf 11806492703664571351088) (lf 8707754990291166740488) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 7315497005) (lf 3506559)) (node (node (lf 59926403915789) (lf 8855392018564662329398) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 8560172033800502018062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852679219) (lf 7896071238244798824472))))) (node (node (node (node (node (lf 1106053) (lf 7896125281440327368728) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 116561118134336) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 8560226076996030562318) (lf 6510223437) (lf 6510223437)) (lf 16577880243)) (node (node (lf 95118293049477) (lf 100066161770526) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 1130534357884059662) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549291054145634328) (lf 108864805060676) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8658083953)) (node (node (lf 7822122132367603810436) (lf 100067235512366) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548459) (lf 1130538761970434152) (lf 1548459) (lf 1548459)) (node (lf 1876069) (lf 8707755023276515573828) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 10478164998020038606860) (lf 8855301941074556616748) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115624272048) (lf 8560226073697495678984) (lf 106115624272048) (lf 106115624272048)) (lf 132507057823949) (lf 6420169582758764707864))) (node (node (node (lf 11074084997) (lf 86871887822876) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 139651667968076) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309199059) (lf 108861718052886) (lf 16309199059) (lf 16309199059)) (lf 1103514964915290292)) (node (node (lf 86871016292486) (lf 6641611579735509680158) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424759972) (lf 16845946950) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 130857453863016) (lf 1663131) (lf 1663131)) (lf 3514795)) (node (node (lf 87421443301511) (lf 116560447045686) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575901) (lf 8559928836122088685576) (lf 4362575901) (lf 4362575901)) (node (lf 16443547845) (lf 1107994368575193158) (lf 16443547845) (lf 16443547845)) (lf 3408225)) (node (node (lf 999903581552459918) (lf 7822239238048180518958) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126458200121478) (lf 7231763265011608305676) (lf 126458200121478) (lf 126458200121478)) (lf 132507192090799) (lf 7822131139562495524888))) (node (node (node (lf 9597689991) (lf 6715389547731715719196) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688749) (lf 1130494775062216712) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269653364932) (lf 936831194455736342) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577650871)) (node (node (lf 1225023082331209736) (lf 8855256897381701435422) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 135802102669463) (lf 1130538757541249062) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 8707755006783841157158) (lf 14832803997) (lf 14832803997)) (lf 3490079)) (node (node (lf 7896026202252887867526) (lf 139651667968076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362592311) (lf 127552476479496) (lf 4362592311) (lf 4362592311)) (lf 15638257831) (lf 3342701)) (node (node (lf 1324087980348203014) (lf 139649654702126) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 7046995977) (lf 747674512547692556) (lf 7046995977) (lf 7046995977)) (lf 70926084202545) (lf 7084324427007554584600))) (node (node (node (lf 10201669764) (lf 105563585773596) (lf 10201669764) (lf 10201669764)) (node (lf 131954281685164) (lf 891797947766325260) (lf 131954281685164) (lf 131954281685164)) (node (lf 1108007568553951430) (lf 130853024677926) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658002029)) (node (node (lf 99516071190675) (lf 139648580960286) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 1130512371275055172) (lf 101717107974297) (lf 101717107974297)) (node (lf 8657838161) (lf 9076689893756261417008) (lf 8657838161) (lf 8657838161)) (lf 3359023)) (node (node (lf 828746454143238280) (lf 95669054717996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325175) (lf 828737106817253384) (lf 17114325175) (lf 17114325175)) (lf 16040943787) (lf 3219847)) (node (node (lf 11745452171) (lf 7527136373262611120182) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323595) (lf 107761669537806) (lf 130306155323595) (lf 130306155323595)) (lf 132507057856689) (lf 9371756720948718764056)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 7896161332227578953792) (lf 130303739076749) (lf 130303739076749)) (node (lf 7584096337) (lf 82473304375316) (lf 7584096337) (lf 7584096337)) (lf 7852679253)) (node (node (lf 774704907278172292) (lf 116558836432926) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 1130531059751780372) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 135253084520516) (lf 1810643) (lf 1810643)) (lf 70927023743041)) (node (node (lf 7822230220957885309060) (lf 116559910174766) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564843) (lf 5239505895649074839560) (lf 1564843) (lf 1564843)) (node (lf 7852630117) (lf 8560226106682844512324) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 990878240020267148) (lf 116559775957036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 936823497874341896) (lf 125908377247941) (lf 125908377247941)) (lf 1080994218402152652) (lf 85772107743256))) (node (node (node (lf 13221601413) (lf 94568469331996) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221903) (lf 131955623329876) (lf 131403519221903) (lf 131403519221903)) (node (lf 1089988771796639890) (lf 8707601875600417259542) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 69826975162423)) (node (node (lf 783713206178758790) (lf 7822203200455068467230) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 15838961772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321741) (lf 15972958318) (lf 6510321741) (lf 6510321741)) (lf 3490065)) (node (node (lf 118207768879239) (lf 112163071557696) (lf 118207768879239) (lf 118207768879239)) (node (lf 499765) (lf 7674512142180183867400) (lf 499765) (lf 499765)) (node (lf 1892455) (lf 1098992666878574672) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 1315106069726666756) (lf 7527136368864564609070) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 7047012421) (lf 8707502790911056789516) (lf 7047012421) (lf 7047012421)) (lf 140203773485231) (lf 94568200896536))) (node (node (node (lf 10134610055) (lf 7822194192156302082076) (lf 10134610055) (lf 10134610055)) (node (lf 4362477613) (lf 891797947497889800) (lf 4362477613) (lf 4362477613)) (node (lf 9003002017000365523092) (lf 1098960781041369110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577896633)) (node (node (lf 12013707411) (lf 7822284265248361283614) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 936845489918836784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 1044926381605847078) (lf 8523620447) (lf 8523620447)) (lf 3260709)) (node (node (lf 13745439023113) (lf 1966192) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 8707601867903835865096) (lf 4228309039) (lf 4228309039)) (lf 16577781959) (lf 3309935)) (node (node (lf 100617059360903) (lf 100067638165556) (lf 100617059360903) (lf 100617059360903)) (node (lf 860169) (lf 8560172032700990390284) (lf 860169) (lf 860169)) (lf 70926084186161) (lf 7895981166252251250712))) (node (node (node (lf 13624270987) (lf 7822338307344378200092) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158069854226) (lf 1130485979371716622) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1108007568553853078) (lf 114361021104176) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1711438234393477180)) (node (node (lf 117110136283283) (lf 8855446048566051340318) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639129) (lf 1130531062973005892) (lf 12416639129) (lf 12416639129)) (node (lf 15101313244) (lf 9003074054247129382960) (lf 15101313244) (lf 15101313244)) (lf 3424565)) (node (node (lf 101165338640520) (lf 7084360466799689891884) (lf 101165338640520) (lf 101165338640520)) (node (lf 1581121) (lf 8707745983091911983112) (lf 1581121) (lf 1581121)) (lf 7315742797) (lf 3441021)) (node (node (lf 26941055131661) (lf 112162400469046) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 130851414065166) (lf 114912724033677) (lf 114912724033677)) (lf 1085498367919587504) (lf 7822239225953552613400)))) (node (node (node (node (lf 1409392645) (lf 9371909843336049639448) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 8265105220901695832128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353741) (lf 107762072190996) (lf 132506252353741) (lf 132506252353741)) (lf 7852433461)) (node (node (lf 918828892453707908) (lf 6420241643651337650206) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517816152213) (lf 891797948437413910) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827027) (lf 134153707094086) (lf 1827027) (lf 1827027)) (lf 8657838145)) (node (node (lf 47832447000599) (lf 139649654702126) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466523) (lf 7674476113383164837896) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 1062957272789778500) (lf 6778560549) (lf 6778560549)) (lf 3293515)) (node (node (lf 1302559) (lf 9371900847131911159852) (lf 1302559) (lf 1302559)) (node (lf 125358017388676) (lf 1044909888931430408) (lf 125358017388676) (lf 125358017388676)) (lf 1957999) (lf 9371648634557661675544))) (node (node (node (lf 1105927) (lf 112160655638556) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 139654083887216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7852433429) (lf 9002803823975835500566) (lf 7852433429) (lf 7852433429)) (lf 17114783987)) (node (node (lf 3288457225) (lf 9371729702649489375262) (lf 3288457225) (lf 3288457225)) (node (lf 65424767508519) (lf 1130500274633703462) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 882795695508586532) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 118209782145171) (lf 123158187999296) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 7674521149379438624776) (lf 12953559221) (lf 12953559221)) (node (lf 7986864231) (lf 1099008060041363564) (lf 7986864231) (lf 7986864231)) (lf 3260771)) (node (node (lf 125906229436549) (lf 9371810776238875213870) (lf 125906229436549) (lf 125906229436549)) (node (lf 860231) (lf 108861046964236) (lf 860231) (lf 860231)) (lf 1144046262788374702) (lf 112160387203096))) (node (node (node (lf 13355901063) (lf 95667980976156) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 1130533257969762312) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839052823) (lf 114360215797796) (lf 5839052823) (lf 5839052823)) (lf 135256306679992)) (node (node (lf 14161436819) (lf 112160789856286) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 1071953475719790619) (lf 1515577) (lf 1515577)) (node (lf 8523603999) (lf 7305793455477668479024) (lf 8523603999) (lf 8523603999)) (lf 3211559)) (node (node (lf 3825410071) (lf 139652204838996) (lf 3825410071) (lf 3825410071)) (node (lf 8523341871) (lf 747672313524437000) (lf 8523341871) (lf 8523341871)) (lf 1621357445551800420) (lf 3228021)) (node (node (lf 126455515504774) (lf 105565196386356) (lf 126455515504774) (lf 126455515504774)) (node (lf 128656552321162) (lf 9076734909961325903884) (lf 128656552321162) (lf 128656552321162)) (lf 111225898279995991730552880) (lf 6715398552731947221016))) (node (node (node (lf 42333143932939) (lf 131951865233436) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282388627) (lf 1130494775464869902) (lf 12282388627) (lf 12282388627)) (node (lf 5839167513) (lf 135251742343216) (lf 5839167513) (lf 5839167513)) (lf 14093889002893308837950)) (node (node (lf 99516071190661) (lf 100067101294636) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526425) (lf 1130517868967493702) (lf 12953526425) (lf 12953526425)) (node (lf 1594336947366314084) (lf 8707755016679445807160) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3277113)) (node (node (lf 221203) (lf 8855247897879028072492) (lf 221203) (lf 221203)) (node (lf 11806492703664705601592) (lf 882780302345797640) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7584194605) (lf 3359103)) (node (node (lf 26941055082509) (lf 123157516910646) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 8781442890692871716878) (lf 130305886822541) (lf 130305886822541)) (lf 1085497268139327664) (lf 7527136356769936703512)))) (node (node (node (node (lf 4630683653) (lf 6420178592157042720796) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349391) (lf 9371954901322555981888) (lf 26941189349391) (lf 26941189349391)) (node (lf 16107962577) (lf 8707655917696434176020) (lf 16107962577) (lf 16107962577)) (lf 16443547861)) (node (node (lf 25840603750407) (lf 7895981169550786134046) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702591025317) (lf 11811553307) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728715) (lf 130855843250256) (lf 1728715) (lf 1728715)) (lf 3293443)) (node (node (lf 84023517546404981246148614) (lf 116560312827956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056347) (lf 6124958618387998687240) (lf 2056347) (lf 2056347)) (node (lf 15638241445) (lf 936857582734803014) (lf 15638241445) (lf 15638241445)) (lf 3391835)) (node (node (lf 86441664369572064459407374) (lf 98967723868206) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1468229559387742214) (lf 1071931486695702536) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 69826438291503) (lf 6715326495137909162008))) (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 1130480481410842632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319253) (lf 8707745990788493377558) (lf 134704470319253) (lf 134704470319253)) (lf 17114783959)) (node (node (lf 5435924489) (lf 7084369466302363254814) (lf 5435924489) (lf 5435924489)) (node (lf 65424633159703) (lf 1130517866820010022) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 1062939680603734052) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 118209782145159) (lf 116561923440716) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058205) (lf 101164197019656) (lf 12685058205) (lf 12685058205)) (lf 6912794663) (lf 3178861)) (node (node (lf 1026919682631049348) (lf 116559910174766) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047094341) (lf 135249326424076) (lf 7047094341) (lf 7047094341)) (lf 62129856946281) (lf 139648178307096))) (node (node (node (lf 83572078723204) (lf 7084369465202851627036) (lf 83572078723204) (lf 83572078723204)) (node (lf 105564995961004) (lf 85221279006728) (lf 105564995961004) (lf 105564995961004)) (node (lf 135804116164807) (lf 11006902308) (lf 135804116164807) (lf 135804116164807)) (lf 16376463544)) (node (node (lf 46731190542357) (lf 9371864810638310735902) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 1130512370469748792) (lf 35737953542169) (lf 35737953542169)) (node (lf 17114587351) (lf 882802292578353200) (lf 17114587351) (lf 17114587351)) (lf 3375405)) (node (node (lf 84122774184073) (lf 131956428636256) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 7674638242969750470664) (lf 12953575583) (lf 12953575583)) (lf 7449976939) (lf 3277175)) (node (node (lf 10994736874783114616842) (lf 117659824472116) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 59928551661581) (lf 82472901722126) (lf 59928551661581) (lf 59928551661581)) (lf 132507192074449) (lf 7822203197156533583896))) (node (node (node (lf 42334217805837) (lf 9372026939125384740892) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579237) (lf 882790748645785614) (lf 31339638579237) (lf 31339638579237)) (node (lf 794709) (lf 114361557975096) (lf 794709) (lf 794709)) (lf 1148555360443678910)) (node (node (lf 117108525670533) (lf 116559775957036) (lf 117108525670533) (lf 117108525670533)) (node (lf 417835) (lf 1130538759688732742) (lf 417835) (lf 417835)) (node (lf 1925351) (lf 8781713129760258621496) (lf 1925351) (lf 1925351)) (lf 3506491)) (node (node (lf 1269907) (lf 7822239236948668891180) (lf 1269907) (lf 1269907)) (node (lf 869299194305118384) (lf 8781541966586139164680) (lf 869299194305118384) (lf 869299194305118384)) (lf 110016382146554406048989228) (lf 3539327)) (node (node (lf 90671650296583557193433100) (lf 9371900852629469298742) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 882783600880680974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986896947) (lf 8265006119719660945432))))) (node (node (node (node (node (lf 1138821) (lf 9371864807339775852568) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (node (lf 663629) (lf 9076734911060837531662) (lf 663629) (lf 663629)) (lf 16309182643)) (node (node (lf 112710479093893) (lf 105563719991326) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412501) (lf 1130538755930636302) (lf 64324987412501) (lf 64324987412501)) (node (lf 778315) (lf 127556503011396) (lf 778315) (lf 778315)) (lf 8658083937)) (node (node (lf 7822230220957885309074) (lf 105564793733166) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548443) (lf 127553751744616) (lf 1548443) (lf 1548443)) (node (lf 7315726437) (lf 8781541999571487998020) (lf 7315726437) (lf 7315726437)) (lf 3473729)) (node (node (lf 85837127663780156267462668) (lf 112161729380396) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115490054320) (lf 8707800026287440527368) (lf 106115490054320) (lf 106115490054320)) (lf 132507057823917) (lf 6715317487938654404632))) (node (node (node (lf 13221568645) (lf 7822131141761518780444) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 8855392030659290234956) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 127553416003606) (lf 14295916691) (lf 14295916691)) (lf 2023543)) (node (node (lf 95667109314694) (lf 6715398556030482104350) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 13959913552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956932425629850) (lf 135255500439656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 100615985504407) (lf 117659958689846) (lf 100615985504407) (lf 100615985504407)) (node (lf 532541) (lf 8781289765007005958152) (lf 532541) (lf 532541)) (node (lf 16443547813) (lf 8707908152260916215888) (lf 16443547813) (lf 16443547813)) (lf 3473761)) (node (node (lf 8191210140077751713934) (lf 7896026214343152943150) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 126458200121478) (lf 7305550241306580729868) (lf 126458200121478) (lf 126458200121478)) (lf 140203907735783) (lf 7895918115857467949080))) (node (node (node (lf 10134560903) (lf 7084324429206577840156) (lf 10134560903) (lf 10134560903)) (node (lf 4362477615) (lf 1130504670667014152) (lf 4362477615) (lf 4362477615)) (node (lf 990909030104334484) (lf 8707908120375079010326) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310192311)) (node (node (lf 1543675923) (lf 9371765731446508404766) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 882802294390292528) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832738461) (lf 891803994274971686) (lf 14832738461) (lf 14832738461)) (lf 3522847)) (node (node (lf 7896026205551489900678) (lf 1736788) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592303) (lf 129751499767816) (lf 4362592303) (lf 4362592303)) (lf 16577847527) (lf 3162479)) (node (node (lf 1324114368627269638) (lf 9371900848231422787630) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 860241) (lf 8560081960708442816524) (lf 860241) (lf 860241)) (lf 62129856716849) (lf 7527046284777389129752))) (node (node (node (lf 1006739467) (lf 7822284264148849655836) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1044920335097200652) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 135251071254566) (lf 999917328870719638) (lf 999917328870719638)) (lf 1711438234930479196)) (node (node (lf 117108257235091) (lf 8855392005370522796062) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639157) (lf 936856485035114564) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450695248) (lf 891809491833110576) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3457327)) (node (node (lf 84122707067016) (lf 7822203208151649861676) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819226783) (lf 7305793433487435923464) (lf 12819226783) (lf 12819226783)) (lf 9224444023324234301610) (lf 3375485)) (node (node (lf 15772016811) (lf 105565330604086) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 108861181181966) (lf 114912724082829) (lf 114912724082829)) (lf 132507057660081) (lf 7084369463003828371480)))) (node (node (node (node (lf 1204363) (lf 139648178307096) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 8265096213702441074752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 794705) (lf 7674521155976508391444) (lf 794705) (lf 794705)) (lf 7852679221)) (node (node (lf 918820095354028164) (lf 123155906297886) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 747682760361295894) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 13154385988) (lf 1810635) (lf 1810635)) (lf 70927023611969)) (node (node (lf 1237015) (lf 117659421818926) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 76974940848136) (lf 1564827) (lf 1564827)) (node (lf 7315693637) (lf 936856483223175236) (lf 7315693637) (lf 7315693637)) (lf 3293509)) (node (node (lf 990895282651873428) (lf 131952938975276) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747289221) (lf 8707908112678497615880) (lf 117111747289221) (lf 117111747289221)) (lf 1080994218402152620) (lf 7822122132363240767512))) (node (node (node (lf 11074183301) (lf 95667980976156) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 139652204838996) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 738672810851074070) (lf 1744981) (lf 1744981)) (lf 69826975031351)) (node (node (lf 1006739465) (lf 7895990176750040891422) (lf 1006739465) (lf 1006739465)) (node (lf 1499191) (lf 1269888) (lf 1499191) (lf 1499191)) (node (lf 794717) (lf 8707610890496253411364) (lf 794717) (lf 794717)) (lf 3277077)) (node (node (lf 118209782161559) (lf 1572928) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 8707529810309797806088) (lf 4094009373) (lf 4094009373)) (node (lf 7986815079) (lf 9003074085033454960744) (lf 7986815079) (lf 7986815079)) (lf 3162467)) (node (node (lf 1315106070263537668) (lf 105564793733166) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 4765294601) (lf 90169349013516) (lf 4765294601) (lf 4765294601)) (lf 140203773452463) (lf 95667712540696))) (node (node (node (lf 11208351879) (lf 9371720694350722990108) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446957) (lf 936833943771676680) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269653250196) (lf 96768029491236) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577798329)) (node (node (lf 14161191059) (lf 7896071241543333707806) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1130517867491098672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 9003074048749571244070) (lf 6510338079) (lf 6510338079)) (lf 3309861)) (node (node (lf 31337759301653) (lf 2080894) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 9002749773083725561864) (lf 4228309023) (lf 4228309023)) (lf 16577781927) (lf 3375473)) (node (node (lf 127005875364007) (lf 8855256909476329340980) (lf 127005875364007) (lf 127005875364007)) (node (lf 1486246156249423882) (lf 8707754992490189996044) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 62129722499121) (lf 8855211858086892765208))) (node (node (node (lf 7453250302387237781643) (lf 9371864809538799108124) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 10403037198) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 127555160834096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711431637323710524)) (node (node (lf 86321931657349) (lf 9372026940224896368670) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288703129) (lf 1130533261996294212) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709958095056) (lf 8707746009480191049784) (lf 123709958095056) (lf 123709958095056)) (lf 3424567)) (node (node (lf 101165338624136) (lf 7527082324569524437036) (lf 101165338624136) (lf 101165338624136)) (node (lf 70922862534705) (lf 8781532959386884407304) (lf 70922862534705) (lf 70922862534705)) (lf 7315742765) (lf 3473789)) (node (node (lf 59926672416811) (lf 7822338321638029361206) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301325) (lf 135249460641806) (lf 121510062301325) (lf 121510062301325)) (lf 8892402629997261095088) (lf 7896026202248525037592)))) (node (node (node (node (lf 2483134469) (lf 9372026936926361485336) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 8855401031261475225664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15034097868) (lf 108861583835156) (lf 15034097868) (lf 15034097868)) (lf 13724904574675183108148)) (node (node (lf 1171471) (lf 6715389548831227346974) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 1130512368188047382) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827019) (lf 135253218738246) (lf 1827019) (lf 1827019)) (lf 70926084087873)) (node (node (lf 47830836371475) (lf 105565196386356) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 8559919828922833928200) (lf 2056371) (lf 2056371)) (node (lf 15906709733) (lf 1071964472044535876) (lf 15906709733) (lf 15906709733)) (lf 3457357)) (node (node (lf 10551816850382935736334) (lf 9372026947921477763116) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125358554259588) (lf 8781713103371979554824) (lf 125358554259588) (lf 125358554259588)) (lf 69826572574827) (lf 86871619387416))) (node (node (node (lf 1543577607) (lf 1277980) (lf 1543577607) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 9372026969911710318676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726246480931749908) (lf 9076590800270807924758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577880279)) (node (node (lf 5435940873) (lf 7084360459103108497438) (lf 5435940873) (lf 5435940873)) (node (lf 65424767508503) (lf 1130504672680280102) (lf 65424767508503) (lf 65424767508503)) (node (lf 761933) (lf 8707755005684329529380) (lf 761933) (lf 761933)) (lf 3391773)) (node (node (lf 100615985488007) (lf 131954281152576) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 8707538817509052563464) (lf 12953559213) (lf 12953559213)) (lf 7449927751) (lf 3309923)) (node (node (lf 98967590576260) (lf 112161863598126) (lf 98967590576260) (lf 98967590576260)) (node (lf 581641) (lf 114358605185036) (lf 581641) (lf 581641)) (lf 1144046262788341934) (lf 1245208))) (node (node (node (lf 13356032135) (lf 8855220867485170778140) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849709) (lf 1130534357481406472) (lf 132503030849709) (lf 132503030849709)) (node (lf 7986667543) (lf 127554355527716) (lf 7986667543) (lf 7986667543)) (lf 16510779576)) (node (node (lf 7748434236364146507923) (lf 7822338308443889827870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 1071953478740197424) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101321431) (lf 8560172052492199690288) (lf 15101321431) (lf 15101321431)) (lf 3260711)) (node (node (lf 1677893641) (lf 123159664394326) (lf 1677893641) (lf 1677893641)) (node (lf 8523341855) (lf 6789194527430081380360) (lf 8523341855) (lf 8523341855)) (lf 16175145191) (lf 3277173)) (node (node (lf 126456052375686) (lf 8855355988668131672116) (lf 126456052375686) (lf 126456052375686)) (node (lf 1679437) (lf 936825696897597452) (lf 1679437) (lf 1679437)) (lf 132507192107241) (lf 7084333434206809341976))) (node (node (node (lf 3020136461) (lf 139648446742556) (lf 3020136461) (lf 3020136461)) (node (lf 16308953267) (lf 792718756098211854) (lf 16308953267) (lf 16308953267)) (node (lf 794711) (lf 11812208688) (lf 794711) (lf 794711)) (lf 14093889002892771967038)) (node (node (lf 117108257235077) (lf 105564659515436) (lf 117108257235077) (lf 117108257235077)) (node (lf 864792845495992472) (lf 1044943975603830854) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1892581) (lf 9002902921859335503928) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 221195) (lf 9371756731943835041836) (lf 221195) (lf 221195)) (node (lf 11806492703664705601584) (lf 7674737322161552801800) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7315693645) (lf 3383707)) (node (node (lf 59926672416805) (lf 131953610063926) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 7305793436785970806798) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1990771) (lf 105563317338136)))) (node (node (node (node (lf 4630814725) (lf 6715326497336932417564) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 9372026958916594040896) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 891794098670321684) (lf 1728595) (lf 1728595)) (lf 16443547829)) (node (node (lf 96217938911371) (lf 8264916051025648255006) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996881045) (lf 11812429872) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056403) (lf 135253889826896) (lf 2056403) (lf 2056403)) (lf 3326211)) (node (node (lf 87421443301523) (lf 105565330604086) (lf 87421443301523) (lf 87421443301523)) (node (lf 9224227824150015983770) (lf 7231763262812585050120) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443613413) (lf 9003074066341757288518) (lf 16443613413) (lf 16443613413)) (lf 3490139)) (node (node (lf 855771350710796430) (lf 9371756733043346669614) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15436792007) (lf 1098953084459974664) (lf 15436792007) (lf 15436792007)) (lf 110621361578709332567834670) (lf 7084261376612771282968))) (node (node (node (lf 4764852231) (lf 139648446742556) (lf 4764852231) (lf 4764852231)) (node (lf 1450033) (lf 1130484879457419272) (lf 1450033) (lf 1450033)) (node (lf 134705007206597) (lf 882787998927192086) (lf 134705007206597) (lf 134705007206597)) (lf 17114783927)) (node (node (lf 5436219405) (lf 7527091324072197799966) (lf 5436219405) (lf 5436219405)) (node (lf 93696104730989123407855638) (lf 1130531060959739942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305037) (lf 8707655927592038826022) (lf 15101305037) (lf 15101305037)) (lf 3408159)) (node (node (lf 6715326495144419672198) (lf 117661435084876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12684992669) (lf 107761266884616) (lf 12684992669) (lf 12684992669)) (lf 16040927463) (lf 3244397)) (node (node (lf 1368103) (lf 117659421818926) (lf 1368103) (lf 1368103)) (node (lf 5436383241) (lf 9396289548) (lf 5436383241) (lf 5436383241)) (lf 62129856946257) (lf 6420241640352802766872))) (node (node (node (lf 9195012228) (lf 100066027552796) (lf 9195012228) (lf 9195012228)) (node (lf 131953275027628) (lf 698136016963354636) (lf 131953275027628) (lf 131953275027628)) (node (lf 118211661586583) (lf 96768163708966) (lf 118211661586583) (lf 118211661586583)) (lf 2089211)) (node (node (lf 46732801187861) (lf 116558836432926) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405154423445291032) (lf 1130531062167699512) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14967038111) (lf 8560181059691454447664) (lf 14967038111) (lf 14967038111)) (lf 3391789)) (node (node (lf 101715094462613) (lf 139653010145376) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114341567) (lf 8560081958509419560968) (lf 17114341567) (lf 17114341567)) (lf 7449960523) (lf 3342711)) (node (node (lf 11745468587) (lf 131953475846196) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 7305586271203111387150) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507192074417) (lf 8855220865286147522584))) (node (node (node (lf 95118293049483) (lf 94568603549726) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638579221) (lf 1130512367651176462) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510256153) (lf 127555697705016) (lf 6510256153) (lf 6510256153)) (lf 1148555360443547838)) (node (node (lf 117110136348821) (lf 117659287601196) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584834534455200006170) (lf 1071971070926241872) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990887) (lf 1062950675720011832) (lf 1990887) (lf 1990887)) (lf 3522875)) (node (node (lf 1269899) (lf 105564659515436) (lf 1269899) (lf 1269899)) (node (lf 869299194305118384) (lf 9002902895471056437256) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507057873101) (lf 5829873772398985314328)) (node (node (lf 90673421238059478307651620) (lf 112163071557696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 7674737325460087685134) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7718199347) (lf 8855301930079440338968))))) (node (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (node (lf 103915728511117) (lf 131954281152576) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192781) (lf 936826796409225230) (lf 62128917192781) (lf 62128917192781)) (lf 9224480056519836713138)) (node (node (lf 112711552835717) (lf 112160789856286) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 85221681659918) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765570287955020955674) (lf 129755526299716) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 8658083905)) (node (node (lf 7822230218758660702340) (lf 112161863598126) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056381) (lf 1130538762373087342) (lf 2056381) (lf 2056381)) (node (lf 7852597349) (lf 9002902928456405270596) (lf 7852597349) (lf 7852597349)) (lf 3506497)) (node (node (lf 103914386137229) (lf 7822338316140471222316) (lf 103914386137229) (lf 103914386137229)) (node (lf 5704884293) (lf 8781587002582412951560) (lf 5704884293) (lf 5704884293)) (lf 132507057627309) (lf 7084252369413516525592))) (node (node (node (lf 10000375941) (lf 8855148809891132719132) (lf 10000375941) (lf 10000375941)) (node (lf 91276186993368266130636814) (lf 9371900864724097204300) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309215443) (lf 135249997512726) (lf 16309215443) (lf 16309215443)) (lf 69826975260759)) (node (node (lf 95668115988618) (lf 7527055295275178770462) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002839869819446395028) (lf 15570526312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 135255768875116) (lf 1810525) (lf 1810525)) (lf 3408145)) (node (node (lf 118208171548823) (lf 131953610063926) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074925) (lf 639585922467348488) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 9076843033735778336848) (lf 15369543845) (lf 15369543845)) (lf 3490145)) (node (node (lf 29140078338053) (lf 8855256906177794457646) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436399685) (lf 7674485122781442850828) (lf 5436399685) (lf 5436399685)) (lf 132507192058031) (lf 8855148807692109463576))) (node (node (node (lf 11208302727) (lf 7527046286976412385308) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446959) (lf 882790748243132424) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653364884) (lf 9003074039953478221846) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9372058511608756486326)) (node (node (lf 3422740499) (lf 7527136360068471586846) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 891809493645049904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 936839990548758566) (lf 1826911) (lf 1826911)) (lf 3178789)) (node (node (lf 7896026205551422750854) (lf 1753174) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592287) (lf 135249057988616) (lf 4362592287) (lf 4362592287)) (lf 16040911047) (lf 3211631)) (node (node (lf 1324114369164140550) (lf 9372026949020989390894) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 663561) (lf 792710508821479436) (lf 663561) (lf 663561)) (lf 70926084186217) (lf 94568200896536))) (node (node (node (lf 9597722763) (lf 8855301932278463594524) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 85221547442188) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 107763951239216) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1711438234930479164)) (node (node (lf 99516339626131) (lf 9371900839435329765406) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719513) (lf 1130517868833275972) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709958095056) (lf 8560226095687728234544) (lf 123709958095056) (lf 123709958095056)) (lf 3195187)) (node (node (lf 101165338640532) (lf 8855220876281263800364) (lf 101165338640532) (lf 101165338640532)) (node (lf 17114325167) (lf 7674728314962298044424) (lf 17114325167) (lf 17114325167)) (lf 1941613) (lf 3391869)) (node (node (lf 1053937981860438154) (lf 7822284278442500816950) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 112713566560397) (lf 114358739402766) (lf 112713566560397) (lf 112713566560397)) (lf 132506789224625) (lf 7527091320773662916632)))) (node (node (node (node (lf 80273610948740) (lf 8855392002071987912728) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709976289488486564) (lf 8855392024062220468288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 925777) (lf 96766955749396) (lf 925777) (lf 925777)) (lf 7852564565)) (node (node (lf 918828891447050372) (lf 131951999451166) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 1130494776001740822) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056413) (lf 127556637229126) (lf 2056413) (lf 2056413)) (lf 8657969249)) (node (node (lf 30238650343447) (lf 123156980039726) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056383) (lf 7231754255613330292744) (lf 2056383) (lf 2056383)) (node (lf 7315693605) (lf 1044942874280263748) (lf 7315693605) (lf 7315693605)) (lf 3342663)) (node (node (lf 990895282651873420) (lf 139649520484396) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125358554316997) (lf 8781695088973470040072) (lf 125358554316997) (lf 125358554316997)) (lf 1080994218401956012) (lf 7895909108658213191704))) (node (node (node (lf 13221666949) (lf 100066027552796) (lf 13221666949) (lf 13221666949)) (node (lf 131404458745999) (lf 139652339056726) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852433477) (lf 7305703369191469744150) (lf 7852433477) (lf 7852433477)) (lf 13798732086116386390070)) (node (node (lf 3288457229) (lf 8264925058224903012382) (lf 3288457229) (lf 3288457229)) (node (lf 31339772796951) (lf 2056320) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510321693) (lf 8707655926492527198244) (lf 6510321693) (lf 6510321693)) (lf 3211543)) (node (node (lf 100615985488019) (lf 116561118134336) (lf 100615985488019) (lf 100615985488019)) (node (lf 499757) (lf 666607520231620616) (lf 499757) (lf 499757)) (node (lf 7047274567) (lf 1099005861018108008) (lf 7047274567) (lf 7047274567)) (lf 3195235)) (node (node (lf 99517413499013) (lf 7822284274044454305838) (lf 99517413499013) (lf 99517413499013)) (node (lf 663623) (lf 96766418878476) (lf 663623) (lf 663623)) (lf 1144046262788374758) (lf 98966247473176))) (node (node (node (lf 13355835527) (lf 6715398554930970476572) (lf 13355835527) (lf 13355835527)) (node (lf 7583703085) (lf 1130517864806744072) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 107763145932836) (lf 1761367) (lf 1761367)) (lf 16443580601)) (node (node (lf 12013723795) (lf 8855301933377975222302) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1044931880975925296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 7231952435987167510576) (lf 8523604055) (lf 8523604055)) (lf 3326245)) (node (node (lf 1677910037) (lf 117661971955796) (lf 1677910037) (lf 1677910037)) (node (lf 8523341879) (lf 738665114269679624) (lf 8523341879) (lf 8523341879)) (lf 15503777959) (lf 3457393)) (node (node (lf 100067236438150) (lf 9371765743541136310324) (lf 100067236438150) (lf 100067236438150)) (node (lf 15772262603) (lf 891789700623810572) (lf 15772262603) (lf 15772262603)) (lf 70926084153393) (lf 9371720692151699734552))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 738675560569667598) (lf 12148170899) (lf 12148170899)) (node (lf 6510272597) (lf 129754184122416) (lf 6510272597) (lf 6510272597)) (lf 2089087)) (node (node (lf 99516339658901) (lf 95669054717996) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 1071964473856475204) (lf 12953526453) (lf 12953526453)) (node (lf 15101313232) (lf 9002893914660080746552) (lf 15101313232) (lf 15101313232)) (lf 3178809)) (node (node (lf 237595) (lf 98967589650476) (lf 237595) (lf 237595)) (node (lf 11806208975238779568176) (lf 9002893888271801679880) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7584194661) (lf 3506557)) (node (node (lf 24741897609229) (lf 7896125297933001785398) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 9530507278) (lf 130306155323533) (lf 130306155323533)) (lf 1085498367919390896) (lf 8855256894083166552088)))) (node (node (node (node (lf 4630618117) (lf 86871887822876) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 9371909865326282195008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16107839692) (lf 127553281785876) (lf 16107839692) (lf 16107839692)) (lf 16443662549)) (node (node (lf 2080497675) (lf 94568603549726) (lf 2080497675) (lf 2080497675)) (node (lf 103916265447573) (lf 1071941933532561430) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056415) (lf 13288603718) (lf 2056415) (lf 2056415)) (lf 3227907)) (node (node (lf 47830836371463) (lf 112162266251316) (lf 47830836371463) (lf 47830836371463)) (node (lf 1400987) (lf 630578723212591112) (lf 1400987) (lf 1400987)) (node (lf 16443580645) (lf 1098986069808808004) (lf 16443580645) (lf 16443580645)) (lf 3391829)) (node (node (lf 10551960982613777399830) (lf 6715425586424339398702) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276964839556) (lf 9003074032256896827400) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 69826572574767) (lf 6346391613663047041048))) (node (node (node (lf 2617319431) (lf 116558702215196) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 9372026976508780085344) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704470319301) (lf 8707691947592964833302) (lf 134704470319301) (lf 134704470319301)) (lf 16577880247)) (node (node (lf 5436219407) (lf 98966650126366) (lf 5436219407) (lf 5436219407)) (node (lf 30239992635415) (lf 1130512369261789222) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241755165) (lf 891802894763343908) (lf 6241755165) (lf 6241755165)) (lf 3473693)) (node (node (lf 118208171532423) (lf 139650862661696) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559197) (lf 675614719486377992) (lf 12953559197) (lf 12953559197)) (lf 7449927719) (lf 3178857)) (node (node (lf 125355869642884) (lf 7822338317239982850094) (lf 125355869642884) (lf 125355869642884)) (node (lf 7047012361) (lf 127552744914956) (lf 7047012361) (lf 7047012361)) (lf 1144045712696983726) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 9371729701549977747484) (lf 1122313) (lf 1122313)) (node (lf 132504104607919) (lf 1130537656016338952) (lf 132504104607919) (lf 132504104607919)) (node (lf 65426781003799) (lf 129753378816036) (lf 65426781003799) (lf 65426781003799)) (lf 135256306679992)) (node (node (lf 1220629) (lf 7896125284738862252062) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 1130534360165761072) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114603743) (lf 8707746005082144538672) (lf 17114603743) (lf 17114603743)) (lf 3326247)) (node (node (lf 3825410069) (lf 131955757547606) (lf 3825410069) (lf 3825410069)) (node (lf 12953575607) (lf 7231916385199915925512) (lf 12953575607) (lf 12953575607)) (lf 16175145189) (lf 3211639)) (node (node (lf 1400875) (lf 9371864822732938641460) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1044912087954685964) (lf 59928551710789) (lf 59928551710789)) (lf 132507192107217) (lf 7527055291976643887128))) (node (node (node (lf 5167620109) (lf 8855392004271011168284) (lf 5167620109) (lf 5167620109)) (node (lf 1089971177462849682) (lf 1130500273023090702) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510272537) (lf 107764488110136) (lf 6510272537) (lf 6510272537)) (lf 14093884494345342271550)) (node (node (lf 117110136316053) (lf 112161729380396) (lf 117110136316053) (lf 117110136316053)) (node (lf 516157) (lf 1130531063107223622) (lf 516157) (lf 516157)) (node (lf 1925349) (lf 891813889879621688) (lf 1925349) (lf 1925349)) (lf 3391803)) (node (node (lf 1286299) (lf 7084369473998944649260) (lf 1286299) (lf 1286299)) (node (lf 11806492703664705568816) (lf 8560181037701221892104) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 7315693613) (lf 3408255)) (node (node (lf 59926672416781) (lf 139650191573046) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 7674728318260832927758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913395) (lf 7822284261949826400280)))) (node (node (node (node (lf 9463472261) (lf 7084261378811794538524) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 116561923440716) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 8707908119275567382548) (lf 5839167571) (lf 5839167571)) (lf 16443416757)) (node (node (lf 96217938911367) (lf 8855211861385427648542) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322458773) (lf 13154607172) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 13959692368) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 100615582834835) (lf 112162400469046) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575925) (lf 7305550239107557474312) (lf 4362575925) (lf 4362575925)) (node (lf 15906676933) (lf 1062958372301406278) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 999886538786652302) (lf 7084369475098456277038) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14362927238) (lf 1107960283714732040) (lf 14362927238) (lf 14362927238)) (lf 13503521126143666995246) (lf 7526983234382605828120))) (node (node (node (lf 2617434119) (lf 6420241642551826022428) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622125) (lf 10402988040) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 891795198181949462) (lf 121510330671253) (lf 121510330671253)) (lf 16577781975)) (node (node (lf 5436219401) (lf 100066161770526) (lf 5436219401) (lf 5436219401)) (node (lf 93696104730988573316399126) (lf 1071947981182058534) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101304989) (lf 8707745999584586399782) (lf 15101304989) (lf 15101304989)) (lf 3440927)) (node (node (lf 7895918115861830975622) (lf 123158993305676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864795044384964764) (lf 108860778528776) (lf 864795044384964764) (lf 864795044384964764)) (lf 16577798375) (lf 3260781)) (node (node (lf 30239724199943) (lf 123156980039726) (lf 30239724199943) (lf 30239724199943)) (node (lf 860229) (lf 7305658327697637818380) (lf 860229) (lf 860229)) (lf 62129856946225) (lf 6641602569237720039448))) (node (node (node (lf 83572078723204) (lf 7822239228152575868956) (lf 83572078723204) (lf 83572078723204)) (node (lf 1080969475564880044) (lf 10403020812) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804653068487) (lf 107763280150566) (lf 135804653068487) (lf 135804653068487)) (lf 2056435)) (node (node (lf 83418980840614172431630340) (lf 117658348077086) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1405158271937314840) (lf 1130534360702631992) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 17114587295) (lf 8707755012281399296048) (lf 17114587295) (lf 17114587295)) (lf 3457325)) (node (node (lf 101715094462601) (lf 139654083887216) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 792708309798223880) (lf 12819292335) (lf 12819292335)) (lf 16040960235) (lf 3449251)) (node (node (lf 11611234443) (lf 139650057355316) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 91268994875406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507191877809) (lf 9371729699350954491928))) (node (node (node (lf 112710479093899) (lf 95668115193886) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864371) (lf 1130517865209397262) (lf 64325255864371) (lf 64325255864371)) (node (lf 696345) (lf 135252279214136) (lf 696345) (lf 696345)) (lf 1148555359906676926)) (node (node (lf 117110136283269) (lf 131952938975276) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 1130533264412213352) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 1071957874974769208) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 7822284272944942678060) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115624304824) (lf 9076689871766028861448) (lf 106115624304824) (lf 106115624304824)) (lf 132507057873069) (lf 85772107743256)) (node (node (lf 90673421238059478307651596) (lf 7822338327135587500096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 8560181040999756775438) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577896691) (lf 9371810764144247308312))))))
set_option maxRecDepth 524288 in
private def p22606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15963308564833f05e40cf41a582f206920cec179033935861988d609b6301446d842c180a20b026efc3631bbd024e32e80929ca30fac1c94e1f823a003a10bc5ff0c8d08461088303042d387601f8e511c3a387a72bc00d011539560248e338a8e0e826b5c51f1c651bee1af8d6a8d731ae417e87290df51b5e37f86d69ca7136c6e64db1858a36c238bc7690e2d36866bb836e887f01546d04439887e10e21d2c04f07493946062814f023538c622f8e308e8f156c397c59f09e61d1c3b1872e9c9f13042234e4d8a82392e02483a09ba3132c6e84e498a66156c716c6310eaf38b43ab4df58bba15623b0c2b30ec237d23bac1f70a1a0f6c71c46f58eea1bd417e4e4786ba0e02722c4ff0b611d76318875d0dad113632182cc80bf056c02f44498892122c2264e438c8611a2720c4c3031538fe27b85b09c7b126c24a84629c770c441184e398ab615ea71bc0c5023538d628a8e3380560fcc1c943f187e20f9c2524e3188b61292717c6330a011d7637f875c9c5b1d8c39784f28b3b19c42ce4df58a7237d26ddc15d1b7538ae35a86bc9c53079418e4187830e0422713c5390576071a160c54305810b3e1b484df0341081e16786d68403081c100831c9c4b12541fa446b843e0712234c469092611aa6d9c0551b651ce62108466859f1bfc39c8552859b0b3418482ce9c47007c7014e21800e000c09e413f800604fa70fc531007e071a70ec6d50d631d2435842ab809e0e82153c2ab06020a9a70dc4bb1c3313542744d9d80aa367270bc12709ba119a70ac0f10986111a4b5c325065e25aa709c6930d0e2572608c01f00b60024047414582b205546084141828a002c0a04dc78c7a371a2c8c0290369040606481008b1f164427b858e9c2312d403c8ddb0af207fc707c76d0dbf1d4436f422983b208a221cc43909493836033808a9c170d7c1634e09802a07e40d54e078192041a702c0670141380e033808e8e170c74278c60304ed13be278848909dd1bf617e870b0df91bb63af86ec831f05dc0c74e0189b213a26ffc067011937f60be8177011937ee21186069bf3019c0514df783be003a6fac2b3038d37ce1ac837a9be31b2c3aac7490ea937be136831c8e6f16cc39b4ded8a02197c30084a49bd70d141b84665895a19926f4c5b103ba0c726f3c2870a1200640d6476185ba1b4636887610ddd37966f280bd015e2f9a6f2cba1016e2ed26f1c12709ba0692049c4df06d219fa048c091000a024a6f0c4090181357e1b08d5e9bbf197426d86450cf937760b8834d021e065a6dfc3451b7d376e19785790cd5376619284ad0992375e27283750e4e1ca438341a182f2068251bc4d7143719741ae867e943328dc50d8683143128de3488687146d042e0b7843303010416082800702150e1601183838a4a0a6c0dc4063870a0bfc1c1406180c6000c0304dd5805e0e426d2c0531b49374e32e86330cfa124c3034dd189ca19d46e7cd4b0e41361e1298d869b4b11846d24dcd86ce1a026e5c519071d0b0616081d49b93081429081b6853f0a7c0dc4dc786c619ea21ec5df015110de21b843d094937162a181d29b8709d418e4dc18a820e8a6dfc32506e936f636486f09b7703240a146818cba1a02379c7490de52a0e21084a48e8b1d843a24a8195062a042524d978a4e00c41c9470d8e3e1c32364c7630d911b3e2a083a08d3f1a7c367406d82fa01b238cc7490e311aee6cb86ba9b73151c362c54f04651a9636284e50d4a1caa6d6cdad0d7536de2c982369b6b1c842724db38a9e0e826d8c54d03a934fe25f8d3e9b5f0cf40c64dad8eea1c82074c0fb01d2003a6d5c0e501ea003a6d4c1dd046d0636261818c9b4f13042224da58a960e926d1cd9909c936862a783a49b3f10842254d9582ee3652356c7490d591cf63ac873c9b3b153c0ea4d9b8d6a1c8a36ec7690db936663b387229b2f1dd43b24d95866e063a6c9c70d0e3e1b326a0c4c51a813646093816a8cf7197433d472d89e61cb439d474d9b16157c2c645d18e9a17423b5c6eb0ebe1daa6c7c1dd0465363627e84ff0b5d362e27a84f70b5d34ee69d876e8ee701bc2b38d808e9b1dcc3ba874c8e9f03fc1c6844c8d431a843a74d6d865a35b26c4cd4b0ec9361e19a837a9a8f0bb46a34d85862208ea6c1c085031d36060ee82129aff0c0c11d4d7d8086017400280a29af735941b94d798d421aa40604d778e061ad63b486b48d5735941b846a38d461aaa6bac25106e935ce06b8609088d35c62a38053074135be2b981fe9adb12e42b9866a9ad709b46b4c1dd06720c726b3c16f097206026b2c7670e05358e19d80ef06ed358625c86689abf05e409281a09abb148c1ca45b58d8e16ce3b086d0815316cc27d85b4814f029c00480a89ab71dec1b887098d4a1c22372c7510dc91b8e3ba86e29ab3032400741a382f2068a6abc421088d1d9e3b487669aab010c0514d5382e209441a38375033235463808d4f8eea1aea6a6c7790d871ca43614d4b8eea1dca6a4c06f0425351e199837a8e5b1d843964d4586ea350e3b987750e0135060bb80891a7f0cf40c74d3d868a0c8c0b7823f06ea01d438381831a771a8c35c46a782de01d40c180c106f31ad43b486a6831b05dc078818c86ef05dc0c642f786f20bdc1bb4d3982de12bc19181809a6f05c42668347032d34d62b283170949) (q (ReplayFast.packedGroup 6 0xfa41c944a3953a2aac18283170426297471b8a3f1472009454f8491094600941fe81f7157d28e651c802514c20efc5328a610d9e0ea45314e378172297a2e4c5c9154d052e01a814b1c6d2afe1ed898495032a04110821d157d2a0625184990922127c538821f15013dbe0be817901553db61a3837294bb05ec0be800e8b0705f40bc80b30146297203dc07b030515f62be85830a013dae34984ad1af619aa7b4c4dd0c8604e423345618cc215842524e8581fe3a127b3c131026e003a7b2c4cb02de12bc3744f6386c2137409c81a0942f13242658a169ec312bc7ab4f5f89ba049c0cf4f5d89ba049c0d04f5b895e3d5c6cd84e49eb302140c84f57865a01d40c14f55899613344684f5388360fe25aacccf07822d527a8c0ef054d147628e858d09fe188a0ddc52503753d3e1b382398c76136c33e423584720c2c11a4f4d81e23902793c33b1e4d3d2e29186509e8f16a47a34f4989ae3d1e1b3867e9e8b12fc6b14f439a8619ca7a0c35904653cfe0a3816a9e7b1b8c1134f3b83b20904399437b86ba0dea79cc35904b93cde010805c9e6b0d6478ec2f31e393cce11e8eea9e63122c233467789a60d5431686769e5f0ccc176837e9e5b01340e74f2b86aa134c33a4f2986ba0dfa793c0ef03113bce06b8ef29e4b12d43354eb383b23aca33bc1190cee35340cd4db7812a36da36dc6f50db607f2791c2ef06fd3c8631e867c9e3f12ec7674f1d866e0dfa78dc1d9048607fa78cc579096a19b26edc4b51bb51dae309876a9e2f16a46e34e0b8396382a78ac69b09e515fe2c2857f0a013c4e1a486729cdf0d5c7374f118656184c3344f0f84b2391a786c5970ce93c2e28f83949e1335943354f0781ee111a781c4bf1e053c1626b84ea9e0734fc1bb802700fa0384007476b86561dac3344f018dda1afa77fc52307253bf621280d49df70bcc1bf4ef98a4206e277bc3310972159c3354ed3866a094c7694ef588421192779c60905493bc612c8eea9ddf03dc1524eed809a003a2e8c5970ba13bae17980629dd3105c2774ee7853200b40dc45d18ba219d2731c5451cc53b961ab82e906f53b8e26c8d5e9dc30d5c174837e9dbf35340cc4edd8a960e7276dc0d903011dae3b5828e9db310842214ed786f60c2c1074ed581fa0dda769c3590701370625f8dc09da318b43394ecf89aa13aa766c4bb09d53abe6c58eae83a3150c0e84ecb8a96392a764c76d0e260f7a763c447088600bc3ad41b5805a06d2762c2e900c53b0e0868ec18c4a0b2a6cac4bf1b293afe25f818e9d7b014c1cf42e786ae0b9c1bf4de180f2026412081991bc21aa43604ebb9d3e0a246de4d598096356275cc53b0389032e06582769d6f135c33e4eb5809e38ca759c6f50db607fa722c4fd1c893ac601481b69d5f14f42ac4ead8a321562754c5271d513a960168ea49d5713740d14187804e061a14fc02d0a4a0a7a2b1c02b072114262848e94872f149c018839683cf158c0f34ea980620e52753c5191ca1110601784409ca300ac728446b8a6e11aa752c51b053206e202ac0550d9d3a7e1448e9e9d47014c3674ea18a820aaa74fc51103593a761e785649d3715042ac4e9984da0b2a6decdbd05b93a5e3dc86830f753a5600a81f30355006e00d828703593a4e29281b89d2309b41af82ca9d1f12242334e8d89ea0e82745c3391b013a2609080d49d0f146c0db44e9892613a2741ce8303593a1630f84489d0736f416f4e8183aa074c0dc86fb036d39fe29381b89cfb0c2c1094e7b8bce156273cc527036d016e022815f00b539de01181b48d3b1a74387839a9ceb012402e4e73804a0172492c2d3059a0ac449243ff81de0cec262837687f30fe424683fe9ce3161c2f64e6f85ce0dea17ec6df05f939b613682a09cd715340e94e6983ca1402318c4550c61162e27d858a9ccf0d6c1c04e658c3e110a731cd8d0c8d39863da8e5f88ee251a72ec4bb0889396e1b484df0345384607580d49beb00946ecc5190725070e2d981c29b830cdc1bb4d83937a04644d04d6f808e017269ac27301a91dd626c819e888311046ae476980920e7a3b1c0491b811d861e8806c8bab17542ac403b8076087429881c483d707ac13e86d88ebf011402e45ff8cb617fc32c475b8a3e0e4a3acc4d903451d4625f818a8e9f124c22346ad8d5a0002085c4af02151d263498dd88d4f0cb43534735806e1d82399c32f1c211cc63308d348e530cbc6b747278086016a38fc53d1be91c762df87748e3713043a7418182de06020cac171032906660b881988e2b13146c1418382de060a0c2c16f030905fe0b7817e833705c40cd419782e2065a243c729090d1bfe39487268d3b1bfc34e46e78e3e1b9a34dc71f0d351c4e3a887148d531d4435446eb8ebe1baa374c7690dd11b663b486d88d331d2434c47118e921d6a1e6c759079909ae3b1826a89e71cd427946f98e6613ca37bc73109e5121e38e84868dd31c6c24343cd8e220f32373c71307990bf637c82fc8db31bdc17e426b8dce09aa34cc6e904d5076e36c81da80031a6400046978d2e000234dc69b00011a7634e80009c8305dc7204e598a8e0e726fdc65f1bf538262878e089bc705e46f14d8786b2361a69fc1771a7d03560bd80d48c0f197c30346798cba19e233ec65d0cf919fe32e867e831305dc0c4418b82ee062a0c8c1770321) (ReplayFast.packedGroup 6 0x16b42d585009fe316b42d582b69f6b09547da44a7894e358a7f7c66103c20c727f6c33903621874151419582e2353c37181950de93e3e2698f8e9c3f1d943b88ae11ef9048e0918e1e9fd7189432a4fe9808601727f3c57303b207f27cfc0891f3d3f967de8d669af306c430e82a68dc335e436046a381821a8c3704fe384b617ba7f0c0a704b62f827efc11d1df91d7e0b6875f02cd3f762108e149fb70d440cc4fd982f609bc6b44fd789720cc47e78180857f089c17d82be9f5b027c7d64fd5835e03cc1534fd3998e310c1588cf89eb303e47ac4fd181320d447bd4fcf9a7635827e6c6df0d6d3f2e0d78dfe9f93187428045af812616842d74e059c0a000c7014fc78c1219a27e2c1a300ce3e227e1c3390b0a06c410a4fc189be357a79ec3451b7e076479e87009f7f1b8c35940e781ce03e40074fbd9aee0dd27ddcd5106e93ee673c84489f6f35440cc4fb5948e18e42d48dc706ce07747cd4fb3868a0d1c4574e3f89ea38fa0e9c05103a53ec6051823a9f5f0c4418182a29f5b02740074fab84e2181a7d4c2a3054a3e9e01681b69ba709c430c8dd29f4b36c411d4e538c76394a7d1c26f001d0ade6b482710a01065611382b703293e8619784b91ee234ec3354f9f898a06427cdc2331f3608da7ccc3771f32063a7cece6906393e6e02681d49f33009c0474f97831e0ddc0138e029f2b35dc17b473384961cca7c9c0bb175d3e46138831c9f1f02640cc4f8d863a3e2e0f085009f1306840d1804b01490dbe6a8836e9f0f00340a14f85848a243a300c6010a013e0e20c8c9e85230a4418e468189be0da434046f98c2a1d5437c4a318d2228c27c0c2451b7d360e2618d829e3315e478c4f7f83c23a726bdc3431af53df638483729ef713440cc4f798b563a72399c3251bb61ccc3b882f90e120dd27bbc1e10ac93b5619d8ed49eeb046426881969e4b15c47924f7381ee11227b8c4b91ead35b66b684b91a763d5a7b5c5010c82073416446418c6e19042804f1980f207fa788c33b06ed169e19c82550362077410745a38b46169c2804de186a23782786c3251ed51b1630f86c49e0f0d4c7864ad989862b6276dc3291db53c0e28c8e7a80f70cb403d4afd89a62bf2578c34f15e129a61988a689d73010475c4ef389623c42756c5411d593bb61978f189dab130c76a4ed186b61d6238ac1770e293a6e19b818c9cf300c473c4dfd86aa353c6a58dfc9c5f0d6c7ae4dfd89a62bf40cb8625021a119a03dc4b700f5372626c84ea9b47365c6b5820c9b070ddc0c7806701d103ee07d81908d8b09b407e86c495fb0d543394af9866212e435a876703023bcc6b04af1899e3b42577c6370c8215f233ec4d706c619f2572c4bd0826139a570c4d31a9e352c0cb82b50ce5297625b8a5c95b303f430f8446959f0cf47814ac7821e34da562c36104da0494171863d05952ae62d4809281bf019400980de953f134408881968d4f093c3534a7b9b9e19ca53ac4df06d219f2538c61f1e0d29be119823700ce3bb2534c4b90305299631d865494bb01dc0c14a4786ce16a433d4a3f8c7238ba2d7c36909be024c33e85a51c5d0eee0bd817d15a90e9e338894c861b000c1d0420b8b5e18ec76e40ab815628fc2c183a7155605dc0be8a69011635ac0f483bb14ba00cc02480470086011454f853d0a7e082c53a830c87772aac1d38d6b077601740248a9e87770e9c6fe8aab02fa05dc0458589077615621d3c003003e128a105c3a7155605dc0be808b0416291a1d3caef15fa0e9c57c4a47948e29941de86c70b6611ac55c80b714e1299657280b714f5291e62980b714dd0ef600e851303550eee0bb817d0116161c04640ab955602ac1dd83bd1ad6160a1ddcaab077602ac5318a468157160c5558d6b01562992553c2bb134102ae5558a4b0155162e0268df887770eec55580ab0006128c01583bd0bc20fbc2c543bd954e0eb41de8af0954f2b841d88ae48037144c00d4a4b8a820f262f08a4a8777000c36780ab80ae2aac2c18d6b158a2a9c1db83c307762b845638003079202ac5674ad58052003a567c0b314f52b1e5348aaa958b2b3c1e18ac495331a3c6d1866a952f0fa46cb4a9380623722546c7550c2929a61f78dfc893f08946c188a8861b126418b830d0476127c2328a69151a2a4c54b8a9908a208944de4ab18bc6145474d4a758932043424f846d061a0c5c1188a75158e2ac456a8ad9044a11644de4f6f85623aea71bc5e7082d16d62da81aa95eb0c5c182817702fa02340488029041d2ba600f805c95970a642234abf89a6066255ccacb15fa11ac55c4a9d89720cc43354a819aa20dca536c70306dd297e36f87048bab145429e85d48d5b0ac448140df8d5a037a525c5150ab1160e2518a9d14be02bc05c8a6d008628fa251c4a30b062a0451c8a4a953f2afc1df8a9e957f2b841d98ae8953f0ea457a4a398a3e009451c4a4b94960efc54f4a4b954e2a0454e84a3062e0c3428a85e10ab214f42a182331ede292a552c02102cd2a8610e890895032a9454e80bd14bd29961e083c715c9292e54089088b1714542c58558948f2a7c1d68aa08d8b0b9415243c99c660f2c52583ab148d0eee1dd83c307922b921ddca4d0776291a055c317061a05f40bc80ab0d8a0aaa2c1ca3f153a02e42c14101805e0402531c51f147129860d7820c9473))) (q (ReplayFast.packedGroup 6 0x439637f84e4a1c7359417b50e1920a090447a50df8096010c0b45055864a415480e50dd910a091443f50db8ece376a86cc4cd068e13946d68198a1af102444350d590fe08fc43e47ad848a1eb2477c24b048a23ba7c3c0091f0d420e00580030211066e26881190335185e30b9082840308047f350d39e0e362479250cd9b1219aa166c12903960b322c8c591036a062282dc0f103210b5e1a682d68e170cdc79440a18142416a034c0690e1536ee0068dbaa05b020c07681889b770da481682390285080653a833720920da426f81a1058640fc72d809302ee1974866831d00d208040c482391b7543465d78b39015a2f820f3c00503cd433e002800301450286006800b0141180630084a4946328c450250cd819e13c27fbcff71dd50af6133834d0579430626280ed2181356e6ad8af0a1970c9416a8ef3219335946f550c78c3e3bba17dc01f02c509f60b782fb04fa06127cfc33d1f3d03ee261833d010603ea862cdf920d13e3e1a98f8ea187137439c4f3986be424a333cf3906fd07be19381ef051209ec333428f863e0a3a860c085031542fe18f8374a17b0c9433550bb8c6a109c23150b996ba0ecc5ac50b78a9637b216bc6bf0dda0b5a811c1d9064e1b627f3c3371ccd0b5e13382d7204519b6195866c9f2b076419786dd0db209ec7f34edb85b63e5476d436f85aa0dba85ace4f093642c2859c06b2163130420d83faa15f170463640a5801a002c05250ad8c761ce2855c05702c942a6302842904ed3df613a82c8978f0d247be40bb97aa2d7c5e380bb19d1085e32c82170cb5426e22284470c360e4a5ead09b17a9429e20d8c9ea13702f405f8b1697ab2f5405c8b8a9b6f353c6a58db6a01f0c8c8074d679ace358406b909aa14b0cac79240dd81ba34ec77950a385b635dc76d50a184e60b2a84fc5410a013f3e18082ca85fb0d847e7427d850e09f417e81fa9caf009c72b818685f70c9c17d4281850207ea84ecd511ee9426e3048d56a11f0cc4847422d8456097a034c22d00d10bee35986b70dea1b7c17d827b03f5199e37e87710ccd42660e58230a12f146c0dc509584ea37ee30b8dfaa127353c6a58ec3062236da848c51b0421423e35a87671ace0a2c6b0508d8c36185c7f944b38c36196a06ec329096603740c0508b86860dca3b9c33109721ad43b387729b6f0d546db4f75869a3dd23b9ca690ee619aa844c53f0c8d3c060188e7e857b046426882bd1e02065a843c2571be51bae37586bea10b010c05250838c361402014c213041e00a474947318e621402150c029004e0a82840c0b5167107fe19081fe8207000c081458b854a00b41514233846e162c119507f8012000c047507d89a60d540cb4ae186aa2b8255fc355157d41ee26083fd0936112a83cc33b01de3ac4793462b8c561cba83bc1e300fe1d82830c51b0a2e0a9a705c593012a08d20d9c57320c104d609a8e0a81f303e40d982a69efb3df433a4729865e093c2b987291c1f383c3334edf9e560d542698edea0eb0a8429281b6a0e714842c6507184da187430c8f6a9c53198471441d79a96075c2c98f2a83af0d340b88d4f1a962afc15c80950dea075c11b506fa0d20144118506d8982355a15cc34f09a62bf415c81969f23197c7c8506b804e00a41535069846e08c42a481d495071304541506786d23f120f3c003014901a603481e69eb3131419d8f58a0cb10a4252506386420dd2813c361204d417e30f84c320bd3ac62928eb105413b0e26983551a9e352c7614f2186c63c82292c2a10a4a0a92830c32f03fe383c336505f81fa355a82ec2a30a423ea2776c24103b23bb27e6c34906e93c567e681fe83830d243438374837f07040df8f14a0b7012c09e505983b207ea82bc5dd0cb541566b28374a04b09b4812505386b6068a828c4c107e93bb61978eed1c1e3c627e7c4dd027206927b8cfcf1ee1413e35983531a9e3e3a6bbcd7706e50de61bc80c2a063007c81840db89660c8c06d8180a09b010c0238230a09704a47054f859f0a24ca824c35b06fd411e26e81370349073e00481ce80db125403e806ca08b0cc452e50438662359a7d5c4270c6a18647d5500386aa134c8018f2a9a9b0d546a6504184da0b1a81fc1a10096068a81ec7651a962bc262ec49303412a1e62e8be1044a31c2533ca8714b602b4533502f86a21a0c817503b89a20d545788119200540e61a8902e85270a4c18e503784da18f41645035803e08326a6c1dd0462363c04a85931a9a2afa735c0471cd540ce02381d4a0630024046502f8b2e3e3c6a6cd4d1e553fc61b38ff0a05b18f453a502b886619a2814c4cf1e0d169e1b28d688b0b16142d350278c86409609c82caa047043c15e50218006073a80bc26d1fda1bec32f9016a03f0d0c16c83729be337c430a40c984de0324150501d864a19a280dc061169140663128afca02f09b437d835f0cc23daa80ac61f01ee0a9a809c5450c8d404635e8fd0a01f3ef452e500d8a9a08ca6d0c3431b422972805c30b0429089e0de8095044d40261918a5ca00f010c02581649efb3df43bd50059b3a11a2801cd4d032d3b0e57e8ec3032d4006245849b07f93ffe35a824b1ffb1c0c1ba4ffb84aa07741b385a9148e3e6c2a68d8e9c3f0d2470f4db79e5636dc55f4ff9955a2abc37d4ff786ce137c049822b03453fd669d8a689fe7) (q (ReplayFast.packedGroup 6 0x1a0c23c89370c7624c2618cd130752347a616c9551436146428d85030c9a19246169137191a0ea400e8cf71a423a7c41cc42f0d9a15c441c4c2d92aa286c28c86490b97172c616866319b130b61d4866319c130ae6768c3b16df0ac465f4b6196de2d8461b8c47127a30aa5b7cc4b187224f46164b618b96198c619491d923a1a2c4944b5596aa32bc6758c31197a00740a98f6e92ab14fc7258916927b007474f49179436022428c85150a36140c32686490a7e245c49e8b6117322dac3418691075224dc5bc863d1b4a24746ce8b3505622d4249ec3c112ae344c6588d1102b21a4400889551d05245e48b83b50782255c0ac893d1a12345c6598da5002230f475d82ad05623674660493d8d061a4433189371a0e18ec1ce49178ae615c449e89170d061a44331893716de18ec1d48edd16f9245e5ce8b73085e0ef400e891698931a443418a0896c7198c7268cf496ab2d5466783a91c9a33420c2c0610a2a146c3268649054e0ce47a880f302b6085402e818520612d661928fe4969b3ef469c4aa58692133c7a181c09437155c4a541858c9a192428d808f09f214fc25e8f051d9e0614820864692b712f4275495989964394789495592aa0a2465986631961255e677895599e2198c67641859b6206140b5494f997e0ea4661494196ae0ea45ac493d969e198c5a6490d8936123422148fd89aa3bd2445d1451a6520e638683888f73132c88146a18982110a205cc531a560a2467c4403887e190c6ce4185954a35ba044c36b0a3214542ab851b09ee13e432686490a7e100c04484bd0d4206143dc840a8207002c08147b98f721a0c41c8f051d2d20e623f84792276254c31d894e8f73222c3dc440b80c220e420587b8830b12f4775825d227644fc76784eb06b2061424a8f1d07fa444c72b8ae902d920e649e85730ba61eaa350c403097a0cd4350883906fd222e23f914090730d5c89e46a1866a0d7451b837d04a616c22e9c14900c2102e2058159078233c2205cb7316c60ea40a98b811b4a2cda0c2cf051dc2191a044c5510c92193428d85570a2a1464201840b127e252423d836b127a15cc4a488fd066a3b5c256823d04a63d4c037808911161304224844301ae124c24d842120a2100423a8839121a0cc40c286b70d42174c2c9859714362562445d10f0f6e242c31d8e2f221a40bc44548fd91f611d42608ed911f9102e324864d0a36155c28a85190806102c4ad49179b260e22205c47b08ea254489c895688073ba448b840b096a25044a8895b0806120423a87b912ae38bc31d8421223a223c4af84430d0a36d24a0c40b0ae20dac49e893f8d1e252249ecd3319fa32ec6898289003a0ea474f8d1f0d9636943798c4902a60b7a205c917128224fc49d84ad0d1e102c24084750f6624f4717863b0842447444389431b6a110a48bd1470c2625548a1891692ab25548a55145885e344a4aac387228a11ec238895d0c7625528a3d1472292452e23d895aa29315c41c38d10a28f11ec49f51458ae21a0c68951438666023c1bf51418f72254423c84bb088610844ab513f811e3cba89dc4bb227536d62448db4a27b3b3c323513b8886124c275513989823b6289bccb7075232ca2cec5330b3944d625d8d56a267132c192834909ca1c84391872b1a961d9c3848f130cd20dcc312860905a6195a777c26d05c63bba898c36509be396c897c1a1023a3eb2896c325049a15cc7849062a25715041ce512986520602893c70905ed40de172903683370d340cd5049866e41227efc0e51fbd3de60f28f788d8b0cec362431789763722182c3170156159c1828212a24b00446294925821a249254cc4ad1531039e19d80e71f460aa23fbc48108f61fda4cfc34f133d445e1919116910b24dc48e903b110926a61a48345068626a23dbc48108f61eda891c32f0cd144861968182a23f03dc30f8fb92029447626584cd1121446e70f8ddaa23322ec57888d0a02b0bc480a51179aee060a214c0e3085134ee69d8dda953f0d1c54f51158d6a29a4037833904260c4457c4d4995f229a41888d489fb702647ed43a380a60e8a889c0090006022a6dacdfd1b6936b66d684e48a9f153c28050f3899a1acc35a8d4f0e46066405b84e4a1a343448798b1901722e82888c02b072543d66d8846297c32f8487a8b19017e2f9a887c47b08ea253a886c47b12a5442e30e81b10a5144262658dd6a20f0c8c6eb510580a6067a872d0e50ef1440e53d84e4811f0c2417f82a2801b0034003808e9f970ce41078fcb042543861a48dd09d1341ac6ff4df3866637ca137c00704de03ac83a4e11884a3842428c32303052116870888483830c940e0442988523a2241fc851108a091441f48518496090442851018a320e52505d1010fee11dc505510188fa11bc3fc50ff869241527c9cbb51f2543f619d8fa301ce0a9287dc3251ed938461378e109d1309bc74450f9868e0dd287bce79089543a614c90e8a1eb2f8405980b716813e3619c8f8c9e7b08fc79e451f8a3e0e3a879c0b3015e2c32878c0492103008c02e4dad9b5a065a5f0cbe1210231aa14ac0231fd10a4614a8290a1df43544424bb5a1de2ed405c8b40a1df02f405f8b0ca1db0c4418182a89f2731ac7c98b38a1d7012c0269040a1c3092c43e48ef91de4382874cd9705361122873cfa30639318e110821d18c5) (ReplayFast.packedGroup 6 0x7a429386d114a20c641838a971ca2084c52982051c711b5e1df86ee83931b5c0e446ef95521b4628d867e8a9f198432f854e8d5b12b4899467f8cc2197c84f42058cc216e42dd8a53040a41ca31ac6871549174e1d98ada8a6318fc231452f87660efc57145038cc2197c2938500840f104c2ed8091176e174c2098091161a104c0488e55040e010c73986d0835707d40d542078cfe395420980910c6a175c2dc86ad0da200941c985310a062f345e0852f040d1b465d983ab176114c62828e5507662efc2988207840e00ea356c3b3174919fe72a841301222ecc1d5867e8d3f011c840467f9ade00945d846358bbe2eba2e9c4130122176c2ef85d307962f122e9c4130122176c2e983b7176d17d629191348ba7104c04880b317663ad45d045cb8d1a3c4a2bdc2ef210d14de20385711531117e19b818888b70cd412c83808817165c6e84403868e13346eb43bd865e15cc54c41c38cba3fc20d4c53f0ab10616381810b8d6a1d9c0858d6082b313641ad81a080bf0ce46b48fef0b6100d6022802100bd00ce22f8edc802b061400a8033005e0094324864d00620a9c0158003011214fc2ac81591e06178410880350352070c5ce8b9916be0a240fa88f083870ed40e1415982b20a9c1568da502d21ebc20583c7173a0a245a742ad855a0ed41e38d1a855b2e2c1d78b8082b305640ab8b2e83532d3c1da8cb680670054001853f00660e840d48d1b07723422019c0150066007c044853f0ab2179c2f08023042219243268021054e11240018185006a44dc0db82ad050e0a2461042ad923623c40fa888a836f33941d48cda806b14fc1d040338a7e00540018033055a0e8422d4015811214fc2ac8015006a01542ed85e70c9206140db82ad08b63a841de84031b4a08d41e08d151982336c61e82210562240c3218edc88b70f0468443bd87822fea156c0890a7e15642ed85e7030a2e047508b9b16be2c9c1108da5166e3b746d9864316a608d4356405580aa2dcc1dc8b8a80ab0f1c1e08d0c806b02241c9853f0c92061400a81b70a6e0f1c0ac82ad006a0fa41f98bd519d100d61568089072a0e4c260853f0ab206143268649006a3a9c2ed83e100aa070e67280b9179d0156044853f1dba18d422d845f0e6100d629f85591a360ef467485ef1b4a015475a8c431fa6331c16e8c07006a1bbc10e81c2855b02241ca8393098214fc2ac81850c9a192478185e31a3634ac1568da500aa080c7e991251d76314a29bc089072a0e4c260853f0ab206143248b9d170201546d28b53166e054c01f82b10af63c0c55885dd055a2e6c1018537169e0a2416e86d1038d15ee044839316be15ec1f48e3517a915ee5af80890a7e15642bd8eb50bb62c9c05b8b8a8af72d7c2f78e511d422c5c0578b26836f15642dc8033072a0e4c21683d5075e0ed45ce8b8b1d4e298c78185db162e2e645af8b9b03ee142c2ad857b0e7e1d0c3aa869f1d2a2d3c84b81b704f20ce430a82130bea3e2a019c3a9076a2dca00ac01500660b7e1d48c8c83530e641d782de806714fc7258c96802b172c0d48089072a39d46b78e7300c23fa46628c010066011461f818505622f3c04486490292348433f81b90ba6005475d467f829210b413c80f7183a031406f41a98b963a9c0d485d3040619fc73a8fe9180202dc68d41a98b9602241c983f3030a192437881e91cea35bc7398061198a348468f80450292142c1448c3f03520ac46de46f18b9602241ca81850c9239d40308d21223e0a2448c467f9c9a33922e9ce4d196d172e2e583af1d4e327a2e5c08907260e5429f85590c9a19241d785cb1ade01847f48c9f1cf628e42ed83e10b0608d42e980f70372018c108860191de31d22e9c4c11c9e355c249849d0846180474e831106160b1c33f86468b97011473943bd84f206e420542ad811214fc1fd8edd079e082e31a85008407080c73c41858c9a3202044c64d0a322554044818519ee0ea467841858112061448b85190a2a19343248b630752255a044c1850a7e192432685030a36155c28c80891436245c1058955055a0ef43318c88877b0ea43318c92855b44dc13082630ba608640f482ad075200741de88391a410ab66848d17051206a436386cb0b661bcc75c82dd055a330216fcd0d0752346a0c2c20b122e286c04485190a2a155c28d85030c9a192429f82df030a33b46588d110512172c6d287631876190c31d903316de24722e5cd0300c209841318149043207a40d486c70d9616cc3798eb905ba253c156c2ad2065061616f820b122e286c04485150aae146c3268649075225546798cb51a3a0a24347869104c2098c499891503ba061216fc9170a3214547268c308417146428a851b0c9a192416f86f10d9230b41058cfd1976344c49e8d32841730b429f89170c921934281851b0a2a14640448a1b05be1bc436485cb0ec6190c819863b1b4a247461580891436245c324864d0a06146c28a851905be1bc436485cb0ec6190c31d891d185a14fc8198da50aae13dc5b08b550b8624c41058cfa92630ac4656893d1999172e49885cb226e30cc1d4801d19ee3a7c6904c3399e2345c66d828903ea06a2498c931075233cc65a893d1a3924c66768cd719623444144824f03510b7e50d80890a32145428d864d0c9225546168c31190e0ea46798cb51a3a337c1b6828905be)))) (q (q (ReplayFast.packedGroup 6 0x300655f8e0b1e552fee06b913497ab01d40bf4bcf895a41525e6c6831e0d2f162568685224516f62668fda86e319d42de84e483ff1db43b886df0e1207fc17c837097830bcc19b8666977f0d243438ef31aca1eba5dbc12d089929b636c8a6c97630ca48514ba189b642b25b7c2871bce055c6de4b63874211a25b0c0ad169107ce0fb8c5703e631ba0fbc1f903ee3132163c2ff058d0af616a82bc96bf01f4041800e96ab3eb472d4b4f80f201dc4264b378822202a203c80b080e2002593c41111c12c5e7d68236960f0024001808c95032a040cb4b0392aa365c80a42a584da0b8c1524b0189621ba23bdc347048a3eec7ed475986ca1d62361c34706461ddc3bc877b0d6a1b0c3848183157e02bc1ba493189be24c2565c36515952bee11f8dea95e70cdc25f8ebf15e60dda57bc1a3207e360a579c159004e3b42575c0751e2a3d82573c3251e120dd2571c32300ea3ffc8904adf8d1a1eba56ec2f102cd110e35a87671acd040622381010885282e3438a0a95b7092c0e04ad79a9e34da568c4db0cf12b361a4831f09721a1c8514acb89b21d646ac81a0959312fc7674ac38d6a1d9c8218d730cd116d625f8f04838f004401b85b5038d2b0649a868712bd2af626b80a89577190c0968468804f019c0138d58946328c455bc6930d5f1a3c49a467d89f60b9413684fd09ea3daa157c63d0cf909ae027839e816b32745f680b5168d031e06382af04d61abc08d40dfa086037c534474f8e9e3b3255ac3a109f60f4a559c6cf00063762558c4db0c7619e2554c02507212a9e16a908a954b150c8194aa38ae6230a52cc4b9222d284e1a38323095e060c35a90f31ff9283616d8a5894173e046a88f8e922f09442088dd685430d7c0ee826d0df63f640be83050542003c8759098806300c473c8e8b1cfd1fee29f89170ab1128e50587fa87770eec251413f800e04fa3fdca0d142611cc3fd4aa185c63a4254ac24b20c5253e1af894e8f5f0c7c54a45cb9a9e352c69b87af0b952a7e11e8236952b0b6c1b94a9389ae19e224fc323093d2a3604a8a8c88171a2420545d184920d4c2e84a918d120d4c2054a8f98ca32a41128bec951b318c543445b86b6116a39ac4cb0e692a2e3428dda8ccf199c031467b86ba19ea539c3371cdd0c6618c8a72950b080c1064a7f8d1a438253ec34f1ba129e68668f2a94ef0d141ba4a738406083a535c32d03ee060a370c6e10331298e1a383231ae9296654f8d511ed9295e0888c2894ab12bc191840294a312b4524c325080529161ae8f1c94870d0c3a44a418d26407251ec4890895286e1b48238934b080c740495786c2049474c49558c3e3dca1fbc3fd0bca0fda4a7c26321250b8619982e0927b0da47ae4933875a2d0a498c3691f111aae19586ab1de50b8613682e105492476192901e91170d6c79148398bbe024a3d7c10d0c4a11a23aac33305de3ca23a1c7671de51cfe1b190368e6b102427247318996172a24cc49909d51bde311865a8de7135423246f186b63aaa377c2ed1be50b7e16f8c968daf1364368c4bf09d506ae28781aa8ba70d947ae457b89120dda2a7c3351e1d14be266834d1b5901ee69d807a8a3709547454507866615ea281c3650341138e24284e487bb1c4c1ee44a186660e0224fc34906e512760378ff5153911b621784311fad11661978573095a19aa1fdcbe709c62fba1c2c3851846115464a438588a6114461343158a321c7a187c61f0cb50b461c28ee71c9d0a7e2de8e3885370a7c22142998d0a254a10ece13126e1a1449942058cc2197c28042038406081455183b51481080e10280230406425c780821d0a5e2bda10ec20504063c040119097043a0eac554421d8a5e2baa101c205043a0a6c14c82031b2d0a6e10e829b05a20ebc56642d1a102011c10e829b062a010c168830e862b0ebc55d430f875e29fa168d081061e0c64021804704622a8214dc205210208740218af314fa02dc564421d80c20c3c8408043008a011c10286610632197c18a829b14fa2adc54a845915ee146c1fd850104622b2429f821d05a22a9c57d4459a10201141028a95008e2adc187831508b20b4c15882c712410a6e1d9829a88b30814247849d0a5e174c754838515950a6e14d8aa907f74204023804306320c1c187851b0e3e179c11d8efb04c10a6e840830f0086125c02281a5008e081418c8315093a08c414d8aa90a7e14f4168846d05e20fec56b8a771566127c54843fb861e0c541688497034a0fec5478aa114d50fee22c8a7314f20fec542445989422ad45618ac108b20ad411089a48943127c56f8b0707f71164492429b861e0c648408043008e08c4330865f0a02146c0d88ad11a8e23ba14cc29907720ea4579429995c60ebc5734205853243c410242038942123c549820307f50a661e586d10dae2bac24b848f0cc2128418d8527216e2c0c2a78abd1d52365c780829b05322c0214dc279053e0a6c5458add02aa1cd214cc279093a1824727829915ba016439a43838bee1be216ec73f0bee2a32102c6d70da229445248f011d520814283861f14ad081636b8a490a4e153c52185030a8e295424b848f0cc2128418d90b714b214ac780827900621b4452883c5149e2a5c1028a530e7e1cf42ad86f30dee17dc52b829f0706291451e82b302ae0b72102c5030a8e29546cb83d51cf2) (q (ReplayFast.packedGroup 6 0x137c81f82cf1e8e36ec7c4429f895a3b6c19884cb069230e45fd81c1169a06f4807847d0e02055c2858d4b178e0a7c16e87308deb0d24571461584ae3f9a2fdc06f21610a0e195853683f7352c120835303b21bd433a867303f617ec2cd82830df102d671c80b50c291cbe1978355095a13946e887210e46352c3b38afd224619ac2fb85330a1615b439741c9864a0722668ca13016202bc05e90d8999f1dcc3914bc58c122f12666cd4b2031318e1b2912f0eb11cf62bf873c85af0b5c6ee460385e235e2067c0cf0c05091e12383451bad180e02881428b7f16fc53f454d83ba0d9c2d48255148e363c11986030a9a15fc6314cc7814e2fba15cc35502e2353c6a582b90de929ae25c86b30eca29ac54e437189a60d5418f83750e02352c33a86730a662f3c0de83710c1a18443a34cc586e20702661c25305de37ca660c4270a012c0e0868ba092ab148c1c7452785e2255480a861f0a4e195451f8b030b42311c73c420b8c7e082a65fc323023213445404a51868a294265ec1290109069626e8f67034932ee7108468810b01fc042800e996f063417f8f5c849b15cc1264cb5899a12b41928693068e13941ba80b7033119161b48645204932ce09380ef15b932c66ed823f219132b62d28ab0995303c40c690c11e9a0c0403f8fdf0246003c17f9007033932961b28fad0339253e175894e993b03a47204af7866e0d6c57b4c958d1a0dca100c88b0401324e15d8e1c975f1d9c35a9043175e3582645c4d50e7131fe6d5800f071a1112639c45515f9319625e8dc898b30e741cf84f500060e4a613c39318952eee1ce8edd17752b2e19e8d3f00fa0ddc0418aca98330e441c780031d192fb670b84650c7e0aaa5ddc5a515252d862b88691096a2b9a5a3c251201d2b561369026958309146f54a8f8d6a4112276c4d9097e13b2536c251096a15c45734a51848a403a492c40109dd1dae4e0809911c1071e15d81c68ea70d240ec832114d91cf60ee830104e6083c56a8c628443353c6a582208e3f1b1c387cd9b180d1b4e25a86850e6905fe6bb817e8d930c946bd901c85f30fa428f41f18996133447341ed85f207c40f68fbd0305072634981c88d8f12ac39a46a380f2076412086a3186d1a761908bfa8c6314fc00845f384ce1daa2d9c3091b090dc638386ff0e02352c1a4868b099612b41b881bc8af710447ad455f98922b022a8c53f011239ea0d6c28d035914ee2fb8630835b37c40d6403f807e389a29ac31f17f5142631d868088d71784107440b8e061d9c22c436f863e0dba1d8c4d515c90eb61a9840a87370d4c256840a862b1a4c52841c9899a1dea0e2c411077906f6256869315cd015e5f78b61177901066ce90f4807b17c42af85f2806f06bc7d14011806e329400883bf191500ee2bd81a0806f00dc5a3801119160ea47268c94806f00441e08c8a802300dc0178057168e00446b78c64802300dc01e8ca500ae2d1c0e28c95037a010429d8035184e0e140088c7300760c54547806102c20e6c63f870f05620722008c1c5006e00f46528057168e00d41c28469184e004462c8ea5124a31fa0e2c057168e393401e8ca480af00f402b8ca4807b00dc22085510ca100de01b8ca5007a009401b8ca5076639d464a403d87962d1a01bc03d18e600dc5f681c5193a3a9c0578bba838b00dc5f6803d016e31ca05ac73d0ea500f601b8bed0a32306402b8b471c9a009438f8c95195200f429a80b51d4e2eec02e801300ca01146138385018a1a7205ace4d0b66325202bc03717da015c05a8ea7015a2eea01bc0371d42325201bc03b076a2d1a008c037191600445a381c5192a06ae0128e74807700947f44037806e2fb40e28c951d420efc6524037838a32540088b47009202bc5748bba802300441d68ca4802300441e18c8a802300dc0e28c95075a3294008846b007632a475a8bec8023004436986c90a1206ac5dd8d6b194d0eb60e28c9501663a845f641c5992607145a383b1075a32746458ea7195907160e283a9191507160e285b3875e32720e2cc930a76010451c8ea7194e2eec70480af0d8e2fb42d9846b038a32a410c85db014e29d40544cad81722eea649c3b319490b2e31b8275059512ce04484b29913195400a865a98df104c2774c6384aa360215ac0070006050a08dc0c5056a053408d424d865e1a4412690e30cd5315e6e382eb0c7a16842d286170ca9314e19187010e06353c35a8d37029e060261dc2e51875283618f8a0c91170ccc44545a782f2169a626c4cd1bc12ede1758bb6989712ec76c4319860e0c62623c5811efd1166347845883df07e40f7427d865a09f2621c3311acd0d2e1218f94857f0d2c15f4c3d86be3daa61dc35f20e124960de892498731a1c87f4c37865e3c62619c2e5202d0a46101829098630bc48634c2d81e23e7a615c411129530861a38a9497bf0d7411c4a8d9f8a3d32543c3670639088655f82211e5529565468a8717d6087c5ef436f868e0dbc7ba428f85aa099c14740b186460d1c2668a5506ea02c47db4c1d81322fba2e8c4cb0ba12fee1a48bfa980f0ca452e4bfb8d1a44222f2c5d70bca08d2205c41108152ee63428af085ef1c2411e82f6975f18245fd4bad9e62139a24cc2150bca0832248c691225907de248849883eb135c7a341f383e62ee40fb8bad03ea2eba520c4ad1481) (ReplayFast.packedGroup 6 0x14040d8861d1f863fb4154806f05a6035c0bf472d86861f4a271cc43002a3614271872d06ca077419c81791f2216142d18255137a08dc7e58567026206bc24e8d648e5b138c6218323002a2b5450d89a90e5a0dd46f1c24512111cb650d8ad51352378c1ea85b9095e07a438186b50ece34e46c187030ece1c046a58a2d1376407485e84cb0cea1cc4285872c9bc70c8c6f18375048a37ae4e186d31369378e19187030d6a40240c28a1e97f709445fd44e39886005450d8ad509c60c8c2578de312961044128837517f60d0c4fb4de38e061ad43b38d391b0710cc52044e3945a138c51549c184a209144e045d18822174253dca7b100d352639587091f01310e6c2883494ef102443448b9940603744314679848a29da2e5cef310dd12662108f68805312bc6684015881a00a42708d85002a429c1b98679193e105426084ad06e6126426584e50e421c8c3958d4f1a961c2445c85bd0b9636cc621899b1a2e214a621c255180122e626584e50e461d9c35a8c43102d19e67aa8a09095a108427287210e461ad43b386791bfa218c2448c428cf31d9c35a881f0da6310c26088c68933238c25684cd09ca277c4e8887486e7108426d863b17422b446b88462816321e451a88e704a202c2014c40d1c3a361400a844f00520dcc1fcc47b14050dce256910d09960d2427287230e561c2423d8d79064a22e4412908f192900a626d863b047219e464f82ff0616177c2eb85db00521942105c09913590056206801481b30f447b3802d8416430a00acd85002a108426e817914363da40168bed1c2e378c312836507f20dca016c0151c4e108426e8179005a0d9412a81a31a92118c06c83f9898236b410540d989c237aa016cd851436108426e8179155e036426085871b5a12941e88f8905fe0c2c10590c31ece0e3404383f9088a00b424c420b8c7e082a1fcc38d010e0fe200ac40d002933062aa85db1f351ab67548210802b389c2708d83082a1edc4968a1b0d5a155c2aa80150bb6385c6238cc08d5b11ec3568a2c996b1d9c65a4bed824e13745f64e27881a387627090a69c2713f427a863f180f188c3284a7b88664072528c4090cf52746391872b0e12345a4cfc4ad0ef2334446d8a5111651de642b81c910510dce2568373081a24dc265899e86e712b41b984cb1e26382c3bc4373907a250c528891281b312b42108f6906e6103453d84cb09ca1c8c35a8c07208a410c3f980d913a1301e240878694f712043ff4373895a0dcc265840d09ca1c8c39586b50e12273c8048323093e2fec122908f1331273e7c0882c86e726a44e78a7b064a0dca53dc7030d6a120440287e3180e1e4a4cfc4e5133e29ea705c6ff1c131034272493391ce11f43d443b7876e38241d589329c13323c1e18b3e876f320c64283b7167905ee0bd90649bef1e9c23e88e49b333664040800e9be73aa47858214950f19740ee8a869bd313d427c84f704ee37a26f8c4191442327a602c09913752f4e5e98b89015a30126f5c415193d2e1e5c18b870b762e126f3c24504a21f726f0c251048a22c26e1c4110812280255dcabb1b662eda56ac2e515a936f62458e8e9b7706c47d78fc29b3336640074adf86922b7a510c411081228826dacfed1f190a4e1018292933f0d4c4cf49cf939e1fc416a87e2939f0b6416d89ce9b5b1584623420b8842185c1058d9b87161a826cccdf70ec1364e2cb8a209a9336cc75a8d8e996b35244e9412d825a2a823b8c7650ede1dc46a786ff0e1232d26c3c6c711a52a9e18f8aa6824304ac09049d5882227526c2cd4109c210546c1c40d193d360625589fc9af710245114d79899a43842728d778e421c8c39587670e12352c57e8a41217a43ec2fb850b15c239226bac9ff1de627426b9c4091001182e3058e2c9ad71cac38490dd038135a6406847d1459359e1928bfa9acb077412a820c9ab30c2c81f8df6826313741b281a3034204c47d64d57881227f26a8c7671a933bcc5014d47895212ac46a4d3b85aa184c3644a71884213045384d358b52394a090c121001d34ce342868f11d934ae6fb831c9a431a1434788148d4b0e0418580288cf7133435285bc84d328fc2d2867a819f033c118417382e609a43a942818dba0c7c1a281d90502408a68fc6b1000134763198ff29a370b9474846c389721a1c3618afc9a2f0c948478f6c8a9b077432e83670a9a0c72369d0451b361b4a036c36503ba0cf4683803b194a3eb4091806d034500ee08e80e10075030e85580c294270ca40c140b18162284a68ac02502d9344e32a85510cb534465838df89a1b41fc5748f3e8e8f1cc433a85f70a661d1a684cca50926038469a4d07867a40b2396c5f70b3616643968e389a070bcc8244cfd84ae3baa377c2530ddd13ce37384f299f70bcc6c34cf98b520d9c12a81dd0466146a67bc4ad09ca36646ed4cf58d6a3522679c4cd11bd33c63048f708edb1db446f4cef9fb633b67158f608b6316c43404ce581de059a32fc65f1b852b2e25f8aca915b0d1c1a288ac986f17dc716466d8962184c336437b84b20dea58bc24103b230da4dec36502f2161c19c81dd04aa161428d8f910632021c2d18fd9162d1db604c89bc8e27158c6ea875089c7094466243df8af201e43b6876f0e261bfc27183de99b73eb483b4c3984961a7237cc7230e56423c89342dd86d2))) (q (q (ReplayFast.packedGroup 6 0x540c287f508fa0dcc501401594ba113c04d8015018e12b4039811b10fe13341a384e50e421c8c3958d4f0ece1c246ee87af122629fc4ac8533093e08844cc449f895a256453f8533099a13943908d4f1bba1c8c3b3844f20be127c4db90bd203a156c307860a893f12b44ac8a7f0a66133427287211a9e37743918767089e088685e901d0ad615d461b414d8ae242f208dc7df1af21e62039c4ad00e6046c266834709ca1c84391872b1a9e1ad43848197029a20b208dc4ad114e22cc40d8349099633dc4cf8bb109ca224c11e88a30e461cac38486fc80e71f7c3cc8347099a1f5c3c184ab12b2139486c87210e461cac6a786b50e12065c69c8851093e031401c811b002601cc68f40c7935a005625680c714ba17e426584e50e421cac3848a7b002a08844cf4015802a225a37ec339093e0b4c0f045f9813625320a6c3231a7205347b640c79b0219ec52e88c881372d345b184cd013612b427287211a9e031c5638ddf1205031e1a384cd095a13943908d4f032e043439587090e461d9c3eb83250cd243ec792860905a61f7431d8ba1195a377c56886530fb616842ab8fab0a01026e5b18b4d089e031c04d84ad099a13943908d4f158e377c4f5409b895a026a063cb4d16c6133425584e50e42353c0638ac71bbe2482063c4ab089e026e1a384cd09ca1c846a781970e561c24391876721b2026c0b88315064a19a487d821b0dfa17e413f80c696c729743d0837308fa23725a6cddf13fa297457d87f5095613943908d4f13ca37744644afb899a2322242ccf71bb615e42428ec895eb1fcc67b87c294bb2974349893914ba005450d8af512c6270c2658cf695eb12ac6a484e5099617c23edc7db0fa234ec3e94a918672078253dc345047e418a52ec9fd14362824265868519ee00544be49cf86422bea4d8c3251961267e2568d66918b25f4120824f13611eee2cb8a068e7b12b427246a593fa3cec4be45ff9f563f222f8c98f0e66288a2dbc251048a092c4b34137826e38ca13ac1dd04e914560558515060907863b381e0839f3cb40e741e19dee33d20e7c2fd039e0782278c4f11a5514c66cb8da3041d071e29c81c687770fac2944275839609d41dd831c8a2b159c57a427584ea073439e446b8a2a4242213c4891c490eae245848908c9084e80086a083c30bf481081a483730094010844482f701140248ef4807b005476980150bfe00f403140a191c602644e1403d802a0bcc1778427066a17fc77284e100c200f42ab85550c9a02841c0817b014e0c2c84b846b17c1028619a817909ba0d6c1d580878dee119a01ec2f300c20bbc19a8ee517be00f431f8e130ca2108404384150b0e1a92043c63f0be2151c298846909ba02845f0403d807a10542c385eb0b6e13dc0f08213041e021c0dc4427802a2f7c3dd8779084d1eee00a83351cce17fe00a825917be17fc3bcc68f0ef117fe00a825917be17fc21347798d0a257a39ac63f0112156237bcea308c517fe00a8e2f04b22f7c2708061083610345a08c9f00b234820a2c1451652055c59d44279856109a2f6c1dd209a01740119034884f12b4213867b121100f62f8803d0b6d14863ec80990f41146e2ff86f6889b1a143dd4427912221fc548888e87f713846f843ed84261484106413b839604ec22643ab884e42a47f7850082f7000c7108b62802b05ec2f68015030b1a14504417b8bda146c26d8f47143608e45588131014e06141fd858706160bfc26d865d0bbe176c1098be9010e0fb41f583e517c605ec1d583c31b322f940248b18830b146c2f684e11aae136c7a38a1b082a0612310c3cb077e2d9a2f6c6930029146e00a851b09c71a4c271451b89c20054349817f0836286c7a7818489c71a143478a1c88db108473243dd89c23e0a154c17f09c9042e198810a802b0054496429f814e082e0988bee83e3283c23e87fc8217042c3bb4185814e04c45f3417f8822281a098c20b1191036630e85570cb502c63108d9a80a7108423180530e7100560588421002a361430f8fab01b2389c098858504aa168c0bf85870d42311c28d850107d615542f6417f84aa0dcc19c84ad106a33444718ccf1b0d04c605880150c3e0dcc06c84211b0a05fc72780d7026212bc1918cd111c643741a48b4c82631de426584ad026238220bfc0b106e6361406c84ad133e05fc6688d6b1b0d05fe1b984ad02fe04c63958709139d036605880150672361426e8e2701b206140ee836504aa04c40d18fcb1b463a1206cc4dd02f2187c2108e4f09821a8438d8aaf087236b406c4185943610840f488350646061433c8dea830b1c043818d4b0d6a402451189b50e620914312829f1c2e20020bfc8690e6a21d2058c18509c6310c257801506723eac058858504aa05fc2d182a90b0e311c28d850100de15544288e710d6a100439184e508f607c2154cccf095e334419188d30812297403b873509ca1adc473848508da0f72058c1851b0a138c62184af19a20c8c00a80b11e9e2ab461980db06ea094444740db86920d0c46240b1895e334438186b50ece34e406d8d8311ca09444728cc50161036e38186b51a72035c25787671f56334472988dd1fe6036c3018a7a830b138c62184af19a20c8c0c286791151061662184e3095e3344191818511b905fe7d58323067218ec11c8ad1195a0c2418583410b42) (ReplayFast.packedGroup 6 0x251c315c40d0e910b6614384771ec6251a143c94b05ba0b643f489a905b20a1c31584770d2612b44a3849f12c22b8c427847d20be268a315c693048a3e042fc81bd0e02352c36d89f685b30b743f182d90fb10e0e2658343064a1a4c2568f0d21161b245e3850b0e02156c6a587310bee18aa16cc343064a1a4c25682d9123a3c3436487010a16352c4e184cb178e1cc423e85330ab60e0a3f1c3430fc6273c4068a2f048a17e43048a190f5528be24f862d048a18d250cc2d30d2629ec3808d4b1fd61cc24e7c343064a1a4c256836b1e1a422c2b387010e0e352c37f880d099619d45dc84e50b26127c2008fe28fc70d0c34984ad05b2247478686c90e02352c4a686db8a161a4c26586750e6211f42cd859907050a1e4e582870db60b643f046db86860c9434984ad1e1a422c36487011a961a4c3f1849f0db6266a3f1caf108ee1f8a36dc3430fc225bc28586930ada277c26586750e6211f42cd8382850f0b744ee41bb98360a1c1458caf037633aa13dcaef0ca5090e2608c7e83fb047c85041ef83b215cc0fe827b03de090a180c35f1d8507f636d827f1c1e07f206ac30101a91f060038003028d18864e786210f81273e1dc83c5078e2da24dacc0b02a22ca24cccb8307662dd24acc02f07250e5e28f8396858f1ebc1d0427386020b1a072c27301ca3bf2121c2431d6506560ec819490870c8442148c597da3d7a451c3491ab51ae666686b881e709b483c40e381c603cc00746bb8d763dd243fc77d02321e120d7c1af001d21a626786fc90873c6c52f89ce888f12ec223481586622b0a3eac30303c63e623e2c62d128d1efe3df839c857b18b415e45cf86421a1c88d45c38b9e170c85745cf98e2173c65140df81be2ef21cbc39704291f0668583c117051efe13587af8a8e36cc11a47898492379c3ea40df80f201dc3c040c5818a037a39fc2d321f51bc60bb833d150d1b7e31d8a928a9304346454511896a05320d6c5110359044e089811111790d8e25690bc80bf18f4340873f0a9209b40bc83630cba017a149c29303c6003a2d2c3331dc10dee19a837a85930d7431e8dc71dc20ba436f8a470b4a0c040e982c88dbf0d7431e8ee105d23f3a18dc31b14ae22ea351c1e30d6d169e19c81dd150a169a30ac58b05463a1c32945f18ad6397a2f7ca8f0e450c6e0898c2885732bc44f241ed899228ba09dc34902760c9470f82b903da2a7209dc70114d6418a04dcc330636026a099c4ad092103e6321835f02ee0cec172844304da3eac68d813b1c5214040998c3b0a4a03e400782a303c60a4a2b5c0151271075e26681c482af1f147ad8788802b055c00a8a2082af13840eb8157002a17bc50d856a8bdf2f7c00a84e1083200f40ab858f0d4615e464c4015802a17bc69a894c8bdf1a140abc40907ba00f43e381571436075a0abc4090bde00f42f881568bdf055c2558c3902ae075c01e85ef0d8e1cac3848325007a183c16c88f28bdf17c425586c70e561c2461c8adf15aa23c20abc15714420f740ab803d0b1e138420c86de82af10240eb801502ae0f7401e861512f90f7603c822482af00f437884ab02ae0f7486d87230f5e13921eec015007a0f742838257007a12ac27084cb09ca1c8c35a8767208a210c4208a7d0656164c3358567082a17ba3d7c4cb07b91bc67b181d687bb263c03d887483af1ebc3788481101a1a1420483dd0902075c01e87bf0ffe1ccc3e747bf807a12ac227840906aa13342728dd11aee2bd20ebc481002a0d6412b85071d8a00f42668815007a133400a87d70f7e1f04363832b03ae1c8240ac7cf0faf102467b46a389c21a1435147259c563d5a36fc6df19311bc67a780148dbf15c44c646b99a96353c83e8c01021a401235bc35f1bdd16de349818487bf376c4c54275840609d20abc97d00f6218a04dc2e50135054e19181570b6e3db4359815315ad055e69c83230b6e055c7b640c1904601ec44b4015802a2f7c06089c3002a2f7c06083df1445031e0ec8579018d1a8e49f899487bf03041ef86b7018235ec00a86a3012a1bc447146b7807a24021efc0c1007a31344c741fb989a21320e7cbdf11c5064e0b786b91ead030634280c1136a12b40608801018200541ef80c10e4a064c46984cb007a00540e7847d065e21a40b78f571ee23e8403a86b30d6e142c2b686df03f51c9601e89848327064c242c0a718390f7e5ef8a2281831024060422589561212060c03d095600540608bdf044a1f5c1ef8968844b00f406086c70e461d9c5458962839f0cdc1ad84dd039d0306060801517be00f479d898e818312ac1a98dd1002a1b1c01e872506b613740608337039f2bdc82981e71c06222c0d08e07031103061ad809101821d3c04a822505fa073c5e147dd9bb62282392c4ab0cf63cec44b40c18e4a1aa439186b50e9e0304120904510911f6e26588e28faf376c4b447af89021e823c1c81508fa28d23a7c07700f2212237ec68321a51a2634689588cfb1a44536460f86923252305c34d197d17e63498bce8b6f12bc629414d8d22053214ec5b711890a4e14e82928ba30bb4672426989f609a22bac6890ba115ae2718a1881b70d1c06d449f807a251a221c35f0cf90a86198844283ff0c840ff4221868e2a0208dc4bb0e9d031e1968aea81370ce41504073868a0d241a388b2802b24e420480150d26)) (q (ReplayFast.packedGroup 6 0x3dd43f241338d261a3c3fe410b901e04cc3e440c78fce40ec40240c18fd640ec408407b928e005608581cf00be242400a8bdf08361a9401e84cd1fb61af435a8685169e29a40fd401587aa005403d803d17be1714342882911420904063407b807a030420d82d90da601ea20dc03d07aa171400a40c1807a0f5400a82ed0e16030216ccf3b1031073e16c81cf0216242402f841b007a2f7c2d085c50d0a21b42668cef1311168634280a107fe00f453885a1099a0d440cc86bd0d6a3d8448045a18d0a11ec43c441b9212073c256840d0cf50b660e7810b1212017c20d85a10ad600f432882ef0c3e0b6406c8fa7228519465ef86851ad1168602f8485890a2422114c2410451106e27080a7081a106c04c8be6839f017c2d081ce8bbb15542ee85e31d3a14022d0c8d314e211ec46e45758b42238a0e7c10b1212017c2ba82ef066600f40e786850fba0dfc18480d91f52182430f86511ee2208a3eed05f132d15d65ef8d33007a15d43ee88968aeb00f482f89331bee15d432847dd8fb62c9c7ad88228b43165c470410b8216251a0c2c5f11005042e08589571212017c0c28693030a25ac2d086a5895629422d0c03d0b421a9203dc8a100f620a2352d0ef1b7e1c0c38387670dfe1b1c3ee41858b42061401e86a492d727f434989fd11a61334192877a8217251c08587318d2624b2085c10b0e6217360e489088217255c484873112d626741788a710b42280c24f8351099a2824431897d02161734339499d89021fd24b5d05f07f11cc602f87310d262322398c05f11be017c4848731093e0b6406b905f1192267438186b51a72208a44cc47b11311cc602f890911921cc44b546518f2e11f444c45a19f5618ec6568ab10b4217fc28085570ca1267653d88968e633d64262833b119200f486a8dbf0e02352c4cb842905e203bc0c8807f010a04840b4804908d2189431d873108f6239a4cbc8dd08fa1e824b5c03d104612bc69e889692af2adc4ab894692d317c43d2496788f621da4abc05f1212255c50388e1099a0d14122876b0332353c3808dbe92af242402f896712ad236e3ee88da92cf259c256896092cf12b424f83450922225a4abc05f12ae23224b0c4110cf5255e01e8681899a1f8a302c41111c917363128cf10ca9171619982f101de3c7422f83091d6113c620882a0863b17142e68a78818b0bc46568a65156216842ff4039807203140c042a1823214ba0c4c2a10e45032e0bc8d07067a00ec6af903f20ce35642788189063a1a0406584f90b5e391213bc60504ed24c620489d4923b10444ee472783ce1c9a02fc05f1231240e34289de90ab281c4be84110d4d213e50a880988de283a400c1c512f91f8e47a81c512691f7e2378a028fa718b449347d188de28aa3dec8011bb61f1a02fc05f111624b2047c6531d0e023a2bac5730ae91e262068f5a8e8f0ce436e40d19c2203ac0688e4e8e67132c43a46f589922022097c12f1c211b26438846f10dd1a36190823f20b119160ef87608c6715ac40445b184be0a7463a44ff882221ca167c3211091091e265898e80d70b3c08e8e5b127a137c32e8179098a32a4498806b094a10ac27c84fd09fe18cc2d785b082c7286c4a34083895e1a3437a405f80be058c0418247093e10441288645198a1d244ce83431f82265a322c2511239091e0b1805f0106266c1a284ad092225ba041c2f10d9219040418325095a127c26486950b720dac20889171532139412383430ace1c8c4278261222907861a1819f8d2a12bc1918916817b2bc431687770d121ad405e8850816b0d2434984ad133e11bc20480b482c7067c02f899b0d26191432082f10106127c0f08163122107864d4891305e21d1c11e81e08c830ce4178817906c209b44ab8fed1fde19020f0c339120620b457881e10eed19163228967095a1a4c39989b907fe215457183490686271c56289a68c8b1a4c17886450db612b456a8cb313521e244b48ae310ad1e263a3824b12c51d1e26584ad20aa06f40e0850b0e02352c3a3472d8c6e425236ec2f10c3e30c4777865b0caa09c484440b5864a13241ba9055037a02d4380440b85e2187c6188eef0caa196c13885550c8d067e205862b093d058e26f82f10b5e18748338dba816b352c05a408381de3c9c788808300fa1224091819f210a058a315c245068a18aa05ac50b0c6a19d431380b48817102c349836b12d609141a2805f0cf21c0437186dd0e5a0da426f80931436396c7e28593128e02547a6846f045225c2396c24513be10344cf46dd86d625ac33c87030d6a21647b0896e8817017c1b5840b0dba097c349824518e91b76178864581b216ba205c05f0d2609341928245068a102c3228cb30676251c0c684ad0992375c204846f144d19161228345064a19e438186b50dba1914426900f131119167b08b1710d9102e12683ff095a21d469e898e850f18b431a424d848a0c9434684cb068a12b42068dd680bf0a1c2dc836b0fc61e24208840b0fa233143ef824d0f7a127c02f872d0e9109362dc836b0f1233143ef84ad09220714126834309920b4c3e98645128d102e205849f123b0d14208874888171f1c34a840b14f51f8e3f18477093d1f8e14386c984a210442dc836b04be138420d8c6a85b3187c8364287850e0b6436487d115aa1b6e23a89468d930d1412287e115aa) (ReplayFast.packedGroup 6 0xd947ae8947223e023e237894480a3014406380b104f2023c76981331f6a1132028c0b104f2023c7fc805104f2023c058849f018e03447da80bd1daa030205ec0b101a209e40478fb504aa16e4661803d093e031c19c81e900a2039c05e80eb019e1e12075c0c70162034413c808f1f6a00f402881e9093e16e419c8cc304aa039c05e903b019e1e4a05ec4ad0f521e6c3be80bd0169034613c808f0162330c24f84c9018e01440688407095a139439087231a9e1d9c0e780df1eea1f9c0a687ee81bf1e7c0a687a681a309e404780b11986127c26480c700a2350425680df01a203ac3f284f10ff903ae25684c9005203fc3c840e7839e1e1c3b986bc81bf1e9c3ce879b03c21df2067c02901d5031e23b849f0163031c34980b101fa17c413c808f0a0e1fd2063c0fd016209e4047813b018e3d1c2498ad901bd031e058813b018e1b1406f40c781fa09e40478507016217c402880cf01ce031c0ab87cf0fe21aec6ed4157816217c481d87e881cf039c3d4903d0f35033e2b589691006204c06787f8827702c42f881fb0c65033e3e585cf0fd902c607e8279011e13842408507019e11341b38d351ba63d1c52384930c7215f47bc8a3f0162055a067c0fd04f2023c283848100a2138406783670b5234d46e98f47148e124c31c857d1ef228fc2ab80b10bd217ac25684a3034a100411e8a48819f120409d80cf08ea204a067c0fd09021edc30f805104f2023c2838ed50276016c25681e503860d7c13682e508863b0c39084e50802033c1c581e30c6e37ea0e1c0eb08ea070a0f2c4750f4904ee07e848100a209e404785070f6e3b547d584210162078c40684ad0f4204ec3fa41e38b4609b41728443187a15f47348e9c82771e2c3f4813b0f8d070e3c787cb02761fb20d2c7a308de1e920c2cadb07062b8438041578d26128a0a1c8291eae228209acf7513e903fe192891681fb03f4240880a81fb12043e3805103ae1e82063c5f10ad6031c0c240eb88361fe2073c79f1bb61e5a068c347069a1f9202dc4c919e5014613c808f00a2016c0688ab9137a17c422640d180b6014413c808f01ce0d9466184e30cba3f640bc81dd06723e4430e8c33007a034407e8b5481cf09e4047805b198601442f8813281a30d940bc81dd06723e4466184e30cba137c04981c314ea3f642c481b1011210ac88583f10429032613686b704060a8a02dc05100b616dc16e84e11462014202dc279011e016c1b2850706660bbc1be822b0126032202dc05b00a209e4047888b04c62ae42db40c98ef2014202dc05104f2023c1b284a109c2396c10e405189c209e404787b700a203242f8805b04aa191a02dc56b02f230cc19c81dd0c3e0d94068809d013e016c148820d01d603ec07340eb9bfe03fc15a802b0342124c51e405b813e027402d80fb21f9016e19c81dd1d12298402d40d182f230cc36940c984f2023c02889bd1c4d016e19c81dd06ca05e4369809d013e3eb48738e1104060322028c0510ad6251c26485f11ae61a943d5405181d609e404787b706ca187c02d805105ca03f40d28e6080a3187c1b280d100a209b4221813502ae003c7d6819d0346078c0a181e5084e0e2c18785dd0c6e19520f2c5e304f5050e2f385df1f4a194a028c61f01a20d9407e81a51f5a0d940ce83650c3e03f47c381431cf23ebc068800f00a2415c11d41439f0e0d9407e84c11daa022c0d1849507ed033e26086a1121a050c1fa405b819e0b943db8279011e187c1b2805b01fa03447d640fd89820e3407f8d9f08960ad462e405b84f2023c1b2819d04f2023c3db861f019e0b940f2836520de078c02d81ed01fa3ee487641ed811643420f2c4c1071a03fc6cf868e82af13041c680ff0dea112c0a1c4230af904be26581ec81d70c6c3db8ed501d6098c3db8279011e0ccc177826f05c23eb472d8279011e1edc27082ef05c2069430f833304de3eb4149836520a6329424a8f870286022c02890b120ba0c440ab40eb8f6e187c13c808f06ca138406782e501a21c6c6528fad034a3e1c0d1839b0116124c24a81e50162163485840cf8f6e187c13c808f06ca0b84067826d025e04d46528fad001e078c1188db10ca9033e3db82e10982187c13c808f019e0c0c1cd8fad084a03ac15340cf84f2023c3db82e1034a187c1b2826f194a3eb45aa80cf04e218520d2c61f06ca05e426e80d1155e3eb40d28a8285c3187c38d429386660d940bc826d026a0b84151858b05251bd61c680ff20d641ea30ec61d0de90c6e2f8856b06351bd67f980928da707741cd40df8ad6251c26485f101bd1a962f88cf70f651a3e1b282b50339191e2038f8286371bd418d45bd8c323e722d0ce2918750e6e1b2906f03390dfe12588fe84e313e47d4831104e2404c11b41578e9a08ea06fcd730122037c0ab431b8be212b420384e50e461d9c3de40cf8622033a0d2c3d10349023e18d808f089a1d542d0408f8636168403d805f0eaa0e6c1778333089e018c770837f04b20304184861f0b163ea404784f989f213d432340c188de03021cdc05f121201ec2d0831b0eaa0e6c26485bd1a9e12b43908b3709c90e6e3d3839b0f51030606087a2854f43dc153467b9186116444a45a1921216840e4831b0ca3017c3ca45a186361fd220dc7e520761ffa18dc47700f50b660a0831a83f711bc40341cf8f3a))))) (q (q (q (ReplayFast.packedGroup 6 0xcac1a18cf7122e2642091c98713da27fc1258a42823b035400689d881ff280c4d8898a81ab010449e81c280d700ec03540418116340c07f80d500820474265808b02420d4c09189471ebe049c7ae82ff1f2e36f431286730eee1d9c1ef8a1e824703fc02080d5023a132c090835301f2262c50182410e9104864b287d7136d04764c98a271e762712020c08b098a035402f80ff023a11d44a38e2f1ebe3d747b1809505fe0d044f8898b140626ec0c7826705aa09040de85f900de1d4c0b98f3d0ada15dc306804102ea069c0df411d81fe28b206ac0ff011600ec06a80f98812287a06ac0ff011600ec2e98947001a12b451689d90656035407c812f09c903e639087231a961d9c578866b13da15e44bd40d59abe049417580f9091203b417d818a8077430401d811d19b6048a01dc365194a0684070803b0926035207fc1c31c5e174c12d860081f3357c0928d08811703fc47d80f901fe04841b484df025a01d450182f30342068c5de80670116009c00f816c825b03fc41b4121824203fc4c5886f095e34f44dd4121824203fc07c8ff712fe286c4a384c901f203fc55c813b0af61f42090c0f91436251c26480ff01f23f0455c8121025a25ec0f08990825b12bc571857b068627e2090cab90276212a07fc1c3143603e60968e2f01fe03e45168121140504b607f80f9025a053402f8185145a262c257807513760d4c0ec824105e609f4640418580be0ca42578a11135e25fc50b835303b23d840c986b304ca099c6a589e70ce604941b082eb1d81053609680ff01f2280c097898b0af633f4515412d81fe03e451681218106262a07fc86f01f303e407f80dd0242003471789d28243003423789da81ff03e44a680dd001a020c4b740f981f2218c71781c281f303e4090805f063e0dac41f80ff06ea11bc380887110a621245db86e305fa07641134121868a0d2442b40ff86d620fc42990cb10b903e62e981c281e72bc46a18aa681d70b5445140b195e227d203fce690ac9003613c800d08ea01ea020ca7b14be1a3201ccced1fa10036028911f01620034028803901e6010407580f900fe251c23788c10496053414388e680ff010407c80eb016200340288039095a03cc077812d00fe0694381876721ae30e446d40f98162003443e40eb808202c40068051007212b407980ef01d603e44a384c901fe11bc30284e481ff1c8c39587670e122a541a1867a81f302c4028803901de0034079804101d60dac25682f1025a03e451081a50e061c1c3b386ff09ca132c46d40eb80a2225444f8411068609446628749114204b444d40d981b211bc4f340d9a07611bc508407f9f560bc421480ef067601fa006c039001a010402880ef18421c046a78d37021a2b72020c051007217141fc400d830a014401c80f312f2014401c80ef001a10a417880f30b8a04b44be8fab0676010403fcf59098a41d40c88309062201fc042812121be05a4023823b01b2168a020c90100821b1c47b40418e421cac02082f70d7101065708900801b014401c80f3008200344a380ff095a0d1c24880eb13e903fe0068041128e0d1c26684ad08de03fc4c840f381de0cec0bb826d06be16841524041801a0dac028803905e2010407c84ad01e503e621480ef06763d6426290750322098c0f240f3864228841258402808300341b58051007203bc09680f908520d1c17884cd067612b413180410d721c8427281ed144101061928917132900360288039094e1334077800d148a04b44a3804101e611bc0e28a0e81e7260c278897680830d9c32e82f101de0cec0bb826d08860a9429285bc801b014401c80b1094e0bc42668041128e03cc006826303f6133439087231a9e1d9c7ba81d51e72073a0fdc46f09ca104450741cf838a27d2079c039016201440e7800d85e203bc22f83ff20fe003407981470ba10106020868083db3d64262907503220796184831100fe0214090904d02d10106028803901f20bc4077833b1ac6117c1ff83590ba2122c2448eb102da043402083111c4608ec2c99003144214bc49441e38e42353c7ba89e483ab116450e41cf92fe11bc4c0418191ca11bc4744157863a3312099c3310d6a1d9c8158180825b0bc47d5863b1ca616b42d58ff30bfe418432b4039826612b40968849005200e40ab8185928e11bc4c5415797be25f201cc15704f201440a484cd0662263420884e50e421c8c6a786b50ece410c6b08433132641f401c8abe82af00a4283897c825b04cc0ab812d030a133427f83bd12cd061669a86c88277071443b412d8266055c0968507099a0714439412d899a0864028813b038a061443b812d038711bc4a34185899a0714433887b030a27d209dc05105e208642dc81c3128e11bc43c8865030a308442f813b0e01070e10c8051025a16e4431885d030a21d20abc133099a1e2209dc26d060104ce05888970162055c0998507016235b44704133895a02c4099882300a23d5c09d86b508de1c0c4a3812d1192069612580db20c505f606d8374825b190c096413b9196020c4734133826612b405881571f4235b40a6813b119e2a8c1a18ae282af11ec412414d9a6a251c23788dc82773c5c47041338162226207ec4f31ec903ae84e8c2081cf092c47c40e382320882068c26d2096038c067c17d0d4503060ea8234817b186430e40b180a2) (q (ReplayFast.packedGroup 6 0x24fc01c894a811f104420488d8811b083c108852903be00ac1f5808c80731cc45ef894703f600e4398809f011d016e20489ea807300e4164873080731cc40c5835d007216a412b81cf1c8d00e63988bdf128e07f402d814111121cc42a780a7121202645ed811110fe00e43d5405b8e620bcc444873106f62f7c4a381fd00b6258c4d08853095a1c947ba405b97be016c7ed86bd06a205c41bd88f90072408c133885c83fb1cc45228bdf1cc107ee23b87b483db05343da41eb88ee1fd20f2ca471e2e18943fa89e505ae23220f0c2551b1d075623b878a833b0e7c75e804f0339073e1818f9a83870a3c3758f7481ff03fc7a641c1801a1f820dfc8b10a22229a0dec7bb141106d64588537114d06b63dd89ac834f12b41a384cd02e20c7c86c840309ca086c391872b0db21d9c384901d04fe3db20abc325095a133466281570b7e2a62068c2e301a106962b18396832b12c42f940eb868e03aa00ac44f0029064e3498362831713d413440c78292031a03dc27900f5034e069827681030204322414d829217c209dc4d30e5d047611f828080d31a5448b4019803206b2020c13b023a01a40208e9b0316064c0ca8897099a05340d1c4090bde13920d0c2f302d5065609d818b1309064e25784ab108d062e08e8069029a12bc260813b08ea251c5ef824703130624704414d827601a408e8e9b109104ee256814d099a01a41798c890c12448c705876e823b04740c9898a823b064c09d811d00d2062c19b82f3148a3b84640890111e60654779418b83420472099c18b032604ec09981a181ba2122099c4cd001a21044b984a9082213940998722832711ec034800d05e6064c19b8a4502763b84640859118b612b4197895313b20a243348923032b2b843b2413b88f604ea0c9c47b00822374266878910dd062e5e08068824306d473b816c80d301a4090897c80d30484034818b1aae0f720c7c4c9099a23320c5c0691271061623788e4824f11bc50f4069824225f403481210082049c36d837309b6003450188c913a60cbc7908f471de608e44f289ad02621d941a08241032905d63ef894682e71d5c31741278242010404bcafb0fc501a6090897d001a010403481211eaa049c0c585b91eaa0f5439087231a9e352c3b38a0911923f6c55f8afd1e56025c2998173196a05d45e28fdc82eb352c6a7907d15fa05c44a38457095a1ba20b9c55d0b3e1b9c3a54127808204847aa87e30243049c0c98127068e06140908173001a1c843958d4f0e1234dc0868ba1128e3dd40ba8c5712f1049e0b98126824304840b9818f032713340c5418f80822284265818b895a3822090c7230ece1c846a58d4f030a05cc0348041031629043048fdd128e04844c7418b8e561c2445088450381055e2568156830b01040b9818b112e00340c781850d79063e26684ad09ca00341928347033202dc1ba81850e05062e0b9800d0e4606163b3896f1de6262a0bac98d12de094485f4173829a092c2068314829b0104444414387d6111209dc04111b9047e2ba88a881d70d541a889b281cb047c07240838eee1af40904069808204ec03480290105024e69a8946810701a4257808301d60104049889715c60d0c62b88be812712bc44b88dd1a7a11bc04988a880d3020c075800d064a01a4266877b10b221244298c210e021c0c6a787671a6e172c62b8d3510ba04644a340838082020c09dcafb10c61e244be4083808204ec0418029112d020e09d80290276010404188e282772124399800d064201a4125877b10ea0dc442c40eb81d604ec4be804115f6050a09dc86301d703ac09d80290082225c59384af1a7a3d6c45484c9012504ee09d806881d701040758afb10c625f40a1c57b140d03ae020814d005212bc0b78041001a2c9c45b87db09ca1c8c39586b50e12050c69c885101d6049a0a6c8230277212427f824b062904be175812902d104b631e800e824f010444b41239a9e352c090cc7320f90476006896e81c70b5407140f5868a22b46ef88a481273d3c46f40698082208a007c2eb059a0d7c0fe800e808303d402080690126027e53a82f30245024e08e83fa80d303d41b484df0082024c546800d023a03d404f8041067e024c09680a500d2288204fc0f5001a0cfc0498041013e04b4052806980d229d204fc11d0126138420c8120812703d4020809301e244c47a6802b024d024e07a8ab9023a138420c812d013e010404e8dab01ea024c8988025024f049c2244093823a03d4049822d01223e4a096ce5b01e9049e8468092824b40046d3406986d219740bc8c5700d2024a091c4b30b5d03d623a80f51c5e251a07ac04108ea251c26e81270e7232dc08e80f5024610246ab8a7701062612091c4ad0c4a190c34487b9069e2792090c25f053a33a207ac11d08ea251c0208d7b196e048412380f51099048608e8475128e01046bd8cb710ea01d41128a22823b010423a8947098205e426e81270842119439c802d0cc20f3c71840ff81e2130c70a84450c36444207ac4af001a26244ba870f09c903ae19383490d3a07ac30740d5882212bc1918bfa811703d41c6844880d70c7c0754041823a022c020893d00d603547e08125128e1324100812313e2048450182d501fd048e07c8122824b04740458041127a01ac06a8fc1128e132425682011572288409189f11406) (ReplayFast.packedGroup 6 0x20402880970cba005400683671fb2022c24f84c91a82288439e80bd8e461d9c1288a43062a144445e409780ce020400a800d00a2025c01cc2f1017a00e204bc65d00ce020400a800d06ce3f64028808b0316127c26484ad018a025c46440c5802a0aa204bc1e3093d022e19c82e3019e03441368e6d209606ba040c05313ba014c00a808b093e11dc02987e10102014c24f891d012e09443a483431f82272a04bc09700a622da04bc49f099212b40408347064a01a2045c04109020702040c0530316274a033c05300be019c063807b80f622da033c0531212019c1a2805f002a01ec3288041093e3784593874880f71734033c05300be086a029c07b00ce014c69a8e5e80a7019c03d814905ba02040338015095a014c23b815317620d0c07a405380ce11f423b8053128e0dcc437408180f6005403381490316020469a8ab91e2e0b644a3408180f60054033814903160b7414f407b80ce01ec23b816280f701ec0338015010212bc0a984771db6127c09a408180ce0534040807b0292014c13c8477128e394c04584c108422e848468100811711f408588248103019c0c5801508ee127c2d8407b8316019c0408e5b012a12b403d8477093e2152040c18b00ce11dc24f809680cf019c07482dd01d2202c04580e900ce2cdc72d8095095a020435380df0992127c3e3408b81d2022a040c0e903161fd203dc18b00a6218a033c0670102014c074807b1a6a3ed478b894701c60312074c0150082032e23a849e8117014c3c5406781020054033849f008207f407c80c480cf020402984c900ce2cdc07484ad002a132427289d10efd019e26484ad063e014c00a80cb020e2c9c27287230e561ad43b387090cd219ac55386090ace019c0d180df2252284c46c80d700de0612033c015008211bc264805309c22094413881d0506208404580670259041e26484ad063e014c08340cb899212b418f8015026e2c9c2728de10df2032a09bc4c9095a0c7c083c015068e00a4034887281d31df406f87a681c7132418f801501c600a43c240df895a005420882510df21392069c827103a0d0c03440cb904e04dc40d40818316020400a829f1f6a01043fa40818316020400a849f00821f0c3ce81d70ff902060c588c90316014c065821b140e0cac25684c903160054074817f09ca2a6439087230ace353c7ba87f5065612b400a87670cd2182435a84c100a6062c27080410116019c09680d310b5019e04080672165034e40a8a13093617ea065c4e1095a132400a8dc30832034c06584e504160a0c175872310c2423c63d40cb8992034c14180cb118d034e256801510ce068c50040cb895a132400a828308220a844f1405380a6286c4a3847700a6032c3da40cd9b5e0102029c0cd020e014c1b9894708ee0312029c015020e010406980cd00a60c7c26680df03920dcc4a380e30fb23c5c3f44107895a034c0668053063e00546a08fb5093e0534264810721ae13943958709154e19e44528c570f31041e24f84c9002a03346a0814d01a63ed4029831f01c607243ec8fb518ae2682069c0cd01a6041c0c741358496094444f4107802a010402984cd01be07f407ccb370629037e18f82db141a0884581894681a70334029831f04f2005401e833d1a8203ec4a3814d0992288425684e50e461cac3b387090cd2182407c80df0cf2027c0da807d1c2a1bc409680d281f312b418f834700d2252a066c279002a03e426d863b007a07ec02084c504720bfc38a83771c0e041c0668466821712b418f8015099a0d1c3b880691de628aa07cc94700a6005407c804108de237400a8a0d100d03e6029810b128e35047da84c9063e0054256846f01f213943958709026a19e44554135802a069c4dd410b928e014c23781350216063e24080c4821700540208a0d068e042a09bc34500d104d66a084e1039d014e0bb865d00a6137c09a863b0a1207ec0c78a83174204dc71e418f80a6062c06587f6826b062c0298947019607aa074c18b0fbd032e1b484df04f2197400a804100da032a029c1770cba07c409a84db0c7607ec2108a8300a60f440748c9d07e2369a09ac18b031e080409a821b03ca281a09ac2010316063c4a381f10986005402080f1185a0cf425680fb0322355c272807d0e42353c10e8fb5025a04d4467421d8316063c00a8d57095a1394391876704f2029c0988bd9065619a4304828d08923c045f842018316063c2dc8201041635043f142018316063c0f884c304f2005402080f1185a0cf425680fb0322355c03e820109ca1bc43918767025a034c70a832b1f8d082e0a682830fe5080600a8283118e25844d541f18316082c01e821d03e234d410041f1802a01040f8420b8316138410584a2843b2bec400421b83160802105c20b042b00546a080408417062c0fd81748403029c00a820a83fb094412587cc83f700542b5803d0081070600a81c083bf00547698040839f00546f8418589c242d40c2407b802a01ea062c01500821e8203dc521198d00e67ea9130802b1a4c01c80150d5d00e600a85b7007201442938015018a1a4c0ba40398d26005401c89d2802b00543bc8755039d00560e78051066600e41769087002a062c205807b08de0a620e7c18b0072240a0c5cbdf0db5050655c805e8223146c27c865880731a1401c894c813f130c82d403989c2))) (q (ReplayFast.packedGroup 6 0x54006805100be00a4320807b099207a419c827900a6019c1a484ad064a01a405a823d00721dcc3bb80b0807312b4033832500a60d24016805100f613240348039002a003401e833900821b74237887680cf014c00a802d001a014401e807b00be1bbc01c84ad00ce0d3c31687b908221d1c4274067802a00b4006805100be1bbc014864113c9014e016805100f6132400a800d007a00e42568053064a019c1a180690e8e0202033c039002a00b40068051005219044944053805a0054006805100be1bbc0664029805a014403d8015001a017c19c802900a60954033808301261dcc3bb8af11105024e0498083802a00b4006805100be0104029825500ce00a403d83392076020c3b9882e80a700a400a802d001a014401e83390072026c04f80530dba03540c0405381360054016800d00a2017c3778053095a00a403d88bb012e233a04fc09b002a00b4006805100be1bbc0208053095a01ec264881f064a034a04dc039002a00b4006805100be1bbc029802900f600f419c903b13ea055c36e80d880cf0054016800d0136017a029c05f002a00b47fc800c805300b400a805f001a0ce401c806700a609543b986bd01362244016805100f60054006805f0dde00e47ba802913d1014e0338015005a0034028805f0dde01ec2648039155a2abc37d805311da234406d819e80a70054016800d00be2ab455786fb00ce12b4014802d00a201ec00a800d00be1bbc01c8a1d09e227a2016c919002a03a406784cb013e00b42578475128e014c00a80dd0902201a029c4c1031100b604f80cf099603a419580bd093e251c0628481002a2abc25684cb008211ec206878d09ca014c26084210e461df43b3817909ba19a45418609079e040401640c5890201043c081c50f2102f602081d4813f03a40f64097869e18b420887b881270104411408f808220d2033c04100cd01b6125899480b709444af404189020102029c0150b72017c10c813b0f8d01063da805b012e0854047805f002a0104036807b095a014c86b8349002a1ee4316888280a7014c02f8015008201b40ee833d110205dc0494053811e01ec02f8015008201b425684c901e6220c1a4805f03ba0cf40bb801506be014c12a90d71ba2164c0f080cb0466072c0e680051aca0fb44d240538692014c447408f802a01046a0808e812703bc1718e6d04061ada047c08f00be0054020806d00f6024c67d8039002a231c88c8dcf0d8d024e00a804100be095403681dd067a01ec1af80c5018e03c404f80e501262d7a047c05f002a010403680bd00f613240ee833d02ee00e404781df09ca233c46387210e460a0c2b88d4b0ece22d4332911905c6182406440bd8956351c74d88c6812f00e402d805f002a010403688e280b7085425680cf017a025c03d80cf002a40ec02d4097802a010402f80e304aa033c03d835503ba0d7c6db8721012e0342071c07b019e005481d80e301ea055c4fa40f5819e0054020817700be03d405e8c33126102f603d84c9002a02f207ac0cf01c6017c1af801506aa01ec264804103ba014c04b80f5081211bc51240f580be005453f90d90a6a164c04a8a9e81c701ec06780152076132407189f5082202f605e84e481c7033c03d8355002a132402f8041018a370c27287b90e4218946a7907d021a2a844e9805f002a01040678355018a370c03d84c909ca1c843dc8d4f20fa18940868aa101061d9c04b8809050635d206fc9e10cfa275a065c25503ba0d7c32f81e1039a09d42bf820e818b094c5394097802a010419e809f00fa03ec02f800f0c4a10343dc4093a09a04ba03dc015093e010202fc9090902033c265809300be1e2c03d80cb0f8d01ee00a878880bf033c00a80c5012601ec02f80390082127c06f8ef10152038c1ea84c1095a0eb404b887281c700542708a210832326c2cb8d930e3e21ca06fc0150082127c06280cf1de212b41d687d0818b024c06783530996005407487f50f160914257840d220d025e20680968127024c3da8d0300f5024e0678093042a09343fa40938f6a07ec4a380cf002a01ec02f80c501a21cac384809302e9034600a86c7024d033e01c894c819b00e4504407b80f62222063c46f1195031600a80cc80e31d9c35a8a691ac201c454e4083802a020a05ec1230e4101c6038850b09e5025e19884ad06a6005426584e51ba21ee4391859b0b32189c35a8767102a060c6b0841d00e2184407e4093863e19e2040c039002a28d43c1813308de127a033c03910e9014e18f8068807300e40298141002a019c00683390072020467c82550b0e14542a64081802a019c006849f121218ac10d407b802a1212033c05300ce050401c406780ce01ec01c809300a611dc3f0407b807200540208fb500cf014c03d4039802a019c040800d00a200e404b865d00ce020400a800d06ce3f64028808b0316127c26489f5018a02f46a08a0711c20054014811909fe12b429740c58e42353c7ba888e812f019c0408015001a014401c80150102003424f84c9012e104439e40bd802a288439e4097818a019c0408051012e197400a800d06ce3f64045849f0e4602f4208825114861d9c35a801500a20bc432e800d06ce3f6404583390cde0c5440e819314822be469c85670ade15a418980d71ef2180c51f82b7002214ac2fb8172817b288405e40c580ce) (q (ReplayFast.packedGroup 6 0x1a1c52c4083960e2ba2040c5a31cd208da03ec683119d01e603e882b00f220ca03ec07500ee23da035c06b00f70d9c75b406b9a3a3d22033c2ff1cf9015e25f8f1080830fac2b1403b801e251c5648036805b3b3c01b40159eee1402007c00d001e3d144a4400f802a3cd401b800f18de00b401b800f1a82005401d85b513a622dc4b789df0d0e2b6c81d8701129e272a007c0370b6a00b425f8041001e3724368849301fe1c4c45b89df0d0e32340918701184225b41c38970801f00dc2da802d002a113c19e81dd1b5e003c12a81a50f7e01ac4ef400f806e0054565802d116e34fc03e8d07159e16d41a380df0d0e40ec02b835f0396003c6a68625047a18d202bc9cd0cfa2722020c9d3005b005479a80370b6a113c01686d109de124c20980ff0e260104033847100f628b41cf876904d61a1c83f805680f701ac516406d8d0e2532033c037005a1b4424984ef082603fc0294041806e00b4368849309de104c07f8713097e37242da8015089e0cf4567825506ee1efc06b804100a6019c035c68705bd019e03388910386184c4a9406788e227ea029c471140501061af82eb025217b40b5402d806e16d425f80411b921b442778493005a3504035805300ce1a1c03d406b897e03c40a18f4c80a728244f28085010500b601b84bf1b92010400a802d0faa024c01b8041005a014c25f8dc90b6a019c343808080cf157c036402d80a600dc25f8dc9008216d419e8daf06ee035c0168687005a01ac16a8066805b157c06d89f700b600b2029c037097e37240208015011e1f540298093831a3d3417f907f04c64312029c037008216d4029408f806e01042da8daf00a7282402980858d06281a03dc07b13ea0d244f8897909621242041caf11aa21dda036ca0901b627dc016825100d900b616a836f005901ae0298067057a01ac0ca825111c9020603d806793ea0944033407b857a04d4035407389b2318a029c2b91b12014a033c0db063e05f433e87030e8627b2029cd751de642945074041806e12fc17586d10926014c07880411b5e3d34222816d20fe39ca029c0370da2125417584bf002a017c6a090c104c6014c7f4816d02d6009c033865b0caa01a604481a880cf110428e83fc80bf3ba401b405385d616d4029806700be0c0c75f406785d60d7c0298231046e36346c58eaf0c46195c162816702d603b402e405fa182021402e80e102d9014e1af81cb1c76412a028c3ef0775005600a80371e8a266c01b8f45002a113c2da805f15e60cdc6ca8dc11df613bc77582f301c20d5c21e80a700a6014477884131a19014645b809900a2277202fc037097e372402980371e8a005402f8a0b116d017e7a289d280a700dc2da8f45002a277a01ec4d10ef5005600a80398dae00da014c00d1451005600a8029007a00e42da86d109de124c20980ff00be1a1c02984711155017e23888e680a7005401480390b6a00f4368849309de104c07f871300a611c446a4053848a01cc25a8c8d20aa10bc46e4039805200e201ec029002a0dac13c803d01e2014c2da87511b5e013403790d504be017c45988b1112601ac2b988a505d601040b681bf0b1e007c0dd81fe80bf03c43a8806f0b6a36bc0268f811536303c38087031a96047444f90291141014e00680f106d60cac7d988af11d609143488daf1e9a227412f806f03b215cc394884305162a240f7403d8052005401c85b5009a00f4454404d8d221a1c476403d802a091401480390b6a01cc1b5832b007a2b04026825f014e15d40548ad317e61dac0f78896809b3504448888710d2223a01ec7010e06352c3b38ef311ce40a44724039801a2232014c03d005201340294029805200f400a836b0656014c2da8daf053a00e41a383750e02353c09180a11ef5014e0068029137d013636884ef0926104c07f4029802a00a401b404181e21d44175804c807b005401b85b50052029c01e868708e2271201ecbef08e2301201cc6910d0e271a014c34709a20dac04c8245005201bc69f8fe0805b1aac47340298132091449286e0802b09e4227802d002a00a419b8e9b0b6a0b9c77584ef05e6179c0884029802a00b436884ef0926131c20980ff0052280c30989ad13fa3bb44be4029882600e425f833d06ee035c014403988e2232a014c9ad140627f420f81710082404200ac00d002a0cdc7758a451dc208f4014888d0072003404c803d13e501360728cbd02cd010625886130e2e1d9c580843507ae19b201ec35102e20cac08c82670c5a066c33b86bd0d821afc36c86e50dda088c15f402d921200dc01e802d1d36010423888e4808301042da83370da20bcc77d84c7157a0d042ba88e3179a1a0c3bb8cff16120d2c44b4041911e35042da832b0da2131c47186fd110d00b601e80370656233c2da88d1099e00b437e88c6807b00dc0b8809906a200f419b8e9b1b2a16d40378eeb0da208f455e82e7014e013402089f504ce066c35e9023131901060288a2d0c2612c4020898e80a3165c3418c08809b3504774404183b206ca01ec0370b6a281c8178a08807300344874037801a2522016cd41053a097c33780a7015206b40988bf2805300344ae4015940a003600a805f008200b4006833903ba00a40bc83651f2200e42c28255137a168c6c78237009a3f2c04e8567011e12740ee83390b4e00dc1064039805a) (ReplayFast.packedGroup 6 0x29c02d803b1c1a012c0ba80c707de05dc2d685ab09ae08bc11e831907ca104c0ee84bd00f61fec05584a51bda05f419c820900a2192c0b4843b030d05f618c820f036237a2055c23d015617244a5417788263abc1db405b9e66014c01b803b02ea104c0158e0d1bf2002c02780a703ba012c11e8a6f06ce05cc4a384690c4a24b4128805b10761b0c447417589de00da0b9c55f110a094402d89272076223a0b8c01f1fd100ae01b8f33007600ac00f805d160e0546637811882730ac4490412182422fd41df8bfe82430ea41d98bf8817f2e4c1d98b8080df01bc1c38906805702fc01b8f330076014c11e802b160e04642098be0823304e4496402b805624b205bc23d17c100ae11e8099058e02dc0598251129607d40908a4d149e03a45ba83a916ce00ac08c851907260f9c05a894708a220d44a686c3111104862098091024204be59f83a9167902fe01b8f3300762c6405f812f02a2104c583817107820ed41e58bf50d9e2fe20b8cea71ca213d41d083b507962ffa0a8c3c1076a0f2c5fb8bfd180600ac6ec83b1225504be05f823d01e602ec09783c1076a0f2c5fb8bfd1d5a300a097c12107820ed41e58bf517f236743fd823500f63aba090c1dd07d614c458382ff20d1043e5d183bf175103f60078946818f00ac1f58dfe816303cc0fa88ee80e7433c868405380a602c403980c701fa3b42063c0731bc624b2037c92f048a242a029c0530162372418b848b00de2314238894680a701cc05883171b2208f4031894700a60914238890a8177270409740b1847a3bac006807380e600da042cb8108a22e7a039c75906ca3d740398ee30076021411e8eeb128e067405880bb052a2a9400f80c701e703cc127825111e903ce1bf8934818f363c2ea821081771fec008807b125a09443e9805a816308f477580bb0286027417880e9082e12f41c68f050abe02c4128805b13ba03cc49340bb828600bc68a4085806e07d41b28f5d00e63b8c01d823d18de3724277848b010a067418b8091017615542ab83c919820c441818e69021e1934324858b018d043e048823d0c0e193c30c80c78242054205dc143071e13e47a5408589de31bc1b28f5d1dc607740878317018e33040a1406f85e600ec175815305a6042401482f3140500a611e824b048a00a447d890b106e3fec4a980850d0e01bc03b80bb082624ea084c92f04a2254205ac4d51505029601f82bb0eb9027e35e8d4f15221c0439f409b813631bc01b409b806e026c49c8259013e02443a781710f6a3b4412b81e7014a0c5c1ad8f2f02120bcc3af409b84b2027c048893904ae02d4053809b146e00da04dc0990e9e164c2ec85df17562e9c1ec8909106a222404d88f8816b096449c809f04ae1d3c4848835129a222447c84b7209e448204fc037013e095c04c80b50f6a09646ca8257013e381402c8d9518222c620b8c14900c20164586408b86be022a0b1c25500ce03fa0abc33505cd054e179809c829f36f4767409d806e13bc0a781570ed2009404e803702be28e47f484171ade251c0b183eb070a124c26b815302e205cc13082110d5a3c040d882d082e700940ee823b05fe0d7c06f8df309f20b420b8c2eb1cc5054e73c815282c7027401b895b082d055e0ab814f02be1d8c3268161870a251a0abc14f02ab1da40a1415384c605460f988f88287050c64783a91909053e0af8141828200da04ec03702be058463781410ed2251c1c2864b0c9a046c04e8aa902850536012810a82870ecc1df8c8282833b3c2458dbd1d961bca09dcbe507522f8a09cc251129504de26a8465091613aa09ac23511dd04ce01283910976426a009c48d002504be49a82491209027604e8c24821f36e408740c78ac6031a067c123019d04b625c881482531da48958620824f14644ac40c98196372c0644123806e1b7c31d8ecf01aa35c46de411d8e72108437b41198ac600ac1f583950a3203a208bc45308a230d208acc2f08aa338a04cc88901322422089c8f7049624aa032c16500c90446088814f02aa2cca088cc0d02a22caa071c0e31295043e21f83a5046103e61b28db901f21efc155904681173f640454087810e196206cc4d5175903163a7886b00ea261a032c0d90f69004e24a84ea800312e4268834702e21a4419280c516c20dd45ac8ae720aa1c0438185691a9e1ad40cb8a69022e0454032801300021a6c34b803d03b60f3436c86e90bfa0a1434c410b872617d41c841078272041623989468203019c11840ff84aa36a207ec1e71fd103ee3d78e4a81f336e41d040dd81ba044c4f740f59d9a0412078cc27189600bc89a40ef81de2e542e08b9881df16ec2e38b9a81db15542ab820481c7038c48440e981d20f1c1e283af16ed03a64cc83cb076a3462071c5971299038624584e881bf0bfc80540dd8226043c46b40db8caa1fec32d40d9936a05540a78b3081ab1354231848b1d9d034e3678ea30016000c0b5816505e20422068c1ad037a26ca067c39d1dba151c54940cd8c3e44d2065c94107820ed466940c9a1720ed41e58cdc818f147c35640c5868e3eec7bd40bd8ac2185a05ac00f1592251a058c8b91229027e5798036813b114c647408f8d0e023a04dc09906a23d5c7df8228801b00347c24097801a120a049c32d17a9023e1aa84d3175e1ddc35e8afd032e18942a440858692)))) (q (q (ReplayFast.packedGroup 6 0x26002800900b901ae0358fcc83530c8c87c41a798060f2c59041a582e210da044c5170112195203dc5230cb500de03d8036829b053401b4137826e00da0d1c8fd006d053e0a78036833f1bcc01b4133826600da0cece5d006d02d605a80368337319401b4195876200da0c9c447006d004e0098036832307dc01b40d581aa00da085c10b006d03c6078803681eb03d401b40d981b200da067c0cf006d03860708036831f1b4401b418d952600da0c5cdc9006d046e08d803683132af401b415982b200da0c3ced1006d0616572803683070c5c01b41819e3e00da0bfcecd006d05f63ba803682ef1d4401b41739c0200da0b8c4d5006d054625d80368277135c01b412f89b200da092c413006d04862758036823b139c01b4119897a00da08bc3cb077e2d5a08ace1b006d044e2a08db3055608d2087cf05006d01f601b8497091e13aa026c04d00fa2342084c6371ef9041e1bc8a68820b0f2c1e28b5a82032d741e38ce681ff0b9c6b7827281f7420c1d040f787960f0468740f3878e0ebc1dc8b6481db30fc22a8d2281cf07446e28003212e0b9413683050bc2150c076806703a60b2c6da40dd899e0d246a28f12819b026c03140c7822e045205ec3b507660ea459c8c6d1bea319a05dc5db082d01ee29e85591d5e022403d40b999ae0ea466f40b799c20ea466c40b3825e0f041da8c8281630acc008401d803a0e22052c539014902be0578b67076a3402057c3c107522dd2055ce311db901ee549807b1c7d01b64ac843909ea01b400483a0811f2d141e583c1076a32846438ab31921021e3fd811c80f334141da8b6c80df02fc1da8c9680db13dc1c583d280d70c8c167405b87662cfa02bc07916850146244848b010d00a681d8000802b15fc00a400d925a014401b8029004e092c00680b112022efc4788ad50209003600680510052009c11e81dd020e11cc4a380f91c85014602987b4805300dc02980270f6a00a424c8072809701b4496402980a61ed401382af001a05e44978953049623ec5658c33106e2b3448d400d80a6009c00684d9005224b41228f2100b2244c343901a806311542288bdc80531eb43d840278016005c01887b500b22cec01384050051009e005804b0f6a24ac23f80268053002c00b80510f6a01645a04027804e016c018801700520422013c00b05ea00dc00b8051016e012c3da823d09da12fc02c8f931682015c70c8405004e0374598405b806e12ec028805b1c32251a02dc00b08f21ed2028c00b0096016c028806b05ea01bc046c7b500e711e44a3406fa1d2187c25d823d019a108482f846d01e2049c14b8ec7011a03cc08985eb0e9e081a035c00b0f6a11fc4a2405b80161ed402c8031002e2cea028c4150097054401b4031925a002c3da836d002e01645a4401780c2002e01880170016014c6be8de48063002c00b8bb480572c4c1e58bd0802f016c02980371e6600ec00580310056031c2dc84130096176c2f0805100d602bc037808f014e086459e83a9002e2de45bd8b8107b61c74286855b0e761d043a2870d0b3a0e245bf842f0c922df2037c23d1b3a3a8411a8b25163a2c6c10f806e80d7014411e806b1b3a3a8411a80991615014605c80b3078202f47508ba2809700c402580b907820f2c5e5404b806202ec02580a7013201ca025cd9d082607d40258051012b2e4c1df8b72809708f4055804a80a3025475a82ab0a96039c07b867100a103de5c883bf16e1039e5b683bf171d014649b894300a220f2063cf33023102ee05d80bd018d02ee1d983a90175031e5b283bf16ed02f605c83c1076a2f2205dcb6901722f2a03cc3bf167901ce58e83bf1645016e799811900a635f401b8f330076002c018823d00b623bc02580fb01cd016e01b841300a635f4799803b001600c402d85d70bc201cc05d8099018e043a039c5e11afa43c434f85e50132048202dc0531afa08f410890f10d3e02ac04c813a8063016c6be803080b7013c02d8079082608f410880730eb502ee6b282ff01fd01e611e80f3082e0fa4108405b847a39e46cb8f01152e104c74580ba806308f451c8e73008e012c1088d970062104c05d404b847a23bc0798235082601e4103402b8096002c02d802b011f023c05980bc805700ac02d80e7954a050a063c92d048a241c03b882c817b023c1da80b9174900ae05e804b006e12ec0058f3300a608f420980f30176077411882ff06ce0834063829b0055031e7998421128e00dc02980bd082605ca05ec05b0096002c01b803b00a608f420b813b015e026411a8207015717940ee8100811f01ac0578b1f07522c7202dc0371e66002c025808f0176104c029809900763c7c5dd805a811f367425d823d0b061efc3d7823509aa108405e8c4a8097025401b8f330076014c0258413014e07d402d406b961e0ea4588405b925a016c40b883d106620bc3438325096a40ec70f8669128e1824625405b80a2221c48f89430d86023c3e24051a0121acc6a78889157e2532027c0e71259012e79980f3001600dc029823d082e433c01580f7009608447498212809703cc05d81dd047a160c2c483e31df2083418380b5128e01ac0b9402b81e602ec0ee823d024a39742c48581092610842118501128e05cc1b385ad201a3732005c03b00a600ac688802b00a6433c0158053006e05c46fc800b009e) (q (ReplayFast.packedGroup 6 0x218c11e8401020d004e092800702f200342f380130d0e20e411e8401002a041c41e4015907a01dc4a14013955e013c04a400d802600d4003812f024a05fc00680151552050a00ac0350026042c006c007000a01f40bc8125002a01b42f58061001a005a00ac007025e3ad48828e328027001c0978035024a048400981511b96012c02880d50a7e178409280bb000e04bc2ab801d002901460038ea31d4205f200ac00500c242ec065801511dd012e0928007025e04840a88dcb000a44ac03080b2806b001c1ad8381060604940c3815900c6001401a80bb1d460b047a0872703ce37640594035800e0d6c1c083030942049422d8187000a024409781790f6a0484245815101ea012c01a847f0189012e393813301f2050a01acb1514760ecc1df8b1100da2c3a003c007009600d40288057024a02ec2f381130195014611e8007009600d409280570176044c059401d82e2049405d81130aae155485d801c800f001409287b5000e0e440c08072800f012c0178003000e001409287b500ca051409f813d058605c40c880d50242123c036404f80da02fa01ac0050f6a00d423c847f0eda06040554035806a012e0028060806b00143da8059014e2c62013c621015e03a200bc0db1496032a002c035128e05d40138125002e37640028dcb0306000c05185e70bc2365c7538211000e37d40938519006a44ac025804f028e0bac0b6404f82d21934063404b8bce176c05b804b009e0304477404f8e5a23bc1af8080802f05d401380b7017a005c0ba80270bb6178401a80fd024a02c40418053009e35f40b1401782ea009c00985e70bb6178405c80b102a6014405e801711de11ac10880670aaa039c0848014817b00d40ba80272256179c09280bd18d102c601a80b1004d02e601a8175004e44ac07e8125010602ca05bc5e71dd501460a980cc804f00d40288027015b196432d8edd02720eda013c03502ea03f409282eb05e20bcc169892d123224e449088350656009c6d0405182a605d4092865b00a2009477f4051806a0552015c02b17a6069c22a80ad1665012e2a18134806b2aec005802d02e205fc01a80fb025602dc02583a11b4a13f427a805105e2301a025c035016e05c40bf81950246032404d804b00dd02de0ba817102fe063c0ca80d30bce032201ac0fb032a2aec00d815f006a0e640ba80cd029a0354013811f0aa2178432480b7036e198c05c411f8732050a07dc14102d60bc40b8818f02fe04dc0a781650c7e03ea08bc40102e90446207880a807f14b42a98737007d042e02d8b42810f05c404340f19dd603c40ab825c81e31dac050868301521db4655811f0b2e2684341903a8157301446e4019968a0ed400c8c90811f28243488a32803300640478b4507863282047d12b02e2048408c808e803303c400c8149022e321c0858db31992046455583c71a4a0f840558ca702223af44a384551889044629c8aab089e05c4252845d188a0aec01f86d50d621c440a5853b183e1104696410b990e03c400c8149155644ac367800302224402078c01902922aac643806d98b205c4036810b000a000c1d08ab509ea0e3c21b80f082932bfc57685190cfd045e00c8b6b171a14642a08117061a0e4a08bc51914a62aac89586cf00060e54088c0b507c2045200ccaab07962dac52983c5170a00645cb8441165a045c08c83e1015636cc6538b510222113c0b884a508ba324c59a41178a4625541c980050006316455a81a480330f145c28a53155600646538033806602ac2a58edd00da0e84001810a815704641f080aa80330f145c28a53155617dc00c811907c236cc5a88111089e05c4252845d014a2cd2088c9471d7a115459a401994a62aac6cb8b4b183210b400c8b2d18b205c4036c06d1ba9040e0818d2707962e22081c3c5078e2e4207bc763070902962fb80a481e7040c08840b1a25602ca02bc057079602c204ac0f7012901e60a483a900f1037e5a183b5191d008e0118874816302c402b40db822e33541e08b5c81630f04642405b8796016a057c07f022a316203fcdcb071e2aa41c884f5061a03a202ec0f3015d002603f8175082e046401885430a7a14fc27d84f509fa098413180d50242062c4a38493070a002405980b101b605743278192801300240a98d5500ba16cc61e402984c607a411e8889106a24b44a58029129900c606f807f02ea0bcc29f80d50c62150c29e8e37033635f404b8ed302ae251c018805d808a1f0402e4031813200c206fc0df0165052603c83c116f5037e03f817505e6037c06dc0db027311040b640df804a054c3af84411a2502c60ee8ea70a8614f417c91011d52001400180df1f61025e12e866706b235fa03fc5e702e9012608c8120804300840ba4047823200b2011c59710a50086016801f8232105a00ec5010b4601fa00dc01b02e20114024819f0916048200dc04702a6006c00e83bf18ed007663e8e4d18f1006e0a9805d0042059c55d8023008e113c0a4801d1b3a1184726801f027202c400d86cb0e3210c404b40b1827232145b780b118bd04e660b83bf1825007e62783bf18a900760118c51004230540238139003e0084641851302ee2ecc218801b106e1b3403b870d003904e60b88151084205ec0dc805c808f011c0d5815318f1011e01281530ebe06ac0ad8e731576011c611813918c1) (ReplayFast.packedGroup 5 0x5401b818d00c2193c010855f00c2193400a8175082e00dc0c6864f00423a5c00882e9033600bc01c83a700f100be7569101197601ca010c0031d4602cc880802f001a2e7459784331289006e07081710dee0362009c047002500660a980608007000c00d80610007000c15680550032008469483c7172500861e583c5171500668958171022a047408c8dca80070114001806f0032025455780328033296c1e58b048007011404a8c29009611544a3817108d21ce475482f9008200640108d5d000636cc719804d17262d4c0778505007d01361e58cb917ae332c28781f9038d008602584550041012e5cf83cb1a6100866d980210796332c0528d2e80432e740108b52808b01141cc80071852114c0258946808b001c022804b0099013e00487b480971cd42344045808a000c3674045808a4404003804b034601364a387fb01d9012e6ec910107c23a9c5578ea12256299c05a4045800e010e20b80b30073011c895402d820a0402012c0051295008622a80a4801f003c002803902e9003e00780091891003e0078021128d003e00d816b001e002416982eb110a20d4444860b1241007e19181a91f9a23b200dc01f003604bc281401b8036251c012876900860464090813b005a0112021c043192d0116004803b800a023a016c0250232048409d802d0c4a006c3b48947007601140188c96808b00ec018804388a630a2018c009000a013434188730d86281a016c01b0ed20582012c04f02e9007e0128175000a007a012c10f000a04840c4801b005a029c0048005013a09844a380251cd6295401880690b862442018c00501c632aa016c17d0086002404e8f3702cd006e00d802d07320eaa012c0f70cb100260ba8031004a0084004876902860024018815300f500960228021001200c402787690286066c0048eeb004a35bc018804b02a600146be805304a601442a2809680a700246be80210ed200140788be507662fa2022c031009e046400480210096054c0c58d7d042e04842d280530926146c0dc80e501fe01140ad8243033a39443b0405386160c0c77d40518012054c32c40319dd600240a980210ec602240188e7a809f001420b404b800a00e600f810e80130bcc00480210159002601c800505e63bac04480090ab100e62a0802107460682010c0050041008e0118872806b016c06f4017800e04a400b401d800e001408a81950f6a01fc08b8017003a0184013401d800e00143678e4d1d4603ca00bc007000a018402e4015800e05d2009c417000f001c002800d80b21ed2003c00d0072001a006c00500c20494006809b002600544fe807710610056009800d0136))) (q (q (ReplayFast.packedGroup 4 0x4ec348800512bd000600080070276002c01d4001800e04ec0058005000228ca007cd4f0e021af468b809f13b9000609d800b00020d1c50440018276002c504800f02e2001c09d800b128e131c53182510e021c0c3828d4f0d6a1aa47ba8197021a00044c780750126035c20780c2800307a4000400f82e2001c07e813b10ea002e1aa8007025e131c005800d125a00440078a62802300344968251001605c44a3903b06aa001c07e812f098e2174008800f8e02353c0cb810d001d00460b880fd092e43e4035831f01162162006c025000d002e00380050d061a1c503400981a22faa003c1710119000e00e80170006372c4aa865a80070064001800d0069000e009800300e6013a001c0cf002600240038ebd0abe000a004c013001a006c00a82eb128e03f40048005019e004408c8173001600b42af8028802b003400d86210026008401389471d7a39641358edd005e0fcc00a8111005500be2f4880b02222e1c081845507963102013c01300e50086006802700371da4009c01302e9004620b8026801b1934006800502a600448958ead0086006a008c64d01aa251c1c2864d001a0354002815305d6193c0ae81750236105c08c818b0f824404059400d8c9a018400a8037031a00440438947225600840068084804311e474b40118c9a) (ReplayFast.packedGroup 3 0x1409788e1025e000409d80090d16238a004c001025e2322000c00b027600040758171000e03f40028947025e00243b58f7b1a9e1c0400888731dbe034400f823d001e0a72008c13b0002001c002812f00121dac05480a717d6001c0b8813b025e03f40058671006100260058007000a04ec00080a9025e029c008868b02620022008c00b000205c400380fd025e131c81c89ad10a60c8c04c8d52801704ec0978001014205c400380fd000a02a4053800b00462faa005c001002204bc0b88007027603ac26380a10332353c3808005128e0c8c005803d14c6271a008c13b025e028400380050152029c004400b800e)) (q (ReplayFast.packedGroup 2 0x63c0c28002800b017c024800182e2251c0008479009d00060008171000e03f40978823000204bc464800d000a05c44a384c704a20c8c00483491f9a03745a387010e061c1c31486271a9619d42ca816f000205c44a3812f098e122424984b900e204b4243841f11b9002609d812f0002238a002c001000e) (ReplayFast.packedGroup 0 0x40bf80050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22606 : (runProg 6 (evenMask 217) (s22606,get4 s22606 0) p22606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h62 h72 h80 h84 h100 h103 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u8 := (R (R (R (R (R Z4791 u20 20) u39 39) u72 72) u84 84) u103 103)
  have u36 := (R (R (R (R (R Z5374 u20 20) u39 39) u84 84) u100 100) u103 103)
  have good : Claims4 f s22606 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5021 u39 39) u103 103),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1124,Z5721,Z1124,Z1124⟩,⟨Z2030,(R Z7144 u128 128),Z2030,Z2030⟩,(R u113 Z2933 113)⟩,⟨⟨Z283,(R (R Z5195 u20 20) u84 84),Z283,Z283⟩,⟨Z1315,Z6154,Z1315,Z1315⟩,⟨(R u44 (R u36 Z2260 36) 44),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3263⟩,⟨⟨Z506,(R (R Z5326 u20 20) u84 84),Z506,Z506⟩,⟨(R u93 Z1485 93),Z6664,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7733,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3614⟩,⟨⟨(R Z694 u16 16),Z5458,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6855 u128 128),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2770,Z4906⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5064,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,(R (R Z5792 u39 39) u103 103),Z1158,Z1158⟩,⟨(R u109 Z2110 109),(R Z7291 u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2992⟩,⟨⟨(R Z347 u72 72),Z5221,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1354,(R (R Z6314 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u109 Z2325 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3335⟩,⟨⟨Z542,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z542,Z542⟩,⟨(R u29 Z1502 29),Z6740,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2555 113),(R Z7795 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3758⟩,⟨⟨(R Z773 u80 80),(R (R Z5524 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z6886 u16 16) u80 80),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,Z2815,(R (R Z4929 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5089,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1204 8),(R (R Z5972 u16 16) u80 80),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2182,Z7371,Z2182,Z2182⟩,(R u124 Z3034 124)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5251,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1394,Z6436,Z1394,Z1394⟩,⟨(R u109 Z2360 109),(R Z7596 u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3464⟩,⟨⟨Z561,(R (R Z5386 u20 20) u84 84),Z561,Z561⟩,⟨Z1553,(R (R Z6785 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2604 113),Z3816⟩,⟨⟨Z954,(R (R Z5562 u39 39) u103 103),Z954,Z954⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6966,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z2845,Z4954⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z5139,(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6062,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2235,(R (R Z7414 u16 16) u80 80),Z2235,Z2235⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z486,(R (R Z5288 u39 39) u103 103),Z486,Z486⟩,⟨Z1440,Z6534,Z1440,Z1440⟩,⟨Z2435,Z7657,Z2435,Z2435⟩,Z3533⟩,⟨⟨Z605,Z5419,Z605,Z605⟩,⟨(R u93 Z1591 93),Z6834,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2719 113),Z3866⟩,⟨⟨(R u93 Z1077 93),Z5649,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,(R (R Z7070 u16 16) u80 80),Z1951,Z1951⟩,Z2878,(R (R Z4983 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5030 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,(R (R Z5731 u39 39) u103 103),Z1138,Z1138⟩,⟨(R u8 Z2045 8),(R Z7169 u128 128),(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2946⟩,⟨⟨Z293,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z293,Z293⟩,⟨Z1322,Z6185,Z1322,Z1322⟩,⟨(R u109 Z2313 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3272⟩,⟨⟨Z510,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z510,Z510⟩,⟨(R u93 Z1489 93),(R Z6697 u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2526 49),(R Z7740 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3619⟩,⟨⟨(R Z718 u80 80),Z5480,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1737 u33 33),Z6861,(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2779,Z4912⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5072,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1172,(R (R Z5818 u39 39) u103 103),Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3016⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5227 u39 39) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1358,(R (R Z6328 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u45 Z2330 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3395⟩,⟨⟨Z546,(R (R Z5362 u20 20) u84 84),Z546,Z546⟩,⟨(R u29 Z1506 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2574,(R Z7807 u128 128),Z2574,Z2574⟩,Z3763⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5531,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6895,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,Z2822,Z4936⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5094 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1211 8),Z5992,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2186 u108 108),(R Z7391 u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5260 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z6460,Z1408,Z1408⟩,⟨(R u45 Z2383 45),Z7618,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3489⟩,⟨⟨Z565,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),Z565,Z565⟩,⟨(R u29 Z1557 29),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2614 113),Z3823⟩,⟨⟨(R Z962 u17 17),Z5589,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u36 Z1837 36),Z6992,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2853,Z4959⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5157 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1260 29),Z6106,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2239 u108 108),(R (R Z7425 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z492,Z5299,Z492,Z492⟩,⟨(R u124 Z1446 124),Z6546,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7666 u128 128),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3559⟩,⟨⟨(R Z615 u108 108),Z5430,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1595 93),Z6842,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u62 Z2736 62),Z3875⟩,⟨⟨Z1095,Z5662,Z1095,Z1095⟩,⟨Z1962,(R (R Z7076 u16 16) u80 80),Z1962,Z1962⟩,(R Z2887 u128 128),(R (R Z4994 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5041,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1144,Z5737,Z1144,Z1144⟩,⟨(R u8 Z2050 8),(R (R Z7191 u16 16) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z297 u72 72),(R (R Z5207 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1335,Z6248,Z1335,Z1335⟩,⟨(R u109 Z2317 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u62 Z3279 62)⟩,⟨⟨Z519,(R (R Z5336 u20 20) u84 84),Z519,Z519⟩,⟨(R u93 Z1493 93),Z6722,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2531 49),Z7760,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3665⟩,⟨⟨Z722,Z5490,Z722,Z722⟩,⟨(R (R Z1760 u97 97) u100 100),Z6872,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,(R Z2786 u126 126),Z4917⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5077 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,(R (R Z5828 u39 39) u103 103),Z1195,Z1195⟩,⟨(R u44 Z2151 44),Z7338,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u8 Z357 8),Z5231,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1368,Z6402,Z1368,Z1368⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7526,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3427⟩,⟨⟨Z551,(R (R Z5367 u20 20) u84 84),Z551,Z551⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6764 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2579 49),(R Z7842 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3769⟩,⟨⟨Z927,Z5538,Z927,Z927⟩,⟨(R u36 Z1825 36),(R (R Z6936 u16 16) u80 80),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2836 u103 103),(R (R Z4941 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5104,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1221 8),Z6008,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u44 Z2197 44),(R (R Z7402 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨(R u65 Z447 65),Z5267,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z6472,Z1412,Z1412⟩,⟨(R u45 Z2395 45),Z7634,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3498⟩,⟨⟨(R u44 Z574 44),(R (R Z5399 u20 20) u84 84),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1567 29),Z6813,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2628,Z3830⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5599,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u109 Z1906 109),Z7010,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2864,Z4966⟩⟩,⟨⟨⟨(R u8 Z249 8),(R (R Z5166 u39 39) u103 103),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1287 93),Z6118,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z7430 u16 16) u80 80),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3216⟩,⟨⟨Z498,(R (R Z5314 u20 20) u84 84),Z498,Z498⟩,⟨(R u124 Z1455 124),Z6570,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z7696 u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3582⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5436,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1628,Z6846,Z1628,Z1628⟩,(R u62 Z2748 62),Z3879⟩,⟨⟨Z1105,(R (R Z5680 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1968,(R Z7094 u128 128),Z1968,Z1968⟩,(R Z2891 u128 128),Z5001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5058,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,Z5743,Z1148,Z1148⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z7200 u16 16) u80 80),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u8 Z308 8),Z5215,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1347,Z6286,Z1347,Z1347⟩,⟨(R u109 Z2321 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3323⟩,⟨⟨Z531,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),Z531,Z531⟩,⟨(R u93 Z1497 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),Z7770,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3729⟩,⟨⟨(R Z748 u16 16),Z5512,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,(R Z6877 u128 128),Z1765,Z1765⟩,Z2802,Z4923⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5082 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1199,Z5954,Z1199,Z1199⟩,⟨Z2171,(R Z7352 u128 128),Z2171,Z2171⟩,(R u124 Z3030 124)⟩,⟨⟨(R u8 Z365 8),Z5240,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1376,Z6418,Z1376,Z1376⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7556 u128 128),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3456⟩,⟨⟨Z557,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z557,Z557⟩,⟨(R u93 Z1531 93),(R (R Z6781 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2590 49),Z3800⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5555,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R Z6941 u16 16) u80 80),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,Z2840,(R (R Z4948 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u36 (R u8 Z159 8) 36),(R (R Z5119 u39 39) u103 103),(R u36 (R u8 Z159 8) 36),(R u36 (R u8 Z159 8) 36)⟩,⟨Z1242,Z6024,Z1242,Z1242⟩,⟨Z2209,(R (R Z7409 u16 16) u80 80),Z2209,Z2209⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨Z471,Z5281,Z471,Z471⟩,⟨Z1419,Z6486,Z1419,Z1419⟩,⟨(R u109 Z2412 109),Z7649,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3524⟩,⟨⟨(R u44 Z585 44),(R (R Z5407 u20 20) u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1581 93),Z6820,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2677 u84 84) u100 100),Z3854⟩,⟨⟨(R u29 Z1044 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1938,(R Z7052 u128 128),Z1938,Z1938⟩,Z2870,(R (R Z4971 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u8 Z263 8),Z5177,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1307,Z6128,Z1307,Z1307⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z7435 u16 16) u80 80),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,(R Z3258 u128 128)⟩,⟨⟨Z502,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),Z502,Z502⟩,⟨(R u29 Z1474 29),Z6586,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2508 113),(R Z7711 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3594⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5446 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1632 u16 16),Z6851,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u62 Z2754 62),Z3885⟩,⟨⟨Z1114,Z5689,Z1114,Z1114⟩,⟨Z1973,Z7131,Z1973,Z1973⟩,(R u49 Z2902 49),Z5006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5023,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1133,(R (R Z5725 u39 39) u103 103),Z1133,Z1133⟩,⟨(R u36 Z2041 36),Z7146,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u113 Z2934 113)⟩,⟨⟨Z290,(R (R Z5196 u20 20) u84 84),Z290,Z290⟩,⟨Z1316,Z6156,Z1316,Z1316⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z7444 u16 16) u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,(R u62 Z3266 62)⟩,⟨⟨Z507,(R (R Z5328 u20 20) u84 84),Z507,Z507⟩,⟨(R u93 Z1486 93),Z6668,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2522,Z7736,Z2522,Z2522⟩,Z3615⟩,⟨⟨(R Z695 u16 16),Z5460,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6857,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2772,Z4907⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5065 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,(R (R Z5795 u39 39) u103 103),Z1161,Z1161⟩,⟨(R u109 Z2115 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2997 u126 126)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5222,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1355,(R (R Z6316 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u109 Z2326 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3337⟩,⟨⟨Z543,(R (R Z5356 u20 20) u84 84),Z543,Z543⟩,⟨(R u29 Z1503 29),Z6742,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2556 113),(R Z7796 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3759⟩,⟨⟨(R Z774 u80 80),Z5525,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6891,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2817,Z4930⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5090,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1205,Z5980,Z1205,Z1205⟩,⟨(R Z2183 u108 108),(R Z7376 u128 128),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3035 124)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5254,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1396,Z6444,Z1396,Z1396⟩,⟨(R u109 Z2362 109),Z7600,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3465⟩,⟨⟨Z562,(R (R Z5389 u20 20) u84 84),Z562,Z562⟩,⟨(R u29 Z1554 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2605 113),Z3817⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5565 u39 39) u103 103),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u36 Z1834 36),(R Z6970 u128 128),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2849,Z4955⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R (R Z5140 u39 39) u103 103),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6066,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2236 u108 108),(R (R Z7419 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u62 Z3169 62)⟩,⟨⟨Z488,(R (R Z5291 u39 39) u103 103),Z488,Z488⟩,⟨Z1442,Z6536,Z1442,Z1442⟩,⟨(R u44 Z2452 44),Z7658,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3536⟩,⟨⟨(R Z612 u80 80),(R (R Z5423 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1592 93),(R Z6838 u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2720 113),Z3868⟩,⟨⟨(R u93 Z1082 93),Z5654,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1953,(R (R Z7072 u16 16) u80 80),Z1953,Z1953⟩,Z2879,Z4990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5032 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z5732,Z1140,Z1140⟩,⟨(R u36 Z2047 36),(R (R Z7173 u16 16) u80 80),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u62 Z2952 62)⟩,⟨⟨(R Z294 u72 72),(R (R Z5201 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1323,Z6212,Z1323,Z1323⟩,⟨(R u109 Z2314 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3273⟩,⟨⟨Z511,(R (R Z5333 u20 20) u84 84),Z511,Z511⟩,⟨(R u93 Z1490 93),Z6713,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2527 49),Z7742,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3620⟩,⟨⟨(R Z719 u80 80),(R (R Z5481 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1755,(R Z6862 u128 128),Z1755,Z1755⟩,(R Z2781 u126 126),(R (R Z4913 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5073 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,(R (R Z5819 u39 39) u103 103),Z1184,Z1184⟩,⟨(R Z2133 u97 97),Z7315,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3017⟩,⟨⟨(R Z352 u103 103),Z5228,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1359,(R (R Z6330 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u45 Z2331 45),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3397⟩,⟨⟨Z547,(R (R Z5364 u20 20) u84 84),Z547,Z547⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6756,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2575,(R Z7816 u128 128),Z2575,Z2575⟩,Z3764⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5533,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u36 Z1821 36),Z6896,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2828,(R (R Z4937 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5095,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1215 8),Z5994,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2187,(R Z7396 u128 128),Z2187,Z2187⟩,(R u124 Z3082 124)⟩,⟨⟨(R u65 Z440 65),Z5261,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z6462,Z1409,Z1409⟩,⟨(R u45 Z2385 45),(R Z7622 u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3493⟩,⟨⟨Z567,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),Z567,Z567⟩,⟨(R u29 Z1564 29),Z6801,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2615 113),Z3824⟩,⟨⟨Z979,(R (R Z5590 u39 39) u103 103),Z979,Z979⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6995,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z2855,Z4960⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5158,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1278 u17 17),Z6108,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R Z2240 u108 108),(R (R Z7426 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z495,Z5303,Z495,Z495⟩,⟨(R u124 Z1449 124),Z6548,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z7679,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3566⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5432,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1606,Z6843,Z1606,Z1606⟩,(R u62 Z2742 62),Z3876⟩,⟨⟨Z1098,(R (R Z5672 u39 39) u103 103),Z1098,Z1098⟩,⟨Z1963,(R (R Z7078 u16 16) u80 80),Z1963,Z1963⟩,(R Z2888 u128 128),Z4995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5046,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,Z5738,Z1145,Z1145⟩,⟨Z2070,(R (R Z7192 u16 16) u80 80),Z2070,Z2070⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z299 u72 72),Z5208,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1341,Z6258,Z1341,Z1341⟩,⟨(R u109 Z2318 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u62 Z3280 62)⟩,⟨⟨Z522,(R (R Z5339 u20 20) u84 84),Z522,Z522⟩,⟨(R u93 Z1494 93),Z6723,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),(R Z7762 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3668⟩,⟨⟨Z724,Z5493,Z724,Z724⟩,⟨(R (R Z1761 u97 97) u100 100),(R Z6873 u128 128),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,Z2787,Z4920⟩⟩,⟨⟨⟨Z88,(R (R Z5079 u20 20) u84 84),Z88,Z88⟩,⟨Z1196,(R (R Z5834 u39 39) u103 103),Z1196,Z1196⟩,⟨(R u44 Z2152 44),Z7340,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u8 Z359 8),Z5234,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1369,Z6404,Z1369,Z1369⟩,⟨(R u45 Z2336 45),(R Z7530 u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩,⟨⟨Z554,(R (R Z5368 u20 20) u84 84),Z554,Z554⟩,⟨(R u93 Z1527 93),Z6771,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2586 49),(R Z7847 u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3771⟩,⟨⟨Z929,Z5541,Z929,Z929⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z6937 u16 16) u80 80),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R Z2837 u103 103),(R (R Z4943 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5107 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,Z6012,Z1229,Z1229⟩,⟨(R u44 Z2198 44),(R (R Z7403 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u65 Z452 65),(R (R Z5277 u39 39) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,Z6477,Z1413,Z1413⟩,⟨(R u45 Z2398 45),Z7643,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3500⟩,⟨⟨(R u44 Z575 44),(R (R Z5402 u20 20) u84 84),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1568 29),(R Z6817 u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2650 u20 20) u60 60),Z3845⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5600 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7014,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2865,Z4967⟩⟩,⟨⟨⟨Z256,(R (R Z5168 u39 39) u103 103),Z256,Z256⟩,⟨(R u93 Z1292 93),Z6120,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2246 44),(R (R Z7432 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3234 u61 61)⟩,⟨⟨Z499,(R (R Z5315 u20 20) u84 84),Z499,Z499⟩,⟨(R u124 Z1458 124),Z6572,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7700,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3585⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5439,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1629 u16 16),(R Z6847 u128 128),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u62 Z2749 62),Z3880⟩,⟨⟨Z1107,(R (R Z5682 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1969,Z7114,Z1969,Z1969⟩,(R Z2892 u128 128),Z5003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5059,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1151,Z5746,Z1151,Z1151⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z7233,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u124 Z2986 124)⟩,⟨⟨Z317,Z5216,Z317,Z317⟩,⟨Z1348,(R (R Z6301 u16 16) u80 80),Z1348,Z1348⟩,⟨(R u109 Z2322 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325⟩,⟨⟨Z536,(R (R Z5345 u20 20) u84 84),Z536,Z536⟩,⟨(R u93 Z1498 93),Z6735,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2552 113),(R Z7775 u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3735⟩,⟨⟨Z750,(R (R Z5513 u39 39) u103 103),Z750,Z750⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6880 u128 128),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2805,Z4925⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5084 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,Z5956,Z1200,Z1200⟩,⟨Z2172,Z7357,Z2172,Z2172⟩,(R u124 Z3031 124)⟩,⟨⟨(R u8 Z366 8),Z5247,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1380,Z6420,Z1380,Z1380⟩,⟨(R u109 Z2356 109),(R Z7560 u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨Z558,(R (R Z5383 u20 20) u84 84),Z558,Z558⟩,⟨(R u93 Z1532 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2591 49),Z3810⟩,⟨⟨(R Z934 u81 81),(R (R Z5559 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u36 Z1830 36),(R (R Z6944 u16 16) u80 80),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2841,(R (R Z4951 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5127,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z6026 u128 128),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2229,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2229,Z2229⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨Z472,Z5284,Z472,Z472⟩,⟨Z1425,Z6500,Z1425,Z1425⟩,⟨(R u109 Z2420 109),(R Z7651 u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3527⟩,⟨⟨Z593,(R (R Z5408 u20 20) u84 84),Z593,Z593⟩,⟨(R u93 Z1582 93),Z6821,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2682 49),Z3855⟩,⟨⟨(R Z1065 u17 17),(R (R Z5626 u39 39) u103 103),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1943,(R (R Z7053 u16 16) u80 80),Z1943,Z1943⟩,Z2872,Z4972⟩⟩,⟨⟨⟨Z267,Z5189,Z267,Z267⟩,⟨Z1309,Z6130,Z1309,Z1309⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z7436 u16 16) u80 80),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,(R Z3259 u128 128)⟩,⟨⟨Z503,(R (R Z5320 u20 20) u84 84),Z503,Z503⟩,⟨(R u29 Z1477 29),Z6596,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2511 113),Z7723,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5447,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1653 u80 80),Z6852,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2757,Z3886⟩,⟨⟨Z1116,Z5692,Z1116,Z1116⟩,⟨Z1974,(R Z7136 u128 128),Z1974,Z1974⟩,(R u49 Z2908 49),Z5007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5028,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,(R (R Z5727 u39 39) u103 103),Z1134,Z1134⟩,⟨(R u36 (R u8 Z2043 8) 36),Z7150,(R u36 (R u8 Z2043 8) 36),(R u36 (R u8 Z2043 8) 36)⟩,(R u113 Z2939 113)⟩,⟨⟨Z291,(R (R Z5197 u20 20) u84 84),Z291,Z291⟩,⟨Z1317,Z6164,Z1317,Z1317⟩,⟨(R u45 Z2303 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u62 Z3267 62)⟩,⟨⟨Z508,(R (R Z5329 u20 20) u84 84),Z508,Z508⟩,⟨(R u93 Z1487 93),(R Z6670 u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2523 49),Z7737,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩,⟨⟨Z696,(R (R Z5473 u39 39) u103 103),Z696,Z696⟩,⟨(R (R Z1658 u80 80) u128 128),Z6858,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,Z2773,Z4909⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5066,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,Z5798,Z1167,Z1167⟩,⟨(R u109 Z2116 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2999⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5223,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1356,(R (R Z6318 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u109 Z2328 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3339⟩,⟨⟨Z544,(R (R Z5357 u20 20) u84 84),Z544,Z544⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6744,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2557 113),Z7803,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3761⟩,⟨⟨Z776,Z5526,Z776,Z776⟩,⟨(R (R Z1817 u97 97) u103 103),Z6892,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2818,Z4931⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5091,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1209 8),Z5988,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2184 u108 108),Z7383,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3044⟩,⟨⟨(R u1 Z408 1),Z5257,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,Z6454,Z1406,Z1406⟩,⟨(R u109 Z2364 109),(R Z7604 u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3467⟩,⟨⟨Z563,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z563,Z563⟩,⟨(R u29 Z1555 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2612 113),Z3818⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5571,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6976,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,Z2850,Z4957⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5141,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z6078,Z1254,Z1254⟩,⟨(R Z2237 u108 108),(R (R Z7421 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨Z489,Z5294,Z489,Z489⟩,⟨(R u124 Z1443 124),Z6538,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2459 u16 16),(R Z7659 u128 128),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3540⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5424,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1593 93),Z6839,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2731,Z3873⟩,⟨⟨(R u93 Z1083 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1954,(R (R Z7073 u16 16) u80 80),Z1954,Z1954⟩,Z2882,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5035 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,Z5733,Z1142,Z1142⟩,⟨(R u36 (R u8 Z2048 8) 36),Z7180,(R u36 (R u8 Z2048 8) 36),(R u36 (R u8 Z2048 8) 36)⟩,(R u62 Z2953 62)⟩,⟨⟨(R Z295 u72 72),(R (R Z5203 u20 20) u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1327,Z6242,Z1327,Z1327⟩,⟨(R u109 Z2315 109),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3274⟩,⟨⟨Z512,(R (R Z5334 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 Z1491 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2528 49),(R Z7747 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩,⟨⟨(R Z720 u80 80),(R (R Z5484 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1756,Z6869,Z1756,Z1756⟩,(R Z2782 u126 126),Z4914⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5074 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,(R (R Z5822 u39 39) u103 103),Z1190,Z1190⟩,⟨Z2136,(R Z7319 u128 128),Z2136,Z2136⟩,Z3018⟩,⟨⟨(R u8 Z354 8),Z5229,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1360,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1360,Z1360⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7496,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3417⟩,⟨⟨Z548,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z548,Z548⟩,⟨(R u29 Z1508 29),Z6759,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2577 49),Z7834,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3765⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5534 u39 39) u103 103),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u36 Z1822 36),(R (R Z6932 u16 16) u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2831,(R (R Z4938 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5101,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1216,Z5998,Z1216,Z1216⟩,⟨(R Z2188 u108 108),(R (R Z7399 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u65 Z441 65),Z5262,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z6464,Z1410,Z1410⟩,⟨(R u45 Z2386 45),Z7624,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3495⟩,⟨⟨Z568,(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),Z568,Z568⟩,⟨(R u29 Z1565 29),Z6803,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2616 113),Z3826⟩,⟨⟨Z980,Z5594,Z980,Z980⟩,⟨(R (R Z1894 u33 33) u39 39),Z7004,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2856,Z4962⟩⟩,⟨⟨⟨Z244,Z5164,Z244,Z244⟩,⟨(R u93 Z1281 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2241,(R (R Z7428 u16 16) u80 80),Z2241,Z2241⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z496,Z5309,Z496,Z496⟩,⟨Z1451,Z6552,Z1451,Z1451⟩,⟨(R (R Z2485 u80 80) u128 128),Z7692,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3575⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5434,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1624,Z6844,Z1624,Z1624⟩,(R u62 Z2743 62),Z3877⟩,⟨⟨Z1099,Z5673,Z1099,Z1099⟩,⟨Z1965,(R (R Z7080 u16 16) u80 80),Z1965,Z1965⟩,Z2889,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5053,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,Z5739,Z1146,Z1146⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z7193 u16 16) u80 80),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R Z2970 u60 60)⟩,⟨⟨Z300,Z5210,Z300,Z300⟩,⟨Z1344,Z6260,Z1344,Z1344⟩,⟨(R u109 Z2319 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3284⟩,⟨⟨Z525,(R (R Z5341 u20 20) u84 84),Z525,Z525⟩,⟨(R u93 Z1495 93),Z6725,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2549 113),(R Z7765 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩,⟨⟨(R Z745 u16 16),Z5505,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6874,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,Z2789,(R (R Z4921 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1197,Z5849,Z1197,Z1197⟩,⟨Z2161,Z7341,Z2161,Z2161⟩,(R u124 Z3028 124)⟩,⟨⟨(R u8 Z360 8),Z5236,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1370,Z6408,Z1370,Z1370⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7534,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3452⟩,⟨⟨Z555,(R (R Z5369 u20 20) u84 84),Z555,Z555⟩,⟨(R u93 Z1528 93),Z6774,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2587 49),Z3773⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5551 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z6938 u16 16) u80 80),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R Z2838 u103 103),(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5111,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1231,Z6016,Z1231,Z1231⟩,⟨(R u44 Z2199 44),(R (R Z7405 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨Z455,Z5278,Z455,Z455⟩,⟨Z1414,Z6478,Z1414,Z1414⟩,⟨(R u109 Z2409 109),Z7646,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3503⟩,⟨⟨(R u44 Z580 44),(R (R Z5403 u20 20) u84 84),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1569 29),Z6818,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u124 Z2659 124),Z3847⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5621,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1924,(R Z7015 u128 128),Z1924,Z1924⟩,Z2867,Z4968⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z5171 u39 39) u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1293 93),Z6122,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R Z3235 u61 61)⟩,⟨⟨Z500,(R (R Z5316 u20 20) u84 84),Z500,Z500⟩,⟨(R Z1460 u84 84),Z6578,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2506 113),Z7702,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5442,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1630 u16 16),Z6848,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u62 Z2751 62),Z3881⟩,⟨⟨Z1108,(R (R Z5683 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1971,Z7128,Z1971,Z1971⟩,Z2893,(R (R Z5004 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5061,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,Z5749,Z1154,Z1154⟩,⟨Z2083,(R Z7264 u128 128),Z2083,Z2083⟩,(R u124 Z2987 124)⟩,⟨⟨Z340,Z5217,Z340,Z340⟩,⟨Z1350,(R (R Z6302 u16 16) u80 80),Z1350,Z1350⟩,⟨(R u109 Z2323 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3327⟩,⟨⟨Z539,(R (R Z5352 u20 20) u84 84),Z539,Z539⟩,⟨(R u93 Z1499 93),Z6738,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2553 113),Z7788,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3739⟩,⟨⟨(R Z771 u80 80),Z5520,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R Z6882 u128 128),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,Z2809,Z4926⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5087 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1201,Z5964,Z1201,Z1201⟩,⟨Z2179,(R Z7361 u128 128),Z2179,Z2179⟩,(R u124 Z3032 124)⟩,⟨⟨(R u8 Z369 8),Z5249,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1383,Z6428,Z1383,Z1383⟩,⟨(R u109 Z2357 109),Z7573,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩,⟨⟨Z559,(R (R Z5384 u20 20) u84 84),Z559,Z559⟩,⟨(R u93 Z1534 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2602 113),Z3813⟩,⟨⟨Z936,(R (R Z5560 u39 39) u103 103),Z936,Z936⟩,⟨(R u36 Z1831 36),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2843,Z4952⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5130 u39 39) u103 103),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6030,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2230,(R (R Z7411 u16 16) u80 80),Z2230,Z2230⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z478,(R (R Z5285 u39 39) u103 103),Z478,Z478⟩,⟨(R (R Z1437 u20 20) u60 60),Z6512,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2421 109),Z7654,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3528⟩,⟨⟨Z594,(R (R Z5411 u20 20) u84 84),Z594,Z594⟩,⟨(R u93 Z1583 93),Z6823,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2693 49),Z3857⟩,⟨⟨(R u93 Z1070 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z7059,Z1946,Z1946⟩,Z2873,Z4975⟩⟩,⟨⟨⟨Z281,(R (R Z5193 u20 20) u84 84),Z281,Z281⟩,⟨Z1310,Z6136,Z1310,Z1310⟩,⟨(R u44 Z2255 44),(R (R Z7438 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R Z3260 u128 128)⟩,⟨⟨Z504,(R (R Z5321 u20 20) u84 84),Z504,Z504⟩,⟨(R (R u29 Z1483 29) u61 61),Z6614,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2512 113),(R Z7726 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3596⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5456 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u128 128),Z6853,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2763,Z4904⟩,⟨⟨Z1117,(R (R Z5717 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1975,Z7137,Z1975,Z1975⟩,(R u49 Z2913 49),Z5008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5029 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1135,(R (R Z5728 u39 39) u103 103),Z1135,Z1135⟩,⟨Z2044,(R Z7151 u128 128),Z2044,Z2044⟩,Z2942⟩,⟨⟨Z292,(R (R Z5199 u20 20) u84 84),Z292,Z292⟩,⟨Z1321,(R Z6166 u128 128),Z1321,Z1321⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7448 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u62 Z3268 62)⟩,⟨⟨Z509,(R (R Z5331 u20 20) u84 84),Z509,Z509⟩,⟨(R u93 Z1488 93),Z6696,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2524 49),Z7738,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩,⟨⟨Z714,Z5474,Z714,Z714⟩,⟨(R u36 Z1723 36),Z6859,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2776,Z4910⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5069,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1169,Z5801,Z1169,Z1169⟩,⟨(R u109 Z2121 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3011⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5226,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1357,(R (R Z6326 u16 16) u80 80),Z1357,Z1357⟩,⟨Z2329,(R (R Z7481 u16 16) u80 80),Z2329,Z2329⟩,Z3393⟩,⟨⟨Z545,(R (R Z5359 u20 20) u84 84),Z545,Z545⟩,⟨(R u29 Z1505 29),(R Z6747 u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2558 113),Z7806,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩,⟨⟨Z900,Z5528,Z900,Z900⟩,⟨(R u36 Z1819 36),Z6893,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2820,Z4933⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5093,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1210,Z5990,Z1210,Z1210⟩,⟨(R Z2185 u108 108),Z7389,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3051⟩,⟨⟨(R u1 Z420 1),Z5259,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1407,Z6458,Z1407,Z1407⟩,⟨Z2382,(R Z7611 u128 128),Z2382,Z2382⟩,Z3488⟩,⟨⟨Z564,(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),Z564,Z564⟩,⟨(R u29 Z1556 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2613 113),Z3820⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5583,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6981 u128 128),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2851,(R (R Z4958 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5144,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R Z6098 u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),(R (R Z7424 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z491,Z5297,Z491,Z491⟩,⟨Z1445,Z6540,Z1445,Z1445⟩,⟨(R (R Z2482 u108 108) u128 128),Z7661,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3555⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5427,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1594 93),Z6840,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2734,Z3874⟩,⟨⟨(R Z1091 u81 81),Z5656,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1957,(R (R Z7074 u16 16) u80 80),Z1957,Z1957⟩,Z2885,Z4993⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5038,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1143,Z5734,Z1143,Z1143⟩,⟨(R u36 (R u8 Z2049 8) 36),(R (R Z7190 u16 16) u80 80),(R u36 (R u8 Z2049 8) 36),(R u36 (R u8 Z2049 8) 36)⟩,(R u62 Z2963 62)⟩,⟨⟨(R Z296 u72 72),(R (R Z5204 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1330,Z6244,Z1330,Z1330⟩,⟨(R u109 Z2316 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 Z3278 62)⟩,⟨⟨Z518,(R (R Z5335 u20 20) u84 84),Z518,Z518⟩,⟨(R u93 Z1492 93),Z6721,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2529 49),(R Z7758 u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3651⟩,⟨⟨(R Z721 u80 80),(R (R Z5487 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1759 u97 97) u100 100),Z6870,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R Z2784 u126 126),Z4915⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5076 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1194,(R (R Z5827 u39 39) u103 103),Z1194,Z1194⟩,⟨(R u44 Z2150 44),Z7334,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u8 Z356 8),Z5230,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1363,(R (R (R Z6348 u16 16) u80 80) u128 128),Z1363,Z1363⟩,⟨(R u45 Z2333 45),Z7507,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3424⟩,⟨⟨Z550,(R (R Z5366 u20 20) u84 84),Z550,Z550⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6763 u128 128),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2578 49),(R Z7841 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3767⟩,⟨⟨Z926,Z5535,Z926,Z926⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z6934 u16 16) u80 80),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R Z2834 u103 103),(R (R Z4939 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5103,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1217 8),Z6000,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2189,(R (R Z7401 u16 16) u80 80),Z2189,Z2189⟩,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z446 65),Z5264,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z6470,Z1411,Z1411⟩,⟨(R u45 Z2394 45),Z7633,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3496⟩,⟨⟨(R u44 Z569 44),(R (R Z5397 u20 20) u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1566 29),(R Z6805 u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2617 113),Z3829⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5597,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u109 Z1905 109),(R Z7008 u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2858,Z4965⟩⟩,⟨⟨⟨Z247,(R (R Z5165 u39 39) u103 103),Z247,Z247⟩,⟨(R u93 Z1286 93),Z6114,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2243 44),(R (R Z7429 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3211⟩,⟨⟨Z497,(R (R Z5313 u20 20) u84 84),Z497,Z497⟩,⟨(R u124 Z1452 124),Z6554,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z7694,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3581⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5435 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1627 u16 16),Z6845,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u62 Z2745 62),Z3878⟩,⟨⟨Z1101,Z5674,Z1101,Z1101⟩,⟨Z1966,(R (R (R Z7081 u16 16) u80 80) u128 128),Z1966,Z1966⟩,(R Z2890 u128 128),Z4998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5057 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,Z5742,Z1147,Z1147⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z7196 u16 16) u80 80),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u8 Z302 8),(R (R Z5214 u39 39) u103 103),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1345,Z6278,Z1345,Z1345⟩,⟨(R u109 Z2320 109),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3321⟩,⟨⟨Z530,(R (R Z5343 u20 20) u84 84),Z530,Z530⟩,⟨(R u93 Z1496 93),(R Z6730 u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2550 113),(R Z7767 u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3708⟩,⟨⟨(R Z747 u16 16),Z5509,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1763 u97 97),Z6875,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2796,Z4922⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5081 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,Z5865,Z1198,Z1198⟩,⟨Z2170,Z7348,Z2170,Z2170⟩,(R u124 Z3029 124)⟩,⟨⟨(R u8 Z363 8),(R (R Z5239 u39 39) u103 103),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1374,Z6416,Z1374,Z1374⟩,⟨(R u45 Z2338 45),(R Z7538 u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3455⟩,⟨⟨Z556,(R (R Z5372 u20 20) u84 84),Z556,Z556⟩,⟨(R u93 Z1529 93),(R Z6778 u128 128),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2588 49),Z3793⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5552,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u36 Z1828 36),(R (R Z6940 u16 16) u80 80),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z2839 u103 103),(R (R Z4945 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z5114,Z141,Z141⟩,⟨Z1236,Z6020,Z1236,Z1236⟩,⟨Z2205,(R (R Z7406 u16 16) u80 80),Z2205,Z2205⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z459,Z5279,Z459,Z459⟩,⟨Z1416,Z6480,Z1416,Z1416⟩,⟨(R u109 Z2411 109),Z7647,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3506⟩,⟨⟨(R u44 Z581 44),(R (R Z5404 u20 20) u84 84),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1580 93),Z6819,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u124 Z2665 124),Z3852⟩,⟨⟨Z1042,Z5624,Z1042,Z1042⟩,⟨Z1930,(R Z7026 u128 128),Z1930,Z1930⟩,Z2869,Z4970⟩⟩,⟨⟨⟨(R u8 Z262 8),Z5174,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1304 u81 81),Z6124,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u44 Z2249 44),(R (R Z7434 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R Z3237 u61 61)⟩,⟨⟨Z501,(R (R Z5318 u20 20) u84 84),Z501,Z501⟩,⟨(R u29 Z1468 29),Z6580,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),(R Z7704 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3591⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5443,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1631 u16 16),Z6850,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u62 Z2752 62),Z3882⟩,⟨⟨Z1111,(R (R Z5686 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1972,Z7129,Z1972,Z1972⟩,(R u49 Z2895 49),Z5005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,(R (R Z5789 u39 39) u103 103),Z1155,Z1155⟩,⟨(R u45 Z2084 45),Z7278,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2988 124)⟩,⟨⟨Z343,Z5218,Z343,Z343⟩,⟨Z1353,(R (R Z6310 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨Z541,(R (R Z5354 u20 20) u84 84),Z541,Z541⟩,⟨(R u29 Z1501 29),Z6739,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2554 113),(R Z7790 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3756⟩,⟨⟨(R Z772 u80 80),Z5521,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R Z6883 u128 128),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,(R Z2810 u39 39),Z4928⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5088,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1203,(R (R Z5970 u16 16) u80 80),Z1203,Z1203⟩,⟨Z2180,(R Z7369 u128 128),Z2180,Z2180⟩,(R u124 Z3033 124)⟩,⟨⟨(R u8 Z372 8),(R (R Z5250 u39 39) u103 103),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1386,Z6434,Z1386,Z1386⟩,⟨(R u109 Z2359 109),Z7592,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3463⟩,⟨⟨Z560,(R (R Z5385 u20 20) u84 84),Z560,Z560⟩,⟨(R Z1552 u126 126),(R (R Z6784 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2603 113),Z3814⟩,⟨⟨Z953,(R (R Z5561 u39 39) u103 103),Z953,Z953⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6962,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,Z2844,Z4953⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z5131,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1251 u72 72),(R (R Z6042 u16 16) u80 80),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2232,(R (R Z7413 u16 16) u80 80),Z2232,Z2232⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z483,(R (R Z5286 u39 39) u103 103),Z483,Z483⟩,⟨(R (R Z1439 u20 20) u60 60),Z6520,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2424 109),Z7655,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3531⟩,⟨⟨Z599,(R (R Z5414 u20 20) u84 84),Z599,Z599⟩,⟨(R u93 Z1590 93),(R Z6828 u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2708 113),Z3861⟩,⟨⟨(R u93 Z1076 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R (R Z7069 u16 16) u80 80),Z1948,Z1948⟩,Z2876,Z4978⟩⟩,⟨⟨⟨Z282,(R (R Z5194 u20 20) u84 84),Z282,Z282⟩,⟨Z1311,Z6140,Z1311,Z1311⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z7442 u16 16) u80 80),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,(R Z3261 u128 128)⟩,⟨⟨Z505,(R (R Z5323 u20 20) u84 84),Z505,Z505⟩,⟨(R u93 Z1484 93),Z6656,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),(R Z7729 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩,⟨⟨(R Z692 u16 16),Z5457,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6854,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2764,(R (R Z4905 u20 20) u84 84)⟩,⟨⟨Z1119,Z5718,Z1119,Z1119⟩,⟨Z1976,Z7139,Z1976,Z1976⟩,(R u113 Z2921 113),Z5011⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22606 ok22606)
