import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s38195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 1153055654153191432) (lf 57349)) (node (lf 122606218043535) (lf 116561319460940) (lf 1098986069003272260) (lf 122606218043535)) (node (lf 17114341567) (lf 7822239236948668891180) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 1130531059751780372) (lf 1925315) (lf 1925315))) (node (node (lf 13355901063) (lf 3219847) (lf 17181098006) (lf 13355901063)) (node (lf 3154468875) (lf 7822203197156533583896) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745223) (lf 139649654702126) (lf 57730333745223) (lf 57730333745223)) (node (lf 893005) (lf 882795697320525860) (lf 893005) (lf 893005))) (node (node (lf 14026924169) (lf 954848888547205148) (lf 114362363281476) (lf 14026924169)) (node (lf 35737416622125) (lf 6641611578635998052380) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 109964048269376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13798732086116386390102) (lf 138005084799032) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 87421443301511) (lf 13087653934) (lf 1153029267886997542) (lf 87421443301511)) (node (lf 1107989974220062870) (lf 7895990176750040891422) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 137997836812296) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 1130538762373087342) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3457357) (lf 6124994650483552600078) (lf 1335431)) (node (lf 10773132750418740527108) (lf 17046683715) (lf 1071965570348023878) (lf 10773132750418740527108)) (node (lf 106115624304816) (lf 11543347244) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443580645) (lf 891797948437413910) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004101) (lf 1335363) (lf 1153029266813255702) (lf 13490004101)) (node (lf 59926403915789) (lf 7896026202248525037592) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 105565196386356) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773485231) (lf 882796796832153638) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 900806791725080606) (lf 13959364688) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 7379517370382741323804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587159) (lf 13422395464) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310323383) (lf 1130538759554515012) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026202252887867526) (lf 963869287243235380) (lf 8707746005082144538672) (lf 7896026202252887867526)) (node (lf 1564861) (lf 8264961087021922041886) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 738675560435449868) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 9127264264) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 1153029266276384782) (lf 4630683653)) (node (lf 56628003266567) (lf 7084252369413516525592) (lf 1153055658985029712) (lf 56628003266567)) (node (lf 46734412161093) (lf 7084360467899201519662) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 16845668388) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 900803493190197272) (lf 130852890460196) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 1143997876692156440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 117659824472116) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315529777) (lf 1130538757541249062) (lf 7315529777) (lf 7315529777))) (node (node (lf 117108257235091) (lf 810742501865848876) (lf 130857722298476) (lf 117108257235091)) (node (lf 64325255864341) (lf 954848888547278876) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 1144030862041055308) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 208914994790460) (lf 140750777180230) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 84122774184073) (lf 954863187500105782) (lf 1107982273275953200) (lf 84122774184073)) (node (lf 1548349) (lf 1144001175227039774) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1107970729880502284) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 7674638242969750470664) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 129752305074196) (lf 2617319431)) (node (lf 15637733541) (lf 8264852997332330070040) (lf 1153056760509939822) (lf 15637733541)) (node (lf 127008023060679) (lf 7822284274044454305838) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 2056280) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 127555160834096) (lf 25840603750411)) (node (lf 91277957943850287122137102) (lf 711654508132024348) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223433) (lf 9371846809433940754486) (lf 6510223433) (lf 6510223433)) (node (lf 7852679253) (lf 1130534360165761072) (lf 7852679253) (lf 7852679253))) (node (node (lf 7822230220957683957892) (lf 1008900885470511148) (lf 891802892078989348) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 6715389548831227346974) (lf 31339772796967) (lf 31339772796967)) (node (lf 778323) (lf 1130484879457419272) (lf 778323) (lf 778323)) (node (lf 9408965512754617893054) (lf 138005084799064) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164998020038606868) (lf 1144019866924638272) (lf 130849266401336) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 7895990184446622285868) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 1062934733740933134) (lf 942183) (lf 942183)) (node (lf 3359031) (lf 8707754990291166740488) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 107761535320076) (lf 548871)) (node (lf 999903581552459918) (lf 117660831105100) (lf 8781695121958818873412) (lf 999903581552459918)) (node (lf 12819226783) (lf 7379562415175108132908) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1098963531162615828) (lf 1876069) (lf 1876069))) (node (node (lf 1188963496369373188) (lf 3441021) (lf 6494001593950499291158) (lf 1188963496369373188)) (node (lf 15772000427) (lf 6715425574329711493144) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 8265105211006091182126) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693613) (lf 90170356072484) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202701) (lf 1144021518205829148) (lf 130855037943876) (lf 14027202701)) (node (lf 11879702701) (lf 95667980976156) (lf 11879702701) (lf 11879702701)) (node (lf 134704470319301) (lf 1008911876090331200) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086115580952630) (lf 936856485035114564) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118207768879239) (lf 864790095440904244) (lf 1107976775717814310) (lf 118207768879239)) (node (lf 35737953558553) (lf 7084360459103108497438) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1071941932593037320) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 140753864188020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3424597) (lf 90169483231246) (lf 1335443)) (node (lf 12148121765) (lf 1008922875703066708) (lf 1153049061244076102) (lf 12148121765)) (node (lf 140750441922736) (lf 1144008871808434220) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906676933) (lf 85222218203158) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490135177) (lf 734173610880778264) (lf 1153035863883120662) (lf 13490135177)) (node (lf 90673421238057828838834188) (lf 105563317338136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035269) (lf 9371810779537410097204) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407344877742) (lf 936839992360697894) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 10603749406) (lf 135253889826896) (lf 1220629)) (node (lf 12282388627) (lf 8264961085922410414108) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 116561655005256) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896681) (lf 108862053744710) (lf 16577896681) (lf 16577896681))) (node (node (lf 13745439023113) (lf 1144013272338382900) (lf 8560181059691454447664) (lf 13745439023113)) (node (lf 2056381) (lf 7822284265248361283614) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 85221546852364) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 127552476479496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 8781695092272004923406) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 7895909108658213191704) (lf 1071986461069115480) (lf 10847144912192639614982)) (node (lf 125908377215173) (lf 8264952088618760306734) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 16845766704) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932933) (lf 107212584878104) (lf 107763280150566) (lf 42333143932933)) (node (lf 26941189349415) (lf 139648178307096) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 8265105214304626065460) (lf 59928820162629) (lf 59928820162629)) (node (lf 1657385143260282928) (lf 1130511270421233712) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 99516339658901) (lf 864785690951942188) (lf 135255903092846) (lf 99516339658901)) (node (lf 99517816152213) (lf 116558702215196) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603545) (lf 123159530176596) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 1044949473161969744) (lf 2089087) (lf 2089087))) (node (node (lf 84122707067016) (lf 1008906383028650038) (lf 1153049059767681072) (lf 84122707067016)) (node (lf 532541) (lf 139648580960286) (lf 532541) (lf 532541)) (node (lf 1585320401457348688) (lf 738675560569667598) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260711) (lf 1062924286098341896) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3178869) (lf 17181081620) (lf 4764852231)) (node (lf 11879620745) (lf 7084324427007554584600) (lf 11879620745) (lf 11879620745)) (node (lf 963880284776317062) (lf 900815588086579246) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908937) (lf 16846258284) (lf 1908937) (lf 1908937))) (node (node (lf 10671480971) (lf 878297595318222876) (lf 135251742343216) (lf 10671480971)) (node (lf 131403519221903) (lf 8264852999531353325596) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 1008906378532192310) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 140749299908635) (lf 7852433461) (lf 7852433461))) (node (node (lf 30238650343447) (lf 810743601377476654) (lf 1062939679261392932) (lf 30238650343447)) (node (lf 65424633258023) (lf 94568603549726) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765570287955020955674) (lf 738675560167014408) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304291655872) (lf 1130533264412213352) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 846763051944411276) (lf 13422362691) (lf 1099008059235991608) (lf 846763051944411276)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 548899) (lf 738675560972320788) (lf 548899) (lf 548899)) (node (lf 3178809) (lf 8560226073697495678984) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 129751768203276) (lf 77978150488493595035746308)) (node (lf 319523) (lf 14228414548) (lf 1153052359644790852) (lf 319523)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 738675561106538518) (lf 7047258149) (lf 7047258149))) (node (node (lf 1188989885655097350) (lf 3359103) (lf 792716003695263766) (lf 1188989885655097350)) (node (lf 8633859947400709554314) (lf 98966247473176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 7379517383576880857140) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233580) (lf 1071946881670430756) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489046913160) (lf 783713201077731358) (lf 114362497499206) (lf 936845489046913160)) (node (lf 1450159) (lf 7084360458003596869660) (lf 1450159) (lf 1450159)) (node (lf 134704470204565) (lf 123158187999296) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 1130531062973005892) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782145171) (lf 900818886352986164) (lf 891809487940681776) (lf 118209782145171)) (node (lf 516157) (lf 7822230222052832739358) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 1107970729612066824) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 6124994647185017716744) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3424599) (lf 135249460641806) (lf 872488965)) (node (lf 15369412773) (lf 1144031964036055126) (lf 1044949469739286608) (lf 15369412773)) (node (lf 581699) (lf 139649520484396) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1130533258909286422) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 783709901133471768) (lf 1153051257046138902) (lf 1006739467)) (node (lf 130304007577765) (lf 9371810764144247308312) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747652) (lf 7896107282434980642868) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976937) (lf 1044926383417786406) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190542357) (lf 963857187447791646) (lf 15972810840) (lf 46731190542357)) (node (lf 1482805) (lf 7822284264148849655836) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 7896161336625625464904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17181884660) (lf 1062958374113345606) (lf 17181884660) (lf 17181884660))) (node (node (lf 48929945346057) (lf 900819991971561526) (lf 936845485422542896) (lf 48929945346057)) (node (lf 2056383) (lf 900806791993557022) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 85221547114508) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 17180983304) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 90169885884436) (lf 13221601413)) (node (lf 12282290311) (lf 6420178589958019465240) (lf 140753461166168) (lf 12282290311)) (node (lf 1026930679425286276) (lf 819750794793762862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 13154607172) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988683) (lf 954852741401444376) (lf 130853024677926) (lf 11610988683)) (node (lf 61026184060967) (lf 9371909843336049639448) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 105565330604086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852679219) (lf 1130517867491098672) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136316053) (lf 94563100811308) (lf 747687704002871332) (lf 117110136316053)) (node (lf 134702322458773) (lf 7896161312436369653788) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 139653010145376) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884026638398) (lf 1130534362313244752) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 237595) (lf 105558217089088) (lf 107758045659192) (lf 237595)) (node (lf 4094009373) (lf 8265105202209998159902) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474257) (lf 792718756098211854) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375405) (lf 882780299661443080) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 90170020102166) (lf 9597689991)) (node (lf 96768164659336) (lf 7895981166252251250712) (lf 96768164659336) (lf 96768164659336)) (node (lf 1646665) (lf 11677564974) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 16510050422) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745353871) (lf 900805692213452828) (lf 13959299128) (lf 11745353871)) (node (lf 131403384938639) (lf 6715389547731715719196) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 123157516910646) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 108862053597240) (lf 16443547861) (lf 16443547861))) (node (node (lf 47830836371475) (lf 900815593925050414) (lf 140748494929956) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 9371720695450234617886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056413) (lf 1130500272620437512) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 1130537662458789992) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 963880284506996808) (lf 1153030369411907652) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 7822230229749414133804) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 1130500273425743892) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 1062924286098604040) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 8560081960708442816524) (lf 1335429)) (node (lf 1368227) (lf 15033720928) (lf 8707800060372300988486) (lf 1368227)) (node (lf 1441187619047702576) (lf 109962706092076) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 792718756635082774) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268778631) (lf 3473791) (lf 936831191234314262) (lf 10268778631)) (node (lf 59926403964941) (lf 7084369463003828371480) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745161) (lf 8264961099116549947444) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 1130538757407031332) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 130855172161606) (lf 1543675923)) (node (lf 12953460909) (lf 7896017197248293535772) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 9371900858127027437632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 1130534361507938372) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145159) (lf 12080930868) (lf 7305793455477668479024) (lf 118209782145159)) (node (lf 516139) (lf 819741998700740638) (lf 516139) (lf 516139)) (node (lf 761933) (lf 698139315498287116) (lf 761933) (lf 761933)) (node (lf 3162391) (lf 675614716802023432) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 9076545759876487626766) (lf 1409392645)) (node (lf 125906229436549) (lf 6346382606463792283672) (lf 8781695128555888640080) (lf 125906229436549)) (node (lf 1630403) (lf 8265105209906579554348) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1130538756467507222) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 819744752580083736) (lf 108862657576996) (lf 13624254603)) (node (lf 130304812884109) (lf 10201169944) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044949476249731208) (lf 963869282075770932) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449944113) (lf 1071947981182058534) (lf 7449944113) (lf 7449944113))) (node (node (lf 46732801187861) (lf 1144021518340046878) (lf 129757942218856) (lf 46732801187861)) (node (lf 64324987412517) (lf 900805692481929244) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 15033172044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089211) (lf 1098987171132375110) (lf 2089211) (lf 2089211))) (node (node (lf 48932092846101) (lf 100060658950198) (lf 1044931877553242160) (lf 48932092846101)) (node (lf 1400987) (lf 10603823134) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 1130533258238197772) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 8707610875103090622472) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 108861583835156) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 711652309108768792) (lf 9003083094431732973676) (lf 127005875364007)) (node (lf 56630687883271) (lf 8264961095818015064110) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 16845946950) (lf 16577781927) (lf 16577781927))) (node (node (lf 11611119757) (lf 1143997876691820568) (lf 107763951239216) (lf 11611119757)) (node (lf 61026049777679) (lf 6641539521041959993372) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 9371810780636921724982) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 1130531061630828592) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641530511650192507012) (lf 13087637548) (lf 1107975676205924388) (lf 6641530511650192507012)) (node (lf 1098977826827436180) (lf 9371909845535072895004) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691760790363645214744) (lf 9371954913417183887446) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358887615) (lf 138004547862616) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1269907) (lf 13087801408) (lf 1044949469739221048) (lf 1269907)) (node (lf 12953559213) (lf 7379481350381815316524) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652176) (lf 936833944174329870) (lf 140752589652176) (lf 140752589652176)) (node (lf 3457327) (lf 1153029265873731592) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134610055) (lf 3277175) (lf 10067050518) (lf 10134610055)) (node (lf 127555161342088) (lf 6715398552731947221016) (lf 127555161342088) (lf 127555161342088)) (node (lf 40136939708425) (lf 1144009971320061998) (lf 40136939708425) (lf 40136939708425)) (node (lf 893035) (lf 747687708499165220) (lf 893035) (lf 893035))) (node (node (lf 9597722761) (lf 10940022812) (lf 16375513144) (lf 9597722761)) (node (lf 8781505959783715651726) (lf 7822194192156302082076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610181) (lf 9371900852629469298742) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 16845045816) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 95668450983982) (lf 8560081975002093977638) (lf 84023517546404981246148614)) (node (lf 855784546461073558) (lf 7379481342685233922078) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 891797947497889800) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 1130537662727225452) (lf 3350935) (lf 3350935))) (node (node (lf 10551960965571011592206) (lf 1335372) (lf 1153035866970128452) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 7084369473998944649260) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 1130512368053829652) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 8781695088973470040072) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 675616913677795340) (lf 90117)) (node (lf 855771350710796430) (lf 117653516156963) (lf 1107993268392230980) (lf 855771350710796430)) (node (lf 12819292335) (lf 7896026213243641315372) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1130533258775068692) (lf 1925283) (lf 1925283))) (node (node (lf 13356032135) (lf 3375485) (lf 6125057705276382412822) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 7895990173451506008088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 7896161322331974303790) (lf 48933166964745) (lf 48933166964745)) (node (lf 892973) (lf 1130511269615927332) (lf 892973) (lf 892973))) (node (node (lf 14027202703) (lf 963856087936163868) (lf 13154058308) (lf 14027202703)) (node (lf 3288719405) (lf 6715398554930970476572) (lf 3288719405) (lf 3288719405)) (node (lf 102762089264516544363790356) (lf 12885524544) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13798732086116386390070) (lf 138005219033144) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 100615985504407) (lf 1008901984982138926) (lf 8707800042780114944038) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 8264925058224903012382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 1130531058946473992) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 140753461534830) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3490125) (lf 675618013189423118) (lf 1597575)) (node (lf 10773348927599370608674) (lf 17047249022) (lf 140750776631366) (lf 10773348927599370608674)) (node (lf 1153027620231151792) (lf 954857684640301100) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241477) (lf 1130512368188047382) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778629) (lf 734172511369134104) (lf 891795195497594902) (lf 10268778629)) (node (lf 90673421238059478307651620) (lf 8264961083723387158552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035271) (lf 7822284277342989189172) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452463) (lf 1130511269750145062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 86866519416862) (lf 127557308317776) (lf 12013723795)) (node (lf 12282405043) (lf 819740899189112860) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 954873077803089992) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310192311) (lf 140754334285892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7896026205551489900678) (lf 963869282075697204) (lf 8781532981377116962864) (lf 7896026205551489900678)) (node (lf 1548467) (lf 9371765731446508404766) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 747682759690207244) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 107761266884616) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1153030365788028942) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 702645109854011416) (lf 1062977062656868440) (lf 10846928735012479320070)) (node (lf 97926681115943860034904130) (lf 810743595539005486) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 11141341222) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 83567984271384) (lf 135250937036836) (lf 1155085)) (node (lf 8707709974640019669132) (lf 116558433779736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162635) (lf 123157382692916) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047094321) (lf 140748629696550) (lf 7047094321) (lf 7047094321))) (node (node (lf 99516339626131) (lf 819749701120606252) (lf 134156257230956) (lf 99516339626131)) (node (lf 64324987297813) (lf 963856087936237596) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 1144031961552699468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994659388) (lf 140754334302278) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 84122707067016) (lf 954863182198366262) (lf 140749300236336) (lf 84122707067016)) (node (lf 4362575925) (lf 116558836432926) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 140747891376140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 792708307113869320) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 130851816718356) (lf 4764803079)) (node (lf 11879637129) (lf 9371657641756916432920) (lf 11879637129) (lf 11879637129)) (node (lf 118210990497927) (lf 7896071250339426730030) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908967) (lf 15570526312) (lf 1908967) (lf 1908967))) (node (node (lf 25840603750407) (lf 878288799225069596) (lf 129754184122416) (lf 25840603750407)) (node (lf 97318524510375) (lf 86871887822876) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101206729) (lf 12214435894) (lf 15101206729) (lf 15101206729)) (node (lf 7852679221) (lf 1130537658700693552) (lf 7852679221) (lf 7852679221))) (node (node (lf 7822230220957885309060) (lf 1144008874291871788) (lf 8560181053094384680996) (lf 7822230220957885309060)) (node (lf 31339772698647) (lf 7084324430306089467934) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 1130485978969063432) (lf 778315) (lf 778315)) (node (lf 17249067233) (lf 138005219033176) (lf 17249067233) (lf 17249067233))) (node (node (lf 10478164998020038606860) (lf 109956263641155) (lf 1062977062656868408) (lf 10478164998020038606860)) (node (lf 864795044384964764) (lf 8264925065921484406828) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843843) (lf 1071941932995690510) (lf 843843) (lf 843843)) (node (lf 3424567) (lf 8781541966586139164680) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 114358605185036) (lf 548875)) (node (lf 8191210140077751713934) (lf 139648916504652) (lf 1153049061109858372) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 864785691555921964) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1130537656821645332) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205143286557491204) (lf 3473789) (lf 7305658333195195957270) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 7084360455804573614104) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 9371909855430677545006) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 137999715860516) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202697) (lf 774708756708950046) (lf 134153572876356) (lf 14027202697)) (node (lf 106114751783085) (lf 7895990175650529263644) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1144019866924712000) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783987) (lf 107762542116932) (lf 17114783987) (lf 17114783987))) (node (node (lf 118209782161559) (lf 864790088998453300) (lf 140748629147686) (lf 118209782161559)) (node (lf 35737953542169) (lf 7379508364282998194206) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 1130534357481406472) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 140754334679156) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3539285) (lf 96766553096206) (lf 1597587)) (node (lf 11611185285) (lf 1008922877850550356) (lf 8781713137456840015942) (lf 11611185285)) (node (lf 140750441906352) (lf 116559775957036) (lf 140750441906352) (lf 140750441906352)) (node (lf 15906676901) (lf 137998776336406) (lf 15906676901) (lf 15906676901))) (node (node (lf 1646729) (lf 711652308504789016) (lf 1062931982679998486) (lf 1646729)) (node (lf 90673421238059478307602444) (lf 7822284261949826400280) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455598217) (lf 900818886621462580) (lf 114912455598217) (lf 114912455598217)) (node (lf 139654017663150) (lf 1130517866820010022) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 29139004465171) (lf 13087522846) (lf 17181573200) (lf 29139004465171)) (node (lf 16308953267) (lf 9371765730346996776988) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 117661166649416) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001705) (lf 138001997561926) (lf 17249001705) (lf 17249001705))) (node (node (lf 31337759301653) (lf 1144013269854871604) (lf 8707755012281399296048) (lf 31337759301653)) (node (lf 1564851) (lf 7896071241543333707806) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 882790748511567884) (lf 8523620447) (lf 8523620447)) (node (lf 3522845) (lf 129751499767816) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 1153052356020912142) (lf 13221568645)) (node (lf 12282355879) (lf 8264843990133075312664) (lf 1099008059235991640) (lf 12282355879)) (node (lf 117111478853765) (lf 9371756733043346669614) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 1269816) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 10939990040) (lf 114360350015526) (lf 42334217805837)) (node (lf 26941189349391) (lf 8265096191712208519192) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 9371909858729212428340) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657385142991847472) (lf 891809493645049904) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 117108525703317) (lf 900814494413422636) (lf 17181818990) (lf 117108525703317)) (node (lf 134702322573461) (lf 117658213859356) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348809) (lf 139652204838996) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884563640414) (lf 1062963871671484496) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10268885128) (lf 1144014371850010678) (lf 8781713125362212110384) (lf 10268885128)) (node (lf 4094074925) (lf 7896161313535881281566) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457315920) (lf 1130493675953225742) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 1071931485487300616) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3195253) (lf 792714902036152340) (lf 2617434119)) (node (lf 15637815461) (lf 774702703892070424) (lf 15637815461) (lf 15637815461)) (node (lf 1035937878814244998) (lf 109962840309806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976939) (lf 15973179502) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 810737553593761820) (lf 17181311024) (lf 11745222795)) (node (lf 96218744414351) (lf 9371657643955939688476) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 1144014369366573110) (lf 16309199059) (lf 16309199059)) (node (lf 13724904574675183108148) (lf 140749300785200) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830836387863) (lf 819750800632234030) (lf 1071946878650351652) (lf 47830836387863)) (node (lf 65424633258007) (lf 7822194193255813709854) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 1130493675550572552) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 1071984265065775208) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 13423370312) (lf 7674737355146901635140) (lf 990878240020267148)) (node (lf 4362592287) (lf 7379508371979579588652) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 1130493676355878932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211577) (lf 8707800026287440527368) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 135249326424076) (lf 1106053)) (node (lf 352291) (lf 14227767363) (lf 1153055658179723332) (lf 352291)) (node (lf 11806208975238779568176) (lf 8265006130714777223212) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 1130493676490096662) (lf 7852630117) (lf 7852630117))) (node (node (lf 1188989885655097348) (lf 3383707) (lf 8707655918795945803798) (lf 1188989885655097348)) (node (lf 1417261) (lf 7896017195049270280216) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 819754093328646196) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906717868) (lf 1130534359360454692) (lf 15906717868) (lf 15906717868))) (node (node (lf 114361021612172) (lf 810737553727979550) (lf 13288276038) (lf 114361021612172)) (node (lf 12953460911) (lf 810733699934355484) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364932) (lf 139650862661696) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783959) (lf 1062957274601717828) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615985488007) (lf 900827139937992756) (lf 96762929283120) (lf 100615985488007)) (node (lf 499755) (lf 7896017198347805163550) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 1130538755527983112) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 6493929528659879837704) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 6125057700878335901710) (lf 1409359877)) (node (lf 15369281669) (lf 1144031961552699459) (lf 1062963868517204048) (lf 15369281669)) (node (lf 614467) (lf 7896161321232462676012) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1071941933532561430) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 783715955561054232) (lf 91270471270436) (lf 2885787659)) (node (lf 130304812916909) (lf 900803493458673688) (lf 130304812916909) (lf 130304812916909)) (node (lf 936859236700815496) (lf 9371846808334429126708) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976913) (lf 1130531060959739942) (lf 7449976913) (lf 7449976913))) (node (node (lf 46732801155093) (lf 1008895937332641822) (lf 16375513176) (lf 46732801155093)) (node (lf 31339638579237) (lf 7896071240443822080028) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 9371900862525073948744) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16510779624) (lf 1130533262130511942) (lf 16510779624) (lf 16510779624))) (node (node (lf 48932092846103) (lf 900819985864613942) (lf 8560226095687728234544) (lf 48932092846103)) (node (lf 1466539) (lf 109961766567966) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 137998105247756) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 8707601867903835865096) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3228003) (lf 96766955749396) (lf 11074183301)) (node (lf 15503646887) (lf 6641539518842936737816) (lf 140753863868504) (lf 15503646887)) (node (lf 8412670170696942895236) (lf 100067235512366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 16845930564) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 954846689523949592) (lf 135251071254566) (lf 95118293049483)) (node (lf 61026184060943) (lf 9371954879332323426328) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827885064449117683724) (lf 7822284278442500816950) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577896691) (lf 96767425839152) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626117) (lf 107213927055404) (lf 792723700276658212) (lf 99516339626117)) (node (lf 846776247694688404) (lf 8265096193911231774748) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287332377) (lf 8265105231896812109908) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884494345342271550) (lf 1130538760359821392) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 253979) (lf 107215269232704) (lf 1062957271447273528) (lf 253979)) (node (lf 499757) (lf 9371909846634584522782) (lf 499757) (lf 499757)) (node (lf 123709958095056) (lf 137998239203342) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391789) (lf 8560172030501967134728) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3162487) (lf 10066788374) (lf 10134560903)) (node (lf 127555161342116) (lf 8264916047727113371672) (lf 127555161342116) (lf 127555161342116)) (node (lf 44535120453701) (lf 954858784151928878) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 16846340214) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911371) (lf 900827138327379996) (lf 720952) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 7084324429206577840156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8929188018558074372242) (lf 139650191573046) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547829) (lf 138001997414456) (lf 16443547829) (lf 16443547829))) (node (node (lf 30238650327047) (lf 900815587818102830) (lf 1153055656032239652) (lf 30238650327047)) (node (lf 93696104730989123407855638) (lf 6641611579735509680158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 137997836550152) (lf 1810587) (lf 1810587)) (node (lf 3227907) (lf 1108013062084804712) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 1144024264971190339) (lf 936856480538820676) (lf 1302559)) (node (lf 8523341879) (lf 7896017206044386557996) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 137998641856532) (lf 1876163) (lf 1876163)) (node (lf 3473723) (lf 1071931485487562760) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1062926485121597452) (lf 1597573)) (node (lf 1400995) (lf 15033172035) (lf 1153035867104346182) (lf 1400995)) (node (lf 1441187619047669808) (lf 7822320301741961707564) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 1130500273559961622) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370119) (lf 3506559) (lf 82469278122006) (lf 110511187370119)) (node (lf 26941055082509) (lf 819738700165857304) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135164195684672269221896) (lf 9371765743541136310324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927727) (lf 792724804284579878) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 819741998096760862) (lf 134153707094086) (lf 3422724115)) (node (lf 1581233) (lf 8264952078723155656732) (lf 1581233) (lf 1581233)) (node (lf 9003002017000365523092) (lf 8265105220901695832128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 1098986071620747332) (lf 16577650871) (lf 16577650871))) (node (node (lf 6715326495144419672198) (lf 12080144436) (lf 7674728336952530599984) (lf 6715326495144419672198)) (node (lf 516123) (lf 100066161770526) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 1130484879725854732) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 8707538817509052563464) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 7231916388498450808846) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 6420169582758764707864) (lf 8781713142954398154832) (lf 8412526040113556504708)) (node (lf 1663171) (lf 9371909854331165917228) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 140747891458070) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 819738699561877528) (lf 114360215797796) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 954846689524023320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175328511995280900106) (lf 1008905279020564532) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449747505) (lf 1130534359494672422) (lf 7449747505) (lf 7449747505))) (node (node (lf 83418980840614172431630340) (lf 783720904101576748) (lf 130857453863016) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 109961632350236) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 17046683724) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 1130537660177088582) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846089) (lf 12215148598) (lf 1062946276331159600) (lf 48932092846089)) (node (lf 2056363) (lf 954849988058906654) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 1071941932861472780) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 792708304966385672) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3260777) (lf 114359142055956) (lf 1105927)) (node (lf 8486322024707295297670) (lf 86871619387416) (lf 1153052362329145452) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 9371765740242601426990) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 13959913552) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 1144003925751349272) (lf 108863462883376) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 6715326497336932417564) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 109963377180726) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 1062946279485440048) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822122132367603810436) (lf 963864884028997667) (lf 140748494667812) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 9371954881531346681884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 698134917183275016) (lf 778333) (lf 778333)) (node (lf 9445881521099734106334) (lf 130852286480472) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269899) (lf 954868679756505152) (lf 1062963868517138488) (lf 1269899)) (node (lf 12953559197) (lf 783720898263105580) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 85221681332238) (lf 843877) (lf 843877)) (node (lf 3195187) (lf 7674737322161552801800) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3342711) (lf 129752439291926) (lf 11208351879)) (node (lf 127555161325704) (lf 7084333434206809341976) (lf 127555161325704) (lf 127555161325704)) (node (lf 48933703852103) (lf 116559910174766) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742797) (lf 1130494776941264932) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879440525) (lf 10469531676) (lf 16509747256) (lf 11879440525)) (node (lf 8781505959783715618958) (lf 7895981168451274506268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 8265105215404137693238) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975260759) (lf 138004279394360) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 87421443301523) (lf 95662612439086) (lf 9076590809066900946982) (lf 87421443301523)) (node (lf 1107989974220161190) (lf 783713201681711134) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 1130512367248523272) (lf 1826971) (lf 1826971)) (node (lf 3416479) (lf 140753326931995) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613777399830) (lf 622659) (lf 1044942872669519940) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 7379517379178834346028) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 1130517865612050452) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 8781713103371979554824) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 90169349013516) (lf 155653)) (node (lf 999886538786652302) (lf 117658683621452) (lf 140750642413636) (lf 999886538786652302)) (node (lf 12819292319) (lf 8264961094718503436332) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1071941933398343700) (lf 1990819) (lf 1990819))) (node (node (lf 7305658333200028598407) (lf 3391869) (lf 738672806019235862) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 8264925054926368129048) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 8265096203806836424750) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315497005) (lf 891802896575283236) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879424137) (lf 963877533110681628) (lf 127556503011396) (lf 11879424137)) (node (lf 4362477615) (lf 7084333436405832597532) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632852) (lf 954868679756578880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13798732086116386258998) (lf 891820488761327684) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118208171548823) (lf 1144009973803499566) (lf 1062940778773020710) (lf 118208171548823)) (node (lf 35737953558581) (lf 9371729702649489375262) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 1062934733338279944) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 1108019659154571380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3375445) (lf 9076473702282449567758) (lf 1204363)) (node (lf 10773348923200854310916) (lf 963886879429279828) (lf 8707908146763358076998) (lf 10773348923200854310916)) (node (lf 140750441922748) (lf 963864884029259820) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241445) (lf 936833944711200790) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370117) (lf 702645109250031640) (lf 1153030366324899862) (lf 110511187370117)) (node (lf 90673421184014633310388236) (lf 9371765728147973521432) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614601) (lf 7896071253637961613364) (lf 114912455614601) (lf 114912455614601)) (node (lf 139654017663206) (lf 891803996086911014) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161207443) (lf 107212987531294) (lf 129756331606096) (lf 14161207443)) (node (lf 12148170899) (lf 100066027552796) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 963880277192048712) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 936857584546742342) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7896026205551422750854) (lf 1008905279020367907) (lf 1153029268558086192) (lf 7896026205551422750854)) (node (lf 1548459) (lf 864777994974527518) (lf 1548459) (lf 1548459)) (node (lf 123160135106716) (lf 1130494775330652172) (lf 123160135106716) (lf 123160135106716)) (node (lf 3440925) (lf 108860778528776) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 1062927584633487374) (lf 9463472261)) (node (lf 10847144912193109418018) (lf 85772107743256) (lf 1071984262045827160) (lf 10847144912193109418018)) (node (lf 97926681079912863791333380) (lf 98967723868206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 16845684774) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143932939) (lf 89620398833688) (lf 17181212708) (lf 42333143932939)) (node (lf 8707709976289488437388) (lf 117657945423896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 139650057355316) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657385143260479568) (lf 138000520904752) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117108525670547) (lf 864785690750451747) (lf 135255768875116) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 1008892084881031196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 1144037459110920268) (lf 53332287348821) (lf 53332287348821)) (node (lf 208914457788476) (lf 114359611883600) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 84122707067016) (lf 963870381587324982) (lf 8707908134668730171440) (lf 84122707067016)) (node (lf 4362575917) (lf 117658348077086) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 698139315632504846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 8560081958509419560968) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543626759) (lf 3457393) (lf 134150351650836) (lf 1543626759)) (node (lf 15637815463) (lf 6420241640352802766872) (lf 15637815463) (lf 15637815463)) (node (lf 127008023044231) (lf 8265006131814288850990) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241481) (lf 16846225512) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961448981879698046982) (lf 774708756574732316) (lf 130853695766576) (lf 9961448981879698046982)) (node (lf 131403519221927) (lf 7822131141761518780444) (lf 131403519221927) (lf 131403519221927)) (node (lf 15034097864) (lf 954863182198439990) (lf 15034097864) (lf 15034097864)) (node (lf 7852564565) (lf 1107982275759226928) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 1144008871808360492) (lf 1153030367264423972) (lf 1237015)) (node (lf 65424767508519) (lf 7379472335485979164702) (lf 65424767508519) (lf 65424767508519)) (node (lf 778267) (lf 10402988040) (lf 778267) (lf 778267)) (node (lf 17249067201) (lf 17181925464) (lf 17249067201) (lf 17249067201))) (node (node (lf 85837127663780156267462668) (lf 109964249628744) (lf 1071984262045827128) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 9371729710346070769708) (lf 1564735) (lf 1564735)) (node (lf 876611) (lf 1130534357884059662) (lf 876611) (lf 876611)) (node (lf 3506487) (lf 1153030365385375752) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 9395961868) (lf 286739)) (node (lf 1335331) (lf 139646433067075) (lf 8781713136357328388164) (lf 1335331)) (node (lf 17114325151) (lf 105564659515436) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1130538756333289492) (lf 7852597349) (lf 7852597349))) (node (node (lf 1188989884648439812) (lf 3506557) (lf 792716001547780118) (lf 1188989884648439812)) (node (lf 15772016811) (lf 7379508360984463310872) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 9371954891426951331886) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906717924) (lf 1044925283906158628) (lf 15906717924) (lf 15906717924))) (node (node (lf 96766553849992) (lf 774706001822973982) (lf 135253084520516) (lf 96766553849992)) (node (lf 11879702701) (lf 8264925057125391384604) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206597) (lf 116561118134336) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 138001863344196) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615985488019) (lf 878307492533633076) (lf 8781695105466144456742) (lf 100615985488019)) (node (lf 1405154423445291032) (lf 810734799445983262) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510321741) (lf 1098963530357309448) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 81372987424776) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 9530179598) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 1144030864524427348) (lf 1153052359779008582) (lf 15369347237)) (node (lf 1597507) (lf 117659287601196) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1044920335768289302) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490135177) (lf 774708756306296856) (lf 140747555405846) (lf 13490135177)) (node (lf 130303739125925) (lf 7896071238244798824472) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 109963242962996) (lf 128106595131529) (lf 128106595131529)) (node (lf 139654017630382) (lf 91269867700262) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46731190509587) (lf 954852741804097566) (lf 15570108504) (lf 46731190509587)) (node (lf 16308920467) (lf 864776895462899740) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 123158724870216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248985321) (lf 1044943975603830854) (lf 17248985321) (lf 17248985321))) (node (node (lf 48929945346069) (lf 864791194952532022) (lf 9076689893756261417008) (lf 48929945346069)) (node (lf 1564843) (lf 8265006123018195828766) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 891797947766325260) (lf 6510338079) (lf 6510338079)) (node (lf 3359007) (lf 130851011411976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 82473304375316) (lf 10000375941)) (node (lf 11745419399) (lf 9371648634557661675544) (lf 140753326932056) (lf 11745419399)) (node (lf 1026937276696404162) (lf 7084369475098456277038) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257863) (lf 2056248) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270128132100) (lf 10201096216) (lf 11140792358) (lf 9887797121270128132100)) (node (lf 61026184060971) (lf 9371900836136794882072) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 9371954894725486215220) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657384043480219696) (lf 1130512369932877872) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 99516071190661) (lf 900827139401121836) (lf 135256305746036) (lf 99516071190661)) (node (lf 103915996881045) (lf 123155772080156) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348761) (lf 123159664394326) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640382) (lf 1130533262801600592) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10268868744) (lf 1144014369366499382) (lf 1153051258790969392) (lf 10268868744)) (node (lf 4094074909) (lf 8265096195010743402526) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401323098192) (lf 747682759824424974) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326247) (lf 140746615619592) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3228021) (lf 792714904183635988) (lf 4764917767)) (node (lf 15637717129) (lf 94568200896536) (lf 15637717129) (lf 15637717129)) (node (lf 8486466154191170060422) (lf 7896107279136445759534) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 16846323828) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480967) (lf 819744752848519196) (lf 13153894456) (lf 10671480967)) (node (lf 131403384971407) (lf 6420241642551826022428) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 116560447045686) (lf 14295916691) (lf 14295916691)) (node (lf 16443662549) (lf 107762541953080) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832447000599) (lf 864786796906020910) (lf 1098968476817227812) (lf 47832447000599)) (node (lf 65425170161703) (lf 7895981169550786134046) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810643) (lf 1130494775062216712) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 1130534363923857512) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873428) (lf 954873083104755784) (lf 8707755023276515573828) (lf 990895282651873428)) (node (lf 8523358271) (lf 810742496027377708) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 1130494775867523092) (lf 1892581) (lf 1892581)) (node (lf 3277113) (lf 1153035862943596552) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 17181016076) (lf 1138821)) (node (lf 417827) (lf 14362001475) (lf 936857580050448454) (lf 417827)) (node (lf 11806208975238779568176) (lf 9371810775139363586092) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 747682760361295894) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778631) (lf 3408255) (lf 9076590800270807924758) (lf 10268778631)) (node (lf 59926672416811) (lf 8264952076524132401176) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933703852041) (lf 100067638165556) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307833233580) (lf 1098968479434702884) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114361021612168) (lf 810734798842003486) (lf 127556637229126) (lf 114361021612168)) (node (lf 12953460909) (lf 98966515908636) (lf 12953460909) (lf 12953460909)) (node (lf 990909030104334484) (lf 7896161332227578953792) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783927) (lf 1130533261996294212) (lf 17114783927) (lf 17114783927))) (node (node (lf 118208171532423) (lf 98966985867316) (lf 1062946276330897456) (lf 118208171532423)) (node (lf 499739) (lf 8264952079822667284510) (lf 499739) (lf 499739)) (node (lf 761941) (lf 140747891343368) (lf 761941) (lf 761941)) (node (lf 3277077) (lf 7305586267904576503816) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 738668410120208398) (lf 2483101701)) (node (lf 99517413499013) (lf 1144037461594194016) (lf 140751447720016) (lf 99517413499013)) (node (lf 680003) (lf 8265096202707324796972) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 1130534358420930582) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 810737553325326360) (lf 96768029491236) (lf 5033287691)) (node (lf 130304812884133) (lf 109961363914776) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 12080218164) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976881) (lf 1062940781927301158) (lf 7449976881) (lf 7449976881))) (node (node (lf 29139004465157) (lf 1144003926154002462) (lf 16509747288) (lf 29139004465157)) (node (lf 31339638579221) (lf 8265006121918684200988) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 14227767372) (lf 135804116164807) (lf 135804116164807)) (node (lf 17181884648) (lf 1071965573368102982) (lf 17181884648) (lf 17181884648))) (node (node (lf 31337759285257) (lf 900827140072210486) (lf 8707800048277673082928) (lf 31337759285257)) (node (lf 1466523) (lf 7822320294045380313118) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 1044920335097200652) (lf 15101321431) (lf 15101321431)) (node (lf 3522847) (lf 1153011673687425032) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 9932570644) (lf 13221666949)) (node (lf 15503515783) (lf 6715326495137909162008) (lf 8781713156148537688168) (lf 15503515783)) (node (lf 1026937276495052932) (lf 7822239238048180518958) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 13288128539) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 954870333587488792) (lf 17181229094) (lf 10537246853)) (node (lf 25841409253391) (lf 6346391615862070296604) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 7896071254737473241142) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662547) (lf 138000521166896) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 11544059948) (lf 90165859516452) (lf 117108525670533)) (node (lf 1098981675319574692) (lf 9371900838335818137628) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48933972287513) (lf 9371909876321398472788) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304358953199) (lf 127553751547992) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286299) (lf 12886237248) (lf 140750642249784) (lf 1286299)) (node (lf 499741) (lf 9371954882630858309662) (lf 499741) (lf 499741)) (node (lf 140752589668572) (lf 882790748645785614) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457325) (lf 8707745983091911983112) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3211639) (lf 108861718052886) (lf 11208302727)) (node (lf 1044931881714614408) (lf 9371720692151699734552) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933166964805) (lf 963865983540887598) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 2097179) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 89620667269148) (lf 15838576696) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 774704902915325980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 7896161326730020814902) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 138002668585016) (lf 16443416757) (lf 16443416757))) (node (node (lf 47830836371463) (lf 900827139535339566) (lf 792724797640802342) (lf 47830836371463)) (node (lf 93696104730988573316399126) (lf 6715398556030482104350) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 882790748243132424) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 1130538761970434152) (lf 3260675) (lf 3260675))) (node (node (lf 52228882882575) (lf 1144024269602144328) (lf 8560226106682844512324) (lf 52228882882575)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 882790749048438804) (lf 1876131) (lf 1876131)) (node (lf 3506491) (lf 140746615881736) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 8781695091172493295628) (lf 1138823)) (node (lf 1466531) (lf 15033983072) (lf 1044943972181147718) (lf 1466531)) (node (lf 1441187618913452080) (lf 7896107278036934131756) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6778560549) (lf 137998776074262) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778629) (lf 3539327) (lf 1062931982679736342) (lf 10268778629)) (node (lf 59926672416805) (lf 100065759117336) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 7379562419573154644020) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523735087) (lf 1130500274633703462) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 864780749256523806) (lf 135253218738246) (lf 10134659219)) (node (lf 1466419) (lf 9371756723147742019612) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 9371909865326282195008) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310421687) (lf 1130537660042870852) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7895918115861830975622) (lf 954862087988478004) (lf 882802289893998640) (lf 7895918115861830975622)) (node (lf 417835) (lf 7822239229252087496734) (lf 417835) (lf 417835)) (node (lf 761885) (lf 698140415009931276) (lf 761885) (lf 761885)) (node (lf 3326231) (lf 1153003977105915912) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 8560081961807954444302) (lf 4630618117)) (node (lf 1368103) (lf 6641530511643681980440) (lf 9003074071839315427408) (lf 1368103)) (node (lf 1728707) (lf 9371954890327439704108) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 140754333909014) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 864780748853870616) (lf 11006574628) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 963853888912982040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772246155) (lf 1144013269854945332) (lf 15772246155) (lf 15772246155)) (node (lf 7315726417) (lf 1130537658029604902) (lf 7315726417) (lf 7315726417))) (node (node (lf 86321931657363) (lf 783720897659125804) (lf 135255500439656) (lf 86321931657363)) (node (lf 31339638464533) (lf 9371846795140289593372) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 963886874261880908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 1107994370387132486) (lf 2056427) (lf 2056427))) (node (node (lf 10330573011789929414664) (lf 12214362166) (lf 1071953475720118320) (lf 10330573011789929414664)) (node (lf 2056347) (lf 963857187447865374) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 1098963530625744908) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 7231916385199915925512) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 9932832788) (lf 1006706695)) (node (lf 11879637157) (lf 7822131139562495524888) (lf 1153055660864077932) (lf 11879637157)) (node (lf 12027736542807803314182) (lf 864786791067549742) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 720923) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907278172292) (lf 1143997876692082712) (lf 114361021104176) (lf 774704907278172292)) (node (lf 91277957880799342247591950) (lf 7084261378811794538524) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436448841) (lf 7822320307239519846454) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 1130533260654116912) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957885309074) (lf 963864884029186092) (lf 882795692824231972) (lf 7822230220957885309074)) (node (lf 1098981675319459988) (lf 6420241643651337650206) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761931) (lf 1130481580922486792) (lf 761931) (lf 761931)) (node (lf 9445881521099733975230) (lf 138004682096728) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1286173) (lf 963875879145463872) (lf 1071971067906097208) (lf 1286173)) (node (lf 12685058221) (lf 95669054717996) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 137998239465486) (lf 827459) (lf 827459)) (node (lf 3277107) (lf 891787498916200456) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 130851950936086) (lf 13355835527)) (node (lf 1400875) (lf 783709903146827800) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 117659421818926) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742765) (lf 792723704772952100) (lf 7315742765) (lf 7315742765))) (node (node (lf 14026924173) (lf 13087506460) (lf 2097208) (lf 14026924173)) (node (lf 8781505959233624260750) (lf 8264916049926136627228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 9371909859828724056118) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975162455) (lf 138004547862584) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100615582834835) (lf 107214061273134) (lf 91265371144230) (lf 100615582834835)) (node (lf 1107989974220161174) (lf 95668115193886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 936833943771676680) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 1099009161364930670) (lf 3449251) (lf 3449251))) (node (node (lf 10551960982613777399822) (lf 1597516) (lf 1062957271447437380) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 819749695282135084) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 85222083985428) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 9003074032256896827400) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 96766418878476) (lf 548869)) (node (lf 999903581552459926) (lf 117653516156995) (lf 8707908145663846449220) (lf 999903581552459926)) (node (lf 17114325175) (lf 9371765739143089799212) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1130534358286712852) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1122313) (lf 3416479) (lf 9076536757075279380502) (lf 1122313)) (node (lf 11611234443) (lf 9371729699350954491928) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 9371900848231422787630) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693645) (lf 1130512369127571492) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026907785) (lf 1144003926019784732) (lf 129755526299716) (lf 14026907785)) (node (lf 4362477613) (lf 783712102170083356) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726246480931749908) (lf 963875879145537600) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798700558169410289718) (lf 1130512371275055172) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100615582834823) (lf 819754099167117364) (lf 1098969576328855590) (lf 100615582834823)) (node (lf 31339772813337) (lf 6715425577628246376478) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 1130533257969762312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 1130538762775740532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3391829) (lf 1153003977508569102) (lf 1335435)) (node (lf 10773348927598900822020) (lf 963886874261880899) (lf 8781695123058330501190) (lf 10773348927598900822020)) (node (lf 1153027620231151792) (lf 1008900880974053420) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443613413) (lf 1130517865746268182) (lf 16443613413) (lf 16443613413))) (node (node (lf 1253513) (lf 878287699444989976) (lf 936831191771381782) (lf 1253513)) (node (lf 90673421238059478307651596) (lf 864774696439644184) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 8265006135112823734324) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144045712696983726) (lf 1130512369261789222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 130855843250256) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 7822239228152575868956) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 1144024264971223112) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249001717) (lf 1130517868967493702) (lf 17249001717) (lf 17249001717))) (node (node (lf 1253401) (lf 1008905283517022260) (lf 891809489148756016) (lf 1253401)) (node (lf 1548443) (lf 105563719991326) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 792718755963994124) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 9127526408) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 140747018534926) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 7822122132363240767512) (lf 140753058463832) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 7896017207143898185774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 11812429872) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888517) (lf 83567984533528) (lf 96768163708966) (lf 24740957888517)) (node (lf 1433647) (lf 123155503644696) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 9371900851529957670964) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657385143260479536) (lf 882802294390292528) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 86321931657349) (lf 864785697394393132) (lf 17181802604) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 1144000075715411996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 117661971955796) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711431637323710524) (lf 138002668650576) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10268885140) (lf 963877534855512118) (lf 8781695110963702595632) (lf 10268885140)) (node (lf 4362575901) (lf 123155906297886) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348696) (lf 1130485979371716622) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227943) (lf 936823494652919816) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 135249863294996) (lf 2617368583)) (node (lf 15637733513) (lf 6715389545532692463640) (lf 15637733513) (lf 15637733513)) (node (lf 1035945575462789314) (lf 9371810776238875213870) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908965) (lf 15838961772) (lf 1908965) (lf 1908965))) (node (node (lf 1215997189164187654) (lf 783715955829489692) (lf 134152230699056) (lf 1215997189164187654)) (node (lf 131404458762415) (lf 7895918118056491204636) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 963870381587398710) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 1130538758212337712) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044108140563) (lf 810743593928343587) (lf 1044925280483475492) (lf 17044108140563)) (node (lf 65424767508503) (lf 774706002426953758) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 16845438984) (lf 680011) (lf 680011)) (node (lf 17248821441) (lf 1062977065811017832) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386137229) (lf 13423108168) (lf 1071986461069115448) (lf 103914386137229)) (node (lf 4362592311) (lf 6715425585324827770924) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 1107970730014720014) (lf 942147) (lf 942147)) (node (lf 3522871) (lf 936823495189987336) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 127552744914956) (lf 548883)) (node (lf 303139) (lf 139651063988300) (lf 1153051260133146692) (lf 303139)) (node (lf 9371810785588483047582) (lf 7822284272944942678060) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 16845553686) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205143286557491204) (lf 3539325) (lf 7305703369191469744150) (lf 9740205143286557491204)) (node (lf 15771984011) (lf 810731500911099928) (lf 15771984011) (lf 15771984011)) (node (lf 48933166948361) (lf 7084369478396991160372) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307833233580) (lf 1062939682415673380) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114358739894408) (lf 783715955963707422) (lf 17181474884) (lf 114358739894408)) (node (lf 12953460911) (lf 9371729701549977747484) (lf 12953460911) (lf 12953460911)) (node (lf 121510330671253) (lf 117660629778496) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 1044942876092203076) (lf 16577880247) (lf 16577880247))) (node (node (lf 118208171532435) (lf 900818892459933748) (lf 1153052357631524902) (lf 118208171532435)) (node (lf 1405158271937331224) (lf 98966650126366) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 794717) (lf 1130537656016338952) (lf 794717) (lf 794717)) (node (lf 3244301) (lf 82472499068936) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3408215) (lf 129751902421006) (lf 1089541)) (node (lf 12148056197) (lf 1144030862041055299) (lf 1153055658313941062) (lf 12148056197)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1130531059885998102) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 774702703288090648) (lf 8781713111068560949270) (lf 1138699)) (node (lf 97318390243469) (lf 8265006119719660945432) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 7822320306140008218676) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983726) (lf 137999850078246) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29139004497941) (lf 954849988058832926) (lf 15838576728) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 105563585773596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 139651399532616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753999134952) (lf 1130531063107223622) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 31337759301641) (lf 878307492667850806) (lf 1153030368069730352) (lf 31337759301641)) (node (lf 1564827) (lf 9371810767442782191646) (lf 1564827) (lf 1564827)) (node (lf 8523604055) (lf 936833944040112140) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 135249057988616) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 6493929535256949604372) (lf 11074117765)) (node (lf 15503581351) (lf 6346391613663047041048) (lf 1108016358136594520) (lf 15503581351)) (node (lf 954873085387358340) (lf 7379517380278345973806) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257831) (lf 13153894427) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246859) (lf 13087473688) (lf 129753513033766) (lf 10537246859)) (node (lf 26941189316623) (lf 8265105198911463276568) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 864791189114060854) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 936845489918836784) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108257235077) (lf 94568939356204) (lf 17181884534) (lf 117108257235077)) (node (lf 134702859460757) (lf 139648446742556) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106505241) (lf 139652339056726) (lf 48934106505241) (lf 48934106505241)) (node (lf 1720444884563509310) (lf 1071971070926241872) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269787) (lf 900825483422752832) (lf 1153052358302613552) (lf 1269787)) (node (lf 499765) (lf 9371900839435329765406) (lf 499765) (lf 499765)) (node (lf 141302345490641) (lf 1130494775464869902) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162411) (lf 7674728314962298044424) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 1153055654958497812) (lf 4765048839)) (node (lf 15637815433) (lf 7822194189957278826520) (lf 15637815433) (lf 15637815433)) (node (lf 1035945575395639430) (lf 9371846805035894243374) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 16509747227) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 864780749122306076) (lf 13288128568) (lf 11745222791)) (node (lf 105015105872015) (lf 6641602571436743295004) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309215443) (lf 117659958689846) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 138001863180344) (lf 16443662517) (lf 16443662517))) (node (node (lf 30238650327059) (lf 900815587817930787) (lf 1107975676206186532) (lf 30238650327059)) (node (lf 65424633159703) (lf 8264916051025648255006) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 792718755695558664) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 1099005862830047336) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873420) (lf 954873085252239432) (lf 8781541999571487998020) (lf 990895282651873420)) (node (lf 4228309039) (lf 98967589650476) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 792718756500865044) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 1044909887320686600) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 738667308461096972) (lf 1204357)) (node (lf 1351843) (lf 14362894422) (lf 8560226107782356140102) (lf 1351843)) (node (lf 1441187619047702584) (lf 900814488574951468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 1130494776001740822) (lf 7315693605) (lf 7315693605))) (node (node (lf 1122439) (lf 3441023) (lf 1153018271696814102) (lf 1122439)) (node (lf 24741897609229) (lf 9371756720948718764056) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 7896026217641687826484) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906668716) (lf 1130537657895387172) (lf 15906668716) (lf 15906668716))) (node (node (lf 114361021595784) (lf 878300893987373086) (lf 129755660517446) (lf 114361021595784)) (node (lf 1450157) (lf 7822230220953321111580) (lf 1450157) (lf 1450157)) (node (lf 1098999269653364884) (lf 8265096213702441074752) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 1071964473856475204) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782210711) (lf 98961147322420) (lf 1107982273275691056) (lf 118209782210711)) (node (lf 516147) (lf 9371756724247253647390) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 698136016963354636) (lf 6241820701) (lf 6241820701)) (node (lf 3293461) (lf 7674521149379438624776) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 747675607227482126) (lf 4630585349)) (node (lf 125906229502117) (lf 5829873772398985314328) (lf 8707908152260916215888) (lf 125906229502117)) (node (lf 1614019) (lf 9371900847131911159852) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1130537656955863062) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 810731500307120152) (lf 11006312484) (lf 9597722763)) (node (lf 130303739076749) (lf 9371846792941266337816) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747592) (lf 954862082686812212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449944145) (lf 1130533259983028262) (lf 7449944145) (lf 7449944145))) (node (node (lf 46731190509573) (lf 1144001175226966046) (lf 2097240) (lf 46731190509573)) (node (lf 64325255864371) (lf 9371810766343270563868) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 14362001484) (lf 135804116066455) (lf 135804116066455)) (node (lf 17181868264) (lf 1130534361642156102) (lf 17181868264) (lf 17181868264))) (node (node (lf 48929945329673) (lf 100066497495094) (lf 8781587024572645507120) (lf 48929945329673)) (node (lf 2056371) (lf 9371846796239801221150) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1062934733606715404) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 7305658325498614562824) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 107762072190996) (lf 13221798021)) (node (lf 100617059360903) (lf 7084261376612771282968) (lf 1153052362060709992) (lf 100617059360903)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 13288824902) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988677) (lf 963853888912908312) (lf 11811618864) (lf 11610988677)) (node (lf 34637770711055) (lf 6420178592157042720796) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114897932) (lf 8265006136212335362102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662515) (lf 1044931880975925296) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136348821) (lf 11543273516) (lf 1062939679261130788) (lf 117110136348821)) (node (lf 1098981675319574676) (lf 8265105201110486532124) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287234073) (lf 9371954912317672259668) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358953151) (lf 138004279394392) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1302683) (lf 12885450816) (lf 114355115524152) (lf 1302683)) (node (lf 12953559221) (lf 6715398563727063498796) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668560) (lf 891797947900542990) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359023) (lf 8781532959386884407304) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 114359276273686) (lf 13355786375)) (node (lf 127554490237064) (lf 6641611576436974796824) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259987013) (lf 1008901980485681198) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 2097403) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 85767007789084) (lf 15972810808) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 94568469331996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135158293) (lf 8265096208204882935862) (lf 64327135158293) (lf 64327135158293)) (node (lf 1103514964915290292) (lf 10402594872) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447049751) (lf 95662612267043) (lf 792724799788285990) (lf 47832447049751)) (node (lf 135801968320663) (lf 7084333437505344225310) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 1130511267736879112) (lf 1827019) (lf 1827019)) (node (lf 3318163) (lf 1130534364192292972) (lf 3318163) (lf 3318163))) (node (node (lf 10551816850382935736334) (lf 622627) (lf 8707800059272789360708) (lf 10551816850382935736334)) (node (lf 8523341871) (lf 9371756731943835041836) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 891797948303196180) (lf 1925351) (lf 1925351)) (node (lf 3522875) (lf 8707908112678497615880) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1153051256375050252) (lf 1204359)) (node (lf 1351717) (lf 17046986878) (lf 1062958370959065158) (lf 1351717)) (node (lf 141300197744817) (lf 9371846803936382615596) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 1130511268676403222) (lf 15906709733) (lf 15906709733))) (node (node (lf 1122437) (lf 98966985793588) (lf 140747555143702) (lf 1122437)) (node (lf 59926672416781) (lf 7822239225953552613400) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 864790089602433076) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438324271) (lf 137999849816102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013707411) (lf 864777994370547742) (lf 17181491270) (lf 12013707411)) (node (lf 3691421747) (lf 7084369465202851627036) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9371954901322555981888) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 1107993270875504708) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7896026205551489900690) (lf 954862082686738484) (lf 8560172052492199690288) (lf 7896026205551489900690)) (node (lf 11584834534455200006170) (lf 7896026205547059920926) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305045) (lf 10403020812) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 96766150443016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 1107963581578018830) (lf 2483200005)) (node (lf 56628540203047) (lf 6715317487938654404632) (lf 1153051260938453072) (lf 56628540203047)) (node (lf 1613893) (lf 6715425586424339398702) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 11007123492) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 864774695835664408) (lf 129753378816036) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 1008889885857775640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128656485138570) (lf 116560312827956) (lf 128656485138570) (lf 128656485138570)) (node (lf 7315726385) (lf 1107976778201088038) (lf 7315726385) (lf 7315726385))) (node (node (lf 99516071190675) (lf 810742494416699427) (lf 17181769832) (lf 99516071190675)) (node (lf 64325255864357) (lf 10469605404) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 1008922871206674508) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 208914994790492) (lf 1130538759688732742) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10330573028832560988180) (lf 13087719478) (lf 1098975073886994480) (lf 10330573028832560988180)) (node (lf 9224227824150015983770) (lf 1008893184392658974) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 1130537656284774412) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 7305703361494888349704) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 127553281785876) (lf 1543577607)) (node (lf 11208532105) (lf 7895918115857467949080) (lf 1153055660998295662) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 105564793733166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1269848) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 734173611149213724) (lf 11811881008) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 7379409283991684235292) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223437) (lf 8265042165009354391606) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1071953478740197424) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 1008900880973791267) (lf 1153029267752779812) (lf 7822230218758660702340)) (node (lf 1499191) (lf 6641602572536254922782) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 698139315229851656) (lf 761883) (lf 761883)) (node (lf 9445881521099197104318) (lf 134150821412952) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10478164980977407000588) (lf 1144019869408149568) (lf 129749620555832) (lf 10478164980977407000588)) (node (lf 12685058205) (lf 7822203208151649861676) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 1044920335231418382) (lf 827427) (lf 827427)) (node (lf 3424565) (lf 8560181037701221892104) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 135249997512726) (lf 11208417415)) (node (lf 3154485291) (lf 95667712540696) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 123156980039726) (lf 44535120453641) (lf 44535120453641)) (node (lf 893029) (lf 137999715598372) (lf 893029) (lf 893029))) (node (node (lf 11879440521) (lf 954852741669879836) (lf 108864805060676) (lf 11879440521)) (node (lf 1450033) (lf 9371720694350722990108) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 9371954895824997842998) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 138004682096696) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118207768879251) (lf 11678277678) (lf 882796792335859750) (lf 118207768879251)) (node (lf 1107986125593821334) (lf 7822203200455068467230) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 85221278679048) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 1108016360619688046) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572064459407374) (lf 116553870311491) (lf 1071964470836396100) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 100067101294636) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 137998642118676) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 1153052355618258952) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p38195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f523c9c8770f254f66009819ca7af08441239381011d4f5631d806b0491119e21c8466a7a7084408c81ab06c609240bc87c90f37217c3cd53d180fa11aa1aec7130e2a067a1acc35d07460d629e7c1d30b560fe43a7927903f54f362cf93cb8b6a174a9e4c1850b7a14f29e3c14b0b46145a9e2c5eb0e02214444088748347068c82a81b721e5068e0da81bb20b9067e0d1801f033d4f0e1f585ad268d4f069e0905d21e606ac83c53c1a78241540d9904ca78306e40d69072a77f04740ac46978b3e174a349c6970bde1a4a9dec88b0fab219c3ea53bb8c7219829dcc27f05bd4ede318823aa76b142c2c34209874e0e842dc820884b71014204825aa767295c529838514a94ea62018378a3bb04740ce51d9a3b2477435891daa5134a2416f47d3a7521f4a9d8c62925ad4ebe31d806f275b19849d5c85710fe203c22e4225841e00ec1508224a36f04740af51b582ae0d5a8d9d1b5236e1ac48d9536b873e4dac44153a9910e2252959c1d72566161a9cec14527394e9e10c93a58cb2096a2ecc7670bad135e1fe84d68baf17642b585d6a74722743fbc39f100e1fda9d0c373273f225c3f1c87d0fc54e762d1841c83df07540f7539b8eb20ff435353998b72174a275c4eb0db921ae440886aa72f1d54352539584360a1c016537980c64de29c9c36504914e4616386a8a71f0084303538d8c8e1176218845ca71710c4037845ea7131ef4437c85f10dd4e1e1d383b905754e1602a815aa707086432a8606a7031ab43c2537f811a1ee63dc937d91021e1a9bdc6ad10ad4de6218845d011a4dde407887f0f094dd6780833d1c154dce2809371911220a643e8828a6df012c22946d98c0e1cec36c8586a6db0e7c3fd936b91261fba442c3e908291dee442877b108e171a9b4c3c7082d4d9e1e48740888b10bc22253658862116a9b1c87f101d4d861078224a6bf0bcc354535d879e1d0236ac73b0da94d6e217860f091211123ddc78f0f754d663548285077d1b5636a8586a6af0cf4308803f044d4d56307848d0cc14d4e1c687c310fe1fa29a8c5bf081a1d7a948c40525214d1e9a385c6a69f074c1f8816903f54d3620087390e161d943ae532d87d24cb29a5c3d30d161d129a4c5c9268f10649a2c8491096200a103c1d7040d135e142830b05f1134e269855d09ad4d0e2c585510b854a062cc8681250110ae200875e82c707442e384fd03c105760ae801702c510a621583a108511dc602a844e8edf00443b8876ea68319c425f446f810211ba99fc7390e161d742ba86dca67b172499dc751267349dc422533786164afa3cfc87d0f3d11be21c85370cae11ba99ac40b0ec11e5e311844c8eef1844112450d8eee1e5a284c5090a1a161a989c00900024c4a999c6f50e654cc6191837aa65f01540af532d87921062995d31b0fd54ca643f88568ec31ce43b047ed90be1fb2993c437042e015c016532589ea1562991c49f262d4c8698f86609bcb37946f18586a63f4c6c42c531d8c62015c228480b9086202a98dc8810f714c6625193178c9a4c3a98ac11f077d1f06029835102bd1de63bc87c08183076c06053138c1e198496c8446906f217c41b5311887211a2987c43908d54c3632d82f4a60310e4980530b874a0be297cc5ad185d1eb697c87aca6131a6417c5307908a1722982c02503354c0e39c825b0caa19643b053018cb611aa97fc21904b54bf608e819aa5f70f840f652f99126211297bc155028a00b297ac141029e00b20f6c5a303d94bce0a3802ca5e310e423752ef90661722976c4390cb611ba975c2190cb6096a3c7c8770f1d4b8e0ea92e28f2b217c3ca52e991022022416c89310594b9e3d18846a5cb221c3e94833a4fe211a418c84b10651df63be88308fcb20cc42587e4a5c70f6c0f752e19016210c3df52df87b24ae296ec66909714b6e14292b4a5b320244408858a5af19b434752d5861e1082969c8650d914b463ef887d11114b3e32886a4a59b44e435a913aa5970a1417a52c98bf217fc35252c78bda17bc35252c58f022232961c0c30cee4ae2448c8850d061dec43186cc90cb224444988608eff1dfc43252a787a24a9a960d27711054afe1ec8420a57b0e0c1d982fca577086c10e83bea5730a14160529787ce4a5a95bd29f082d1f3e3fe87a3910e1e8a3b6d29f08290a0e3b687cf05054ad611483dd05754ace0928206a56310ec21e8586a55f139c29852ad82521b7c28b52ab8872194c040846aa5531a0c15352a78b3a1a0c3a252a586464a8e14283dd077d4a860e8859d03c14a7e93f87fca53b0f7c0a4841ca53707bc0f583df02bd4a6616f839d06e54a5e18f8372a52b16743a1529382a20732948c1d70306081a947c62d08a54a363db86ad90fe1f0a355c6ab0bee1ab2402c89d082a1e0e3c18804909f1db442785eaa5134a243a8528b8132061c0e5528991321f6643387d88faf224c3eb5287823a00b2942c1d704114a0e2748516a5031b243a2886324ff221c442527d8ff649ee44987aca4f3226c3d9c84b0f6549de4498890a4eb030c160527388420e8c1bd527187ae1082937c3df06a949b61ee82bca4d71064934c89111261fea3c0c7810f5107b60ea814b03d910760ea81ec883710741c8841aa4cf07442c883c703c149960e985ad07d607ea2e6c0ad0399172e2e6855b0b95498e1c483e70835) (ReplayFast.packedGroup 6 0xd9484353f589961112443c887216d4f5e93d81faa6b7019ca2c50b38c76091a814d38d27ea500a443d0bb110e01cc988942104de099c8144ab589964d6a443c88700e642f40538d2b156a06e42a6905127ae34b2443c0732622221a814d029217242cc85a929780d24a5a8b1d163271951063148450a877100c1bd5421a17a11ec85c53e1819e00b29efc89527b749fc95353d7823a47740d09353880a4c0e2dc9284a5531d9c214529b8b420f7c0f751678ec6175a8b0c5a103d5221e443916108fa459a94bd38d0c8e0b3c8b1c8170f9a091a3cac7950021224e3968428910f124c23d916288db193423641638b22058a440c06127ad1e26242878890ff075494d487d8c7651ca43cc06126a521de037943a90cf0864981485f87a64aa242ac48128a9214e02e94588f3b0d943ce484b80c250022efc06b0bbd212621b93e0908701bca10484188624f6a41fc06f28811dde107877683c307440f041f783a607da0fec1d303f9088e10782228443083c1104227841e089a0f1c1d103c507960e881e483bf07440ef4443885e110a41ec385252d07fe0e981fe83f7074c0fd41f983a607e2121c2110485117e218845e848f0844123424584220912403c48d27bd1f9e40387e68f6b201c3da47ab900e1eaa3f8c84b0fe1208e42588488ff3212c411478b8ff21e2a40ac8431029208643388208fbf21f43ef47dd910e1f723edc8870fb51fce44987f28fc3224c3f0477590be1dd241dc85f10f112ee43b84ba86432204190476b90fe1daa2f5c8550bd520e642985ea8ad321042b4481b907a15a23f9c8390ad11fc641f85688fbb20ec2b444bb903612ea1cfc7f3073d1f6e3f8839e86431f6c19047758fba0c82008c77500211dce3b980108ed71dac00854858bfe1a3aa1bc1d5286d5076034941ca90716849cc540380de500aa0ac48328294f4621c93d084b7086412d53b7842e4eda275c73b09d5089630b8224a71b01bc9c6534188764d023b8c4370ee14cde1fe933688571ce42154797886e1e5a093c1d9024d1b7639d86dc8523086c148475b8e721d6a3aec7390eb91d7e39c875e897f10ec25f41e983aa07a20f5c1d503d507c60ea81f08477085c11d444f886e113a22ac43708a919d639e867488db10e4236432f843a0cba279c43d09e508160eb82048417075c105420383ae080a94ac3d52529114621b8450889b10dc22654138cae504a9a8c73926a14bae04192eaa63b10dc98e503380d201bc81953ed87660eb41bd445b8c7210c49f6845aa90305ec016547f81d200b296cc48d25b10d2e30782498c760844a388248858b0d2c1df42bf857e0e94162547d89424c3a234c4390a3e11a2a3dc0b101cd4f7e02093dea8f301dc994c653261d1f0e31c87c326524eea952c62928511fd620192a48f531ea41cf884b0fe951de198815e8f9b1fe43e6480f8ada14e23e1c21108621f0c407824908be0d7c28f81a0a8eb16ec99a52d980824d5496c93dea67b16ac99e5473812651c69bd8660a8df183c31c93aca8db14044238827910e209a9efc42f0c1e4f7aa35c7cf0825516e218945aa5db020c97653b58242161a287c50f276951a62928d2aa8cf189c3464447885e111aa32c211049150ae108863b2855518e31c845ca8c318e49f853a580fe08641bb93a4a8bf00cc0db808ea8bb197c13d545b8a4a117a9f4c21127d1516631d9400a8af02e42c354558c1a4eea9cbc66d272d514e3378586a8a319b4346544f8e12023aa26d3810111504e21c80810a6e11b29e9c06b27a52146326846b887201dc235479d80c21914a09400d8c7a19ac383887510f622043fc88510f3a17ac0068178a8970fec1be535386ca4d4c049479190fe1e423f7c8930fde0e7aa24c6670c0d50061089400a8771494a1d54478ff21e72a22c61f25ad510e2ff86a8a87710c4323943b28830d8ca01543f88721934253846aa827024c367870728261f3228ec71b06fd146628c856d0a39509e0379426a87b0f6415d4453886e114aa1dd3f508bd50e622e881181ce1e4c40854378b4607aaa1ac5ef0d5150ce2be85770a7150c61d982f2a85f0e94179479990fe1e62a16c3670e0d177e2ef85db28570d8c1245429886e01442285427a7fa4fd4049542580c6502ea05808e85730ae434740938422024aa11c5fb0bfa00b2a10c43106de4f6ca0193f5a7ea2052a0fc4390c3e014424f8450a83b18fc22e541b8316072aa0cc6a5282f1c2c303541580c64ff2a09c7f910f5504644088510bd5503e434887390fe21ca002c00502f14e4e1088061012719149c9409181220004049540d885e00dc223540b8f161fe440b938ca81319b435454078c921aa29bec7a30f5d202614683be8e134df440441e783ce0582382c7090bc21c12a02c03727cd500e1088647049150061678246a7ff0b1c07b53fd8862190c291845ea7f710349fcc5bf040d4fde42e8660a7eb210c3e553f38c1619829f8c78b0ff2205c22e53ef8ca21c942ff86aea7db19849f5d36310ad4fa61688246a7cf10bc30c84f9088d4dbe33484b68a8310e4250936e8a7f14fc2ba8540a7cb020c98053e389d214f29f0c6d30c5a181a9efc4fb088d4a3e21b928ea7bb017c0bc8005011d4f561b793d4a7b7190c295845e8f134eec031885d011e0e06421878886ff0dfc1d58380a6af083c9ab53d58422)) (q (ReplayFast.packedGroup 6 0x58760c481caac37189411d56198b424a72b0bd2690e9d585618880fd05f1584e2788126abfb16cc1fc86ff2bf95846181827f0d0a032c15355d9abb22222b07c69d2c1558360c5837cac170fe42d98750ac1316dc2ea52d587fa4b52b03c14903d14b4e26f92d2ab4b04a4ad2560587fa57aab01c3d12ada1ba43d5888f2bcd58062cc8744aa4709fca91559f8606567aaffc3d708494e7e9cf8752abfb05dc3a9927903fd4c2606f9308abf71fbc3e882a2abf31c543ae55f787ae3e52afac59f2add57ce09481e8abe3092c17a55ef874a0e841d1824b05ea1d541bd55ed87b61092af5c31324e157a613f8303054d579e34585990e8d57962db87630ba9578e2cc934aabc31ba496855df847657763178732a5e7029c0e5810d039a047403c80eb25e5576e05381ccabb320a428255d784ae4ea2aeac6df2529574e1f6874eaba3139408b55cf879e1ba43a14531906214c2ae6c69d2501572e114832506a5571606b95c4ab9308a41a955c78d3a1d42ae2c0d10059570e18b822904e157061918356ab7f1fc444655bd882a56ee94f8744ab731fe426855b7a73e1d3a968c3cf25a21d0a3d8c7e30f6156d63168450ab5f0f84ad755b38b6e174aad8c4ed024d20ae3d5882aab5f1684aad55ad8132072aad5c3d50b3a19dc3a255a984520d52ad3c4e90a75569636f8356ab4703640f455a182a20d5aacfc69d25a5554e2f89552ab3b223441185c2ab371004accc765084d565e04092fca5a74b4c3a854a78ca2529aacac3fb0841564e2dc9290ab231a0c953958fa77a0a8a3ecc7d905b555f637f831f2af955a62049568ab1b0fe43a7958ba4f207f2ac4c65708cd561e09781e0a5a34b441a3558587660af2ac1c421075a0af2ac0c157083955fe3f8889aa40711042a39202aafb4e8c3a9557b87fa0be2abcc6ff0e9d55de3b39566aaeb0ce43f75573863e1fbaab8c339055155be2da85d4aadb0f2c2c980cb2ad704e40f2556981e24c0aab3c59f0ba9559618d8428aac70c6c954556181e20be2418c8311135557e32b846a8ff31fe4446555d897e161aaadc0d903dd5566314955785765556144868caaa717fc346555187f649c2aa7c1650df20df2aa6c24b05e5422e2d081ee9f6f02049884f9587f610927c8d08b1f2a01bc0368f909f2b422c7db806b1f29422e02f806100c6422a9bbc0610906191c047937708bd538e30e94e2aa9707048ee5459894e5162aa4d4f7067e4caaaa3c05d011155160da94e10f720242aa1c04329ee4b849f3528780f24a1aaa0c647048d54fe9bf94e2aa7b0e04048553b823e0cbaa60c07b298154e60908158873f184401a87870f0a4c6c3568777044e42cc1e5827f073d54de01a937f2a2954d6a6082f1032e03daa99c1bb01210e7e31d80612166519418f83ef05be1f641cf55318b6e1d72a97c07d2651513e01b81bb289e4f9aa45c4ff291554b601b8788aa5718ec33055298c764d520f3c04d03ce058495d93e0aa4f147c23355258162090c3b7c0e502de1dba16bc611006a18ec02e87870f0a4c6c3568777044e214c8599465063e0f2c16a82d72a471fbc3e882a6a88717e4a215521867a0882a84c6312a11547e30d8343011254763dc8226a8ef1874a3b551b8b7a4a1236bc6d7065d079e02681e6aa3320bc296551780a2113aa8ac61129c5544e318805708a954460189378852319cc148550f806e023aa86c0312a170174046550980ae114a9fbc38127ed541e24e9428aa0b06a404755038c4612a4a14528f80aa4a3aa80c61b29c553a631194e8a7d319049f454ff81064c8aa7ec641109553de19f94f6a9f7020498b54f98c3a1112a75c64d29d553be320803129dd53de30d8226a7eb18749fa54f586460df2995d32b071953ce3208246a9e3190403094ef85b253b60469381048d53ae25193d0a9d3127c22854e780ba50749bb808aa9cb1dac3c680cca9c700ec14d9360a9c3010419e8226a9bf01ac1b19464a75b01bc31d860f08ee4eb2a69c04308ee534c11354dda98a2162a6dc32308060df2a6cc56b0a79535e1ee92b8a9ab05fc09354d3a63621649dd54d18aea174a3bcc0430c3a533c19e880d0ef2089aa67c4fb088d533637a8518a9970f6421083ad058153269d1874ca98f18ec990d3570c224c82a62d31b044d530e03b943e86970d8c1a554778086111c11384f528ed517e030945ea2c7191c03782d122c5530617894bf8caa4bfaa3fc11d28fe4772a54c63927554d96a549364a8b701b4a2d442387f6108aa5ec5c70fba211a408c069283a0b4c40854bb86460d4aa5cc32b09d552de1468606a96b1bd43798454a967144422a54b18bee1a32a57c72b0bad52b6289815ea957101c1df54a9906e204aa53d2c90e4952963d19266a9470e940f7542b80d650aaa50c7f30f41527e32992f0a93b4d8c9c6549b881a52662df9284a92f183c330549586be0922a49c8572775524633688488f2702ac3c9548fa5d221649aa548d8c1a198255ac03d1569522e30c84468ee71dcc0735489809651a63118450a8430f6c20e488787fe080a3c9d4730f26221a814c363205141c619281268f2751cca1090ba8ee71e4c3b94887910e41c485c94692179521e2dc8204a51f1444947547380ee4c42a2cc07708d951562df820aa57b3a147438586a2b3100c95e5085a10a0dbc8ac508786c6) (q (ReplayFast.packedGroup 6 0x126424b8f449afb35f424884971e1135f66be84891ae9362636984711c8e3df46c484851bce197c6ca4d899b12391a7bec6d31c8e3df46c4c6b91b113df60ed81d9264e391c2488f5b8d723c5a79cc3b9075e076c0eb80f7261a4f42761cd691bcd1b4e3698e5e9c971ae47ad4e3b80ba376a6f3c6b91e6936761c0885d292d366635c8e469b2b4c0413a4d8d806235a631c9378902302c44084d5b8eba1a92369ce4703b2076c3698d8d1ab635d49938d692a2a1ae498d8d8910b2076c0ec93271ad218449dd86c31af236546be4d8d9ca2391c28d83b903b20e9c0ea81db264e0aec6c68da10c2200d46f3885910ba4c6c1c0822701220cc40d381b1036e36746cc8055277d379e0ed81d9264e368430886b927761b0c6dd8dad1b5e365624e93289b1b18a46f38d951b19379e0ed81d9264e18a435c92d71d2136563089515263e3d2a6c6d5152a6e1ae43df806300c20e043488d8d0cda3cd2369ce470da6146a6c6cd8d0ca6195c7bf4d9180c6117a369c6d31c9536362bd858103b64bc46c68ebf0a7a3dfc6e095352a1a379a6c6c46f1b1a4e5cb358e329b1b59ac71d4d5f83b20754029815a8da7183c0ec81d50da6198496c885910ba4ba498d83812a66356c6af803d29c6111c9f38d6909ea3634029835102c11b4e31986350c6e1b4c3c38d952a663642369d2e90da53656a998d888da718ec31c86370c6a18cc79c86d31b1236466c893971b291b4ea0286d31efa3e149cb8f888da7189c36994511efd1b4e31386d30e4e3e0c7618f418cda4e0a79cc4391af23cf47a094050e4e3ce2b37c217043209cab35c1b10121508e30786111d8e015c73e4f4b8c6e198276dc235057539ae0318dfd8376023a6dec1d903b6508a6dbc5f70d2925363dc80888a37391c733894d074e0ee41608e6b1db636dc05085810ae6012c02385150a360a7c7a584cf184659ac6fe8dbd265237dab35c4fb1cbd3d2e0258e509d6b02c40664dbd88ea305a6dbcedb1ac9146e6ad804b0092011c6db86bf1b6a146c3968dc28a3736646d08dab074e15cc1da85811b7a0d6c28d8eb49db7367c76d86bf1cc53c7e78f8f25092a3ca278fc47f09063d1276dc29f129a00bc1d383b9058207640ed8edb1e964c9c029822f2cd659bc2678eed1d4237d40da806101121e1435680930e523c7ab37c1d515ea2fb42b985812cde04e428a8c22acdf37d43348c17091e37f2b35c57303aa160428d868117da2bd46118e098dd204e47044f4b810e09c276dce6b1db63c4e0ed81d705e203da76dc08702193ad627f834317e13a3e2d6963e9cd71ad47354db79d1e59ac6db4e8f85360a7c7474d859b0a0b4c1678eb89b0b16142bd85730b0237341688de49adf076c0eb80f6929b0e9c1dc82c1129a3b6c6d38d6f1cfa0a840ec81db1e2613342678ecf1d8e10dc01682190bea114425584a904e935be6d38edb03b2076c10b9327005a3b1c21c84cf0c2a00f47658d8513ca1114055880d1ade1e2cb394d8588ee11e476b826d1add25f675082cf1ba925366c283a707720b044a681d903b63d2c14e829f1b42085c993802d12fa3ad44fe497d853e10e46d681db03b20a746d093271b56368c1dc83af2cde0bcc6cb82cf0d1625f2b37c06f0c8e04046ad803708f24ffe0ed81d701ee0b1ca764f67a70202327a5c3a707720b046f04f3187d6105a789c1d903b6253c4a9802c9d6b3ad426684c91b553ad66d784cf1e1137860ec81db12aa25664ac802c9b0b0e9c1dc82c103b2076c6db8d85005a085c747829b12a936161d383b90582253475a8db703b6075c21b84391e263cc401e864700de3614747829b0c3a4d846f087b69b0b3ad421c8f3100de191c21b8f13007a076c0eb8f4b1ece09b46c28479011a1e146f0c6ad2802091c9ff8de09e973ad421c8f3100de191c21b8f1308ee59bc7a5881508b93d2e3e5935b0d8637840808f4aacdf197c13c494d83b2076c10c802d086e10e4b378db71e263cc401e894d1d1e097c1308d851ece124403186390c1e4fdc046494d886e3c4c01e829b129a3d9c21b8f130c3a00f421c8f3104ce361423c9670929b10e479884371e2611dc3bb894d0f7e02ac1c08d852ce7018c046566facde0a743408952ace3018ca9f566f886e59bc14f8953099e3a0413086bf1e1d59be6d082610d7e36d2b36cdbb0d72369ab35c29d1b4159a606581e2accf092c13c566582a20722b31c43d087214eab30c6290c4e144ab2fc58f256e1d12b2ec5bd0e36065c29e47ff87ce0dc420b87e38fc61ffab2dc5a3017a02dc2c383a903dd59662c89586acaf063c0ca802cacab16ac0e885910fb9594e1a89632aca30a2c17c564f880a16f40cb8206ac9b12e4259864d25e1592e2028183040559262de81850409591e2de8185040d591620281930405590e97385c8ac8315f42bb853cac7f07f4155c7ad0b8d0a961558393054958e62ca86e90e8e4dc4b1c563d8cde12fab1dc311022958e627385490a0958de181869d239558a61e283012c5158d62ff86f6ac6718bc11d5631849a09c22b3c25104e113062b384c10a0558be20582fb8e2616ec3ae42f785f60eb417b562d829650dab03c3df2c0d58ae053827aa6971634ace934aac5309fc15356278186043ab12c24b06fd56feadf8744ac1b1c8cb06562382961452b10c4030622587e12593ed05e9) (ReplayFast.packedGroup 6 0x16c018808d0f0a4d8c12a862b0422008c0438165108202147b98655270625f4163870b0d5d25f67aa805b006202343c2879128f50956108851b00b6399c6bc8de7011a1e1c98d82551e5a3b2c4be87771d0909566bc8e670422379c6b4851b010e09d412a807f00b635e473382111bce02343c293630f0e4c6c0108ed71d1a36d46ef8e2d29c654fc40888411e1e186c7b58f7329223dba6f3d3871cb63d5479684911e0a4ec46f34f55890a120c7aa4edf9b9250747484e259cb63b2c76b8edf0c6a4de2108c51b010e020c10882749bc71274a204dd19dae12447634da78c824fa412382d91ba108461d7851b00fa0ee404182f300b6399c1088eeb1e92378c76f8ec71d36374476b8da7092253ba6f1ce251f0a378c35c8dde9f0b3b943c286ad1efa214ca7e8f6a9efb3ac435c8eb89e93127498e4eeb8cda194c3544e2588e24c747c28e199e1e123c7aa42118a3638641088f7d1e9212547aa421180fa0204041805b042236d47168ddf1d624c9ca26421180b6020c040807d0d8637647128daf1d523b9401880b1059e0842772d50d1b3d38661d7851b00fa0ee404182f30102399c74d8dd11dae369c70c8ecf0062125ca78950d1dbe1e1433686530d5a4f5477286a70eaa3baa708d2ef0e8936866d08e9a902718a421b8e89093208642c281d90af615cc2c081db00aa506401692bd00fe18e470881b10a4a516c4098837264a1152b35c65505ca5022b29c18b038d58e60ec81db0c02180c01655358ca21aa2a90c2c72a4154ce0db8788aa431ab4123544d80625434058821184221e12a1cc2cf035e0d8caa39381048550660ec81db0432020c016537f8c3a010c9bf9360842308443c886ad048e090c07285e302de1daaa03c5b303f94c3603d80f6a5c33b3c7a793e91d5140ce2ce83d50e893dfe93e84169cb73b5c2428eca9bc31ff42094d6f8faa200255ac36f18ad1e563ca813a93cb1c4c29c4877890621da369c1b10a4a4dda28dc6d30156146a405c0430c3a2794a71451b8da6027c0ec81db0a3617cc2fa802c8a37146c36983b903b20e9c0ed8ab5005a1804405826d1efd202e0ed81d9156a00b4300851b0d22076c0ec8ab5005a36f428d86d31016256472383b9074e0ebc15d825f1ade396c7508de105ea40cc78b4d6f87720ebc6b78eb107720ebc17a8f6b20670b444c04e5b88720ee41d78e5b05ea04046c2897508ee379a72dcdbd1bc30ee41d78d6f82020bcca044ab58a360ee41d382170c063dfa4acc629009612ac228480b8da6202c10c851b12b219b41dc81d9074e076c12f82bb013e00b42f9869093cb4b8422249599c8e27944ac8db50d7236ea4acce470da6202c4f2825f1ade2ad4369880b04320e9c1dc825f0576027c4ac4d6f9e9e1ae47a4495983b2076c4ac4ab585361aec74849e58da6099c4054979826658e2405c80b1ade202c72386d313ca0e9c1dc82bb206625e44be80ab2a5d25f62c2857b0ae616046d6829b257925e604f8de090170ee44f28e5b0da6391c28d83af05e64c344bc8d851f1239e499395150f7e202ca038ab512f9501e314804b01561142993cddf059e3ac273cce79059e37227c4c66d280d25e698683af07720bcc1d389e5057607547c4893b11ce032c4bc531f9cf24d6c7464f89a0661b4c0ec81db1f124c9a986d0330da636b404f8dbd01564c3a819c6d31c8e0ee40ec83af03b64c3498f82f32066368c6cb82cf12fe4c9e04f802ca0670ebc1dc931f05e64c341d389e50576396c3698e472832513499384cb2a4240cc14d80a1182d40ce73c90331b92191c05882cf287154860ec81db13f200b2a26c3af07720bcca0c81d903b6012c01680ab13cd50660ec81db08e64c9c0258dbd005a180c3548d8512fd4c9e7408dd51d420a6c1678bdca63f4c341d383b913ca0aec72d86d31c8e367c6b7931f264e506423e84731e1d506604f81d903b65064016532783b2076c025802d264e5066055894b053638fa993c47d08f63d5298fc51b0cda0e9c1dc89e5057635d26b7c3b9075e35ba986c3a70772279415d851b260317cc300869093cb396c0ed81d9042e1b4c024802d1f12367c0ed81d9042e012401693271ca2132c23980ab13c93e2621c8e56929b2534a904f8387720e9ca22826105753bb632393789c133bb40dd8f0a9b5702349c093e893270184a2693e88da71b4c4c98e629b43368c75c8ea5102237324c9c993021935be17a8d6e9abf00c401b8daa93270e9c1dc8d5f0576264c0ed83b9075e075c07b826105e935fe31f93789abf1a4c28d47bb8f7603324c9c51b0cda264c6ba8d5e9af300d40188da09aeb187c3474d5f8da6398a6adc0532ca5264e3698e630c92146c33683a707720aec6ba857b075e357c6ad85810c92076c0ec83a707720aec993851b0c56085c3368573076a1cb428986dd0c0e006c39683b9256a264a6afc6490a3619b41d383b9057618ac6ba81db03b24c9c10b8573076a16040eb87290a2635e4016899306ae357c35281cb0e261c540d2499383b207540b0866913de264c70488f29af3192410b801b283135d60ed81d9264e11c49948d891af235d423a8d7e9b13362423c848f1e51362678284831e151b4e28d83b903b20e9c0ed86d31b123e0c99382bb27613e0e23893291f063e1624c84911e153e0e6bc84771ae93dfe15d86949efb)))) (q (q (ReplayFast.packedGroup 6 0x39c12a80851b12204c78f4255810e095428d807d022210e416b94191cce02140738813076a3a842478eac876b021472380e708720b5ca0c82550a36020403e8e67075e0ee41798d5f102618fc1da805b0946123c78b8e091325128e71494391ded0ed66ea848f1bb50956733843905ae506404381d503b6037415b827081cf391c16b8e67010a0ee40ec81d5075e076c07388130c7e095421c9419094653ac1798eeb1b0a25c4016805b01020ed406e8293056e35f21dac3af07720bcc6c2896f12e60ed404687870f0a1ab43c885811b4e368c6e68e150ede0de462745818b0a15ec2b985811b763ae46f295251c65039e073825584aa395a073c80705ae021473384392832507c073884b1ca210e40ed81d9005a085c0ea80dd052635e2425c0611c85039e40380851cce507c21c82d72832391c1dc81d5075e076c02d807d05e6357c073884a9abf1934a04484b90961aec78492e1006e3d9a425c1d503b63a4478b8d9f26fd201e4038e4704aa146c02d8e67010a187c0438dad006202343c286ad022201ec75293e928a23cd2403c51b010e01f408842559c8e0b5c0428e6700c60954018863f100e36bc6d88da9037602443c2936327fa370432586bb1b764e5c6e1480784aa00d471f8e6705ae07540ed80e68c7f00d401b81d503b6204c6af80e71d01095612a863f05ae0214425826100c602340ea81db1b3e201a6bece511af34dfc71f485380464e3a31fc51b1cce021431f885300f201ec010861f0c92008c336860700c602343c293630d5a1aa435282c72a823854420870b1d7d214e324866d07720ebc7c1935e8edf02c43b7463f80c602343c293630d5a391c0428d7910a64de42ed863f1b7654fc1308ede9af3146c03d884a90a7115c6d08d852a81212e77693790c7e3ae2409c4a92881201e3c3878526364d8c22e85db0c7e4d8474842d79cce004c28d80d70d2509560428e670c3e5142108c61d2a89073e30e94e0810b021c7338085039e11c49528dd1042212142488d7d1e0a0954009804f1b29095621c8e6703aa076ca0c80dd1d4203f414982b70c763754740884b006a4a343bb4211839e02147338471254a38620e7ce63010e084421c81cf005e506413c41cf84aa08440428e67100e073c16b8d99039e399c21c94191e260144026804f1baa37d4740805d1e1602340db87872a3e4c6c6c68f1a85af0214108880708720b5ca0c80511eb63b1a16bc085042209544038e6705ae204c7a786b91d9d0b5e7638ea11af2018416b808c902718a4a8342d79d8e36146cb41cf9cce030c0e781d503b6004c02d808300fa037442982b71bc63a040468ea105ae3752403c211010a399c1dc81d5075e076c40388130026016c03e82f31dd6037414982b7011a4dfc73e8e791b2d214e76788531d51204e40382550422021473388131b3336ac75480611b3136ae1dc83af1dd603f41794d998c763662429cdd91ece214a6ccce6707720ebc77593ff05e5204e4038255042210e4042808710263a6c0308d99009e09d26ccc1d903aa076c01680dd042e0a4c9bf8e7c902735e46c2881300ba02346cbc7850d5a42cc7be4d7981be204e35c8812900f021410884392832013c02680831cce201c6f78de90d7238147898dc500ba4dfc6b4c2930d25201e10884392832021402782551ad21e1c974931b2916201c6bc8e671d123d7c6c6c7770c4e0a4c96b4d799c963b4a6b4c083011a024402e81b71c763c4c6cc88138b0a15ec2b985811bca03f47a742558d86391a108c085010e399c12a82111ad200bc01b80350066365c40984d903aa076c06e82b71d0212dc95248139cce07540ed8d7901ba0adc7408de90c5211542888e8910263a5498f937b10a935a63618d8d1ad2399c0ea81db1e4a03f406e8dd705260adc02e8e85011a1ee43bb4d8d9cce19b406b804f009a01446c68787011a018c7828df71d0a183caa28ef09b1b399c98d8d8d1bea3a0430882270d220d0c3138f1a9b1b4ba46b48df7100e3ca2108ce6703aa076c7658063042202343c38381263621746c680dd28464eea6c6ce6705260adc3bb8e7c842307540ed821084ab021412a8d8d1d85367e14980dc9af307540ed8d7901ba03f415b90ba9b1b399c01780350d7236326cbc58503aa15ec2b9858103b6039c95e4d8d83aa076c0738e909af307540ed80e71b9109560428e6703aa076c7128211805e00d473e80e7856e0372042c51b010a01ec07382111efa3a6a108c51b010a01ec0738e67042209546bc8d8d006259b26c6c63b0a36016c04687850d5a42cc6c682d126f23b2a6c6c63b26f23cd26bcc51b00b63b5c6da8eb11ed600c46d540e78422399c07382559bce3d546bc8f2c81cf0214733866d0a3601e403d821100b6039c12a8dad1d4a3884018808d0f0a1ab485993d5058e54d479e42558a36016c108808500f601e4733866d01ce36346cf40e79e5a36d47588e2d0062191c421808d1ee61e14a909534810b084428d805b1cce09540428f2d1d96375c6d680b11af254343c286ad0f224d6c75280e7058e0b4c79a8655281135e62388491263a3c12042c51b00b6021424286392a2218e42428d9727e23b924bec60f0889021628d805b1dae36d46ef80311eaa02343c286ad010a38b403f8eb11023191c42540859cce3b5c6ef8db50a363d544088f6b0cda) (q (ReplayFast.packedGroup 6 0x5612a40c3d52901597e19183789e130f54784565b911e1d1ab1cc20700f24a12b14c8832c4749dc6d8502ba18e40ac16c90e4ac1b0b448a456018f5e07eaa64c07303350d861b094c8abcf0ecc15d55cf82520d4aae3c4f30b0d56a62d883f91b6205dca4c434986920efaa64c3ef06ca0b54a6455a582520722acfc3232b231c541bd5525aa4a563603981a0ab0b0a1417992cb01be1a64ac29406846f08dc6af558787fa0c549385279a4f23a028ded1bd23721ac48dd54bf80ea52faac2d2792c15560638a8d7caaf313f43a1555b8b5e3a02aa7c0db05754abe2a492aeaa9b1c6c0cb837c9e27168c789554b8b664d3aaa2c599099a1d12a7cc32328ea1fd439d94f8aa830f9c1c484169e134a8494a81291e1154d69c486ea90cf16fc2068866aa4b0c9408e8352a53316fc9a88d7d040e4a1434c86f902ca037c94c552187921d0aa8fc7230ec1544634e94fd8d56452aa7cc3230fea100c39e8eb8a9df1bd40a88358a66b1a8c99a4d6f9ade58a2117c22f06a5538606181e2a9a73bdc44e54cf8312118c29f54b782ca0de2a59cdbd293349e40fd54919b7a553c0fd548b843a3d9aa37c3ed28dd4c26b059309280d522696289e6a90349fc3d1859d13ce1d14061867729ad51ee2c4929ca8ef1cf414483bea8eb0f7411b86f306a90da61b482daa8df220c447945f9b5a3bdaa2ac18129015136341827f054550e69d492a0a86b08dc3798358a84705ecad8541fa4fa07eaa0ec22904e5506627493c6a82f16743a25405a4fe1d129ffc1d9064a4a8a7afc59d07aa4ffc0f046658cca3d7a99fc0f5267d500610f8352a7ff4b1494a53f58faa1e9a9f8c5bf25214ede0a1815300594ea63e78418a72f49f420c5391815a05940e4538f87d20fac5c1538787ba0ecc1a482baa6ff0684103537ba74a072a433c86700f652629bcc5ed286925be32a821912de181c14483bf05860134b1c535f85121aa27adc3b3074a0ee47ad535d87660e941aa533f81e600b2993c13f00594ace10392b303414c965518cfb02d62e8298fc32323694bbe33487368dbb0c9c36e52e187ce10628dac24b06f542ce33487329f0b19a49994f838d06309a7bec3270dde4cfa7b9c5990b3a2d127b7c71328e93dae18482bc9ecf0c940164f5f8de61cca784c6df06b51c863908f089eb74aeca5b83be9eab0fac1f38ba09e8b0fa47a24f4f8f9e106a7a2c3e718b13cf619383be9e7305dc0fb4f35877e4aec14486069e5b3dfc9a74f29a4fa104a792c02503413c7e6be953526a13c6e11a82be9e2f16fc20687609e27055c0f84f0f8d46181a784c71d0c0d37162d18dc49e0b0f9c95b4ef78f06105a778d29502521b7c28c4eeda51a5192772c5b103f93b7e1f581fc9daf1f54b144ed382ca071a767c40905f937de1ef8df69d9705dc763c5b103f53b0e34096009d7f054428c4eb98c0e1c6412c837a9d631b84a0847198e1e1c643034ead87be1072754c22904f53a961fb959e9d430f54ac8485188ee214274dc06128713a560818f388abb0754b2d44c18aba1302748c3c92cbd37f60308dfc9cd7120c7354e8d8c3a534a744c47728dd370e37a8dc29d0b18b42264e8187ee571a213c3ff084d36262d48d889cfb18347a54e79880e58324bcc3cf12f1159e04c85669cc713a4b114e5f8b66563272dc3cd2b0d395e1ee95a89c971264a2f4e4380764fd2020c041299d38ee03394008eeb08543ba4321842a0c82141c213050512ee21984ba9bb30c246ec4e3387a237526dec5b31b7936c61f98db093cf0f544f34e2d808653e2714c06f2a8138962ca95ce9c43123ca024e198082522a70ac0732a9538261e995e69c0b0f84aad4df78b465602420c06d108137d61ff93029bdf1db49ae4de987b607b24b8c62b12e1201e31688069bcf10e4a0c4de5895a52226efc057276d376e1ff96469bb3102c351824f2595375e2c684df0b9137562cd96689ba3166ca3596689b9b16e42ea4dc98b36105c3e796689b8b10740f780b725ed370e19191b49b8316cc441888f24f649dc3c181fd2c160b4c9964dbd87f21d3a6ddc3d50b3a1e8c93f81e12b4a4a526dac59502620f540f04db384964ea26d8c5af2af136be2db84070eb936b62d9927b24ee07ec1b3874e9b5716ac2e34da981b2581a6d3c16924c9368e38a837c9b4316a42c885c68acb36cc6d8858686d349dc3a8874d0aca0da43f74d9f875a0e8418b82bc9b330f7c0f64795816200e43ca4d978b6205ac0fd44278632109a26bc5ad0b924cf4422869924f6135c06f81fc9b2b171c6c6d3390e9d36262a292ae9b0b100caa64d7d8b7e10343ae4d79830610141bc4d5f87ba357a6b2c3dd0452357eac295a893cf16740f1499380f64e9a388c711282d25ce206945492e3013c15b823a92df189c7a04851806e183c3c486390c1e4eec01b885910ae4ba49b184470a92364212dc25b040d212e03090b290274ba498d9476900f0154a59476f895a214231fc073023a07040d045858ca61a922c0c013261d0ed61b1824885af01e407b4085810a359473383b5012e11c416b851b1b7a041c952930f0b023ca479284871e0916062c08f0b08f63c222c0c47508e63d12251ce511cbe11d472b43b585ae025c05581d903b6279c4f5802c85af004c022851a84ab191c03786ad2722091a073c0430c3a4d82042ce6705ae) (ReplayFast.packedGroup 6 0x4c9abcac21904e15e4e3d18e32af23485491884851fcd5e3e314844c8e3b101c38e972080b3053402c578d82ee0aaa3d6c7ad03f50aae2d682ab03f552ae39c832329555e2e03583b4acbf01e403d965eaf130f7c0ea8f67a5763d9c1df578780ee0452bc2c2d3059e4342bc1c8230b914a7e94f841aaf0316b42e4568387925a0ca90577f8b5a0fac8f0c5c90f5a07f28bed19322fa0b448f0577d8ada049ab1fc5ad07d658fa792c01d1e494c2693b927b050a0c342019308aef7168c70256af814e198cb5756bf803e004c0b046ed8dda5afabbcce330f9e1e7a3e9d5e90fa63a02b1dc0a72c755dde1f683eb17a9375606586851ba95dd61fa8d96aee74bd40e657258d0a032c152541787aa1e8c93f89e7282e030cb9257719d024b04761576fa5821d12b1ac6272c6a1a32bb6c18704ae0dfa4bcc68312f15abe1298278a64b5abc9924e638b46398abb5c08f0f724d82bb4c5a303dd5d9e12593ed1b095d9603f92feaec70f6cacd554f8456553abb0c0db028e07a2bafc40d2b020bec0d047e387ce1f8abaec3db08495d6e11d805303991b6e36d832e8f630c7c1f887b0aad70f342cb956aaeb307440e98ae8aeaf07a4374812925a15d560be96de900b20146d8575387920e147129751a53e2212ba7c6f52b415d36b1492a6ae97220c95341f782d207da170c3d907fa0c2c170475387e61d4ab6ec4032dad0a5e1e58297067e0cccb6e434787860d1aba4c05305755d1e0c181c6ae8b31241c28c58ae870f243a257419f863f142408fbe8db3195c36c573f87e20fe467f4747879e1d1a03ac5ed0c5601d2a59c015004a057a6d9c40304960fe42d98db329660deab9ed27f0e825cee97287db06720a8ab9cc693228e3e0e3408f829e9f0e2c7a78e5aad5f5abc5635737845a0aeab67d0b725435b3c95047e3870a1f8ab9ac2bb0cda18ac3465733a1c6439435890e0ae63156c0f0572f8e264f8ab96c7150ec15cae1ec972886e70e1c1b957298eca3e52b93c3d9062a566ab92c677057d55ce1f79572ae471c8c9f156b587f25ad2b90c32b06f55c7e184824b080656121a2c31f06895c76184824b08064b2aa69c3ed29a54e7e1f9939f06e91ffe18f87feae37145428b86f108a15c66b7e8750ae2f10242fe86030d4a5aa2b8ac6bf227d5c4e2ce9700a4071bfc90147ff870a1ffa196c73b065a0efab88c5fd0c061a92b87d27b24ee4c22b86c6e90b2a04cc968474b8d321d2a3a9c5af0ea55c2e1ec9709862a56521b8d2a1252a04a41b856d3a52a1be4b695707879e3b0ab82d6cb258a3892b81c5bd27c55bf61ea96fcae030e2cb3c8e5aadff08ac051827aadfb225444e8ef7907a3bdab7dc71b0e690b6e1ce831d05b55be66a8869d18fd5bde2f686a6adeb0ffc21056f3862a5bc61ff92beaddf05b49d056ed87ce0fb467f56e7a4f649dca03960b01be5b9ab75c2990fdd5ba62d88d58adcf1a6417e551f880e547ab3dc64d0c0d4fd6202967a9bab57a49fa8dd4adcb092c8ac56e38cd209e2b70c7650eb90dc636f928283ef0fc43f0927b06e207dc11e80df05e506fe0df87a4907b0f5441e56df865236ca176c3bf01770bb405d557d87de1a742d7957c85b70dec11e82daa7430fcc37f93a11b615b763fb888f0e815b6e12b82f2adb30cac275c6ed09d55b5e93d927729220ecc98442e1850a4b0c44a87af26110b76170839905b95b563598744ada71b7c398483d8f4649fc950834125291f8e3f1883cada31bc43768f0e8fc71f8c20956cf86864a52b66c6f10e6d5b2e1e6859702720782b64c59d02725782b63c7fd2d8b0f9c20b52c387aa16743d1927f25854c261fc93089d970fc476552c393ce4b0c3a256c38c961c92b60c7a303c11ec60bb85b106e61ec40fd56bf8de2181ab2dc59d07aa596c4f34f0f8d423c3a0c9c19312e55af61e282a6ad77004c0ad56b98b660fe40fd4dad87f236b2a03c3f9280d1fe626987f92bc55ade0cf9072ad6b105c93e954aad67220c94a56b18c4a18841ac56af82da05a45e856ad8d32037c17b423982a608e41ac56ab80fe0bdaa69d4d30ea15aa610d821905e95a9e9de8740ab17582c1fc85b32b155a96315868e8ea71bfc3a956a386461bcc3778eb890131cf440456a1a4ee59b41f881d324f649dca03836b01be1fbc13e82f8ad3f064c0c6802c9e7b01fc179436b87e616cc6de836b03f50a4639d8f3c845f013411740bb81760a426b7cd6f0f3f0f1420c41bf8f3e06faaa6c4052a99055e37a85a302ad52462d983f924f649dca4855f9880e57e2b4ec3530c5e0d5ab4dc40506f55a661e982a7277a1d1ab4bc355077e087c13e82a282af055c94156958b321a043a3569382ca1be4a25407584e609ec03a92fead2316bc26c8ea4ad1f4fd4153567dacfa1d121b4c3f70fae0da2b46c3ed08315a2e3b29580ad13193c97f420b8b7a082ab43c4012d0b1d94aff5683a53e1062b40d29f252959fe2648e2c837b1e943cf81bcacfb156c3a8567b8b7a065c105544b8646512ab2dc7ab2cb559e63e784169ed70a147b556758b2e59d2b3bc597078e59d609881e0ab9f087cae755d7830e575ab39c5fb0c021a92212c3ff084959c632a86a6a9671be40b294b2acdb1a64b05566987aa4a8281bc6df06a9408681b836720411c36277870d0dde1b72a4cc3f90b665264b05558587f2))) (q (ReplayFast.packedGroup 6 0x1b0c7a994271e6625647934f53a28a25647a94ef59e063d2c30586c31de9435635f86c31e8d42a685490ad8d723cda854c6b90d7e3ddc7fa8f1912b21b0c7a84ef59dfa256477a4f479eb225647a350a59e5e3c4423c8d82a143191c71d928d01cd411e0248272a0870a749b05041803a12fa813c06928c5400626f86812fcd3fd6307847727753f961ed81e88c3313e430c86ea9fb3148c3218706837f04c40df967485bf0fa4182841907260b7a7e6c69d26793ed61f585ad26913e761e986832fcd3ad63fe880310df1e8c93f882310d7058c94a47bd881a5a123ccc4012dc117862dc83ff040d160614e976a88af0f7495194770d510016395800508ae099c86a44578b0211c4c10872b08ae3f3490298031fe9115e395858108ae607cc148fe488af1cac39498210b020014c0f91f908ae53ac7d88037091e609c929918b2a8e09843c39171263653da22bd21323023f648f8826129d6457c82080352a8e1ee4a7b40058e561604887872b0e5260842c080050f3211c4247847510d6504c22b8fe5245e09b4137861909f24594c168043067e53dc3db87bd0d5a21bc37585e11c760404821486b8e561ca4c108581000a1e642478eb510d609b47d84eb58e561ca4c108581000a1e6423a848f245e4904c0a900090d71cac39498210b0200143cc847509f23ad48b290a5067e21aa75ac72b0e5260842c080050f3213e430c848f1d6a010c19f94f710d61edc3de90a91f3a1ab443794eb04de1bac81390970bc238ea75ac72b08e2192c2358fb48f3308f4238920524a648d43cc981f1fea488c01b9803282653ac856982706c660acaa4826b22e11e66136826f22e2470c02194f70f6e1ab43cc94132446191c71d87e98202411a3ccd4f70f6e1ab4856883f06c601ac9119549048653ac1679830800b11c426c91f908ae09b4137826728b2504c28f8eb5000a48149299171238642b4021836300d653dc3db86ad27d2090c92882cf2a5e411a002c4872426457c8ea90a10fd20d8c03581b30f320014aa44eb5a302121c8c5486b83660d8c1c687e910d61ab42ef486b8fd61fa443586ad3035160623894691d6a11c432585809d6b379475a5831a08e06cc8134eb59d6a1cac89b8483223d3ad63958fb08f8f38ec75a878f0f8d486e02a84509fdb3fb490d922308fe48d290dc483092a486a7f6cff51fda11ec7f2445788ae486c8f88487244560be19e833f20dd60b68e191af08ea4692c15c48f006e462c8e18e9b215960a68f8848f2445609e823848f208147e68fc8fd91fea121c7f651f9b04e125424791f8b04f48142459234b03f607c7fa84792409607e23a84831fb1115e22b920508e648d222bc45708f6607a8b2d16522e16096018808cb04700d404658218e5643f29c5c6472715607e8fc84752435607619f829d044547568ea921322be42848c081b306c60cfc1c6581b8dd61784a6f5819a2d2477c925804329ed4e269c48226b02f0cfc900581580ee4c628b9d15f22e613e48b85813881a081ac08d5690d51603e93f9032b01b4ea4933580b8a8a3682b0bc3ed0b5e585cb4657c3af86574ac04c59f0a25601e7de84751f7d60160948518a67316b42e493391b795da61898428ad770f6cbb4525d8afa15bc289520fa41e49726c6c5ab1b19007e00f96ba9f9b3f340dd848f23a93f367ec8fcd08ea06cc7f294131f39600e23c81af2446504c856520fa49a13e490745c5a5ce17128b2d16508ea457a6f7c3c3060e1a0c6f7580182d20fc415556618b3e4a0aa29d6610d1a1cf4a2957ffacd24df40fd57fd9cb64df46cb56ef863e5bbabfdc3070f3d568619195a0aff30f2418386832b761e7abfbc30708295fd69a285caafe70e1420a53a384fe4e8c74055d99c4a1ba4aec57f187f207fabf7c3f71b295fb643a87069d2b54bc74a4e6b806a39aa79cc3f11e71508e0a094229ee7163c7b94dc387be370abf5c59f1b99109e1ec8426acb30f34b2c57e98772021433b83a705811f0e03787c289af0fe426b55bf879256faa3fc07928fd37461e88dd0afcf163c70857e587e63132be9c3c72fa50cb60ec832c846f188411b57e38e3614e26e0c3e91b814cee2d5933b0b8d5f861f683e907ce316a7e8cfd109123fbabefd28f06a55f761e881e2afb7578c57957d9a74a1ccabebd32d1709016611a8058a80b0f24a0257d5803a004c06e57d3acf2078a192c13f06495f462d585ad0b522f4abe7d2c52bc55f361f58d96af971e8c4f380c307ba0b041d98dbaa4eb36ec4f383b324e94da61f593688f5b1eb42e457c98cb6181a147c28f0ce95f1e2d59348af8b15f42b78516af875e0c44d4d8d9b1a1722be0c3ab07420d52bdfc1490399402e267900aaf63085cbd857bd87da4cf2bddc1bb2a913c4e1ef8f12af7312448f94dc987a23722bdbc19b0a755ed606197b3878e078abd8c21b05795a361e4968caf5f018c74457ad8cee0212192c4f106495eae98e844d0ee218b41ac55b787e656dc1ba57a996aa154c52657a78aa6321abd2d7a51556153468a57a58aa6151455657a387da5a0abd0c5910b1a162c5a04d958b563652bcfc3df29160d5c1aa8217276d5e761e48f30af374e9429c425b8cb24e9412d5795842e5e52a6ac5f50c061a52192c32529a936de2f68db6af330fac20c57979e2e1034a0982069e6b0f7479a5327809a) (q (ReplayFast.packedGroup 6 0xedc1d8837900920e3c7a980af1f2219742a08d831ada0d2c6bb45418cba192c2a0465d8e761ce47178e391c46387c86a87250a3e117c9f58ff48c970d8c0d7864b107e50ac797464b8e761ce43e487cb0f360e049ee808f0a3e00dc3928f208a833acc70b8ea71d4606bc307952c871f0124035826b0c660e3c7598d6d1c2e3a9c242864b0a821e12325c1af090a02422a0d36328b63aba1c7c04900d609ac1c786511eea364c71c8f3f090a50ac0d7845daa7a1f2a1c7c63300923e44035826b076e0ec41bc865d071e0d8c6b18e2f1c461214a54845c871f15e42bf853b0c66519435688570f921fb42f6826b00921cf4357845d071e0b1c184868f0a82192c6c18d8b0d62361a2a0c633009215046c193f31b0d15062f68633035e22042a0838c8d5f18cc0248f2f0d5e52347a187271e751abe6bd84991e550e3e31994650d5a215c3e583810f921fb43cd826b05fe01241c7845c8c9701240d78485071a42941988dde8a830cc4017823a88bb358c7178485291a38f43938e36871f0e3c2389028871f1ce42a0845d1b163db40d7848527ba0e3cb0b8ce088bb1ce434e8cfd08ba33822a0cc4f18ae117629282459eae12146c0406b809209e43318217076e0ec41bc804904f21894035873d0e763d4c122860688873a7c70e8ef310863c0a122c439015e19a42bc857f0872150c1db83b106f21ce44da89f113ea1bfc7818ec106c638e2057c0af1b023cac23c8f0c815f02bc6bb84831e0d02be23a848f1af501ae39e873b0af21ce432587252cc6181a024c25f04d201ac23880af00920914aaf83b707620de439d85790e7215fc29d87250ca2110c8568ecc8887120422e4245809202bc035826904be09b422190d508e203941228f2b2a123bcc7538e231e7e149c9e98df90a221cca221c04900d611c42bc857f0a7a51ca024c04900d611c42219413087202bc134826d0e7a1cec10b87330c5e181c3298541091a11722a0d0a91d91012622180af04d23d4c329804908bb3b5435c8f5c80930eec13484431ea6194c0358471009218c42a09413015e09b41d484930d5e2564a1482c108b91abe76886b91ea11176999823a888709a403580af01ca3964122c48108fa3b5435f8f4681cb039423b84811e190396795848d1e0d02be1368e6480d709b405780e500d63cba072c0af04da457c356825f1d6609a476c93630e7201bc714940327164fa4163835f01ca147c9f78f6c80d709b412f8269015e3b6421c915f0d5a3bec759806b1c5e1cf42c183bd0af215c410b84431eda1904168824508ba0d9436c8f7488bb3db476c862b0d6a3da2221c46f230101ae39e873900d6537c1b193e90c66090c77a8f6c815f457c356826904be1cf41d88739076e3a746f1885925d202bc1bc845d0c764d6c357873b0af21ce42bf8e1d1b8e38ac03888371c72110c711853b00de1c949f486511c69110e39e8583077a15e42b882170872195c36c8f530c5618bc70f8e311c6e110c71384a527a120de71585790afe1be41b294270a7a091471182d1293e38d2357c06b29be4f5412393e91dfe3c0c16386ae88bb097c72240af84be09a48af8e9d1bc6216497480af0c6618ec8f890d4815f097c134915f1d3a1ab439d87391dc602bca32835f01ca11743c8c6570a6e1c9222ed3630d5a4fa4a32835f048e0b1c39d873908ba1c94328938d1e6d117639e87390a3e117c8ea40e59c9a457c35680931ce502be771825f22be4d8c057845d1d4d02be12f8e9f1dc609a48af8e9d1bc6216c41b885925d21e4402483b1076e085c8b2837b23e217b40578ded01ca3a8c250854109ea3edc28f8eaf03721562072d2d91d5d02be3298ebb087201cc31f81c125fa595c0f980af01d2373c16980e4a3e3097c21c80490e7a1cec2b8857f042e3d4c3038ea30c5e08c475e8e191bda070408e94aca2cb10e439e8583077a15e42b882170cae504c36c8f531d5e1294315862f1d463aac75b84431d793b8e771846f22c947563578f36a2cb097c72c806f1c893b8e12f8ee322ca39128c0c43904da1cf439d82170ca6577430351659c9a0d947394ee38156097c1db83b106f6336a74ec6ad07620edc74e8ec50c7650ac70d916510b24ba48c0837b1dce0d9404994031d9a3b547718ec90942336a771c00100924b6498993e71be213d47718351038246da8c0c6ad1d8a459442c92e92856386c9b1873d0b060ef42bc8571042e3b549c68ecd0872195ca0986d91ea61294315862f1d923b4476e84431dc5459610b9164a2bf09a412f826d042e215c8af8ed91d3a3b148b2d1651dce3b5431d948d1dc61cf4a948ec927e6212476e865112b23b8435b8ed0a2cb18ec33093f30c1e3b747648f5312b23b5476894270d6e3b343298ee0a2bf09b412f88571bc63992357c6510d5d3d4e39e873b042e10dc31886068887184c27c84c908853bd616386ae9bc7012439e873b042e3bd421c8f530c62181c32986bf0d721b0c7bb8de31ea13d4e21c873d0e76085c7a986070c66194ca4b90a98d723c627a9c62b0c5e3d4c31d86bf1d6d3d4e35f948d1ef13bd68548ef522be3d4c8b28f072a523caa8b2cff50e7a1ce435286511e42509c786515f9de63fd477750d58c7218ec7534f539d4e3fd47514ef58e7a1cec10b84370c62181c3288ef50d7e3adc4ac86c31d553bd686a8ef50d7e) (ReplayFast.packedGroup 6 0x121431c8063108102be6ad873280d702bc0358e64815f198c10b8625055e09ac1a58e4d00921cf439d8f530c0e0de47838037015e110c3958f4288873a9c79f93930f960e046fe8f2a86f315e41d88739076e15fc1bc847908d20dec221866913ea26d437f853913e1110e7608ee707760ec4334844305ea3e04168897488d30de423c85710afe1cac39486690a2627bc7b284f91f150de61bc8f210e563c8a1bccea327261f2c40a94151e190d2e0358049042e360c13586250cc63d4c6bb82af0e7a1cec3038d711ada1cf439c846906960de2234c43f015d0abe39e873b087259ea035ce4d00d6012432f8279055e11a46b68d770c1e4eb46bd85410002019c6ae846f1b260d9432e952b08e2192ca978d8a8cbb01246c9860f0c761cec42c885725d221cc32e851f0e0e3604367848d25b2363c2238d610c5e20da32ec08100921fb4978454180924eb46bd863b0e761ce42a088570d5a024ca328d9306be1e422a0c0492a523602234c2af08d2018c7448e5288d30abc024865f04f23934035821708d23a8c030865d27261ab442b854109323c322a0c63b27e6150478a465d9e0e1cec39c8f210cba14dc32b94130c121c94238949488d33934035860f09221abc41f846925d22164330952b21aa11bc76044699c9a1abc248860f08d20e0442e952b0f1111a672686af092211a436c8ebd1c3237b236cc06110b60ed2234c60f006e1244a0684f500d63934357883f042e014c08e878900c211a41da81a702be08c472c873d0b060ef42bc857108721b647b1483f8922183c31b866110b2215c97486ad27261e2675e8e211d5d1abe248860f0e7618bc35786370cc2216442b885d25d21ab41c0940d272613d437b83511bda06d404846af8c5e1244307873d0b061cec1de85790ae2085c3c484390c0e1b64319866110b221749748381281a1abc41bc4f506a21bda3c4c4910c1e00dc753952b10ba0e042348f2a8d5f3b047068061036a0ed232ec73d0b060ef42bc85711e423c1c21c86d8855f3934024865f04f21974357884300d620dc08e883f055e1e24305860d0a823de23c4c031090a54ac3c4885d034e06ec1c087c32a1a01e46ee4843906e1444a8942af8092197c13c88431ea6182c3068dbf1ef20abc6db48439c9a012432f82790cba1abc41b883f090a4eba41fc4851d5e06ec41f80311b4a0abc6ad8ebd10aa54f442e483f9d5e06ec4218789056218346ad8ebc906f20dc6f680330a82210a41bc85b090a018c7a98837281612140198dff1bf6509c70686510d6e381a41bc85b107e042441b485b837606d46ff48439d5e3adc0dd860b0f1121069d5948c907f1214a124837806200cc6cd46af8cba012432f82791c9a35b40248f531b021204a138d930ca21aba32ecf530092197c13c865d1af61fb632986af8c96362a32ec0490cbe09e47268f53087e15043578ea71e66018430586b11e6e194432e8f3e8d5f3d4c31884370e7a160c1de85790ae2085c36c86530d5e3e0435891448d5f3d4c329843f0d5e3ddc75d860b00c2197643e84990cb91abe318843f0d621adc3f68f4d2726541c3e58db9070200c47ac8469893237f2221c7392ce50d2e1dd83b10d320b4417a866912e901ae024806b04d60d2c6b98e9f1df63874030863b08863c0c23486af1dde525c42e8381076a06c477c46af809235cc1358efb08d2018439e8583077a15e42b88217086e18c436c8ef3295215e410b84370ae21cf42c183bd0c621b6477980491ae609ac77d84690c7620dc78086af05624fcc77e483790aa3be2357c579042e10dc2b8873d0b060ef431886d91de6356c6f980330da63be2234c491090a3bbc77986571ea5110e024834b1ae63a7c0308e1d00d609ac77d93d50f961ab41c08857088611a424c8ef888d339f47808d5b1be600cca82444380d609ac1a58efb009235cc1588efd088612142348ef288871be422184698b0a1ac477f438f899e11121a5c06b04d601241a5838f0d5e3acc71780610c8a4e4c0d787cb070220dc7888037011e11c48528879066211a418b963304763dc42f695270f3911a600980531c0211a49e9483784d63acc0d783171bbe0cc443c46af80d61abc35885411cd11fb67558ea31e923a9a357c34b00d60e3c31b85410d5e3adc70b8ebb0c1620dc330885726c621043f64837890a1fb62c28ea68d5f150431b806101261ab442b86af1c6a38c49f984850b0a388a2a0c73d0a811abe03080930f960e040d78091035e018404987cb07020ed424c84850cb9161639e87390b0919767958f0d1eba194c7a9438f84d601246c18d6d1ac60e3c3258d8b0ca635ec42184811b01192e39e86b11b0e150615896a4871f4f54356885700921cf439d8739042e3d4c6bb8ff51af610e4303862b1b0e1ac41bcc6a51b150d2e035826b00920d2c1bc8d831ada358c6c9863b2856195c3568f5310ae35dc9aa8d8086f310e439e8583077a15e42b8821706f23acc70b8ec100be06bc32b86d91ea618bc7518ebd076a3abc1c7878686f30de432b8f751c7250ac0d787cb0702024424c8f62876b1244a87437980c210e439e873b042e3d4c30386090c5e0de42a0863b00c20ed43308e1f1c6e38ac1c788588a830de47178f111ee206bc01b808f0f0e3d5c1c7d2e91c410de61bc8f11091e3d5a1bcc49909223c321a5c06b04d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6c21b87031ae2040481a4d71853a039a3e4c6010bf64fa412382c70f92024c354917c8f9318042fd86a9249d1c0e8fe9169228a477c92580430c87362c04944b1936a1a444798a1704da099c396872b041e191c21b8e3b0f8a4c6c258981923f912c64da869111e6285c13682670e5a1cac10786471c761f1498d84370d6a12c430b829d044610b4c0b91d0896326d434888f3142e09b413385fb0e5a1cac10786471c761f2441d860122aa45b48b7836522d61b3c38187490d4910b614e90a0841f10b421b917f22a246148c39189041e187402190430d9e190c25887b6989f1024b234a2b8ad6107250bd12d086e285c4da4691936a23cc21b8691220642f423b826d22591a46479810b21be26d421b8691142f11dc881469191e618042f9869102020a4c4da8437225a440c8168267214243324dac439222525c68ce8479234d23f62dd84fe91e710dc47988fd08ea120c7d148fd88723e9447984370872123c87f48f3887210dc881911308f23e9a3d6c5ad07e21eb241fc439087a5f8a258c679109d128e39385388877006c47e42b988124a12159c01b0566168447e42b38876006c2eb84a3107e23cc4da89710c0217ec2f98439086e174c9cc84b10d4a16d439582b3057245245118a170d661aec34e914521d2585c4c0868f06162762159c6010bf61a9421c84370966444c88c86010be610e447e8a170d661aec42d911721b6385434782b308390ae621c8437096618042f988fd142e148c295913120f21acc70a912f03d60ae420e4971887210dc89091110ba612c42da872b2252148c50b48f3894627aa21dc9fd0036128c41f86010be61a3434091471cd210ea41fc1d511e6138c2bd85730ba5128e21c843712e228ac251883e945710e472c84770c32399241fca2b087610e430c883e887710ec21e85cf0ba2161a515c9710872447c23a913692e325c421c8437189d006e5158437087243fc00d8619220a12048814a2b80361864515847508ee44b2515c01b0872186488a848d2225186621c8a2b1ae2447c39680052236447488990ef0d9e123c7d2826d21720cfc30c4d71945611d46b891369b174a34a7b4d71945611d423c80050e5a3e9c899913521e6190c1368267217a4334021806f06ca3bb4a7b4a2b887210dc88790ff0e5a0014885910d220643b4367864309063e8c13390c900de0d945159464989f43fc23d910294571f2441d8fd893eb27d4b3449e586460f74ae448d5af9e38ca27ec213042a1f6a27dc305265913de2ce95b92065006e27e8a1d1ae227ac2719121145627940ee802b003627ac21c843709c612cc054815b09ee35c401184fb11aa174c9cc905b0b6a06b40ce9076945727940ee802b003627ac21c843709c612cc054815b09ee35c451584fb11aa416c0dc90f0945744842e89136941f0c4caa84a01864636ea4f7c31704520afa4f2c4fd13de287227fc439087a279227ec4fd09ee13fc42387a324fe279c267903289ff35c42ce85c90b4e369227ecd710b3a13fc2e485a709f913fe27b8437108e13fc6278a0089fb10e421e85c90b5216ac50489e5141d13de6b889710b3a10dc27b84fd189e211c6dc8a1c89fb13f46b889711b1628aa6dccda50b9136de21c84370cd202b425a44fd89ea13dc6b889710b3a077421b85a51b6e36942e488470f4649fcb34929509fa3c3478592b089ef35c42ce81d10b4e36dc2e48845108e1e8c93f966913ce4a548198db909ee1fcc26389fc9b7310dc2d38d710b3a36dc2e48847189e362e6c58a009b6f35c44b88a1c9b4b10e421e85a90b56285c4f28a229b170f542ce90011d861a042b195b892e3362c4b884370b9e17447298e512561366e3c081292cd1362e21b91009ae335c44f54d838f4a20a42814d7787da105a6b8c4d91acf10dc21c86690961358e26691069ac30f543d1927f2a8a279a6aec4df13f9313e3d1927f1de259a24fad2c5206513fe3d1927f2cd213fc94a49ef886e10f42cf89ef0a2a27c636f81291ebd27be21b843d301126d639c85b7256125d6a44903289f713e427d8f5e92e310dc88745818c2e1602440d1c10a56424230cc61b00864e2430c487d80ba125c046405f80be00d40d7808e90db0f4c341858f0e89202e265880a871f18541c7483f907e44b4890847d2225216e42d90750a4e447242dc5250a4641fa425c84b20ae13e4832484b89fa13ec885484389be3482420c617208520fe41f91230902444241fc49308f6445241bc66d2dee1a323f6c043088d1e4632c87328f1f516c70e478987aa4adc81946d98ba61da2357cecd1dce148c76a465d8d623cda325c2d1109518be03094ec8c4b523c9f3438f807a0e3a2a0c063006606d404744698e7a1ce4172967086971a74697406b9e563d5c23e8f46801721a4436884f0f1e002c06640498092085c035834b0c56196c12e826108d23b6476e873d0e721ac43528ee088d3085c035834b0c56196c39e873908d21afc35c86a51eed01260248e5886971cf439d84392f9101260248d67069611a603582611cc90d2e035825d0e7a1cec31c8485069610dc318938308d21cf49f985410d721a347bb45418e7a1a3476e4469890a18e403193aa8697018c744834a88870d444b8434b86963c74317806b04ba3b2439d87390d7e3c5435c8f192ce63d021bcc73b0e7219641bb87248697) (ReplayFast.packedGroup 6 0x39842418e5886fb3994333873b0c9a1cf4429415f9cca057c39d873d00365e546e9415f9cca39dc02483a9076e057c396835482bf39dc732837d1bca01cc396815f0afe15c42898e531cda398427c8caf08ea4c5c72c437d9cee1cb40af83b1075210842bc85710e720edc2bf872b06fa14f46f28513192e1abc6548c8f193a329465186ff0a8e3d8a357d4590d5e2f9a64bc57f0af214f41db83b106fa3b1470d8ed5192e3b9a5f3c04907760ea41838e1d057a2fca357c57f0e5a15c4289804907760ea439c86af1c3a0af41838be717d62fdc5f8920317d9387639e861f0d192ad61c496b482bf0cc43968dd5008e15c42bf872b156a070408e815f1bca144a55ac72d07620ea421085790ae21ce43b485d304ce012455a8e431c812ad62bf85790a7a0edc1d8837d1c3a040455a4e43867e39b264bc3670a4e325a6eac0491baa39fc74b83411bd537569ba833f068637ca5dad7051769374e33194489b17012474c833d1c192ad61dd83b105e63c0c6e98ef91d8a3a7c29382cf15691c26721870930491b66085831b0db135de03098228c6f18dc96c4d67a6da1052317c2d1006218ba6aec5f50d19288e0248e40943b353c34e8c7c86970d2c63548c98a46116a42ad3eb10a9214e429930e845f0e2c46441db8036100c14283230fea4ffc0ed97e9045e00b4b2f96da93fb0ecc1d2835293b3006c06a93e09303033c0ac4905af4a2412315c01b0c563d02495c01727b1210e2708842924b006c38e8f0e920b345c68d8549155d083e61b855314e9006e107801a8a5714ac88948e986421fba2a1c2850a85238e078964a914f5294423483f81e2102434ac285061a0be22f9c3c30be5180693d927724ca362cae945f38716105a2a1c4092ac113fe38d962488770f249e142b3ac7e4f0c169933a805716f415c401b803627f2011c5b70eb5006e1598925087615ac41f84ff108a49ec00d843b0ad623a441f802b004624ac2e086010be61a3434a88a701b20c34a6b401b8a86238cbe6801b12092496492856b087700ac2e0843b1c0a1a5630085f30d2a008c3b48dd4924b0ae4474c02b1ace13fc422927714463a044c044ff8056359c2c78d5d0b9110de1e38d7685672764011c43706320acc50e89251df613fc49580231de23bfc77688e89dff10dc18c86010be6036434694ca92130c6448b48e991c624244749279280d3bee1ff84371deb0c6495f45fb8b563a02258c3f71f99008e21b83d925aa10dc2fd802309613bc61fe830b25953bbe869914905b240c2776c0df124a23a4bc2902a9dc7036415d470382d21eb221cc30f122d10de159870309ca10e421b8669015612d2770c3f91b2d3b761fb93a29db35c3c9834d678b56288a4f5c3db2b291c0e1598a1d1ace27ac381930122493b464238ec9a4fe21b23bdc77b0e89271e1dd89c69d7f165427381332bb127f61598a1c93d727f426d89ea9d773ca4be64eb787ae108a759cdb92cb13aae11d827a857303c415c4e9daede582a73ec0c3022539a626584c9202138661f597fa9bab1c0c8a349d3a202402c89249c780920af24c6c3d1053e078a49cc3d11ba9242600d8908925716ac2d68938924b18042fd84ff0d49245e1ed842089ff0acc0158a1c887b02a4272402b89fe10f420685bf041e18042fd802b0046245c3548f170e2a4dfa48bc43d11fb03c4a4d48cf87923b0a27fc43d0b7e13fa464d7cd24fa3cc2453c8a7122e0f3c492443d887a38bc10788fd1256229e45383c9079e2632453ce19200223244e945438036229a21ec20f1c5e00ac011843d0056008c6d188fd033910f60cd843d119d06fe1e381be887b10e421e85bb0e26150a4dfd27d265926be2c79800919f386449588cf137e49f44d749bf93b2371c4df49afa69e271c1f589ae938f4d3c6cb89c69c8b16441e38fb49c7b163c1e48fb4924b400449248e38036238a3f4c7e926a117162e296ca9c730f2471ac5a9200138ae2008e2a9c5f1d94ab248e9803623a2715c7652bd92826baf981291930fac2c78a09119238a62a6816b0555389e9a284169c475e4c4234e1f881a0bea70cc5ad1255385e1fa97fc9c0f1bd475f482bad9620ac28242ed865e0bb2700c169209937ee13f83031d4120fe21c802b004610f441f97b69bdb0f5cae04de3881a591a269cec30d02222c41084d29b470c8c2038da29bbb11e47d4476d879e1db47124dcf8f9e07826e3c3c92a8136e697385ca9b6f0fdc99d4da5a26643cc19f90bc9b17059437c853e841f083c6db89ea9ae3211c50bd27f1c4926d6203959e92a71da439848f382ca4992440c5ab2ba51fa63958f168f930c2c96f47038d021a0c4a9469190b641e2321c881234d18661ff951a89635c2c97f420f841e190c24084b1086e18648824643886e12c421c90fe8963083c23a848d0872186488a442d8b421752107c437220626d410784732241083e10788f3142e09b48b889b50c8612c410788f30d2210dc902924d085a1fa2321c20f11e6285c133918a896323cc50b826f21bd083e4798a1704ce09b413789b5086e1cb4395820f233a464c8a99177237e4704021806f0c85083e50b872b0e5a23cc133826d04de1a444da8437041e191c03787030f921f1498d84b122ba47449008617303912c64798a1704de099c39589b50d2209b4396820f0c8e12c403787c90f8a)) (q (ReplayFast.packedGroup 6 0x38362a685c69c1703a400d4df187b616848458df10839380e94296390e2137fe2d48cb09bf313c40c7853c9be715346d04df18bc235ec6fa4deb879256ec20c4dd587923842315c28505e64ae431582ba9b9f0f1c6e784369ba704a46e5c7a32cd1371693d92649b7f0fb46d7c3c32e25364e3d1927f2cd24ab43a14d918b425822415c597027220aa156c2ad056a0efa6c7d4f70d9e1edc43987069b1716dc3554d8786ce0d8c8bd40a5a12a0d94844409b814a026c0164d818e36062c29f4d7b816e013400d4d73a50a18261d081ee8bf317dc19185f90bda18226b6c7151b5d1b5603e93108a131b5428486f69ad71c5439a4cb18b16171a657c883111a49ec3c081fd0f2b59a43ca89e6993b19bc64bc0b9097d006e00d928697d7006cbcf4be780363cd2511c01b2915271e00d97729363006c7b3498f80365e224c0c01b264d25be00d93b68ddb006c37648c980365a7a43cc01b28a9214600d96a29093006c78747ed80365b423c8c01b267d1e3e00d896e8ef7006c7ad4721803653e238cc01b0e411c4600d8dc48d5f006c388465d80363d02304c01b1d71181e00d87188b0b006cb2b458380364bd22bfc01b25ed079e00d81e68acb006cae2455980364bca234c01b28fd117e00d939488b7006c9c143b78036181a016c01b00590e7e245967e86f318ec0308611006a0de4a32839f011e0e1ca6e952a873f18449fb43798c761844a384377a61e17dc25f42afa632004ca74425380c20e7c6bb42458b761c4c3ad400b80161baa111c07728f9057e2c785ab0ef50396273806b8b2a5762034c04b089d016e15793e500360914072806b055e08640af865f00921cf42c1873b0af215c42bf8223257a18e4129837906620edc32c8607109218246ea93bb00aa215c9b1945b1b22117c7098d6b00b601a49d28377023a07046e5933f25f90ede2bf8583009215e42b892bd04a639fc39d87330c5a4a3c37b8deb09ea06e49b2855886f30abc12282230afe160c02485790ae24af4129815f01ca01ac32f83a9076e0de437c853919625f7c399437980360abc12282230afe160c02485790ae24af4129815f00d6086439e873b1d321964303860908b5094e024851f0a46149474c83791c25088e00d815f055e0394035821900921cf439d83a90af21ce41db857f0c22088c316928f0c0e0d4c31986590cc214e442c931b08d232cc658822704a600fc64886ff1c1911a600d815f0c220abc035873b0e7a086407282230c5a181c9478659048a11a44648ef3067a37e2234cd8b1e05088e00d815f055e039410c865f0e7a1cec11186290f22181a111c15f0c220abc122806b0cbe088c77e8f331ef218e49dd833f10b2215c98d93630e66089ca2d80011c62117c28f8378844701241db83a906aa057c30882af048a039403582230b0a375431c93bb00aa216442b885d26364d8c1c0822528b6393400d8219067e39ac6df8e371b1e01fc08e81c1130200b2111c049076e0ea41aa815f0c220abc035868304462fac98d89c710b211a49dd865c848b039403582af02be01242c185790ae215fc7458ef90c22091479593bb10b24c6c9ab8dff251e3d8435794f7044600d401d8d810aca098c9528ed5053a3d62072c06b055e057c0728f0d27ca012474586110e763cac74693bb06621abc42c92e926361fb471680e709ea1bdc313868b1eb1039603582af02be39dc1228a231ca6039477986390c2221449dd92d91ae6216442b8df310264d8c3c740e58c22550c072898f10a23cec43c80430c221cec974931b0fda38b4073822709ea0cc437b86270d163cca4c7c6110e7635ec6c78e8d27760cc442c92e926361fb471680e709ea1bdc313868b1b0d03960728e5890f321647a587271e7d03963bc95430c221cec31c8e8d27760cc442c885725d24d8c3f6945b09ea21e470586f704c6189c07248799c1e204e08e81c1008e204a122d3e5055d039670186bf1be101ae157815f01ca057c157887927ca197c795824500d61ac435f8f5d08d23b5243cc4990902124c9f28d7b1e4e2564799865d08d21afc76640e5a7ca0392157c15f0cbe0124157827690a716ac441888d24ee208c3a886b70b911ee644687812cb11b661c296c4855f057c32f804904e639dc2bc85710e721b620afce6502be09bc15746af9df20cfc7b045859e760cfc779437d8d061a045f642af9cca39dc0af82af04ca0df43968d8e86fb35b40248d6b1ae61cf439d83a907620edc36f833f06aa0df43958d9286fb006c37c836506f6261c6e942af9cca057c73b826500920df474582af0d5e1ee474b42af809239ec73f83bb07620edc24a848f090642ec7418e8729d61614311872b055e372c17e8e9306f63a6416c836512d51ee60248e7b00c239fc2c185790ae215fca278e830c461ee495e94270e563a623dcc0491cf639fc1d883b70e560abc1bd8e9906ca26c21bece6502be39dc132803506fa1abc3958be710a63d8c78187b91d81214e01a88530e562f9c1db83b106f601241d4835510f23be4757833f06ca324243cc049076e0ea41aa8e4d0376263c19f887897cf3c047b08ebd1f0e37f49c09392931f3af419f9543131e3a8c31182ae90a73984726803510a63cec75387b9a9ee1ee46fe4853806a018c73587870f0a4c6c9b194f727fa1cac7c346af9cca1cb473b437d86fa) (q (ReplayFast.packedGroup 6 0x224c10b901521fa399449948b3912600640108217004e22ccb378beb0e5a1ca4a6a90eb11ca281487e90c5228e0a7449948b39166224c37b8a189167361c2c789411b4a22b44629743111e1e0cbfd83eb07d222cc45448c58d1623124a5ce5912953b9e1f383e9123224ec4b54da58716180c2fa868f1b4a59ba4a5d005053a401a4a1c94312965b142ab84e12fe9369610b866921ea435c85b829d1296155c6d2494192825354341830721c522ce49d88b29d273a4c1cb970c9d730c7cb864ea784320874700c40706f5361e449966f0e5a1ca487590fd11ca281445c4cb18b1e548251ad681082d22f60eb88bc93930f1cb3c9676933b501cb56960a92d30594297491987d60f9c48c494f8252598249dc219043610246ba48f591ea2314b2c899491ff154c65848bd8e72103495d48a3917a228c46848bd9d4e23fc4ce48b9917a22e2499c947115a0e244a148b9930e26b41c588b892170f4c80048e591ca24ec183896c91cb0c0c18289469127087410b88e50742242c1aa88932cdd0296499894f014a42324a7c36f1b0e45d2499d1971b0e4252487c3d30d061384bf3490b885223941fe840107fe180c2fe85f527361a3c499890b126a28d4487493391ca24cc1fe84010b5a25a44b1894112760f3c740889524fe3b0c4a749698c0617d434785fd11ca4e6c49983fd080227244d48969146b1a0cb1b49c983a623941fe83fb08020f944e483d31396261418f886d04fe4daa4e4c6030bea1a3c2fe88e527360ff41fd89c90d0658dc4b549c98b5a074c47283fd1c0225fa499c8df11ca0ff41fd840107fe258451a89331392260c4d381d30b66380618f83cf1db91ea63d4956c91cb23941d484209413138c34b48e5941210841e083d707b638044a0966f0852239410c821d042e1d9c3b2872b12c2258c1bd894307e616ac2ce8f07112a211c757c7510d661722700c683141135d607882f29413021450492ba945b455c8ca829b20352826bca83d70c06086410d82172cde10a4504872d1aea03e487190f5217e433c8a182f3205e0cfc16789689413180c6ba8217202243d421490bf1cca1cb44a0833f228523ae10d821d07b25ec4bd683be914722d409c88a291bf558c37b476d89c6176237bc9d50dee26643b686030bea56bc34789550b4257941e483070d06237c3a0888f21ea1e0c1c5968d11b5237e3418217217e0c1c19f8ee708351bde3b685f5003200a430281591e221bdc7578a0911d62674098967711be1e8cab48eb90ffa25a44d483052d192826504813311ff04bc47f4a09804200a483286e9145a1d8c6b68a0903362704700892c9e2300a43b6801902b23c444cc88f9025e232a788c59f2bca5c4483490631e323c4482f4f19842e41442cf876d04321cb439590552506419445e8f15067e0dfc4c34f1584320084014821d033a5a6c0d04f118c0617d4358868d20c13c3e445888f0faa1e0cb5e839908293ae63b18a089d5f1db475788d08eb7180c2fe875a9413008401485b914111d6e3ae8eb90eb53c3686290fd11db0cf44764f078f4649fc41e96ce9dab0e1476a4ea38c0617d41f08a118d1a5ec2502c219043a50ea3b6c76d1dfe0c6c4ea476d9e0e249cab495930eda1d8cbf085b903ae0f2430180271e0228442cf869709c612fc02d858709d2266475184150ff61ff493b927f1d8626dc5058db114093a8e1c289ba942355a430185fd0d4e564cbf083c9082217d430286f71422105478683851d4625ac4e08eff0d3a1ba418b868f12861a0c92c4f0daad2006401489a912d2029c77f81cb039a0c5c0c2816112822684a4186832d2128463fe927f142238944cc476daad2564c2dc86030bfa17d400c80290c0a085c2eb842d2fd6138c354868d08a21bdc0b093512fc2284490791730d022654c1786e90eda483c35a925e9e170c7c1c296c89e0f3b9c1f583c91e071064780c2ff1dff029cbca4efdad723bee0b28ef9814e072a779ced32d713bb62cf95e49dcf1ff493f83c91d8627e276ad4172d8d1e4e3c981c89d8b49fc3d183cf1d893b361f383e912d53b1641e92a122b528b647f8dbf1459387e3b18e1e86e71bfc1b94ec187d60fb449a43838432087420281970e360e0a75ec4032dcd3ae620586a89d273a4c71248ed867e3d7a46fc2191d5e3ae43b188df0b2e5c144c4891313520fac2d98dcf2ffe22f40b2816b130e14744d048df91d623bc46f89071c4a0f0c1c583eb0b2a1ba4bd196b52ff20c1444188ed11ca4c244734eb9805200640ac89990dd217d430284f50dee41ba757c8b52e0a228a753c131026623aa751c9df070a272a74fc18b0a393a662d88219043a3b2c0fd94b7130d3a5e1e697009d27223c3c185f29d1b16ecb9748bd9d1a0e1c1c288bc9d1b22d41c489889d170064014821d042e0d541a986f502b50926308952b0492216400094c49d0f086410e871b06f53a0e19e935703724caa73fc93524ca28d273dc7fb0ab64f5a73bc941115a04bc4724e6d8b5a16cc6a84e659cb242fc14d90e29cb30a8414f90b486e70c7c1b947b1870a1ec2051c0a3045609c2729c4df157139362d690009c870be432e82f29c830be4b5487909c6f3dfc0fd4e079c0e4c74a774e0f803a004c7074e3187d20c04bbc4e1d881203c41014e1b8b1a0fac709c68b1bd538463b18d909c1f16e443c80ed0409) (ReplayFast.packedGroup 6 0x10043b282fa8d1f4fe4705949a8707389c2e341598d1e0e0c0ac46038436087439c8401077d0e0e17f83d90c0505660ac868f13aa0bfc10b821b0eb2180c1ee8521060a0bfc30183dd042e086c3ac802111f2260c456838312d505660ac89d50d1e086477888f50e725c420acc68f1e02056237bd4050ff9056610d821705fe1d6447c82ff042e0f1c0ac86f71e62505c3fe46f79276249a0acc2ff042e086c3ac8411003200a4b379795126622e40ac8a050dee1ca449acde50a3124ce1ee8e8a91df102c1df48ad878e3b523acc3e11dc51d5e4568f308d1f0bfc4498932883f16ac80042e785ce452c1d0868f083e180c449468f85ce086486883a10492102c203875722921a3c1b290f68d1f0f944d6896b060a0f2420c87fd24fe3b0c4db42498ed2237c1248021128623ba124c8df0b421074198821721820864868821d21ee0d543968727227644c48a48365049211c4246928f22110b9e17387592e21180e30185f514210b9e17383a10c0617d45088217218a43ac30185f50d1e224c8a3829d1267009c4a342e78c0617f417386a88f7700ec3dd93609227138c9cc49078b365f4a475c8eb11250d1e1c2831f068d23d61fe830b11d5239e1e3980c91cb0fb4be348db87da0fa44c248d18b6e1d7a45ac9ad07de25b2454c8e70d3a241a451c69d2931227e2a282aa8f2725fc2fd8a188eb7180c6ae452182b62622261c3c911f2085c783438391f2056c00c80290706069c1c5812f02b241521c1c38302b623e41e38219042e14843ad8ec11d3e22a446d8f070b5a1ff4261475b880e3a1a290c219043a148438a8e008a430e0c47c815b00420f1c760852111b63c0c49a97d11d8216441e382170ff61ff4401927b0f4649fc4118e7f03fa499c95085c902ca037c09484d90f2514860ad88f907063b04be880210822085c26187fd0ed23b12261d6fd0ea216441e38417083220f442386bb0b910e0e0ad88f911a210141c1837109861be429088db07da5bf444045219b7e596451887a3108e37ca261c219043a0dea1b8c7151d4d056e37b84f5004223e410c821d134e23940ad8845108e49ec93b87a324fe499c65881290dbe228c4d085a906e222d4be68913080a130cac889a88987086410e95d30df20dea1b8c5a9113e08340d388d112260fac0fe926500ca05c43ca415b91ca13d426183710dbe3d7c0ad8cb08987086400c80290252056493388d10f423a7c489927b24ee26841f592651d32368429384071b7a26a21b8c8e50b220f1c0e8837103c61e843d5927b111e228c81989a10b5236846f985c9116a2344489899524ca130c29087f286e323941e383710f421eac93d888f0eb6228e1c184e925061c6c489856b11e614f21b8c8e509ea0f1c933815b06e240ca0adc89f04320834441927b02b6069c4688e9f122626841f585ad03fa49940328171195d056e441927b111e22d46f989a10706244c0ad81ab24c90dc62c88371116a37cc4d083831226228c47a48e58b220f1c208898707ce239445c8f012d0610646f5980d0dbe1ff440181290f4649fc41189e706e30dc43adc75b134123964728994925b152c6d048e5878e5b143fe927f1d851d6e2c885a90b9255144ca43718b220dc42b5875b132a244c451c4cd2f011d6e2fe81850392146411195a68def23e437b8999005200640b097050eb6228a468c219043a35e2451c591114623449338e970f460fac1f38847125a27046f9838314491d6eb828219043a1d6c41e83850f5e211c4e08e9f1af228944968da10a9649949c889ec8eb75c141e38219043a1d6c79896c5125a35e44e0475b878e085c78387fc8def008447c89a72e0a28a2010c8f900421d6c20886f71d160e841ee896108221bdc10b876311ca369449983e71d820e0c4e5496188221bdc10b82fb12c2258a4a7c6df129d258e50588d512c5361e9538307253d24662ce83c70832361cb41475b804223e420886f70eb63964b23475b8432008474f88f908221bdc2da875b123210444a183a107ba2394499c2171b4a24ca3adc7630e261d6a5f5c3eb2ff1056e1e387830f563cc4b3488a9025e244a010c02900422fac3b185b72bf2374c0d28e65003200a4ab3815b2782232a732cbeb0ec616dc6e98029004257e40d28ef89cb30e844a14dd397d617f43b193510c0660424b0c9611b49239610c821b05fe2394b8882f49b4b1674bd1968d1b0f1b7c3fe8dd306b12fae5f58a1e92671674bfc893312852fae47c84110dee085c4a183dd17d61b7c1ac81292cd21e8c3fe89612d192fae20886f712860f742ce97a312c30bfc0134943843a085c1a9c35513e20d4a499c3dd12c5231609496c091671a0c3c448ad8ff649ec93b899c804f3bfc45980190052085c01388ad02b2231486290eb20d239dc14d80dd2029231645988ad2cde231444988b9005200640ac8021042e1cb486b88e51276066c82a93c1216e43e41a188b4918b224c014801902b2180c2fe8219042e0d7cb37872d0e5628141bf8ea711ca1a9c78a905321ca147c86b90b521ce43a401f863d1b1d22b645988930c0617d410c8e8b2cde5e541d086690d1e22b486b90eb21c61cac9988683126522b630185f51d161a3c1e083a1112617f410c821b11ca0bcc17a80f90d4a26d44498217118a1d8c45689419cca252c80848ad915a24cc4a18960918b)))) (q (q (ReplayFast.packedGroup 6 0x3a0c869863506be452417292ea856301c489e9135007e3ebc03d911d093200cc874906704ba434c31d8e4b070221749f9914505623d2489486b72762452203dd067226a00fc7d78071227a126403190fb28c2150201fd135007e430c03d803321d201c489e906704c6434ca6390fa811f4f94869407b80e244f42408493223a44a44ac8983228a1ac48a4403f806609a48744033806601c489e807b007d022e9c690d2807f12a40474033807e40c40388033223a44f42c0808b0959160672c913c80673ebc2c09067006601c489e953322691606038913d0952430c35c91490c62182c71344ad893a4f42254c03f206201c425484ad228a3ebc89e8581223a12143618063225254dc07e90128b03019c869913d1cee196c1789408895344f411089591cb100fe038913d095200fc7d7807b8956396201fc4a908e201ec8618071227a419c01f950b0b021e1c8a2931b0c521ddc14992d71ced160603884ad8d7e44f2254c07b218601c489e84ad1f5e017435f9145254a404ca9b84a90d721214009914926524472256c04b09531afca20914484431afc8a2407b80e244f4833863100f600e401990131f5e097c869935b0f962054110911d132a44a4255942880f701ec7d7825f00f63ebc038913d21a64d6c3e58815044244744ca912909564c72110c071227a088c045c6531ced01ee038913d20ce35dc98e807b1cca447203dd31d08e218c435f94e71cdd01c68338071206201ec874808b223a1dbc7d7803329fe434c991808120fe3a6c87d408b80f643a4833808b2252540c25490130442434c98e84ad218508862548067011f4c74861408b80f643a4045826721a6019c13690c2811701c403d808989b2045203dc07b04de3eba03dd13500e240c4833808700ba00cc0db826b04ca43ec861833d011244a424a808b00f61e1c88e931b093e089c30b8e3b021d0226869903100ba540c80980890f0e1e1498d86ad0442089c11282930bb6451412393b11ddd01ee02e808b0f0a4d8c9c6826521a501c6833808f00f201c403e807b20fe3ebc88e90d300661b4a047d1352646023c88e42e984d643a2047c08f218609b47d7826121a6419c0db803309065092047d067011e434c13290e905d244a4a8194eb20264474256c29b007e099c7d7806321f6129c4a642e9a0ce023c869826521d200fc311913505d211c4256849f1f5e44740db80631afe1604737d1491c4f51448a242e984ca44d487482e904ce3eba174c4d9007e021c24a81b7022e02449528787228a4c6c420408f80ce43a41378faf05d2447424f846d29d644a487d8e27011d0ba603390e9007e0ba408191289aef06dc89a42e980ce43a41378faf08fe03ec6bb8d7f20261e1c8a4931b05d23e2411291448da71b4c89a47c5a71a4472047c06721d209bc7d7803500c2129c047878526c6147c9c593232239129e0dd913484a71af48a2406f81be019c737806f1f5e125c35b825280df019c07f90e880cf01bc88e87c51f5e019c886876f227a39643e28faf00de4474033910d0ede39ea033c0671cfe44a2033c06720621f147d7806f223a1aec8a4952f094e380273fc06720621f147d7806f223a53ac73dc983227a39de35c914880cf1f147d7806f223a01dc03391290d8650fc89e40678f8a3ebc03381072025019e033861d0f8a3ebc037911d0536538c05887b70f761ab426593e92252260c8a44e65893a396636191289c774a948a24e27892a44d23e2c08705fe087c11e827084ab123c89a406f80de09547d78483226909560378255221a11d489a46478d821d1212acde51c4d01be0378faf04aa1f14894406f806a389c323806f22c645246bb86490f0e1e1498d86ad1082091c8a282c7281135a66b491449c4f01bc89e86111c7639647d786c31286389c8944e59a27a38ec12a91291cb25454a4e87b69c7738ec89e4e59a27a389c71dc4812269389e809806f1c4e3ebc71d86ad102203f48184e3b806a1e140464e278c22524c705c6ad01f24d6c8184e018d8644f212ad2972062095407c901284ab458c12a91489bf34534396914e84ab1b0c89e86490d8245148a7866d0e5a09548a687b72a011f1632381070202404c818829b007638ec85087c5221a4c6c6f2877722791de6307826904c643ec86190d32f161de4a94907f1ba7419c40988589b4b06dc0d890671af641fa6bcc6672d991fe634587f8800b1cc400287369adf13a4b2e4609840a080c2b586089adb005c00981a09abb04641b381ab02f132be1e98307253e1d12518c3eb2ff639ecbfc4a2983b21594bf44a25861a0a146c24a1187da16acb8c4a0b82720392502c3c7268d27b605481ca934316ec4d049cb870a373a4e0c3c90f5e49ec93f87fb108a5d0c20c86c10b9126de1e387fb0ffa49ec3d19265035a07824b0c30112c10ab602482ac88730ff421c422f878608ba212c3d7084926a60309824934f0e1cb7749a183165c8a4a3c303128d26662de8df8932b11f481349898b665fc23bdc3ad0ef5261e03e8e94930b1d8c6b64983894a51e24b5c3ef2531258e1e5973a852f0a8414b436185b20d821cbd63925650b6e1cb82da8ab30c442ac4851880621424b0c3e91add1f8e1e187e28fff0f0c3ff40758c3e01d24a3c3d32899250e01d953e926716fcbcb42378c3e08da3bdc3bb0ef522e63fd85f2915b) (q (ReplayFast.packedGroup 6 0x86410e95908123046401c8032811f0f4caf1868b2b1d023620c84c30ff9022e2c7959d1c4901ee2a2934680df102c468406d87c20b0a033c58f1bd5018e1168f6a80c306cc0d78fa680bb1bb4021c5a30afe4a0a020c235144500fe07a80f3005a2324b6f4037a08e09e2019c06501621dca018c03700624434019913d091a44d201bc0330062010401f84b9008643a4018910d00823ebc01b8033227a44d4030863b0c6a434c8a490fb2cd606ec12e91452186040c818805d076a018c3c34061a26a01047d7806106f20242030c031221a00cc6ce913c80bf28ac1034043a26a00cc89e86b9229208840198031008200fc25a804321a644347d780370cda3bac17890312a161e1c9748e2128ce4532021c031221a00cc89e860f2a5601047d78031221a00cc89e913500ce430c10b806110ae2174356838126b60ed44d490311b4a404a020c033227a00c4886804321a644d4a94806d225200cc89e804321a618ec02f90e90062443442b80411c1600f4809406d80be01bc8744043806644f402f90e9007e010c31c911d094a3962021c05f21d200c48868033227a183c02186b90d864524894898304020106018910d006644f4307885925d2111c27a885726c600fc2529135223a1894020945b229a419c83f81c1102604743e090c2808700c488680430561017e019913d006244343bc9134807f01b403d911d0062443402f8faf006e00cc89e885d0702022c01f91288117022c809808d021243a2046c85d0702215c356807b223a00c4886805f1f5e00dc019913d2a1640c4a9793d12292196c32590d2811700c4886805f1f5e00dc42e838100f64474a86903127a2196c8698061011901ee018910d00be3ebc01997af227900fe43e90312a5e00fa036c031221a00cc89e860f2776198488e8033227a18ec047405f806644f403d911d0c72017c8698031221a097c86190fb00da3fd49908dd280db41fc0368033227a00c4744910c80f7017c04740718652584a02fc05f218600c48868033227a09a487480712062183c9ad86ad10ae54aa038c05f218609a4874806f020244a2037c0331c01017e019913d00de216402f406f806244340218033227a4c6c3bb829300de1a4c8a2406f806644f4018910d0086018e98d877725d21a144be405f80624434307952a8067017c7d7803300de434a02fd0fb0066434c018910d006e017c03187cb07021602031c03321a600c4886803700c6022c406406380c6430c01990d300c200c4886803700f64474073907f010244d498c8e212252453407d85db0c2a091c038914481f700c48868445008213242659067228a110c80940e780f6447403190c30066434c0308031221a00dc1b194df0bbe090c3208445058e45247c49145099244a413594eb21d23a6c818407b8066434c018910d006e01ec40b808b8f16160203dc033011501c6163803321a609ac7c4960d21d1018e01990d300c200c4886803700be018c3c3878525d24c6c9b180e729ee0a4c038912900f653ac3e2407ba29a18841498031221a1ab401990d300ce43a403d92d7228a0e3c084901280f7434c8a48eef29e501c6018910d0066434c03390e900c200dc384839f20264514a2280fb229253c481840638066434c018910d00be00dc2c0405f806209548864033806244341338faf04aa00cc8338031221a0984861861d04ce3ebc87d826521d20864038911d00c6250c809805f0f0e4c6c03d405f8062443401b950b00be12a203dc031221a0984861826521d2099c7d78037108235a40734071806244341338faf006e43ec13090c300e21e1c98d94f71bf101c60199067006244341338faf006e43ec13290e904c2430c10c950b00be40c483f94eb1af644a44059012806700c488682671f5e00dc87d8261218606d40e787bf0702551c8188033223a53ac894848b042100ce23c8540806300c47d78033227a01c413390d280e300cc89e80311f5e01be137826d21d2019c86140338066430c0188faf00f612ac8948071223a094c42b9363132a40c403790d304c60b92129c0332186184403d847100e208069dd911c806700cc256807b08e201c488e8639226a080483f885528b508060188faf0402097c869420180623ebc03d8033023a0704100914d0c1a01cc23880710f864472100c5110f8101c60188faf0ede1284038403184a644f4253907f006244740409322806300cc129913d067e430c87d8e7100aa129c83f826121a6047489a81bb042e39cc24182e9206201e46bd801b202602f4018809126ee1e1428f86ad28060d7c0d282010a1e544a174c33f2186094c89e826121a644d424190fb03760ba422e8810894f094c89e9135067e430c87d84a7223a21dc13090d2894f00cc129913d00aa53a219fc03304a644f489a805529d24474403914d21f6186c01a8e6b067e54721bcc1bb21f5094e1bc825321a50de603d90fb06f211c4253809086f318ec03d847106f200ca2c0cdfd226912a683f8d7b2061094e12984a921f512b6403914c895344d488e863900f611c401981bb01220de61c0880710ba52348a6425380f612748948253007d0b9636190e884a701ec24e91290d8643a4b3582528563097c861407b8cbe01c6019928f0e6500fe35b9148806743ec03d911d00e244f489a803f1f5e126401990e920ce0ac486183792642) (ReplayFast.packedGroup 6 0xebc49847858eaa1eec3c285a70b5e55dc51347858f761f043b385f50f0a0fe40e88435086616743ee87f1112a2234b69874e8f0b074421a8433124200142ce86df0f091f063dd8df50bb2040c954468f8b5e1a3a3dfc3192aa11d563aa87bb89a2275a3aac42f0bea1d543b39137221e57d43cb844f227e012c24c8fb08f6b59a42ce94a08f27248c6ed88c68f2313443b389d68d1f10d4218868e8f17526ca9789328f0f49fc3d19669129e4a523c2c7f32d651de631d87778a4e36f23b9c05b0b0d134626889fa8d5f1674357476f88ce4c442f6801308a1182e1e48433086a074c3f8888d0e860fb43ee87af1006179c2ee8d970be6182ca0786ea8edb1ba49b94717a79214ec38b93d08eb715fca8c4397a7f60e5c79293408eab17d44f446d3885e10cc36947218d321d8c9a844d18bea10bc21986810b320f24761888b1042134426e89e88e2319dc4f7461d8bea187434089fa8c3b27a44fd842f0866137427b45f58bea138c9cc86610e22187421a84330b12168451085af13f623ec34081d12b7d1c4627185b90d2e0ae4330861d1226168450a964f2fc21c8446688fb137a1c44509472181521c660c281ca8e230e244e446d3879216643694709885e10d4377c5970262360cb3b46ed86465532369c6812b723b0a2fac5f512511b2e1918e788d5f0fb41e48dcf129e28d2347c57f105e14ba330c4e322cd192e3c18e188c83364447d4533886a10c437f85328c77074c21a84330ad21ed40fd46398b42174a31ac5990c5f1a046f546258a4e585a310c6770f9117d62fa861d8eda275a30ac42f086a10cc2cc87f3103a1a0426a461193ae183e4568a148c1b10bc21a84330b321fcc40e86058d0213422fac5f50bae10bc218911f093a443a2fac3eb03a61d8c30285f48c170fac2f385e3112a1ebc3fe8dbd03f650b479845f5944217d42fc460782520732302c5b31441180e05481c88bfb1a0481945f9886a10cc2b487f12b7e1e0c44d968d0d6a1d422fac59913f5177e2de95a68bb70fb413f83c51acd1616201824b05ea0ecc6d945839aae2d6cb828ccc8b030c14722457f886610d43ee457b8806587a2b2c3d52fcd15862a98e2500d622342b0882311fd156636588652c1515061e48f052a41073e1cf94a3018103ce07981ce8a4304f41cf45118b720cfc10342378cc608a493682371abe0a24377815a8a1f0f14bfb44c98b5616b45e7429987320a6414a93a903c5130e6da85531b7112b61f081ee89530c7caf044a79006208c3fd927707da16ac2c78eaf00cd129607882f688d31d8c011422790c2218c93b927f2cf90176a9a82268033006402e40438032010a01fc019007d117600c8a28888f00643474445803235ea221c0191c1d026e00c809a876f00642fc43b58032380a1d7c0191be1076e00c81da873f00644ec438f8032249200dc01900350e0600c89c686f300644c04371803225ba1b6c0190dd90cfe00c88c885d3006443c42e780322142172c01910910b0e00c87ec856300643c8425580321c82129c0190e31092600c8710848f006435742218032181a10ec0190b09086e00c8582843300642bf421780321592108c0190ab1083600c846882b700641db402d803200b20acc6410c5d039e0f481eb074202462b58206805306b40dc908c804f1c4c78b402187ee4a2200cc01900423a8c014802713a901b62d093ca8053008475188928033008400c889300da0f6414980c32f6219dc042860302b2392447588f505ce25d4454401991f2275400c83c70042085c01484190ffa505c0108026805300840ac8293004d006600c802100523b9c0108893012226b41f883f3123a23f44ef40919d9a22d2014c02111260dc401080291d8224ec46d4029804200a200cc0210122056c00c802993be0fe41fb891d2e2e25b200cc15b0122039c010829307ca006410d802907de0fc41f9896d123a277c72080210432056487590c70eaa0db4018415b80420f9495f40e786e226b2048c3e500420a4c0ac8e49004223e420882930bfa17d4302821d042e0564a0b90b51c8e1ff45f3841b11da1482036c0210436085ca1e889280430c6c4ea8021012208440368a18811b4d3c93e9262804302440468a1900420834a4d408d81221034046815b07ce039c4dd415b8b1e5fe44aa408d917a0f0420681d70e720bfc2fe85f50c0a087418683e117ce056c0738ecd011901b617f8249044223e403683c9048d09261f5892684430f1c49385ad200227e2108ce110041083608194828123287c4ea83ed041a5c4410c821b01221a74465897f061a08444aa8927078a5fec55a87fb1d7a26ea048c09113aa287cb88822111be0f7c124914a84430fb417f8a190b561d4444e87832d19024650f89d5041a5c44010809107da0bfc50c88f9119616ac2c883c729a64d1c0dc980c81231a7450c88f912fe0f1c1088090841b08844ea40918b560fb417f820d08321fec3fe88a111f2249c93d92770f461644c069265280e3a0404881e28443094c50f88f9078e08841f682ff08321fec93b83110f25094e1108a1f07da0bfc03683c91432091e20c895504873b243fe406d8eb601b2110c8df2c320082108c219043603c47674201875e15ec3af41cf9cd240220e0c0b10f7501b610d821701b201b207dc6810f1103d61f397f881e7274c7348d6281cf))) (q (ReplayFast.packedGroup 6 0x1a0c1cd95be8c2b37dc2c785570a9a151c2df840d076a0f842f089dd134625741c5860b8d0632ba2f0c5bf01721c4c274878b0a71151e4f980b9146514366fb858f086a10cc286893711ba27844d581d30b5a0fac3f988b88a1b37dc286858f086a10cc2f081d30b5a1fcc2bf87fb0f5e151c45f88d724ca3b2c29388bb0e2a00c22f0c8ab0a9a24c22a3c54d13ba268c1c5979c8a1b3a340b2858f13ae24a41f585ad0c75141e466854d0c1d135620684468013141c2cb8395001107b628688710dd5002600481ed0dbe182c2c7842f08664bec6f4962d0186151c30a888b1042135434585e08c2b32c470489488a8f163c21a843303a616b440d87f110422234658854683db00243058de903da50641e086d31c6a2772305ca2f1c561b4c4ed45078b2e0e5400484f50c2a182c283875b0e8627844d58ddb079e393449b475b89ea0524425951306b1141e2cb839509ea185430585070b1e1d0c4f08ddb126e071cb2985ad02ca27341f8863a8e8738ac4eb45078dbe163c2178435086604a40a488070a0e393c41288290fe622242d68e25122a378c4d546158b2e0e5436980088c0b4dc42834009941a18144ff8545140e181430a85450b1e179c2f18de30e2600c4380887b288e00240bcc5ad125100261e481a71246003c00484350866074c1f587f30c761fec0bc8367082d18563058a0d115a2742305c3a91c5628cc2a28a2e8c0b37a44e8814b0b1e18142d683eb1da618ea231c5a914290e562c785970b560e5450a85450bbe118c30585ab142a177c30a81ed0782400230aca150a8a284a2f0d2fb03da58b42f0890c8c1727fc302c9230bf307b4b1685e187460e8406a80cf0eb5177e2a688cc88c710d421981d32afe0fe43bc43a993ba15144ed4395872a16ac2c7843508660ea40f6941907420f0436f964708c61d0a1d4c3950b2e284c07383a889430e142a044638942220a1d4c5510b56163c2688463014e0ea42ef88831c4a137c4cb45df886a10cc250c7f303a624a2231c58f085e10c42ef81d31caa393c23184a11241177e2d5858f086a10cc3f988831c4a262c1f685f889a305241929607073e062404a81c488c710bc21a81d3122a389437488891052181c28343a9886a10cc1ed97bf075249dc3f981d325aa3a0448843a9885e10cc40e88831c4a18144cb40e781ce59240a3813d0d1d0e562cb88cd0aae154c50985a30b56163c21a8433072a074c1fc860b0c761f740b288950e9e275c37c83db25c614fc4f4939d08c60e7a1cac5a30b560e541cd83f307da0ea448f92e31246030c30a43a9ac9e02e44d94395872a1344494439589d2168c2d5858f086a10cc1d487fb0ffa49dc3f9927f0e9e0e543a186f90dbe145c0aa892909d216f4b8183b10aba08721d4cdf70bc202e44c885f3139d02e62de8df709d2168c0ea85df2506107428a81eb0de20e841d4844b0a12081c05c821c8bbf16f4274814502aa0ec42ae821d005a118c2ef43b18b7a13a42d181d5040a4a146b9821d0762515a2f0c9150be6247a2cbc5e10b2e0eba308c3e12b45039e0c296472c92039c1d583a101da1074bbe839e8b2f163c2d584350866165a2f0c5e114421f0c30847c5886a10cc0e985ad29791f0e1b98a1b13f61b4e26f86d28f83578c180975089a316f426847bb89e2063c0a190708f0b1e143c8c0a703851e160be8187073d1d6ea11868f05d2080a304c68f0c11151e21784331292151c4e8468f81da1a3a3aad64b0bea1a3e074802c8563102415882028c830ba49fd461d87b65ca2306c5f5080a168c1019285031a15dc1cf81cf0a0117d607696448bc30ebc2d484350866163c2cbce5d2979151e34584d48a6728346d889b88a5f16fc268452d8b1e171a280c219286d13461ed83ff076902461ff80912841126e237911e875f286c1b9c373144218743c8864086e71eec1b9842f086a1d542d783af03a2165c2688825093614b42a3868f0a5e140c28081650dfe04a409c86df0bc2246c6f689148a5b16bc2bf882f0f760dcc2fa89210bc2059434785330a9226ccac988c089371d542d78373075e165c0e8857f0f5e13443d087910f7617d424d8ecb2d9626ccafb899089370ebc1fc87550b5e0dcc2cb81d10afe1ebc6cb84d1104a20640ee8785085e10d4218854709361a3c2978503010e05940bb86f90252070c3ad43af8f821d542d787910f760dcc2fa860d13c623dc2a385a1075e14b2306c7c10eaa16bc3dd83730bea10bc21a860d03a61f0c40e881f105a20a43e285a1075e508449081290a8e140a3e2c7bb06e617d421a843111e223842a389690bc11f0e3c2842f08661812306c7550b5e1e1430647c18b2a0dca3c2c7bb0ece13642eb452d8f760dcc2178435086250841ed81291f2a140c412882d09a214b40e986ff12351d6e3dd8373114a22ec09c944b116d134621a84330b5e1fca1b9c75b09a20dcc4f08eed13b51d6e1b98a13144216dcabb452f886a10c43ad43738f761e143b383730b720ebcab3890086e71d543c287c10ece17d421a84310f86248449788e11bee0f6c6f489151f2a22ac48d854f02da0fcc1b987e50a5d1f0e3e187c51bd2284a3e2c78511f51f0e1fc87550f0a1f043b385f5086a10c44668a1311f627a40b583db0a9e14bc6fb8f95106a266c4de87e706e51d563aa8a148f831d542d785b31206) (q (ReplayFast.packedGroup 6 0x423a1c0070ed50036003800c8e13001c41c4701800e50422f5c0070bd51bae003884e8da7001c9e240f381e6274a363c5950dd21d1a32bc31513d518eea8b877122c1183e1ef85108bd3167472d455fa4fe5d0c9b3855f12c5179e1f48c8a83434ffc3fa81a08bcb0f3c80045e3896231f22eec3891e59165e1f38b9e86574ae415d862b06560ab22bfc7652eb914462d0908b083a01342028511016e4c0a2b4c3db2b3114ce3b2842886a70f74114832306a5141e1f6830524d63a02277c1230869129e18284a709f5126e11388530d8d118e18283e9269110d603f81a088670f542b288e508631ad4bde442f80ca0ebe07083a98f4649fc00383d50b3a59a40f18ec3023200e4a72436b87f2074c93d927706d61fba1cdc3d7072b0c8c6dd813a86830c8c6d942a18b3a1e84441898d206507b6253968c82f3388c6eb41638742524209dc7af112a36f4b4996b880170f2418292808013195c3ad40078a6628840bc8a13000e1c24466800b1bc60022003c00713ad002615081790276001c00483af0b22074421a843307aa07b4a5e87f307521e8442288830b924a543a2816313861b0497042a183da002400581790b7e0ebc2c881d1086a10cca5e9291073505e60bc813b00160a847468197000e275c6e389bc854305e40d38009075e16440e88435086607b41ca94bc83db118c1d7417980120ebc2c881d1086a10cc1ea817903da0a842d487f30f42211444189e72a8a1722150c007075e1b4c4ee41ed8276002c00389d109f623f44bd41798016165c466413b8276233400483af1006208c6f98a150bc6179c1d780091006208c6f985330bba05e427a87fd0f46164472d927f252a1bac43488730e021c4c018417982761ff43d1800700120f540bc89db2cea22fa0bcca1302761c24466413b8ff6002c2068009075e16440e8843508661fcc2d496471429003e277815a8017002c4944007854200241d7859103a210d42198007297a16a40078ddb1429003e1d780090b2210d421981d1000e05e4a5e4007885e22b4003800b126210bc20085bf040e10c43b2849b0f31001e004842f0542069c1d7859103a2179c0078007086a177421985a90a8a1d0c3f8888d252a1b7c3b287370e6260841a081ed027510be150800b0a6610bc49b42a18f260a8428383ae85431e4c1d780090b2210d421981d1297a16a4307400b80120ebc2c8800b0f890446053811080170ebc2d680090b22074421a843300160f542b487f10afe1eac4468847252a058c509400b875e16b4004859103a210d421987f1111a0a84aea800a85430ebc2d68778801700241ea800b001207442198435075e16442d687f1111a56aa005c009075e16442d68433086a074428c87f1111a13d48198009075e16442d68433086a07442b487ab03c6030c2bf88470b921ed4266800b13a217941fa83f112f626e43e48ded1bbe254415087652189179600483af0b2216b4219843503a215a43d581e10c7605940d681c7118d002e00481d1086610d41d785910b5a1fc444692950afe211c2e485690f56078c26681e10f0617a42f380070bc617742f283eb082e002cbcc47b5875e16b429980090b22074421a843307aa15a43f8857f0f56223442381e30b92551450647938a6628823bcc1290e8514ce3da87c3034e0ebc2d580090b2210d42199655108e17240e887f1111a1de43d588950e921f740f081e3025255143f287931246281cba385328fcb00242198435075e16443ee87c30ef21eac0f081292caa1ebc77947dd87aa00223e5c22929dd1f0e46683af0012164421a843303a216aca5e85530ef21eac72d87b50f860fe41f987cb125e0e6c4cf89c3032e1c6ca2547cb80120ebc2c887790f560e440f181e102521ed42d584350866595442385c903a21fc444687cb0f1655144cb47cb80120ebc2c887790f560e440f183f30b5610d42199655108e17240e887f1111a55144dc47c3886a10cc1d780092caa22542d587510b22074442385c90fe2223435990328f6b275c1d785ab0012164421a84332caa211c2e481d10fe222343bc87ab0ffa17a42f380070bc617742f283c707da105c93397b308324a543a2954502c6002e1a0898d001510be1ff8009075e16440e884350866591c21787b50fe2226c44692a72de62594740893c8f6b0ebc2d485ab146510be1ff964700120ebc2c881d1085e10d4219831305724cdc07888e30b4e1fc444d963b014e136408680c3142a255c3fc85328f171bd46f6477980120ebc2c881d1086a10cc2d585688eb74bc4237807d12e51c261d780090aa61c223a1c00903a210d421987b48def04a436f95c08dbb1a3c94246158622599a2f0c3c702ee16c471b44ef89de1b722efc4e90b7e14f22cbc1851d19151e340852f860a37aa286c3e101b207c21b9c6f70be500261b98a1b001223ea1cdc39b0aa614ba1cdc8d30a9a289a1cac5df142900262cb839500120e6c28685470aa6153451788ad144d151e46e88d3115a14be2a288d68a1b0e6c28688bf0da6231a286c55313b61b4c4ff439b8b1e0e6c1ed852f0aae15342868a21115a1d944988e751f2a16b42bf89c50f5e4d3a297c3db11ba22b43b288d71cea5d747ca85a90afe22ac45d87af1d95143629785468737163c21a84330a1a185446e88bf0b7e10342f083b511ae0f842d488af2ff2) (ReplayFast.packedGroup 6 0xfa420685bd0f764feca4d9639031e03a41cf85010ae2172c2a98c2b197e0e2c1bb4571908e213493f87832bc617cc5f7455d87d229b41d8c3010d16019a166c943032e1634bbd87bb2c9e0b34bf083350762150440188230b92172c2d597a68a8317cc6e38c3e87632a0453b854114f10cd6b2787bb0b1a0ec441c85ab0b9221343c185f31b8e3252166ce050ae20f8406c81e92c9e1eec0eb840d27f6526c2238027031e014c02a88a5109e23e42fb81030d1a03ca0cbc197059a157419a8b4f15ee0c0441943358b1a38c419a42cd832e16341668a7f118e320458485ab0986258c2e442cd859a1c445a783c9120f16acbb8471187d2163474b84c312c617242d58cc50dda33cc1c489070f12030c38849639d2e0f1c423884d24fe1e0cba184191b8e19dc17f97cb197e35bc64a495d87ba1ed2166c3e90b1a2b2416685ab0cee37522aecbdd11aa2c220cbc55d161229fc2618c7b032e2304629838901f5255e18284188abb1574013495585fe1ed24a9cdc7160523961f483010f3d0cd62588c30859b291456481d1078e16acbde88e50b920b344228847109a1fbc3d1878324ce5ecc20b80c3066a27bc548495189622b224a7c3c72d89250e554894f1a06250c68985ab0f863034bbd87bb1091250e4a789431551010e02184a32255253e2c78aa91a062cbc1ea8ec30d024004261888d0ac634343c084f72cd2396c21f8129299a328245fc0d701a222fa4a6c4b11a2525260988ca28f830c7cbab43b18b7a1f041d880ed01d2092428083a101aa087410347c18f76593c3e08a9d070a2a423e0c377153a2a445618a6d0dd20c7c1f080d92be64b422aec6990015128e2de84e90762157407680fd0a010dde1e487c08173085c95a40438b7a075427485a30172016c2c383b101d203b41bb84a300850ec62d185bd076203546b949438f76593c2de840d29364fecb1c80e9031e0e7c2808d0d19a2207465048499a1a32842a9808a8f7716f43dd884901aa033c347821d040921262de87bb02a6182410e868f10911ea61e881d1063e1ea206dc68f01b5054e1ef815303d120ce2c7883290934a141d688491ae50db62d185130a2a0db414782188de71c34379815a851f12f4147493d87aa078a49dcddf0969177e1e48382832f065c39185de8f6b49fc3da493787aa40023dad5ab0f69235e2c688d692671a746db493190de17ea497d2eb2f351a9e33686490d4d0d6e313835a925306bc85346a9a8121aa2493c5bb2a3d24964fe92b492470a1c06048b58096011c28a46a9916a1aa2490c07300ee569a48fc9e7147514ee9d2853a923b0b04b9b868c80e30644038472f86da1cba48dc1cd100e12d248ad4fb0a71068e0d18f8d1f4206e47d349118bda52c2435c7af24f61e8c93f884510d524367e181b31f25240e48191b28daf1b5c36d87329207240491b86b92475240635a86bf247123ee0ec931491f3555c15f48f7845223d69ae92b491e341b48c981ab212123be39584b48a3b15b442c95970a71066612b81990a3923b62f28ac091d700b430980c090ab2e145b9885516f5238634e8bc891bf4d3c62948dda5d61cac32797650a7d17162c885510b89236e24c848d1f9d21be1ea886e91af137c258486f912a21bc44d48d391fe4b9c6da445b88b64fb2468c5ad119b0f2480048cb89d214e404093e291930fb41f38ba2918f0fb41f48c8091830f9c1f48c52917f08749fd48bd8dbe42ca29ec53d0a72062499448bb8b565f0a38bc1850b7a1c5a45cc8b9117611dc6ee48bba22a12447d248b9a1fe44142428fa2916f012c02a81c4916b0a2416048af8e720a1447748ab8d025d0a454c2c1057e014c22f48a58bda17c42f7832f26b1228616c90cc912716b48f0484fa886213c35444ada9d21cca069c0d3095a14e243ec67110f302f425f48778b5a2ee2438cd8127ca3a7a434c3ed108a517c42648658dbe395a42ec5c12d721ebc93f8cb10dbe254a42bc8571cc521662b694d890af56d4a0c44ad8ada12b242ac5ab0bc91c9e1f685f286af1c9c1ab434980920d22429c3ed07ee5f9206dc195043a117c06040d381a6036a428c851154a0e1454b485187120e2c64d4839907233122b0c1330ac1213e197947681b7036c10e48498ade0302184c28506122122425c02509e25572424c3e12a9d21060698814904b062ca6d4099861208a404c96308db30f0c36c481583122092309c0d31029003693b8dbd24f6499465897432f3a1b3c3098dad001920ee6828e25193d20e6679881d1a9520d61428309057520ce1e488e48a830e143748540905f13849a1482d831256b2412c17f005920860bf813d038d026e016809b2c39207e15d82bf0c3e555240ec3871d711d2e37c874b05ed206e56885531aa920661259720902f162c2c68d3c902b036c016479b8f360042385c70b05c9204e1c497d28e4b01fc0d046598cb21c92408c3c9107a3cc202fc17b027a017a406c3cd03c5202e2f8948486d31a7413f83691105156634e85588bcf0fb42f347f1aea633ba3f6c3e12ec11f9e9de885e8fcb1a7401047dd8bf61f169608e248f87163c2e488332bc51ed63d192748f3316b45e247958d021a0c61247938b2a5d0a3bcc3ed07ce33f23b5c3ed07d62f4a2cbc6cf0e0e20ec2f5403387d6165a003c00700651d6e00387948e8f001c7584011800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c40ac86b911ba44b212dc5570086237c107850916f9056686f91211f4e433489880fd02b24032107c0430636010c107825b07fe245a12dc043115a237c2c684b11791083e02188ad11be155c2c6895307fe1aac12d892f09625ea449c92bf041d24be2ab804311be22b44a9850987fe16f4103861901d20874050964f09d224bcb71425b87fe16f4103861901d20874050964f2c72075c730913712fa096c97588dd125e50cc25a92710ada142439949538b1a254c2e4897b8b562f224a9c58d108e49fc258898a92a317f457148df80860c6c46f494dabc62f9246fc043115a25342c685ad0b92211493d88df07f6245c1fd858d0b5a1724423884503e6265c1eb83232922254c3da8b0e91bf237c53f494d8b1a16b42e4884524f6155c02183f5112607ec45686ab129a25440d981b105a70c6c0558fbb05a63f2a4a8c0430636010c456858d07ea224c86f82d30d5644c2167d0dd05a60b3a2abc0430b8222b44a8897b09ca1aac893834b0aae29fa4ccc31b2b29265e2c685ad0b92211c93f85fd0bca2c024a8c043115a25ec2c689511592155c697497b8b8225ea4cac0d9256925b64b68a6293235c1c5cb42cf81be0b3c86e454187aa15024c5c5fd15d5228681688a1226115061e78ad8859f0b3c2a04981afaa04324bfc5fd147125f686f90cd05a244c24bdc4e5224125de18d927092a30fdc99e834b0aae25424b6caeb1d662e5a4b5cb2b1c66301a29dc53b0a71259e5b88e3315d525962c685ab09622d740bc8ad692a72e145f28b0f0b5a05e24a6c58d1299253e62d9801170925364a88a7e914f13845d841ab8356229a4a1c4e1167123ae22f88ea8bc30fc42f04901a10e4212464c591136d22fe1c58e92869b1b044804349869a0d2240cc403103122ee1ee95ca90cb15146ff484f8a923afa419c3eb11911d1e201931e876f100c1db462d881a25aa284c62d0a111c061e28f0e8d0f0f1c51a460187d638da2efc5ab0c0111861ea8eb483b70f740ed42b3878e0aca190c3e907ce3142069c3e907da0fac5c240438086210c34380d3064231c455c8bb90b1e16b41f483c9060a129c4b689c1278634ec38d92650aa616ec0b293e31a69036e2c785de81a71a1c190804301a631c42538d3a81a716f40eb80270e2610344cc8e5318e20fa42c7830509f65fe43fe8c210f46036c59f87bb27f60f84069964f08c2213a06dc58f2ff2308445f96830dbe1c4c4cc88e71b6a04a469a85192f8a3a3422580da8dcb0304016468789be010a33dc389129d165e68184db1a0115c609797fe8643031402141679c663032062c4df1a05010e021851f0ae2250c4a6858f018a20cc4a985ad07d617244228847109a49ec93f8783269e17cc43297bd117618f40b3896718865d0ca90867b0d0e165a0b3c58f11765ef431e85ad0b92211493d934f108e49fc28f815702ce25dc63997432a4219ac37286cf0e8e5fb20b3c58f11765ef431e83eb0b5a1724422927b03f6059c42687830be64d3c423927f03a6147c1e497432a4219ec34386cf0e0e21d4190870104261fba432c3eb0b1e16b42e4884d0f0617cc422927b269e211c93f8c7918b6312c19187c32a4221945f249538b1e2dec5c283ed0b5617243e18847109a2d7493f878301b25d0c2f9867713de2dca419ca8714a20fb42d597bd2efe17244228847109a49ec93f878303f6019400640c58b1e031441985ad07d617244228847109a49ec3d1927f0f0607ec2f98965160e2c044a987c32a420c8c4328aec9067163c5bd8b8515ae0fb42d587c310663a5c2e48b5d05fe2dcc3cdc95d108d03165438a5107d616b453e88b11476163445d85c92efe2114423884d24f61e8c3c181fb24ce5ecc21b811900ca357401c80c50f35253662f89438b1e12c44a68571008625ec4a14965878e499c0d58f3092870fa44a18bc0929b163c2b8894c80e301c41cf45718ae225942d683eb12fa163c2e48845108e213493d927f0f0607ec0b2897f1b4e17cc4678c511b46310a4bfc5ad0b1e1724423927f119e29f24bec9650ae2163c4bdc5ad0b9221344b7c78309f525b62d68305011a338a4b4c119000d25960218bb900862df44b1857087630fa41d84963860a0fa44604943860a2306340806690730a1c14484be8ae3010c2c7857118ba29ec5bb85ad0b92211493d934f189a16b480085e5072231040fd81651b451ea62f28a8a8e232a9c9a78cce8ae3163c021855d0b92211493d8571174e0fd40fd8d0302ca17946d18ca08ae3163c021855d0b92211493d857115511bb656e8e5b171115c6668934f174d15762d68ba68a83045489394bf2195130e55387c314d1111e2c6858b15750cd613f87a8832f0c5c47b40439286010c0cb833518f2163c53e83ed0b56172442687830be6371c62186ed18a10cd61f48ab91a7620cc2d5858f05fe0c042e48c21108e213493f87832e8654842f986770dbe359465a4197808631c4021894307d2065c61082cd8b1e5fe20cbc40d0e72010c4a181d7117e2ae40cb83e10f764fec0f480272c9e063c22388a500a60c5c47c4197917e0fa42de858f167e3a5c2618cb51a6a13a438980270a72194ca0489ee8087250c0cb82cd0a82010c5ee8c810b561f0a021c3e900860cd22a0c2cd1286065c2ae8a7f17ba578c44787bb0f06593c46085408abb0b344a181970aba) (ReplayFast.packedGroup 6 0x55c61483c510b9055e021800d043a06544e1837300e200ac2d5836d078a12b45b3815709ae23fc611436d801a06544e1804300560dcc10e807119c62ad45dc42e387125fe45fe41998c320e0a038c02b033201c41668c2880e316ac2e087690d260644256871b005606645dc807105fe10643fd880324f649dc4119265280e582c47f816501be1a648ac825704b20b8c69a927b24ca059427485df2c820db49f28675089653a439740718b56064438887270ff6200c41188ff00e121760cc8bc119d60ede2d685dc84730e2c4dc419987da0fac5e041918e36100c0ea83df076e0c8c38694db033220240ad819105ce5a7411c802d06aa0a2c1a4407180e234d2388c5ab0e3600ac5c6858f135a36ac47f8cb700e221721b9c0430056010c0ca89c3001a0a1406c83e1061a0b0433b89b70486163c748837307124ad464944ad878a0f0c5f6424387ce0fac5cc4155a50614e428981550959082e2c79801199d0656021800d1386232420480f127ea082c0b2818f032a271c5918389139a267c57a82430e2127365918285061a085c179823d256a1ffc58949c7808623244e1800d01e24fd44e389cd07ce338a4e6c5911389271e20480f1041606540c7816527ea0a14186821705e608f495a8cb50ffe338a4e2d7f9184123264e1800d167e2ee40d5c3c70b2216b41f588c90b8e0e0c0d582aa938708740068d02937b396c64f49b98712324a4d6d6dd1089267e1e283c715e91c46b628bfd060e106a26bc845109a49ec3c187111c32267a10ec00d1572010c015800d043a010c21c800d1772163c2d580430626003459f84d7135a338c9a781690f5e52641ea927f2da926b6b6e82e111064a9c61044d78b56172426b884727b630824cfcb67269e2ff24cdcc932cb22c8a4b5cae11cb62e32050c0a115e907c6342830703e1182e1c4860a922f17f4588400d801a16f415c80428c6f1e8c4b541f1878a5de41cc82d2801b00340f88a5a8987097c086400d83e200344568e530c6e130a3d4ca391c322902261c58d0b5a1724423927f1156130a31bc043061a16340f8800d1ca616b42e4884724fe22b47b786a110961ea41ee88ab0c6d1ea672988ad0b1a16b42e4884724fe22ac3d4400d922e16b40f8858d001a2ac46eb897f908e49fc455400d83e2394c0f8800d122f07c45648e5313362114021884724fe0ff4189970f050a16b448b87c312fd266e2d6858d1ca61722006c51f0b1a003231bd2c3148100361fc88930b5a1724422927b2d7201944268783108e49fc99e800d155114261f697fa83e318dc2c6804303e226e4284899b135a137c2e585531ede2e6c350884b07ce267a425c3e101b20c3495c884b0d1926ee1838b6090970f8414280d92e6d066e74688cb1096066a4dcc1f10c6e010c4cd8509135a3dbc34c84df07924a0418389b716d1267e5b48bc30d16055c1b98b8e93371634423927f115614260f8899e828b05540a284ff81d603bc01641f18b5a375c0f885ad0c6e010c422884d24f61e0c9a784ff07d638642f98bff0b5a211493d934f050a036418692b5192913fe0f885090b5a266c42241f18b5a375c0f88043108a49ec27f92648657100c0ea83e1050a0364186832b0d292126188824b01565b8a0f8c5ad0c6e14240218dd71372211c93f85ad03aa03140f88255109126e62d68157136526de1f0828501b20c3495c97370d1a19b4b8e49b38bca32824ced27f03e321b460640718806168c93d92772e1e26741d2828b04ae086403881f089ff059427f49ab965e26a64238997a4fe17f24a8d5e315e118de2848043132e26a44d589ad1ede1c4c34c80311bae158c571895109be222c44687810d02172c3bf92670d8a18dc27b49ad92f6375a4d5c55d1bad26a64cb884724fe25424d1c10d015613924cfc509174d265e28485ad1bae1634423927f115617f459748c9878e265c4648f310f4206cc6e246ed8f462b74a4086ec933749ec9a78cd090bb0f243fd885d03663cc24cbd267078e23240dc8f30932338645774509808610e4284497d851a1a924a9c3db2d764e741cf492f874646d246fc845108e49ec3d1934f12d5142602188ad0626142446f8aeb0b56137c8008f9d0a82561c56a48df915a16b446f87b924f64d3c49796dd12162bfa497c90b15e1237e2d688ad07fa0a14ac388df0bca2c7246fc5ad2e1e1ee64228dd68a1322b446a88df0f7214245b847b991be22b4ac389370b5626443dc8b9691bf0f5472647a789be4d2a022c113022a011406e46198aa634d22abc3db06320364bbd95950aae245c1d692b48aaf2f3c5cb881d17450b4e71980cb2d1d03ce1e9868b1c66032c3d087a72cb61fbc3ea95708143396c5f64043814203cc10e8042814303cc638858f01e61a741fb87490d56010c169933b267a210c7298bb907fe16f41038619031e1a3c05083b59f5a06ec87b42d387ee1d2435580f300862ae42fd869d0962226c99d949910861ecc0d981b105a6501a12dcc431cb62c1a10ec8ad1a7503ce26f80f2841f46dc0f44159abc62dc2079c04302b20f6c10788df16fa0ffc2de861901d2081c3dd83b5043a063c06a8fe5265e245c18c81030d2603ca0acc0430636010c46f820f16fa22b4355855707fe16f4103861901d20874050964f08e2096c0ac8c7b0aa628ec543850987aa107a0acd13721be)) (q (ReplayFast.packedGroup 6 0x76c5d2855387da07b4ba186b52675076e0cd81590e5e211493b85fb16f6211c93f886d16ce0f846d881db17310cfe0ac85ab00862ef41fc833f1a0e0f2425397f90bba31d4612971f19cd0cfe021815903562ef42568ce7033e60040b487ad0aa652643598d3d20f65dec34941ab8b1e05640d5833f03361cbc422884724ee1e8c93f8db112d64a9c5cc82a116cd06ae2c785ab02b2010c5a18bbd07aa234c0d58d3d1a0e17ac72d9669197204a43c5819f278117ae2d587a10f461eac93b8847111e582cb6a85c8843b36c40b6821c8b97225c3be92ae8aaf0fdcbf787f70df61bf426b4501937a2cb219fcb4703362b82124cb4f1c6630c20b3c167165d08662fa860d01d209242808219074603541cf833f2b610c263d087a506121fca1dec68f07790c2e3d9889b0ea5056602181590616155c71c85bf057217aa2abc30b008616342ab85ca8e5f16a47064703878a137c1838fb48c330f8406c873e886b10340eb8739050a4ffc18680f10fea25cc21a82f28bd7258c63e45cb8f322332185c6190b9617ac2c685a90a9a0c2c2e34619808617ac687423384660b922f5ce2f02b1172e2f587030e5e172c1ee81590086036430c873fa7f6526c6b6820d03d1186602180d91e265e942c686190b52171c423927f0b1a1a0439f86df032d172e2f587030e5e056402185cb03434fec18b840d03ae1ce43cf828501e206823cfc3dd10ce1bb6114952504e1172e1ee858d00861e7c1868619018a15342e588470a9a2154c0086ec90ab4b0c58f479f8b1a18642d4854d0b8e211c93f879e8c33163426f86188e5f5a1c0ac47038bd60564021872f0e06343c2c685a90a9a171c423927f041e3344c0097071711083e06c83e127f65dec6b6820e8e970f64acd4569863215a22f5c74b0bd6010c687858d0a9a16a42e3884724fe0c8c1ee82290d0240dc39f47bfa4fe1e8c784479f8b1a17f4582819515b91d2e3df85ea8e07343c2c6854d0b52171c423927f0e0517ae0ac80430bd616a44d9872fae4e0562381d707122d17aeb958d0e88471d94211436b81b20c5c11492b513fa0a1c1b8809704a2570a0acc36b0086353c0ac858d0aaf16a42a6897f0b8d14c637f8bfe89af1dd42f544c1845220d21b5c5ab119a0562185c84724fe0daa184c829098100fe184803f14490a861ee8a00853316a42f2421d8dfe14c20edc30b2b2905660ed82991a26010c0ac85e31a9e16a42a684df269630c20acc04308725f442c6821d09be0a842a685c3108e49fc4a781950aae0562150cbd30e0633f210ec3db0cae135cbe884df0b1a0a842a685c3108e49fc0acc58d043a0562150c4df2fa21f0c61d42998b1a010c2d582a10532137c687854d0b86211493b82e28c332eac3818cd485330a842d581db0b1a010c14c80c51a1e15342e18845108e49dc93f85fb18be03c4195836a8533163414c86188e4f0c44125874b2ecd186626f85ab0b1a2eac1fc93391bae12c4449933d0df2211463180df0d3249ecb5c81652dc9178e1ff89088543076c1ed85ab0b1a010c15085e309be375c258884524ee18646d892d518a5186626f858d09620f6c96a8c7c8bc716ac2c6865706da137c2588f9d17b90db618980f106d90a862d5858d0542137c6eb84b1108a49ec93b85e3033636c421c8b748bc7137c2c684b10b56010c21c8c57269e2e02150c3db0086135c2d584df0b1a12c432b82a103363e745ae44ad863627aa150c4df0b1a178a0edc2a103b612b20d0cf3d034112b62568b4e83b70a840ed86190b1a16a42a689ab0b8d1c9693b83728c33153402185c10c321c9418980f11c3a4cdc6b68f2501ba268c02247258b1a16a42e3884524ee17ec388cdb118a518662d4854d095a186418995510bca2c5230cc58d0b52171c2efc84524ee17ec58444ad8b1a16a42a689a90b8d0a860218d4f03b6075c2c680430b560a8459984df02f217242588c11108e318c18687a3081203c415c8e1d050a396c2bc82f30e4a3292150c0430b56163426f8dd70962211c3d18c7d266e30b47198b4a83b7163402197d103b60a842a685c7095a211c4cb8b36895b1534be8858d0b8e211c93f84ad131616342a685c7032a237c99b894e895b1634be8854d0b8e211c3d184ad12ce137c18c955112d912b62c6854d0b8e211c93f8e2907223b0a150d7d10b1a34745ac8bd31bae05e44228847187649ec3d18319269e396c67e95511995076e021858d054212b402197d10b1a137c258854d0b1a170c4229277108e49fc0cd85df0bfa076a2efc58d0b86211c93f85df062655442a08ec28bbf21543df896489af0c4caca44ad80865f4449b8b4a877b081431f810c86db101494282030ad60db21b9cdb116490db62fa860d031a0e7c43f810d008e07aa1b5d5e318190b8e6d88cd08543343c14cc19b174d08760ca894c83b7066c6d88ada83370fe471441998b52353a0cac3f51c5106461f68157079251bc1b582992065055e3fd82a10f3d010e00680431571055612a83bd03b501c61f683e719d5010e4e18195001a010c015837300e23dbc1e486a110ee055412181570b1e0b8c0cc41578e2616ec39c81d50b46066a0aac877032205540ab83eb177622fc5c641578b1e0f240ab838b0331055ebfc8bec82ab1c4c7b785bb09d2168c161815480e30dcc02181950056270c10e800d00e2) (q (ReplayFast.packedGroup 6 0x1be441927b00de299c76587632c5e29c2037d5af0792223c3c1979d111a1e04441927b05b60784094840b0b6e1d8cb17806f0eba1a84123943505be5c141c28d79153d0b7e5448ecb15250b6e51f8ecb0ec658bc52441db8ec64d4470f85a103b5090e0ea83e1115d08fe3b1962e841f1c4c23440c98192083c5698ab115820f24761888f0f0613ec543823f07d655a4531423f8b325fe4ad78a74841f2aa40648ab907920fb42cc86811d865fe46f5888305fe0c1493b8191041e090c015823e84870fb42cc97f907923b0c44186811bd60bfc182820f048656bc533820d149d090e530820d1545083e0c882432dba2984ad78a4e83232a14ad78a6481932b240c880c9155e2a9c52085fd11aa220c5349277041e295cab4964f14f6556c556420fa4ee4c24b078a7a81930fb41e480c9157e290c2ce97f914d6083c52c95692c9e29f455e85af0a0d083e1e485b30a0e5c7c53e40c987920fb42cc86811d865fe46f58883111a223c17f83050f021e0c12180c9146e1ea4b8f8a3a819316644ba81e10192083a121ca7f2ad203c45128a72841f49ec10796dd14b5083e52888b12d7225a4a034191957206441078ad31562293455283e70b361a046f59569060a2a1a107c1910b321a041078242847f0b6c6d8823f15450b6e56795691505090e5258a412ad20fb46f583051475083e2fe888f0f06083c54c8aa309f608feab48a78841f2aa42fe888f0f06083c34089750186235427d823f14e62a141ee84c0847f55a453f420f9552082e36c84fb152a55a453b41918322082c52b8a63146e1a041f6859b11aa37ac4ba8789149e0bfc18280c327664b6c528420b8416083c5528a3f15321a041fc859b0bfa23546f589751b82299c17f80c325b629e2107c20f159108e696085fc8417082c54e820f955208362cc83c928de22aa105cab1149a20cc42880fa83232afc5538ac114862a6c52c859d03220f542d995a914d6141ca378abd14fa5d0ca9086770dbe0c341058d65151d082eb8283850d5e2aea0edc5bf081a1ce41cb41ab90da2f6a031c0a100c600fc0ac80430356076c10580bb87be1ce420685bf0c324fecb1c949b1e4a35b4511898f06e202ec9a883571e2d082e10685a90a9a082c121820f0712036a107cb990b1e38a2106cce71a0e2ef401983c9076d076e0ed858f03560834397884d0f06211c93f87a3014205646e38b2d13ce40cc061867713de0e42106c15900c606ac0ed858f0e5e211c93f87a30142333c5918cb124ce1b7c094835904524a9c5fe41ab81425a1c01f40a180c600fc02180a10b7e06ac10793fb05720594031803f0e920564021857f041a16a42a68d0304720c8406d420d9406339c65c8d07184a31d42c7838707de3a4425087ff06021a2433e86e3047e1b4c3f141ab8b1e00fc031815903561cbc423884d0f461e0c71785011b8e266a0d5c04302b2018c050803f19ce2d0c65c9659025e1e8c3fe8dc71a0e1d94a4d93fb20d235b410640a180c6010c0cf803f02b206ac2a682df067e0284105824304720b6a19fc16d02d62e6216fcc93135e2e3216dc54d0b520f0c2c783828417082c5d241ab99ce2ef465c83cf02d20e1c2d686011a0e02863b2908080c700fc03180a10356054e9fd85f5293606341cf81530d1d06ae16d80a100c600fc0ac80430e2a3c5c34c833f0432163c3978845108e21343eb927f0f0620ec2df82b92936037c16f81aa8837163cba1433f997208642b08d3c85b700fcb4580a084b71be416d40a18b1e010c0ac803f00c634dc30e872f108e213493f878310da02845d28b6709f626dc5bd40a18e5e211493d81592f9a340a031c03f0e720564021858f014234dc3978845108e213493d927f0f060cfc59697cd15c2075c031886d09f62bd43fa8b0680c7163c397884724fe32c436f97430cee211493d97cd15c221343c187a3162622fc1c585f31682106c1f495810e2a0bfc12d8f1729720b944368af52bde018a19fc58f0086056401f80a11a6e1cbc19f884724fe0a841c8884724fe21343c192a709f61c543a38bda872321b4605433f8b1e010c0ac8d370e5e211c3d18e5b1969065638a8f17136a195419181d7080e1ce422b40a1807e5a2c2c7804302b234dc397884724fe028419f8ae110da065457a9587160d0cfe19183d70e5e36ec42340a18b1e010c0ac8d370e5e211c93f87a312d638a40ca839104b60cfc0f180c310da1d1431080a0867f00fc0ac886d2e562bd201fc159007e34ea0edc159033506ae639884f1885066e0218d36807f163c0cd8159008634dc2a6872f108a211c93b927f1b6206ac0ed833f02b21cbc42292770a9a211c93f85fb10da154c605803f18b9076e0d5804302b2066c69b872f108a49dc6d8884724fe076c43685e317f9076e0d58159008634dc397884724fe211493b85fb10da195c21c8bda8357010c0ac819b1a6e1cbc42292771b62211c93f854d0356076c19fc553199d076e93f87a303ae17ec4368553165a140462e8c0b06461fd41ee80490f7d06ae02181591a6e1cbc42292771b62211c93f87a303562c8c4f392a7206617ec0618bfd0cee1f2462841ab82b2010c0cd8d3702b21cbc423927f108a49dc0eb85fb10da06ac1eb8a0115ea095458341aba4fe056443687a301424cdc12d419b8b1e05640d5833f0a9a066c397884724fe) (ReplayFast.packedGroup 6 0x16a41e383052691262e5a585451691253e4a7898b024e263c5a7898d08ad263e20885c10ed254423aec6770eb9263606880d705d2071c0e580950e5d115e18b84569317129c0218063158238e4568497f80862b124b6c5ab078e141a4b3c0a72525253e4a78967024f4a74b0380d5019e049a4b3c97f186225fc4b383c90a0d0816102814d12d925fe1e483e912fe2d3c2c897f892ff16ac283496d840a061404e81c4929f0fa403184a7129d25ae4c6841a92cf16ac61848318dfe36c44188d8892332bfc6d88af08e6f08a448c47318e1e5b62193c6f52e9e568439b8731064e5b0a4b2c84712aa4d1a4a7c2cd14e925362c88a04924b4efc02680470219247e07880a72c761394334891b0e651c761e5827f07ea55d44a3457b87d63aea075c24b08061c5438e97672c4a15ec1bd82e501d603bc0918667006e00b200cc5bb1ede1c4c35188cb0031245e2d981770dfe56da484c27904e2199cbad4755814e060c0e1813d028e1d5247fc77b05e923de2ce81570f125bacbe948eb879e5cf23a6c3eb265a1fec3fe927b03fa10bc0fd433787d60cce2ce97f8854709fc34182a306660a5c3a642a3abf60cdcb5382a29163234c45848df802e004c0d248db8206526a03ac31b00e9234e46988db06e1234e2438493092a3f4a03ac31700e9232682e904d03623e3245dcfe92f2212047ed48b19fa23f9a03acf8300ea225c87a8cc30716344244cc0810339225e18b869290bb04749c2485581ae3c6a41cc8390b0d0de60c3837890a305f477c437982fa085a102d649064a1a3a093c2e90ada15ac1038205075603b43478379024d1efeb2581830bea1efa415c0eb2ca11f4e19481412b61008613f83030042037c752882b0fa520de26c810e906b593404084b290571364b13481987a258423a6c3032a45096e93b87d70fde096c3a6439191fa0a36078831104960e44bb384a5051a4b3a402c46f0e651fd63a78d4d0dfe33c23f1c5b32dd11f662d88d4c8f930e2436645678ace0a1c39747178e2e59223dfc0e9014e1cbc0e1420d8d56496a09fc3c9070a157c6f040759a72344403a87490ed201bc09f820d0f7e0e3c5e347bf8d263e0c3df831123991efe1838c2e841b01d43a48769041a0c5c3408c7f0e920c143be88372399182606c868f0c120604475420d8f7e01d209fc07500de04fc3df8243041a33c23e0c3e10fda03640f4873f027a13fa3dfc7490ed25ce20f5c14703d504fe03a85b307925dc463f4099813204fc45d47b187925dc23a9c5b307ee05dc37f8753273e22641ce87d88d9b0fb440242a5854a1b3410f945c8f3f1734272477d8d3a0c148e7422d8cce08b413d407580ea34423bad62d02961e1203ac06f0efa1a0403a475d862e029c3cf407580ea35421c7ce1d01e205ec0c082170e7d090e186824b2eaa1dd4512420b8b3256f203ac07511fa08cc1058f55071e2d32105c3e11b52212c12180d90bfe54ec0f4407580ea082c5e34345880e5cb2105c31729364fec9f8886701da03a40bd875c80eb01d43d8830507921664761888d0f020d143df8b0d2cd2279c10590f48f7f3164bbd83e11b52036464297450f8231221a2c0a7062e101c38a96af068a2c3430396688f630c5c871479f846e3aa21a2c3171c0a0f8406c856b05824d7c3b0407587d60c5c1e48ec3111222343ef87810f620c143cf80750d1a0a241a28b0d2cd2279c3c4820b8252030c1059744868b31641e4977b1b521d6464297451892087c1a2479f814e0c5c20387152d5e1e7c586966913ce04a406185cd2ba11ec62cc87a987d637aa3cfce050ad650243b0477d985e1df4183879e8f4b0254016479f9f061a4c18890e284671c54bb680a706225d9c125975504e220642bd80eb046600b23c5c0c32c0d1df663f83e90b3202e23bac0ef01d61d76051802c81330c3414280988e8f19a4272473f814e0c44086472f827e0534016459b82ca56921c7c59b1aa21a046f589750f120bfc18280c318fe115c0538cc3070a33c4b33824b2e3a199c1c740b9aff230ba04cc09901711bb61ea86e92d964b14b4a42159826032c59a4213842608543f746d3946e05dc51f46af87aa0f4c51c40118eea0042310c68b0c42578a316d6292bc501ae047833d00d5188676b888a8c3b16bcbb8460d910a1fec3eb87e10c59076e4c281da8be71f5ca4d80df2771178606e810e8bbb1a7474e45db860a0c0c5344561833e425a2a9ca790dfe2a0a28bc5b92aed14062cf851689831ba4415446987aa364a22bc229256a23dc4f889fc83df0f7c7568143073e07ba1dbc6ff0f610d163748344832316640c8439786020e1418f85da86173b2c34e830a84a7094c3b04391862236121c1c3850bc10dc68fa9231091e3fa21adc5b30a0d0d5e98793d12f0d0c865208aab02722a2a16fc65327ca0bda037c06f158d0b6e341914680df558c037420b87ba0c5c11492b513de23e41d9835a80df2b1c0378ab8819304643ad406f81922614037419186020fa4709406f81922aa42cc85b707923b0c446888f0f021e0c27d806f032229e452883e70416103443384192ff6081c17f8a651c3e0f743764191aad229541f396c52ff64ecc52783dd045256bc41a94e1146d01be447878309f622343c083c907d6386420c82ff00de29e453281910db228ec48f8a7703c2030c11481291249)))) (q (q (ReplayFast.packedGroup 6 0x16b459f8d3b0fd634d23f3c5eb03c11e9601f8bb88c5f22444364581813a1e92222c445039514ee13f83030fce21b2154c88311161fbc3ea831d28020aa227cc0631579134e975853a88af0f5443542b38b5a171c426878311ca0fd457b82b31861019e22b8327007e26bc1fa806709a60c144d9858111822d0a269c5ad1a0e24dc599406787ea16b4269830509f236a43ca806689f3018c2c7862f1579134e68387cb0b1e137c6d496071b321a0460880c31a2a09fc18183d32696134c27c96988b030c141fa83c70b02239c20c84df09c204a43fd882f1a4926ce0318a49157a137c2c049af9756258c5de496580c6297a4aaced324c923ce054859a91d30f1c4738e45083204a442187fb105f02a493d88f30391115e193803f105e115c47485ad060a0fa44aa82931c7a137c4d489f70e9925562c783c91f6a137c4e248e989a2010a22bc30507d2115a43ec4df177120be01f8ba7008613442d68b2f126e340a3f5c86f2c1d166e441888d24f61e040fd859b2cd1177634183d30bb91d762c883f50b5a0aac74785c700ca0384423927f0eb91f2e0318aac8f230cdc3a6475da54e0ea222bc8c117710e36182830316c50d9e0b281290f210c9e0698c44864b15444ce40d38f7a00fc0698325064e0f5c1b38b7d1b520c6458487b50f5e3bf21b3c327170a16b46d48b0f07aa115a193c3270b5a0d9c3e5838d12ce1d745ef47cb8b5a0d9c1c683f907aa163c3e585eb2cd204a443e85cd24f62f64422882e8f9716b41b3838d0ebb0fe41ea85ad0b1e4a9c2f588832cd249ec094887c871b2f9448792a718de22346cd85cc86cf16b45848149071a0d9c20dc5cd10850e365f2890b18f10d9e2d6858f0b92211493d8ef2864f2d745c283d30b5640045bd4325ad0e034e3de803f135e1fac62f80d3064a106c6d483670b5a0f241ee858f0b821da4584838d064e321c219c1ed08661d3e35d86c11d390e361c6896488371fac62f83250b5a0f2422b87bd135e317c19283c928de1d7420d4457a00231e21b3c3671b5216b41e483dd0b1e17043b489c71612255443784611402151420c88470b920e344e18c8a871b5bec334887086cf36a41c685ad07920f744aa886f08c21544bce841905fe1ed43d7926506ce1d3c63780a70cd23aa21c6c5ad0792163c587886928de07b42e486c108350c963f5803f0f7a26bc62f80d3170a0c943e58b7e864b16ac6d48ad7071a21bc2a2855111022e045bc86f9064a115a3f5c03f0f7a26bc5be8c5f136623a43f587cb18a91fae01f8b7d18be1fac1f583c90b5a163c80089c11d9631d23f5c7130f7a00fc4d78b7d18be26cc3f548e9936623a44e349b387d616b42c789b31b45271e1e485ad12cb400462848e987d616b42c788e912ca1514bc649658792400463a48e98e2623a222bd4cf042e115a474c35f0fd70fac2d6858f138249940b2853f25d61e1605395c2871b0f241ee858f12ca14b214ac1490f0a581a06dc3eb079216b40e9858f0a8a21949e180db05562114423817702e249fc1c68cb108361fac370829511d1270e35d960a937b0fac16649af807e26ba4d9c165138207ea4d7cb7d18be0fac2c797f917b926ae2c883eb0b5a2114423927b0f4649940fe92672f6604dc0968006933f04a4473499d8b1e21b4270959c92ab0f741e485ad0b1e171c9e18955108d032603280c903c121f676981fa851f0a3c0ad443b89be10ea3dec06314fd10ee0bb87ac88570c1c57640a18b1e10ea01fc0a1007e10ac62281270f7e081462f83ff0f7a49c418c8b0918fa2f74629974d190116963d5888f10d910ae01f842b14ee0564621442b807e26bcb43803f0142317a05dd3fb02f616fc206963929361ce40eb857f0eca4d34215838110fa1694ae3403f807e38bc05d403f807e331405d803f2de60fdc5f789ab19690b7618d96f48483090416e40bb807e0284650403f807e267c05d40098012527c78b40bb807e02844d9968715525a1c02180bb1a1e2cbc6f9899d108d26ce0ca8867062e26ca4dcd00114d526ce11482730fd23e2411b403f814200fc34f89b31a2526de2a28d0c936717043b489b293570c0c4d549b3840a259c3558d0f1a1a1a742a29250807f028401f49ad9572578c536498d94d20fdc2ed89aa92d71514523403f807e2aa434fc3ff12ed155eb278d0e834315342a28acc82370fdc13f83d10b2207446d0933b2fde057c4228847109a1a7c37f86890fde1e8c27e855702360782050c1a1188a0684050896b131a4fec0bd840d0b7e58e46f18cb5162a3304304839f09be16a45f7962d2696151465f498d834202844b58de3196a16441f4898d198118263088e050fda04f42b7860889af046c26b40a18342028454849ab8b561a7434292d292d706842538cc4832703b40c9494d8f4649fc4b541a1834226ac4d68127133e253458449ad935626b44d780bb00c628ea4d7c03f14fd26b64d583c700c629f471a8a8293570814021494d8f7e5f8435584110b821da48a58a1d0b52259c63d854530162534423927f0d6a106a4d4c4df167d268e04f8116929f16ac5a741a1929e06844cfd3fb293603a4174809d081a16fcb1c899b8e5e07320d0c99b008606540d0499b808602ec031899b148902ee0a980ba933710442ed858f07d20f1c20c87fd24fe22acbfc8a6a931f16a4562498d89be) (q (ReplayFast.packedGroup 6 0x307a325c3d501ea16b4032858f058e581460a8945181e17ac3f3845703c604dc096856881eb019457b80650b1e0b1c1988067034e03d41ca8c2b00ce0fac1ea85ad08ae11842a2855124ca10640b2863d108e17243698c1d0d8202a42cd90328c7b0f543d1927f2af207821cac3eb07aa16b40e985c72c7e0aac42387a309fa26ac06440f580ca58146064065849e0e543259605174e163c15480670b522f1431e80f5173500462d685c7108e21140e982ab1d1e13f43f7806500211a8e38687131ede1a8c35082e50de65ac4399464b872a13462c784d0872b093c1ca8ae3072a093c32586af0c4a2f3c44796050f0614245d446af849e0e5432585452c0a1abcbe88bab08c21dacbfd46af80ce5814127863d12f611844a18ba68c972f0c2a28551178a18045d943958d5e192c2c7960517d60e5459b46afac0a163c5f586ae8c97581432583371a19192e03385450aa2192c31e83371a1d192e2d692a7066e192c68083f111e51b4e3898f6f0c0214fc351846b03951abe68685450aa234043008d0e8cd720cc20c463d8e362092300c70d0e263dbc33282e48ad35ae400394068acb36844328af88a5305dc30044bb80f25aaa185c5ad12f5093e03385c10812591c47e88e31c3a06040538311049e4bc40e6872f1056529c48f42fd8616097413582fd0e161cca185c2f905e61a8413082470e650b161a782c484ab162c43284e728d905564a88b2280cf019c198807b061a05542b48067066201ec186806307ba0a1412a80430b1e394c4c785c9108a211c93d899524fe163c0218529061612ec9328ecb0aca1b4a2b4c0670662561c03d45658bfa2a6a294d2c3149112ee4558a5888032704765430b8ad2290496187ae83432af4af18a708277068440d40b583a6171c422927b108e0fe499d8d95280e5ae427e866b0c7a1bec2948709297a02d425d406784aa019c03187990b52163c357856507d60f24bfc89b880cf5a1c09d8df704aa1e642d486af066201ec1fe8063061656a42008323292221144328066880316a4200890b14cd1abe0318a591216293a09dc25500c65a1c02197d10d5e04ec15884df15811abe52c8a3702f2293a325c86d111e192c66843958b1e0fe4bfc8b2e82770f5c357813b14e228e4ad4839514cd04ee198807b07fa21b4341888324fe057c93d927702765ae46de852706265a8455047e78b1e0f543f344f980c6010c20084f892cb2d54ad48b26928720ccbfd48919536578c533479980c6010c4b28abd14e216b4485462b8b521e622a1c04906a913be2c8858d148506662d58198886b07c45384255866201ec18882548563018c4a18a7484ab0cc403d88910812075c14283dd052203c42a1862b01ae0954021843505e61954352873d28ee4ffc27782b09123018c02188909287018c3e18ac0849f093c33182789123263c448488188fe48722a6d2c1110112960788409094a0bcc324897c859b170448281a10a8a15341f682cc92630bdc17986490ef5196632c873491cf299c6d88a7491b30f442c881e08eb74bb43ad82f6918318fc4fe489180c6163c72985c9108e21ae93f89ac8f6b46f43da86b50d72490a3dad2490d7e49123adc2f325924b1c329877a82b30c3414283dd1db50026040800880f700fc193800d00f6018cb4385a902b20fec191886b112213d43da83f50eb616a41eb8dd7158204ec5008a449123163c44883d7118204ec4998a0112d5230646c8a4d03421d72448c5a914c628dc52e886f2ab521ae0ac8dc30cae163c185893311ae151455d430b8b522b040d087a714e905662d481590f6a0c2c1ea900108011ed653188d714b105666fb858f02b221942a288450f6a49dcaad8a6285a70f44169475b908a211c93d94910f4607ec77288d9149a05d40b8875a82b3056452e47b587ea16a42e382ab108a05dc93b955b154918964368b6a81430fa418088e50c4a507a03dc00d064e00fc0318aa900f602843da482f8cd209ea050c1d307d216a418280a10a8a163c1e484fb138223043fe8ee503f61e8c27e80c914851ed62d48a37078e400452c407b955237dc03d87b50fd7151456147b5860a028203dc3e90b52163c52e8305079201ea2b4ca571d962a62166c2cd14dd15965348f9d09be2a9a185ca4d061628fa258caa7131a2ac2200ca9b2b522b020acca9f2b522b32033c0631bae2aea006c327007e019c0068bc50fd605641eb831924e20eac200974f1b5216b42588dd711ae211c3da8b588963163c2d684b11a8624c469e4159978a16b427c815909be235c3408ad10aca10042b48a488fd70c9c01f8067001a2f142d687eb105e1a4c26f88d71bae211c93f890b18761a042fe8401224a2bec93881092c0d20be2d68159121629c23f5c03f064e019c0068bc50fd60f5c612858f0a761e94061960716851fae00684f88f4b0f4413f83f503a64a9c441888b111a1fbc3ea8781063a251cae781e089a316b4154ced10b8d0926af183d30d160aa2006c3270fd6019c3d283d7105e0924b848319001a0fd42d6858d0b82137c6eb8893108a0b3c93d81fb02ca10f40e54249801a13442d688d71bae211c3d18248905f22b403347eb80ce1e94193803f0fd622b446b8aeb07aa25ec80047eb8f4a134400647a580ce010c3d2832712ce22b426887ea89632d1c34e84b12932250c0b289ec8fd7) (ReplayFast.packedGroup 6 0xc261c28dc885672c5c5aa8b2716a20c7c37f93a12b6e0e1411e8b3106262422038c071007e5c1415942ed813a1a3a159c0710b160acc6ed8b4b13520c72159c0710566593c5a58865109a2bdc3c18b0911ca2cba159c071056600fa0abc6e92d0501c62c58c4f014e03c40cc815700e20c941898373022a5b2c26c964280e3055c627819911c603c4053858b00220c2403882ed066a5b2c3d187fd0db233ba176c86505da211c1f683e70c6d01c62c5807105da350c65c8ce70272272a176c3c70b1615144329347108e0bfc3d197b50219055e00882ed189e238c0088157162903ce13f83ef01e502ee9f885c1073602ec597439b807e0e6c57b8b2516120f5e1c28376873700fc5838af505522c8a1cad2771b6233b21c6c3850d990dce6ed833580223302192c54509ce13042a28ddb0332004401f80a71c3a03c4471831302ca045426c832510623252192c01117ee4d2c65e43098612344c1b9855700220c946818c0d10a6334419a8c5e86e7313c6874325807e313c65243098022328409c84e70a8a16a40e883251a063034184956c864b170c4238d03181a1e8cab6431d929e2d3c2a285df0b850bb61ff81d7014e0ae470e80f1062615e40c0817b021a079e0f381cc85672bdc1598a170ff90ace1e58b2f16122c9418083851109055e5a58545129e5e844d485c3108a213493b878302ae0dcc5958b37070a0f9c287418383063be2155c7c51d0103962a280e485530c04ba9424fa8860bb2124c545011506862d48d0e82e316a45a5415f860a10aa05ac04300c6211c93f80b50341055e48c8afa81a716a419240c989ca58ea05ac845108e49dc93f886d11cd0286422884724ee49fc6d8889080cb150cb4b40118b1e00441988065001a00fc06980b5014203242a281570662019405080d3016a09fc008803f00ce53bc10f838d0236023c5d241579752046e1f497f881930284198806501a602d4008800d0b5200fc2e3884d0f0623945d340a1816a00441988065001a00fc06980672d0e259c0508545179e189418186830d3a0fdc1e9849a816b00441988065001a16a401f80b52d0e2d8c1e4900116cd02d6008833100ca00fc5b8801106620194006803f01a6019c4b38b6b0a8a24ca008c067002251ec1988067002205241ef806501a60fd40e9800d019209fc05a854b0a8a3664b0397bf018609240548d2281930044198806700ca0034064854b0a8a3664bdf80a918350326064833100ca034c1fa800d055605940bb8da317fd0326008833100ca003403380b51b320a5421940b58662019c008814900ca034c1fa8ed3055502862d482a88023163c198806501a60fd4033800d0b52093c00882b30a8a028405a870b02ca07ec76487ae816b5fe459840a186620194006854501a6019c2d483d507ea069c38492a680235a1c127833100ca034c00685a900ce069c18e811b06be004405a8b2f01420ec45a340b586620194006854501a609fc1fa85a900ce069c1ea88d50e121d14344867d02ae0f54198806501a60fd40e9800d0b52019c6858d0d0e1605940fd93cf2ffe1ebc37e86fb09fa135c3ed40118b52171c423884d24fe1e0c4728011166e5f6c1e9815f0d1202d2008c5a90b8e211c93f87a3108a0fd415581711d1e038413f83d5127a032406392950dc2004208dc33100ca0034069824f063a046c2a28067034e17043b4874f07aa0e5437a92ef1c0d0e56369815791ca1f3c0ab411b87ea16a415585c702ee21343c188e519b2046c58f431d863a0f5c4cc431d8662019400682b30a8a0f5c127806701a60e54a77974f043e0c7413f83f503a60f4c3f787d1128d0e561eb87a512c90ace1988065001a16a42e388471d92093e198806501a60fd400685a90a3e10041598da30e2a059415581fb0a9649ec3fd8395049e0f244ab424f849e3e146044395936a0f5c3b2842304ca35aa159c40106620194069800d0b52147c1cd82b30a9617043b4856507920e5437a92ef094e307a1cac507072915961278c090dea4bba159c40107360cc403280d3001a16a42e382b3108e21141918af3182a058e0b18a0087370c8c198806700ca003428f83d72e9e191c2b28865072a0e6c57c464787f60f5c1918845108e52445008afe88031abc198806501a60fd400685a90a3e019cb43871b0802191c1e4870b02ca07ec93d87fb12ad10062a285a90a3e093c2008c008e370fd42d482ab0b8e05dc426896f17f11abe1988065001a034c033896707ea147c21986af0e351d3e198806501a60fd400685a900ce2594385816503f649ec3d987fb113623942fd8b368da71b4c66944338a3e10cc1ca471b9266301a064c3d501911c2e05396648e13220c446927b0f021c220abc58f07d616b40ab80c91b891c260fd80c9a4f6074c0fe821301910196033896700c91b4e1f895a902ee227c68c46afab5205dc1ca82aa8c971a045fe406580ce01940a495da8c8f2fe4605843b182111863408c2888671514ad48c00872b30dc2a28c3a849f303c2a28c1081eb375c610406580ca03d41278b6881eb03d42d680650b1e0e5457f960515e60f240f6834115e221a4a3786470b910e5607a85ad00ca163c163833100ce069c1ea864b072a11842198c368c7b1d3c0f6446187d60f542d6858f10de11842a8863d0832211c2e486c10d7640cc3a8859b0152))) (q (ReplayFast.packedGroup 6 0x59406f81cb02260254290418b8296071a06dcef90022017c06d843301ea2e3c0bf818b03120e7caf183b1111e1e0c36c821116e913063b695e282ab052c2748155286d126e40a81ca88d3062c77c43739c4a15441b9888c8867017c4de8bb88857052c731943700a2033c42b88150c050dce411852c81b726f407a80db00be00441b98bbd17261dd4af18033173e223c1c287830a1d0dce2d4890b06e5036e21580db0b1a1c0a06dc42b07d6036c40b97f881b7069c06d8d348857017c5e2805f00222e3c1cd8bc288470f9cbf944018b9a229a1f9d5e3110649ec4aa43d78b1e18f206dc0db073735c4432439791c22df216ec5ad0b22224c2e483f5108e1e8c155415f87f20fd463340f582be164407a805f0aba031416e42ab864e5b2c63041f1823a05820afcb2f01eb057c07a80df002207c42d683eb03fa1ebc93d87fb072e0fac1e382ab08310e5e4088bee83e3017c0f8815e872b05f43e942ab8b2225320afc2ab0b5a03d406f83eb03fa1ecc44d927b0ff600444c883c30db210640af83951c3208cc578439587d610640af82ff164a0e5470c8afe872b582c34c8584871b029c30a42dd8b92211c3d1816682f3136c65640f585ba03d40bc838c818f16b42c885c71266031a0bccc0d0b5a05e46814119807204ac1ca8882818f211493d96b9108e1e8c2c883d111b25f740638119072b49ec0e983f9042615a20c3c18703910e3607a8b2e85bb017c5d380f585ba0e5407a82dd066e0e5207ac3c70b220fac2d685c101ea2114423884d24f61e8c3c1926524ce5ecc20c816507190e564de8af6871b0bfc088c1290186180c272811086e7017c5dc436780be2da219ad27b24ee1ddcb5c432580222fba18ec3850a510c261e38591108a211c93d87a324ca0d9c0f042dd80be0aac0f8cbb903e22da2155c05f15c50aa63d18e7d101907660b081d927690a2e3b2912a82cf059c68141ab863e0e149d041558296168c9e385150de250a2079c46f11dd017e07993fb293603a4174809d081a16fcb1c838100bd03ce0aa80f300be01c40c18ce719fa16ac0d582a882ab05540d585a901e6060c1458ce3055300fc1e7977118a50a2e60388d519d50556079805f0bf2060c59581550e4a220a0d5c8e301e6017c03885c1055233cc66880f30b1e0fb4bfc830881e7017c03881ab051600fc2fc8b4b01e616ac1e782ab184a5dc45f042ab87e616ac0e8803f079e0c7c15595e3110649dc50e875085573b7463a40f383a230ec6a180f319150a2e15c81ab06be017c03885f90b820aa43b482ab05ba1a4c2b585750b1e004419241ab851600fc1e7858f063a36c444a927f0e8a0fcc18f8681007e0f3c02f85f924fe0cd40e887db035609fc6104335ae0e21b457a431d8516017c2fc8b4f1a7630c4159c0cb0a763202145c28b05660d7c02f80710b820aa468942b38b52017c2fc831d007e0acc1c2831f07ce0f242c7833503a21b6447b97d30f12200c61484cd2f050cd657f8b4706ee2c3a18ec05f0822163c2fc80110b820ae414585750ad61a4c3b4831d064b11a48a387fd0db20df218ec3e707922c7457f8b470d160e1418395bc80e3592407680e90436061430180708613060c5ff42dd86be170401582a91a1d0aae0158b4a85170aac18f86ff00be16a42048e1d01e2029c0b281812b6e08f41c0828b06220bca155cdb1113a1e0c1f9835f0a3e00442e0803f05522fbcbfd8ca08553029c078840906265bd43ad8115021a0e9448f94a72c29079e2d4854b13390246053831b26f62422038c4e90e2d01ae1e1838c80bf01c402f93fb02f6526c3478147013a073202fc07101ce017c6158d4700e2017c3aa8d4b10da0e54441405f80e2043c073819900be30b401f85451842137c045405f80e2043c01f80e70332017c0f382ab1a9d017e03580710eaa017c0488cd103d70f6c16e40918a8a162c073819901221bfcbf740918f4e34ea02fc0710eaa043c629806b00e2043c62f83db07fe017c640883102ca024444381470d1d01ae038806b18561d54087803f01ce07ac67a8c8307ae34f20f5c755021e00fc0f58ced06020f0c1c2838d06ee35020f5c3c3190e3154183838c80d701c4073806b185a1d54087803f17fe30c43e28db080d701c43aa810f007e039c03581e7055233ba0f3c10f01ce31f2035c755021e00fc2a284e703ce0c0413f82a919c601ac1bb41e78eaa043c6408c710c5a314a087c2b91c3a03c42b58577030205ec1cf81cf03d600b205dcb371b622c7a038c0711c5e043c05d80711a1a23f401f93f103ce30ac7188d3483cf2f7c62a831d18e5043e5a480bb80e223f401f970500e2526c07493fb05d202746f188fd017501c60c181e7021e01c41848ddb1a8e01c40f38d4b1a6a33b42c883f30dfe36c46c68d6111290c261848d0d007e352c192838519d90c96b2383ab030a59242c88dcf0252584c17681c4861300fc68681d10612355467a8c33072e320a184cd4b19da0ace6d892690db1079e0388b48821f01c40088409189e029c15c8e1d01e2238c0cc857902ca06040bd82b30b22043c1898cbf022a043426c80c30b924b9c406410f8332004465f810f19ea34f46198d150ef20c22087c1d71a1a16440088325066a172426c81e7021d0cd6422884724ee1e8c6d897b31802032c6724325986e33e46a0831d87ce) (q (ReplayFast.packedGroup 6 0x163c0374119864e3122044c293011101ee198807a801b0cc40064063834e018a069c56b0a39017630d805c812b00940e7405f830a3be2026c38f007d00160be80d30b5a00140548089002201340c587b924f65ae40b281ca809b02246104005812a05542e0808900be07fc2d6800509be13941454005811202540268de902322bd460b84e10b92211c93f92950dbe00120ffc69316ce1a043b29146831717945fb41558022022402f8095009a37a40aa85ad0d2604642e0884309ca1724892884508c2448487883351b5a1e54438864a82ab2d7c56a8b6716e20f3420f41198b22163457a40d380be02245b440c790da034c063408982320f442c880890b9a04a42d281e082330254717811907a602540268de9011202a40e5858f02ca05540c5868b2bc63a74441869924f649dc4c485fb01be2c241fe831326164b520c5c095009a37a459f4119809a02546f48b4e800b1d940024089812a38bc04a81550b5a013402f80110636029c08c83c11df2576c0b28129031616440f087a10f4649ec42381f90b92037c044418b809a025405385c100220c6c4848ef900fe576c0a0814f02aa37a459d82a304f6197c331818b25fe11a418d8de909c207fc19283030ab10c960f38b0a8547377c09b8261282622e20ffcef902ca029c2d685c110da079c4418b5924f6506c59583f103fe037c0e3c4e5022905560aa817d9c5e02520aac095002205f405381cb0b9a55941d881551bbe03cc09b417d814e025418d804d1bd2017c00885c107623be4aed807f0252053c0a0817d04f6198c0c592ff10da11a444697d10f02243c46c8ade831713fc064417dabb63be405383b11bbe098409b941311722ec446a8ade826f0984057412da58e08ea08cd2d52aca0c6c053899912123be4aed807f029e05040d292ff11ba17b4755404d823201346154119809a046409681370b5a0c9404a83db25aa05f41e7977117b905f63ee8bda826f013409680951c5630c2096c04d023204b4b828af6825b00445778011127e02540968bf7115a1d945f984290a8a0c4c3ae8326825b16b4437845707aa162c3f38e810bd6501cb5c812d026e001c4f34119809a0d9a048c4450399013602f8095009a38ac04884c90b1e0f6c96a818b0796071c19c8d4a8123013404a81190b9a051c09e80a907b64b5400883f30122013404a858f0232151471583db25aa05f4151839b07961e5450e8e9c873702542e68147027a02a41ed92d500220e6c1f9c09b2836033c971856d0ad6134c1d8c31b12110e6e04a8e2b1a9d0a8e04a804d1c560f6c96a805f10da220c93b8bc90bf62df20bec0a90396059402f8011064e05f44518cc482fb0c9c1818b8d172e0f4c26f95cc8233017c04a804d1c56004404883db25aa046426486930b1e062c1e5817d038e0a8c19cc5dd18f50a8e0e984e107963504643868310da09fc18183f5111e1fdc31782a3011e0ce424691e91d0a474a0e3c4c917762f3cbb88b7e831700441be8cb7198e0c9c26f8ea48233154408c817d8b1e05f42d6818b0b5a17942ee8c6883171794693417d97622edc46b8b78823332ac19388d7196501360be81c7009a062c04a88ad0b1e2d2408c85cd0252169446c43739df2576c0b281292ffd04661e583731a661a0c43687e70bba04644ba43738b5a243a0bec091009a062c04a801106e602a40be43738aa25c1459d41c780be2f0c02f818b012215440e380a9009a0254008817d8b9a072c0bf816100a6055618d882e809b0dcc0c583cb0122017c008898b2e0a163c2d6804d02aa243c69841558a9634a2026c0a90b5a05542e681cb025205940be8161009a07843d087a324f6211c0fc85c901be20da1b9c0951c5e017c0c5809110da220c93b837317962f3c2a5955b1b62071c5bf884917390dce1b985452c062ef21b9cae70a8a2b920c5c05f00222e3c58a85ad10da243c446878111b204a42e68cac81a70cd44414091812a062c21c80d3002212b4ab2831b014e2424aed809111ba02bc13d418b81a6025400885c10636029c77c95db02fe05840268053022e1d1c13d40d38316034c04a805f1c565f443d3418b8022034c02f818b06e61e9c2d48ae72c062f2a0c5c18b06e716b43d3418b972616a43d340d3812a034c2c7818b06e60f6c7158d4325aa177463a4373802202541b9858f07b60e6c7158d4125aa1774639439b8b5a0394045812908350dce2c783db1c5632f496a85dd064d062e02f8011171a2eec5de80e50b5204a4200808a80431a7401040d389a20254717837301a602542c7805f00225f440c581c70b9a02a409481cb02fa0584026886d1106223493b8823177a170c07284d9179e045c740831316fd062e02f818a86e7017c0088b8c81a7025402f801102aa034c0e38e2f0315071e5da8ade83175f444ce40d397262e440698b8a82ab173405496bf0396036e08e81a4812b036c04a8c0c81b7036c04a805f09be15743e140f587f23a3c2938e5e81b7340c04ac0db0b5a23340e380f5012a00445f6858f02aa02a40c58c230dd21284a0d8bfc82ab004404a8bed01b616b407a8155182e0dcc61141c781b6234400883c901b616b404a80f517da309418e839b17fa1dd4611418b8296398c0c594370896033c40a40db86ce025621980f501b60fac2d695e31c360fcc3e1888305fe136493d926503fa) (ReplayFast.packedGroup 6 0x1c18c83d908420f94b7a853302261644185800d005e02a42e681cb025205940fd87af24f61e8c42281df08361722017c00d000e001418c83d92dea14cc185842107ca170496a970b0226164427288430b92224c0ab884701be0aa4193400d800a001c18c853307b24b5435596f50616044c2c88397005e173443e81290b920034423402f8b82108c2729126801b49fc3d183d52066079433b80c32995001e01785ad0226164402680c50b92211c3d18007000a003468696cb01323282003c007015200140068285061a013401785ad0226164406285c9108e1e8c93f92c3282e59a494a83a1056a04a436f81712f8a146420f84490cd25b8c17e873305e219d4123400d809a0034062811307aa013401785ad0b22074404485c905ba2114423927b0f460aac1fa80e101c607ec10983a8801b00340268111018a044c054804d005e16b42c880050b922114423927b0f4649fcb3489e7252a04a406186df2f8a14642258d1302f233443d68ecb02ca3a346874179872a07240c38165005a117c0fc80df01810446026802f022616441fc83f2801b013401785ad0226164400285970b922114423927b104e001c6818d011a1a154422085c519420f7400684e71d96095428186f719a1001e01785ad0226164402685970b92211c93f87a30b82381c94a96690dbe04a428c931d09ca42ec1a18ca080070ea4bd98003000d0136017804d000a05e4186811109b2210c05486691bb25b8c0cc824d096e4bc43898f6f05861cca088c00502f20c34088417987d6044c0bc82ff11d105e60898005022207640d081dd02f200343cd8865125a34a20eed7051a52136c69a41d98222136442180a90cd25b8c25b92ed13424baa088c5ad022616442e0977f0b92037c422884724f61e8c93297b324ce059408841a18b5a044c2c881d9034217220ecc845108e49ec3d1926524ce059409486028343210c05484d9000a0666116882f25ba08ac22a404d805e013426f81ed1a7505e60bc8cb4809b16b4089859106121722017c04d005d016e34e8d12809b0c5c002402f800a00bc1c78ba702260f1c002802f071e01345dc8bc30dda1a048008b8f010a25d4185862b07ba1a8c0619387115d01361e38bb909be1a044679001111a158c185862b0f0213dc7b79267087e0b0cc02402f80b600bc5d3804d10ee258c5be404d82260f1c2c88b7d10fa118a017c005009a526c9fd8de327e2219c07480ed001205ec1748217013a045c01781a109b20e040ee808b1a1900be04e8117005e044c26c8005009a0f342c881a70b8213940cc830508c6437c86390db1f3e16a49bb4199822616440ec85c90b5231f202dc113000a016c198804d174e0f1c11c405b8226001402d8199079a2e9c11cc30b16fa141c5e44199868e0c9a02dc05b00be06640c18113000a01341e686ab03a217043b482d70472342c6678d070d3a55f437f91cf05960b24930904b1326463a11ccd130472044a16bcc6718ba08e611c82e283bb26dc6874199830602a408997e103b210c42d5819919020b5c182899e83b3044c42387a324ce04a42e6405b82260774002805b03b21704272884306950bb6053811683b31c5cb2481d909e20bb21a5c6ab224e0d2c50e854b224110061f4840083b31c5cb2396490b7a01c416b856d0afa13c41d083ad01da076410b974885c70b8c68744318226164400285c909b2045408b80e901ae0ba40e544239772136c5d9441f926e342a20dc0c309b2045a200c3cd108e3bdc42643f3818a4cf41cdc69d18bd0d1e0268b8912da2e5a16bc18503890b5617482d6859f0c143a641718b56164476c4157859e224a089c113000a0c642e0815702e2029c06c811709ca0c6405380d9021a5c2ca6581cb122201e497f96e282e30b540b88331000a044c1ec83192dea14cc1a3839b0b5a0f3c1e5d771169d0e6e5758541120d0b5600281132e162c8c0538005022605c41ec83192dea0d1c570858f079e0e6c34e82d51d3a19dca6580d701a2126c5a1439b863214cc5a742d58d3a0c7c0e9957d122e0b54afe434782ae2c220b8cb15000a044c18c83d908420eac21480a71cae1cb47544157800a4cdc089c00502e218246d4811302ae16b465085e51a05055e5c48ba50aba1792089c171000a0364702858925f61f046d4834707360f0c2e0815709be5dfc7da80df05fe044a0abc3eb18e20c140ab8d34873716b44668cb4868f05c400280d907c207a409492fb0f8236a430480a707960e6c4b1800525f60d1a1e5c32712c62e320b8cb2f079605c42c785ad07860fcc20089a908c510062f28b0687e716b400289a92efe172406f884d0f061b6451285e5164505c62c783cb078610041f98ae31bc605c44d4846320022c1a1f9c3f316111006002838f15c50f2e1e588d1167d0f5e93f88ce83db0f242c785ad03da0f5c21897e687e7129c5a743cb800a013457143b1862e1d621a3cb7f1c4a1ba4072888917021f7ca0d834716e90e6e5bd8bbb01ca0c14ba98bbd28362e62089c10d087a044a1b6c8cf111e1e0c18282a316490d9e182806a84ab151412a433980861f2a10ec5af04390cd62ca84a8864b182430c4095803a0252151c3c3084503ae18880ea821f043c1b6428b9ca601ba0afc3eb02bd056606b815883ff111c03741cf80c613ba0c5c5ad0fc505f62d687d882ab))))) (q (q (q (ReplayFast.packedGroup 6 0x55a422181832bb60c5c77c81f902f6058405196892dfd07c65e481dd87d616c41b9411383b2044c0f89569030607fc44a927f03ba17f45fe836717b507760c1956903ba07feaad871083bb225493f88cf1c4a07740c181f919c907c608983c72ad216bc62297711969044e08981f116d1044e0f881ff0226220c93b8db104862e6a0ffc3ed0b5e07c41cb8751112a49fc089c8cf177104461868403072a56140888257002a044a022d5db008a3be20fcc5b90886060caed83171df204740a78217077907c62d781ed87da0dca0ecc1d9030655a40f68b1916160db45a141ed830655a40f38b1d168e0db458741e78b5e079c1e181ed119e5dc44419623160507b65918367160d079e58987b11601077677d81aa83b32d2c5718b1503b22d3c1db8af704862c92089c09d07010446186828509fe044410b81130059076659f8b1516120f0c2d883ca839f22343c0888b0faa0c1c1e280cb2e4a079419e87008273216c2958030814304e42738e25110622343f98781014255aa0e4ce6d1dbd06863418b60833722c4469819b06e2122c8fd419b892e5ee20ccc0051a59061e1f0845f0c260aea0bcc7ed07c210740f4884110b1026e40a802d013614fc0e5846508d505c61eb87ae82af1654bfc4155a5da09da09fc3e702771ba46f74133ae0e20ea089c40301820bcc17c867104b21a92088c40304ae50c4aeb410f800a330a07ac6830d02308a072c0051a9103860028c2e81bb001467840c7800a2f1a05ac69321c502862ca86e9098a131c30286c6811f1a0c3408c0a8117001463f4089800a354203ec0051a2101ee19b82ce80cf14340a2832a80c70c3caf79594809b01cc0ce404591be07c2021c321005e252201fd3111f6e01f4101402f825e04cc5984011a8e64c44006c07d0219001ea9c8512800b00447178005001a0014033806302aa004400385ad005e0c4c1fe803f151e2a5c21d8dd715125b5c422403f800e16b4031800511da004401784390022001c03180050086290c06382e114d500be002806700c600bc5478a9711ae0c9a017c0070b5a018c00288ed000a018c00385ad021e0554008802f011600fc27c86570bba29aa01fc00500c6001c2d688d7021d00be003800500c6055446b88c30d3a583c2ee9499112a05d41d780f4802300140318aa9000a019c00385ad00c600444668a8e80230014031802f000e00442d683c3007e0c7402280eb1535011600380438b5a1792017c0070b5a018c002802f02aa019c1938a8f07920382017c00500c6001c2d6810f0b5a0f0c03181550516118a008c011000a018c5644011800a018c55481ed000f00140318a5b005e0014033804300c6263c0038313008a0a2c0ff80110b9203944238a3d132e2a3a003c02f009a15fc00280630516001c021898f02aa043c2e4884524ee17ec476404d805e0c6c03d403f8bca066a017c00500c6296c002806700c62a44026802f057215ac70285a711fa0014031828b02aa25fc15885c90142086401f402f80c600140038111000a018c003804d00860f0c01785bf27f61034b1c8155131e0a2c08783e926920bfc06e85da805f00140318007009a010c044802f011e2b42017c5c10ed2001403181550786010c2d4810f07d2176c8759347005e0b32044c04d2ef60222026c00500c6296c00280670086018c05a804d151628f45478a93078e38d2026c00500c60444002804300c601340898a49086a066a089c04d00c60014089829914d6361c0f383851566212454d41138b52018c2f28a42809b03c420480050086018c142830d05e608f40268973131e05943ff85e5144a2a6a026c005107e1a6402640b580c60014003800500c602d4088caa705320ce2070c4df08c502d61e18005039e010c031898f051602d403180e1021f179453e40e18802172205ac4631475023e02180631506235c0cd408b948628ec46b8a4c809b018c5228a11159100fe031828b008600fc031828b00862b0c5628545011500fe0708abc805f0014bbd804d05fe018c2e08219005e00fc05a810f2fc21da444b827f0d160ddc3108f7b052e023a087ca7514d201ac53340b595822a9c0358a9a807f018c01f8a868023001402180b505723874087856b266e35b4a108011236d02d60028063000e15fc00280630516010c4c783db03fe56542f180b50b8604ec1e7811115065dc40cd4111879e018c07085452ee22a02072c0050086018cb788ac500c60a2c021898f01c21fac04540dd8c220c9408e80dd018903860318249157503761cf861107c21aa448888a8818b16fc1a24089800a018c0218ac5000a018c0038089000a018c55c80050086018c4c781ff018a022c53f8a6d15862aa431084e709961302062c00500c61faa045c08b269629ba044c00500c6184409480e51585011647e8e1d008a5dec6fb96bb12a6035425d807f00e64b1c252823b04e901160028063008a58145484045857215ac2ba8e1d01e2001402185c10662249499b83911ada3c9406e8045021a1394255851480f738bc00283ff00f602240318ac1149a0acc95f8a748113001495f80630bf621ac44a407b800a1ef201fc063007e29f2026c063096229ea01fc04300c629ec53285530a9a578a017c04300c62a0c5568a710336179c550827f0d160c0409f400d8086018c562400780f600fc5294005800a) (q (ReplayFast.packedGroup 6 0xd045f0449b985a0fb42d784a109362d841b98a67094b05acbe694990f5e1ad4c07449b879236c4ad48895113a1e8c3c196692a8204a4aed8a4e88cb119424d44a18a62585a24dc49b185a0f242d7850717ae36c444a927f119e2f6a24dc3c92ad203c418e82ab1b62225444e87a30f06279caa080c30e7e0eda232c465093655a4070449b97ba556c616446587920fb444a889d24fe28043c19033074a13ec20c82ff08b203c46c244258b5e172cae940f98ece1092048c0f90121118e3408c2088c307ac0e7445f8c4e0d52187c4351d390b6e187808b061e0c545ee8767062a1a4c16d44598d061a045ed44578d061182225c68315e90de6340868316cd0d1e1b8881d02310a2e1a38555066108c606e8241070e043a095c3790255003e118800e83230a2c1248191050501061ee83bf1362010406b843c889309641248f730a8d07f6174839506123dcc34080050a5d00e61ea85fd13ea25d4441803924f6084c0fd896903f9111e340907a869b0d3448186bb0d864952222c30b0bfa0c2211ac681049d01661ee8855046a556402c443d8746579a21dc3c92b79024e1868ecb068900061b286cf1b1e1c1c000887b0f9a024a002c005271d10d600296f880eb001403a406f800a01ba10ac005042910ce0028582886300149924423800a5dda20fc0052eb11076002973e883700147c14401800a5bb21fcc0051ea90fce0028f4487cb001467d43cb800a29821dec00512bd0ede0028a72875f00145f14395800a2e0a1c8c00515090e0e0028d3886ef00146a94371800a31621b6c00516510d9e0028c98869700146744347800a337a1a2c00519ad0d0e0028cfe867b001469f433b800a2f3219cc00515950cc60028cf68657001468b4327800a3212190c0051aad0c760028c38863300146a6430d800a346a185c00515d10c260028bbe860300145d042fd800a2e52174c00517590b8e0028aae85bb001468442d7800a2692167c00517e90b360028cba8597001454a42c9800a3322160c005194d0aee0028ccc856b001456742b3800a2a8a158c00514950aae0028c04855300145b742a3800a309a14cc00518250a5e0028c348517001457e4283800a2cd2140c00516b509660028b4484af001458d4255800a2d4a127c00518ed09260028b0c848f00146444243800a3192120c005158d08e60028d1e846700145ea422d800a3512115c0051919080e0028c3c83f30a14b9a92b883e30c5c4d141ed89063f520eec71f2669056e39d873d02b507661e3946b2ced04d62059530825708a41ee92b50ace52ea089c2ff145a0a7414f901681c700148798fa120e6072c0d8806e819b168475640a18b3a074405040a380fa0276002809d008a028c0668b1b19922e5464c8ecb0f5e49fc2fe8cba819b028c022809d019a00141e48b5715d22ca42d8831c819b001404e804501463d540668385014e2e840be859b0bfa33a2066c0052eb23d5405c80052eb20a4c0598bc6817300147aa80b9070a2e8419b8c04817300144598b6f016716741e493692fa61a1c3c487fb0ffa1b8c37386790d021f5c10987a32cd204ac09a833b0fde02cc066878d0e860a0c37580e3060a1a6c12040a3800a0114661811304660014089809d008a028c5a6800505264e3c203871506be0f24bac874900ea167405c830509f637acb4187fb0ffa19dc33c86810cfe1b8c10987a3107a279cb349197018604ac09a833b0fde09f414082c1019a0e8c3c6837b10e61d0c37592ed0e0a11648c840b9800a4e3c5c18c890b62029c2cd85fd18ed028e0028b4d000a4e3c2ce80b8813b044c022800527f623f4a4d80e905aa4fc44338075014600149fd88fd293603a416a809d02f64fc4433840d03ae1ce403a83e3049e1fa413c41ab800a301437f8c38831700145e88bd52ab62e0a089c005008a1da408981d9031606ac666418b800a5ddc0ee96fd018e062c3fa80051ab20e0c67f41dd800a2d5c5ad8ae9076e2ca20ecc00500ea330c002876903b22d3400297770b3a5fe412180e083b30014bbb96f90d56473c1828b0d191a07745c14113800a01d40f681d90226330a0ecc00503b1044e002838f1c3a05947c18693239a0c1c0898c3c83db001447181d9adf253f20e7c005169906ae0028cc9172a56a464c4113800a30e40d58c04808b04443b195e50b3e15cc4c28739008a55a420693fb1afa4d4478f817b0db619cc1df816107c50446088811303b207b4953888f0f06222c3ea86830b3a0c1c0f881cf05462f040c18cea83e32e5c65e95691032312a0f6c111066e044a0ecc1110226076419b83ed0b3a1a0c45992a7178a33040c18385039e339a0ecc3370b3a1a0c953888324ee556c6d881d9039e079e6389569177107665c781831929044e5a78b4b02262b8c0c1956903cd044e18385af078a2c540358113167e2c9434188cf0b32220c74e92770d3236f437c962082270f1459f83cb161104460ec81131a9e30b408881ed03f233045e28c7d1a8e060c18287f083db16cc0f64111878e167c08881f103f355a45e241f1943a07c426c8c7d001634da0f8d3990ba62ef45c085a72ee104461e385b30a0e07c40888d3719de51bc46741f187da287462381ddadfa582a089c1d9078e044c66281f10b3a07745b881832ad25f846038be508c20e1418295bc83e3076408981f102c3) (ReplayFast.packedGroup 6 0x1aac03840ed875e080c3be829881d30c0c18382428193032418880f105ee102417c8e1d0056071c12f824b11810326064802b25924b1c07884090ed20c4407480ed05e6361432c40ed8ef6194439a40e984ce24c2064c0f10622071a038c7692295011691586bf244d00fe022803f00aa1d9420695ff00ea14ca02ad5db293603a43208de3029a051c051403f8016011401f8ddb189e0614b2487170ed210d435580ed01d213c49288581005a3ffc45b848f242100fe03883ff12ee011403883ff0306002c01f8075014e576c77c811d0302032402a868f038d015602a805311725a2413840c981e20322050c41b0d26139402c923e80e301143b4800b09ca029c7f68fb70395016626e8382808b002cab18059088601c40508123262203fc9818209075a05c4084810b21160114bd581cd11721cbc060856f02c237320bdc69d19e505c609180ff26060eb4a43817b00e2175ca419399008a15bcbd58171020a03042c0417183360586135872d2f8103fe22180e9020603fca41899b0089048eb248717020615b49cc40a1814e558c02c807100120c14221800b01424c5c3cb80e781ce601c7e140e792e2123c241919880e317e40388e0700890286050800a80bf5d0402f91a7093246a202fc483090a46e202cc05f00b102ee91984831fd5017ea4d80e927f605ec2c0956905aa564c43387630bae236c13880532bb5016602f80590886558c00495690016016c35580e726221a4c04792552456492424184751ff637949064059ab5e110cab480bb29364fec6f180e902f60b542c082170ec6175c46d805902c102ee00580e72ac6002402d95af2b26048c430886324ee49fc68180bb2e0e17f41028b108247002c07395630012016c09186c50d02558c681412389ba340a05dcd0309ba1a04362886324fe17f405d8b3280170664ab18d010246002c0374123833205c44c28cdb034e0664004830502e24fec2dc840d2c721ce4ab481d707121d8c3af8f1f2ebe19cc09183bf078218320b8c0fd001601bc0d580fd032e0664004869d07d20c141e48171082a1fec93b87510ab610543fe927f119e56f43418c1682e306ac07e83c9032e0664004869d02e20fa418285b907122fec34182270d92136434b815719b906ae07e8171033200241f483052b5e06ac1c4838b16421cdc64841ab833256bc07e800907d20c140d583c9082a1ff493f88cf167106ae07e819900120fa418283c713921054400877f033216e40d586971a5106ae07e81970332002434e830509b21b243408d20832f05c40cc800901fa0fa467081972b5e2cf40058ab707121e243408d26832f307c0b88ce101fa349c00585990c162ada0b8c0fd1a5e0664202930301be593c00483051a5616bc3f283930a0d03f60cc95631a01002e02f8199001203f426c8d2107920c14ae6800b0e4234ba07ec1990012175c1e487631a4234bc30e8d2a81f30ae42b58e0481cf197c050c0a70886564cab495db0e324c4445c931d04ee201c9d387328013002405084270d2655a422c81eb1bea07cc58481e717ba176406580fd203d02863b38009aad2039c63d800900de02840d5817101f255a42dc81f3032e31f463581e70a9e1a5c46786811106223c93b878303fe101410c9303161204047d38437036a27d20cbd569190105c60b885b9032d06ae2dc8a08832f1d8cab3417181ce06aa07cd56918be0024073806f2ad2593c629956901f205c463d956909462c220b8d5690cf61ff43c38c7a81f34f3463d40e7801201bc0cb80a101f2039c0b895692c9e5f84629838913922c220cbc0e702e2593cab487bb18a620746224171aad231f207cc0e701420024ab493fb02ca198470f8a8318da15544c281db18ae2c2c1c481be81cf0284004956909ce039c53f85490cc216e420696392ad229fc0f98c6b03ce164c22086ef16121684ad781ef17ba130462240e78142165427380092ad216e453f8c81118e1524427821d188a314c30784050bea2c241038131031a5fe47af8bdd0dbe085c0cb40a1aad2317a004c0092ad232040b895932ad2314cab481ed0142317c07c8c7d01ce08145848f0b188903e6ab481ed0142317cac981ff07ae2252050cddb03d631f458485af014203e462241edaad206ac2cf80710bf2145c4898e07008a317a0d5d56918f5002600495690cc231aa004c00902e307cc0f34009801255a42dc87632ace31ea004c47127f605eca4d80e90b02378c004956909ea1104340876326a23c7c2f7866d089a47b40f691fc80730744340803882c70fac9cb8ee481df1d24208816315ee0f7c07781271bee01bc0d5833f2ad214440b8433f8d261da414ac41b228d05c65eb8be102da05c20d5c3c907da0c14283855b0b5e1e546f5417197ae2f845ef86ff084903be0b18af702e22db41e485af0a0e2d741549619149e16841f68df703de2d9c1bc8b6b01de233c2c984e70a92220c6f5821d24ee1c9c4dd417182c62bdc1e485b30a0e06acbce833f052a01bc1a08be117b605c4770433f867e0c74ad482aa867f58640cf869300de0e246018bfd02d6111a0d5c3c90b66141c1f687fb0ffa49ec93b927f03f6574c46781650df22f6ca6d81ab2c32309419f806e82c7119424d84a116d20f242d7850707da058c20c834106e61294532416386461fec0b187fc89432db44ad85b300f6))) (q (ReplayFast.packedGroup 6 0x1ff411f817502b22d920bacb3b02ea05660cc804102b2261466d8dc70db22a320acc041033210440ac4253967608fc0e8825904a60fac1394253847e49fc1298041119e32aa139c83d0165096693f88cf1761094e0ba8b64847f55a40cc40399a5e002e11f800b02ea002c2d9823f078e0fb401c8cdb156a0dcc037403980725c7c0054039847e0f1c00585b30a0e0fb401c8c688017002c5d9423f83322cecad7800b1766306411f8d20837b152409881bd2ce908fe1f585992ff106a60d4806e846315dc2ea421d8ce6116a10ac16901b906164c28cdb07de0614690420d976605d619b8c18816316c41f581d30792058c20c87fb0ffa49ec10987a303f6279c0ba80b107510616182863482b308fc04e40d180ea0b6c18b8df704860ebc1248021066e0e52031cef507b24b5405383ff2e160c5c031827925d603440ac84e481a30c5c08b811501a24c320acc91b2fb2072a031c3170cd2139403181168083056439c840b27fe13fc142831705e60f740c2824d08ba0102105c21505b9081e1e483d3053107de0fb82c1078e095a0fbc3c3079a0a0a0f2c385021d075e1b79022817f02fc1df419587e2074c3f7827d03ed063e20582e511fd003e1ef81d5064652ac391892727da195433986f3001e0d52096c2df08d5048e1038231043a094c7ee40638122045201bd76900c6092c0918a0f07fa0c4c2109337074a57c43958273006e04b20a9d1c50d66471a093c2a92932080a091c403125e4b52021c6930836476a014c8f10052413c0d9906a805f010c0178b1080031914000411b901e1752078c38907160d9a065c2c1065620741a240c9ae0a0ac440e836c80570e441a38326804f1a0c1b4874480430b5406583e900420ccc01380e08043073c0c78df7004216542cc833c8043063c093806f004e00ac07880e901960fa4010812307922bdc155812700de106c1518389041500860c7802701e200ac0108af702a6031620d869303290086010868301960fa41e4802b01e2009c07480c50d3203243a285f3110503260c781531ee5008608d85890ab61a0c06583c9031e17d406481ef050202ac010411b8236032e0c7802701e200ac1d786830196092409383910d26093c2cc860b06e2054c0cac769086a0832065c0f1004e0ebc19980f1004e0ebc953888b0faa1a0c1e4802b01d20e6415380cb049d064e2cc824e831f009c349841b00ea00ac07880ff81d2438a076c769086a1aac0764055860a08d40f24027805603c4038831703ae1ce4206819300aa4fec19283e101b203fc0c787bb11f2229401340558056065402a806e832b3dcc16a80f103260fcc0ca86771bd6079618280f90491065607882d503ca064c4338317046e50720c9c2d501e24fc403782b9032606540f2419383260c5c9fd861107c203640c688a883cb3dcc12c80f9046a1a0418281e481ff03fc308425987923dcc124825904ae0c141f48681071656f215cc0c5122203c4a0440f98b3a0f243a289f501f2223c094878309f619ec4f2837081f316741e4874513ea223c097878309f60462078c2b901c223f416a840901e20c5c41f838f01f20a1496392c91aea197451281cf0b3a037420082f90186204c03742f9862e130c15f42d5805601f215cc293005623f419f41e59e9e0b32015c46100560ffc77a80e0805700ac0f280dc80570ffc1ea81d10056022cba5827f2ae625dc087402b805623f418c974d01110796953888d0f0216741ea82b905b6022caa888e3021e090409781e501960e0a15cd64f06324a9c44192772ab65a2c044429d95c25f345a1428d8d3a583ca4c958b085e225201cc5b300710a1e8ec828723ce1af48f24287a3b20a1c35b91e2850f1acc8ec425fa1323f1c0d891d684a708c423e8fee8463081c10e849308f63f7a10ec497092a220210cc28305ba0cac340813113e9085e4da8768840f22ecbc884990906485a102c0050792104c3fe927f119e0e0a0ffd13b1f5a530c88c41ed876a44c20f5d07d226206cc87b41e78ada53420edc40704a506de2d9977081c70fac0ed406181c601847c781ad837641e20d4c8c9035a06a40db9078835b3e9c0d68f8e830316cc0c041db879250e20dfd4fb039506d669d869d18e101ee2d8807a83570fe412183f505d1016e1cd805b18cd065e1dc8838830b0a1c06880c1097a24720c1c12913e906061e383eb03f61ebc46281cc82e35864037411385c60c141c840e981d20a6418283ae81ff014c26a40c981fe0ffc0648075007e002c0b880f1266e00ac02c8181051a060c21083a52af60bcc96392c90cba097c0c2811321760a748924113807e032407f8171266e00ac03a828d030a060c07883ff08420e94179825f2af64b24963865d0302041c1188112830b0b3c10183b7063a269c155418382e2032403a80f1038d060600580c900b2139403a90dc82e303fc06486ab086a0ffc03a90e5257e0586045830301c103fe07f8071886a01c207fc769019201d401f800b081203c407f92c7259205840b882851c86139402c923f03021a0412c41818ed2139402c923f03021a0416e418189ca01bc02c923f0d020b346df822c82e31da4050800a82c3002c07c80a081ff1da4005883f0141032600580c90d3210d441f80ff0ed20282091c60b01b903fe20495ea81931a7c064807081db473c07480ec80e3) (q (ReplayFast.packedGroup 6 0x52618b80fd01a2165417f802106f20fe421d40fd862e01d4068831b048a03f40a483f502ad0526349841b05ba16542ee83d30e8a08e444587d5103257a414180c32c0e01bc1a2816903e613d4007825081fb091418d80d100ea0c44121824f06e2165419b860b04920e440a496070b9a030c15180fd0ff10946482819f2155091618b80e084630c6c03e420b85fe37aa068c02106360c4403a831705fe106c1188df701a2082c14c80051ee637aa105c02107a63dcc3a2888b0faa57a4105823b800a5fe2118c021064e0cac19d833d07ea18d20b1c299063a058c154422387aa0f4c57b421d80420a5c19d832107a606dc19e4219863215ec0634205840a445489680fb22090846108819903ba4482108d10301aa4402107c05522450816102815103ba43fa102d1130276440a0fec59f2e3507de2b7823083e3467c8d480fb237107be8ce81512331002e247800a83cb124400541dd891a002a0ebc48b00150666244800a832f125400541918a9e002a0bcc4850015054e241800a82a31204005414d88fe002a0a1c47d0015050623d800a827f11e4005413b88ee002a07dc4750015039e239800a81af126400540d58926002a067c3bb032d0276208809c8197035c0f840678b46019a004c009004102ee1fb825a8173074c38e409b8b424584023887e80bf188c90d40598016039c3cb805e801f054c0074055890e002a00cc0b905f9003e02a80eb115a003c00c81f700aa102c010807500b201f4078810f07f2105c05c809b056636bc1b6409b863e026a05cc3cb1b5e0c2a04dc7fb032a090202cc0551ede16ec3898059058613a4859853c80b322b403e800f00b2079406e405980420fe40538019001e026c02c825506da181c19a405980420fe400c841f116602cc02c80b881370b3407d825680b30164180401980aa3dbc3508021001e22b405d80190196026c06a82108137003c02a80bb115a00847b786a10032032c38988210136033c10840cb8196212c078813f021e0fe40a082ab02760cc20a0c81d01c904fe07882cb076e0ce409f82b281e303c40cc40d3abbe09ea065c0cb05c500667b786a10b761c4c21593e311964c1400c40bb81d6015202cc021001e0bf41c2831f0e260cec19a96c9025205e41854055811605041828021000a18d41c14043919e106c3c9833c80630ccc070400f801e00c402c8153060a022a007c03100b2054c0108043001e00141e484190ffa49fc05d400f801e015205dc005039e1cdc050d2a701c10156010800500a900c601886a280b3054c0a04043abb600c60a987130252010c0188149039e22f47af403182a622b403e8153008622b4050871300621804332847102521c3428f87390e9202ec02c835f136a101ca7a832304a208743828669216621d499986df069e0d44162878f25d221747af8e511c7e064471640598042001402c808a8177054c05080430c0216ec389876107560e8404584fb0ffa36ec0e740a182a6010c456800f0c0201f4010808b035601661828055804201bc31a820507120d2a021c5bb008607747b786a10de61c3417287130cce1cca021c04302a6139409488ad0e26008402c93330ee20154007819b01a6025c0f7405982a60284010804300de13940058059025216ec4568713029a0154007814311ba02eca6194fb0502097a05dc0210a7e5324ae18693083602ec90c414da7c613a448a405580de07f410c83eb089259a41e387a30ffa106402a80e88087075c0a6815101421c4c107872d0d9623740a9800b0b7622b43898667014e1e1422980e900861d84be0826b01ce53ec05280dc8087002c28f8f8900b2010c20d923d228a460c3ce8fea841f1ccc94780a70335075e0a984e481430bec122800b02a6096405041b38366075c8128363207d075e1b281d68367408481c4153841e1d8c389956f010619849558858828322b403e41398aaa002a054c4e303ce02a403693c7028e115441a411f89c602a40e585cd024612e440388048237190c2928523212903de09c8690816f423c32185272359020e2da811a8037006c9f2849d0cb6088c12e811480af0d3448182d302a5006ea89805727ca127432d822304ba0b5404180b70035020e16a80571bce4f9424e86310cb6088c12e826101060bc417782eb069208ec27f814100de047c1568287050206cc15340838cb6020c02b92f127ca1274111825d25d602dc01680f70652553205bc0b7022d0b5632d822303990b4e48186b70d7a472a0cec0732b1a4d4c0ce41cd839a068c03742b9824204940e241a9803e06a20e2c1c5035102f664e84bf017a04320d9c6c10d7642bc0d99248854f24340dd81af21210a0614081bb1251066e0cd84b900150a8e26e800a850b0a1435e86bf21b90a1687086c122450a067f381b31f2d098e2be84f1124600b210bc7691b46147c010821700fe4774131905321ae06e486f426384c6068a13ec19f0862424a139c09f012e040408386e484b308a41d58d9f28ea5142017c1a7005d094e097813117e1083603f837a83330acc1c282ca824712dc091800a830b55a401041759172002a07ec4410017002c07e415989d2514a01cd71521d5002e0058d2f007206140cc403998d6066401c8e1102b20a4c0ba81f3041a2cea11fcdd107320b4a0bac23f1765056601c819902b256bc60c415984a6) (ReplayFast.packedGroup 6 0x1bc00080a9014e010c94588511df2506c0e681110eea0e7c0a380db2116113c0168fb707460e841d2817504ca0deca57810301821cac0fb40a98152036e02e80428153029c0e6941b1df202a406d87711f6e05d206dcef9014e0734a0d831b062e053c7db81752882023c00e40a9814e0734a0d928b062202a410d86ab0cc6199c3988897051d02a623680a7039a225c12980be809347fc8f781531fad007600e804902a205e47f840499fc2035c90f401d9fee490c0a992248003010c0378009062e029c000804909c617340e580db023a237c2598123034a188c403801d00f202a42f04049800201bc05380db0091052e46f81470385036e00481cb039a020406d406b9f62443c09f911e809301bc0538043039a00040e5816506220c5c349806b02e2052c7088049017d01ae18b869302520c6c03586ab00da02fc4b3809d00b6492491581531ff501ae18b86930252010c00495e51dda162405f825306f2096c1e483eb03c21e8493d8ec70f29012618b82ff08ae094c1be804900d61e52000c00100dd05fe0bf8ff11faa07747fb417f82fe47f406b920682ff07940059242817f1dc40bd40af8d06118a04ad41f0cd501b6004831705fe094c1bc825b07920fac20c87fb0ffa49ec3d1973103f5000605381cb02ca002418b82ff001e0004129837908ae0f24b5c927b0ff619aa024c68119c5000600081030086138c18b8693014e072c0c481cd0b6a0c4402485a1085a10ac0a3863b102a02542be84d302d209dc6ad87330a6e01b47f08ff102a23fda024c31700861a4c733800109c60024188831b001e103c05381cb02fe06242da80af0b3e259c1c095f509d20f8c269816904ee1b5c02480bf0b0d02be0e68771015e05ee0368fe11fe203ec7ea40af837e4bac23780af04ed01b603691fd02a647b2036c00b027e487a000c31700861a4c00780a7039605940e685b50a3e0c449e693cb00da175c0f3858909a601743b8817b04d61cac3968181228a00047f59233001647da000c25d032e3ee47d980011ff9065e0eb819723f909767e481d723a506060538009062e094c1bc825b0302115a0bdc1cd0ee2066a0b4d3190e5614e201fc215240d0026021816922ce00fc0378169008616e434b825d02f60614355800907d20c5c17f94830d260f2420c91410ffa047e12d87a32cee03d201fc11f007d05ee0b4825d0012010c18b869d186205eca418b4e82f70fa41994169801209741f480430b72061418b82ff09c6040c0b488db007e4a14037840504be05ec0da869d071230c46e88b4e84bf010c08184e3290e061446d86ab021600247d6825f22324f94a7d88a101ae44ea12fc1532261097612e88db04bd047e334811e84bb097412fc31b030a016c35583170d26094c8a0425da2ce010a12dcaf70d0a112a129c31b062e023a128c25315ed089e7d381511f4908467d482271f4d055e0ab919d2362075c7e140bb842202ea0ccc251033244140739114833306640a190fe842f3adc0e790eb06a603a2095c353057501ee03e80eb00f6003c02180a31b46085c09580e8842f00840518043039e031c058c3c72f320cdc3fe80b112ba0c7203dc0eb0482073c007807b0086008412c800506660d4c074831d042e43aa12cc24305d20c341fa8d970f5e49fc4ae92a7053101ee01082590482003c03e81cf000a0e2c00c82d7023201ec1644259804209640e7800f04b60ba4002801884b7167412d8d8701160c1405880e3056a04bc164425b85c6090c1608e17061909660e7800f004209641718243061a0ba4bba87af24fe4a9c150829884b30f540028d87082e1ff415080e905520edc2bd831c84af029cb1d810d09b2030c152421583ba03ec91240f181e208ec171420b8042085406340e581b2207a064c0c905620ce4b8282ca81930394064836704ae36d43d0802124f60bf4105954b0592003c21940c98192039212ac5ff2a7651da128d111220204ec891424f9f8604fc8ce424982a603ec7de41f183e207be0f7813b03ba469a122c3a1285d08fe1f68088815b02b49778735039611bc48d423b81e20d141c382c0846316d4bf1422783ba3e8a107cfa501f63e8a105c2fd1d960d9a0f9c10f01ba0e1403e41b184ce0bd20abc157032e01547de41579f82002c8cd4149809611442f6846a81774414107912c807751cc36a8114804f009c1888c70804f0c6c01d80271a160fa405d8b4705fe052205dc0430b7205a431c402780760fdc34e802702ae02ea0b4c0430b4216e408481031ae5055e02185b905fe0f2411386c909b218e205dc31b1a05009e01d831b062e0bfc0ab8c0b165a0f440e8827f0d3a167495380271106333c20280ba82af0fdc17f8b3f029316746f5411f8086047c01f405d8cd2047a01dcd3b17720c5c61082ff04fe1a74b05889524fe4b940e983f707a61774475894710be1f6c3a0859500761b4402e40fd8d3a1d4a068cfa121e606c483940758d0a08fa032d21901f647da021c311062e106c11880d10b2a03f403a80430f7e0014105404381a21654118824509ea0c5c037841b0d26010c0108e67111622343ea87812cee08ec03a80fd046209141e2832305fe100c0e783df10120b9c03240fd863603f40a4802105d1052607e8075062e0524010830905520c04af183890622222c03783950faa2064310878b0615)))) (q (q (ReplayFast.packedGroup 6 0x73c3e080e10d061a4c8e640039cda0f24010859d066e0254bcc817302de1fec3fe927b04261e8c00181c881330084063807d060e051c08f81d301c21f0404c81cf03e602cc0874195860e0aac0c4c7c1013202720a3c07d04820f240108146830300048754171804200042188560823f008408f40518002027c028416d81be0f340e8831f27421bfc6d895b7112a08f41b0927f05e64a9c1d741678716008417e415f883627d20aac27104f2014cb0d40d1810e03440d781ac829f544c15f862928a101d63558074800f51a4003851880a3014408b414d832a1e820a3c08900fa037455a80c6826b46bc09d91a482630a2411093ec823f107421182e882370e2c16741118656213c16040b7827206441bb4033823602da004c0090065042e0a9815101f63e7c8708de521b1036e13781b080cb0334a6180db00ca01540a091ec81b748cc8fe80e7243d03360858001020e12bc136898304ce040406d894102060332085c983015600fa084c001022d00fe0848215007e05448f64109a3fa490c09d921e820b0e24a0190ca8207441c07d911681df0c54ac140e3a34a46bc07d91c2807b133c14f803d0f8d036e8d091ab01f646ea066d1fd22d2487c82290a1230902fe05f8fa7220604fc88940bf841e002c0a990fe815302a48f98fcf02a647aa054c0a9001604fc90a40a99fb603ec7f34033806647da03ac435239d01b612791a680b716d429a8043085a2602021c5d10ee500ce90c813f1fd5008e011813526f100bebe08976804f106c85540098012039c0a68fd4801347b40eb8fe0800300cc05f82ff00120004013802f008601b41e4876b08321ff493f87fb24f6016c467829d066e2ef202dc317005e009c616404380da00cc6fb83c9005e009c000800900860e2c05f8b930622332c1ad8c4680870c5c34980af21e900ce03680090002009c017805b062e010c17f80a9130a00cc03a80cd0c6a2d0a066c02f0012009c0198001062e0bfc0ec83891806339c188893918ad01d66198b5119ea34f41c480748153009c0178d47005e0024013876b062e016c00082ff079210643fe87a32cea2bdc2ca86831bd501b6013831b005e343a02dc05b00861684af2802f004e000418880ab0d5628740f6405b8086009c01785a12bca351c000813906221aac50e9130805f010c03685890b42167c01780430b42162418d831700b6088c3a2888d0f02059a02dc0430b3e16842c4800100120bfc1e4805b17861d1444687812cea2b8a02dc5890f5100be0008009062e0bfc1bc825b04a600bc02d406d862e02bc02185b50ba6042c27183170d2644bc7d580d70016054c89c9107055e445a02dc009062e0bfc5e180f50f5100be09880e2804f016c01783170d2644bc18b86930002009c0b5851f001241ec70a90f503724182017c0010152010c03684e3005e009c004831700b61a4c0b5851f019a3e6c0dd909c819b069c495936f010222648ee8125019a066ca5a83590a02544a066c49f2c9902a628f8027000205ac054806c80b7016c01780270a3e000418b825308ae5f34077927b0ff61422054c001001202a483c81a7010247740d140a98086138c9b7406d805e0004013816b0a3e069c00480430322033403681230152067c191826b0bae068c396872b23ba5f04106406d8002009c0b5802f03220c5c349804302124a6c0d1812900da44ba066cfb720f102a685190a7029a3e6202dc51f001200040d38043130a067c013816b062e1a4c02d825320f5016e18b802f0d2602a428f80090002069c0218985033e02fc013816b00b641ea054c0430b424a6c08495b280b75f3408f87ae805f0004013816b0b62147c17f80c106220334017831b02be02a402d94988153000418d80a90ae22cda017c001034e002418d8043130a02fc0cf815d005e4132066c2ff0002009c060889704a6010c708831105fe000401380c10636016c355914081835f341e4927b0ff65e62054c00106360c5c0218b1117d232a41e88985017e323c651934f26fa59d2013c0c10002002418b82ff01520f241bc80cd0e920fb42d780270b325dc421d838b06222dca066c0c1015200040048317019a2d7c5b8884f017e2f0a066c0010012010c0668bc30b2a213c3058b97130a2e1a066c009017e2f22060c0c100120c6c18b8043019a2d8c56e85a125360f4c5d281092b662ebc2d7977106222dda066c0c101b60c8c066800915c503360008009062e010c6fb80cd07be4a6c1bc8bc302520424082854909ce1654ba188891052141428186df087e0d54135819a81b70024000831700860bfc06d85a11bee4a6c1bc8bc302121654ad988331bd5036e1e4851f034e067c56d838902da1f2484f876315d503060008009018202a406d812902622f0c37a800106b209a40d140db80020f5417f80db07ce0e242098dcb0ff9036e18883170012010c17f96690f461ff4b4689f503422614beb40c1801203045e1800100120c5c06d96770f56223c08192a716bd040e00085491415036e000800906360c5c5b189791711030605f83110d56010c28f83170182138c33480ab25ba12dc6ef8154818302fc000819122620c440048396817f3bb402140a980120c6c5d3405d82ea510400e4001800202a4021817100de017477c81652bb604a4053929328363edc44b806d017d02a60218001130a) (q (ReplayFast.packedGroup 6 0x18c349841b0d5610d48a0402780120004013806f006202a403d96fb00660e3407640338146002400080a71d5100c60e78009000200dc234853300c600c411582031bf6087cb15403180c600042998037004200c40c593df055100c62ce80012b2a0f040318533006e00c41d78683061d00c62ee80e0805f073c2ce83d500120004054913f0072060435c8e9c804f00bc03781cf00120004053827904f608f410f8027006214cc0318161004200cc1ca8247075e0dc41158917073a3a82019c0211bf60aa4155820301fa0c72018c0270002002405380a31d5203a40b14027839e0084013803105d2062404982a88063073c01380a3039e009c01980a7001200047548031006a010618380e0806b009c00080a700123aa42ce830d05324a9c441888d24f61e0479c80df0e7e030c30381de8063000405380091d520fc40138031061a0a6495386831106222c93d87d50efe3ce406f82568063000405380091d5200c2019c1cf004200041808345013a0654058402781ba0c640008009014e09e411e85332c0a4b541d283fd00c609ec01080270466080c15d841d02ee4a9c18f888324f61f8479c837501be1be439f804f01a5009e01080011b6216bc44a889b24fe1ecc95382a9004e0b3c0b68f38805f09040178029801e000c00080630012029caed882d1df200a413d8053026e4e9c29b960512760172017c00f0006018c20d4029801200040538278801300a412080350066002413082670052193c0108001005e0f6c21c80e508524bfc46e841b0d2601fc020402f805e043c02680330416073c01a812f0bd227d43d0868124f65ae420d9727045901360e7802f00420bf42f487ab111e1112017c02f00690106218814c806b00cc001800904ce00a4010800f00de10c40cf80d11f1d00be0048261000210a4396802e806700040199551006600241258001006a085c0c0836b01d100d6019832300120984396926f015100ce004824b06be010401980e90012098400090b504ce43ac86b8f9f0e5a00d486f97bb21cd00ce004826100660104004824b04c2099c01481cf015201ec0c090fd1f62044c0d78f0d022d010602084ad039e0024133970b034604a40af404180de00a6004802904ce19a400080912ba100ae036814704924662014c0a70cd200040e3402780420aa4155817706390026013800900420004053826d0052003c120802b2e4e00cc0e7816f008208dc12c867701f100ce00083e101c900a6004826d004e199c014800307b2000407280a708524cdc077872d0d4e0324037843503d500a6010800102620ec40e7970b0ed2505c7868895025600a41a9966d05f900a63b480012e3a085c0be82c0804f009cab28029004e00cc20181148067008400480a7005200ac01386630cce0514062877b01b6511414a402b8e2a101c007804d06fd00a60138009014e198c3338021000200a4001800f00de05c4218819f01d2427c205818f1efa08ea014d565004f002404b80a70cd209b4000872d0e56028408280272ec610e44a9802f08361a4c6f2806f0056019410e8139237646141689248804f002439580a1020a029c33186690cce00840008769001e01bca2c8431033e00cc074818f081600a401340338002029401983e4804f1cac40584eb016e009a014c02100121cac0508105014e1da4007819f086201bc0ea80970cc619a433383a3076600a41cf812710160a4407881572139049e000818f065e03a478980a505164242014c3b30746056c00088fb065a00a40c780e8820b029c010837f095a1da4203800f009b0dec194804c81431cac00080a101520fec93940a980f61da2050c009014e01bc00480a70e56073c136872d0192060c0508021041602a4082819105510416004826d0e561cb405380c9039e060c050820b015206440c9810513ea04a40978359059d0416061800904da1cac39680a70192073c0c180a1041602a401086b50d82185c3408225024e07043db800f0eca06cc356945902ae0a6408081052221064e2ce83d5004225d40f186b50f421e8c093927b0ffa003c3b28ecb1b8e0c320c8c683053625d2054c901210502860e7802106020aac15980a9066e0d14105876507fa02841a141838002029415582b30d06060c01440c9804201cc97e8359126a03220bec7690002022c3be808882e7081c010800104060a643ab82a882c7073c1ea81730006003c0108093018e058c1d78299077a07d43c841738006003c05181cf004206ac04980c702e60ebc14c83bd063a16c43c84173800225740be960082af00048469003053e426c3348191063905367cd909d037642aa049c021254e220c93d814d01260ba20a6c02107f20cca08cc3d5070e0c7c0a685e881430004ac296b90f5e49fc050411780420bf415d88a3023104560748180801300041388009022a0adc3a38116822b1a4c004c001001209c2054c2ab06060dc2004c669263a000433486630e8e04549e8800902ae1b04054416f8042000c078820b001e5ada0a3c06d0492002c7df41458e1e5c8204cc0210131044617181110619047e2d18695028a1432059c0010c9a0d5a04cc2fd117e2f0a04ac021018d01d600080d905d9000e03e83c9004200043b4800300ea10d4182822b072a064c11a8e9c80071da403e8147023e008406e8099018e000477482c70006) (ReplayFast.packedGroup 6 0xcc00780550cce0812007d379030a015c004805500021e5c0348771089e005400993410a364ca400780430046011c1ae81c4801f015422780170be2003c279407180f64b1a019c00900aa00ca018c00900aa00c2024c06100ba13a402640398bee17b478b81db25f9009e04a804901f60282004c039004e041c02a80bf29f6072c0044039804e041c02a8038809b010c026402780aa00040388107004e041c02a9503000201c47d4912d02a64452038d4290bde325c2f692a5263a545c987876f00c201c4274804303aa0e9c1dc82bd2fa9018e34c87b5012e1ac48d481531f89011e02a80988053385431f8047080a063436e400b8052467c8dc800b1f8900e6108803901ae07948814039a25a002c8824027844e035c0bc9112804b44ec89880d71f59001eaa980a30cee000404280370072009c0218007004a018c2798081039a142c05f40638cee000404280390102026cbc780be807319dc00080850146001c0128693020e029c0808073010600e404f82628073028c0808007014e19dc0008085004a020c0838039010200dc34980430116033c33794c90d1a018cb9b4025806e0094092963d0085001e05280a700de4f0405180a5014e2564083808100021a4c0368205008e00e4396826d11ea001c0ae40a58146020401b867700020214aa9802700860ae405284f3038a02a4285861f000902a60e2921b017d029604086770002021404d853f2f1e1cac00240818cee0004042869300da24442358467261e026c04081cb0351028e000891106ae02940518198814b0144a2040a38d26187c0658451005d028609f8ff2812b0284910402f805e0252050c04900163f8a022c0450d721ad4912409d83ba1ae4906407f8e521cb403f409b80c2026a00dc279003609ea04dc05d02b102660538001000a4c7413d4097803a1ed435f86b5244e054c7fc4095a206444c0739120812700fc35f9229248e03ec905402183ba008202dd03d03ba40ea001c05b0005010e02180028047008c0014091a536000a046c1fd0005022e11880028113026c0014083833a000a03fc083000501f6ab1800280f73bb40014079930a000a03bcd8b000501d6845800280e357d4001406dab5e000a033d161000501969e6800280c7082400140618b6a000a02ec59f0005015e2db800280ab138c001404f8ec6000a026c5d5000501062e980028073174400140378b9e000a01ac5a1000500be017911101f64402017c14100aa43fa016c02d2222035488a402d828205448914029805246740f28fc28053035c0ee8fbc804f19bc05e40218002260c0a491a10d62468a00cd139201e133c882400980c201ba002c4b502e9000e002800900060f6400c83fd006e00840ea80d9006a3f92010c1cf0042031c0018019006e0ff40148009000a009c00082e1057604641a140198116000c0148005004e025400c81cf0cae5dec01683cf005e06dc1a1881d064100be013834b103a0cf2016c009021d006604a802900120014149801905ae0a3415d4019812a009c014812f0bd227d43d0868124ee00b2001c02900060024002802100320ba411c82c1005e00e49848067110604ca01cc02900e100660148071005208fc0018009000a009c0d38021007202640338018807300a404480032e3e001201ac255109500a600280292e5601ec0078009004e008401a82e902ce02641e480670082022a01ac00500525cac01c807d006a0f3c007802700420e2c020c305043100e601a800500525cac03d80d907c2003c20380270002010411788bf011600e41bb4041800a00a4b95807b01b20f8400784070012009c0d380010486044401cc1f9023d00d6007800500525cac004802705820b24060830501d6022a019c653006300349874029800a00043a58027034e05bc004c005001200041148ea90052030c06c8107039e0a144ba400d800201dc006402dac1e08b2014c00507ba000415f843d08be23e2002c005083600a401381a7004200dc0168765001e10c40cf8693216100b604a802d004e082c0e7841b1cda10740fd980f0f5d00b6002843900510016002807c8053022c07083030002106c05a4005804200b400280410052009c0d3800f00620ccc01981cf086228c401a4033882200a403d800f006200840168005008200cc01ac39504fe1a0c01097fb2ff225843fe85950186157c5e18f1305f900ce341800f004e386451887fb0ffa05940b592e524fe368c123936701720b22018c021005a0014020802705520ebc18e89bf1b2d00b601480eb0082009c0d38031004200b400086830d2609f2018c00f005100b6020802700420aa415592f9011900a620880270042000c044802901d20c1c12582a90682046c0b9402988220224001800101da00b420d8028805b00040108585018d009e0138240805300043b492c725ae4732013c0010012029c13c8033006a1a4c02b841b004e00c40108039071a093400180290816052c415802d027a1e7a01cc001006203fa01ac027001200046d483e101b25dec03a80a70fda13940f4810d027a072c03c81871152544cb1a80ad01e642ca019c0270012000401987c107c20364bbd86a900ea029c272814f0ca612d2019c69308360004871803101d200241c680a7004e000413c824d298258ec39f84e50a421732018c02700de0f6c96a80010a66))) (q (ReplayFast.packedGroup 5 0x2e8e3901d241241248c6803d24a9001e00280071bca00044ac805500161ed4b99804502a24b32005c00700aa0014025845100e2000a003c055040a0054002800300ba002c003864900f61cb433392c90d56144c92e877b09da09ca005c2670009001e0018005002a001c053806f006e040400082f700f61cac3968519005207ac07b8a1c800f00dc274892102d10016004805500020434002800b002600ac0358007002d004e001800900aa00040188011130e17dc43c80488017001402a8001002617b431186290062002a009c05524360732005c02500c60072002c1cd00660154005801326f2486c00240138066002c0048001021a01541788275263a0012005c03300aa017c05f4003801201540008003089a004c0058ef9014e576c019811d021a01ac010804f04e21aac02984fe8017015400580130012000400f81d5006a019c03a809129664d04011810104ce0224122812100ee0132011c01300120244033806d000204340aa8021a9820bc403c86aa803f0154009800328a20024010815d003e27bc99480550026000ca28844d004602bc066402380aa000c22680be804301bc01081cd2782059402a800b00260024001945113de00cc03e844d010e0334136808f04b60d641e4807f0f2a06f407a4021839a004c037803300aa002c0019451089a002400080cd04da0afc4a5825120ae416407d905c802701540098003089a001c4888031002b015488f913701f6443a009c00b0026002c32f80550006113400a8017010e00840ff86b5222d008601086b5221203ec8984021820644ba00bc17b0d6a009a00ac0550002436c085800121bd004e0048001298653ac086400b80aa005c9f280150026000c2268009000200848e29019233e00c400591792372133c3298101014e016c8e3812d00de0b6409c8c728043005c00a801300664b3200bc05500061134102401580260154003913e80270154001844d0002003c003891128a200c409a86b90029003e02a800f002603340bf40138d7e0154000803303dd003e02a8001001e1ac435f91a303ba1ed2007c055000200fc0bf87b5013a0082001c00f0cce44fc0008003258e003c33380130bda015400b86b9239a5e3c0188134802f000400192c7001e199c00985ed00aa496cbc78031002b484409d922c8027004c35886bf239d004e92b86b52391003e00192c70bda015400080070062004c33387b5007e07c435a86bf008a03ec9044003801e013c01182010012000402b875f075a0e84b9b800300aa199c3498014800717bc2f6805500024f442359589261e410400140158026024c07140138f2e01a404b8058801f) (q (ReplayFast.packedGroup 2 0x12004c005000e01a40018064800b001c00180510212002400294690245002602e9516800f000c01780030166000c05d40058006000402080610075000e001805d0012015400080050202001c9f294c300620034008812d1306557c05386330bda244403084e927c622d4046803908a2003c00580190369) (ReplayFast.packedGroup 1 0x280ab0cd2000c000819b0036048a002c005001251cc0038003005a001400494732226001c001912d02864482003c0071bca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38195 : (runProg 6 (evenMask 217) (s38195,get4 s38195 0) p38195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h72 h80 h84 h92 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R Z6882 u64 64),(R u1 Z3 1)⟩,⟨Z768,(R Z4596 u102 102),(R Z7751 u108 108),Z768⟩,⟨(R u93 Z1583 93),Z5447,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),Z6212,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3868,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨(R u29 Z1056 29),Z4972,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1826,(R (R Z5565 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6362,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u72 Z386 72),Z4163,(R (R Z7445 u16 16) u80 80),(R u72 Z386 72)⟩,⟨Z1203,Z5102,Z1203,Z1203⟩,⟨Z2157,(R (R Z5709 u39 39) u103 103),Z2157,Z2157⟩,⟨(R Z3020 u60 60),(R Z6524 u92 92),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z543,(R (R Z4392 u39 39) u103 103),(R Z7596 u64 64),Z543⟩,⟨(R Z1411 u92 92),Z5229,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6004 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,Z6696,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,Z7055,(R u65 Z26 65)⟩,⟨(R Z904 u20 20),(R (R Z4647 u39 39) u103 103),(R Z7778 u108 108),(R Z904 u20 20)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z5473 u39 39) u102 102) u103 103),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2550 113),Z6258,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z3943 u39 39) u103 103),(R Z7361 u64 64),(R u72 Z180 72)⟩,⟨Z1114,Z4996,Z1114,Z1114⟩,⟨Z1848,(R (R Z5600 u39 39) u103 103),Z1848,Z1848⟩,⟨Z2828,Z6410,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z441 65),Z4215,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u65 Z441 65)⟩,⟨Z1278,Z5128,Z1278,Z1278⟩,⟨Z2193,(R (R (R Z5753 u39 39) u102 102) u103 103),Z2193,Z2193⟩,⟨Z3043,Z6564,Z3043,Z3043⟩⟩,⟨⟨Z562,Z4446,Z7647,Z562⟩,⟨(R u93 Z1484 93),Z5253,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z6046,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3451,(R (R (R Z6782 u16 16) u80 80) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7136 u64 64),(R u1 Z44 1)⟩,⟨Z955,Z4910,(R Z7816 u64 64),Z955⟩,⟨Z1723,Z5510,Z1723,Z1723⟩,⟨(R u49 Z2588 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z4083,(R (R Z7407 u16 16) u80 80),Z244⟩,⟨Z1145,(R Z5028 u102 102),Z1145,Z1145⟩,⟨Z1925,(R (R Z5626 u39 39) u103 103),Z1925,Z1925⟩,⟨(R u56 Z2856 56),Z6444,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z489,Z4318,(R (R Z7479 u16 16) u80 80),Z489⟩,⟨Z1323,(R Z5158 u102 102),Z1323,Z1323⟩,⟨(R Z2240 u108 108),(R Z5801 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6598 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z593,Z4486,(R Z7671 u108 108),Z593⟩,⟨Z1500,(R Z5284 u102 102),Z1500,Z1500⟩,⟨Z2435,Z6094,Z2435,Z2435⟩,⟨Z3496,Z6821,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R (R Z7197 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u84 Z1019 84),Z4932,(R Z7851 u64 64),(R u84 Z1019 84)⟩,⟨Z1799,Z5535,Z1799,Z1799⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z314,Z4123,(R (R Z7428 u16 16) u80 80),Z314⟩,⟨Z1173,(R Z5064 u102 102),Z1173,Z1173⟩,⟨(R u56 Z2047 56),Z5671,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z2952 62),Z6480,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z510,Z4350,(R Z7532 u108 108),Z510⟩,⟨Z1362,Z5210,Z1362,Z1362⟩,⟨(R u45 Z2302 45),Z5964,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3263,(R Z6644 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z694 u16 16),Z4551,(R (R Z7714 u92 92) u108 108),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),Z5425,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),Z6150,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3572,Z6851,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R (R Z6936 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z774 u80 80),(R Z4600 u102 102),Z7755,(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z5454,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6222,Z2522,Z2522⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3876,Z7320,(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1077 93),Z4979,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z5572,Z1830,Z1830⟩,⟨(R u62 Z2752 62),(R Z6374 u108 108),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u72 Z395 72),Z4188,(R (R Z7449 u16 16) u80 80),(R u72 Z395 72)⟩,⟨(R u84 Z1228 84),(R (R Z5107 u39 39) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2170,(R Z5720 u102 102),Z2170,Z2170⟩,⟨(R Z3024 u60 60),Z6538,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z547,Z4426,(R Z7616 u108 108),Z547⟩,⟨Z1419,Z5236,Z1419,Z1419⟩,⟨Z2329,Z6014,Z2329,Z2329⟩,⟨Z3357,(R Z6706 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R (R Z7068 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z920 84),Z4654,(R Z7786 u64 64),(R u84 Z920 84)⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5480 u102 102),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2554 113),(R Z6266 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4054,(R Z7376 u64 64),(R u72 Z185 72)⟩,⟨Z1120,(R (R Z5004 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1856,Z5607,Z1856,Z1856⟩,⟨(R (R Z2836 u103 103) u120 120),Z6418,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z459,(R (R Z4223 u39 39) u103 103),(R (R Z7466 u16 16) u80 80),Z459⟩,⟨(R u93 Z1292 93),Z5133,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,(R (R Z5761 u39 39) u103 103),Z2205,Z2205⟩,⟨(R u124 Z3080 124),(R Z6574 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z567,Z4466,Z7654,Z567⟩,⟨(R u93 Z1488 93),Z5261,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R Z6058 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3456,(R (R Z6787 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,Z7159,(R u65 Z64 65)⟩,⟨(R Z960 u20 20),Z4915,(R Z7823 u108 108),(R Z960 u20 20)⟩,⟨Z1752,Z5516,Z1752,Z1752⟩,⟨(R u113 Z2602 113),(R (R Z6304 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z265,(R Z4088 u102 102),(R (R Z7413 u16 16) u80 80),Z265⟩,⟨Z1149,(R (R Z5035 u39 39) u103 103),Z1149,Z1149⟩,⟨Z1936,Z5638,Z1936,Z1936⟩,⟨(R (R u56 Z2864 56) u64 64),Z6456,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z497,Z4327,(R (R Z7484 u16 16) u80 80),Z497⟩,⟨Z1341,(R (R Z5165 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2246,(R (R Z5818 u39 39) u103 103),Z2246,Z2246⟩,⟨Z3211,Z6606,Z3211,Z3211⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4494,(R Z7677 u64 64),(R (R Z615 u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5291 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6114,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3503,(R Z6834 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R u84 Z1027 84),Z4955,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1813 u103 103),(R Z5542 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6332 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u72 Z328 72),Z4136,(R (R Z7432 u16 16) u80 80),(R u72 Z328 72)⟩,⟨Z1184,Z5068,Z1184,Z1184⟩,⟨(R u109 Z2110 109),(R Z5675 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2965 62),(R Z6489 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z518,Z4370,(R Z7547 u108 108),Z518⟩,⟨Z1375,(R (R Z5214 u39 39) u103 103),Z1375,Z1375⟩,⟨(R (R u45 Z2312 45) u61 61),Z5974,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3314 u120 120) u126 126),Z6656,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4559 u39 39) u103 103),(R Z7724 u92 92),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z5432,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2504 49),Z6178,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3581,Z6857,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R (R Z6941 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4622 u39 39) u103 103),(R Z7765 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6238,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3880,(R Z7336 u108 108),(R (R Z166 u8 8) u20 20)⟩,⟨Z1091,(R (R Z4983 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1834,Z5588,Z1834,Z1834⟩,⟨(R (R Z2783 u102 102) u120 120),Z6386,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z402 72),Z4199,(R (R Z7453 u16 16) u80 80),(R u72 Z402 72)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5116,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z2182,(R (R Z5727 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u124 Z3030 124),Z6548,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z554,Z4431,(R Z7634 u92 92),Z554⟩,⟨(R u29 Z1468 29),Z5240,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z6022,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,Z6766,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R (R Z7080 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z924 84),Z4690,(R Z7797 u108 108),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5487 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6276,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4065,(R Z7391 u64 64),(R u1 Z195 1)⟩,⟨Z1134,Z5011,Z1134,Z1134⟩,⟨(R Z1865 u108 108),Z5611,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2841 56),Z6426,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z472,Z4231,(R (R (R Z7470 u16 16) u80 80) u108 108),Z472⟩,⟨Z1307,Z5141,Z1307,Z1307⟩,⟨Z2212,Z5768,Z2212,Z2212⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6582,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z574,Z4474,(R Z7660 u108 108),Z574⟩,⟨(R u93 Z1492 93),(R Z5268 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),(R Z6074 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3463,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R (R Z7188 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z970 84),Z4923,(R (R Z7829 u64 64) u108 108),(R u84 Z970 84)⟩,⟨(R Z1761 u102 102),(R Z5523 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2612 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4094,(R (R Z7419 u16 16) u80 80),(R u72 Z276 72)⟩,⟨Z1155,Z5046,Z1155,Z1155⟩,⟨Z1945,(R (R Z5655 u39 39) u103 103),Z1945,Z1945⟩,⟨(R u49 Z2902 49),Z6464,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z501,(R Z4335 u102 102),(R Z7494 u108 108),Z501⟩,⟨Z1353,Z5172,Z1353,Z1353⟩,⟨Z2253,(R (R Z5831 u39 39) u103 103),Z2253,Z2253⟩,⟨(R (R Z3235 u61 61) u64 64),Z6616,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4519 u102 102),(R (R Z7690 u92 92) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5298,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2475,Z6122,Z2475,Z2475⟩,⟨Z3527,(R Z6841 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R (R Z7293 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4960,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1818,(R (R (R Z5551 u39 39) u102 102) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4151,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u72 Z334 72)⟩,⟨Z1193,Z5090,Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2986 124),(R Z6498 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z525,Z4382,(R (R Z7551 u64 64) u108 108),Z525⟩,⟨Z1381,Z5221,Z1381,Z1381⟩,⟨(R u109 Z2316 109),Z5984,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,Z6664,Z3320,Z3320⟩⟩,⟨⟨Z722,Z4568,(R Z7740 u64 64),Z722⟩,⟨(R u29 Z1565 29),Z5436,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z6188,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,(R Z6864 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,Z6976,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4630 u39 39) u103 103),Z7771,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5465 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z6246,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3884,(R Z7345 u92 92),(R u84 Z175 84)⟩,⟨Z1105,Z4991,Z1105,Z1105⟩,⟨Z1838,Z5593,Z1838,Z1838⟩,⟨Z2787,Z6396,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4206,(R (R Z7457 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u72 Z1241 72),Z5121,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2186 u108 108),Z5737,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3034 124),Z6556,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z558,(R (R Z4438 u39 39) u103 103),Z7643,Z558⟩,⟨(R u29 Z1474 29),(R Z5249 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6034,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3422,(R Z6772 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7105,(R u1 Z40 1)⟩,⟨Z929,Z4906,Z7804,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6288,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4074,(R (R Z7402 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1141,(R (R (R Z5021 u39 39) u102 102) u103 103),Z1141,Z1141⟩,⟨(R Z1870 u108 108),(R Z5619 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2847 56),Z6434,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z478,Z4252,(R (R Z7474 u16 16) u80 80),Z478⟩,⟨Z1316,(R Z5148 u102 102),Z1316,Z1316⟩,⟨(R Z2236 u108 108),(R (R (R Z5791 u39 39) u102 102) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6590,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z581,(R Z4479 u102 102),(R Z7667 u108 108),Z581⟩,⟨(R u93 Z1496 93),(R (R (R Z5277 u39 39) u102 102) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6084,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3489,Z6813,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z3794,(R (R Z7193 u16 16) u80 80),Z87⟩,⟨Z980,(R Z4928 u102 102),Z7843,Z980⟩,⟨Z1785,Z5527,Z1785,Z1785⟩,⟨(R u113 Z2616 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4117,(R (R Z7424 u16 16) u80 80),(R u72 Z287 72)⟩,⟨Z1167,Z5060,Z1167,Z1167⟩,⟨Z2030,Z5662,Z2030,Z2030⟩,⟨(R u113 Z2933 113),Z6472,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z506,(R (R Z4340 u39 39) u103 103),(R Z7520 u92 92),Z506⟩,⟨(R Z1357 u92 92),Z5182,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2266 u60 60),Z5856,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3246,(R Z6636 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4524 u39 39) u103 103),(R Z7706 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5421,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6138,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3540,(R Z6847 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u65 Z125 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4967,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1822,(R Z5558 u102 102),Z1822,Z1822⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6350,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4158 u39 39) u103 103),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u72 Z380 72)⟩,⟨Z1198,Z5095,Z1198,Z1198⟩,⟨Z2150,Z5692,Z2150,Z2150⟩,⟨Z2999,(R (R Z6508 u92 92) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z536,(R Z4386 u102 102),Z7572,Z536⟩,⟨(R Z1407 u92 92),Z5225,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),Z5994,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3328,Z6680,Z3328,Z3328⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4590 u39 39) u102 102) u103 103),(R Z7747 u64 64),(R Z746 u16 16)⟩,⟨(R u29 Z1569 29),Z5443,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),Z6200,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3613,Z6870,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z6921 u92 92),(R u1 Z4 1)⟩,⟨(R Z771 u80 80),(R Z4597 u102 102),(R Z7752 u108 108),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),Z5448,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6216,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3873,Z7307,(R u65 Z130 65)⟩,⟨Z1065,Z4973,Z1065,Z1065⟩,⟨Z1827,Z5566,Z1827,Z1827⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6364,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u72 Z389 72),Z4167,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u72 Z389 72)⟩,⟨(R u56 Z1205 56),Z5103,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2158,(R (R (R Z5717 u39 39) u102 102) u103 103),Z2158,Z2158⟩,⟨(R Z3021 u60 60),(R Z6528 u92 92),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z544,Z4402,Z7607,Z544⟩,⟨Z1412,Z5230,Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z6008,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,(R Z6698 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,(R Z7057 u92 92),(R u65 Z27 65)⟩,⟨(R Z905 u20 20),(R (R Z4648 u39 39) u103 103),(R (R Z7781 u64 64) u108 108),(R Z905 u20 20)⟩,⟨(R Z1654 u92 92),(R Z5474 u102 102),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2551 113),Z6260,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4050,(R Z7363 u108 108),(R u84 Z181 84)⟩,⟨Z1117,Z4997,Z1117,Z1117⟩,⟨Z1850,Z5601,Z1850,Z1850⟩,⟨Z2831,Z6412,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),(R Z4219 u102 102),(R (R Z7462 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R Z5129 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,(R Z5754 u102 102),Z2197,Z2197⟩,⟨Z3044,(R Z6568 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z563,Z4447,Z7648,Z563⟩,⟨(R u93 Z1485 93),Z5257,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),Z6050,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3452,(R (R Z6783 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7144 u64 64),(R u1 Z45 1)⟩,⟨(R Z957 u20 20),(R Z4912 u102 102),(R Z7818 u108 108),(R Z957 u20 20)⟩,⟨Z1733,(R Z5512 u102 102),Z1733,Z1733⟩,⟨(R u49 Z2589 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,(R Z4085 u102 102),(R (R Z7409 u16 16) u80 80),Z247⟩,⟨Z1146,(R (R Z5029 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1927,(R (R Z5627 u39 39) u103 103),Z1927,Z1927⟩,⟨(R u56 Z2859 56),(R Z6446 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z491,Z4322,(R (R Z7480 u16 16) u80 80),Z491⟩,⟨Z1327,(R Z5159 u102 102),Z1327,Z1327⟩,⟨Z2241,(R Z5806 u102 102),Z2241,Z2241⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6600 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4487,(R (R Z7672 u64 64) u108 108),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1501 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2456 u64 64),(R Z6098 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3498,(R Z6822 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R (R Z7198 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u84 Z1021 84),Z4936,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1800,Z5536,Z1800,Z1800⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6326 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z317,Z4124,(R (R Z7429 u16 16) u80 80),Z317⟩,⟨Z1175,(R (R Z5065 u39 39) u103 103),Z1175,Z1175⟩,⟨(R u72 Z2074 72),(R (R (R Z5672 u39 39) u102 102) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u62 Z2953 62),Z6484,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z511,Z4366,Z7533,Z511⟩,⟨Z1368,Z5211,Z1368,Z1368⟩,⟨(R u45 Z2303 45),Z5968,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3296 124),(R Z6648 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4555 u102 102),(R Z7718 u92 92),(R Z695 u16 16)⟩,⟨(R Z1552 u126 126),Z5426,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2497 49),Z6154,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3575,Z6852,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,(R (R Z6938 u16 16) u80 80),(R u1 Z14 1)⟩,⟨Z776,(R Z4618 u102 102),(R Z7758 u64 64),Z776⟩,⟨(R u93 Z1594 93),(R Z5455 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6224,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3877,Z7323,(R Z163 u8 8)⟩,⟨(R u93 Z1082 93),Z4980,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z5576,Z1831,Z1831⟩,⟨(R u62 Z2754 62),(R Z6376 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u72 Z398 72),Z4194,(R (R Z7450 u16 16) u80 80),(R u72 Z398 72)⟩,⟨Z1229,Z5109,Z1229,Z1229⟩,⟨Z2171,(R Z5724 u102 102),Z2171,Z2171⟩,⟨(R u124 Z3026 124),(R Z6542 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z548,Z4427,(R (R Z7617 u64 64) u108 108),Z548⟩,⟨Z1425,Z5237,Z1425,Z1425⟩,⟨(R u45 Z2330 45),Z6016,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R Z6708 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R (R Z7070 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z921 84),Z4656,Z7787,(R u84 Z921 84)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z5481 u39 39) u103 103),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2555 113),(R Z6268 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4055,(R Z7378 u108 108),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1121,Z5005,Z1121,Z1121⟩,⟨Z1857,(R Z5608 u102 102),Z1857,Z1857⟩,⟨(R (R Z2837 u103 103) u120 120),Z6420,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z465,(R (R Z4224 u39 39) u103 103),(R (R (R Z7467 u16 16) u64 64) u80 80),Z465⟩,⟨(R u93 Z1293 93),Z5137,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R (R Z5762 u39 39) u103 103),Z2209,Z2209⟩,⟨(R u124 Z3083 124),(R Z6576 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z568,Z4467,Z7655,Z568⟩,⟨(R u93 Z1489 93),Z5262,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z6062,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3458,(R (R Z6788 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R Z7169 u64 64),(R u65 Z65 65)⟩,⟨(R u84 Z967 84),Z4916,(R Z7824 u108 108),(R u84 Z967 84)⟩,⟨Z1753,Z5520,Z1753,Z1753⟩,⟨(R u113 Z2603 113),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,(R (R Z4090 u39 39) u103 103),(R (R Z7415 u16 16) u80 80),Z267⟩,⟨Z1151,Z5037,Z1151,Z1151⟩,⟨Z1937,Z5642,Z1937,Z1937⟩,⟨(R (R u56 Z2865 56) u64 64),Z6458,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z498,Z4330,(R (R (R Z7485 u16 16) u64 64) u80 80),Z498⟩,⟨Z1343,(R (R Z5166 u39 39) u103 103),Z1343,Z1343⟩,⟨Z2247,(R (R Z5822 u39 39) u103 103),Z2247,Z2247⟩,⟨(R (R Z3232 u61 61) u64 64),Z6610,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4510,Z7678,(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1505 29),Z5292,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6116,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3505,(R Z6835 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R Z7227 u92 92),(R u1 Z102 1)⟩,⟨(R u84 Z1028 84),(R Z4957 u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1814 u103 103),(R (R Z5543 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2682 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z329 72),Z4138,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u72 Z329 72)⟩,⟨Z1186,Z5072,Z1186,Z1186⟩,⟨(R u109 Z2115 109),(R Z5679 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2970 u60 60),(R Z6490 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z519,Z4374,(R Z7548 u108 108),Z519⟩,⟨Z1376,Z5215,Z1376,Z1376⟩,⟨(R u109 Z2313 109),Z5976,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,Z6658,Z3317,Z3317⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4560 u39 39) u103 103),Z7733,(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z5433,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z6180,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3582,Z6858,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R (R Z6944 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4623 u39 39) u103 103),(R Z7767 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1627 u16 16),Z5459,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2527 49),Z6240,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3881,Z7338,(R (R Z167 u8 8) u20 20)⟩,⟨Z1095,Z4985,Z1095,Z1095⟩,⟨Z1835,(R Z5589 u102 102),Z1835,Z1835⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6388,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4202,(R (R (R Z7454 u16 16) u80 80) u108 108),(R (R u72 Z403 72) u80 80)⟩,⟨(R u72 Z1235 72),(R Z5118 u102 102),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2183 u108 108),(R (R Z5731 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3031 124),Z6550,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z555,Z4432,(R (R Z7636 u92 92) u108 108),Z555⟩,⟨(R u29 Z1470 29),Z5241,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z6024,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,Z6767,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7082,(R u1 Z37 1)⟩,⟨(R u84 Z925 84),Z4691,(R Z7798 u108 108),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5488,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6278,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),Z4066,(R (R Z7398 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1136,(R Z5012 u102 102),Z1136,Z1136⟩,⟨(R Z1866 u108 108),Z5616,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2843 56),Z6428,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z475,Z4234,(R (R (R Z7471 u16 16) u80 80) u108 108),Z475⟩,⟨Z1309,Z5142,Z1309,Z1309⟩,⟨Z2215,Z5773,Z2215,Z2215⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6584,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z575,Z4475,Z7661,Z575⟩,⟨(R u93 Z1493 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),(R Z6076 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3465,Z6801,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R (R Z7190 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z971 84),Z4924,(R (R Z7831 u64 64) u108 108),(R u84 Z971 84)⟩,⟨Z1762,(R (R Z5524 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2613 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,Z4095,(R (R Z7421 u16 16) u80 80),Z281⟩,⟨Z1158,Z5050,Z1158,Z1158⟩,⟨Z1947,Z5656,Z1947,Z1947⟩,⟨(R u113 Z2921 113),(R Z6466 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z502,(R Z4336 u102 102),(R Z7505 u108 108),Z502⟩,⟨(R Z1354 u92 92),Z5173,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2255,Z5838,Z2255,Z2255⟩,⟨(R Z3237 u61 61),Z6624,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4520 u102 102),(R Z7692 u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5302,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6128 u92 92),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3528,Z6842,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3850,(R (R (R Z7296 u16 16) u80 80) u92 92),(R u65 Z116 65)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4961,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1819,(R Z5552 u102 102),Z1819,Z1819⟩,⟨(R u113 Z2720 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z340,Z4152,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z340⟩,⟨Z1195,Z5091,Z1195,Z1195⟩,⟨Z2133,(R (R Z5686 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u124 Z2987 124),(R Z6500 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z529,Z4383,(R Z7565 u64 64),Z529⟩,⟨Z1383,Z5222,Z1383,Z1383⟩,⟨(R u109 Z2317 109),(R Z5988 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3321,Z6666,Z3321,Z3321⟩⟩,⟨⟨Z724,Z4587,(R Z7741 u108 108),Z724⟩,⟨(R u29 Z1566 29),Z5437,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),(R Z6192 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3594,(R Z6865 u108 108),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z6987 u92 92),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4631 u39 39) u103 103),(R Z7775 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5466,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z6248,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z176,Z3885,(R (R Z7346 u92 92) u108 108),Z176⟩,⟨Z1107,(R Z4993 u102 102),Z1107,Z1107⟩,⟨Z1840,Z5597,Z1840,Z1840⟩,⟨(R u56 Z2794 56),Z6402,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4207,(R (R Z7458 u16 16) u80 80),(R u1 Z414 1)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5122,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z2187,Z5738,Z2187,Z2187⟩,⟨(R u124 Z3035 124),Z6558,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z559,(R (R Z4439 u39 39) u103 103),Z7644,Z559⟩,⟨(R u29 Z1475 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),Z6036,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,Z6774,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7108,(R u1 Z41 1)⟩,⟨Z934,Z4907,Z7808,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5498,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6290 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4075,(R (R Z7403 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1142,(R Z5022 u102 102),Z1142,Z1142⟩,⟨(R Z1894 u39 39),(R Z5620 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2850 56),Z6436,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z483,Z4314,(R (R Z7475 u16 16) u80 80),Z483⟩,⟨Z1317,(R (R Z5149 u39 39) u103 103),Z1317,Z1317⟩,⟨(R Z2237 u108 108),(R (R (R Z5795 u39 39) u102 102) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6592,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z585,(R (R Z4482 u39 39) u103 103),(R Z7668 u108 108),Z585⟩,⟨(R u93 Z1497 93),(R Z5278 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),Z6086,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3491,(R Z6818 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3797,(R (R Z7194 u16 16) u80 80),Z88⟩,⟨Z988,(R (R Z4929 u39 39) u103 103),(R Z7845 u64 64),Z988⟩,⟨(R Z1786 u39 39),Z5531,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z4118,(R (R Z7425 u16 16) u80 80),Z290⟩,⟨Z1170,Z5061,Z1170,Z1170⟩,⟨Z2041,(R (R Z5664 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z6474,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z507,Z4345,(R (R Z7521 u64 64) u92 92),Z507⟩,⟨Z1358,Z5186,Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z5954,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3258,(R Z6638 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4527,(R Z7707 u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5422 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R Z6142 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3555,Z6848,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,(R (R Z7302 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4968,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1823,(R (R Z5559 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u62 Z2742 62),Z6352,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4159 u39 39) u103 103),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u72 Z382 72)⟩,⟨Z1199,Z5096,Z1199,Z1199⟩,⟨Z2151,Z5693,Z2151,Z2151⟩,⟨Z3011,(R Z6512 u92 92),Z3011,Z3011⟩⟩,⟨⟨Z539,(R Z4387 u102 102),Z7576,Z539⟩,⟨(R Z1408 u92 92),(R Z5226 u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),Z5996,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3331,(R Z6685 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4591 u39 39) u102 102) u103 103),(R Z7748 u108 108),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),Z5444,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z6204,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,Z6874,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R (R Z6932 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z772 u80 80),(R Z4598 u102 102),(R (R Z7753 u64 64) u108 108),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),Z5449,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6218,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z139,Z3874,(R Z7309 u92 92),Z139⟩,⟨(R u93 Z1070 93),Z4974,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z5567,Z1828,Z1828⟩,⟨(R u56 Z2750 56),Z6366,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z391 72),Z4168,(R (R Z7447 u16 16) u80 80),(R u72 Z391 72)⟩,⟨(R u56 Z1210 56),Z5104,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2159,(R Z5718 u102 102),Z2159,Z2159⟩,⟨(R Z3022 u60 60),Z6534,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z545,Z4418,(R Z7613 u108 108),Z545⟩,⟨Z1414,Z5234,Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z6010,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,Z6702,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,Z7066,(R u65 Z28 65)⟩,⟨(R Z906 u20 20),Z4650,Z7782,(R Z906 u20 20)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5475 u102 102),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2552 113),Z6262,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z182,Z4051,(R Z7369 u64 64),Z182⟩,⟨Z1118,Z5001,Z1118,Z1118⟩,⟨Z1851,Z5602,Z1851,Z1851⟩,⟨(R (R Z2834 u103 103) u120 120),Z6414,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4220 u102 102),(R (R Z7463 u16 16) u80 80),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R Z5755 u102 102),Z2198,Z2198⟩,⟨Z3051,Z6570,Z3051,Z3051⟩⟩,⟨⟨Z564,Z4449,(R Z7651 u64 64),Z564⟩,⟨(R u93 Z1486 93),(R Z5259 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6052,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3454,(R (R Z6784 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7153 u108 108),(R u65 Z62 65)⟩,⟨(R Z958 u20 20),(R (R Z4913 u39 39) u103 103),(R Z7819 u108 108),(R Z958 u20 20)⟩,⟨Z1735,(R (R Z5513 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2590 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z256,(R Z4086 u102 102),(R (R (R Z7410 u16 16) u64 64) u80 80),Z256⟩,⟨Z1147,(R (R Z5030 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1931,(R (R Z5631 u39 39) u103 103),Z1931,Z1931⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6452 u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z492,Z4325,(R (R Z7481 u16 16) u80 80),Z492⟩,⟨Z1329,(R Z5160 u102 102),Z1329,Z1329⟩,⟨Z2243,(R Z5810 u102 102),Z2243,Z2243⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6602 u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4491,Z7673,(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2457 u16 16),Z6102,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3500,Z6823,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3829,(R (R Z7199 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u84 Z1022 84),Z4952,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1811,Z5537,Z1811,Z1811⟩,⟨(R u124 Z2668 124),(R (R Z6328 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4130,(R (R Z7430 u16 16) u80 80),(R Z321 u8 8)⟩,⟨Z1181,Z5066,Z1181,Z1181⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z5673 u102 102),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u62 Z2963 62),Z6486,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z512,Z4367,(R Z7538 u64 64),Z512⟩,⟨Z1369,Z5212,Z1369,Z1369⟩,⟨(R u45 Z2305 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3297 124),(R (R Z6652 u64 64) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z696,(R Z4556 u102 102),(R Z7719 u92 92),Z696⟩,⟨Z1553,Z5430,Z1553,Z1553⟩,⟨(R u49 Z2500 49),Z6156,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3578,(R Z6855 u64 64),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R (R (R Z6939 u16 16) u80 80) u108 108),(R u1 Z15 1)⟩,⟨Z830,(R Z4619 u102 102),Z7759,Z830⟩,⟨(R u93 Z1595 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6228,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3878,(R Z7332 u92 92),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1083 93),Z4981,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,Z5580,Z1832,Z1832⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6378,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4195,(R (R Z7451 u16 16) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u72 Z1230 72),Z5110,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2179,(R (R Z5725 u39 39) u103 103),Z2179,Z2179⟩,⟨(R u124 Z3028 124),(R Z6544 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z550,Z4428,Z7619,Z550⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5238 u102 102),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2331 45),Z6018,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3372,(R (R Z6749 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z922 84),Z4670,(R Z7793 u64 64),(R u84 Z922 84)⟩,⟨Z1659,(R (R Z5482 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2556 113),Z6270,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4062,(R (R Z7382 u64 64) u108 108),(R u84 Z187 84)⟩,⟨Z1128,Z5006,Z1128,Z1128⟩,⟨Z1860,(R (R Z5609 u39 39) u103 103),Z1860,Z1860⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6422 u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z466,Z4226,(R (R (R Z7468 u16 16) u80 80) u108 108),Z466⟩,⟨(R u93 Z1299 93),(R Z5139 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,(R (R Z5763 u39 39) u103 103),Z2210,Z2210⟩,⟨(R u124 Z3089 124),Z6578,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z569,Z4470,Z7658,Z569⟩,⟨(R u93 Z1490 93),Z5263,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z6066,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3460,(R (R Z6789 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R (R Z7173 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z968 84),Z4920,(R (R Z7826 u64 64) u108 108),(R u84 Z968 84)⟩,⟨(R Z1759 u102 102),Z5521,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2604 113),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4091 u39 39) u103 103),(R (R (R Z7416 u16 16) u80 80) u108 108),(R Z270 u8 8)⟩,⟨Z1152,Z5041,Z1152,Z1152⟩,⟨Z1940,Z5646,Z1940,Z1940⟩,⟨(R (R u56 Z2866 56) u64 64),Z6460,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z499,Z4332,(R (R Z7486 u16 16) u80 80),Z499⟩,⟨Z1350,(R (R Z5167 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2249,(R (R Z5823 u39 39) u103 103),Z2249,Z2249⟩,⟨(R (R Z3233 u61 61) u64 64),Z6612,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4511,(R Z7681 u64 64),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1506 29),Z5293,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6118,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3506,(R (R Z6838 u64 64) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3845,(R Z7231 u108 108),(R u1 Z103 1)⟩,⟨(R u84 Z1031 84),(R (R Z4958 u39 39) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1815,Z5545,Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4142,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u72 Z331 72)⟩,⟨Z1190,Z5088,Z1190,Z1190⟩,⟨(R u109 Z2116 109),(R (R Z5680 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2975 124),(R Z6494 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z522,Z4378,(R Z7549 u108 108),Z522⟩,⟨Z1378,Z5216,Z1378,Z1378⟩,⟨(R u109 Z2314 109),Z5980,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,Z6660,Z3318,Z3318⟩⟩,⟨⟨(R Z720 u80 80),Z4562,Z7736,(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5434 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z6184,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3585,(R Z6862 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4627 u39 39) u103 103),(R Z7769 u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1628 u64 64),Z5463,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2528 49),Z6242,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3882,Z7341,(R u72 Z172 72)⟩,⟨Z1099,Z4986,Z1099,Z1099⟩,⟨Z1836,(R (R Z5590 u39 39) u103 103),Z1836,Z1836⟩,⟨(R (R Z2785 u102 102) u126 126),Z6390,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4203,(R (R Z7455 u16 16) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u84 Z1238 84),(R (R Z5119 u39 39) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2184 u108 108),Z5732,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3032 124),Z6552,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z556,(R Z4434 u102 102),(R Z7638 u92 92),Z556⟩,⟨(R u29 Z1471 29),Z5242,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6026 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3417,Z6770,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R Z7088 u108 108),(R u1 Z38 1)⟩,⟨Z926,Z4706,(R (R Z7802 u64 64) u108 108),Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5489,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6280,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4070,(R (R Z7399 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1139,(R (R Z5013 u39 39) u103 103),Z1139,Z1139⟩,⟨(R Z1868 u108 108),(R (R (R Z5617 u39 39) u102 102) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2844 56),Z6430,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z476,Z4250,(R (R (R Z7472 u16 16) u80 80) u108 108),Z476⟩,⟨Z1310,Z5143,Z1310,Z1310⟩,⟨Z2229,(R (R (R Z5789 u39 39) u102 102) u103 103),Z2229,Z2229⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z6586,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z579,Z4476,Z7662,Z579⟩,⟨(R u93 Z1494 93),Z5270,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6078,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3467,(R Z6805 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R (R (R Z7191 u16 16) u80 80) u92 92),(R u65 Z70 65)⟩,⟨(R u84 Z972 84),Z4925,Z7833,(R u84 Z972 84)⟩,⟨(R Z1763 u102 102),Z5525,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2614 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4096,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u72 Z284 72)⟩,⟨Z1160,Z5058,Z1160,Z1160⟩,⟨Z1949,Z5657,Z1949,Z1949⟩,⟨(R u113 Z2927 113),(R Z6468 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z503,(R (R Z4338 u39 39) u103 103),(R (R Z7515 u92 92) u108 108),Z503⟩,⟨(R Z1355 u92 92),Z5177,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2257,Z5842,Z2257,Z2257⟩,⟨Z3242,(R Z6630 u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4522 u39 39) u103 103),(R (R Z7696 u64 64) u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5306,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6130,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3531,Z6843,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3852,(R (R Z7298 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u84 Z1038 84),Z4965,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1820,(R Z5553 u102 102),Z1820,Z1820⟩,⟨Z2731,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z343,(R Z4154 u102 102),(R (R (R Z7439 u16 16) u80 80) u92 92),Z343⟩,⟨Z1196,(R Z5093 u102 102),Z1196,Z1196⟩,⟨Z2136,Z5687,Z2136,Z2136⟩,⟨(R u124 Z2988 124),(R Z6504 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z530,Z4384,(R Z7567 u92 92),Z530⟩,⟨Z1386,Z5223,Z1386,Z1386⟩,⟨(R u109 Z2318 109),Z5990,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,Z6668,Z3323,Z3323⟩⟩,⟨⟨Z742,Z4588,Z7742,Z742⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),Z6194,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3595,(R (R Z6868 u64 64) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,Z7023,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4632 u39 39) u103 103),(R Z7776 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5467,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6252 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3886,(R Z7348 u92 92),(R u72 Z178 72)⟩,⟨Z1108,(R (R Z4994 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1845,Z5598,Z1845,Z1845⟩,⟨(R u56 Z2796 56),Z6404,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4210,(R (R Z7459 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1254,Z5126,Z1254,Z1254⟩,⟨(R Z2188 u108 108),Z5742,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3038,Z6560,Z3038,Z3038⟩⟩,⟨⟨Z560,Z4442,(R Z7645 u108 108),Z560⟩,⟨(R u29 Z1477 29),Z5251,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6038,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3430,(R Z6778 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,Z7112,(R u1 Z42 1)⟩,⟨Z936,Z4908,Z7809,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5502,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6292 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4078,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u65 Z233 65)⟩,⟨Z1143,(R Z5023 u102 102),Z1143,Z1143⟩,⟨(R u109 Z1917 109),(R Z5624 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2852 56),Z6440,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z486,Z4315,(R (R Z7477 u16 16) u80 80),Z486⟩,⟨Z1321,Z5156,Z1321,Z1321⟩,⟨(R Z2238 u108 108),(R Z5796 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6594,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4483 u39 39) u103 103),(R Z7669 u108 108),(R Z587 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5279 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),Z6090,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3493,Z6819,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u1 Z89 1)⟩,⟨(R u84 Z1016 84),Z4930,(R Z7847 u64 64),(R u84 Z1016 84)⟩,⟨(R Z1788 u39 39),(R Z5533 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R Z298 u102 102),Z4119,(R (R Z7426 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1171,Z5062,Z1171,Z1171⟩,⟨(R u56 Z2042 56),Z5665,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,Z6476,Z2942,Z2942⟩⟩,⟨⟨Z508,Z4347,(R Z7524 u108 108),Z508⟩,⟨(R Z1359 u92 92),Z5208,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2299 45),Z5960,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3260,(R Z6640 u108 108),Z3260,Z3260⟩⟩,⟨⟨Z671,Z4531,(R Z7708 u92 92),Z671⟩,⟨(R u93 Z1531 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),(R Z6144 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3559,(R Z6849 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R (R Z7303 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1042,(R Z4970 u102 102),Z1042,Z1042⟩,⟨Z1824,(R (R Z5560 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u62 Z2743 62),Z6354,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4160 u39 39) u103 103),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u72 Z383 72)⟩,⟨Z1200,Z5097,Z1200,Z1200⟩,⟨Z2152,Z5697,Z2152,Z2152⟩,⟨Z3016,(R Z6516 u92 92),Z3016,Z3016⟩⟩,⟨⟨Z541,(R Z4388 u102 102),(R (R Z7581 u92 92) u108 108),Z541⟩,⟨(R Z1409 u92 92),(R (R Z5227 u39 39) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),Z5998,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,Z6690,Z3333,Z3333⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4592 u39 39) u102 102) u103 103),(R Z7749 u108 108),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5445 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R Z6206 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,Z6875,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R (R Z6934 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z773 u80 80),(R Z4599 u102 102),Z7754,(R Z773 u80 80)⟩,⟨(R u93 Z1592 93),Z5453,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6220,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z141,Z3875,Z7318,Z141⟩,⟨(R u93 Z1076 93),Z4978,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,Z5571,Z1829,Z1829⟩,⟨(R u62 Z2751 62),Z6368,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u72 Z392 72),Z4186,(R (R Z7448 u16 16) u80 80),(R u72 Z392 72)⟩,⟨(R u56 Z1216 56),(R Z5106 u102 102),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2161,(R Z5719 u102 102),Z2161,Z2161⟩,⟨(R Z3023 u60 60),Z6536,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z546,Z4422,(R Z7615 u108 108),Z546⟩,⟨Z1416,Z5235,Z1416,Z1416⟩,⟨(R u109 Z2328 109),Z6012,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,Z6704,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7067 u64 64),(R u65 Z29 65)⟩,⟨(R Z907 u20 20),Z4651,Z7783,(R Z907 u20 20)⟩,⟨(R Z1656 u80 80),(R Z5476 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2553 113),Z6264,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4052,(R Z7370 u108 108),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1119,(R Z5003 u102 102),Z1119,Z1119⟩,⟨Z1854,Z5603,Z1854,Z1854⟩,⟨(R Z2835 u120 120),Z6416,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,(R (R Z4222 u39 39) u103 103),(R (R Z7464 u16 16) u80 80),Z455⟩,⟨(R u93 Z1287 93),Z5131,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R Z5760 u102 102),Z2199,Z2199⟩,⟨(R u124 Z3079 124),Z6572,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z565,Z4450,(R Z7653 u108 108),Z565⟩,⟨(R u93 Z1487 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6054,Z2382,Z2382⟩,⟨Z3455,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R (R Z7157 u64 64) u108 108),(R u65 Z63 65)⟩,⟨(R Z959 u20 20),Z4914,(R (R Z7822 u64 64) u108 108),(R Z959 u20 20)⟩,⟨Z1736,Z5515,Z1736,Z1736⟩,⟨(R u49 Z2591 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z264,(R Z4087 u102 102),(R (R Z7411 u16 16) u80 80),Z264⟩,⟨Z1148,(R (R Z5031 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1934,Z5637,Z1934,Z1934⟩,⟨(R (R u56 Z2862 56) u64 64),Z6454,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z496,Z4326,(R (R (R Z7482 u16 16) u64 64) u80 80),Z496⟩,⟨Z1330,(R Z5164 u102 102),Z1330,Z1330⟩,⟨Z2244,(R (R Z5817 u39 39) u103 103),Z2244,Z2244⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6604 u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4492,Z7674,(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1503 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6108,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3501,(R Z6831 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R (R Z7200 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u84 Z1025 84),Z4954,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1812 u103 103),Z5541,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6330 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4134,(R (R Z7431 u16 16) u80 80),(R (R Z323 u8 8) u39 39)⟩,⟨Z1183,Z5067,Z1183,Z1183⟩,⟨(R u45 Z2084 45),(R Z5674 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2964 62),Z6488,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z513,Z4369,(R Z7546 u108 108),Z513⟩,⟨Z1370,(R Z5213 u102 102),Z1370,Z1370⟩,⟨(R u45 Z2306 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3309 124),Z6654,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z714,(R (R Z4558 u39 39) u103 103),(R Z7723 u92 92),Z714⟩,⟨(R u29 Z1554 29),Z5431,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),Z6162,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3579,(R Z6856 u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R (R Z6940 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4620 u102 102),(R Z7762 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z5457,Z1604,Z1604⟩,⟨(R u49 Z2525 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3879,Z7334,(R Z165 u20 20)⟩,⟨(R u93 Z1088 93),(R Z4982 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1833,Z5587,Z1833,Z1833⟩,⟨(R (R Z2782 u120 120) u126 126),Z6382,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4198,(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u84 Z1232 84),Z5114,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2180,(R (R Z5726 u39 39) u103 103),Z2180,Z2180⟩,⟨(R u124 Z3029 124),Z6546,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z551,Z4430,(R Z7629 u64 64),Z551⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5239 u39 39) u103 103),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6020,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3375,(R (R Z6764 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3718,(R (R Z7077 u16 16) u80 80),Z35⟩,⟨(R u84 Z923 84),Z4671,(R Z7795 u64 64),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5483 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6272,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z4063,Z7388,Z194⟩,⟨Z1133,Z5007,Z1133,Z1133⟩,⟨Z1863,Z5610,Z1863,Z1863⟩,⟨(R Z2839 u103 103),(R Z6424 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z471,Z4227,(R (R (R Z7469 u16 16) u80 80) u108 108),Z471⟩,⟨Z1304,(R (R Z5140 u39 39) u103 103),Z1304,Z1304⟩,⟨Z2211,(R (R Z5767 u39 39) u103 103),Z2211,Z2211⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6580,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z573,Z4472,(R Z7659 u64 64),Z573⟩,⟨(R u93 Z1491 93),Z5267,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2394 45),Z6070,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3462,(R (R Z6791 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,Z7176,(R u65 Z67 65)⟩,⟨(R u84 Z969 84),Z4922,(R Z7828 u108 108),(R u84 Z969 84)⟩,⟨(R Z1760 u102 102),Z5522,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2605 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4092 u39 39) u103 103),(R (R Z7418 u16 16) u80 80),(R u72 Z275 72)⟩,⟨Z1154,Z5042,Z1154,Z1154⟩,⟨Z1943,(R Z5654 u102 102),Z1943,Z1943⟩,⟨(R u49 Z2895 49),Z6462,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z500,(R Z4334 u102 102),(R (R (R Z7488 u16 16) u64 64) u80 80),Z500⟩,⟨Z1352,(R (R Z5171 u39 39) u103 103),Z1352,Z1352⟩,⟨Z2251,(R (R Z5827 u39 39) u103 103),Z2251,Z2251⟩,⟨(R (R Z3234 u61 61) u64 64),Z6614,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z618,Z4515,(R Z7684 u64 64),Z618⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5297,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2469,Z6120,Z2469,Z2469⟩,⟨Z3517,Z6840,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R Z7291 u64 64),(R u1 Z104 1)⟩,⟨(R u84 Z1034 84),Z4959,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1817 u103 103),Z5550,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4146,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u72 Z332 72)⟩,⟨Z1191,Z5089,Z1191,Z1191⟩,⟨(R u109 Z2121 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2976 124),(R Z6496 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z524,Z4381,(R Z7550 u108 108),Z524⟩,⟨Z1380,Z5217,Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z5982,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,Z6662,Z3319,Z3319⟩⟩,⟨⟨(R Z721 u80 80),Z4564,Z7737,(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6186,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,(R Z6863 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z6948 u92 92),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4628 u39 39) u103 103),Z7770,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5464 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z6244,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3883,(R Z7342 u64 64),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1101,Z4990,Z1101,Z1101⟩,⟨Z1837,Z5592,Z1837,Z1837⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6392,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4204,(R (R Z7456 u16 16) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5120,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R Z2185 u108 108),Z5733,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3033 124),Z6554,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z557,(R Z4435 u102 102),(R Z7641 u92 92),Z557⟩,⟨(R u29 Z1473 29),Z5246,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z6030,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3418,Z6771,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R Z7096 u92 92),(R u1 Z39 1)⟩,⟨Z927,Z4904,Z7803,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5493,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z6284,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4071,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u65 Z221 65)⟩,⟨Z1140,Z5020,Z1140,Z1140⟩,⟨(R Z1869 u108 108),(R Z5618 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2846 56),Z6432,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z477,Z4251,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z477⟩,⟨Z1311,Z5147,Z1311,Z1311⟩,⟨Z2235,(R (R (R Z5790 u39 39) u102 102) u103 103),Z2235,Z2235⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z6588,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z580,(R Z4478 u102 102),Z7663,Z580⟩,⟨(R u93 Z1495 93),Z5276,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),Z6082,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,Z6809,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R (R Z7192 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z979,Z4926,(R Z7839 u64 64),Z979⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4099,(R (R (R Z7423 u16 16) u80 80) u92 92),(R u72 Z285 72)⟩,⟨Z1165,Z5059,Z1165,Z1165⟩,⟨Z1950,Z5658,Z1950,Z1950⟩,⟨(R u113 Z2928 113),Z6470,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z504,(R (R Z4339 u39 39) u103 103),(R Z7517 u92 92),Z504⟩,⟨(R Z1356 u92 92),Z5178,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2260,Z5846,Z2260,Z2260⟩,⟨Z3244,(R Z6632 u108 108),Z3244,Z3244⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4523 u39 39) u103 103),(R (R Z7705 u92 92) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5419,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6134,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3536,Z6844,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R (R Z7299 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4966,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1821,(R Z5554 u102 102),Z1821,Z1821⟩,⟨Z2734,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z352 u103 103),(R Z4155 u102 102),(R (R (R Z7440 u16 16) u80 80) u92 92),(R Z352 u103 103)⟩,⟨Z1197,(R (R Z5094 u39 39) u103 103),Z1197,Z1197⟩,⟨Z2146,Z5688,Z2146,Z2146⟩,⟨(R Z2997 u126 126),(R (R Z6506 u92 92) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z531,(R Z4385 u102 102),(R Z7571 u108 108),Z531⟩,⟨Z1406,Z5224,Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z5992,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3326,Z6676,Z3326,Z3326⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4589 u39 39) u102 102) u103 103),Z7743,(R Z745 u16 16)⟩,⟨(R u29 Z1568 29),Z5442,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z6198,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3596,Z6869,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R Z7030 u64 64),(R u65 Z25 65)⟩,⟨Z883,(R (R Z4646 u39 39) u103 103),(R Z7777 u108 108),Z883⟩,⟨Z1641,Z5472,Z1641,Z1641⟩,⟨(R u113 Z2549 113),Z6256,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3923,(R (R Z7352 u64 64) u92 92),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1111,Z4995,Z1111,Z1111⟩,⟨Z1847,(R Z5599 u102 102),Z1847,Z1847⟩,⟨Z2802,(R Z6408 u92 92),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z440 65),Z4211,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),Z5127,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z5746,Z2189,Z2189⟩,⟨Z3042,Z6562,Z3042,Z3042⟩⟩,⟨⟨Z561,Z4443,Z7646,Z561⟩,⟨(R (R u29 Z1483 29) u61 61),Z5252,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2356 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,(R (R Z6781 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7126 u92 92),(R u1 Z43 1)⟩,⟨Z954,Z4909,(R Z7811 u64 64),Z954⟩,⟨Z1712,Z5509,Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4079,(R (R Z7406 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1144,(R Z5024 u102 102),Z1144,Z1144⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5625 u39 39) u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u56 Z2853 56),Z6442,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z488,Z4317,(R (R (R Z7478 u16 16) u64 64) u80 80),Z488⟩,⟨Z1322,(R (R (R Z5157 u39 39) u102 102) u103 103),Z1322,Z1322⟩,⟨(R Z2239 u108 108),(R Z5797 u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6596,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4484 u39 39) u103 103),(R Z7670 u108 108),(R Z588 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5280 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),Z6092,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3495,Z6820,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R (R Z7196 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u84 Z1018 84),Z4931,(R Z7850 u64 64),(R u84 Z1018 84)⟩,⟨Z1789,(R (R Z5534 u39 39) u103 103),Z1789,Z1789⟩,⟨Z2628,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z300,Z4122,(R (R (R Z7427 u16 16) u80 80) u108 108),Z300⟩,⟨Z1172,Z5063,Z1172,Z1172⟩,⟨(R u56 Z2044 56),Z5667,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,Z6478,Z2946,Z2946⟩⟩,⟨⟨Z509,Z4349,(R Z7530 u64 64),Z509⟩,⟨Z1360,Z5209,Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z5962,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3261,(R Z6642 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R Z693 u16 16),Z4550,(R (R Z7713 u92 92) u108 108),(R Z693 u16 16)⟩,⟨(R u93 Z1532 93),Z5424,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),Z6146,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3566,Z6850,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R (R Z7305 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R (R Z4971 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,(R (R Z5561 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6360 u92 92),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u72 Z385 72),Z4162,(R (R Z7444 u16 16) u80 80),(R u72 Z385 72)⟩,⟨Z1201,Z5101,Z1201,Z1201⟩,⟨Z2156,Z5701,Z2156,Z2156⟩,⟨Z3018,(R Z6520 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z542,(R (R Z4390 u39 39) u103 103),(R Z7590 u108 108),Z542⟩,⟨(R Z1410 u92 92),Z5228,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6002 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,Z6694,Z3335,Z3335⟩⟩,⟨⟨Z750,(R Z4595 u102 102),(R Z7750 u108 108),Z750⟩,⟨(R u93 Z1582 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),(R Z6208 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3616,(R Z6880 u64 64),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38195 ok38195)
