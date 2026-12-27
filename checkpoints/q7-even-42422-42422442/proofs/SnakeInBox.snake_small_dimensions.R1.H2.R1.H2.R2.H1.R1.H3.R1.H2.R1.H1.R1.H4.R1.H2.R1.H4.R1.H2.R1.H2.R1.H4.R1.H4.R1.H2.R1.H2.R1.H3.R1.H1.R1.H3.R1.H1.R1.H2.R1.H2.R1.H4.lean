import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s26644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (node (lf 26941189316623) (lf 138550008840236) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 738675560972320788) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980517037) (lf 107763145932836) (lf 16980517037) (lf 16980517037))) (node (node (lf 4899282953) (lf 14362632278) (lf 4899282953) (lf 4899282953)) (node (lf 93091568025198314593337380) (lf 138552693194836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 1098969578946330662) (lf 14430150867) (lf 14430150867)) (lf 139104664576181)) (node (node (lf 117110136348821) (lf 819750800632234030) (lf 117110136348821) (lf 117110136348821)) (node (lf 105565532897460) (lf 7527172396562072010796) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820701) (lf 1071971070926241872) (lf 6241820701) (lf 6241820701)) (lf 1148555360443678942)) (node (node (lf 88255274414891845003001860) (lf 1144026468625399884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806208975238779568176) (lf 792718755695558664) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 6493992581253686394892) (lf 7047258149) (lf 7047258149)) (lf 3391797))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 109963242962996) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 16845537300) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 130853024677926) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42333143932939) (lf 878296495806578716) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857885867424759956) (lf 954848888546983964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1071953478740197424) (lf 1761367) (lf 1761367)) (lf 13798700558169410289718)) (node (node (lf 118209782145159) (lf 900827139937992756) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 8855337970971087274030) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 1130538762373087342) (lf 8523620447) (lf 8523620447)) (lf 3514795)) (node (node (lf 127005875364007) (lf 1135024766928781398) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 10402988040) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 8781388847497343172622) (lf 7986815079) (lf 7986815079)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 10940022812) (lf 10000343173) (lf 10000343173)) (node (lf 62125695672361) (lf 138550679928886) (lf 62125695672361) (lf 62125695672361)) (node (lf 43435743043599) (lf 10067337238) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 127556503011396) (lf 1974385) (lf 1974385))) (node (node (lf 918828892453707914) (lf 95660598951971) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107957927) (lf 1080958476085461032) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843415) (lf 1130538758749208632) (lf 1843415) (lf 1843415)) (lf 16577896681)) (node (node (lf 1286173) (lf 1135007172595253302) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 918839882334961728) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 82472499068936) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925)) (node (node (lf 31339370061861) (lf 10469621788) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172895966150788) (lf 891797947766325260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 101165002326036) (lf 16577781959) (lf 16577781959)) (lf 3178833))) (node (node (node (lf 4764852231) (lf 12885450816) (lf 4764852231) (lf 4764852231)) (node (lf 131954281685164) (lf 13690847308) (lf 131954281685164) (lf 131954281685164)) (node (lf 12396644407632502292552) (lf 11007123492) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 7986913395)) (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 918844280247222312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 16845930564) (lf 1827027) (lf 1827027)) (lf 2072827)) (node (node (lf 15033958556) (lf 1080973874818842696) (lf 15033958556) (lf 15033958556)) (node (lf 532543) (lf 85221547401228) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 101164197019656) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 8633859947400709554314) (lf 14362001448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 738675560569667598) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 8560226081394077073430) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770711055) (lf 105564793733166) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490495625) (lf 792718756500865044) (lf 13490495625) (lf 13490495625)) (node (lf 16980222125) (lf 9076843009546522525732) (lf 16980222125) (lf 16980222125))) (node (node (lf 109960357789828) (lf 15033172035) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 138552827412566) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 11141341222) (lf 1744981) (lf 1744981)) (lf 16443547861)) (node (node (lf 954862087049461892) (lf 918829992434565166) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516147) (lf 7896125292435443646508) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 1107999867945271376) (lf 15101305037) (lf 15101305037)) (lf 9408965512754617893054)) (node (node (lf 810742502000967812) (lf 138551552344142) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187618913452080) (lf 882790748243132424) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1908965) (lf 8560027917512914272268) (lf 1908965) (lf 1908965)) (lf 3424567))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249052440094493458444) (lf 792718756635082774) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203907735787) (lf 114361021104176) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887797112474035109892) (lf 878301993364799516) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1499191) (lf 783712102304301084) (lf 1499191) (lf 1499191)) (node (lf 12617996332616565440534) (lf 1130538758212337712) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 17114783975)) (node (node (lf 963870385950048390) (lf 963869282075697204) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 963865983540903982) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 16846323828) (lf 778327) (lf 778327)) (lf 3227913)) (node (node (lf 1035923583015338118) (lf 1144046255204073539) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734412161093) (lf 698139315498287116) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 101164599672846) (lf 7449927751) (lf 7449927751)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 1335336) (lf 11074117765) (lf 11074117765)) (node (lf 11216124826914795126824) (lf 117660629778496) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 100949364644900102929465414) (lf 1130500274499485732) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 127557308317776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3154239499) (lf 109964249595944) (lf 3154239499) (lf 3154239499)) (node (lf 135802505339063) (lf 900815587817930792) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745097) (lf 1130512371275055172) (lf 1745097) (lf 1745097)) (lf 16577798329)) (node (node (lf 10537312397) (lf 900827140743299136) (lf 10537312397) (lf 10537312397)) (node (lf 12953559213) (lf 7822338331533634011208) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 7305649318299359805448) (lf 1843421) (lf 1843421)) (lf 3359007)) (node (node (lf 57728185999397) (lf 131951865233436) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 1130531059214909452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 6125057705276382412822) (lf 1908841) (lf 1908841)) (lf 3375445))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 131955086458956) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 828753601303609382) (lf 123709085556937) (lf 123709085556937)) (lf 16577880243)) (node (node (lf 1220629) (lf 900814494413422636) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 1135017065582231592) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 1130531063107223622) (lf 2056403) (lf 2056403)) (lf 2072701)) (node (node (lf 1335331) (lf 112163272900684) (lf 1335331) (lf 1335331)) (node (lf 8523341879) (lf 130852286586990) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 107761266884616) (lf 1892547) (lf 1892547)) (lf 3309867)) (node (node (lf 26941055082509) (lf 17046683688) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 882790748645785614) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925291) (lf 8560036937906308562980) (lf 1925291) (lf 1925291)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 116559910174766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 882790749048438804) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135039063197843628) (lf 96768163708966) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 1006739467) (lf 16912769148) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447573) (lf 139653010145376) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879364) (lf 882802294390292528) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 139104664461493)) (node (node (lf 188435) (lf 954858789453594670) (lf 188435) (lf 188435)) (node (lf 11585104751533025017898) (lf 9297969756748374245422) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353237) (lf 1130534363923857512) (lf 16980353237) (lf 16980353237)) (lf 3219847)) (node (node (lf 8412526040113556504708) (lf 1008922877850550356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559217) (lf 936833943771676680) (lf 12953559217) (lf 12953559217)) (node (lf 2007269) (lf 7674593209172499939340) (lf 2007269) (lf 2007269)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 105565330604086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432077) (lf 1130512368188047382) (lf 14027432077) (lf 14027432077)) (node (lf 140203773485231) (lf 114361557975096) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112710479093899) (lf 954852741669879836) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508503) (lf 7822320292945868685340) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430036119) (lf 891813891691561016) (lf 14430036119) (lf 14430036119)) (lf 16577650871)) (node (node (lf 3825393673) (lf 1144013272338382900) (lf 3825393673) (lf 3825393673)) (node (lf 9224227824150015983770) (lf 918833285265195060) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 7231790284410349322248) (lf 15101321431) (lf 15101321431)) (lf 3195149)) (node (node (lf 22542605918217) (lf 10469310492) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 738675560435449868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 6051207677487115059220) (lf 6912794663) (lf 6912794663)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 13087637548) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 112163608428616) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412365) (lf 1130511269615927332) (lf 53331750412365) (lf 53331750412365)) (lf 16175194289)) (node (node (lf 95667109314694) (lf 116561319460904) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418967) (lf 1135002771930857512) (lf 135801968418967) (lf 135801968418967)) (node (lf 761939) (lf 1130531062973005892) (lf 761939) (lf 761939)) (lf 2007225)) (node (node (lf 157234323701774) (lf 1008911876090257472) (lf 157234323701774) (lf 157234323701774)) (node (lf 12685058205) (lf 1080976068271784012) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 7674593206973476683784) (lf 827427) (lf 827427)) (lf 3490079)) (node (node (lf 57727649128457) (lf 11677319208) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035945575462789314) (lf 1130537656284774412) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282128667113555558440) (lf 8560027923010472411158) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539285))) (node (node (node (lf 10134610055) (lf 13691805772) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 14362001486) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 891803996086911014) (lf 123159329734856) (lf 123159329734856)) (lf 68727329300533)) (node (node (lf 3557007381) (lf 963864884029186092) (lf 3557007381) (lf 3557007381)) (node (lf 35737953542185) (lf 1144026463994478632) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 1130537660177088582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980549853)) (node (node (lf 1351843) (lf 954875284275494988) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 698136016694919176) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 8560226073697495678984) (lf 1925283) (lf 1925283)) (lf 3359023)) (node (node (lf 11068316686594672459788) (lf 105564659515436) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13490512069) (lf 1130517865209397262) (lf 13490512069) (lf 13490512069)) (node (lf 16175161517) (lf 8560081973902582349860) (lf 16175161517) (lf 16175161517)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 105015240155303) (lf 138550143057966) (lf 105015240155303) (lf 105015240155303)) (node (lf 99740291179273090748661770) (lf 1044920335634071572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 7305793449980110340134) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11476770955) (lf 17046683715) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 783712100156768284) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295802005) (lf 936845489918836784) (lf 14295802005) (lf 14295802005)) (lf 69826975260759)) (node (node (lf 5838921751) (lf 819754099167117364) (lf 5838921751) (lf 5838921751)) (node (lf 1548443) (lf 9371765740242601426990) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 16846225512) (lf 16980353181) (lf 16980353181)) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 1008923970718318659) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 1071941932593037320) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 6051207674188580175886) (lf 16443547813) (lf 16443547813)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688749) (lf 116560447045686) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523139655) (lf 1130534358420930582) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080995317913796782) (lf 9076689904751377694788) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552966797) (lf 1135014318951071772) (lf 112711552966797) (lf 112711552966797)) (node (lf 93694038668630720082395158) (lf 864785690750451752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101255893) (lf 1130531062167699512) (lf 15101255893) (lf 15101255893)) (lf 140204310323383)) (node (node (lf 153935386165256) (lf 918834390481076278) (lf 153935386165256) (lf 153935386165256)) (node (lf 8389140541) (lf 7822338321638029361206) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 7231799291609604079624) (lf 1843297) (lf 1843297)) (lf 3375385)) (node (node (lf 57727649128487) (lf 100066027552796) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172896167502018) (lf 1130500272888872972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 7231862348601457147924) (lf 15638257831) (lf 15638257831)) (lf 3391821))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (node (lf 105564995961004) (lf 123158724870216) (lf 105564995961004) (lf 105564995961004)) (node (lf 62128917192783) (lf 1071946881670430756) (lf 62128917192783) (lf 62128917192783)) (lf 16175145137)) (node (node (lf 95667109314694) (lf 138549404860456) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 954862082686615592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844770111562) (lf 1130537660042870852) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 1024123)) (node (node (lf 1288081174635397134) (lf 918844280247222307) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 16980091037) (lf 1135023662652096590) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 8560081958509419560968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227941)) (node (node (lf 90068884478223274941366282) (lf 13422362664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 16845471756) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 96767089967126) (lf 132506789404873) (lf 132506789404873)) (lf 3539287))) (node (node (node (lf 13355901063) (lf 14228414548) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864357) (lf 17046683726) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 1044926383417786406) (lf 1728595) (lf 1728595)) (lf 16980549875)) (node (node (lf 99516339626131) (lf 1135014320024813612) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 7527082324569524437036) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 13288562758) (lf 8389402717) (lf 8389402717)) (lf 14093884496544902529086)) (node (node (lf 1351717) (lf 1008918479804039244) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 1130485978969063432) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 5534689831825006821388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211569)) (node (node (lf 11611185293) (lf 116559775957036) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035271) (lf 1107970730014720014) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980517093) (lf 8560118002699601379364) (lf 16980517093) (lf 16980517093)) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 61026184060967) (lf 139649520484396) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399365) (lf 1130493676355878932) (lf 14027399365) (lf 14027399365)) (node (lf 16174915757) (lf 8560181053094384680996) (lf 16174915757) (lf 16174915757))) (node (node (lf 9740205152082650513412) (lf 14362001475) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93091568025198314593337364) (lf 139652204838996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 1130537658029604902) (lf 16309199059) (lf 16309199059)) (lf 16980549861)) (node (node (lf 810733704834072708) (lf 900815587817930787) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516157) (lf 900814488709169196) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 1130534362313244752) (lf 8389369933) (lf 8389369933)) (lf 1148555360443678910)) (node (node (lf 99517413499013) (lf 116561319460942) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 1130500272620437512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 6789140486433576091660) (lf 7852564549) (lf 7852564549)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 131404458746023) (lf 12080234548) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132727140421) (lf 738675561106538518) (lf 51132727140421) (lf 51132727140421)) (node (lf 69826438324271) (lf 8560118009296671146032) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 24740957888517) (lf 783715955829489692) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002839869819446395028) (lf 6641602571436743295004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003799) (lf 1130534360165761072) (lf 65426781003799) (lf 65426781003799)) (lf 17114783987)) (node (node (lf 100065692762246) (lf 918833290969448500) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056383) (lf 9371846805035894243374) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 15973179502) (lf 794719) (lf 794719)) (lf 3547567)) (node (node (lf 127005875298439) (lf 1144031961552699459) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 16845438984) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 90169483231246) (lf 7047274567) (lf 7047274567)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 10469531676) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 139650191573046) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028197556239) (lf 16845553686) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856913489) (lf 8560226107782356140102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980775231620) (lf 98966985670696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107957911) (lf 810743593928343592) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761481) (lf 12349300792) (lf 1761481) (lf 1761481)) (lf 2023669)) (node (node (lf 1279072875734867988) (lf 1135007169977540662) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8389107757) (lf 7822338327135587500096) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818512) (lf 6125057697579801018376) (lf 193520556818512) (lf 193520556818512)) (lf 3473693)) (node (node (lf 26940786647049) (lf 116558702215196) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 1130512367516958732) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 7305793440084505690132) (lf 16577781927) (lf 16577781927)) (lf 3211601))) (node (node (node (lf 2617434119) (lf 13087801408) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220488) (lf 16845668388) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16577896691)) (node (node (lf 12013707411) (lf 783720897659125804) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 954873077803057192) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 936857584546742342) (lf 1827019) (lf 1827019)) (lf 2089211)) (node (node (lf 15033958556) (lf 1135017070347386952) (lf 15033958556) (lf 15033958556)) (node (lf 8523358271) (lf 85221681618958) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 7305793433487435923464) (lf 1876131) (lf 1876131)) (lf 3227943)) (node (node (lf 1417261) (lf 15033172008) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 747682759824424974) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960523) (lf 114359276273686) (lf 7449960523) (lf 7449960523)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 109962840309806) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 1130500273425743892) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135039063198040268) (lf 127554355527716) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 109960357789828) (lf 15033983072) (lf 109960357789828) (lf 109960357789828)) (node (lf 99517816152213) (lf 139652339056726) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 16845684774) (lf 64327135158341) (lf 64327135158341)) (lf 16443547829)) (node (node (lf 7822230220957683957892) (lf 918841538044854318) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516139) (lf 9298113870836938735660) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 13959913552) (lf 16980386013) (lf 16980386013)) (lf 3162371)) (node (node (lf 1026919682631049378) (lf 139651063988302) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575609) (lf 1130511267736879112) (lf 12953575609) (lf 12953575609)) (node (lf 16443580645) (lf 8781388846397831544844) (lf 16443580645) (lf 16443580645)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 8781442908838841073806) (lf 131953475846196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980293) (lf 828747553654112278) (lf 13758980293) (lf 13758980293)) (node (lf 140203907735783) (lf 127555160834096) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887797121270128132100) (lf 900827138327379996) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772796967) (lf 7379508363183486566428) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672278) (lf 11812429872) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114783959)) (node (node (lf 117659959222406) (lf 1008905283517022260) (lf 117659959222406) (lf 117659959222406)) (node (lf 1400987) (lf 1080959575597367342) (lf 1400987) (lf 1400987)) (node (lf 8523604047) (lf 16510050422) (lf 8523604047) (lf 8523604047)) (lf 3293449)) (node (node (lf 1035927981061849222) (lf 1144052854756982908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943860034904130) (lf 666609718919331852) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927719) (lf 8781587005880947834894) (lf 7449927719) (lf 7449927719)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 1597480) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835161333678124) (lf 123158187999296) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 100949364644900102929465358) (lf 828752501791981604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792661942320) (lf 130855843250256) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5301723147) (lf 112163272884264) (lf 5301723147) (lf 5301723147)) (node (lf 101717107859607) (lf 918829986595848232) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843401) (lf 936856485035114564) (lf 1843401) (lf 1843401)) (lf 2023609)) (node (node (lf 12684861589) (lf 105558351306816) (lf 12684861589) (lf 12684861589)) (node (lf 12953559197) (lf 7896125307828606435400) (lf 12953559197) (lf 12953559197)) (node (lf 1843409) (lf 90169080578056) (lf 1843409) (lf 1843409)) (lf 3408159)) (node (node (lf 57727112224777) (lf 138548935098396) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821735768159698950) (lf 1071941932861472780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040712) (lf 6493992586751244533782) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391829))) (node (node (node (lf 10134560903) (lf 13690830883) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 138552156323916) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 1130504672680280102) (lf 132505178579145) (lf 132505178579145)) (lf 16309182643)) (node (node (lf 1946329107) (lf 900827139401121836) (lf 1946329107) (lf 1946329107)) (node (lf 35737953558569) (lf 1144024264971190312) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 1071965573368102982) (lf 1728667) (lf 1728667)) (lf 1711436586065756220)) (node (node (lf 303139) (lf 954875276826345507) (lf 303139) (lf 303139)) (node (lf 516143) (lf 1269883) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 7674737322161552801800) (lf 1892515) (lf 1892515)) (lf 3375405)) (node (node (lf 11068316686594672508964) (lf 95669054717996) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 57729259970569) (lf 891797947900542990) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 91270471270436) (lf 16040943787) (lf 16040943787)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122137102) (lf 117659421818926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012041) (lf 891797948303196180) (lf 15638012041) (lf 15638012041)) (node (lf 1135035764260307116) (lf 7674674288259443916838) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 2885804043) (lf 16912449603) (lf 2885804043) (lf 2885804043)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 1130511270421233712) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 139104664330421)) (node (node (lf 188423) (lf 1008901984982138926) (lf 188423) (lf 188423)) (node (lf 1564861) (lf 819750794927980590) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1099005862830047336) (lf 14832803997) (lf 14832803997)) (lf 3227907)) (node (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 12953526449) (lf 1130517864806744072) (lf 12953526449) (lf 12953526449)) (node (lf 1876165) (lf 101164465455116) (lf 1876165) (lf 1876165)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 936833944711200790) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452463) (lf 127555697705016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 954870333855924252) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239992635415) (lf 8855355975473992138780) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650839) (lf 1130512370469748792) (lf 16577650839) (lf 16577650839)) (lf 140204310421719)) (node (node (lf 3825377289) (lf 1144013269854871604) (lf 3825377289) (lf 3825377289)) (node (lf 4362575925) (lf 7822338320538517733428) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 7305577260705321746440) (lf 17114603743) (lf 17114603743)) (lf 3244301)) (node (node (lf 57727112241189) (lf 94568469331996) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 747682759690207244) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 7231799298206673846292) (lf 16040927463) (lf 16040927463)) (lf 3293511))) (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (node (lf 132503030849709) (lf 13422411848) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434573) (lf 891802896575283236) (lf 62127843434573) (lf 62127843434573)) (lf 132507192074449)) (node (node (lf 9597698182) (lf 123156241842216) (lf 9597698182) (lf 9597698182)) (node (lf 105015642742935) (lf 1144009971319816232) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 1071964473856475204) (lf 761931) (lf 761931)) (lf 1908921)) (node (node (lf 157236471185422) (lf 1080969471201927232) (lf 157236471185422) (lf 157236471185422)) (node (lf 16980091061) (lf 1144026463994495052) (lf 16980091061) (lf 16980091061)) (node (lf 843843) (lf 8560036922513145774088) (lf 843843) (lf 843843)) (lf 3522847)) (node (node (lf 57728185999369) (lf 12080021544) (lf 57728185999369) (lf 57728185999369)) (node (lf 963880284776317062) (lf 1107970729880502284) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282160193960348811304) (lf 90170020102166) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 1335374) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579237) (lf 15033172046) (lf 31339638579237) (lf 31339638579237)) (node (lf 131955422757064) (lf 1130512369261789222) (lf 131955422757064) (lf 131955422757064)) (lf 68727329169461)) (node (node (lf 5704491029) (lf 963877534184423468) (lf 5704491029) (lf 5704491029)) (node (lf 4362543157) (lf 6641611587432091074604) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1107994370387132486) (lf 1810525) (lf 1810525)) (lf 1139548161054572732)) (node (node (lf 1368227) (lf 963882476215304259) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 1130481580922486792) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 114358336749576) (lf 1990851) (lf 1990851)) (lf 3457327)) (node (node (lf 11879686309) (lf 109962706092076) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147973) (lf 1044920335231418382) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980467917) (lf 8781442902787499622436) (lf 16980467917) (lf 16980467917)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3277175) (lf 1597575) (lf 1597575)) (node (lf 97318524477583) (lf 139649654702126) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 1071941933398343700) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574799) (lf 8560181054193896308774) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7453250302387237781643) (lf 17047249022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 810733698323644444) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416725) (lf 1130517867491098672) (lf 16443416725) (lf 16443416725)) (lf 69826975162455)) (node (node (lf 3691175955) (lf 878301994975412276) (lf 3691175955) (lf 3691175955)) (node (lf 2056381) (lf 7527172397661583638574) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 1099009161364930670) (lf 1826911) (lf 1826911)) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 1008923977362178134) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 1130534357481406472) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 6789077437138304417806) (lf 15369543845) (lf 15369543845)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622121) (lf 117659958689846) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806791) (lf 1130537656955863062) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144046262788374702) (lf 108864805060676) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 774704907278172292) (lf 1144003926019784732) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123407855638) (lf 900814488306286632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150857) (lf 1071957876786708536) (lf 14430150857) (lf 14430150857)) (lf 140204310192311)) (node (node (lf 1286299) (lf 954863187500105782) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 1135007169977630774) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 7305586267904576503816) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424537)) (node (node (lf 31338833174537) (lf 105563585773596) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 828747552983023628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 8560027921910960783380) (lf 16577847527) (lf 16577847527)) (lf 3457357))) (node (node (node (lf 4764803079) (lf 12215148598) (lf 4764803079) (lf 4764803079)) (node (lf 131953275027628) (lf 131954818023496) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750395977) (lf 1098968479434702884) (lf 53331750395977) (lf 53331750395977)) (lf 16174948529)) (node (node (lf 1204243) (lf 139648916504616) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 900819985864507432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 1107993270875504708) (lf 1827037) (lf 1827037)) (lf 1040507)) (node (node (lf 15101075613) (lf 918844288233209928) (lf 15101075613) (lf 15101075613)) (node (lf 1564735) (lf 9298239993616737894484) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 96766150443016) (lf 1892581) (lf 1892581)) (lf 3309861)) (node (node (lf 11745468587) (lf 13690830888) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 698139315632504846) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 101165136543766) (lf 15638257865) (lf 15638257865)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 117661971955796) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 1130531060959739942) (lf 5839167571) (lf 5839167571)) (lf 16443662549)) (node (node (lf 117108525670547) (lf 1144008874291871788) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 819749695416352812) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 16845946950) (lf 6510321693) (lf 6510321693)) (lf 14093884496544902398014)) (node (node (lf 29140078370853) (lf 1080976068271767587) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 738675560167014408) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 6936768500368374268044) (lf 117659287601196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 10403037198) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175112397) (lf 101166076067876) (lf 16175112397) (lf 16175112397)) (lf 3342691))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 61026184060943) (lf 98967723868206) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 747682760227078164) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980418765) (lf 108862657576996) (lf 16980418765) (lf 16980418765))) (node (node (lf 9195012228) (lf 14362894422) (lf 9195012228) (lf 9195012228)) (node (lf 93091568007182266614972436) (lf 123159664394326) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16309215443) (lf 1107976778201088038) (lf 16309215443) (lf 16309215443)) (lf 16980549845)) (node (node (lf 954848892909928580) (lf 900815593925050414) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499755) (lf 9298059827641410191404) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 1098992668690514000) (lf 6241755165) (lf 6241755165)) (lf 1148555360443547838)) (node (node (lf 125906229502117) (lf 117653516173379) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 828747552714588168) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 7231862344203410636812) (lf 7852564517) (lf 7852564517)) (lf 3522869))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 116560312827956) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 747682760361295894) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 101166881374256) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 42334217805837) (lf 810737553593761820) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 7379481341585722294300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65427317907527) (lf 1130537658700693552) (lf 65427317907527) (lf 65427317907527)) (lf 16577880279)) (node (node (lf 117657878806662) (lf 954862087988478004) (lf 117657878806662) (lf 117657878806662)) (node (lf 1466539) (lf 7822338317239982850094) (lf 1466539) (lf 1466539)) (node (lf 6376054863) (lf 16846274670) (lf 6376054863) (lf 6376054863)) (lf 3178761)) (node (node (lf 819750800901554310) (lf 1144037461594194016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 698136016963354636) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 91268994875406) (lf 7047274535) (lf 7047274535)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446953) (lf 109964048269376) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232104501263) (lf 747687708499165220) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856913457) (lf 114362497499206) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828892453707908) (lf 100066497314856) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802102669491) (lf 819750793317302312) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101239497) (lf 16845832248) (lf 15101239497) (lf 15101239497)) (lf 16577896633)) (node (node (lf 1279072875734867980) (lf 1144014371850010678) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8389107741) (lf 8855355995265201438784) (lf 8389107741) (lf 8389107741)) (node (lf 193520556802128) (lf 6493992579054663139336) (lf 193520556802128) (lf 193520556802128)) (lf 3490077)) (node (node (lf 57727649128485) (lf 117658213859356) (lf 57727649128485) (lf 57727649128485)) (node (lf 47834058006599) (lf 936833944040112140) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 7674728321559367811092) (lf 15503777959) (lf 15503777959)) (lf 3244369))) (node (node (node (lf 4764917767) (lf 13422362659) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078771784) (lf 792724804284579878) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16443662515)) (node (node (lf 12013723795) (lf 810742501865848876) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 1008916274136809512) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 1130517868967493702) (lf 2056415) (lf 2056415)) (lf 2056435)) (node (node (lf 1835200) (lf 1144024264971190339) (lf 1835200) (lf 1835200)) (node (lf 4228309039) (lf 90170356359204) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 7674728314962298044424) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 26941055131685) (lf 16107044904) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 792718756098211854) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355992209000575352874) (lf 6494001601647080685604) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 91276186993368266130636814) (lf 112161863598126) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638077641) (lf 828747553519894548) (lf 15638077641) (lf 15638077641)) (node (lf 1135039063198040236) (lf 6789194543922755797030) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 13422895238) (lf 16107044931) (lf 13422895238) (lf 13422895238)) (node (lf 134702322573461) (lf 131956428636256) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 828759098861748272) (lf 64327135158293) (lf 64327135158293)) (lf 16443416757)) (node (node (lf 954862087519248516) (lf 95668451000366) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1007679) (lf 9371900847131911159852) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 16846028880) (lf 15101304989) (lf 15101304989)) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 963886874261880899) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575601) (lf 891797947497889800) (lf 12953575601) (lf 12953575601)) (node (lf 15638241477) (lf 90169349013516) (lf 15638241477) (lf 15638241477)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715651726) (lf 138550545711156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432133) (lf 882790749182656534) (lf 14027432133) (lf 14027432133)) (node (lf 132507192058031) (lf 130853695766576) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887797121271134789636) (lf 918841536836894748) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 31339772698647) (lf 7527136358968959959068) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 16845766704) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17114783927)) (node (node (lf 1543675913) (lf 1135006073083625524) (lf 1543675913) (lf 1543675913)) (node (lf 2056363) (lf 7527172400960118521908) (lf 2056363) (lf 2056363)) (node (lf 778319) (lf 16846340214) (lf 778319) (lf 778319)) (lf 3326217)) (node (node (lf 26940786663461) (lf 1144052852273938499) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926090784102505085681668) (lf 1130484879725854732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 114358739402766) (lf 7986798663) (lf 7986798663)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 11544059948) (lf 11074183301) (lf 11074183301)) (node (lf 11216124835161333678120) (lf 131954281152576) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1712209) (lf 1130504672546062372) (lf 1712209) (lf 1712209)) (node (lf 16175194345) (lf 134154378182736) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301985295) (lf 13086867496) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 963865983540641832) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159665344712) (lf 1130517868833275972) (lf 123159665344712) (lf 123159665344712)) (lf 2007273)) (node (node (lf 8117414155484147122316) (lf 954868679756505152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 963880277192065096) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 6494001586253917896712) (lf 843877) (lf 843877)) (lf 3440927)) (node (node (lf 31339370061833) (lf 139648446742556) (lf 31339370061833) (lf 31339370061833)) (node (lf 127007083520135) (lf 1130534357749841932) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282160193960349040680) (lf 7231862349700968775702) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3424597))) (node (node (node (lf 11208302727) (lf 13691543628) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 139651667968076) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353741) (lf 882796796832153638) (lf 132506252353741) (lf 132506252353741)) (lf 9224480056519836713138)) (node (node (lf 29139004465171) (lf 107213927071788) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543159) (lf 954875276826345512) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 1130534361642156102) (lf 2056395) (lf 2056395)) (lf 14020088513050675216444)) (node (node (lf 319523) (lf 954875282128011340) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 698134917183275016) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 8560181037701221892104) (lf 1990891) (lf 1990891)) (lf 3391789)) (node (node (lf 11068262641749675245580) (lf 98967589650476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 57729796874249) (lf 1130512367651176462) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980517099) (lf 6789194542823244169252) (lf 16980517099) (lf 16980517099)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 1138823) (lf 1138823)) (node (lf 97318524510375) (lf 123156980039726) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 1130512368053829652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135039062795190444) (lf 8560118003799113007142) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 5033287691) (lf 16913031292) (lf 5033287691) (lf 5033287691)) (node (lf 134702591025317) (lf 139654083887216) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 891809493645049904) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9298262528114529304756)) (node (node (lf 450583) (lf 1135002774548742190) (lf 450583) (lf 450583)) (node (lf 1548467) (lf 7896026214343152943150) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 1108013062084804712) (lf 16980353229) (lf 16980353229)) (lf 3318163)) (node (node (lf 30239724216359) (lf 1144030864524427348) (lf 30239724216359) (lf 30239724216359)) (node (lf 869299194305118384) (lf 1044920334828765192) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876133) (lf 8560226075896518934540) (lf 1876133) (lf 1876133)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 26941189365801) (lf 112162400469046) (lf 26941189365801) (lf 26941189365801)) (node (lf 13758931085) (lf 1044920335768289302) (lf 13758931085) (lf 13758931085)) (node (lf 1144046262788374758) (lf 7674737355146901635140) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112710479093893) (lf 963856087936163868) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258007) (lf 783720896249823272) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 936849887965347896) (lf 135804116066455) (lf 135804116066455)) (lf 140204310421687)) (node (node (lf 1261038683465875464) (lf 864791194952532022) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575917) (lf 7896107283534492270646) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 7674512142180183867400) (lf 17114587351) (lf 17114587351)) (lf 3244303)) (node (node (lf 31339370061863) (lf 95667980976156) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840344261) (lf 1130494775330652172) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 7674521155976508391444) (lf 16577798375) (lf 16577798375)) (lf 3342663))) (node (node (node (lf 1006706695) (lf 13087653934) (lf 1006706695) (lf 1006706695)) (node (lf 132504104607919) (lf 116561655005256) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412361) (lf 1130512369127571492) (lf 53331750412361) (lf 53331750412361)) (lf 132507192074417)) (node (node (lf 11678113930) (lf 123158389325864) (lf 11678113930) (lf 11678113930)) (node (lf 135801968320663) (lf 900818886352863272) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 1130534361507938372) (lf 778323) (lf 778323)) (lf 135256306679992)) (node (node (lf 157236471513110) (lf 1135012667535679552) (lf 157236471513110) (lf 157236471513110)) (node (lf 12684992669) (lf 7896161338824648720460) (lf 12684992669) (lf 12684992669)) (node (lf 843811) (lf 91268592222216) (lf 843811) (lf 843811)) (lf 3178789)) (node (node (lf 1400875) (lf 12214255656) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 1130538755796418572) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160193960214593576) (lf 91269531746326) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408215))) (node (node (node (lf 13355835527) (lf 639043) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 16107044942) (lf 64324987412517) (lf 64324987412517)) (node (lf 131956429430988) (lf 936839992360697894) (lf 131956429430988) (lf 131956429430988)) (lf 13724936101522781798452)) (node (node (lf 5704687637) (lf 1008900885470511148) (lf 5704687637) (lf 5704687637)) (node (lf 3825639465) (lf 783720898397323308) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 1130538759688732742) (lf 6510321749) (lf 6510321749)) (lf 2089087)) (node (node (lf 1400995) (lf 1008918477656555596) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 1130484879457419272) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 127552476479496) (lf 1990819) (lf 1990819)) (lf 3506479)) (node (node (lf 12685025453) (lf 112161729380396) (lf 12685025453) (lf 12685025453)) (node (lf 110514274869385) (lf 1071941932995690510) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980467885) (lf 96768029491236) (lf 16980467885) (lf 16980467885)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3342711) (lf 1204363) (lf 1204363)) (node (lf 131403519221927) (lf 100067638165556) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 1130537656821645332) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 114360350015526) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1155085) (lf 89620666974236) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 900805692213231644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 1044931880975925296) (lf 134704470204565) (lf 134704470204565)) (lf 69826975031351)) (node (node (lf 5838921751) (lf 864790095440904244) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 900815588220796974) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 1130537662861443182) (lf 6510338135) (lf 6510338135)) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 1080981565829988419) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 1130537656016338952) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 82472901722126) (lf 1892455) (lf 1892455)) (lf 3506497))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446959) (lf 123157516910646) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523106831) (lf 1107970730551590934) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788341934) (lf 8560226106682844512324) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 918820095354028164) (lf 1144000075715338268) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104703966975552176150) (lf 918828887084204072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761493) (lf 1130534360702631992) (lf 1761493) (lf 1761493)) (lf 135805189939383)) (node (node (lf 1269907) (lf 963870386754863158) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 9372080996614564446262) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 7674521149379438624776) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375389)) (node (node (lf 57728185999399) (lf 109961632350236) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 1130504670935449612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 6789149498030877360148) (lf 16040911047) (lf 16040911047)) (lf 3359055))) (node (node (node (lf 1543626759) (lf 13087719478) (lf 1543626759) (lf 1543626759)) (node (lf 1080969475564880044) (lf 138551887888456) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192781) (lf 1130537657895387172) (lf 62128917192781) (lf 62128917192781)) (lf 132506789224625)) (node (node (lf 1543675923) (lf 139651063988264) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 918834384642424872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 13154607172) (lf 2056413) (lf 2056413)) (lf 1007731)) (node (node (lf 1573020) (lf 109962102161480) (lf 1573020) (lf 1573020)) (node (lf 4362592311) (lf 9372026969911710318676) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 7674674271766769500168) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 11745452171) (lf 639016) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 698140415144149006) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145189) (lf 7674728322658879438870) (lf 16175145189) (lf 16175145189)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 123159530176596) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704933395) (lf 1071947981182058534) (lf 5704933395) (lf 5704933395)) (lf 16443662517)) (node (node (lf 99516339626117) (lf 1144021519279570988) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 7822239236948668891180) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 1044949473161969744) (lf 6241820749) (lf 6241820749)) (lf 14093884496544365527102)) (node (node (lf 88253503491431971867082756) (lf 1135019269370642508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 747682759421771784) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 6493920523659648335884) (lf 7852597349) (lf 7852597349)) (lf 3309873)) (node (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 16845488142) (lf 15638012103) (lf 15638012103)) (node (lf 16175112365) (lf 8781532974780047196196) (lf 16175112365) (lf 16175112365)) (lf 3178857))))) (node (node (node (node (node (lf 548871) (lf 3457387) (lf 548871) (lf 548871)) (node (lf 25841409253391) (lf 100067235512366) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012101) (lf 1130494775867523092) (lf 15638012101) (lf 15638012101)) (node (lf 16980418733) (lf 114360215797796) (lf 16980418733) (lf 16980418733))) (node (node (lf 109960357789828) (lf 15033720928) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025196665124454420) (lf 131955757547606) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 1130538757541249062) (lf 14430134419) (lf 14430134419)) (lf 16980549813)) (node (node (lf 954862087519248530) (lf 900815587818102830) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1007677) (lf 918828887218683948) (lf 1007677) (lf 1007677)) (node (lf 8389369885) (lf 1130537660848177232) (lf 8389369885) (lf 8389369885)) (lf 1148555359906676926)) (node (node (lf 125906229436549) (lf 117660831105102) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047669808) (lf 1130504670667014152) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 7674584201973245181964) (lf 6778560549) (lf 6778560549)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 117659824472116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249052440094493458500) (lf 1130494776001740822) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110620845065368920025317422) (lf 107763951239216) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887652997285959254020) (lf 819744752848519196) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857885867424645268) (lf 7527055294175667142684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 1107982275759226928) (lf 65426780905495) (lf 65426780905495)) (lf 16577880247)) (node (node (lf 117659959222418) (lf 954870335466537012) (lf 117659959222418) (lf 117659959222418)) (node (lf 1466523) (lf 954858784151945262) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 16375832692) (lf 8523604055) (lf 8523604055)) (lf 3211529)) (node (node (lf 1035927981531652258) (lf 1144037459110920259) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 1130481581190922252) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 96766553096206) (lf 7986864231) (lf 7986864231)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 327715) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681343016) (lf 12885540928) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 61028197523471) (lf 792723704772952100) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856716849) (lf 127556637229126) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1171471) (lf 105564055535656) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 864786790262095912) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843413) (lf 891820488761327684) (lf 1843413) (lf 1843413)) (lf 2023657)) (node (node (lf 10478164998020038557708) (lf 1144014369366499382) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953559221) (lf 918844280381472840) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 6789140484234552836104) (lf 1843423) (lf 1843423)) (lf 3522845)) (node (node (lf 31338833158153) (lf 123155772080156) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217785703672605851654) (lf 1044920335097200652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 7674737328758622568468) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162451))) (node (node (node (lf 4765048839) (lf 13423108168) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 123158993305676) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755400) (lf 1130500274633703462) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16577880275)) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 1080973869248479272) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826971) (lf 1044943975603830854) (lf 1826971) (lf 1826971)) (lf 2056427)) (node (node (lf 15033958556) (lf 1144024269602144328) (lf 15033958556) (lf 15033958556)) (node (lf 516151) (lf 96767426125872) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 8560172030501967134728) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 24741897609229) (lf 16912449576) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 828747553117241358) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958123) (lf 6789149506826970382372) (lf 1958123) (lf 1958123)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 91277957880799342247591950) (lf 11677581358) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027399305) (lf 1130504671472320532) (lf 14027399305) (lf 14027399305)) (node (lf 1080992568731861164) (lf 8560081975002093977638) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 13422895236) (lf 16107724912) (lf 13422895236) (lf 13422895236)) (node (lf 103916265447589) (lf 138553498501216) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 1130504673351368752) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461525)) (node (node (lf 1237015) (lf 107214061289518) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 7527082325669036064814) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 1071984265065775208) (lf 14832804045) (lf 14832804045)) (lf 3195139)) (node (node (lf 1026919682161262724) (lf 1008922871206674499) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953559225) (lf 1130512367248523272) (lf 12953559225) (lf 12953559225)) (node (lf 15638241445) (lf 6789149493632830849036) (lf 15638241445) (lf 15638241445)) (lf 3473723))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715618958) (lf 139650057355316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 891797948437413910) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735727) (lf 7305793459875714990136) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95118293049483) (lf 107212853329948) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508519) (lf 7527172387765978988572) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650887) (lf 882806692436803640) (lf 16577650887) (lf 16577650887)) (lf 16577781943)) (node (node (lf 3825393685) (lf 1135006070465912884) (lf 3825393685) (lf 3825393685)) (node (lf 2056347) (lf 7822320306140008218676) (lf 2056347) (lf 2056347)) (node (lf 1040479) (lf 6789032397843495747592) (lf 1040479) (lf 1040479)) (lf 3178765)) (node (node (lf 31338833174565) (lf 1144052856904466556) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 698140415009931276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 130851414065166) (lf 7986798631) (lf 7986798631)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 11543273516) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333661736) (lf 139650862661696) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 44535523156041) (lf 882795697320525860) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194321) (lf 135253889826896) (lf 16175194321) (lf 16175194321))) (node (node (lf 9961593105863866925062) (lf 116559171977256) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 100617327796375) (lf 1080959575597105192) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 1044942876092203076) (lf 778333) (lf 778333)) (lf 16443580601)) (node (node (lf 6375530511) (lf 963875879145463872) (lf 6375530511) (lf 6375530511)) (node (lf 12685058221) (lf 1080973869248528456) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 6789149491433807593480) (lf 876645) (lf 876645)) (lf 3473695)) (node (node (lf 57728186064937) (lf 11543085096) (lf 57728186064937) (lf 57728186064937)) (node (lf 127008023044231) (lf 1098963530625744908) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807456308923179341512744) (lf 7305649325995941199894) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473749))) (node (node (node (lf 13355786375) (lf 13690830915) (lf 13355786375) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 14227767374) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353737) (lf 1130511269750145062) (lf 132506252353737) (lf 132506252353737)) (lf 2007157)) (node (node (lf 46731190509587) (lf 954857689941966892) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825655849) (lf 963882476215304232) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 1098987171132375110) (lf 1663131) (lf 1663131)) (lf 1711436586065559612)) (node (node (lf 352291) (lf 954875276826345539) (lf 352291) (lf 352291)) (node (lf 1040447) (lf 1130480481410842632) (lf 1040447) (lf 1040447)) (node (lf 1925315) (lf 108860778528776) (lf 1925315) (lf 1925315)) (lf 3457325)) (node (node (lf 11068316686594672508940) (lf 100067101294636) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912455614661) (lf 936833944174329870) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175161549) (lf 7231916400593078714404) (lf 16175161549) (lf 16175161549)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 131403519221931) (lf 131953073193006) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302231115) (lf 936833944576983060) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 101166210285606) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 17046986878) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 139654889193596) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416773) (lf 1130512369932877872) (lf 16443416773) (lf 16443416773)) (lf 2023543)) (node (node (lf 712727) (lf 1144009973803499566) (lf 712727) (lf 712727)) (node (lf 1548459) (lf 9297978763947629002798) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 15570526312) (lf 14832738461) (lf 14832738461)) (lf 3326211)) (node (node (lf 88858040197222780681601030) (lf 1144030862041055299) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 1130531058946473992) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 114358605185036) (lf 16443547845) (lf 16443547845)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 12214452278) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117504253868195217548) (lf 1071941933532561430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9372026984762366017710) (lf 8560181070686570725444) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552835717) (lf 963877533110681628) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 810742494416699432) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 1044936279022436408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310323415)) (node (node (lf 153935386165268) (lf 864791188510081078) (lf 153935386165268) (lf 153935386165268)) (node (lf 4362575901) (lf 918834384776822838) (lf 4362575901) (lf 4362575901)) (node (lf 139653010940118) (lf 81372987424776) (lf 139653010940118) (lf 139653010940118)) (lf 3293455)) (node (node (lf 26940786663433) (lf 98966515908636) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713432342661) (lf 792718755963994124) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 82473304375316) (lf 15638257863) (lf 15638257863)) (lf 3293515))) (node (node (node (lf 1543577607) (lf 12080930868) (lf 1543577607) (lf 1543577607)) (node (lf 132504104607917) (lf 117661166649416) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434569) (lf 1044925283906158628) (lf 62127843434569) (lf 62127843434569)) (lf 16175145169)) (node (node (lf 11678113926) (lf 131954482479144) (lf 11678113926) (lf 11678113926)) (node (lf 7010591510958326464662) (lf 918833285130780712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007711) (lf 1098986071620747332) (lf 1007711) (lf 1007711)) (lf 2056315)) (node (node (lf 157236471513102) (lf 1144019866924638272) (lf 157236471513102) (lf 157236471513102)) (node (lf 16980091053) (lf 1080980466318344270) (lf 16980091053) (lf 16980091053)) (node (lf 942147) (lf 6789194527430081380360) (lf 942147) (lf 942147)) (lf 3195173)) (node (node (lf 3154485291) (lf 12885426216) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 10403020812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 6789194535126662774806) (lf 16175145191) (lf 16175145191)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 1597518) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 16912449614) (lf 31339638464533) (lf 31339638464533)) (node (lf 131956429430984) (lf 1130517866820010022) (lf 131956429430984) (lf 131956429430984)) (lf 13724904574675183108148)) (node (node (lf 46732801187861) (lf 1135001675037114412) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 7379508371979579588652) (lf 4362543145) (lf 4362543145)) (node (lf 6510321741) (lf 13288824902) (lf 6510321741) (lf 6510321741)) (lf 69826975227999)) (node (node (lf 1466531) (lf 1008918473160097859) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 698140414741495816) (lf 12819292335) (lf 12819292335)) (node (lf 1597603) (lf 135249057988616) (lf 1597603) (lf 1597603)) (lf 3178801)) (node (node (lf 11879686285) (lf 11543363628) (lf 11879686285) (lf 11879686285)) (node (lf 14027399367) (lf 1130534357884059662) (lf 14027399367) (lf 14027399367)) (node (lf 15772262573) (lf 7231952429390097743908) (lf 15772262573) (lf 15772262573)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 131403519221903) (lf 105565196386356) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388921925) (lf 10403086356) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856700463) (lf 127554489745446) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 24740957888523) (lf 774708756574732316) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002857885867424759972) (lf 918820090991149084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1130531061630828592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13798732086116386390102)) (node (node (lf 118209782145171) (lf 900818892459933748) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 8265042160611307880494) (lf 1564843) (lf 1564843)) (node (lf 6510338127) (lf 1108016360619688046) (lf 6510338127) (lf 6510338127)) (lf 3482023)) (node (node (lf 100617059360903) (lf 1135024762163740739) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 1130538755527983112) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 6125057700878335901710) (lf 7449944167) (lf 7449944167)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 100066497421366) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 131953610063926) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028331806735) (lf 10403102742) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983726) (lf 114362363281476) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828891447050372) (lf 94568939094056) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407757334) (lf 94563234840616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101255881) (lf 1130537659237564472) (lf 15101255881) (lf 15101255881)) (lf 9372058511608756486326)) (node (node (lf 1269899) (lf 1008906383028650038) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 7527172407557188288576) (lf 8389107765) (lf 8389107765)) (node (lf 193520556818524) (lf 8559964864919107715080) (lf 193520556818524) (lf 193520556818524)) (lf 3391773)) (node (node (lf 57727112241161) (lf 112160655638556) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 882790748511567884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 6789194534027151147028) (lf 16040911015) (lf 16040911015)) (lf 3457359))) (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (node (lf 131954281685166) (lf 139651399532616) (lf 131954281685166) (lf 131954281685166)) (node (lf 62128917192777) (lf 1107975678689460260) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367650955440)) (node (node (lf 5570224147) (lf 783720896249823267) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 963870381587218472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 13154345028) (lf 1810587) (lf 1810587)) (lf 1007723)) (node (node (lf 1835164) (lf 109964249645128) (lf 1835164) (lf 1835164)) (node (lf 4362592303) (lf 9372081013107238862932) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 8560117987306438590472) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 15772016811) (lf 14227767336) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 1130485979371716622) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145161) (lf 8560172038198548529174) (lf 16175145161) (lf 16175145161)) (lf 3440987))) (node (node (node (lf 1122313) (lf 14362001443) (lf 1122313) (lf 1122313)) (node (lf 93089501971846011145191444) (lf 131955623329876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102158438002440724053245970) (lf 1130534359494672422) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 139104664576213)) (node (node (lf 117108525670533) (lf 810743601377476654) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 9371765739143089799212) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 1130531063778312272) (lf 8389369941) (lf 8389369941)) (lf 115457101795695841518534718)) (node (node (lf 88255274378863047984037892) (lf 1144026466477916236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 1130494775062216712) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258181) (lf 6051207673089068548108) (lf 7047258181) (lf 7047258181)) (lf 3375413)) (node (node (lf 26941189349415) (lf 131952938975276) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490512009) (lf 698140415546802196) (lf 13490512009) (lf 13490512009)) (node (lf 16980517069) (lf 9002893903664964468772) (lf 16980517069) (lf 16980517069)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p26644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ea62238f951f493e9e2c485e70c9a183a7d2c5a9088e0f1a7d1c2ad1ee53e8602080869f3f05cc74a4f9d8d620b7275fc1731d7d3e6e1a481fa877f0e7c1df4f99808202127cbc3c71f2b033c39a87b09f2700fc0424f0d833209343afcf0d0ebd3e4601f80869f1f0ab40cd4f89873e012c7c445af82da16ba7c6c5690ad6009a7b0c399056e3d4c7b98f610f653e2e1d0858900960fcc7c4c43507793e1e0a4804701793e1635185789f0719347be425f8726097a3fbc8230fee15623d4c17303551c5638a87a89e5705b402c85af8b5e3caa7c0c5e70c1d0b3616681aa9eff0e5c01883b09efb179c31c4f7b8c9a16cc31c4f6f873e3dba7bcc64d0c713dde39f874a9e2f077c19847a59e2e1e927bac16d0b5e0adc0cd43fd8b6e0e841fe83d49edf013c7b74f7382da16c40cd4f718b723b0a7b7c407077d3db610081989ed707f406c4f698f663d840cc40c5808e03127b3c00b0036165c24b83be9ecb12640824f639d2e1eba7b0c7e50ec93d7e2e883c71ebb3c0c3fe4f5b840606627acc07b0e913d5e2cb8497104d1fd61cf87f49e8f0adc7a34f55872605726c3c02f0056361a7a9c5ad094e0f227a8c7e50e550b7e2e0806f07ad0b7616e831d05bd3bde0b58ef69e8f05b47a34f4f83fa035a7a6c16d055e06f40cd8f0f0ba51cd640c87349e97003c00581229e93002c0924f478b4a018c0cd43d187420f427a2c41301193d0e03a83d4854f1aac356812685470a9c18a82a29e831b6c290836f0df63cfe72b81549d2b01ec74a4f3d895e0f4279dc4dd09b60de4382412b807e021400a80be824f04ac00b81269e731ab4760461582e201240c4461186c2148c771455d8c2a1574308476f90221dba164c5a30ba10b1616482c506613cde1bb82d69e6b038409248058f2a2012799c0e102113b6e1b98eda9e6320f43c9c3110f421e4a41cc2bb10721e2640f87889e5f04fc09d80bc8907120c336481590462052796c09701a53c2602d8f089e570abc0cd4f29803215e2793c5b1078f0e641e34f258732019c1e44f2384ce0cc2790c319065607ea78fc1730b7e15e270dc05900b6386a78ec63d0e493c6e2df806d03513c661008a0e8eaf020c3ab8f1790461c9a78ac8010ef720643bd4f138b9e3c460cc8f0f8c7a1ff2786c8210eed3c2e78187c09e130e641e387ad81061eb441087249e0f0fb41f08b8e9e0b076c1134c1d997e09dc60e47cd903e1f32413c39f081201141df46678af21b9433384f08e37209c38d87e90a7d0ebe1cb83ae9e0720843d64f0189be13bc21b4adb855e2b6a0bfc16b02fd1bae36c86ea9dff01ac0434efd844e18e277dc3970afe0f9c1d74ef983b60cc277bc2770b0200e40c04ef58d261bca062c0e102090306060800d01893b8e771853e9de7143c1d984369de31b8c29a86bb0e093bbe38182cd045d3bb61b3811502a93bae1b580cd02ad3ba637186a30e093ad61af8eb48d1f1a3c33f85789dcf0d0c3774ee58a823b8e1c28ee18fde1fc43ce4edf8dc60dd429987050b760d3428585e71da13b762998ed69db7076c128822c9db313d429d4ed78dc60dd43834ed589563b4e38e874c9da31b8437986630b2215e2083c107001e0432047c1710086166414a818e811b023c005808c8777013c1dd4711803a005c069470f80121c443874ecf8dc61a8c38284e10cd93b362a086fd1d9720cc3f3473b903e1cea764c58f0bc13b1e322859f0ba53b162c0817e9d8705cc761475d87421d72761c2cb03553b061bc87029d7f16e40d54ebd8696057a75dc26d06613ae613382d89d6f013c0844eb586720e12384c6e30e110f4e1d083d29d670e7c0b88051004d205e2c9843307711c5638a88169d632fdc5fa84f09d5f3aa43ff4ead8b3601441de4eab8fca1ea2754c8230ead0f4e25883f707a53a9e2db8ea28ebb12c41fb83d68e331c643ae409b827e026a10cc219042a0cc2752c3a107a53a8e1d083d49d3b1714114474987423a7207fc0ff0e913a8630b822c9d3f1c7c3a74e9d8b8a0f5274dc0e1024503fe41a87e681f703fc07d80269d3305040af47bd9d261502234c50908d210da399c8190e651e1641a87bc8e471c8c3c24e9790461e9274ac5c503551f4e41a87d28f7f1cfc3f4471f8e3e1efa3b6c8290ed93a4e72e87e88e3b1c743eb4e918f521f943ad47038dc61c0a747c7a510461ffa746c13f01a53a2e11e8a0a9d13179c3064e878f06207c4154e858e3a1e2415d4e8383b608a2740c5670ada18d273fc55b0aba18d273ec721105d20b6735882d0c96203e38f880e9cd70d047354e7b85c239e619282309cef05d40bb83309cab1b6c30d8e549cc7398c52d4e538db2394a73ac7990e7f20a439f4b0586720cd4582478190521e02739c3a3074a13c2738c47b092939be23d84aa9cdb0a247334e6b8a0e1bba734c2671ccf076c1a783309ccb141c0a14e63848627ca730ce5d0f31397e0668a529ca7141c37647f58b2e0efa31ec8210ebd18ee729838681af18ec2b2863c81ab035400a80d68f3f1c8c3cf470d8e1a1fd42ac477390221dca3b8c8350ee1397641488269cb71e5c72cc8350e91395e41d87518fe21d42419c835106539561b1852b0dfa0e14729c833106a1e5a390c7210e890e2622c851f0a810e1e1c48303070d151627d83370285150e2a284cf0a853946176835d070d) (q (ReplayFast.packedGroup 6 0xf026ddc205141d36e62d1857f1ebd362e03688351f26362a064cda3019237aa6c4c1151ba50326046841301910446088870e819302341ec8d8d1c0e3f1c3da87670b6201841e180c91b7208040ce8d89022a37226dcc0c91be936c67e58eee9b1b3d8c0464d89905206726c2ce9700c20e646dc8d8501ba02446dd870e8f673bec7e584628193023420980c91b451c5e1bc833081933f640468e07081237ac0648e0a8153024401b8425015211840a080db8a72057a064c3d91c0a03247e387b50ece1ebc74b87b31b1237ec1c987171b1a05746e680db029200ec6d8471787b236346bf40c99f8e1ed43b387af0f6605b4030839900d63f0c06487169b1b059429c81171b1904ae0fb865104b5036e6e6812b1df5032674b805f02da04940938f3501b60aa40ce80c90e1e36ec6c2803b1af536ee77780331b71362602f8d891eba3732095c41d03ee04aa6c6c4cb150936262bf81bd0ba21ffc3fe8e971b9e3bbc0358f931b191c5e0358f931b1202440928f3501b636ec01987169fbb14e40b24fdb8b26182a6e7c05f0c7a3c0c7ae8fc71b9d3f661ff808c9d8b017c7624f6387fe38126fccdf91b063d8c6fb4def9be237bc7b18d809faf15f42e84eef806e3bba7eac58307613f4e088870a966b045c08a8b349dcf12641df4dc99b9e10f46e44e0384020662004c009019d1ece2d285b11c050f2e3d981170795372e022806f010d37266e4805f1b9e37446e581b91dcd3f4603680889bd337a46fc8de7037237b27e7c54d075d002639a80089ec700dc77785a31ec53f3603688349aff35fc6e88dcf1b9a168c21e8061006e3d8c7774fcb8f6e1e9a2eac2431ca9174e2ea854d0ba53f2606e803301221c3a3fac49d0fe9106e0378ea48137106c04d4c5598a631542784e7b86ee39ea7dec425075d3e8e1d7854d078d3db6366849e9ec33a3c7874f5b9e1e15fc01d87ff1d2e0ec27a9ce5902a93d362d183c69e23017c10085a503313c3e2bf85ce9e1716f41eb4ef58b4619241e38f0b08c93bbe2128efa9dcf16c41008e6b9cd63c9a76fc59307793b167e385b1040239aa6d0c43d08763682735c7b50ece06626f4ce6b1be206d46f44e6b837a073c6f24835843a20b62df81a890530aa409348238b8a0f5a410c5a51e99207e1bc8eee90371b6441648198b4a3c3a408c5a51e210a462d28290901716a47ad442f873e10ba403c06901091fe602a8fbc8cab16cc32a47f180b23db23f7c0671ec11f961cc8f528fc7019c7d147e182d63b123eec6d91dcd1f6e3708ef48f8f3b7c76e417d82d605f20c0c16b03010eae1cb83aa875b0e5c1d6419d82da06720cbc16d032d0f261cc83c8833305b40cc46f98db61be237fc6db0dfd1bee36d86fa8f431b6473546ed8db21bb21e5c39907951bbe36c86ee8dfb1b6c37e47538f421d4a3a3c7a10e8d1e3e3f8878e8f2b1fc43f747178f2a1c5a396c7950e5910663f284188f671f943d947378fca1cda2f2c8110bc91eee40887ba8f07207c3c1478d90521e32389c8290e251ee641487b88f2320d43c84787906a1e1a3e2c80b10351ede40c87c48e63208c398447f904211fa385c8210e15179640385e48ab31fe42ac44d98fc213623c8c7db09b11e3e3f184d88f1b1f7426c447f8f8e11fa20cc7b708310c463c883108ed31e3c18847138f1a0c420ecc76903b1002638980088e171c2c00447178e2e00222b6c56d0c193f1e2d88067087a0f1a7e2c5bd07a13e960308fa49f8701ac7c94f7380ce3dca7a1c3a11e853c6e0b98f1a89071b942414f2780ce3c9a775c52d1dd53bde0e48ef687770e7c1dd43d380f20f4a40bc39f102d3b0e03b8ec28ebb01e43ae4ec98b723b22073c13d01cd19b6372866c83c305d40f047018dc61c02382c6e30e091c1e3718706835305cc0d441a782e6069a0a6c13b029906460b88190831f05c40c7418b82e2062a0c6c171031906960b981a487830e7c1e046f38dc21bca1ebc3a107ad09be0bb826e831305c40c44e53868a394a1dec39f07790ee61cf83b8896b170425a4f7180ee3dc2778c3791de13ab61cf8eac9b3f01840338d9e885f10bc1de4fc1864a0c7c16c4fbf804e15a40d443f587ea3a8a787c1b91e1d3e3e2de8ea285bf0ffc1d084af05bd3d8e7b183c69f1301b40424e698b263e223a2c06b0109088e1bb8e6884431d1418887f10f2106ae03681731e3616fc110822303553da603682cc8ecf1e543b34f5d837a3da2094c4a1025106ae0d58f1385820cc2788c1b902da3b1c1018f109e1f05b410186451e251f5e02284091dfd12ae26c87d709550a460de85af1e1e17420a5cf5d0b9d0436148814b02190b360b982cc9e7b170479e47cb90521f2a1d8c3970761066e0b6819a9ed305b42d28f8e9eb705b47d2820b1ed13a560b98e948fbf05b47ad47d78fae207c3ef4e9585963a527dec5a51ed93eee2bf859f0c8a173a166c5c30599201639688050b9d3ee6402872c8e571cac12487e50ef91fee3b385590f2a1fea1eac3a107a912d61d08079096a0f5a1eac3d907a93b362908ecc8cab19542f04fb782823ed61be815c9f67160c2478676901320644044fb18ebe09227d7c0d903fa0922786c16d1e193dbe2c684991edd1e2e41a878b06213eb61a782a49edb05b40db8f6c9f57020c2d883990e5a1cac3ca87e50f6a1d941e481191ee5) (ReplayFast.packedGroup 6 0x13ac7b68b48a1c3159430950df8632137c32b842d0d9a1bcc2ae50dd884a27d286dc3f71f1d436604880aaa1af0f6c5c650d58276152c0af50d39d1a2fca868c2cb1961433e1ec83ed202e339a80ecbeb203a31c23d2c7a50105433609f901ca1970c9c27582cd212219b2864c0d30459431e7548778a18b4314028804516f543165c48043189d430e746822ca18330b465790bf85963d2a85ecc13026632c285dc13d026604b46258c230596048a85cc523060942de0278c00a16b3ee404150b396f642740e881a90b72315a858c205049142be06c8eb0a15b080c0db8ab4a15742ac102820118f942ae27784e709be13ac5f182031d6142a609f80d8a14f31b41008be8a14304f409f90a0a14b10f484950a39e3a020a850c18d02e21584013509f86c20e0a84ed09d035a070c5be509d988a06dc5bd509ba13607140dc8c44a137315c0d68c78a13318e484bce8d044d42560f48850a1273a345d24153822e054a3edc51106a61f6a848c2950315423e0528144a11b18b475145ef8bde17ec2bc508b8a3241fc33c8690a0fb13ec743429b853641f2214c4f708511a462fc85ed0af11a0634086910af1422607f85429c7b02d40a6430582ae07c607f853e83db07c418281ec9ae338f46b883df1c85421e3278f80a10b0fa41f38d74a10738fc6b483ed1c814206289868520ff0d6437941ef866a08dc0f7507d8b320642143c30f050d41ee1bd822f8d5614d4382422b845e0c7c115507989ee1ef43ee41ef83ae07ba83bc62f20bd41d6299905f86f61c1a073c48701cd069603981a49057417c41550738c3a41c61b7852f0df941be2ca818ca08303a48204ea18a061bba3bac0c71d4108463ba8210a0db16540c5506b8d5a1c123bac7510ee941a628187dc85030c3c0f28280a0cf19cc14150658c5e3ce2214c4170851418e34386f2a0c316447c0505f8f9a12522f8c5fd0be215e2824c52b2091417619f86730dd9414628583570a660de438287070bea414282dc52d06de412282cc61d0df9415e13382a0a0ab164c1df4e619cc21bba141c33f05061bb2829c7890e9941462dd8ed0a09f20cc37e504d8362383a825c7470fa1412630d86fca08f07ec822c595031d410e1a285070ddd410633782a0a07f105c225503d80e6009a81dce9f089540e631286fc9d0f03c40a142839d0e0a0a81bc69d0df540d613a878a828f0cec27e80a501ee051a819c5b30bc140c60c98228831301340c4502f821e1a5c16d502d8b1e062a815c0791d4940a62c38e08a04f16c40cc50258eae3822802d0050661408e0388124a04304647b9501f805e1d5c807501d844a03623b4c5a500b21cd40cd826506ca08443b98768a03716942c086490b9d40662998704a02f01d47c74fd5891e3f5238fc71f09b106ae03981aaa02b02440cb876b82361c3a104c581005e169402a87270e4a3aa431e87e103021fe439a819b04ca0cec10382090f161dac0f74ffd8b363ff27f7c04d1fdd404e332826ea02301342cc829b031d3b9e1f88ee6a01f1604704500d8b3601441e0500b83d2273a804c77b0491401e2d183e5005e20162c08804a00b17ac0f04dd18b02167c3228dd11c11400e015805501054006070829302113ffe25883f110453ff602883be900b20140414ffb883a0eba217c3ef085d3fe614981029fef15fc7f943bb89320eea0a5c59f0c8610ec0a54ff58a9613323fac04f0fe910be025842e9fe70ec41d784fd08f610a43dd84d89fe307a412447df8b561f7a7f7c58f1fdb0a4c0c74fe584f23f927f5c0791d4d3fa620e8fe78b0e0eba7b0c5b71ec13f0e2d5802b1f853f962c281809f7b161c7de4fe38b5200ac21d8f089fc316dc2f04fdf84ce0b6a7e5c54b08ed3f0e1058fa381063da678e81989ec30fe47a14f3187e60ef278dc5c503513c5632483e10b9d1cbe385872f01553c361ed8ec48297052c1e34e6b875e3a3c2e74e09806a07a40bf4dff80c60ab40cd4dfd807a0f740c08eaf059137de133837705b537ce1248f150ba537be021808a9ba33aa43ff85ce9b9b10f477a405f80be08042d28f0c9b93166c0c746f99e621be26d1c40f0119363632e85e09b17166c0c64d85808606226bfc0430109314600e8108905b10944ed47358b4a06fc0cc44658b62019c101843b1cd506ae112882c821b3d8477740c98cf215e2054cda31e8a03247038d8d087a37dc7b480a91c1237346e884a714e102a67038d8d087a018404683d90b460f1c78187fd0f6220243db87350f5e1cc46fb80c900da3e4c1e18dcd081235fc05484651bde172c2d1806d1f2610f42a785510afa15fc6e48dff18a2313c6c28dfd0356010424d810c88cb02341ec8e071b1a10f403085a3078e1ec43db80c91bee1ebc3988735081202a423285391b030e4c0b240a980da3e4c3218d81106a362c0548dfc9b0319246f98d811e3602440fe80ce9f2b0dc41ca4df9806e10946fc4f638a7e3d7e3c687e89bf3118c3e187c11d2e3c0c7d14df79c0e02341ec80c900da36346fc84091c16018421e85a3078e3c0c3fe8f5f0c92172c2e9857f039e37da7afcf931bdd3d760308fa5040a3e526f9c6490c8637ca6fccd8d00c2381c21e80c900da02341ec8f9908123e4c6fc89dd05de0bdc17a8a37148e288c1c88e0584ce0a726e7c1df0af1373616581269b930814313449d893a))) (q (ReplayFast.packedGroup 6 0x1eb618c83270b7240b485087a90d0e013433fc2fb054103b62f3864f01da1eb433f4ab78632137c8754a99805e00ac5d847ad8b66139c19087a90d0341ac31a4421838640a2076c421210e00d46558bc7172a333c01587ad01da315c81485870eb63d443409025200601645f990cd18f11a061ec83df1f1e339a076cb950f5a03b4340859d0b7a16fc70d8c7901061c9474688de8d03179c32785950d021832471c04d0535237e31e87f117e51a060b8831909be42840c580130d021bca3d6c5e7036e070c0e68c7918ae32dc0b985bf0b2a428486580130af1108601a8d170842193c2f384e706421c142d986348cff16cc1958321213110862d985e70c9e0c6419581fb0b2a04fc09e8eb309de04ec19084df0d921b041ca86f30c161784234816287771a8c31a40ed827e04f475983d91f1e2e8466e83df19ed00d6195813d063204fc21080ed006a0eec75981fb210d0eee1ec8f8f07760fac1f2844a87772e341ee8b88806b03b42f3842107b232ac195813d06320c9c275813f0e120e7c2c98eb303f60eec5b68b7b172207a401a81c5201e0f843ac8b8d0e6616f480b8f0b16e212bc86c884d083a15e41dc86130cfe19b21ddc319065604fc09e84210e123acc0fd80ed07b232ac0e883ed07ca2f146c38e0719c605ac0f4900f202e3c2c3aa8bef0962213c04880551fa630ca076c421027a04fc07683bb1d661c2638483eb07da332a384cb9107ce2e221ddc0ed084232ac5d0813d027e07441f583ed07ca332c5e28d011c0e338c1cf864503d2403c3ac877b0492080c63a81731ffe009c619804f025a305a076c42107b232ac19583190e1207ec5d083eb07ca03b45df8bc1085a0eec88940ed83a20c64193871f01da316466981e90b2610b41dd83b91836125c68d82a504fa2ada076c57b03a203b43228c4f0f5a2fa2076c6450af6074418c83270b2643bc216804f0772125c15280ed18022f6c3d6c1e9201e431c85840ed86560c842bd822d03a204ec07681e917c2081454c80a501e22c3a076c645005607443d687311d52440c5f0809100aa081405388df11c62bcc076870e8f5b1de409690b104922f747ff90aa8e3f074427784e709be13ac62a8ceb0b02403c322859f1d521ffc2e6470988422e8409f813d1d660fac66e457b86560c8409f80d91d3a3d0a210ccab027a04fc5d081d1221e15ec75987ad00561084384871f0b46016c04187251ea23c0c4018e8d11aa334c552c57f0ba123567dd8fa517d11c26210910f1a0a0e842268cab065604ec2738321027e0fdc79e8ea30e12171411480d92156152c58e8b23163e2c8455286db0c360dbc27d8ecc8ebb015402b875d17b91c7e015813f027a3acc0e88ceb198e3eec2bf87ff10063a5c7a883b10106122402c805721fa31c46178c13024604cc8684421a21e108486d8cf68897436c66344218af604fc09e8eb319ba2e84655910f0af61eb40e8802b0b463c2402d80830e4a3c0c87f85250c7a1c9c74b86170b2a1134682857f07620ebc27e847b083a1084746844b0ff2179c3058c890b7e18d430b844d0632139c19084df0de62dac38287910a96348c3f3853b11a9112e2258b630e3d1eb609f813d1d6632ac0e88bbf006244245e590db1ba22f042d1805b0f5a43fa884ccab0c8a44526e8c031089a436c8848bc08af7443c2268cab17420744195831903f615ec3228dd117622f2c01790db1782168c02d80830e4a3c0c87f9109177e421e2c99086a213016c2d18b6103a23c2404185250e4e3a3474b8ba508823fda6e8ccab221e2e840e891091ba2016c80f8c608af7443c6828cab1742074488d802b0af637441fb8ae68af7168c02d900701063d4440185cf1e1e15ec2be8c4f18b6100c216911d892e0ee288dccab03a2442c884d1091955443e5d08cab1a0a07444f286491a1544360fe90a89a0b32ac5d081d10c824354887802b1a0a44346e885a3200e3c24703843d22333a345f04dd183a213bc27384df09d6315480f8dd100b201546758c7103562faa88bccc7200e313a886c02b03a21724277813d09be04fc7598437082a44346638ccb0b463c24880c43d22014436015911719c6168c02d910ca22f10945704d0599562e8486a910f0b92341432f5111982243d40968c2c9a0b190488883a10056074409e813f0bce16f488b87271ea23a5c4018c6102e2165475991190af233747778f0f1faa168468286631a11446609e813f02e23acc013804d182e3bbc60851178056400c041805900ae43d461290cd17b944460e881e9201e407c3ac805500ae1dec12481fd21ea42a45ee510f8c8207448879115176200bc8888f51100619040e885d2a223020c02b9110a22b074488783a1027a04fc0b88027009a444e5d4812d222343d45d7510f827a04fc5e0910b0b46016c7598bbf0062443685a8f0ea2172ec45e0900780b6401a884c1d107ee2762883c067103144160488f5d888e3d72881c1c5201d44067468be8a10f10b484350ff80b60f2287ec13d027601340824d2b9a4e34ac691c5910cc6348c64490fb8bce3c7a87cc39502b943de0d98c46877b164c1de50f5827a12c409250f38afe16046488051188d43c60e981cb191a3fb462350ef8b26100c1dec42d077943b630690eb8d9a1bca874c6850de53e3609e813f1f19439e17e815ca1cb082c7d450e389be) (q (ReplayFast.packedGroup 6 0x25a429180270a7e060c18287e916620c0c39f8e868aa313bc05084df027e04f4759843701d632ac01a80ed12b215440e684ef0142137c21b89da954f06ac63645518da615424bdc4ef0656139c19084df09d604fc11490ae8aa3016c09f813d1d6600ac6578551036e31a44bd87c3154e1e9c39990d917ce06ac65d8aaf8c8e10ec2314aa7827e04f47598caf075e0eb42a6848921fe43f42508c0d024a04b4615497b9d2e1cc41d790d90a9a2f9c1e381ab087632ea2a8c13f027a3acc65781710276020c55e8a9f11961c9c0138e97009a060c1d68c0d01ee2b5a075c02b1956028401a80ed12b21624277813d09be04fc0f181e901d61c9c39287291d2e3c0c3db855112f63acc21b8fa7027e04f475990a1009a2a9c3238463087632c46638c1321223f546774aa799a625ac65d8fd52122346a4bdc4ef09ce137c2758c551896016c5578f71059a308c3f28c5e8aa303ac3928f030e4e32ac0f481e30056028401a80ed12b216240e6897b0aa23f8c5538c590bce19347d38ab38c1a3c045568aaf988a3f1c88c4aad873e0c6426f87491e3d2a9e7f18e9703c600ac277813d09ce137c275813f1d6610dc7d38cd3075e1534784843d11c73a3475845519d2e07a40f184ef027a04ec26f813f18a63acc21b8cc7072e0ebc2a8858319de238c6098a9f013e3a524bdc0ed00b6314c850804d12f503ae65581e903c6028401a80ed12b203ac02d805900ae31c46298c2f21423dc402690bc92f704cc60940eb995607a401580a1006a03b44ac8083036e07340758c7118a61f066588f711fde30bc0968c1281d732ac120823f046a07340db81e9014200d40768959027a04fc1cc897b08c61f0478183c70b3a16a4075839f1d66311462c8d87189525ee1cc8cab048208fc11a81cd036e07a409e813f087610f40758eb3188a3164859822517c103ae65581e903c600d405080ed12b213bc26f84371f4e334c075896b98b232ec7f78c1a81d700ac195831902760c840968aaf01d62a9c5568ab30c9a0e541148f71186d03ae09e809f01e603ac1d687a30e1625ac4bd84bb0c9a049461b4aaf81d204ec55780f321c52566277813d0276137c09f8bc7172a33f4673802b07c60e6402d8e091c3607a462b81711d6610dc20a8ccf155e25644ad809f004e013460c8e950e4e020c0db81cd025a31e42018cb69d2b3a5c38780ef0759386e5e38b9519fa339c70483e309de04f409d84df027e386c62b81711d6610dc20a8aaf1602256c013804d030630640788b2c9c37382402d83e30056070c04187270e6243648694e0980b60f8c015813d027e10946678eb318ae070c0f48083204a1ca42a6877b1e1210f42298faf17e503b601a80ed07fa2e54704813f027a0e840b98027009e30640968fff18693826655803501420ff467e8b95178e04fc09e83a101da05cc0138029199e108462b804d183211a409f813d074205cc0138029178e33f42108c57009a306474a8133196d11a60968c3488430fa423484209ba319e43364d8782e63412691c13b02c134162c4832709d6179c2bc86cf0d9219b25b5c0831e3a1f7a57ccccb189e191c7f84ac398ea0fa463647f19a020fa466940ed87fa03b23a4c6790de511a67488fbc87ab31d46368c45084a07a458040ed814200d4655832b027a0c6409f8bc7172a33f463c81b701da333c75981fb2016315a076c059036e00ac21283e901061c9c3928e970c7a0ebc2a687f1033244345f940a1806a32ac0768469178e343c5ca802b01421d245618c79036e01643ef87610eca3aa47a8808307b215ec5f983d51f1a013c0268ccf0842315a561c3a1027a04fc0b985c5004e013c0268ccf18ae070c814875b1ea2434c1eac3d520051d26050803508d22e546558bc701da343c195813d06320c8409f83f70af608b45f9820515861d2475981fb18ae07a455a4749995600d42348b9501420cac076832107ee15ec1168ac3178e2fcc6878c19199e2be43a48c7895f30e5c0488055005605b43ef87610e1e0f4c06e8c34958706dc78d8c78814300d423480ed06560c8467390c301412a8e0e68cb6880742fc61a40a1806a11a45ca80ed1a1e2f1c655813f158605cc0508ccf07be2a8a050ccab178e0cac09e8319027e0e7c2c98eb3085a009c0fd804f08060282551d10501b22fca201c4032239028660c8c5703d2070c0b5805b073200ac18c813b064e344c152858504fa382457c8aa301d61d54050870a958703b401a84691a1e16a45ca805b19562f1c015832b027a0c6409f8c79036e080c0cc87651ea2020c1ef8ccf1d6607ec62b81e9215911a65d08319065611a40fd86570b1203b465583211d1a08b4561840d1d92178485585b7159206dc563cbb318fa31c48828be2958703b46558e8d06320cac23481fb0cae0f6476490ab064208b409f813d1d66162419386d30bc216dc2da8f8d05b2060c1ca8b6b039a2b1c56182e515892dae65883df195d2d8e11490a8959f00ac0188bbe88d32b3c23486571f9511a686f84ef08d22c8e09d815e959f195c18c84df0aba1bcc09f80d3159d2c7e2d48f08961f070c0e68c4a959f195c2c4860f0aca2e840768cab06560c841168acf036e07340d486cf18d12b3e19580ed064208b432b85890c1e15946558319035242ac3678ab5159e0e541218ac695e70c6409d832121f1) (ReplayFast.packedGroup 6 0x9c0fe80431c0e071488190090eb10eb61ea817d19fa340400280a102e610046658bc5195604fc67183dd220a034c5f7417d800a02841958321027e0eb40218f8d02f90eb6655800501420f5407584ef09be05cc200843706560c640fd8421005201041d68f1b03fa118486e8ccf189e334c3988af9218e440a230cbc7177e0f9c23043ad89de137c21b83ad160e2afc3988425176207145e34731999e071462743ad875a4374395ccc70876334a210c13d027e009c2b0856f0cbe183a075c1e30e561084075472b80864282210c173080202b421083e70aa32f1c0f48c56884305cc21080a70b8a0ffc751446182762ec45e38bcb1752161c0e286490b3e3d6c7dd87ff1d520ffc0c080f71539108620080ad08422ec45e38bcb0b0e07140a58061212510860f4842518ae31646d88aae87ab02841958321027e16e40bed0c9035103ae5e281e91c0d02b60758bbe8157109405540a19d1a0282053c4ef09ce137c2758bc103d23152050c3190656029c0fd80a1000a32ac190822702fa02b485583b707aa07a41fa91030eb63aac2108eef214d1086426840087eb2fcc1008c7887ab31141008be0876f179c7bd40ad995605f4190832b044e02b418c80a703f6001409d83b70ad6238445181e9014a314c48483f51e010ede0508cab02fa0c841958227015a0c6405381fb000a10041ea83d9076e27ac0f48c4f07ce315a1dbc4ef09ce137c27589d11d4e0eda200c13d027e0e7c022802687ab32ac0be832b015a0c6405381fb000a13bc09d84e709be13ac21b818321360f5420083b7876e31c21ead09b09de139c26f84eb1d4e0f541dbc1ad18a905f6190832b044e029c6558bb3174a2ec40d6820113a102b60508cab06560c847468227015a2ecc5d2843d1e3102b6190832b1d1a089c27780ad0632029c0fd80a1000a32ac26f817d084210dc1db846103d24372230cc451b3e2f842d8843d012208047cb442186420cac113817d027a04fc0228027081223a44ae81e9087a2f820bec13d027e0f6c1db80451f1a009c2b8817d1ef242ac470890d03d236821dbcc4f17d231b40f4843d04022bd2152ca51137a02944f941839362276c05289ce82fb0c6419383d907c2415462b8497093207a46898c19054a09f447240ed86560c845b140ad9d1a02b2075c1e9189d02b62b783190656029c0fd856109de137c1cf84370c1e19040508cab0642089c05680eb21563e9c84d80ed18f231b42d183e10219029e0508005195613bc195813d0642137c09f81711d66010c21b8f8d004e029c7468227015a03ac8558f7d0c8219340768c7917c631b41f0843d00c237e2076c5b104022fa41ed8bf303720432075c90b121e109421e8be8815b2ecc5d2843d0402243a053c3a11782331c212887081433a3463a8bc5000a32ac195813d06320c8409f822717de080442a8853004e010c0fd8e0703d227aa002c0a1000a342a01ac1b70b623c22002cba1076e02b407680eb000a00d421290a5178100d68808cc6800b02b45d083b701d6114c2278cab0142107401a80ed12b213bc195813d0632139c19084df09d604fc1cf8eb303f63e9c1d6842118aa33ac0e181e9030610fc3bc877d17d61cc47548f5101b205f40418229000a05cc053802701e2013c609442189de139c26f84eb027e016c21d843d18b23ac40e181e901b2020c0fe872a875b0eb45e043b7827a04fc54c8eb3159d03ae5d080ed01d62f041f18cab014202b420e803512b2162418c84df076e16742d485b10b5a2f2c5d98bd30bce19340b9860b10ee3b421dbc3b71e1103ae056842519ba2e8465580a1006a03b44ac832b027a0c6409f8eb303f604fc09e8eb309de139c26f84eb01d631540e181e9157d03ae09f813d1d660f8c07581e918c103ae2038b0281570f6c01b84631bf21f0c0028731015502b65d08cab006a028407689590b1213bc195813d0632139c26f84eb027e03ac1f183e91782331c7b78eb3182607ec62a81c303d202b40c18ceb0bce193455b860c830704fc32390b104923dac5f540ad80561de43988ea9015a03c40be40eb9956028401a80ed12b203ac5e08183076f07343698bba875b10ec5e5418380b604f409f818317623acc5678bbf01061c9c74b83af0a9a4294784418380b61624655832b063205e401781fb01061c9c39287291d2e3c0c3db8fe7177e2abc5e585e70c9a18345568bb31f8e424a075ccab006a0284076895909de0cac18c84df0056060c0bc81c3084207ec0758437198e3e9c7f18cd281d703ac0c18319065605e40fd89f5073e0c64195817903f604f409f83ad109a009a1d6c319065605e40fd83b713e5060e0758cab014200d4076895909de0cac09e831909ce137c275813f030607ec62a83ad213a2c3c0b98f71059a308c25b8c5f094e23cc58490bb004e42dc78043ad80b600ac2c48fe30106316439285e70c9a3e9c7818ab2830703ac65580a1006a03b44ac84ef027a137c09f8eb3086e0eb409f813d02e204ec2308abd153e232c013804d0306304c0788ad688c306dc0e687c118e10eb627780a109be04fc09e8eb3086e03ac0158cab006a03b44ac805b0aa21ebc3d887b51d2e1cc43db872d21b202b404181b7039a118421d8aa7075a122407990fd16612a9e6698aa717d12cc64b58c0503562f6a230c13f027a05c423084fb160e)))) (q (q (ReplayFast.packedGroup 6 0x1f046258595160e07cc026818b05421b343d980d90f591ece6068b9516fa06f45c247ad89de435426f8c4b160e01440248437001601340f981790f82028441a87ad0f662db44168cb503a633f25b6ccbb03a6343a416cb6d087e20b25b6cbf303a62f9a416c82d196e04cc60c482d89de137c21b813b03a620b45dd47b380522e448628b7116da2e64212843f172a190c38487b28f5b07cc32c87ad0ab9312e0508ba10f82330c0e38c6096f7312c5bd8b7d035e2e125b1c13b027e2d8a38ac7151f6530366068c5e9897312c0e381bb1889312e63481b11895317e65b81bf18d130360e981bb18f12d8e0fb80ba832f16540fc818c81430284035813d0276049404684bf02bd0286050819700823d145b141979e8a02846068043032e2ab4629ccb718ae06bc63c4aad955a07240de8c44955b312c0d98c68832f002c01f8005008a13bc26f8fcd18a6317c6578bbb197643545568437196a2f9c21f819698bf010c0e48c23025e3002629cc35183204bc65b4c0d81422d8e6068cb716c62cc462b81af1f1231e25b1c0a1196e2d8c64e81b518f130360508c0d16c6314c63281bd1919314e0e781b918d12d8e0368b62981b02845988c0d039206cc7c48c68981b312c0de8f8918892ec62188f2e96c73e4c0024b3180862c1a594c6590b12183a3bcc6590b123f82050c0a1007e002c3bc839300092c3e18c84df0aba183c2c886f291d304f409f856f0ae2009a050c0a10f8304ec7aa40a1814202140368f450f81129e273810f09d612dc190832b044e32645f28c9518ca328465388e90416129c59447c1a136327487b8c648143368c19584e7064216540c78b07031a07e4002806900da089c05086d30f82179c5878603164f035c3da8704961f102475647c1800a01a403687c1161e01bc190832b044e23a459390ab141d2c9e0028053176e327464a8c65194202441f090e48f831f045f24b0f993231d40dc8cfc8f6b16ec31c40a183f20014034806f06420cac03682270526023c09d84df09d6127c58487b5080242ac4da8a11141e23cc05047b596120014034806f06420cac036822700a604ec3e087b502bd2c2627784df086e0014034806f19322f945db8c91192a10f40cb47b58a721ed2583c1f320dd046e08d872495f30f7c1e34757827a04fc0b9807b004d1c2e2c3803d0eae05fa10fc21f01a9036610d80d8832f1094530411b82da18f40cc81970aa6046c3854af583620fb42d28804958308045064abf8a5e055a55ec3e3219d036609f807301b12ace2e58e8f1ddd2ab60348e8c9553326468087df18e92a9e64c843b19292a7e65581b71911257608e869d1879256665081b718f9243e72d8382921b32741f28c9492172fcc1f08bea91e71f0c474c43f087a33aa465c07b1e3520b64e089f7014a29823e1c4ef09ce137c2758bef1d6210ec5f547b58f6a31c40dc8ce68f832fcc0dc8be28f6b1ed467e843d0f811ed60dc87b518e91f0609d83f518322aa40798b268f6b0f846e6477d827a04ec7b24779827605723adc75b18ca074463c475b836e06fc64e405f96460014277832b0642137c02f806d044e02344e889dd0812033421b8be9174a20b45f7475989de0cac273832109be13ac11689dd13a203345f28bef1d6242ac21d807b17d5017e5d080050c9a04ec7da86410a7204ec4d88053001604f44eb875913a6040c0788c09182e2f6c60c83ed00be3734602807b18251d6618c83210e630bfc1ca4681a2162f1a233c54b02c111860e68c6888430f8c7f144018032006c2d98d0487ab080c7d887de875b10f450742cd8b121782125c13d027600b454c8ff9175107a6329903281d7397c5054005a1aa0012050c48901e643f460b40059a1600140508173080207a41ea80eb02fb0f841f38cc681d70f540f480a101d616fc0d481fd02fa185c00281730802064c1258cc7154e168c0308091087a3e5a125c13f027a02840b983ad004e15841ea8cab03d2192407585bf035207f43d481ab02fa13bc26f8005080210dc18c813b09ce0c8427584251dde232c3d381c50ef61edc233853902c20df41ca824b059a3b0c17c81e3096e064405443ad87aa32ac0f48649014213bc26f800502e6100421b80eb0b7e1ea41d681ab02fa0cac18c804303f610842128eef0f4e1eac3db871908c6440c5f0843d18a50f5665581e90c92028427784df000a05cc200843701d616fc3d483ad035205f4195813d063204ec09f83a1004e010c0fd83d50842109477787a70f6e036c2334421808604ec398818287ab19241ec83e7211a02b43988ac083d3028427784df000a05cc200843701d616fc3d483ad035632ac0be832b027a0c6409f8ccf084a0f541d08027008607ec62b81e913e90f565f98ce7087a29821d6c5bf0bce139c19083ac82fb028407585bf0bce139c19087a902fa2f1c1d6c64d0d0105f665580a101d606ac5d285bf0f5200140b98401177e04f409d813f07ce05f42ca8043031e009c1d08bc1087a018477a88cd0a72073c0b082f9177505f60b98401177e0f9c3248ba5027a04fc5d881c502fa009c1d08bc1087a23320becbb1038a05cc2008bbf00822ea40be82cd17a616847ad848f0da22f3a0bec04117522ec418c832717760a7413b89d281d70f5400280a102e632ac09e813f01d605f45e28d0119fa19141d683a11e36) (q (ReplayFast.packedGroup 6 0x2b467580a109de139c26f84eb1a023b1406a8eb0815b169402c80a1027604fc10186450fbe20641ea87630eca153c2bf81e310123d4431380830052030c21884350e56332a04fc07d014231946388c7d0c8a401c0cb8c4480fb0284002800b00a602b403e8073013e03bc0ac8c65176631c463e802b1fc6020c63a8f51100643bc4ac41598142001403e8073013e02b4077815900e2060c0158bb717822ebc2348bcb220e04c42be8bbb0d8a2f3a0c1c5a5000a014c00580a101061c947a8863d10061cd40c18203192a3c24553861f21de3c3c6484183800a02840388ceb186e1fbc0988d1f0d9632ea0acc00500a632745e38c791a1e00ac5b540ef800a002c38f80ef1546339a077c3e5034d027e86a809f0bce001403e807100e602b405080ef02b2060c6738c79186a1fbc3da8d14830702b403e80ef000a014c00580a103061d947a88083159e00ac016877d1751060e05080ad00fa027c07781590bce001403880730f6a060c6388c2f1e8e33ca0c1c00500fa01c40398053001602842348af30056020c3928f030306192463a8c330fde34220c1cc290fca329a0acc00500e6014c0fe815919ce31c467181830e690566002805302b22f1c63c802b0b623e8a0acc00500a605640c1873518ca19244f24183800a014c09d87630eca1dec7a8808300562edc0ae864906fa09320accbc518ea00ac851873481df2af467e83e519c5027e2f38617000a01f40388073015a014c005864f164e1a0467b824b03fa18bc55a80a1000a014c056807d00e601c43208cf70abe027c5e38bb308d2168c39a86630c7a2f3c3fe857d0b9d027e320800500fa01cc06380ad00a601fc05084ef0276137c01580830e4e1c94394863d1e061dec04f80ef086e105452889bd014a092464e873518c903be05089d9000a002c0c68603201a1314591409f8732001402980a102763c844e7818313ba276442389b113d2027c2968f010bfe0ecc1b7870f074e279c4ef80ef0a0e11f424987c91cb220cc0ac87e50dfd1a063208005015a006400d807f014204ec2f785790b2616542fe84150e3e1a0454e8abb014a2b82593c64f0c8202842dd8af319ce2f046388c2f19c633cc01583ed21463d1a579c0a108d200ac5798aa318f230d43f78d1495e70f94563c08311ab3d4440185d288d32f1c5d78bb317a60f943f7424b800a01f4038800b08d200ac5d7813104962eea234c0a1000a014c056807d00e601c467b800b08d22a8c63c8fab186911a62b386410bce001402980a109ce0c841f285a301063d44401863f0b9e1c142be86631a4d01f6056807d19ed111676884e706421c120d3c3ed19c60f641f581a7198d01f6056800500a6002c0508d1707ca168c03e8077088a00ac0418f090e4a3d447818803158e2f9423487c317ea43bc46a446980ee2f7430b8468958f001403b8447187e11a602987e50326168c00d80a11fae34aa222c5a307ca02845b08ba508d21c9c3928e971e060f1c1e48441088a10f45e290ef159e3fdc5df4469975e11a4414c131177501f61f280050016028403e8acf00562edc5d28bb31d8a43bc5e2407d80fe001403e85a307ca014c05080830e4a18f478183c909422b1c4148be2958f0f942d1800500a6028404187251e060f24250863d06420cac113807f00fa2b1c632882990523dca563c5a301420f94784843d09ce0c847888ac718ea179c3278b26921b15fc1d7471f9e420014005890d0e3e2ad61f28aa395460f8c67e471f99ce2f041f683eb19c6331c843871e95470f941ef90ef199d2a665f08fa518b11d6e4868c9517ca3274650859f0317111c78440ad800a0284195832100f601d4113818b1e4202b4655875913a2017c2a8c9cf04722792056c00500f6062c19080750656089c029800b01421ef41f780ad18f231146328bb30aa231b21f7c3ef077902b60028053015a32846878c591796334c2a8c3eb203d02b654c8f21000a014c2d587651ea2020c3ad820b156a2a8c05683eb0aa12a8e64e83eb192116ae2d587df03322a7e1058be492b331e463e8fbb18d920b61f781a68f7b179c2de864f0c711d6e5f983eb17d1046e5f78c33178a31d4234802b0122080408d44698106400c125418b800a01d40508469193a1d6c0c587588eb72edc002807517ca01ec632805301421d6c7e1818b19411d6e1ec83eb034e3242234c005064201d4195807b044e02840c58461a1562742200c7bd0ddd069e2168eac83170c840028075065601ec11380a10bce16f431c864f00bd036663a820117dd028606c80a1031611842ca8197000a002c0d3818f05261d6c03b840103a211a460c44018142062c3ad8461032e001403b840088c3118464e81cb188d11860e881c318ad10060508c29193a072c6238595032e001400590f1025a30220d3c1a703a6074464641a795463272050caf30d92069c050882d032e2e84002807700f201c42308401010225640028053106a06dc5db8be5041602447d48c94906b2b1c63241a781422e840d385b9153d118641a846118c920d60db81bb1919069e4168197000a02845d08321064e1b4c16d8a9f003616241958321064e13ac03981a7045a179c78f86cd0cd9065e0248196905b02845d08c61038632aa3e0d09d18ca311c0d88b808f67013458347ad80a22c1a0c5c0a1174103660508319064e) (ReplayFast.packedGroup 6 0x315c2c38047183201ec01880a101061c9c74b8ea902d60ec2062c13b027e339c0628c5703f2012405d40c580b6027c66780ad008e306402d80310142020c0998727196e3a5c7ea86d11a2502b604f8ccf0b0e00c4050813b027e020c385872703c63a5c7fd80c2813f012c001c4351e5d000603e813b027e000405680c5005200c40178003013e030c14d81f91c0d0316056800100fa03140c18209049a060c1d083c30eae012c2258cca841301f400080c50742028410487570096011c0248c9119a61914125420980fa000405680c50306028409e813f04123acc14d8e071a02326463a8581034d08266368e8d00b20824041429b8b2610ba104cc91215608220c1c00300163cba062c0ad000201f40508183018a002c02980751762326416a8c74818b060c0568001018a09361268c7500b20a6c050824d1d1a0b565f790a30ff10936195832104990a6e19583211932093684b87bc818b060c2bf83a7015a0004050832b064208a40628c65193232841fb857b153e2b22062ce8d2156031402a808304131c947a8863d10061cd44ac40c597c603140d3c0591031060e03e800107421d5c024804700f615fc05680a1049a060c6048c01182e3eec2188c1b0bce43343278bdb00aa1c2c0f18b0e83070284000807d0afe02b40c187271d2e3aa41d8807b07421d5c024857f02d5060e2e2807b027e020c06980550eba2fba062c4ef09ce137c27588e2815b000403e80a1015a0314005804b008e01240c181a70c920824866824b0afe174c126c00b0ffe200c74b8ea91ea20ec4041805702d643d45ff416b82d642ea125cc4f18221604669859f0b9e1ffc7548ef7025a4302104c6490096012402383a10142092c6278c1117d2160402a80830e4e3d4475488030302173c13e85a10b3e335c66d820919a5092e324800b0092011c050824b0f563a5c39687ff01063c3c02a80570b422f745fc82d51e95092e32480a104961c9c041805500ae43d45ee424b8afe0ec40508ea90496200c7a8808300aa2f840b58bda849702842e942098bce198c2c88f1e834f01f405680c50016012c02480470142311c64890f318123cb45f2805501061c9c74b8ea902d60ec20c1c0c5001602b400080a10306020c02c805721ea30920c1c07d018a0124023804b002202b4000809d01423d444018183041201640d342099ea2200c3938e97074202846328c6d12b2301432485e70b7a3f547878c810b42164464286630af1069e2c080a10e4e3aa40c087e106763d4440187250c7a406c57a873516ce190c0eb82090ed1060e6278c47188a15fc32485a50b9d03160568001074201f4050813d027e1d5c062841d086a069c12680830e4e1c9474b863d03063bec6278c6d02e21fe401380750495093609e813f00a6016401381711889069e03e80ad018a00041d08757014209340d38082849b10d420e80a10e4e3d4474b880303063bec80d8c6c834f04f409f80531092009a062cf2f00f902b6000807d006200bc04f83f11cd1027e0cb8c4e800301f4050813b027e00042f380ad013e00a4018802f005a0a6c32480c5086a11a2062c13b027e030c0fc8c4f1802164c24c83c0813f028409d813f034e031405e8bb1017609340f181f90f56027c703424d883a243400140c5834e028406287270106014c12640c58c92027405084ef0276139c26f84eb027e3a5c754854f08fa3bec20e80c303c607e43f080c518a9153e05084ef0276139c26f84eb027e164c21a83c10186125c0f181f90fc2315462d805b0b4615f40418fb91e2911f6050813b027e11a688b83b383f202ea0d3c0a10016012c0248469034e10741d98e97121a331c0018c4f0c92401a234c0490096002c04e80a109de139c26f84eb03c60ecc74b8ea90fc231540628c4e876709343938082849b04fc02d805900aa40720d3c13b018105ae07a8180818b15fc1cb80a100b6168c0418f090e4a3d447818803079211a436e86df16ca05ac38640ad814204ec09f8c9500b6168c05680830e4e3d4474b8ea9100603140c180c321e6173c3208b0e83071074218843519323bec64840c58142078c0fc87e1188d02b609d813f034d027e38c87e0800301f4050813d0276027c0b980ad00020934675859f0c8a060c7dd857f0ffe200c74b8f510762020c244805300ae30bc09182cb196204cc0628c128307028409e813f198e0e7c02580270306014c402424d813a028409d813f00b6168c78480830e4e1c947a88e971d523c0c40183c907662da423e846919a6093421a87e103c6030a234c5250b4615fc78a8469075d11f65b485250b460274050804b0092334c62c857f1fce3c54234c4171fe50ece050864508763eec14d804b0092445a14dcf2f000710c421a8cca800305cc050813d027604fc0008029000600c4017802d049a19140c18f5d049601cc013839f222e30440fc829b0186335c218857d0296332a0c1c4ef0276139c26f84eb027e31540c18cc6849b04ec09f8cd303063162125c13b027e2fa40c18be0815b027c03e80a1027604fc056875b034f00a40d340ad80e63a3204fc0a106560c84114809f00b202b464a8ca1101603545f241a7806200bc6488c47030710d40acc1f9018503be0058e8c815b027c02c832b064208a403e809d014202b45b480ef001600a4024808318b208244bd40ef9762))) (q (q (ReplayFast.packedGroup 6 0xf647348327008e2b0c3f88f3d05c2342c1f48be9185a336c21f82b71625011e0148bb0800732ac014800101420cac09e8321027e01540ac800307421d5c1fc8f61044e1ef48558905004e014c03c8bb106420cac11390ab1206241c04187270e4a18f402385ab1911011e27784e709be13ac5e58c7d1d62405461b4003800200a402a8159008e195c0018cab0b1202846638bb1000a006c00c805301061c9c3928e970c7a04440398c710fbe33ac2f385b30c6a18e416a81fd0c16060c0cc4111800600040148055008e331c5d88bc119560564050800500a6020c39387250c7a0e5c195832117d609340488ceb045a16ac1028c7100ee23040888c2e80ab000c02a8cf681df0cac1908efc80ab03bc0fc8f2d074200a43ab811b00b201545f1411b86420e8401487570656089c655813f027a07e4013817111d203bc0008f8b0b6e02847bc811a83f303bc0008f8b074200a43ab8cab01420cac190805300ea089c0d48197023506a62db8f82823706a408d8ccb155200c485141a9827604fc62c8cd3005e1c2c04181e30e4e030c74b8fe8823704ec09f86470236078c061841d03521f7c3b187650f6e3d442318083087e00c45f441a9988a31b401787a51fcd046e1ea8c450e1631b2077c1a9014200a46558003000a046c07780530032006c0008589178200ac04187250c7a07e40398c710fbe33ac2f3864d0b66092a0fcc32b06422fac1268ceb11e608b46dd41a9814200a46558003000a046c0778053003600042c4832b064216dc3ab807900ea3cc41138acf01061c9c1de81a910522eba0d4c32706420b5c0d48c6d184a2f8c1cb8425012221ac3b58a34835307e40988c2d03522f721dec0050032006c0508d050eb107e66578be703531094560411b80a6006c671875700f201d4619811b026232d2077c41d000a006400d8cab005200042c4832b064207e407785b70eae01d41138a0b2156179c3268637035215e2077c00500a6000c655800101422f04104802b01061c94394863d0f6e03ba0fccf01000600041f98cf681df014c67586470fbe118c638807311e5000e00080ef005600b40018acf1ede2ea2001c02901de00bc01881f90006313a125c63505aa182a0fcc029031704ec09f83b282b300bc018813b027e011c5678c4f08620562077c02904962ec40fc824b00b60f0c6558029014203bc0cb83bd01061c947818a9903161f0c4798fa51a01062e02d80a101061c9c74b813b027e3c240c585a903c6030c20e84351fce334a1dec0731e5903be1958321045203541d383c31e121f0c47980ef18e907e612580010b1202842f3864d0b660ef4305860d083a10c421a81e303f20f2421a84310b6619342f3805b014218e40fe83fd044a1c2c6658be9087a27721fec4350142016c041870b0e4a31b431e90268793016c7038c4f01061c9c3928e970c7a0ebc2a68f09087a18e45f081fd044a409c62243bd849600a409d813f017a182405d43bb80363ca216ac5e70632137c222424b800200a4125824d800a00642c485b30036179c2bc864d064e13ac126866d0cfa19e40c78f210c19093600c85890b66006c2f385790c9a0eea125c2d500b6028404187250c7a1c9c00283991956000427784e709be13ac125824d00ee0ef42a685550b522f2c7588c37204a024438780dd026225aa1dec4ef09ce137c2758f09077a3ac421e840d1a010ef621d8447081a2fba125c05b01061c9431e800500e6092c1de843b0fbe103463a43bd80b6020c3928f03000a01cc1d383c900e218f463e9021186d0e9e2d485b118f90b5605089d8853716e42f0424d878620d48559026849700d478485a918f9082600c801b0b12179c32685b30af218d40d4c4e706423ba20bfc0a1027604fc05e80bb083a078c0fc8c470b0e03161d78e9102fd011e20283bc805332ac005800106560c8401485b9008e031411681a883171c9c3928ea91e060f1c2a685a902fe3162062c00b1e5a001204fc43b163d011e00080290b72002c00285890bce193404f4029818a011c0058005000216240508209001600140258c6d18e20f7c0148c7d01da16a40c58be282d7193481940c5808e002c00280010b12028406280ad02d608262f3864d0b66027e04f85e70022004c18c84df088a18d20b5c1930052002c07680ef17d62fbc2328bf481df01640c980830e4a18f478187df15523f1c67540ad8016001420680ac818b002c002804b07b202b405bc0b707be0fa467140b7998e0f8c66540ad8cae10c4239409f8c1602dc3064047808e000203ec0f501e626da023c00b07f9000603f807d00020f64734809f07ca0fac3848cc71762002c0239110813f000403e83d91cd2333c1f48cfd17620f7c673800b008e306409690f51869000603e80a10002327404f8ccf0062031463c816b19ce02b42d88059010603bc46f8724815b00040628c7900b201f4056819718ad05ae00080c518f2016403e8c9d013e333c01880a1027604fc0b5800b00ea02b45f9808318ae1c9c39281f91d2e18f40618e03030710747e7416b8742000403e813d027e05ac62b81710092009a0b5c07d018a000463c80a100b2027c667803101061c9c7548e970b0e02b41d88181008e03d460c40c5800201f406283a10eae011c60c813302d632dc02b840282d7000403e809f199e03141d087570092) (ReplayFast.packedGroup 6 0x41c43ba8abe81c71bbc73e80e28bdf348c1114185869e0614345829e841b39643b8820d0f1517964128831027e10ca275c0b909d517863cc83848b6b197c30184708b57098c3c545518a0e0d142a881428b0b03f471e45519cfa394a2a6c6610aa103e607c80fd004d13be1bc82670bbe153479c86ad09de3bc4314862b05b20b6c1dd8f1f004a04922bdce7507090cae19283170656129a2aac325062e0a7a134c2690cd9154638a82cc8a9f0a7c150804d03191536134867d1d9d13be34586d485670d3c7338e7704d215e2108ceeb06d60842106c20d05660542275c5170299111635c844480e708a4039822c894f39dc6e7833080e701cc3d4449d8bbe197a24cc269066111fe4878eec88fb021420a44699cb60e02233c04b078111860ed834f000239b40fd428985120cc2227c1010299112e3198578888b1ad42bc44338f3e0e0a217c36102ad10ae08e852902a910a61a781010172053220cc5790826068416c44138d4e1abc2bc44058db63b32140c33b0501052e1f0814a8807161c6fe410d87ce04321fec3dd1b71062e346818a87f30db482c43f58a3a39ba01fc57d007d00a62c2802887e7113447943cb80b62be21e4c4510851054e2948152877b0cf474343b3873a11fa0ecc6df0bc905be0b781d8875b0e6c20c43a7868207e20c1c52f030505ae1b4816a81c70d140714327807a3f9a184c067204d0b5627f905c859b00ec7ea42bf809e3b9a15ec1b91e210a3603287e480bf0a3402f40478b2e011a158c0511b150a6e28c907e849b01ec411424ba0b63b2c1c4420989ee11742a041f98a0a423a0d4c505070639d484741999d5a39a40fd418b84ce040433f418386de1bea0bfc3450a0e1cfc72e81432082394a0bec4ff01e60d140a1416b8a4e40da0acc53306f21c1209fc52f1cb220cc0aa82b10df5044628e84fb0a7d03be76a815481db14a408b815481d714fc76586fa812f08a411680972079038e283814481b30dec3178702818b1aa47c240ad885610cc27840a98b2243ea053c2bf06120af2035c37b01a9017e071901280ab016439a4047809e127201fc5a10ba100a613e8180800710b4305400180aa000403783ff008d000602a8029008e435401f800100520284195832100da01a4113800300be31c46718beb1e220804324876301d61dec0be82490b2639a40f1818d014d017e0348bfb0052000486a8003064201b41958069044e01ac02980eb073202841ee83e1199631d46198593104e39a40b68f1109322f143b08fc9182d000e0348c9519322f941f0843d14a5000686a800319ce00045ca8c9d00520284195832119fa011c036806900be242c11383f50759011e7c880048053000c050813d027e0f6401480550812103c01f8047193a339c67e805f015231e40b980271d1a2fcc21e88768153017c76290d280bf01b40348c791d8a2fca01fc00b007e0012023c32b0642017c0c5800500da01a411380a1027604fc1d98005161201a44f289d10c92011a02fc0a106560c8402f800516123c8403680690aa2089c4e8405f87b20284195813b09ce0c84275813f017602f40f1841d0bee036402f806d00d201ac05682270f6a12dc0548581018a331c6658c6d1d8a2fa202fc13b027e02f420e80bb03c604f47c6805f004e03bc2bf80c501da381a077cccb01db1924447405f9d1a017a062c03d018903666238c91007a05fa02fc17301de21cc47987c30222338c6808067101500a60008ba1081e00a4050800500d2017c3ac404781b23262014c03f0051000e000800308262e82001c58900060a6c00185892066000c2c4800101420cac190822901da011c02a806908c102b605080ad09de139c26f84eb18fa334c6808ceb1e1a3ac2056d0ab06560c84114815880ab00045d04047814200042c4800301da00147348055007e02b40234055800a39a40018589000202844748ab70c1610c402a40ed9702325463283a701da001401f8f8d0bc103b664a8067194201a40358be50b5630a422383cb0ec9000e00080a10656139c190832709d6195c3268707000616e42da822901da00145d0806900d612dc170816b2156129c614416b95a62b344ae8ac481db000c2dc864d0cae00040508e6900aa002c01440038002000c0028029007e2e8202ac0ed00aa325464c8ca118ca32445f2806707b6202a02ac0051f22011a001c00b0052000a023cb8d17222e645c48b7d07b61192014c13b027e02ec30180bc8007193419084ef0cae000419584df174201a4036822700062c2421b90ab141628340ac8a0f089e3402001c0190016006c19384eb1eae3b7c2f786c70cd90006050813d027e00040148003008e01540b9816b0306195c05b839f004e01cc3ac41838006000402a85b907b20b320b5c3d90b12179c3268209156e00143058e69086202da02ac00100060f642c4816b0052000c0238199195601541018182833331c41ef83e318da43bc63a41838052000c023805506560c8411490d502b3035450788f30f86046e2238ce280ab33ac1ef83e319a643bc680404780520004050832b06420e843ab8047000a01d411381a900aa1d62088cc7517c610fc63e405580020c6419086d3072a04ec2334047808e01d47964047874200a43ab800106560c8411381a900060f640008feb074200a43ab8cab21560c8419582270006)) (q (ReplayFast.packedGroup 6 0x1c640e681d119710ff637c83fc836b06d454c4beb866e05125a1c4f709ea2d0a592c4f709ea2c921fecc971706327c1fe8c928f570ce43d547c58b2a184a350c7c50d410ff602d83fc94c713dc27a8a6297a72f4c4ec4be98b16163c14f4be78b1a0efa395ce5b101503ae29080ea836b1cac0da81b9039e353a0dac72b1aa606d46af47ef8fde1f9a5f2c26706f20b5a5f1c55b21c12f861b0838497bb281c2158a1297b713e427b8a6a8ed72764522823b14151c5e39f83a68773164c1dc44678b26119a147c06f1bdd03fe07f815483e3148c0f8815485130a3c144470d8dc6099c38b470b8e1a1c2c5ed81b303961daa5edcd47037e379a5e9c45b13b52f1e2cf85ce95332a647068e0f03a6353254cca991ab206f46ab4a99837e06ec71149f1953227c255cce591dd927c650489f1178e2ae25e7c54101fe055a5e5c1b906112f1e11a89d6860b148c1b08304978b0bdc17689d495332a644f5823f13a12a6611b823b139d27c611a89f082a30dac0a8467b8cf62a625e0c3a71cea202a3b4c0a50ed20e9a5dfd061053511e623c84b6977705ec1208df49547144434786f2840f09940788aa3040e06c43f04aa384ca0cf407886a7154609fa103c36f022a081a3c3c5050779081e47186a682a339643c3878b02a2081c15c4b71953a1e82160c3310582089a5b0cb6116e11ad61b386b481a32da4068857885a30074135900481cb0b440724bb7801a002c06940d1877600840684bb38e2209ba072c0e50cd209ba553c367154d13ae1aa84ea95a70454569430b86ee0c2a3c9c2f51bf509ce19d81e704f209cc3c94bb19cb203b23f0c3690a5e04543f08154975f1ac40924ba9869a2c7e1b88b1e974b0d345874b99841638425cac3390ddd199e2e08666971b03d473846b58e9a1e2435a4b8583ae0cec38946b584ca0ba435a4b81801a31425bece5d1d4109d63b6871304ea07aa5b8c66508951d261ab874896db0d5c1984b6b8b2a182a5b4c01f003203425b3c5f50c0e111215dc2e9057519ae335848704dd084e128837304252d96074827e92070dbc4814b618ae6009413745f79cb220cc2fb42838ce613fc07a8282964f0cfc7504433868a10ca554c2f30eca0ef2219c837107a2aa42194b1f85fa0e52587c51121d105ae08c816a961309ac16d4ac395861e5a57cc117026d2bd672c8833120a41c4063861704612bce1a686f28193145437985f30c0a0322110c5b70af107e6132822103f12b4e1b387871cb20ae40a88193018e089a554c345155120e60f2878a82d70da434e883902d51e4e3c988310dd52b3e1b08380959b09b433d8482842b08547e04ac39cb22412185ce591066195c19285f68427076c55b88370e9617da107c2130616083a560c4771c0d1a26344867b08952afe19e850101ee050a55ec50701ee419a55bc3450a0e397437745f786de17da215c36708552ad60288dc895531cfc72e8e6504f6394a553c11d0a520aec82981548dbf095436f4aa38f061d3254fc17b1bf52a76417872107792a66344857889c7138c21b49b786c64122225c631089525ee2c0818092eb04546ec496b801604124aece570d4d005600a800b017d25660108013017504fe1b4813f0e79242e297836f02a9241e1b7813e920b0dbc55f49038706396c35348f3843a3ce204dc1dd0162026a115c617018e08aa0c3c5910c1903f607e8187054523a60ba81730451238e82982b891bf0a742cc818c91831654306467d84ce1a2c33e841890d71b9c78b48478aca183241ac8330d4a1b6c1b38e5910662afc15a80c70f160754116482986e60d1c1ca42b586d214bc0c182b502a912663728498904f08b411385bf0f51208e1a990628b0b145c1a8858490333e647c9814c90170cd41c248098e9a1cec09b480592ea25e401347f9904a1bba32bc52f06de396441986568fe30de48354599853a1664150477d83ae1df23f7ce5902a51f9614f833102f207540f5454f853e16542a747e18e9a1cec09a47bd8b2a3a223d5c36307091e9635682da8efb187c108477586ea0e523b8c1c91c1d1dae6a78d430392354a3b4c7430ede07b23b2ce7507051d8e23d80ef8a5203ba036c50100d91d663ac8df1209a35623acc759037e072c6f2406d81e6050a034c06900da089a3aec7a9044d1d6e6ad8e11036237d23accd45036635323abc0f31ce1012e1e0900d009607ea39ac37304a20e52396c5690ade18d2020cf990082005c082472b839a07440db8e148d4b185c8384485868a3992134c4850d4a19f4134472986de14bc79f90708e4f1044046472587ba35aa362c36f0d891c7e72c86a681c70d1428380e28e331be45c381cf172d1be65c18c8f03a6327a155c2ab0df119fe33f8d548853144c2144715998a34640e98ba28e1f14a41b7816b023a3cfa386ce330e171c240de81bb1ae90a2e14583308df30d9415782070df11c2670b8d55038e37aa37fc2670d5a0b6236fc37307291b160ed82271d06031c30b86c5157d1b761be81648d8b395c83846b98f0e1ce2336c37b0cd91ad608a82ba889f144c22746a78a5e3bb233fcd4b036635d20c2c267030a088c372867e86bb0d7417683828d031a1c14d467f84ce088c1bb86e7083119b63198631056517863568f3b0de507be0f783350eda1782331c52b2071195e0c1902f02a917961b185e48bef) (ReplayFast.packedGroup 6 0x2f2a149c2e1052619146638cac852707a4149855b05c216b434b819d081a327436a85cb0ffe3a5c2398d2919c233ac6104473809a3fb2206c2930ab60b842d6819d0dce1b848088ce1184215fc01d85cb0ffe3a5c1d7841d0c150ff6021840f1fa10b860f48d18852707a437386e502e216542bc83bb0526346436881e907860ff400982e0852705c437286e70af2004c0c783bb03d20f0c68c840d05260b841fe4293833a09c4149847312c2103c5d14473833a1a62206c19d04e2103414984730d3319146638c0b19261534652447391ae06fc17d87a9191510361e181e900fe0ff666386e30df2235c46e86450c360ff2170c40f011507a620681e8837706ec79541e98d321fec0f4865d05c211ca0f4c58f03d20674373832d0dca0c8c0b88813119215e465685b904521c9c6454813902616e464581b71959204e2c7819d0dce1b940b888690af11fee2c781e91a491c9e1018ac88d331c9c5d145db8bb615e21ecc3d907c60f7c66643d997260f6c5c542e1998e190a0cecc69033a0f641708ffd1971190e27684dd032e10da170cc69033a32e43218f6f05c1190e17084dd09d2190c55a8f6c8c870c6c194868d0da60a82170c2e118d206746508b9719d20f8c6738cfe879f32ec5c783dd17150b860ce8c6905c20f3c5c783dd19ce2e2a1e7c19d18d20b841f583e519ce3322170cf0717260f94672419d87b2067414782e0857b08840b8859b180231ec1588c9f036e335a0cecac5033a0f641f683cf057a06fc3218f5918dd190e1e181710b36300463b42bd87420f0c37384ed065e139426e817119c2166c55a8ca71ffa300433382710b7a122463b82bd1a06348424b8d1d0cc219dc409863d0c433d1c1e98c38857b329c2ce859b057a173432086450f5a326a15ec0590ffa18f41e1882d0f5a0af21e7c19d07860f646708ffd092e338a170c19d04420f645cb8b8b156a3ff4170857d0d1a2e72170c171033a2e2c2cd8c0116fe329c2de8b9b09ca0e8426e86e709da0cbc3338b9f04422e5c170882d17250b861ec8ffd0912329c2ce8ab504e2190c24b8b9d0cc219dc40a87ff0b9a06e43d68b82833b0e84373832d09da1b9419784e506461374371832902e20e5c562857f07d6165460086670af216742de8cf300a601e403a806f079e2de4170823116e62dfc5cf8b9b056e082c0b68b1516262c640ce86210d321fea679cac507d60f646f78ba28b832e6c5bf832d064608a45c181b90b812b1668c822182e2163c11045c184062b12257c6e50dc617042574c018dce1b941d08c008ba70e8467d40038dce1b842e9864119de326c76380031a05326e37386e10006326a677c6490c86328a658c04d2001321e02b8082980f13941cf81710b36137437384ed065e199c64383ed0da20fc46588c83180e00fc01688031ea204b40418c2700a612c47524ceb87ba0b32655c6e70dc21904324800317251f7e2bf83eb1efd173e3ef83ed0b9e192465547df993633942de8d030c8a173215ecc9b057a1f7c6818ce5202e2fc2673c05121dd338e2be8d07105a33c266dc5cf1f72319266bcca70b7a34440f18059193e0f54416864719fd334e388902284431b9c37283a10441331e32d8cc6999f15fc6704ccb805600b45d64c7798ee31bc4168c72998f1b9c37081f3118112be25786be99770f941f58cc8997333ec65bcce107be2e8a65ac489099932c62cd82be995f12c4815477784921ddc3bd863d10020c242e6857d190532ae3218c970b7a328a653c6e70dca05c41cf859b0af10fbe2e98ec70c920fbc6814aa587421b9c37281710b2a15e42ce85bd154a3b1c66a4ca199d233441ef8b96993b15fc2be8cd8993308fc4ec4c9585fe1b7a1c0c45d080105461b0833304ca0e040a88796992318742024c8d86c2148c772477d819a1df2642c343080119b6371866c9903148c27c8bce98fb0d4c285906298f30dd43824c75822a3bb4174880898e3191c1ea47098e1206ec0d78d4a98db06bc7084c6987b20232632c059036e020a208c4111b1915ee2d88f248a8b15ec2a24c5f835e354262dca5b08b629a25fac34717ea0e5262cc45f14a125ae00b896a98af04541b381f098ab14340a64c51890a3ddc0aa4bef877a3ddc0764ac384ca05aa4e0cac3070d26fe121880a93770ce41218e6110151a165f789bf0bfe13ec62889bb06c227045f789c90d0a0d5c4d9824318aa202a342cbef09e61bcc27d84f513861a145f74c558f3a1e542a14c5189f613d44e18ba517dd313e1bd87028b6f16dc1e84c4b9d96150a4e0c4fb17de26fc2ff89c908b22702623c0cd207530de28e853e905713040af46ff85aa19cc415466385f61bfa277c2fb09dd062e1b6866280730d440c54029807200a2474c33d20f9025e4748096880313e42004765866e1d925fcc52117f214fa604c4b1181130b61a186ec98530d040a24c1b82e63efa3b2c765028930667768a42982f39f48344c1386c203b2608c0771e6930367c3829c981301e41eb40ff81fe1502600c5c50af1119e1b78404886b10d42334bf9a09e1f9a5fac31d06260a7a5f9c0591041007600e800f017d0ed620a839f076a15e2144c7590512327c5c181bf18cd1c661b184048df31c6437c4bef89f213ec4e5444f86a2113a4dfc4fb09ee26fa09cc081027106a61a081a8953321c422d88688e33))))) (q (q (q (ReplayFast.packedGroup 6 0x2fda037cbc9176a2f545f98bbc80c3328c0db8c7e80ab01fc196832f06461be40e882888077349421d8cfa806f06fc2d2864919b500c6018805504420e8401d8037089a190c0ce86e502e2065c2ca81f3011e01842f88c010b7a01bc2128bc9179a2ee45da857f034d01be0b880550b2a300401b844d0c8607cc110803b033a33440558c9318de0164408403180aa00dc2268643065a0c8c0b88031015616540f986171802324c037822918de080c565403180aa08841d0803b006e1134321819d0dca05c401881cf0b2a07cc04780610be2300464f859d0b7a31ec68881d3840606aa0e7c03b0062015401b844d0c8606742bf8efb1d2e1ffc0e7808f03a619045e341cf806e113432181f300df01bc02a8221007605c464f81bf0b2a3004633406f80aa08841d0803b006e113432186e502e207440db8c7b011e01842e285f0807700ec037822119f501be0378054821b10fc5f6406f806e11343218171039e01bc5c581970b2a07cc04781d316de30045c186410b3e04345bf41d3874200dc22686430dce1b940b881970b2a07cc0478c010af219042ce85bd179a328c63f810d83720432055c3a10dce1b940b880ab19a9073e1d08037089a190c0ce86e7065a1b94191817119a22e5c0cb859503e62f246008579193e109463d85bd1a2208a410183ff163501be0378d7e806f00dc686406583fa080c4658b7e80ab00ec67d4037807633ec0ce86e70dca05c41d0822100aa33440cb8595198e2f246008579193e00dc63d859d0b7a344410181ab00ca2e5a0d5c1b700b23da4632405587421b9c372817100aa02ae2de85950af10156663817100aa02ac2ca8c00815702ac63381bf00ca1912055c1b903a22dfc032c3fb051d01560ce8055154a32b202accad0ffa18f41d086e709da0cbc27284dd02e201542ca8c010cce31fc3108d2080ab1ff431e805507ee3d6202ac32d064608a40ce8c8b0406015456483fb1745018637386e10f8900ee01d829280871b9c2d986e30c6900ee0328643008600ec2c786e70dc21934305403b99c20a440328643011e010c67080650c860674055819703e62f2401d8ba703d206ac0308c6703a210345bf406183d206fc0dc840d170500ee2bf83c3087a01845a387af082a3a5c48683ab007612246108bd902920102055cce10c82067468c85a30afe2aca021cd2500ca190c021808f8dce1b845b5404380ca190c67083c3081e10ec0f4819d0dce1b9426e86e109d205c432081970b2a184c0f981e30156010c2f8895f12d210542128bb9039e2ef4239808f093e074c5e8848f1305010e670843b032e019432181f30dce1b842ca861303c602ac0f4819d0ad20b842128bb9039e07440dc8bbd16de2ed4239808f0086170c0e98bd1031e2f54138854c85c3338421d819700ca190c37386e10b2a184c0f180ab0afe07a41e1819d168e105417083af1d2e12aa055c0ab17910b860f98595032e00ec01b8bad05c22ee423981cf177912ae21d85a9033a1ebc1e380531afd103e2c7843b0dce1b84305858f033a1b9c37281710c820a445a88b4712d217642bc41f38dce1b842ca81f30c251036021880680c3018421e8f4c83d307a467043fd8bbe235c2ed42e18dce1b943708171032e16541708bc8879713242638ae485c315e42ec860a859b065c5e841e983d20a4e0328d0c83d307a4148c425032e2f620f4c0650c86276a0e9c425032e2eb2032c2e103a60a4c032819d0522103c0f48ba3198a15f42d18fd70ffe1ff474b8f03059907a6148840f052607a438a42cd99c21b5c1e5429185c20a4c0f48cc5059a06f41488714859b152c032819d0dc21b8c5748aeb15ca13e41b780ea83a70b84667829300ca067436b81d30ffe1ff474b863d1e060ff465f8cd90b5a0f2c5ce840d18761f8c16643cb8b4600c47bf813121fe0f2c1d7847b0a4a105c27e84aa87fb01943618d2c83a7168c0ce8d2903a61742148c3fd1915074e149806503a61b0c66041d383a606f414883fd0d862e7a2d6c1d3037a2e74166c3fd19050a4e03286cb1a590a466d18b7e851b2ba4571867315a901961468065052619042d681e9033a1b442078ce105222e5c5ce857f0b961ffc74b8ceb059a2dd2148c06505220b362ca847285230a4c0328ce103d23464018805b0da216b40ce857f0e661ffc4018e971ea2020c0ce81d105220b346638ca4852307446638c0a851b01941498ce10da219042d681e9033a0a3420682e10afe0a442448cb10e4e2e7439987fd1e061a62399c641033a172a34cc5ad0d311c9e244857f0c8216b424785cb0ffa3c0c5ba8699a1fe12847fa42918da2067426e84e90b2a11cc24f8a54851b3464272819d0d2e13a41e184b70b5a15fc2e587ff0ffa3a5c781828d0522152c65a87de852302345bc406585c2338414980650afe19042d6819d198a0a440e985cb0ffa3c0c146869917450196662819d0b5a190478787fd1e060a342bf82910d32200c7a880651f4a310c5fe8ba321fe12846694699881a1a62032c19d1a4a310c645840d03562e8c032803101051a661fe8c268523019c148406580b601940308b73081a2f7a322ccc717051036021840f1dfd0a4e14981e91a323494670857f033a1b9c37086e3032e1654663860b11822f64656841d03c600dc1d787a30f4e18f439990d917fa06ac06b8c8b03fa) (q (ReplayFast.packedGroup 6 0x74a1e5c45110ed0f1e27d84f711590f0e24d814c859b0a6c1ac8519059a0534012801309360ec63408108875f197423b43ab957e412c24a432f9826045c404431985e60e0a108c1d7019a0842170c62f04590b3600980210bfe180405f42cb86b20532163c2f91f290a561a38294857b145441142b184ce0de43d242a18dc204ec28c8e72852b099c17c82a085230dc416b41ff9156256c05288ea80630094009839f006239cc09d831919ba1bcc0ff81050522307a0ffc13b03fe2c8a149c13b004a006c0928c3f0526019c08b89a08527045c45b41ff839a13140ff4291891e022e4c98067116500c61cf8ce100060c6c1948025002600c4244848f05223084084829f0006318c1d08cfb073e33842b4801b05f61b4c68c87a90526100a018c39f19c2160c0018c63074233ec00d8013074a0a5424f84c905620af401889211d2e09e43ff8cc50da6346416481cb01162e8a15ec3a119f60e7c00d8013010e32da158c00318c60c6c1948271053e1b4c7d08d191746072c20142958006318c18d83290ad2006c1488927053e0bec3698d1911a21ea4149c1b319150a460018c63004a004c138827d02123082147c3a3074a349c69484f0851321dc7758854849f0de4331424988a621c2123c13b0a1a01ba110c98120d223f20ffc96300ce22aa0f9c3731e0907a63af824683b3006c01080d283a70d1c3ba41d18a460d9c07f41cf80da0d0430188f880cf019c74c81cd839a0e841d183a5033a151c2a483db19ee33ec27841cd873e151c2a48ce119ba39ca0d5c3eb0e4902ae0558484834f305c1d341a58036004c043414b868e3252033c14b1116019c0cec54b0a8e15246858d0d1ce505b61a3826705f205fa0a5c067034e150a04fc7bb084d019e43480670a0e0d1404f84c3099613244cd899108f601b407987410f9a124a04fc507156e1fa4261816c80cf21a40a5844d013e06740338507034a069e55b87e8834b14fc0b6851f0976260a0cec44d098a06744b84067932225e42878066813f21a4283809f0fd2132c261888b02db05b429f419d8a12019a0b6c51f0a3a261a0a5c42501c502ae73e9042813f1cfc72e8485091e394a047c66f01d21542037c6e30a6639ca033c3a3073e10dc04e80e280cb0b1c78940618ab61594307405981ea03c4550405595b203cc54d4047886a011c0a64051868613e437740358816163432a4031807a0ec2016c50b15e5000e0018d0d19ce00c2015c08d1745000e018800308120232001c0310b36000c0158473006a014401687ad057900b60188ca70b3a06746748c150f5a16cc2dc802d192e33b40e98c7280a300d4018859b005611cc55a829500061134653859d0562078c1cf819d0dce1b940288cf1182a1eb42be802d192e074432480370b9e31cc4008f1f0ef633b412490b1025a07f45f68c3105960692028c0310f5a05c4018859b1802172401a802b156a01546038031194e16f46778ab5006a05c42cd8c010b920154272839f09ba1b9c276832f0cce067402c808f158d00d601880030562078c653859b033a05c45c787ad044230042de8b83172e2dfc6778b9b037201946f9402b800600c4653859b073e1b9c276832f09ca0c8c26e832902e200d40158b8f170e088460086670b7a2e5c5bf82d9173e0abc2e0402b800600c4653802b0b8a33ea015c035000600c415881e3194e00ac15e8ce9192e32cc63985b3039a01646388cec805700d40018031194e16740ce85c90df2065c0288bc3192e32cc639802b0c9206ac02c8821040633d42dd8cec80a317240188ca70b3a0ac40f1859b00a20e7c0ce86e709da0cbc272832309ba0ca40b886670b7a0b64677806f00c2323c65e81d318d501860308c6707de20043bd8bc5049d018602c882119520f5469040358f5a00c2001c0310f5a2e8c02d8031194e00d4373839f0dca166c78f85b9033a019c37c80ab00c2065c5e68003005642d2030c0ab00620674030809f2022125c21a8cca815734440cb84211791019e5d186e700620e7c372859b006a3c7c65385b9156a0a546568d1903a23494030c05b0842052c2be82cc806b00c4653859b00ce00d45c18cab0c8e2e5c2d98b9a806b019c3208031033a32b432486470156344463f8061032e05b4015803508b2101c1e58ffc815700c4653859d033a1b8c2d98c7b032e2f240158f4f0355019e0188ca7033a019c0558c9f18ce16cc651843b1e4e1ec43db81cf08c502ae0ce8031194e019c055859d05621b8c0d385b30b7631ec0cb806f035607f406b86031d5a132480641a780b600c4653859d033a069c63d8c7f08760f1c3d887b7155e073e20e84071d59069e018859b0562067437386e502e206dc2328d1107fa3ab43018ae681570cb41918b8316fe2e5c2d98229173610ec1018b1d0bb22caa033c19d00ce02ac5c18b7f173606e423240ab8b9200c455a819d00b6015405588d5010600ac0cb816d977211945e640ab98fe065c2108bb480cf17240188ca7156a06742dd806700b601540cb806f158d023e2e4819700df00c42cd819d0056332c239806e80cf00c465385bb0c2e0e642ce8ab504e20ac40f1859b033a1b5c5c18b7f173e05b40dc806710422e1c14a8473173a2dd4330803f0afa1ddc3ff87fd03fe20543fb8f030cea19dc2bd8f2709fe1234252843903b2136203fc43d0876) (ReplayFast.packedGroup 6 0x3974428889509f230b20c6c0130ac2063423583b5089a0e84428884b113621a443b8859112a0dbc040817b09f2101485c84471a91043633f81b10396387a045cde9011607040e281ad1c29022e12481af0ee102261ba870280ff043403f80b711160e8c1cf8089086e3bcc11084f30a2e1454291808b0a7e1fa439f8e5d03b2073c45c4089848e02dc445807f0bfe004c01080bb00620f5428d8088848f004c01080bb021a15bc2b0860d0742006c1cf829b1f261b3420a410d90d2091c086807f016e222c2b78561092e10ec28b834b21da103a123c07f021a088400d8f9084430e8c1cf8325086d07fe1a0806c83b31bbc8218343114104360868869016e222c1da807f0bfe004c1d1839f004202ec21b850f11362254422887710fa148482184551d263b62086c07f017f00c41ea851b0bfe02dc445808990a2091c44a407f816e222c0868a99016e222c03f856f0ac2183c5948613059a0f1c009818d0d9a2ea45d286d317ea148c2bb407f821a15bc2b080250036004c01086130c1e01fc12a82cd160e02fc0448c1b1c0e103c46481ff044104362b785610c1e0e8400d8013073e11f40ec8013021a15bc2b0818d1c0e2ca400980210186365c84a8e2883b315bc2b082cd0c25043605b83cb111501fe033865e806307642e98bfd09ca01fc22684dd0dc21b8c05b888b021a262c4c488ed0a4213e429d87e91cba30b43378030821b019c2238d2480ff1b8437180b71116019c1d0807f1a0633940ec8bf1088e262c4c488ed0a42321203fc01b00420a4c069806700fe0432149c6e10dc602dc445898b131223b4147c521048f13e41a181a58e361bba08dc56f0ac2184a05bc5490a8e02da05ec3e107da358a05bc54b016e1b8400d8e7301423a3405e88cc816f152c033815b003600842a380d3016e39cc1fd810d00fe340c2238bf0821b019c1d08ced021a339205bc0b7097e0a4a05ec06707420fcc3e1811b1a0102de0d2886907420e7c05b8b9121ae2e22037c0cd10a9019e037888b017a056c033824700de222c05e850d02760f3c73983a1073e338467d8d0d07b6132c4a44067848e01bc44580bd0a1a04ec1e78e7300ce11bc1508948848f0a3c037888b017a091c0e684cb12cd0a3e14783cf00de222c05e850d0c2e00c433783d9104a20cc83843d986721baa1e7c06f0a8e222a147c0bd00de222c147806f1116130426585471342258c037888b017a143409d83a1004a006c009839f1ce60a840928087022e0f62150c0670742006c009839f0ca6021c1e7428f8a8e0a82018c031051d02f6037888b017a1424033846d0c060e7c1d18959086d02f621f815d00de222c033856f0ac2004c01085490a8e02f4309825700360014739831b065a000c0fd443f80de222c2a3854900ce006c00980210dc2180473980c30ca20012160cde71bda06dc6a342499c1a06cc71142219b2206cc6ca406f8c2e01bc2a88573044221c42a68862844310fc033825506e609242b98d0d0a722c8c2a8852100de0ed430b801b0042119c06982cd06960fdc36f854105823be411045778a7a1f9c3f48e590e7e15ec4748577116515ee776891a8aef23a407a8c75115115ce03783ca8ad335e42128db288d311a4609455180ce0ed444d42c7868e0b1a0dccdf51c1606e46f5454d89ee1c6221fc067076a15bc2b4863e8493193c033406f80ce180c2ff83b51136225435288371cba13e4377834310a1019e21f8067089a1cb4124801307460e7c284806f086e2d8c000424980ce223c1248876892b0d844df43258ade158424a860e80cf0c94033856f0ac210fc307854b092d12ae2b785610c1910fe0af83258e5a091c21f888a85830d2c09d856900360c94160875c80cf1cb4371856f0ad2006c010806702760d5425583750c72076c128839501a60b0441344ab8e5a019c123816488c3148c29e4067908a0674396856f0ad218e40338021002602f40b381db06f61b8c2b7856100260d2412881fb0c1612ac230818e80cf182403343d987b230c2278c36f17f113668429082879f0f3c65042218fce1fa44198e5d20e208844d744ab869a0e52252c4590a85126e12881f2892f15bc2b083a3073e256421b84958a2a1832233c3c708cd123e19c8ea0891b304c72d909e89130d1c398443f891210241da80250036218c1ba822f024a221421f885d211210aa21fc3750d5a0bf416d8315087d12261da8465911e116443b446389f60cdc646443f8ade15a43568f3905fa2c7c16e821d0c7110f65be879880cf019c44a443b911e117c434443998b6117462c440f87420e7c2078d7107ba10861f28d64881f0e841cf8e350356390a206c11703e10ed61da840986fa3f72170c37b05c1101e770838288071c5c3f443fd88a215021fdc8af00ce26221fbc4f909ee25f21f7c0f518e90ed61f78863076a225429c83c5859a057a1dac877076a21c420b8375045e221428f85390742006c009808510960fdc2388869078a02046b543f786ea08bc44284c910fa11ec27c86d91ebe14f21dac8770aee15bc2b483a10036004c2b983f708d60ed21fbc375045e22141d080250036004c0438869078a212c0408125022e34ea1f7c5770ade15a41d0801b002615cc22683cb10ee115443483b58bbe02141da43d58276145c73943a5873e0e94287849e87970f2c43841d385f2))) (q (q (ReplayFast.packedGroup 6 0x2dc0fd43058a6631e216dc80902a90b36299850b0e0a01c438342c9988e3baa0fac50101ee0eaa021c1170ec500d601a85b30b1210442f385b30c6a0edc1bd80430b1207d416482cd0d8219e4382824909ce39da166c6f309b6137c3828e77018907d6305860d03ea07dc7808e77018a1c1426d84e2859307d41a682608303159417d82670ace156c0c042bf8e92181c2fa805a80e316ec2f3807082b31ab40ac42b38bce16f402d42a1867209145f0429389ea14fa144c47b0a3a12a207fc52301fd004e0098aa281f3004c07c427d802619ea13dc01316cd032600980c884f3004c33e42498026112a123c0130d110886009866c83db004c15941d98026129a0e5c0130655061600981848377004c22240978026025a062c013018902a600980a8834b004c2f8418180261062094c013082503ee009908a81c3004c34840df802603ea041c01320a101ee0098f1e80f3004c347407780261f1a038c0131da1016e0098578804f004c01340578a6a1aac380405389f214840d2403f89fe1bfa01ec2ed120500de0018037189a317413d8c02806f307413c827d181d00be0d681c316fd00ae0018c67189206c45c1402980ae00a467d808d17460f940018c630056160416483e500b6000c631802f216900ae0018c63039600aa014c00318c600a403c8d19036601c2014c05300521b4c68c4029806e00f40148d0d07da372c5d1402980a600dc01f8c2100523aa43ff80771a5a10b42d0800318c6160437386e10b9a19047ed403f80f600da01ec03700ee34b4029803d188600fc0148c2100f7164c15f403f8eaa3aa431e87ff1e8e00fc6458d2902e6165c60040298006318c01486d11a5100f601b80771a5a014c0018c631812156c36882bf1a52308401f8eaf005100de03b8d2d00a6338403d808d174600dc3698d19007a0f4c621403d8106000c631803d190d020e2d0800318c6161c7a888030ba100de01b805780f2346201bc08d1746343406f8cad00f6000c6318ce10b0e00f403b8d2d0b4200dc3248f0f1916200c1268f510962020c02b8c4281bf343403d8ce100ee34b437386d70dc21b8c0708bd915d22bac0948ae10846107c0fb8be30c2615743bc8abb181216443288d1920d2310c6948d25105e198401f86f70f1e1ff406f848b09460eca094c07b01c22f640018c6319c2161c01e80771a5a1b9c370841d064e07dc3bc8e971a321ffc2d08e6b007e19040c38d2881c3343467084ed09ba0274212843714a101ee67080791a320fac01540798da6014a03bc6cb00a501c67ac8c8a80a733140468ba300ee3464029807119f612d412340718006318c2c081c7005e0f9416487ff1d5201ea029c00318c601dc68c858100e2014c662808d1746071c69685a100f23d6467d83e5059204c409987fd1886308478180e1025243fa03cc0771a5a1b5468c8cc50006318c0468ba3038e322c0dd81d90ec20fac7548ce11dee1fd4610407780ee1b1c696407780e2014c662800318c602345d181c7005e1b346948fe50eaa18f40dd8ebf191501c6038807719f617140468ba3198a04c46048c4280ef004c03881730dce1b9403c8d190b7201dc2bc4079998a02345d18079048d01ee0f6818080f3168c0018c630b0202345d183e500a633140e382c902661ff46108f0301c243fc250812480e30aa4662800318c602345d181c7005e0c8c1948c8b05b20b5c25a822080a733140018c63011a2e8c0e3802f06460ca402982a900e201ec64582d700f2088667d8f730ec23aa47f28d290d8207b44bd8d1880f7014c662800318c602345d181c7005e1b9c37286e300f6068c0cf8cfb077601dc68c83e50b462bac56480671e1101de662800318c602345d181c706360ca42c5858d17d234a465b827915a901c6191832905b201dc16d4053998a02345d1805300ee091a029c0531a5a01c42578cfa80e3322c2d880531a5a33140018c63011a2e8c0e3802f0dca1b8c3618d291fca1d5431e83091bfe310c03884b317fa1afc10585bb1a49014e6458053198a000c631808d1746071c01785af0ec23aa47f28d29049201e467d822103b10926662808d1746091e0988c4284433d9c65b41ed8006318c13c86c31a51076619183290d2e0b6456d41cf85e612320e6c6e101420cc20cec001044501660bd81ec80ab016402a40b78026165487d400f801e3d22033c18b1cae3baa01dc2670cad004e03383a1016e222c009813b0a1a07340ce81cf12be151c01d8e72839f02dc265888a8027004c0ae40b78a72004c0b2406f8d2e0fd2018c333063100861828611040a2fe200dc5330e01004e018888f002602dc445806700360084232887701a63b6c42a806f0c3e0dac6d584751902182444a418d86de4224076402586e2009208dc2f91d7102fe1b68c9080ff369c5cc8e2c806300c403f80b71116004c3018523017e1f9c72c801300ce006c01080d31db60a2205fc3cb0a8101fe00980b71116180c1fb4031816e0f12009c0b70026057a012c2f91fbd004e05f80b7059a063403f8431017e004c0188025069614641d8814c817f046c05f84aa831b11d403f4031831a04ec01885131ce602dc445807f08ea0ed423884bb0a6d07061b780ec831b0634289834b00fe0a6c21883c2831b12ac03f80b711160b34009801b08d6021c226818d02020e9433785430fd2) (ReplayFast.packedGroup 6 0x7cc07186010c6e214c5b4823300fe36bc1008e2081c70d24071837f046600040f9815b110e224442b889700a70cfc029437f84660d240ba817103f6038c05c817702e2007c17f8c0c83e705d40bb86e306ea0cc2071c891046605d40b8834903f602740718840838b05a40e2885e83cb1b845b641c590a608ec4244169909a05cc0ba801902e208cc0b4834903e63cb40fd416990be21340ba817104660df40e282e306fe0e2c7da835503f602e444881e5104a15c42b1860b02d20b8c17b82ed11b60c2c46241c5846615c42b1837d07163ed41aa817502e207ec05c860b02d2071419c889087170aec0b2420586f60cc20e2c173213e07143cc897f1356397424741e580220064011817702e2007c3758b950cde13e4281829f005e20120e2c1e5213d06ce482820520e106b62828764820705cc08181ad1c2206cc71541ad835a071470f431b847a18ec839416982e605d40b442cb866e1512160c173003205c47c9875a857731f4017429182e605d415d428189f20c9213bc45908c508d60b98349071a322c6448e7682d30dec0b4422b82ee05c41a7829c82231cfc3f48110845305dc0b88fac83eb11ec0fa408f82ee05c414f808f0539080e299907683cb1e5c72c883303c907e62918eec83cb241411590708373225c429806710e505a63178228828f148c099c4f90a7d042e28c82ca806f09dc48c82f31269001601b82ff000a0c4c0bb8171053e1b3401b82ff02e605c40458848818705cc0b88df518da3892043c17b1be900de01b800506ea225a01bc037000a0dcc04380c3109a21240b98171046a06546f2817b10ad030e002837110b5021e470837106e6240447f86db0032008c0918115010e1d2c485408786e20dcc48082e904ca0cec1ad87810e260a041c58dd6806f00141b9837106ea0d6c01b808711ee26ac496894102662452043c087000a0dcc1b8837506b61b6429180c3126223ec4a28917067e075c13287130e963bb2061c00506e6030c47f837106e6240400c802302460454174838b1bb5030e043852309f200141b8835b02d2006401180c30df641c433085a70c46215c3388123021620fc2ac840d0d41042e0b9810b1c220adc6ec410b82e6080c08a8dd480ff185c03f820504063692061c00506e2257442d4087805e00141b9837106ea0d6c47a89a5127e244c099892a806f19bc14d8011003e001418986f30a2a030c2798023174a042c1b9837106ea0d6c04380371262251448b897f1176265419d826503ae051c05280f70e7a2eac3c540378046004408581b91232248c45280a5006e30a20dcc33b0db606e44588911127625b40eb81f883730cec36d81710372240449c88a703ae051c05280f70e7a40d46bd41b986761b6c0b882650266228c4848abf01ee029439e8d7b107235f2099c2650db62e143a586a6810f00141b8837511f6239447388ef113e2afc01bc71f0e7900ae0878290800b001401b802b117d00de0028037005e021c17e802b0dae1b8437181711186236446d88d3118a0cfc27c826506d2318c65681e50f161fe2043c00506360e5201bc00506361cc2015c17302e200ac64581ad18c500ae0b98037005500160ba8177010e0d340028330810f00040438e76820705cc0b881b8810f0d2c1a388411122215c2838a9d208500de0088019010900160088019003e04ec05d8004805f021c2b1801102ea008c2ba8177078e056c08184c70d2a00bc1c98391071a04cc19886e3006e24c4492892d114a0dbc29783c318a2043c08a8291123100be42b84c7004600441e3815b0206021c00c82c105c60e2c1c782fd010a2104078802f11b2233c1e288c4805f05cc0ba817702e21f04198802b005e300a160c0230022040c00c808507a622c444e83c305810f4e0088019010a03c442482c182e605c417a82c11b7e06b46de43cf8a0e2fba1e5c46f09390a460b9817705210f1e2608857078e217a05bc69d016d0f1e0438891067e073c440428384ca0a0a1e2c26515790b7e1b082df05a90f0e07980f51149021e2a584cb0022006404383c30ad613041eb84c70ac60efc011810902e605c41e3891f078a03cc452829b0da21b3438588c2878f152c26580110032021c2b584c107ae131c2b183bf01ea219c1e2c3c5078e371c1f48dc2878f0f7c1f18dc4878b34cc69883db1a690f0e2638878840f0bd410343bb848a39521dac29b005a05721d5ccc51ced0c8619e8aa885bf20c43cf803084ef0ba4176891c826705cc0088019004604ec08281030642048c1d58277114a04546158c2517fe0abc09980f3187a2ddc49282df21aa1b1c2648c2f186630d41f0891e84ef008c00c83210246330c0b98171076a09dc61182ad18890ed660282ad17fd0eae01180190642048c008813b020a040c453891901e22ffc08b882b12790c8619081730032008c0bb83aa820b0044011817702e20a7c14e868d02090ece3cb84cf1ea50ec657a879687570b5c5d782d885770ddc11840b784ca0aea059c1bb1d8102be1bb81db045a04ec1aa833104d609b405b80af0166009a1d2c453207d0e8e1d18a5b08b2294a1d1c45f08aa29d21d0c14d02bd0e7e4878154826304cc0988db68657396c775407180e21c12193c6b70d66016a192c3391cc20e1218cc52109ea1c6c16a430986c600c2113c3310cca1bca05bc1db044e)) (q (ReplayFast.packedGroup 6 0x8440e682351346045c0dd4211839a08d429785291345073613d815b042106ee0df850104f60e5c1ce8399095206943ea86d90f9626b40dd8490837f08d412f8279129e14a40e68957037e1f643a98eed02b224da13cc1cd02b62264108c035112608d4108888284e709441634211860a1a5c29486d9073a0e641cd8117095a1f543c685071085073611a825f073a0e640e6894f0a4e0dbc08b827901d907361b781cd0a5e08420e6c273046a0732139c27b046a09cc0f6898c84e72e941398507112509ce36d8235073a0e6c297836f0f1a1d2c0768882846b09f414085050972097c1cb839d073621ec07984930f921f443a3817d00da224c183827304690a0613e84b9072e0e74437887b0a0203cc24987d10e8e05f40ff88930c12213a13ec84302b609ee12f8860834b0e741cc81a484f33b4c25442778a0a0c8212fc4c104be220a139c52f0f210986411892884bf14a40df8ed31825092634b8aa6848f0dec08241a5834a1f54254423590c200d444c422b86b20412114c79f09290846076874d0e3a06fa105c339213d08063ec8753085507ce079849283db14a40df87d90ea607020e6c15b116907161bc8104837f0e741cc8117095106ee337802c83730d1c79141b394d6114453b41af9cb220cc0d941a587360e743c6418b8be600ba01fc2d5007e20bc26a87950525061628586d10d961bcc189901880e30dd41a6851500e10606121827682ef0c7473c417586c60a020b9c17301e203d45584173955603cc597400180020b4a038c00100e105a6000816882e300040e2412980020802059c0010165048e00082b2821b000415f410580020b32057c001015d040e00081808027000400940f9800203e207dc00104f90386000827a8193000406440df800209e2068c001049103160008246818700040c240bb800206ea047c0010189021600081a4810700040944079800203ea03bc00101c1018e00080de80b700040414037800201e201ac00100ed00be000805a804f0004013401180c63dd2002c625042100060088035000a078c017884900020b0201ac0351092000411f885e806b212400881030da6030a017c01102ea05c47cd800480570cac75a40239dda396c728401fa106136472483eb1ae50066086867f1bd606fc7054011805e00ac01182330032007c0088339112e21cc3d583630a561e5c41986fd0c2e034c148803d10b50046011801104aa217a017c023002205d40b9862f06f608c400c801f01a500ae0e68890802307344488011004605cc0ba802b005e217c44b838d04a22bd4426882500a100be015885f07220f0c424402b8812004601181cd0ae2158c008802b04a21832015c02306f61b8c0e6885f0ae2158c7da80d10c19004644b8887109200bc015885f02e605c46f580110032021417b8d4b1bf606fc3698e0a805f221c0158023006a05cc008801902ee05c4017808f1c2e1c243a28f991e6e08ac01b408f82e6004400c8171010a1b4c086402f804600d40b98011003205c40d781b1011e0ddc05d8085021a1b3c364802f045235dc74d8d41056e216a05dc0191ac23e64115802e811f06c40158023006a023c0088019010a15c42b58563174207b4017408f8046073411981730022006419182d11916023c0d883c6811f05cc0ba88d90762231a01ac26100570e4c1c8802a80470aec1c983910046221c015c15b011d008e01582bb0046041411a80350176245c46d8195128902ee42d82af055a3d0201ac39319860eaa011c0350056073411980bb004604140b98011003205c449a8393072207cc1d988c4804708cc0e6802b020a00d405d885f0032008c1c9839103e608d40918cc3055a30fa05dc8911f6a0d84192850309fe00bc436842910f100d60b280bb02e605c41c9838d072207cc273870710922dec556803518a5041605d825f02e60064011817703720de41e240bb8056095c05d885e81a304ec1aa8e76817702ec371802b039a08cc7da813b06aa39dc1ad889106720e143cb8e59071d02ee44b802b04ae217c0e682331122214c75a87971066062c439408f820a00ba015c1cd0ae215ac2b181730aea034415d8393071a0e441e98891109a214c36c834306d6023c0f983ab1cee225c64582ab0416216c0158728811f1b64426801102e2007c09d8c61198602ec4208bd7011e09cc42b43d397f62ff473b42bb839a08cc448885f10a63ad43cb8e5905750f1e0428ba2878b0b6416b86bb02490eae1c6839107550ec61d887aa878702840f943b3810a2dea1c7c85305773bac43941cd85760e3c424817502ee05941c681cc871f0e3c424801102e2007c1c8835706a60d6442f8261109a02ec42b884105e205ec6c180a50bfe21b21c7c2bb1b010e2e19c803c85a70d3406442cf8bce197a048c2d3059e0cc2004c05d01220022073c26b01cd0dfe1b089bf076626ea088c11111d109e617d827883df08dc0f741cf8666073a0d5c3e703550d9611c877c865b0ba4561431f86921cd208dc37102350ac617d82b083970c7c0e542d18006318a13ac33b04e90aae10582aa841b0d94106413d827a0b42193c17716c109e61bb827883df0d7c0f7418585f606120e5c32d0395080629a83270e09071629a8169869a0dd4038c0711dad038e1ba822e80ff101c29f4001909a15c42b58173046605a40e283490002) (ReplayFast.packedGroup 6 0x24e4129042810f2a2c0a080f7010e29240a18a8906b21b84513813b02c2180454382f301250586297836f144e0ccc1c2879710661bf430b879d0f2a1e643b68167150a05842ff8a6513f6289c8408a7b009e05d432d89e120da05ec02c8e07084a38020bac3cb1c4e0ea452b4167866605842ff8a6509ee059a0a1ca27149205d4542836f06660e143cc8e5d144e0b542638a7a810f03dc0a08a8b010e050a0dfc3730a5e076c12886090bee29943f38208810f1b8451381bf13f6021c4f0906d02f60e4c3c940878dc206fc4fd8a2713c241b404341bf86e60d2c09d81db04a21b1418f8065037d050e07b809f151203dc54584f903e2050c54341f786e6076c12885f70ff107c612a834b0dbe0bf40dfca3b024e25d20ddc25509f20dcc29781db0c0617dc53287e702cf0ff453840f78282289c545836f138a0cf407b8a4902ce2a240dd816182c22a1a0ddc36f0c0227ec5e081a58bfe29920b3c507064903de06d8a85138a05045138a8b02ce2a2428581a501ee27ea0d2c37303b6094430485f714ca1cf43c34167842627ec0b3850706e614bc1b7825501e20ef4628873d022a17dc51d8317163d05be0bd8bbb072637ea07bc34d067a2e943798a7b13c219bc07b8abf02f61d0c3a0876f0f060a1c0f54143849629c20a0ca8b02820694542816f0a5e056c52487ab067200f43cb8a3b06ee099c0a18656834b050454581a50d022a220d6c023147506960d281751491069609f89fb00a2209472e8e5900fe1a9c51d41419516271406d8a85028205be63e8a8882c339545384141828227ec0b08a490296059e54387a1104a20cc82d8a7082c3141c1b7832482a3100c104414385f60bfc51d8023149105061b789e1027e292419b83850f32050454383bb14e105063008ab7151104fe12882ff1051044e282836f035a04fc5f540cf848a2782049c31b1426076c29786db06c2078c4e08023070e28ec3cb822306ee39644198a270662242c37e89b70666098c08986190f16024c067873702dd048e1aa8123151218040e2824705362a1c51d8a13047a049c08a82ed1882376c0a88dd9144e07dc14b8c5482470d8419c81591476045417680ad073d00ae0158a70815b14b4538409f82b62a1203fc74b106e060c4858697021e0092036c257163d00ee1b882f90075001e00381bf09f6148c036807f013e14fc36c830d0fce1fa40f88e590e7e043c0568955022e0ef4776899f125e250c35d802480ff01b40df8229000e13ec4d686d9013d01b60df85230452001c27d806d013e14fc18683070fce1fa40f88e590e7e050c0748123077a3bb40978933128e01fc349829512ad048e091806d000e14440b8814102cd01b609181bf0a4608a400384fb028206ec04f853f060e1fa439f816101c601b44cb4123837e148c00384fb0a7e1fa439f81230a22069447482608247001c0df84fb013e148c186840d000e06fc27d83990246208c1088cf907e2205a11ac6b1004908a60df8521000e13ec1ce839b0db63d8a009c34d002506f6346829481f703ec36a85dd159a00ba0cdc6ad0fe213840cd8f390c5601da0cdc26d1ba1048e4c68929037e001c55f80f70e821f3409140b58a221bcc18a86050be602ec059848301a102c605880b5004d001e00381bf037a1b6c0cd41bd800e06fc44981bd0bfe223443a845903e7312c82d41bd90de1b6c27b809e82470e5c1ce84f50925015e240851309761a4c080844f1cd2127a003c843034a06ec0038057015a048c11a899901c625420cdc4f9013d048e4cf80e312a902b61be81f280af0694421800700ae26b204fc39d0736148c7b14057837608d44d3400791320a6c3378359161e027c0dd8397073a015c0038999131a25cc27a84910c1217fc3e888f104522672003c29b06b22c3c28c88230dc204ec0038535009e10d4056810b090e3ada02bc359161e027c0dd827b04fa015c27a825f133206f44a8405786b22c3c13d829b0cde06ec1cb839d09221f243c2819b00ae038c091861712a2147c13c419b853619bc1ce839706b22c3c13d84910f961fa40dd89990336118213ec09f04fa26742ff897284fb0d64587829b0a32001c071804f0bfe254a13dc96f131a25340dec53500e1066e22c88830247038c4a5409f84f610741ac851903760a6c587866f008e097c04f80071332148c108409f883a097c0dd8397073a0e6c4d389971352124422e809f0f9d001e33c85910aae0e5c003855307321aac117805706f6048c05483b71c72386471b869f039a20747178767055e06f40cd427b883a06ec1cb839d0736420414d807904be19bc14084910f9e1eec213827d133209ec4d34281931a09ec4cb427d88b611444c2827b0986259213dc62b00ad09e61cc839b08b2112211ac5230469059e0dd816684bf06ec12f898f09fa25da12fc4f509ee25ba11ac39b073a1b6427c878d0fd204ca0d2c117034901fe1ce839b0a7e01fc3f383070f2108461cb839d0736337c7b141f38376059203fc39d073601fc1868f62834b06fc1cc839d0a3a12a438e87eb0fb21d4c0aa830d034a13dc27c886f112617fc44684a510e907b6337829a809f10d4085804f0b260f020e6c6d10de506fe0dd8888814f065405341bb846a09ec0ad81cd037622d40f688bc837706ec0df850104220e5c1ce839b0db61e443e481f28377)))) (q (q (ReplayFast.packedGroup 6 0x13d454041f780060a2a0f8cd710356108471a41ef81ea00fa0ecc2e90505074e14d80790d9e18b432f41c5817603620dfc01700160422047c08f0c560222096c12d1b81043628c810c8377096c5d441ad9cf606840ec41a986ae2c3a0d2c19f1cf5068e06c86a90d4601da0c7c08f189d060627a84f716a90436086837b06b204ec370868103020a6c33c868300c203440ec8f3900be09bc00e810a83030d6414d8605019219e40c0410d8c0e04343a4818181a21aa4627417f8d46034209bc0f5026d05d6740826e82cf157c2b64163811a1c2a0b0c6e51d75053e026818e80db0d24036414584ae1dd20a1c367022a03cc62841418bb2068c2e34133867e0e02091c2570911044e176847e81ef1a5c06ec0251822046a067c0cd1b3902b629680ac81870d5c08240ad8c3e03347758e9f0749021e2908451082e3bac0668625207500de35a8eec805711646424007800e2a142918007015a2a12003c0370056001c043803502462922056c02b000e00dc2fa86070c12299414d80870c022a1c28c813b06ae1b8c10487e90f7202b4509837b03b607941138a7101a20f24059809d00be042a01bc9c50186292419b8361000e00ac1ab8087028218041238a87142608f41c280370f2d030e043802b006a057a056c0370fcd00ae0568a89000e021c0158a850186048c0ad8a48818727140438ab70e960564061402b80562a2201bce591dd629c2019c73f1cba00ca015c007010e1b8c06d813b06aa00ac509837b03b629c4198803714920ce405a8a8708b2100205ac37b0c5e094c06c8e830cd2170c0424037810e0dec003835502761b8c0ed833104c629c427c8251063e0b8c01b8a8707121f9c5698b1f147500de1bd86e30662036417080370cd20b145d9402b89f20dac5388023819a42e2004c36b08b203346404007810e27ec003800914920d8419a802b15120d6401184d70a462a140e28247053628ec50981d7046e07bc405809d0f2e042c3c5820d04ca053c0938a2705da0a5c6ed4023800e00ac5448359001229244fd8087016a2a140e282471476284c11b802280571b644fd800914920cd41b08007010e02d4542802b150e090c4df89bb0f321e6c27f8e5d101e29ec37580cf142641d453886170c96115c0ba40cf83ae07bc13a809d089e289a015c0b5150a002452489fb010e080c0158a12816b00247ee40a39d260ff2004c007010e002454380a30a3200d414d8169150a164428d80b514ca183c10485e70fce39647768f39147502d604380a3006a2a140048a8714e211642a18007010e028c01a8a8500122a1c28c816914e211642f9851b053616444fd87e70fda39644078eed147602cc30b81a50c95028e003815b150a148c0048a8713f62a241a1840108b229c2004c007010e29c42968009151200d42ff8a8514ca17e42f684f707fa1f9c3f48e590f723bac1e48a13013a18bc12a810b0166033c0748a3b18ea289a004c0070012284c12a8142806f080c542825503a6044a004ca710a5a001c7758e590fce056c0998a84800f02b40a28a4906c203dc4e289fb010e21fc0b08a87048626fc5e087970f32299472c873f02ae05540b18a13000e2a14123907506a618c43198a27157e29ec01b80b50359001e0038361137e1e6439f82430d0a06041658c2901ba028c004416393f60584543836514e105860a28a4913f6021c53881611426080c0b1416186c208dc3958eea828b03dc4e289fb010e00d454285230d0a05145438a7107121fa439f8161077a289a0b0c7db03fe29ea0a2c035150a17fc5328a71074e1efc1fe40f7938a27ec54480f7149202b4283836113762a1c1a080870056284c1018a8502c23b8a015c237005503de4e289fb1512141c05680f716e2289a07bc9c5010e03dc0a28a870f4220bc3908167150a3b7430b8a71103607fc22b8a7b02eb131452b41678f4220bc3ca8507071229c20a2c9c5010e29c40a28a130406057a0a2c3470db20d040fe836b03ae3bac06680d50e96369c389839304c605fa07bc0870466024c72c80cf83a6030e7768a3a810f2a2c0438a1300ce29c2019c007068a141c24281451d420374019872e813f0dbc36d8e5910660ad43c540879516021c0618175013e27ec1198167144e27ec4f0906d02f62ea451d81271b11027e07b8601150e033c0df809e82eb1a0407b40c39516021c54480c302e9069612089e082eb27ec07b823302ce050e0ad8a8509f20d2c58f811398ae28ea061ca891516021c07b80c3144e0cfc0898a870286033e0678a48828707dc0ad84f91509044e5448a8b010e030c513833f01ee08cc0a18a490226076c1b783770bee27843cb82f10705050e0dd809e818704fc524833901ee04ec0618113807a28ea07bc1431512271407b8a49046605d44fd8243150e06941b781a9074e029408982e30e7a0c2c51d417582862a2407b8a4913c209143008a868287271407b8a49066e08cc297836f02ea27ec0ed8143144e10cc37e8617156e0dbc3a58799120a0e0c06382e5045a0ddc51d417581ee059e5248161847e27820a1c3370a5e0dbc55b89e1106e1d2c3cc86fb12160e0c34b810f05c60bac6fb8a3a81ef271411980f71512050c4e28a2713c20d3458f82071475050e4e280f715120d341b982330e61050606d8a8481ef0dcc1198345012620d451d82fd0615) (q (ReplayFast.packedGroup 6 0x6cc83489f6813b13dc29f87e90e7e06bc0d18175136605b450040598676090417a817b00b207ac04e830f044901661208058821b0dbc20640fd86d6103204cc3390bca410a013c6b106ee04ec1a882fb0132099c13481e9024221ac017811f01be166407e8027053e077408641238c361ca2089c361022501d630d8b40804714e40118164809b397402840238246008c0e980db14da2984026807514d5074e1b781230046084453485430fce20cc8248a60828f051c0e8ce9300a1008e06d834b004609540918b1f039302b462b8a34826f0ba409b417593660ef44f641519d7a2c7a091c1230046054422e85230a6a13dc83b81750a7d0646071816482a3048c29c81650a4613dc2a087e71cb23bb429a802320ee05d40c8815120f2072403a8ef1137107267788a408323004477889ee82eb3bc40e841238246084409181750022148c27b85410fce396477687f30f3e1fa472e876d0e7e2a540cf8a43140612541d38a4f139a2e945d48681150608cc51781f713d105d629c816509ee148c2a087e71066396429c812308ea3bb4008819120b628dc01180110a4613dc2a085390fce11d40c88e59039220cc82d81830d2e242c08782fd03d20c2c11984f70a821fa43b6817513ba288c5d281f714dd072627b85230a821f9c419905b039106463f48e5d0e7e06e40e881910d020bf45158e3105ea2792091c0db002213dc29c85230452048c2a089f702ca1134291802306e609541a58b1f0dbe074c0d99069104a396460c9069104a0d0c41a8a368453036c011853902ca148c3f38e591dda1fa472e801104aa0d2c36f8b1f13de41a452085190399089e1bb8f22844b2d9408541f7867605ec17a81eb061e08a20f4c2fb1bed06660cc8afe83cb148c1f741d18fce39647768a3e8333092c57d417184c63a12053c4b11f39021e17780a68047021c0118a0c80eb14640b840239fba021c01184f317b605c40cc8a6c809b01d40158a688047021c1b58199004601320ccc06714c101365a98c570099021e0e88199010e07942288a7714f241a44128ef11cb207e451b41e583a206642288087051e29da0e8c19908a2072600889f683732a4c83489fe833300440438199036f28644f590790a3e283a0d1c5430fd21cfc0d141af93de41e452041a3874e41e44e5419f952e41a45014199810e00442a187e71cb23bac291817593ee41e453b4087898606647ee81750986021c008882b0d02146403c85f9003e175c1a6853908e2392470381cd1c62072411f419988b611445294087898605d421c8086832327241d389fe810f13dc04341759fba05c428c80da82830d540ba4129879a0502091c4f707f9043614c81f68207068c086408f8aca023a015c51f005503e61b881b8817f0cd42ea409786d2025a05bc011000d028e128882881330ddc0814097823202da03ac01113e901a658b82b1162101367788b368097045427a81d0809329d4507861d14f100fe07c810a803f064402680490215006608480990215004629c8fdd007e004400bc25106920dcc1ca81db036d00467ee801100da00fc0088fdd04a20d241b9839503b6052c3008069002e1c445db8247012e3cb411280750bfa193c3269045009612f4368819900322f4c00f4017807e00447ee80ad0692089c29c8b2304a20dcc1ca81db1db6126c31680bf0a36090c051853e80233f7401f8539164609441a48373072a076c0fe837d03c6005c034847504223434714833100ca0b141618e1d033e393c6f181e90021005e7ee803f0a722c8c128834906e60e540ed80e305fe005c3888bb7048e025c73f8e810bce09bc0f2860a817f0dcc17f822d1d863e7c36584b6814717dc3f340859436033453c403f897a00fc7ee80bf04ae14e409186030c0207fc1ad8269058e04a41218bf90c2e02142618470807f02fc7ee860103fe04a4291825706922c7c01f826104ea14fc3f38603035e389448380a284eb07fc094803f04c20db45fc861709861b4c7ee80bf04ae14e42da426d98ae28da130ca19142207bc50240a383fe028c5204129817e3f7429a8ed70bfa04a211fc9d113ba019c4f440bf847e18247ee80e3017d08fe25e8fdd01c6130c11f425f98ae28fa11fc1ff047e148c1d185430fce39644198eeb14ea0fe453c424398ae290a05fc0ad0422021a056ca63174a2f6a043c23f015a02fc53a808714d108fe50b8a0f0496286a056ca9514f202b453641b782be05d627580b9048501a60ed806903b608fc0ba41298c5204a2096c12d1bb5067e0db8e2882530dd4094416186e20582025c4150976012a057c2510936067c057425383421af416e40e7823e039a0e3c1c71aba06c470941c7838e317a123c25103b60d2482341759afe07ea00fc01f1c99005e1b983491db6126c00b8e811cfe21ac03d401786e6076c4138edb002e05d2121c1fb047a11ca00fc01f051908fe0348f92847b16540fd41b79c3a06dc6b94121833e04847ce422d89d219ac198422981ea14f413f87230fe5089e29a9076810b197c2eb80848427116451540f1937a295455f8a2080fb01f44e180f114490846108845908a229a2108ca7508ba2982102c6e303b60812106c9e513ba274405689da8413148c5e740a3946a28e450e8a3701460b52103ca77144607bc537403f950628bc07a8a97150600fc51741ff89f2) (ReplayFast.packedGroup 6 0x1be08b853902a6015c14a8b0d00de03720a9cafd01d62bea06fc0db026e001c08f80df007213240a985430fce39640fc8a4082a7117c52e40df83fe045c138802306e60d4409d8539021a30dc62b87e70fa62904133805710d62d7c06f80f787ea03dc14a413781b6047c138802301c612f4013813702a6097a09bc16109f2315c09b819882c307fc62b8b3d04962cea068c37b01a2085c24c4157801e237a09bc02b146d04b608b80068257156c42340ef90d6037a048c1db02810216096812a807700ec53b402380123f74012853900260af407e84f909ea02141b8802300ae06f40b64085822e03f400982bd0942049c27c80d502c2367202bc3470dc603ec04840499bb20e4c6ed402381d20dac28e84a101fa045c26882db01de0b8c34b8fdf18223ae2004c0071fba009401180088077115452e4023804a038c01185ff02ea13e41b58523217214fc024803b010901261b590b9019a09b2004c05701c6035c06a80110a72002425d83a308ee36b472580cd00910026004815680af14e40af805701c6148c0c084d309ea04dc537861f08b20b220c0c36b21720334042804909e1002627c836b001204f485c40098012051c4fb415786d6148c0b081571cb21f9c1498b5b16b20d94585417594ee019c54b416d96b2019c5af4161819a29da0a9c4f909ea2d6a09ec0cd14e904de5ab806716b904ce07482da82633bac22c908882530d94537409185621fc412780ad09ce0242075c47b022e13d429184590a7a03fc3f387e9061a39643e9878d0252054a034c5ff002500965028fdd004a3f7400980eb057a0bfc29c80e301f6049c00381171bb604bc03482ef15a103ae0988025802604cc27c8c570a4613e429f87e71cb2286c1b780eb12161a5c0878025140d04c629c815f026e13e437183470276315c0988a06826f004c099c2bd143104c605680f881f73bc407d403b80761f9a097c4f918ae281a096c1310259022e0458d85036904ae6a08d61025e34da094c4410511048605b89ec8237116453b410988b229e2082c36108d1032e2d5865680bb09940ca842b023a238a019c0cb00ba00ca072cd8f036234ba04bc09702320482070c1170e5103261bd860501c2032418a818b0cf23b3a070c5650c66063a05dc5f30c0a02ea00fc595003d02d61a9810480e718bc06c86a900e502a61a480b4813b08dc00240139fba004c04e81c880273f7400980db0276013c1a8870d015202b617c86ad163e3ce410a85eb01c902a6009804f004614e407d40139fba02b406d804f0026084405481330a861f9c72c804f01da0dac5d28103164902a602780db015a004c06d804f0422008c054813c8027046c00940ad804602740038bdb186e1fa472e840d06061bbc535407586d62ec2027c09d14da013c0568133013a10245a2811700ea1ca2056c133015a0432027c09d14da042407084f509a213cc06d809d004614e4411908116660604027811703820dbc0778e590d3a1e5c59c830902522d0a084cbdb01c305b404e8a6c8167180409b40af95062e3451740a9800e14640b4851b0a7a1f9c72c8153018e045c1ba829b0b220d642fa80af02ea0384059868103521d245d482fd015204ac16e810b001e0422057c13b0dc602bc1028edb04420c9a09ec34d0bc23ce43418f808033045c1b780fe802717e42f68601069604ec1ba86e3016618ac09e801300ee05840f0800d003105d628e853d01fe1f9c1b58e5917b903ee3568f3909de0bec314862b01f61332094c0790bae14645d2834b17520bf41b886af0ca2196c26681291032051620a85c505ba0b641358124826f0d4c34382fb04ce153a090c6b9026d046e2f685f903890276204809c81cb1ed431c85bf023502d605a8204813b3f7407281450266027408fc68101b502760908347013a047c09d84f70a3a14fc3f48e5d0eda0dd4371840d060606e40d986ef033e089c500826705f2077c4f3824101be1f9208fc4f70a3a14fc3f38e5901fa054c21580c702e9027627b851d0a7e1fa472e87e71cb2047c215809c81cb051406d8fdd069604841ba813b0dc6008c29c8007035e14645798591036e11d4108860f0bd2179c198808901ca045c6f141b78a322bcc2c8808f00f106be27b851d0a7e1f9c72c80fd02a6315c063855d02eb13dc29f87e91cba047c0d781b704aa18bc40f86de828b051427b817518ae28c20bac14502420d240ba813301b604ec102810309ee02d412f819f8a3a13dc2068c5706060e045204175828a008c00384f70a3a14fc3f38e5901fa2f720a2c1210dc614e40ba814504e617ba0a2c4f70046067c0ba834f02420be4099814501b61a040d9c51d09ee103407e830314320e0450b4175824213dc011817501b63f7437180af000e031c28e87ef0a7d05d60118175000e06cc27b819e836713dc036820d05ea03f4502417589ee008c0ba819f800e03f450441758a7201b417e8475042238c2099c023000d04267998b09021104867ee81210266008c06d80070a3a13dc0ba8a2f0d021c6c0cf41758266008c06d80070a3a13dc29f87e90f9639740e9819e826713dc01180db000e147429f87e90f9606cc54a81750a3a13dc0998a9703a72e9414d8a830cde2e320d9c06d0485068e0748af882eb28bc12180fd04e6286a0b6c023021a001a090c023000e13dc086411f88a2))) (q (q (ReplayFast.packedGroup 6 0x18c1a5800100760764025851305d20454071812700560174019814d02f6374a02ec02b01c6001c09d80a900ba014a031c0010076076402582e904ca008c0b584bd000d01660d8802a8093000408a80510092008c0918024809300ec012805100020ba408a833f04ca038c09380590e721dfc4128b270056013403180e904fe04d4024406389d60124120803280b314b455c4057801202ac0174045881601141df4001800228f2029c001142901460008a8c809f0004525404d8002299a025c00114f900ee0008a28806700044fe402f8002271a015c00113c500960008a728047000454840218002296200cc33904760bdc5674017802e0dec80c401782fe41d2009c03302a9004629386db0a0e024c0d38e591066242c482818320e21a6c2518791012a110c0a54009951e000606d80110a7205940008057001201a451684f904aa0d2c62b8b1f1439004600984f90002015c0088a2f002e28aa009c5390dba004c0008057143e2e9451640138026000402b8a2b144a13d400b40138002015c0088a2e80031024000801909f2004c086800703de12f427c8c571471000600480011fba09541a58b1e80333f74000806900120044027860314020cec12a837300261b6c1b7801914820ba413281f9022a1d2c3a687290e261e2430b81d520620ae200cc0131fba0d2c000806900120044027802104aa008c00380190fce150c25d803a8043002412a8069150207940104023865a008658f8a40803320cc72c8517120a242c8388183018e043c30b86970136069403180e701450006009805300023f740098ba51526046c0f98a768003004c02980130a720dbc01284770746150c3f38833000213d453f904914dd0006010801300ae008c00c801f00020654703401981222a4a000cfdd0026015c008804f0012007c0008e07003205ec12589dc804b004c01284c3000d0096086811709ea1ca453f861b14dd00860108fdc8047004409b402180ae004402780210011004e00980091fba09541a5802309f2004458f824280273f7401186e9002613e402b8011009e002461b80210fd201345014023804600440348a9680470044084802300222a5c54a80b7140600442a187e90eda1e0402c89e88047150c3f487cb00ae00445278a97174a008c27a8a8280472e940f680ae80430d540ed84eb017209440fd823d029d005e1258a228027004401580b7140500260098009004a004450c80531435002600980170046002405b836b0a46132402586db00ce01c44fb8a230676075c010853f18ae291c3f38a3705fa00ba025c011152e29e408f8a5e8047004c00b84c9004603f40c684f90075008e008804b152d005e0098017004601440128a1106322862028c067040d005e0088a83152e008c0f78a2e8027004c2ff8016805f0dc406540178022005c50d8a17141e03dc0f94017802e0144017407189f229da017c06714ea02dc03380110c3a035c4fb8239005d014600b806714ea1874070402f84b638b200bc011152a00440988a7880233f74008801703b6094429c801302be050418f4017802e0044017853900a2040c0af405180ae037c4f68523190a28b200bc013002e032400840178026004429c801701c6001c13880db0696004c28b8011029a00bc29c807100e613e40f78c370fd2397402880b113f2273c62b80c513dd01ce50089e705ea05ba038ca9313ca27fc27c82f502f6315c6fd82fd147d00460398025002200bc009805700e214d400380df0a8601d43f340738022004c28a80710a6a18241a6802f174a001c0dd812700e603ac51f407385d204640e68dda802300440128023145a03fc0a381208023004c0398011000e023c27c8013022203f461b89b513a21fac27582f50e76068a047c011000e044428e8a191396279c08b836b09d60bd4099407381c6001c03984f901fa30dc0e889ea80e700bc0c78a92805f04a41ba808f025e036412a906500e61a8c0ef802f0bf6004a097c0db01c6001c1a581b700ae060409780ff004904be0938151025e28620a8c0d502ea062a094c603002503fe516804b89f203f200cc36f09ea012c00c80ff147e001c08782fd04a5031617e8f390d5a054409480c5043a1b54264808d075e071a0a6c61503120532094d06d09922b02075c12913f203ac4fb41298a3a04a407583ef146d06564fc817b13bd04a60948a10831f280450c836514ed05d61b58eeb019a1d440ba89cf13aa279c19d81d704ca1b64188417584e205d44f7811702f641b46cc418b941e28dc0ba89dc83033ce43288b1e826b070c09a417585ce01761b5805c815b0d1c05640fb82b203ea0b6c5010ead023e2ad808e804709c4011400984e20022010c35f004104de501813713fd05862ff83b882a703a4628414b8bc6189c1d6880c805729e454a802b152d04260848a94826f092c4fb411f89f20dac0668455041103de5078459142d037e1098a22816311644fb40a381620532048c24b14ed01be479824e80af14e40b2805704e2008c009853901460944048815e802b005408540579fba015c138814b0045015e7ee80db023e14e409b8007022e01bc54984f9021a103461b8c5706061f9c3f48a3f0fa6397401c80570dda2d7433780f680df036c09b800701be13e4086840d186e315c18187e70fd21f4c72e80510dda19bc037803913dd) (ReplayFast.packedGroup 6 0x1b44016401d82ba0054374800500ba31f40ad8300802b005437480050a96017200ac6e9000a017426384cb02c20014374805d0982132c263860118fa01bc3708015000e17fc0ae813b06b20a6c00f86cd0cbe096400e805f0055007612c801f06b204ec370810b003a404c015c21902c6277c4e9802b13ad0056374800500ba131c26584c10c0231f401a802d0bfe41b4366815b024e02340608107008e00dc1268163002a2bc456b8aed15de025c56e4047820e03040938b3502e60a946bc401580aa005408b811515bd00562b48db4800b17fc300806b00de17e42f68083008e02cc03c85d7000a042c00e80150536056c26086d10a96049402640058166180403585f90bda011c03c85d7002a056c041806f000a13042a58f35009b197c16e81a104b1001602384c7016617e42f6806b00f22e043008015053619e41ac813b010601bc37080d3000a068426081771e6a0132002c0b30c0201ac2f6804700f2175c00a84c71702142c1ac8819003e056c09d819b0dc207844f8825900ca1d644f489cf13ba00144e8406b8bf217b4023806b098e020c05990e709961304039406b8bda18042ff8b2900d501ce00386d50cde041c046807d1a6e01cc4de8a2103ea2952039c08100e5011e0af816505fa17e42f680831752196436a867900ee1bc405986010cb60e345d2834d0bfe01bc0238015103201d4261807b0b8a00dc010407b814e171a03ac145099901ce4d889df03ea274a037c6e900de01743288ba902c901be32683b50ca201ba038cb3f16922cb40158b4a80df193c26084cb0cf21a0c7e286d1098e180463e82cf00f617fc1dc808b13b2023401b406b9752057202bc6e900e1005e0ac8a3305da1304003806f002e19040ac8a330982001c08c82ed06fa049c52e8103030a1824745825d1bad005e0ac8a330982001c08c82ed024e005c52e822b020606142ff806b00ae366a00bc3390982001c0ac8a3305da0df4082876b0466080c00b8e630172076c1aa823c80e31304003815914660bb452e806f86721232034c00700d204745194069800e0d8401483390c82304c0e78e590f2e0e141198e631d160674510406380ce0092030c52d004900561ac8b0f0bfe06fc00a405d82ca00240af851910460126024815e80af2d3c0668b2080770ce401d405187fe106a01bc03703e206ac05e403b887a0a8201bc1f1006e0fa41ed8d6c806f359c1f18e36805f14a40894019803200bc0038037039e293201bc02f000e14a400c805100762a541828697006e056451f403b805e001c01d8a9300320dbc02b83cf1391015e0ad8050809b0ddc0d6403b80a200ec020c4c1000d00fe25c8006807700ec52681cf003100ee00c802f000e2e94028802d0cde29fc028815b03ea2722017c4c100a1006651580510032056417d803f152a043c08b80070d6237dc50b806714e9006651f8041005e2a5400c89e4805f014463e8a9300760e2c5264019807629340288c7d152641ec0178a171cb21e5c00c404180a231f4549803b149a0ce40038529022e00fc0898a3e807f00ec0208a4c8077015c0878051007e013401d8a95000e049c48580dd052a06f43a5815b0cde29fc3e5816d1391015e01f8a9506de14bc028805700ba056c4e4405d80a231f45498c5101e6131c53f4057822a045c51f8235000d013634b810f007e2a541b7852f00a231f4549803b000e049c0218a7f02b606f40a989c8807700fc54a890b0e961cfc0288c7d1526056c4e4817d007500fe0288305054e00fa020c041152a242c72c879700a231f4549820b05ee2792020c15900a100fe02885331dae185c1ba803f142e0dac0208a3f1de2099c17c82c705ae001c119819301da1d3c3b9813d041d010602883050d2e0454017874d0f12021c4f2403f80a2056c4e4803515260dd41a389e514ea14b401f82c7072a28fc1718115005e050c3a68a7f0e7604e42628a5a807f01444f283050d2e0dd42998ed7068e1b8c1c9821d042e2f9451f8367022a00bc1778c2b0e9a05c4198403b897229fa017ceed0a5a29d2015c2f301ea0cba006c37105fa0d1c13380dd02ae3f7a001c0530726000c01580a1001a0164177800106e60d1c13380ef053d0036015800d00760944019839300062a7a006c25104aa000c1c98347007e0034017403f86521b843738187053d00be01780230726000c1a3829d04c6381400082a3005602841b9868b045e03440038249189d00be0018393054619bc1a38e0500020944019868700120d0c375871f1049003601580a104a200cc12a8393000608cc00682bd0d0e1f6c340804d018201842aa896b008200bc052876901f21ea4072400d872603a4001800900ae04040a4804b09fe0944019834306e637ec6c986ef03ce209472e8e59001a008c04f807f00010036117806f000e10ac000400384a241b403180230056028412a825120de002c2ca800306e60034004855d02ce04ac3de805d0b0a072c10d802f15ea024a006c251006641bc005800d032e05e4119803f005e1da415e804c80c700ac05087b30b2a065c1a380d120be136c1d0405d86e6059c09581cb046203e43d4405980760bd401540498696000401d836704ca01240048519022a0ba45d2804b0de603d4337805d00461a9c3f0874b0e9a1e043c4828500b20ae202ec51902d2146c1f740498092)) (q (ReplayFast.packedGroup 5 0x8c1b7890b00861d2c3a886971cba20ec06e90570cde002400c806d00190026008815f0d0200240008039009613fc1fc8c2d00a604fc01940138e1a03ec05640018002004c00382010029004e000801301c6013c00b80090672018408940158002005c00484a10232006c34b80150026057c008835106ea0bfc0448127072a000c012821f019d005600a804e8037000408c801b009639bc29280248037057c250801300220d44080868d02ca0dd417f8127010a0a8c59883948027008c0b280170012000400d804b09fe1a9c3a58e5d00261f740194013802204fc009401b897a1c3c003401782be1a04008c01102c9004e0318052802301240af834b163e000c0fe804905fa009406a80cd00b236a2002c0050026006c00b8ba5002203c200dc01718fa008200bc017002226f40098a5d02fa295200bc4c70041004e39e8e590042004c003842b038228cc0ac8a5e802713040104011800a056c0104005948a004452f801f003a0d7c00280131d161b7400b805b0c1228cc7da801b0c2e39443cb879b1cb2203c32580050dba0df463e84c7098200b42298070802f0df40ae86dd000a190400b80268037006c36e4027977e006a00ec0131415001600e8019000a007e52e80570db9004e00f86dd003a080c009836100320dfc4dd806909fe12e452a401f803a0dec36e837d14ba08ac0ae401d8022297a009c01114be0dec36e801304561b8c1b089f314ba0ce400e8031070a0d745108233033a28ca00ec3610f2e3964076907b000d004e1bd86dd0a6626f419b8013018602d43828b0315ee0d84296811304ee28cc05d8b0080271b7410180130f32297400e8018802726f452e86dd0406219400c8a53002639643cb801d85422762009c52d06c2004c2174011805227cc1b1801114a614ac37d883d0f3e326440540118d2e00d4014802b06c61b6c36e89f314a614ac04e8a0b003a26f428380930022026472c8833000e28cc482890b0dfa14c40638443021e185c73d87911eb211e200ec6dd0052007458286f5005e288401e8a33004e007a017c035005e1b7201ac01d14b900a600e86dd14ba00a4017c2df14aa073c01f4029803a297419c81e306fa14bc0898a330052282c0338a52803b007436e402b806a00ac4f9802f13b2091419c8e5514a500d64ec86dd14a200ec00e8a5c805f182452e402d8dba03b42608b4c80530aa44f98a21148a28cc014822302763edc4de401d86c6007419982f307061e5c72c80ed0081006e14d86c3003500ae05f8a52803f297c003801f05ee276200fc36f01da39643cb820b14ba007663e8a20802b0ce401740058dd2001402e8015003a) (ReplayFast.packedGroup 4 0x2700021b4c00f80030042001c7ec80091c9235cc002800b1c7d0026006800b0011003600e801b1ae900266b480091c81001e000801f004e1b4c0034001801a003c000400d801a007c6574001803e000c0068001002201440138016801b007c00080270025001e04680148003000400380270032007c00a400780423dbc003800d010900660018021003e002a008c003003e16da007c00302590036001800f003e00845f38027001a32bc3eb8014801b32bc008802b001a006c7234011995e38fc0088e48802f008c012800500123772009c08d0025005600c8029002a005c6ba40199c92391400c8d72802b0054014402b9c7e38ec00a8e4080230044722400b9d4a0f442ad800a8053391c0048d6e804734f469c801b1a7d000600084cb0119004e0118012804f152c0004013802638fa012cde1003a377a011c023001a005c6b440239ade007471d40139ae6004c722400b80160efa010c4c70001007e2658000800b0fac002401d87d2001200dc3e7000900661f28004802f0f8c002401587c20012009c3df000900461ee8004801b0f6c002400987da0012003c58d0089000e260800182ca057c008800105f20dc41a8800700060e52003c009000e064403180228013057c08b85290942004400082f906a204ec01c804b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26644 : (runProg 6 (evenMask 217) (s26644,get4 s26644 0) p26644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h64 h72 h76 h79 h80 h84 h103 h108 h118 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s26644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1154,(R (R Z4811 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1854,Z6178,Z1854,Z1854⟩,⟨(R u118 Z2775 118),(R (R Z7530 u64 64) u128 128),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4026 u8 8) u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1329,(R (R Z4887 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u109 Z2110 109),Z6438,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2979⟩,⟨⟨Z504,Z4374,Z504,Z504⟩,⟨(R (R Z1460 u76 76) u84 84),Z5464,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2336 45),Z6614,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z907,Z4620,Z907,Z907⟩,⟨(R Z1627 u16 16),Z5982,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2526 49),Z6947,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1187,(R (R Z4828 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1931,(R (R Z6232 u64 64) u128 128),Z1931,Z1931⟩,⟨Z2801,(R (R Z7629 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z256,Z4132,Z256,Z256⟩,⟨Z1356,(R Z5081 u84 84),Z1356,Z1356⟩,⟨Z2189,Z6478,Z2189,Z2189⟩,(R Z3023 u60 60)⟩,⟨⟨Z558,Z4432,Z558,Z558⟩,⟨(R u93 Z1491 93),Z5547,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),Z6696,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3337⟩,⟨⟨Z980,Z4688,Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6026 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z7091,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3978 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1214,(R (R Z4847 u8 8) u72 72),Z1214,Z1214⟩,⟨Z1990,(R (R Z6291 u64 64) u128 128),Z1990,Z1990⟩,⟨Z2840,(R (R Z7758 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z297 u72 72),(R Z4257 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1388,(R Z5323 u84 84),Z1388,Z1388⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6528,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,(R u124 Z3080 124)⟩,⟨⟨Z671,Z4506,Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z5717 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6778 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3454⟩,⟨⟨Z1000,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1000,Z1000⟩,⟨Z1763,Z6066,Z1763,Z1763⟩,⟨(R u113 Z2615 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4007 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z4868 u8 8) u72 72) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2052 u8 8),(R (R Z6398 u64 64) u128 128),(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z434 65),Z4314,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R Z5373 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4576,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5879,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2509 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3500⟩,⟨⟨Z1091,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1091,Z1091⟩,⟨Z1824,Z6114,Z1824,Z1824⟩,⟨(R Z2677 u84 84),Z7371,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1165,(R (R Z4815 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u108 Z1859 108),Z6186,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u118 Z2780 118),Z7555,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4031 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1335,(R (R Z4892 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2136,(R (R Z6446 u64 64) u128 128),Z2136,Z2136⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z509 u76 76),Z4386,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1473 29),Z5475,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6622,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3263⟩,⟨⟨(R Z930 u84 84),(R Z4644 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5990,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6953,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3575⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z1196,(R (R Z4833 u8 8) u72 72),Z1196,Z1196⟩,⟨(R Z1948 u54 54),Z6246,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2815,(R (R Z7666 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z269 u8 8),Z4144,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1360,(R Z5107 u103 103),Z1360,Z1360⟩,⟨(R Z2211 u44 44),Z6488,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z562 u76 76),Z4447,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5560 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z6708 u64 64) u128 128),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3353⟩,⟨⟨(R Z985 u84 84),Z4719,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1723,Z6034,Z1723,Z1723⟩,⟨(R u49 Z2587 49),(R (R Z7127 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1224 u8 8),(R (R Z4853 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1998,Z6356,Z1998,Z1998⟩,⟨Z2859,(R (R Z7807 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z314 15),(R Z4276 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1393,(R Z5330 u84 84),Z1393,Z1393⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6536,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u80 Z708 80),Z4516,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),Z5754,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6797,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3460⟩,⟨⟨Z1004,(R (R Z4764 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1789,Z6080,Z1789,Z1789⟩,⟨Z2628,Z7307,Z2628,Z2628⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4012 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z6406,Z2067,Z2067⟩,(R u113 Z2934 113)⟩,⟨⟨Z459,Z4330,Z459,Z459⟩,⟨(R u12 Z1416 12),(R Z5380 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2323 109),Z6580,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3158⟩,⟨⟨Z830,(R Z4592 u103 103),Z830,Z830⟩,⟨(R u29 Z1566 29),Z5939,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3524⟩,⟨⟨Z1107,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1107,Z1107⟩,⟨Z1831,Z6130,Z1831,Z1831⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7495,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1172,(R (R Z4819 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1863,Z6194,Z1863,Z1863⟩,⟨(R u118 Z2784 118),(R (R Z7577 u64 64) u128 128),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4042 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1345,(R (R Z4897 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2157 u44 44),Z6454,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2990⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4394,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5519,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2361 109),Z6660,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3320⟩,⟨⟨Z934,Z4656,Z934,Z934⟩,⟨(R u80 Z1646 80),Z5998,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6963,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,(R (R Z4838 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u118 Z1966 118),Z6260,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2828,(R (R Z7711 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z282,Z4162,Z282,Z282⟩,⟨Z1370,Z5150,Z1370,Z1370⟩,⟨(R u108 Z2224 108),Z6498,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u12 Z573 12),Z4466,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1499 93),(R Z5617 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6754,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3373⟩,⟨⟨Z992,(R (R (R Z4752 u8 8) u72 72) u84 84),Z992,Z992⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z7174,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3992 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1229,(R (R Z4859 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2032,Z6364,Z2032,Z2032⟩,(R u118 Z2870 118)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4288 u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1402,(R Z5338 u84 84),Z1402,Z1402⟩,⟨(R u45 Z2298 45),Z6548,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4535,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1532 93),(R Z5792 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),Z6810,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3465⟩,⟨⟨Z1008,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1008,Z1008⟩,⟨(R Z1812 u103 103),Z6092,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2652 u60 60),Z7314,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4016 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1307,Z1307⟩,⟨(R (R Z2078 u72 72) u103 103),Z6414,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2964⟩,⟨⟨(R u12 Z471 12),Z4347,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1424,(R Z5389 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z6592,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u118 Z3201 118)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4596,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5958,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6857,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3536⟩,⟨⟨(R Z1121 u54 54),(R (R Z4802 u8 8) u72 72),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u108 Z1846 108),Z6140,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u118 Z2764 118),Z7506,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1179,(R (R Z4824 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1894,Z6210,Z1894,Z1894⟩,⟨Z2789,Z7588,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4047 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1350,(R Z5074 u84 84),Z1350,Z1350⟩,⟨(R u108 Z2177 108),Z6462,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3011⟩,⟨⟨(R u12 Z522 12),Z4422,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1487 93),Z5531,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3328⟩,⟨⟨Z959,Z4675,Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6014,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z7054,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1205,(R (R Z4842 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1978,Z6280,Z1978,Z1978⟩,⟨(R Z2836 u103 103),Z7739,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z293,Z4184,Z293,Z293⟩,⟨Z1381,(R Z5316 u84 84),Z1381,Z1381⟩,⟨(R u108 Z2269 108),Z6512,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3043⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4478,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1504 29),Z5673,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z6769,Z2435,Z2435⟩,Z3432⟩,⟨⟨Z996,(R (R Z4756 u8 8) u72 72),Z996,Z996⟩,⟨Z1759,Z6056,Z1759,Z1759⟩,⟨(R u113 Z2605 113),Z7205,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4000 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4863 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2038,Z6386,Z2038,Z2038⟩,(R u118 Z2879 118)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4306 u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1408,(R Z5345 u84 84),Z1408,Z1408⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6560,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4553,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1536 93),(R Z5821 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z6823,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3491⟩,⟨⟨Z1065,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1065,Z1065⟩,⟨Z1818,(R (R Z6100 u64 64) u128 128),Z1818,Z1818⟩,⟨Z2660,(R (R Z7342 u64 64) u128 128),Z2660,Z2660⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4022 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1322,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1322,Z1322⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,(R u124 Z2973 124)⟩,⟨⟨Z491,Z4364,Z491,Z491⟩,⟨Z1440,Z5434,Z1440,Z1440⟩,⟨(R u45 Z2332 45),(R (R Z6599 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3233 u64 64)⟩,⟨⟨Z883,Z4604,Z883,Z883⟩,⟨(R u93 Z1592 93),Z5968,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6901,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3546⟩,⟨⟨(R u118 Z1140 118),(R (R Z4806 u8 8) u72 72),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1850,Z6162,Z1850,Z1850⟩,⟨(R u118 Z2771 118),Z7516,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1155,(R (R Z4812 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u108 Z1855 108),Z6180,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u118 Z2776 118),Z7533,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4027 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1330,(R (R Z4888 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z6440,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z2983 124)⟩,⟨⟨(R Z506 u76 76),Z4381,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5465 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z6616,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3259 u128 128)⟩,⟨⟨Z926,(R Z4624 u103 103),Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z5984,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z6948,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1192,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1192,Z1192⟩,⟨Z1935,Z6238,Z1935,Z1935⟩,⟨Z2802,Z7637,Z2802,Z2802⟩⟩,⟨⟨Z264,Z4134,Z264,Z264⟩,⟨Z1357,Z5089,Z1357,Z1357⟩,⟨Z2205,Z6480,Z2205,Z2205⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4434,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1492 93),Z5550,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6698 u64 64) u128 128),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3339⟩,⟨⟨Z982,Z4691,Z982,Z982⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6028 u64 64) u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3979 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1216,(R (R Z4848 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1993,(R (R Z6292 u64 64) u128 128),Z1993,Z1993⟩,⟨Z2846,Z7770,Z2846,Z2846⟩⟩,⟨⟨Z298,(R Z4262 u84 84),Z298,Z298⟩,⟨Z1389,(R Z5327 u84 84),Z1389,Z1389⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z6530 u64 64) u128 128),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4507,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5718,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6793,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3455⟩,⟨⟨Z1001,(R (R Z4761 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1765,Z6068,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z7248,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4008 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,(R (R Z4869 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2053 u8 8),(R (R Z6400 u64 64) u128 128),(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z440 65),Z4315,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R Z5375 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6570,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4584,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u29 Z1557 29),Z5883,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),Z6839,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3501⟩,⟨⟨Z1095,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1095,Z1095⟩,⟨Z1825,Z6118,Z1825,Z1825⟩,⟨(R u49 Z2693 49),(R (R Z7376 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R (R Z4816 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1860,Z6188,Z1860,Z1860⟩,⟨(R u118 Z2781 118),(R (R Z7556 u64 64) u128 128),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4032 u8 8) u72 72),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1341,(R (R Z4893 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2144,(R (R Z6448 u64 64) u128 128),Z2144,Z2144⟩,(R u124 Z2987 124)⟩,⟨⟨Z510,Z4388,Z510,Z510⟩,⟨(R u29 Z1474 29),Z5492,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3317⟩,⟨⟨(R Z931 u84 84),(R Z4648 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u80 Z1638 80),Z5992,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2550 113),Z6955,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1197,(R (R Z4834 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u118 Z1956 118),Z6250,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2818,(R (R Z7677 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z270 u8 8),Z4152,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1362,Z5117,Z1362,Z1362⟩,⟨(R Z2212 u44 44),(R (R Z6490 u64 64) u128 128),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3031 124)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4450,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1496 93),(R Z5562 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2396 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3357⟩,⟨⟨(R Z986 u84 84),Z4730,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1733,Z6035,Z1733,Z1733⟩,⟨(R u49 Z2588 49),Z7148,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1225 u8 8),(R (R Z4854 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2001,Z6358,Z2001,Z2001⟩,⟨(R (R Z2864 u54 54) u64 64),(R (R Z7814 u64 64) u128 128),(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4280 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1394,(R Z5331 u84 84),Z1394,Z1394⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6538,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R u80 Z709 80),(R Z4523 u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1529 93),Z5755,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6805 u64 64) u128 128),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3462⟩,⟨⟨Z1005,(R (R Z4766 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1791,Z6086,Z1791,Z1791⟩,⟨(R Z2649 u60 60),Z7308,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4013 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,Z6408,Z2068,Z2068⟩,(R u113 Z2939 113)⟩,⟨⟨(R u12 Z460 12),Z4332,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1418,(R Z5381 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2324 109),Z6586,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4593,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5951 u64 64) u128 128),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2514 113),Z6848,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3527⟩,⟨⟨(R Z1117 u54 54),(R (R Z4799 u8 8) u72 72),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1834,Z6134,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1173,(R (R Z4820 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u108 Z1864 108),Z6198,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u118 Z2785 118),Z7580,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4043 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1347,(R (R Z4899 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2158 u44 44),Z6456,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2991⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4402,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1484 93),(R Z5524 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z6662,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3321⟩,⟨⟨Z936,Z4668,Z936,Z936⟩,⟨(R u80 Z1649 80),Z6000,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6991 u64 64) u128 128),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,(R (R Z4839 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u118 Z1967 118),Z6262,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2831,(R (R Z7722 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z290,Z4164,Z290,Z290⟩,⟨Z1374,Z5161,Z1374,Z1374⟩,⟨(R u108 Z2225 108),Z6500,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3037⟩,⟨⟨(R u12 Z579 12),Z4467,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1501 29),Z5618,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),Z6755,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3375⟩,⟨⟨Z993,(R (R Z4753 u8 8) u72 72),Z993,Z993⟩,⟨Z1749,Z6050,Z1749,Z1749⟩,⟨(R u113 Z2602 113),Z7178,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3649⟩⟩,⟨⟨⟨Z88,(R (R Z3994 u8 8) u72 72),Z88,Z88⟩,⟨Z1231,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1231,Z1231⟩,⟨Z2033,Z6366,Z2033,Z2033⟩,Z2872⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4294 u84 84),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1403,(R Z5339 u84 84),Z1403,Z1403⟩,⟨(R u45 Z2299 45),Z6554,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4539,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1533 93),(R Z5795 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2497 49),Z6812,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3467⟩,⟨⟨Z1009,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1009,Z1009⟩,⟨(R Z1813 u103 103),Z6094,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2653 u60 60),(R (R Z7319 u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1309,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1309,Z1309⟩,⟨(R (R Z2079 u72 72) u103 103),Z6416,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2965⟩,⟨⟨(R u12 Z472 12),Z4348,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1425 12),Z5418,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2329,Z6594,Z2329,Z2329⟩,(R Z3207 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4599,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5960,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3540⟩,⟨⟨(R u118 Z1134 118),(R (R Z4803 u8 8) u72 72),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1847,Z6146,Z1847,Z1847⟩,⟨(R u118 Z2768 118),Z7508,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3855,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1180,(R (R Z4825 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u109 Z1906 109),Z6218,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2795,Z7599,Z2795,Z2795⟩⟩,⟨⟨Z244,(R (R Z4048 u8 8) u72 72),Z244,Z244⟩,⟨Z1353,(R Z5075 u84 84),Z1353,Z1353⟩,⟨(R u108 Z2178 108),Z6464,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3016⟩,⟨⟨(R u15 Z524 15),Z4424,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1488 93),Z5542,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z6690,Z2382,Z2382⟩,Z3331⟩,⟨⟨Z960,Z4676,Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6016,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z7057,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1206,(R (R Z4843 u8 8) u72 72),Z1206,Z1206⟩,⟨Z1983,Z6284,Z1983,Z1983⟩,⟨(R Z2837 u103 103),(R (R Z7740 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z294 u72 72),Z4186,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1383,(R Z5317 u84 84),Z1383,Z1383⟩,⟨(R u108 Z2270 108),Z6518,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3044⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4486,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5685 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6770,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3434⟩,⟨⟨Z997,(R (R Z4757 u8 8) u72 72),Z997,Z997⟩,⟨Z1760,Z6058,Z1760,Z1760⟩,⟨(R u113 Z2612 113),Z7209,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4002 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4864 u8 8) u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2041,Z6390,Z2041,Z2041⟩,(R u118 Z2882 118)⟩,⟨⟨Z406,(R Z4310 u84 84),Z406,Z406⟩,⟨Z1409,(R Z5353 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z6562,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 Z819 80),Z4556,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1553,Z5848,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3495⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z6102,Z1819,Z1819⟩,⟨(R u124 Z2662 124),(R (R Z7352 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4023 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,(R (R Z4883 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z6428,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2975 124)⟩,⟨⟨Z492,Z4366,Z492,Z492⟩,⟨(R u124 Z1443 124),(R Z5446 u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2333 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z894,Z4605,Z894,Z894⟩,⟨(R u93 Z1594 93),Z5974,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z6903,Z2522,Z2522⟩,Z3547⟩,⟨⟨Z1142,(R (R Z4807 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1851,(R (R Z6166 u64 64) u128 128),Z1851,Z1851⟩,⟨(R u118 Z2772 118),(R (R Z7521 u64 64) u128 128),(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1158,(R (R Z4813 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1856,Z6182,Z1856,Z1856⟩,⟨(R u118 Z2777 118),(R (R Z7538 u64 64) u128 128),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4028 u8 8) u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1331,(R (R Z4889 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u109 Z2121 109),Z6442,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z507 u76 76),Z4382,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1470 29),Z5471,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),Z6618,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z927,(R Z4627 u103 103),Z927,Z927⟩,⟨(R (R Z1630 u16 16) u64 64),Z5986,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z6949,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,(R (R Z4831 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1937,Z6242,Z1937,Z1937⟩,⟨Z2807,(R (R Z7642 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨Z267,Z4138,Z267,Z267⟩,⟨Z1358,Z5105,Z1358,Z1358⟩,⟨Z2206,Z6484,Z2206,Z2206⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4442,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1493 93),Z5552,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2393 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3351⟩,⟨⟨(R Z983 u84 84),Z4706,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3980 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1219,(R (R Z4849 u8 8) u72 72),Z1219,Z1219⟩,⟨Z1995,Z6350,Z1995,Z1995⟩,⟨Z2847,(R (R Z7775 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R Z299 u72 72),(R Z4266 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1390,(R Z5328 u84 84),Z1390,Z1390⟩,⟨(R u108 Z2279 108),(R (R Z6532 u64 64) u128 128),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4510,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1510 29),Z5721,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6794,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3456⟩,⟨⟨Z1002,(R (R Z4762 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1770,Z6070,Z1770,Z1770⟩,⟨(R u113 Z2617 113),Z7249,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4009 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R (R Z4870 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2055 u8 8),Z6402,(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z446 65),Z4318,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R Z5377 u84 84),Z1414,Z1414⟩,⟨(R u109 Z2320 109),Z6572,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4587,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1564 29),Z5899,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6840,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3505⟩,⟨⟨Z1096,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1096,Z1096⟩,⟨Z1828,Z6122,Z1828,Z1828⟩,⟨(R Z2705 u54 54),Z7489,(R Z2705 u54 54),(R Z2705 u54 54)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1169,(R (R Z4817 u8 8) u72 72),Z1169,Z1169⟩,⟨(R u108 Z1861 108),Z6190,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u118 Z2782 118),Z7567,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4035 u8 8) u72 72),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1343,(R (R Z4894 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2146,Z6450,Z2146,Z2146⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z511 u76 76),(R Z4390 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1476 29),Z5493,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3318⟩,⟨⟨(R Z932 u84 84),Z4651,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1640 80),Z5994,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2551 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1198,(R (R Z4836 u8 8) u72 72),Z1198,Z1198⟩,⟨(R u118 Z1962 118),Z6254,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2820,(R (R Z7684 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R Z273 u8 8),Z4156,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1368,Z5139,Z1368,Z1368⟩,⟨Z2215,(R (R Z6492 u64 64) u128 128),Z2215,Z2215⟩,(R u124 Z3032 124)⟩,⟨⟨(R u12 Z567 12),Z4462,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),Z5608,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R (R Z6712 u64 64) u128 128),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,Z3359⟩,⟨⟨Z990,Z4731,Z990,Z990⟩,⟨Z1734,Z6036,Z1734,Z1734⟩,⟨(R u49 Z2589 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3990 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1226 u8 8),(R (R Z4855 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2030,Z6360,Z2030,Z2030⟩,⟨(R u118 Z2867 118),(R (R Z7816 u64 64) u128 128),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4284 u84 84) u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1395,(R Z5334 u84 84),Z1395,Z1395⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6540,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z722,Z4527,Z722,Z722⟩,⟨(R u93 Z1530 93),(R Z5762 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z6806,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3463⟩,⟨⟨Z1006,(R (R Z4767 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1801,Z6088,Z1801,Z1801⟩,⟨(R Z2650 u60 60),Z7310,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4014 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2070,Z6410,Z2070,Z2070⟩,Z2942⟩,⟨⟨Z465,(R Z4340 u103 103),Z465,Z465⟩,⟨(R u12 Z1419 12),(R Z5383 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2325 109),Z6588,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4594,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),Z5954,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),Z6850,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3528⟩,⟨⟨(R Z1118 u54 54),(R (R Z4800 u8 8) u72 72),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1837,Z6136,Z1837,Z1837⟩,⟨(R u118 Z2762 118),Z7501,(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1175,(R (R Z4821 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1867,Z6200,Z1867,Z1867⟩,⟨(R u118 Z2786 118),Z7582,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4044 u8 8) u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1348,(R (R Z4900 u8 8) u72 72),Z1348,Z1348⟩,⟨(R Z2159 u44 44),Z6458,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2997⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4414,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1485 93),Z5526,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z6666,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3326⟩,⟨⟨Z941,Z4670,Z941,Z941⟩,⟨(R Z1654 u128 128),Z6006,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7010,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1202,(R (R Z4840 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u118 Z1969 118),Z6270,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2834 u103 103),Z7733,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z291,Z4167,Z291,Z291⟩,⟨Z1376,(R Z5313 u84 84),Z1376,Z1376⟩,⟨Z2235,Z6502,Z2235,Z2235⟩,Z3038⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4470,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1502 29),Z5666,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),Z6756,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3385⟩,⟨⟨Z994,(R (R Z4754 u8 8) u72 72),Z994,Z994⟩,⟨Z1750,Z6052,Z1750,Z1750⟩,⟨(R u113 Z2603 113),Z7180,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3996 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1236,(R (R Z4861 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2035,Z6368,Z2035,Z2035⟩,Z2873⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4296 u84 84),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1406,(R Z5342 u84 84),Z1406,Z1406⟩,⟨(R u45 Z2302 45),Z6556,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4547,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1534 93),Z5796,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2498 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3488⟩,⟨⟨Z1042,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1042,Z1042⟩,⟨(R Z1814 u103 103),Z6096,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2654 u60 60),(R (R Z7331 u64 64) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1316,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1316,Z1316⟩,⟨(R (R Z2080 u72 72) u103 103),Z6418,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R Z2968 u60 60)⟩,⟨⟨(R u12 Z475 12),Z4350,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1427 12),(R Z5423 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2330 45),Z6596,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4602,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5964,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3542⟩,⟨⟨(R u118 Z1136 118),(R (R Z4804 u8 8) u72 72),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1848,Z6154,Z1848,Z1848⟩,⟨(R u118 Z2769 118),(R (R Z7511 u64 64) u128 128),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3857,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,(R (R Z4826 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1924,Z6224,Z1924,Z1924⟩,⟨Z2796,(R (R Z7611 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z247,(R Z4126 u84 84),Z247,Z247⟩,⟨Z1354,(R Z5078 u84 84),Z1354,Z1354⟩,⟨Z2182,Z6470,Z2182,Z2182⟩,Z3018⟩,⟨⟨(R u15 Z531 15),Z4426,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1489 93),(R Z5543 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6692,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3333⟩,⟨⟨Z962,Z4679,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6020,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R (R Z7067 u64 64) u128 128),Z2575,Z2575⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1210,(R (R Z4844 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1984,Z6286,Z1984,Z1984⟩,⟨(R Z2838 u103 103),Z7742,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z295 u72 72),Z4187,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1384,(R Z5318 u84 84),Z1384,Z1384⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6520,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3045⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4490,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5707,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6771,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3451⟩,⟨⟨Z998,(R (R Z4758 u8 8) u72 72),Z998,Z998⟩,⟨Z1761,Z6060,Z1761,Z1761⟩,⟨(R u113 Z2613 113),Z7216,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4004 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1251 u72 72),(R (R Z4866 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2044,Z6392,Z2044,Z2044⟩,Z2885⟩,⟨⟨(R u1 Z408 1),(R Z4312 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,(R Z5354 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2316 109),(R (R Z6566 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4558 u103 103),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1554 29),Z5849,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6831,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3496⟩,⟨⟨(R u93 Z1082 93),(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z6106,Z1821,Z1821⟩,⟨(R u124 Z2665 124),Z7354,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3735⟩⟩,⟨⟨⟨Z139,(R (R Z4024 u8 8) u72 72),Z139,Z139⟩,⟨Z1327,(R (R Z4884 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u45 Z2090 45),Z6434,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u124 Z2976 124)⟩,⟨⟨Z502,Z4368,Z502,Z502⟩,⟨(R u124 Z1446 124),Z5447,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2334 45),Z6606,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z904,Z4616,Z904,Z904⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6905,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3550⟩,⟨⟨Z1148,(R (R Z4808 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u108 Z1852 108),(R (R Z6168 u64 64) u128 128),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u118 Z2773 118),Z7527,(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1160,(R (R Z4814 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u108 Z1858 108),Z6184,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u118 Z2778 118),(R (R Z7545 u64 64) u128 128),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4030 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1332,(R (R Z4890 u8 8) u72 72),Z1332,Z1332⟩,⟨(R u109 Z2122 109),Z6444,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z508 u76 76),Z4383,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1472 29),(R Z5473 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2339 45),Z6620,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z929,(R Z4628 u103 103),Z929,Z929⟩,⟨(R (R Z1631 u16 16) u64 64),Z5988,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z6951,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1195,(R (R Z4832 u8 8) u72 72),Z1195,Z1195⟩,⟨(R Z1945 u54 54),Z6244,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2810,(R (R Z7651 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R Z268 u8 8),Z4142,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1359,Z5106,Z1359,Z1359⟩,⟨Z2209,Z6486,Z2209,Z2209⟩,(R u124 Z3029 124)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4444,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1494 93),(R Z5559 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3352⟩,⟨⟨(R Z984 u84 84),Z4707,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1712,Z6032,Z1712,Z1712⟩,⟨(R u49 Z2586 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3985 u8 8) u72 72) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1222 u8 8),(R (R (R Z4851 u8 8) u72 72) u103 103),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1996,Z6354,Z1996,Z1996⟩,⟨Z2850,(R (R Z7786 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z300,(R Z4270 u84 84),Z300,Z300⟩,⟨Z1391,(R Z5329 u84 84),Z1391,Z1391⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6534,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R Z696 u13 13),Z4511,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1527 93),(R Z5753 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6795,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3458⟩,⟨⟨Z1003,(R (R Z4763 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1788,Z6078,Z1788,Z1788⟩,⟨Z2626,Z7257,Z2626,Z2626⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4010 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2056 u8 8),Z6404,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u113 Z2933 113)⟩,⟨⟨Z455,Z4322,Z455,Z455⟩,⟨Z1415,(R Z5378 u84 84),Z1415,Z1415⟩,⟨(R u109 Z2321 109),Z6578,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4588,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5907,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2512 113),Z6842,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3506⟩,⟨⟨Z1101,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1101,Z1101⟩,⟨Z1830,Z6126,Z1830,Z1830⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7490,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1171,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1171,Z1171⟩,⟨(R u108 Z1862 108),Z6192,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u118 Z2783 118),Z7572,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4036 u8 8) u72 72),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1344,(R (R Z4896 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2156,Z6452,Z2156,Z2156⟩,Z2989⟩,⟨⟨Z512,(R Z4392 u103 103),Z512,Z512⟩,⟨(R u29 Z1477 29),Z5512,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z6658,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3319⟩,⟨⟨(R Z933 u84 84),Z4655,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1644 80),Z5996,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2552 113),Z6960,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1199,(R (R Z4837 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1963,Z6258,Z1963,Z1963⟩,⟨Z2822,Z7688,Z2822,Z2822⟩⟩,⟨⟨Z281,(R Z4160 u103 103),Z281,Z281⟩,⟨Z1369,Z5148,Z1369,Z1369⟩,⟨(R u108 Z2223 108),Z6494,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u12 Z568 12),Z4463,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1498 93),Z5610,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6720,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3372⟩,⟨⟨Z991,Z4732,Z991,Z991⟩,⟨Z1735,Z6038,Z1735,Z1735⟩,⟨(R u49 Z2590 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3991 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1227 u8 8),(R (R Z4858 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2031,Z6362,Z2031,Z2031⟩,⟨(R u118 Z2869 118),(R (R Z7817 u64 64) u128 128),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4286 u84 84),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1400,(R Z5336 u84 84),Z1400,Z1400⟩,⟨(R u45 Z2297 45),Z6546,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u15 Z742 15),Z4531,(R u15 Z742 15),(R u15 Z742 15)⟩,⟨(R u93 Z1531 93),(R Z5764 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z6807,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3464⟩,⟨⟨Z1007,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1007,Z1007⟩,⟨Z1811,Z6090,Z1811,Z1811⟩,⟨Z2651,Z7311,Z2651,Z2651⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4015 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1304,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1304,Z1304⟩,⟨Z2073,Z6412,Z2073,Z2073⟩,Z2946⟩,⟨⟨Z466,Z4342,Z466,Z466⟩,⟨(R u12 Z1421 12),(R Z5384 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2326 109),Z6590,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4595,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5956,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2516 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3531⟩,⟨⟨(R Z1119 u54 54),(R (R Z4801 u8 8) u72 72),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1845,Z6138,Z1845,Z1845⟩,⟨(R u118 Z2763 118),Z7502,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1178,(R (R Z4822 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u45 Z1873 45),Z6202,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,(R (R Z7587 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4046 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,(R (R Z4903 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u108 Z2176 108),Z6460,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z2999⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4418,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1486 93),Z5530,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3327⟩,⟨⟨Z957,Z4671,Z957,Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6008,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1203,Z1203⟩,⟨Z1972,Z6278,Z1972,Z1972⟩,⟨Z2835,Z7735,Z2835,Z2835⟩⟩,⟨⟨Z292,Z4168,Z292,Z292⟩,⟨Z1380,(R Z5314 u84 84),Z1380,Z1380⟩,⟨Z2241,Z6510,Z2241,Z2241⟩,Z3042⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4471,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1503 29),(R Z5672 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6763 u64 64) u128 128),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3388⟩,⟨⟨Z995,(R (R Z4755 u8 8) u72 72),Z995,Z995⟩,⟨Z1751,Z6054,Z1751,Z1751⟩,⟨(R u113 Z2604 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3998 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1242,(R (R Z4862 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2036,Z6378,Z2036,Z2036⟩,(R u118 Z2878 118)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4300 u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1407,(R Z5343 u84 84),Z1407,Z1407⟩,⟨(R u45 Z2304 45),Z6558,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3105⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4551,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1535 93),(R Z5819 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2502 49),Z6818,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3489⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,(R (R Z6098 u64 64) u128 128),Z1815,Z1815⟩,⟨(R u124 Z2659 124),Z7332,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1321,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1321,Z1321⟩,⟨(R (R Z2081 u72 72) u103 103),Z6420,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R Z2970 u60 60)⟩,⟨⟨Z478,Z4362,Z478,Z478⟩,⟨(R u12 Z1430 12),Z5433,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2331 45),(R (R Z6598 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3228⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4603,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5966,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2520 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3545⟩,⟨⟨(R u118 Z1137 118),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u108 Z1849 108),Z6156,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u118 Z2770 118),Z7512,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1184,(R (R Z4827 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1925,(R (R Z6230 u64 64) u128 128),Z1925,Z1925⟩,⟨Z2797,(R (R Z7622 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨Z255,Z4130,Z255,Z255⟩,⟨Z1355,(R Z5079 u84 84),Z1355,Z1355⟩,⟨Z2187,Z6472,Z2187,Z2187⟩,(R Z3020 u60 60)⟩,⟨⟨Z554,Z4430,Z554,Z554⟩,⟨(R u93 Z1490 93),Z5546,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2384 45),Z6694,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3335⟩,⟨⟨Z979,Z4687,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6024,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z7082,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3927,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1212,(R (R Z4845 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1987,(R (R Z6290 u64 64) u128 128),Z1987,Z1987⟩,⟨(R Z2839 u103 103),(R (R Z7747 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4254 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1385,(R (R Z5319 u84 84) u103 103),Z1385,Z1385⟩,⟨(R u108 Z2273 108),Z6524,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3051⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4494,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5708,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6773,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3452⟩,⟨⟨Z999,(R (R Z4759 u8 8) u72 72),Z999,Z999⟩,⟨Z1762,Z6062,Z1762,Z1762⟩,⟨(R u113 Z2614 113),Z7227,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4006 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4867 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2047,Z6394,Z2047,Z2047⟩,(R Z2891 u128 128)⟩,⟨⟨(R u1 Z421 1),Z4313,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1411,(R Z5357 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R (R Z6567 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4560 u103 103),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1555 29),Z5852,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6833,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3498⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z6108,Z1822,Z1822⟩,⟨(R u124 Z2671 124),Z7356,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3737⟩⟩,⟨⟨⟨Z141,(R (R Z4025 u8 8) u72 72),Z141,Z141⟩,⟨Z1328,(R (R Z4885 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2107,Z6436,Z2107,Z2107⟩,Z2978⟩,⟨⟨Z503,Z4370,Z503,Z503⟩,⟨(R u124 Z1452 124),Z5453,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2335 45),Z6608,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3237⟩,⟨⟨Z906,Z4618,Z906,Z906⟩,⟨Z1617,Z5980,Z1617,Z1617⟩,⟨(R u49 Z2525 49),Z6918,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3563⟩,⟨⟨Z1149,(R (R Z4809 u8 8) u72 72),Z1149,Z1149⟩,⟨(R u108 Z1853 108),Z6170,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u118 Z2774 118),Z7528,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26644 ok26644)
