import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s22440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13690830883) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 1117010366607048744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395921) (lf 8559919828922833928200) (lf 53331750395921) (lf 53331750395921)) (lf 139104664576213)) (node (node (lf 13490004103) (lf 6641539514444890226704) (lf 13490004103) (lf 13490004103)) (node (lf 103915996881045) (lf 9298167918430513791028) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827019) (lf 1044912086343876620) (lf 1827019) (lf 1827019)) (lf 114852565098911132447113276)) (node (node (lf 12013723795) (lf 138549740404776) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 1130494775330652172) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 90165322760228) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 1400995) (lf 139651667968076) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 16844898360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792233005) (lf 127550328799302) (lf 68726792233005) (lf 68726792233005)) (lf 3514795))) (node (node (node (lf 1204363) (lf 2031811) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 7896071249239915102252) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 74771488768008) (lf 64327403610181) (lf 64327403610181)) (lf 9150688575524852891828)) (node (node (lf 1155085) (lf 6715398548333900709904) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 1117009268706017344) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101305045) (lf 747675608838094862) (lf 15101305045) (lf 15101305045)) (lf 9445881521099197104318)) (node (node (lf 10256777044238822162438) (lf 105564793733166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309039) (lf 137998239318030) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 140748628885542) (lf 16443547813) (lf 16443547813)) (lf 3506479)) (node (node (lf 8412526037914533249156) (lf 8264898036627138740254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 138001863344196) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127393965) (lf 140753863868496) (lf 139104127393965) (lf 139104127393965)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 900815587817930787) (lf 13221568645) (lf 13221568645)) (node (lf 12953444521) (lf 7084369475098456277038) (lf 12953444521) (lf 12953444521)) (node (lf 1761367) (lf 1107960283043332104) (lf 1761367) (lf 1761367)) (lf 136905775308983)) (node (node (lf 9961448974183116652550) (lf 9298023783451228373008) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772813353) (lf 9298167931624653324364) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114603743) (lf 738672806958759958) (lf 17114603743) (lf 17114603743)) (lf 141304224555201)) (node (node (lf 1237141) (lf 16644472884) (lf 1237141) (lf 1237141)) (node (lf 1441187619047702584) (lf 1130537656821645332) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 5369282616) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 8486322024707295297670) (lf 7822320294045380313118) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556839309448) (lf 17181925446) (lf 127556839309448) (lf 127556839309448)) (lf 1958063) (lf 3506557))) (node (node (node (lf 4765048839) (lf 963886881576763476) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 9371900848231422787630) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 747674507715854348) (lf 53332287348809) (lf 53332287348809)) (lf 1153058410315284712)) (node (node (lf 44531361882121) (lf 112160789856286) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548459) (lf 1130494775062216712) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 140747555340310) (lf 876647) (lf 876647)) (lf 3293449)) (node (node (lf 12819095695) (lf 123158187999296) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 91269867438118) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241449) (lf 140753863868472) (lf 15638241449) (lf 15638241449)) (lf 3424597)) (node (node (lf 15637749927) (lf 8264952085320225423400) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629957) (lf 17181925464) (lf 130306960629957) (lf 130306960629957)) (lf 7986913395) (lf 11544059948)))) (node (node (node (node (lf 155659) (lf 14228414548) (lf 155659) (lf 155659)) (node (lf 11068316684945203691532) (lf 6715398563727063498796) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1513262256791060496) (lf 8559928836122088685576) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 139104933028053)) (node (node (lf 11342585993) (lf 7527028265980833103888) (lf 11342585993) (lf 11342585993)) (node (lf 1098981675319574692) (lf 9298023804341949300790) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056403) (lf 1153049057351761932) (lf 2056403) (lf 2056403)) (lf 9445872513899808129212)) (node (node (lf 12147925139) (lf 100067101294636) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 85221547048972) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 1044925280483409956) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 55528357437477) (lf 138552693194836) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736542807803314182) (lf 10402594872) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726061) (lf 135247849717830) (lf 15906726061) (lf 15906726061)) (lf 3228003))) (node (node (node (lf 1089541) (lf 17046683715) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852390) (lf 8265042159511796252716) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400632852) (lf 882780298453483528) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69826975260759)) (node (node (lf 112711552835723) (lf 9371729694952907980816) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730988573316399126) (lf 1135043458425126976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353237) (lf 9076545759876487626766) (lf 16980353237) (lf 16980353237)) (lf 141304359002337)) (node (node (lf 10671546503) (lf 117659421818926) (lf 10671546503) (lf 10671546503)) (node (lf 8523341871) (lf 140754333843470) (lf 8523341871) (lf 8523341871)) (node (lf 7449944167) (lf 140748629082150) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 25841275035655) (lf 9297933719155262193694) (lf 25841275035655) (lf 25841275035655)) (node (lf 57730333745221) (lf 140754334285892) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438291503) (lf 140753863868504) (lf 69826438291503) (lf 69826438291503)) (lf 3162487))) (node (node (node (lf 13221666949) (lf 864790095440904244) (lf 13221666949) (lf 13221666949)) (node (lf 12953428137) (lf 9371765740242601426990) (lf 12953428137) (lf 12953428137)) (node (lf 65426781003799) (lf 140746615881736) (lf 65426781003799) (lf 65426781003799)) (lf 140204310323383)) (node (node (lf 96217938911371) (lf 1117009265484791824) (lf 96217938911371) (lf 96217938911371)) (node (lf 1405154423445291048) (lf 1117015867118059604) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 2089183) (lf 82468070162454) (lf 2089183) (lf 2089183)) (lf 3187075)) (node (node (lf 10067542152) (lf 109963377180726) (lf 10067542152) (lf 10067542152)) (node (lf 175926223028280) (lf 85222217941014) (lf 175926223028280) (lf 175926223028280)) (node (lf 1621353597059760200) (lf 5906235448) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3195205)) (node (node (lf 57727112241189) (lf 9298113863140357341214) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 138004547862608) (lf 15772262603) (lf 15772262603)) (lf 140203773452463) (lf 3408255))) (node (node (node (lf 10134610055) (lf 95667175669776) (lf 10134610055) (lf 10134610055)) (node (lf 16308953267) (lf 9371954891426951331886) (lf 16308953267) (lf 16308953267)) (node (lf 778333) (lf 882782497342423052) (lf 778333) (lf 778333)) (lf 140754200477928)) (node (node (lf 1225023080250834952) (lf 16644292638) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1564843) (lf 1130511267736879112) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 9076843001849941131286) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 1581215) (lf 112163608428616) (lf 1581215) (lf 1581215)) (node (lf 97926681115941660810297348) (lf 137999850012710) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9150634525732254580904) (lf 1098986069003124804) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490135)) (node (node (lf 128104447385737) (lf 8265006128515753967656) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062962225558880396) (lf 1130537662458789992) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577880275) (lf 12080021539)))) (node (node (node (node (lf 1138821) (lf 14362001475) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856010252) (lf 9297969755648862617644) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430150867) (lf 738665111048454152) (lf 14430150867) (lf 14430150867)) (lf 136905641074869)) (node (node (lf 2885804043) (lf 6715389541134645952528) (lf 2885804043) (lf 2885804043)) (node (lf 1098981675319459988) (lf 9371909859828724056118) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956932425629850) (lf 6124994650483552600078) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544902398014)) (node (node (lf 14295670933) (lf 116559775957036) (lf 14295670933) (lf 14295670933)) (node (lf 16980091061) (lf 1130531059214909452) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 140748494864420) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 88255274414891845003001860) (lf 138552827412566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964805) (lf 129752774836280) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484325) (lf 135247849783366) (lf 16980484325) (lf 16980484325)) (lf 3211625))) (node (node (node (lf 4630585349) (lf 900827139132686376) (lf 4630585349) (lf 4630585349)) (node (lf 11745419407) (lf 8265096202707324796972) (lf 11745419407) (lf 11745419407)) (node (lf 134705007206549) (lf 1153029265873731592) (lf 134705007206549) (lf 134705007206549)) (lf 140204444672243)) (node (node (lf 918813498284261508) (lf 9297969740255699828752) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015642742935) (lf 9298077857433082495048) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338135) (lf 1044913185855307790) (lf 6510338135) (lf 6510338135)) (lf 141304358969537)) (node (node (lf 14429642887) (lf 139649654702126) (lf 14429642887) (lf 14429642887)) (node (lf 17114341567) (lf 85222083723284) (lf 17114341567) (lf 17114341567)) (node (lf 7986864231) (lf 1153051258119880742) (lf 7986864231) (lf 7986864231)) (lf 3391803)) (node (node (lf 88859811120682653817520134) (lf 8264925058224903012382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 10402594886) (lf 48933703852041) (lf 48933703852041)) (lf 17114718443) (lf 3449251))) (node (node (node (lf 1006706695) (lf 900819991971561526) (lf 1006706695) (lf 1006706695)) (node (lf 1581225) (lf 9371810776238875213870) (lf 1581225) (lf 1581225)) (node (lf 135254830145746) (lf 639588116658765836) (lf 135254830145746) (lf 135254830145746)) (lf 9372063017957968232630)) (node (node (lf 10671480967) (lf 9372080975723843518480) (lf 10671480967) (lf 10671480967)) (node (lf 499739) (lf 9372081019704308629600) (lf 499739) (lf 499739)) (node (lf 12986944728738600517712) (lf 882787996242837526) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326211)) (node (node (lf 1269907) (lf 123157516910646) (lf 1269907) (lf 1269907)) (node (lf 2105537) (lf 90170355810340) (lf 2105537) (lf 2105537)) (node (lf 1621353597059530792) (lf 127550328864824) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3260743)) (node (node (lf 31338833158153) (lf 9371954882630858309662) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 17181925456) (lf 15772246155) (lf 15772246155)) (lf 17248936169) (lf 3539327))) (node (node (node (lf 22541129293831) (lf 109960827043856) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339638579237) (lf 9298023803242437673012) (lf 31339638579237) (lf 31339638579237)) (node (lf 778267) (lf 1062926485121597452) (lf 778267) (lf 778267)) (lf 2072827)) (node (node (lf 1187983) (lf 95668786282536) (lf 1187983) (lf 1187983)) (node (lf 1466523) (lf 137997836812296) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 8560036937906308562980) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 1843393) (lf 16644636744) (lf 1843393) (lf 1843393)) (node (lf 117111478853765) (lf 1062940781927301158) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726059) (lf 1044942872669454404) (lf 15906726059) (lf 15906726059)) (lf 3359067)) (node (node (lf 3020251147) (lf 8265042157312772997160) (lf 3020251147) (lf 3020251147)) (node (lf 15973728458) (lf 140754334629998) (lf 15973728458) (lf 15973728458)) (lf 68727329415253) (lf 12214362166)))) (node (node (node (node (lf 1138823) (lf 15033983072) (lf 1138823) (lf 1138823)) (node (lf 15906218149) (lf 1116992774689177644) (lf 15906218149) (lf 15906218149)) (node (lf 14430134419) (lf 8560036922513145774088) (lf 14430134419) (lf 14430134419)) (lf 134705544077493)) (node (node (lf 13624254603) (lf 1116987275251908624) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508519) (lf 8265042170506912530496) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389402717) (lf 8560027918612425900046) (lf 8389402717) (lf 8389402717)) (lf 140204310257855)) (node (node (lf 47830836371463) (lf 138550008840236) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362592311) (lf 140754333827084) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 1153051257985663012) (lf 16443613413) (lf 16443613413)) (lf 3440941)) (node (node (lf 125906229502117) (lf 139653010145376) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 17180876856) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980484269) (lf 127550328864848) (lf 16980484269) (lf 16980484269)) (lf 3244397))) (node (node (node (lf 4630814725) (lf 963877533915988008) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 9298167914032467279916) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 1107960283043250184) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204444672215)) (node (node (lf 1171471) (lf 1116992772810129424) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 1117009269511323724) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376054815) (lf 1153049057485979662) (lf 6376054815) (lf 6376054815)) (lf 141304224751841)) (node (node (lf 100615985488007) (lf 112162266251316) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819226783) (lf 1044920335634071572) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 1044942872669356088) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 6715398561535624495238) (lf 8264952079822667284510) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15570903236) (lf 138004547862598) (lf 15570903236) (lf 15570903236)) (lf 1958119) (lf 3391869))) (node (node (node (lf 1543626759) (lf 918844288233209928) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 8265042160611307880494) (lf 1466419) (lf 1466419)) (node (lf 135254830145686) (lf 738667308461096972) (lf 135254830145686) (lf 135254830145686)) (lf 141303956300021)) (node (node (lf 1187857) (lf 98966650126366) (lf 1187857) (lf 1187857)) (node (lf 417835) (lf 1130480481410842632) (lf 417835) (lf 417835)) (node (lf 1585320401457315920) (lf 1044917583901933590) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567)) (node (node (lf 10551960982613777399830) (lf 109964048269376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 680003) (lf 90170356072484) (lf 680003) (lf 680003)) (node (lf 15638257833) (lf 1099005860212703288) (lf 15638257833) (lf 15638257833)) (lf 3293515)) (node (node (lf 10920724715757726105608) (lf 7084333443002902364200) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59928820162629) (lf 138004547862616) (lf 59928820162629) (lf 59928820162629)) (lf 1941737) (lf 136350381768720))) (node (node (node (lf 9740205152082650513412) (lf 123154966773776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93089501971846011145191444) (lf 9371864822732938641460) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810635) (lf 76971183226892) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 1187977) (lf 112161460944936) (lf 1187977) (lf 1187977)) (node (lf 2056347) (lf 1130533257969762312) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 1044925280483213348) (lf 1990891) (lf 1990891)) (lf 3326231)) (node (node (lf 352291) (lf 117661435084876) (lf 352291) (lf 352291)) (node (lf 125907840311429) (lf 1130538757541249062) (lf 125907840311429) (lf 125907840311429)) (node (lf 68726792478797) (lf 1098986069003272260) (lf 68726792478797) (lf 68726792478797)) (lf 3375457)) (node (node (lf 15772000427) (lf 1117004869048827944) (lf 15772000427) (lf 15772000427)) (node (lf 15973728398) (lf 630578718380752904) (lf 15973728398) (lf 15973728398)) (lf 13724904574675183108148) (lf 13422362659))))) (node (node (node (node (node (lf 155653) (lf 13691543628) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1117015864165269544) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 6051171642093026263048) (lf 53331750363153) (lf 53331750363153)) (lf 139104664576181)) (node (node (lf 9731907717) (lf 7526983229984559317008) (lf 9731907717) (lf 9731907717)) (node (lf 134702859460773) (lf 7527136373262611120182) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056415) (lf 140746884251660) (lf 2056415) (lf 2056415)) (lf 9445872513900345131228)) (node (node (lf 7748434236364146507923) (lf 139649252048936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 76969572261900) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 90165859631140) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 1466531) (lf 117661971955796) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 5369167899) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429720636300764741676) (lf 129749620490310) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3539297))) (node (node (node (lf 1335435) (lf 16912769148) (lf 1335435) (lf 1335435)) (node (lf 61026049810447) (lf 8265006130714777223212) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933972254741) (lf 1044909887320424456) (lf 48933972254741) (lf 48933972254741)) (lf 9298262528114529304756)) (node (node (lf 24740152582155) (lf 7527055287578597376016) (lf 24740152582155) (lf 24740152582155)) (node (lf 65424633159703) (lf 1117010368217661504) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305037) (lf 747675609374965774) (lf 15101305037) (lf 15101305037)) (lf 9408965512754617893054)) (node (node (lf 10256777044239291965446) (lf 109962840309806) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309023) (lf 85221681266702) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 1153029267886997542) (lf 15369543845) (lf 15369543845)) (lf 3391797)) (node (node (lf 8412526040113556504708) (lf 6420241643651337650206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 1044942876092203076) (lf 48933703852101) (lf 48933703852101)) (node (lf 9298226494919463764140) (lf 1108013059601662040) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 1135002774548742190) (lf 11074117765) (lf 11074117765)) (node (lf 1433769) (lf 7822239238048180518958) (lf 1433769) (lf 1433769)) (node (lf 65426915254343) (lf 140746615816200) (lf 65426915254343) (lf 65426915254343)) (lf 140204310421719)) (node (node (lf 9731956875) (lf 7527172381168909221904) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558569) (lf 9371954907919625748556) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 738672807629848598) (lf 1827031) (lf 1827031)) (lf 17249018081)) (node (node (lf 10134659209) (lf 138550545711156) (lf 10134659209) (lf 10134659209)) (node (lf 1441187619047702584) (lf 1130538756333289492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781927) (lf 5906153528) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 1384489) (lf 8265060166213724373022) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 16845045840) (lf 1663051) (lf 1663051)) (lf 17114718443) (lf 3539325))) (node (node (node (lf 9597689991) (lf 86871082516496) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 8265105211006091182126) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 747674509326467084) (lf 53332287332425) (lf 53332287332425)) (lf 1153058410315284712)) (node (node (lf 1224988445433233416) (lf 116558836432926) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1548443) (lf 85221278416904) (lf 1548443) (lf 1548443)) (node (lf 942187) (lf 1044917583902081046) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 14966841503) (lf 16644571200) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 137999849816102) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712016073) (lf 107757508804676) (lf 16712016073) (lf 16712016073)) (lf 3359063)) (node (node (lf 128104447402121) (lf 7379517376979811090472) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 1062977065811017832) (lf 130305886822541) (lf 130305886822541)) (lf 7986896947) (lf 11677319203)))) (node (node (node (node (lf 286739) (lf 14227767363) (lf 286739) (lf 286739)) (node (lf 11068532865973856059428) (lf 9371729710346070769708) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1513262256791027728) (lf 1152999579059339272) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 139104933028021)) (node (node (lf 13490069641) (lf 1116985076228620304) (lf 13490069641) (lf 13490069641)) (node (lf 1098981675319574676) (lf 9298059833138968330294) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728667) (lf 1153051256375050252) (lf 1728667) (lf 1728667)) (lf 9335178535360133824700)) (node (node (lf 14295408787) (lf 105564659515436) (lf 14295408787) (lf 14295408787)) (node (lf 12953559221) (lf 137998105182220) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 1062939679261327396) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 29140078338053) (lf 139652204838996) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821732469624815622) (lf 127550328602651) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639757) (lf 17180524614) (lf 139104127639757) (lf 139104127639757)) (lf 3309923))) (node (node (node (lf 872488965) (lf 774711505823563816) (lf 872488965) (lf 872488965)) (node (lf 11142328842320922066958) (lf 9371846803936382615596) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134704470319301) (lf 882780299124572168) (lf 134704470319301) (lf 134704470319301)) (lf 69826975162455)) (node (node (lf 112709673787525) (lf 7084360451406527102992) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 1144050657679884352) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353229) (lf 882783596854050830) (lf 16980353229) (lf 16980353229)) (lf 141304359002305)) (node (node (lf 12282224791) (lf 123156980039726) (lf 12282224791) (lf 12282224791)) (node (lf 8523341855) (lf 1130485979774369812) (lf 8523341855) (lf 8523341855)) (node (lf 7986815079) (lf 140748629147686) (lf 7986815079) (lf 7986815079)) (lf 3178809)) (node (node (lf 56628003282983) (lf 6715398556030482104350) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166948361) (lf 5369282587) (lf 48933166948361) (lf 48933166948361)) (lf 1648378493627318318) (lf 3211639))) (node (node (node (lf 13221798021) (lf 900818892459933748) (lf 13221798021) (lf 13221798021)) (node (lf 1417385) (lf 7822284274044454305838) (lf 1417385) (lf 1417385)) (node (lf 65426780905495) (lf 8707908112678497615880) (lf 65426780905495) (lf 65426780905495)) (lf 140204310192311)) (node (node (lf 10671480971) (lf 9298113855443775946768) (lf 10671480971) (lf 10671480971)) (node (lf 1405158271937314856) (lf 1135043459767304276) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1826975) (lf 82469278122006) (lf 1826975) (lf 1826975)) (lf 3219847)) (node (node (lf 1269787) (lf 112162400469046) (lf 1269787) (lf 1269787)) (node (lf 175926223011896) (lf 1062934734277804054) (lf 175926223011896) (lf 175926223011896)) (node (lf 1621353597059760168) (lf 127550328799288) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3227973)) (node (node (lf 31338833174537) (lf 9371900839435329765406) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 138004682096720) (lf 13758980235) (lf 13758980235)) (lf 17114718383) (lf 3441023))) (node (node (node (lf 11208351879) (lf 98965710602256) (lf 11208351879) (lf 11208351879)) (node (lf 16308920467) (lf 8264961099116549947444) (lf 16308920467) (lf 16308920467)) (node (lf 1007709) (lf 76970512023564) (lf 1007709) (lf 1007709)) (lf 140754200461544)) (node (node (lf 79724190736521) (lf 138549069316126) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564827) (lf 137997836664840) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 9076897045045469675542) (lf 1990885) (lf 1990885)) (lf 3408145)) (node (node (lf 1843359) (lf 116561655005256) (lf 1843359) (lf 1843359)) (node (lf 117111747322053) (lf 137999850078246) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449976939) (lf 1107993268392083524) (lf 7449976939) (lf 7449976939)) (lf 3178841)) (node (node (lf 15637749897) (lf 7527172394363048755240) (lf 15637749897) (lf 15637749897)) (node (lf 1062970472097464460) (lf 140754334580840) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577880243) (lf 12080930868)))) (node (node (node (node (lf 1204357) (lf 15033172003) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 7084369473998944649260) (lf 11611234469) (lf 11611234469)) (node (lf 16309199059) (lf 8560027915313891016712) (lf 16309199059) (lf 16309199059)) (lf 139104664461525)) (node (node (lf 5033287691) (lf 7084324422609508073488) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 1117015865104793654) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 6125057700878335901710) (lf 1810525) (lf 1810525)) (lf 14093884496544365527102)) (node (node (lf 117110136283269) (lf 117659287601196) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091053) (lf 1062934733606715404) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 1107975676206186532) (lf 16443580645) (lf 16443580645)) (lf 3457321)) (node (node (lf 99517413531813) (lf 139652339056726) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 138004547862584) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676941) (lf 17180590150) (lf 15906676941) (lf 15906676941)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 918826693899681832) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 9371900847131911159852) (lf 16040452263) (lf 16040452263)) (node (lf 134704470204565) (lf 74772159971336) (lf 134704470204565) (lf 134704470204565)) (lf 136905775538391)) (node (node (lf 7527046280383705464964) (lf 9371756716550672252944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135801968320663) (lf 9371864833728054919240) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620447) (lf 1062927584633225230) (lf 8523620447) (lf 8523620447)) (lf 17249067233)) (node (node (lf 14429905047) (lf 100067638165556) (lf 14429905047) (lf 14429905047)) (node (lf 12819292335) (lf 137998641856532) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 107756837699640) (lf 7986798663) (lf 7986798663)) (lf 3473723)) (node (node (lf 100617059377319) (lf 9371729702649489375262) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 16845045830) (lf 57729796874249) (lf 57729796874249)) (lf 1958123) (lf 3187075))) (node (node (node (lf 1543577607) (lf 1135007172595253302) (lf 1543577607) (lf 1543577607)) (node (lf 1384593) (lf 7527172397661583638574) (lf 1384593) (lf 1384593)) (node (lf 122060220809366) (lf 666609716033650700) (lf 122060220809366) (lf 122060220809366)) (lf 9150697582724241866934)) (node (node (lf 11745222791) (lf 92369580261406) (lf 11745222791) (lf 11745222791)) (node (lf 516147) (lf 1144052860461236348) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 9076680872263355498518) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3416479)) (node (node (lf 1269899) (lf 16644489270) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 882795697320525860) (lf 565315) (lf 565315)) (node (lf 1621353596925313064) (lf 135247849783352) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3293511)) (node (node (lf 57728185999397) (lf 1144050655398182942) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 127553751547992) (lf 1679437) (lf 1679437)) (lf 1958121) (lf 10939924496))) (node (node (node (lf 40133315338247) (lf 112159850332176) (lf 40133315338247) (lf 40133315338247)) (node (lf 64324987412517) (lf 1117002670830846004) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608356753915930) (lf 140746884055052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089211)) (node (node (lf 9731940489) (lf 100066832859176) (lf 9731940489) (lf 9731940489)) (node (lf 2056371) (lf 1044920334828765192) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 1153012775078117412) (lf 1990887) (lf 1990887)) (lf 3195157)) (node (node (lf 123158188507280) (lf 138551887888456) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907571875973) (lf 1130533259983028262) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772246187) (lf 1098986069003206724) (lf 15772246187) (lf 15772246187)) (lf 3391835)) (node (node (lf 7181017131) (lf 9298059825442386935848) (lf 7181017131) (lf 7181017131)) (node (lf 14899822734) (lf 140754334679156) (lf 14899822734) (lf 14899822734)) (lf 68727329415221) (lf 12885426211)))) (node (node (node (node (lf 1204359) (lf 2031651) (lf 1204359) (lf 1204359)) (node (lf 15906218125) (lf 9297978762848117375020) (lf 15906218125) (lf 15906218125)) (node (lf 16309182611) (lf 8707610875103090622472) (lf 16309182611) (lf 16309182611)) (lf 9298276040563618513108)) (node (node (lf 11476787339) (lf 9297933711458680799248) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508503) (lf 1117002671636152384) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820749) (lf 9076536752677232869390) (lf 6241820749) (lf 6241820749)) (lf 9445881521099734106334)) (node (node (lf 47832447049751) (lf 139649520484396) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 1130494775464869902) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 882796790993584166) (lf 15906676933) (lf 15906676933)) (lf 3457325)) (node (node (lf 6641602578041397330052) (lf 16913465468) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453641) (lf 17181925432) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 134148203937872) (lf 15906480301) (lf 15906480301)) (lf 3162479))) (node (node (node (lf 9463472261) (lf 1008898686447255592) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 9371954890327439704108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 140746615734280) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204444672183)) (node (node (lf 17043571204107) (lf 7527136352371890192400) (lf 17043571204107) (lf 17043571204107)) (node (lf 1107986125593821334) (lf 9298113888429124780108) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523603999) (lf 738671708118220820) (lf 8523603999) (lf 8523603999)) (lf 141304224751809)) (node (node (lf 118208171532423) (lf 116560312827956) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325167) (lf 1130531059751780372) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 1098986069003108408) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 8486322024707362447522) (lf 7822284265248361283614) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490487432) (lf 138004682096710) (lf 13490487432) (lf 13490487432)) (lf 16040911023) (lf 3416479))) (node (node (node (lf 4764852231) (lf 1008916278633300040) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 9371846805035894243374) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 738667310071709708) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905775554793)) (node (node (lf 9346855575561) (lf 100066161770526) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558540946620442) (lf 698136016694919176) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401323098192) (lf 1098960780235685910) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3383707)) (node (node (lf 10551960982613777399822) (lf 112163071557696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 1044925283906158628) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 140753058463800) (lf 136904835915977) (lf 136904835915977)) (lf 3178833)) (node (node (lf 10920940896786378440740) (lf 7822203205952626606120) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535388872717) (lf 138005084799064) (lf 44535388872717) (lf 44535388872717)) (lf 2105581) (lf 10940039198))) (node (node (node (lf 9740205152083120300038) (lf 16644177936) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93091568025198314593337380) (lf 1117009267900710964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056413) (lf 76971720097804) (lf 2056413) (lf 2056413)) (lf 14020088513050675347516)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150015983770) (lf 140754333794312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 1062939679261130788) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 417827) (lf 123158993305676) (lf 417827) (lf 417827)) (node (lf 125908377182341) (lf 140754334040102) (lf 125908377182341) (lf 125908377182341)) (node (lf 68726792478765) (lf 1107993268392230980) (lf 68726792478765) (lf 68726792478765)) (lf 3408225)) (node (node (lf 11745452171) (lf 8265096200508301541416) (lf 11745452171) (lf 11745452171)) (node (lf 130856783528078) (lf 630578719320277000) (lf 130856783528078) (lf 130856783528078)) (lf 139104933028083) (lf 13423108168))))) (node (node (node (node (node (lf 155655) (lf 13690830915) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 9298167911833444024360) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513262256791060552) (lf 6124958618387998687240) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 134706483601589)) (node (node (lf 11342520453) (lf 1116979578670399504) (lf 11342520453) (lf 11342520453)) (node (lf 134702322458773) (lf 8265006136212335362102) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 1044912086343942156) (lf 1826971) (lf 1826971)) (lf 9445872513900345131196)) (node (node (lf 1220629) (lf 95669054717996) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 1130511268005314572) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 1107975676206039076) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 16844980280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980484331) (lf 130849266335814) (lf 16980484331) (lf 16980484331)) (lf 3162467))) (node (node (node (lf 1597579) (lf 16912449603) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 9371810775139363586092) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610133) (lf 1062924286098341896) (lf 64327403610133) (lf 64327403610133)) (lf 9298276040562678857908)) (node (node (lf 24740152582149) (lf 7822203192758487072784) (lf 24740152582149) (lf 24740152582149)) (node (lf 93696104730989123407855654) (lf 1117015865775882304) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980386013) (lf 8560036925811680657422) (lf 16980386013) (lf 16980386013)) (lf 141304359002361)) (node (node (lf 10671546515) (lf 112161863598126) (lf 10671546515) (lf 10671546515)) (node (lf 8523341879) (lf 1062934733740933134) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041038983332) (lf 91264834388006) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424565)) (node (node (lf 1368103) (lf 8264916051025648255006) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1130531062973005892) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 140753058463832) (lf 1957999) (lf 1957999)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1144009973803499566) (lf 13221601413) (lf 13221601413)) (node (lf 1581231) (lf 7896026214343152943150) (lf 1581231) (lf 1581231)) (node (lf 48934106488855) (lf 1044909887320686600) (lf 48934106488855) (lf 48934106488855)) (lf 140204310421687)) (node (node (lf 9731956871) (lf 7822338300747308433424) (lf 9731956871) (lf 9731956871)) (node (lf 35737953542185) (lf 1144050658485190732) (lf 35737953542185) (lf 35737953542185)) (node (lf 17114587351) (lf 738672808166719510) (lf 17114587351) (lf 17114587351)) (lf 17249018049)) (node (node (lf 1237129) (lf 139650057355316) (lf 1237129) (lf 1237129)) (node (lf 1441187619047702584) (lf 140754333892628) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1108016365787996326) (lf 127550328717368) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3547567)) (node (node (lf 31338833174565) (lf 1117004868377739294) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328511995280900106) (lf 138004279394384) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 140203773485231) (lf 3359103))) (node (node (node (lf 10134560903) (lf 92368640737296) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 1117015864567922734) (lf 16308936883) (lf 16308936883)) (node (lf 1549287205854937160) (lf 8560036924712169029644) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 140754200477940)) (node (node (lf 1225023080250851340) (lf 117658348077086) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 2056381) (lf 137997836550152) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 1098960780235833366) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162383)) (node (node (lf 8191210140077751713934) (lf 138551351017536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412128261) (lf 1130511269750145062) (lf 46734412128261) (lf 46734412128261)) (node (lf 16712016041) (lf 107758045675588) (lf 16712016041) (lf 16712016041)) (lf 3408215)) (node (node (lf 11342749833) (lf 8264961092519480180776) (lf 11342749833) (lf 11342749833)) (node (lf 1062970472097464516) (lf 1130533264412213352) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577896691) (lf 11678277678)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362001443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 7084360466799689891884) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632368042000) (lf 6125057697579801018376) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 136905641205973)) (node (node (lf 13490266249) (lf 9371702673355143708688) (lf 13490266249) (lf 13490266249)) (node (lf 1098977826827436180) (lf 1117004869988352054) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 6124985643284297842702) (lf 2056395) (lf 2056395)) (lf 2089087)) (node (node (lf 12147925125) (lf 109962706092076) (lf 12147925125) (lf 12147925125)) (node (lf 16980123837) (lf 85221547114508) (lf 16980123837) (lf 16980123837)) (node (lf 7315693637) (lf 1098968476817162276) (lf 7315693637) (lf 7315693637)) (lf 3260711)) (node (node (lf 55528894341157) (lf 123159664394326) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 127553751547960) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 127550328864838) (lf 139104127639725) (lf 139104127639725)) (lf 3342691))) (node (node (node (lf 1409359877) (lf 864783498371137576) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 8265060173910305767468) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134704470319253) (lf 882780299661443080) (lf 134704470319253) (lf 134704470319253)) (lf 69826975031351)) (node (node (lf 112711552835717) (lf 7379508356586416799760) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418983) (lf 8265060189303468556360) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232471756) (lf 78070694739982) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17249067257)) (node (node (lf 14429708439) (lf 16644423726) (lf 14429708439) (lf 14429708439)) (node (lf 12953575607) (lf 738675560972320788) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 8707908129171172032550) (lf 7047274567) (lf 7047274567)) (lf 3211577)) (node (node (lf 56628540203047) (lf 7084333437505344225310) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 10402529350) (lf 57729259970569) (lf 57729259970569)) (lf 1648386740300103726) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 954870335466537012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1581229) (lf 7896071250339426730030) (lf 1581229) (lf 1581229)) (node (lf 103367511432038939215151174) (lf 1153049057083326472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9372063017957968363734)) (node (node (lf 11745222795) (lf 9371900831738748370960) (lf 11745222795) (lf 11745222795)) (node (lf 516157) (lf 1144050659022061652) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 1107967979624529942) (lf 17114587295) (lf 17114587295)) (lf 3285391)) (node (node (lf 253979) (lf 116560447045686) (lf 253979) (lf 253979)) (node (lf 1581247) (lf 140754333909014) (lf 1581247) (lf 1581247)) (node (lf 13282128667113555558440) (lf 134148203872312) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162439)) (node (node (lf 57728185999399) (lf 9371909846634584522782) (lf 57728185999399) (lf 57728185999399)) (node (lf 1925323) (lf 138005084799056) (lf 1925323) (lf 1925323)) (lf 17248936173) (lf 3473791))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 8265006135112823734324) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761883) (lf 76971183112204) (lf 761883) (lf 761883)) (lf 1024123)) (node (node (lf 9731956877) (lf 139648580960286) (lf 9731956877) (lf 9731956877)) (node (lf 2056383) (lf 85221278613512) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 747687701855387684) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 1581201) (lf 117661166649416) (lf 1581201) (lf 1581201)) (node (lf 125907840344261) (lf 1044926383417786406) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040960235) (lf 140750642266180) (lf 16040960235) (lf 16040960235)) (lf 3211609)) (node (node (lf 1044928033423917192) (lf 7822320299542938452008) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 1130537662727225452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224480056519836713138) (lf 12080144436)))) (node (node (node (node (lf 1335429) (lf 15033720928) (lf 1335429) (lf 1335429)) (node (lf 12684992677) (lf 7822239236948668891180) (lf 12684992677) (lf 12684992677)) (node (lf 14295916691) (lf 1153011673687425032) (lf 14295916691) (lf 14295916691)) (lf 139104664461493)) (node (node (lf 9597722763) (lf 7379472327789397770256) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 9298167919530025418806) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321749) (lf 738668407972724750) (lf 6510321749) (lf 6510321749)) (lf 115457101795695841518534718)) (node (node (lf 954862087049461892) (lf 123156845821996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1135012671898681516) (lf 1130533258238197772) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15638241477) (lf 140748494929956) (lf 15638241477) (lf 15638241477)) (lf 3375405)) (node (node (lf 99517145063557) (lf 16644833376) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 130852286480440) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 1108013059601662022) (lf 15906676909) (lf 15906676909)) (lf 3342697))) (node (node (node (lf 2483200005) (lf 918841537642201128) (lf 2483200005) (lf 2483200005)) (node (lf 16040452239) (lf 9371909854331165917228) (lf 16040452239) (lf 16040452239)) (node (lf 1098999269653364932) (lf 74772696842248) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775538359)) (node (node (lf 918828891648401546) (lf 7379517363785671557136) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 855784546461073558) (lf 9298167929425630068808) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338079) (lf 140747018272782) (lf 6510338079) (lf 6510338079)) (lf 17249067201)) (node (node (lf 100615985488019) (lf 105565196386356) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 137998642053140) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 107757508788280) (lf 7986798631) (lf 7986798631)) (lf 3506491)) (node (node (lf 100617059360903) (lf 7084360459103108497438) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 138004279394374) (lf 57730333745161) (lf 57730333745161)) (lf 16040943791) (lf 3219847))) (node (node (node (lf 2617319431) (lf 1135012670153392192) (lf 2617319431) (lf 2617319431)) (node (lf 1581201) (lf 7822320302841473335342) (lf 1581201) (lf 1581201)) (node (lf 1108007568553951382) (lf 675616915288408076) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9372063017957162926262)) (node (node (lf 11745353871) (lf 94568603549726) (lf 11745353871) (lf 11745353871)) (node (lf 516139) (lf 129752774959212) (lf 516139) (lf 516139)) (node (lf 1585320401457348696) (lf 82468741365782) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3449251)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 90170355925028) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 17180590136) (lf 16712016103) (lf 16712016103)) (lf 3342663)) (node (node (lf 57727112224777) (lf 7379472340983537303592) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162635) (lf 138004279394392) (lf 59928820162635) (lf 59928820162635)) (lf 2105583) (lf 9664225296))) (node (node (node (lf 40134926016521) (lf 116557896908816) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339638464533) (lf 9371846808334429126708) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827037) (lf 882782498684698636) (lf 1827037) (lf 1827037)) (lf 2056435)) (node (node (lf 9731940489) (lf 105564391079976) (lf 9731940489) (lf 9731940489)) (node (lf 1400987) (lf 1130531058946473992) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 90164651556900) (lf 1892547) (lf 1892547)) (lf 3162391)) (node (node (lf 303139) (lf 139651399532616) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 1130534359494672422) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224444023324234301610) (lf 140750642348100) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539291)) (node (node (lf 11745468587) (lf 7822338313941447966760) (lf 11745468587) (lf 11745468587)) (node (lf 15973564558) (lf 140754334695542) (lf 15973564558) (lf 15973564558)) (lf 68727329300533) (lf 12886237248)))) (node (node (node (node (lf 1335431) (lf 2031779) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 7379562415175108132908) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1153012773199069192) (lf 1744981) (lf 1744981)) (lf 9298276040563618513076)) (node (node (lf 13624270987) (lf 9371720687753653223440) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 7822338327135587500096) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369941) (lf 747675607227482126) (lf 8389369941) (lf 8389369941)) (lf 9445881521099734106302)) (node (node (lf 10256777031044682629126) (lf 98967723868206) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592287) (lf 137998239203342) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 1044926379994841126) (lf 15906676901) (lf 15906676901)) (lf 3359023)) (node (node (lf 8412526040113757855906) (lf 17047683198) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745223) (lf 138001863196740) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590605) (lf 135247849783376) (lf 139104127590605) (lf 139104127590605)) (lf 3211631))) (node (node (node (lf 10000343173) (lf 1144006675268616232) (lf 10000343173) (lf 10000343173)) (node (lf 11745468585) (lf 1144050656337707052) (lf 11745468585) (lf 11745468585)) (node (lf 9003002017000365523092) (lf 74772696924168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905775440087)) (node (node (lf 25840603766799) (lf 7822284257551779889168) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974220062870) (lf 9371900864724097204300) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321431) (lf 81369229738004) (lf 15101321431) (lf 15101321431)) (lf 17249050849)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325151) (lf 1130533258775068692) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 1107993268392067128) (lf 15638257831) (lf 15638257831)) (lf 3440961)) (node (node (lf 8486285992611741450374) (lf 8265006123018195828766) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556839309448) (lf 138005219033158) (lf 127556839309448) (lf 127556839309448)) (lf 2089199) (lf 3441021))) (node (node (node (lf 2617434119) (lf 954875284275494988) (lf 2617434119) (lf 2617434119)) (node (lf 3557187603) (lf 9371864819434403758126) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348821) (lf 738667310608580620) (lf 53332287348821) (lf 53332287348821)) (lf 141303956300009)) (node (node (lf 44531361898509) (lf 105563719991326) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564861) (lf 738675560167014408) (lf 1564861) (lf 1564861)) (node (lf 140752589668572) (lf 82469278318614) (lf 140752589668572) (lf 140752589668572)) (lf 3178761)) (node (node (lf 10671546511) (lf 116561118134336) (lf 10671546511) (lf 10671546511)) (node (lf 1663171) (lf 1062939682415673380) (lf 1663171) (lf 1663171)) (node (lf 16712016101) (lf 1099008059235991608) (lf 16712016101) (lf 16712016101)) (lf 3211601)) (node (node (lf 11342766245) (lf 8264925063722461151272) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162573) (lf 17180590107) (lf 59928820162573) (lf 59928820162573)) (lf 2105577) (lf 10603749406))) (node (node (node (lf 9740205152083120300036) (lf 138548129792016) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 99517816152213) (lf 9371900851529957670964) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810587) (lf 1044912086343794700) (lf 1810587) (lf 1810587)) (lf 14020088513050675216444)) (node (node (lf 3422740499) (lf 123156577386536) (lf 3422740499) (lf 3422740499)) (node (lf 1548349) (lf 698136016963354636) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 140748494667812) (lf 1990819) (lf 1990819)) (lf 3408159)) (node (node (lf 1351843) (lf 16644669516) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 107762541953080) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68726792429645) (lf 140750642413636) (lf 68726792429645) (lf 68726792429645)) (lf 3473761)) (node (node (lf 15772016811) (lf 1117009267095404584) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395977) (lf 630578719991365640) (lf 53331750395977) (lf 53331750395977)) (lf 136905641320661) (lf 13422362691))))) (node (node (node (node (node (lf 286727) (lf 14227767331) (lf 286727) (lf 286727)) (node (lf 59926403915789) (lf 1144050656069271592) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513254010118275088) (lf 639585917635510280) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 139104933028069)) (node (node (lf 13490004101) (lf 7379454313390888255504) (lf 13490004101) (lf 13490004101)) (node (lf 846776247694688404) (lf 1116998272918487094) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728715) (lf 140746884317196) (lf 1728715) (lf 1728715)) (lf 9445872513900345000124)) (node (node (lf 10182981059645083369476) (lf 98967589650476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107765) (lf 137998105100300) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 90165859713060) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 29140078370853) (lf 16644735060) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664485213765386246) (lf 5906038811) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726093) (lf 134148203872326) (lf 15906726093) (lf 15906726093)) (lf 3195235))) (node (node (node (lf 7158066364012550996100) (lf 17046986878) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142112669538808283150) (lf 7527172396562072010796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135043605) (lf 140746615619592) (lf 64327135043605) (lf 64327135043605)) (lf 2023543)) (node (node (lf 42334217707533) (lf 1116988374763552784) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 9298167925027583557696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804045) (lf 8707610878401625505806) (lf 14832804045) (lf 14832804045)) (lf 17249067261)) (node (node (lf 14429642899) (lf 116559910174766) (lf 14429642899) (lf 14429642899)) (node (lf 4228243487) (lf 140747891392526) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 91265371258918) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 30239724216359) (lf 1116987276191432734) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 1130533261996294212) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 1108019656671527000) (lf 69826438324271) (lf 69826438324271)) (lf 3228021))) (node (node (node (lf 11074183301) (lf 819754099167117364) (lf 11074183301) (lf 11074183301)) (node (lf 1433745) (lf 8264961095818015064110) (lf 1433745) (lf 1433745)) (node (lf 65426915254295) (lf 1107960283043397640) (lf 65426915254295) (lf 65426915254295)) (lf 140204310323415)) (node (node (lf 11745239183) (lf 9298077826646756917264) (lf 11745239183) (lf 11745239183)) (node (lf 1405158271937331252) (lf 9372081008709192351820) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14967038111) (lf 9076536757075279380502) (lf 14967038111) (lf 14967038111)) (lf 9482770506747171569856)) (node (node (lf 1220745) (lf 105565330604086) (lf 1220745) (lf 1220745)) (node (lf 175926223028284) (lf 738675561106538518) (lf 175926223028284) (lf 175926223028284)) (node (lf 1908841) (lf 135247849635896) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 22542605918217) (lf 8265096195010743402526) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679563) (lf 129752774836304) (lf 1679563) (lf 1679563)) (lf 17114718439) (lf 3383707))) (node (node (node (lf 11208302727) (lf 94567664025616) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 9298167915131978907694) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346960968) (lf 1153012773467504652) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 136905708437736)) (node (node (lf 1225023080250851336) (lf 123155906297886) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1564851) (lf 882790748243132424) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 140747555405846) (lf 1892581) (lf 1892581)) (lf 3326223)) (node (node (lf 1302673) (lf 139650862661696) (lf 1302673) (lf 1302673)) (node (lf 97926681079912863791333380) (lf 137999849930790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835670185) (lf 1044942872669372484) (lf 136904835670185) (lf 136904835670185)) (lf 3424599)) (node (node (lf 15637749925) (lf 1116992774420742184) (lf 15637749925) (lf 15637749925)) (node (lf 990904631520952460) (lf 1130534363923857512) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443662547) (lf 11677491246)))) (node (node (node (node (lf 1106053) (lf 14362632278) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059404) (lf 8264952087519248678956) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5839167571) (lf 738665109437841416) (lf 5839167571) (lf 5839167571)) (lf 136905641205941)) (node (node (lf 7379454313395251101828) (lf 6641602564839673528336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 9002857884217955877012) (lf 9298113876334496874550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 666610813934665742) (lf 1663131) (lf 1663131)) (lf 14093884496544902529086)) (node (node (lf 14295408773) (lf 112161729380396) (lf 14295408773) (lf 14295408773)) (node (lf 12685058221) (lf 137998105247756) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 1107975676206120996) (lf 6778560549) (lf 6778560549)) (lf 3309863)) (node (node (lf 88255274378863047984037892) (lf 16644751446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 138004279394360) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307900154029) (lf 134148203937862) (lf 130307900154029) (lf 130307900154029)) (lf 3178857))) (node (node (node (lf 2483101701) (lf 900812295390167080) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 9371864818334892130348) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134705007206597) (lf 8560172030501967134728) (lf 134705007206597) (lf 134705007206597)) (lf 13798700558169410289718)) (node (node (lf 774698310208405636) (lf 1116991673298485264) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135801968418967) (lf 1117004871196311624) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 78071231610894) (lf 1826911) (lf 1826911)) (lf 141304358969569)) (node (node (lf 12282159239) (lf 138550143057966) (lf 12282159239) (lf 12282159239)) (node (lf 12953575583) (lf 1130494775867523092) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 1153049059096592422) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 88859811084653856798556166) (lf 7895990176750040891422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 16844980294) (lf 57730333810761) (lf 57730333810761)) (lf 1648386740300070958) (lf 3342711))) (node (node (node (lf 1105927) (lf 864791194952532022) (lf 1105927) (lf 1105927)) (node (lf 1417361) (lf 8265006131814288850990) (lf 1417361) (lf 1417361)) (node (lf 103367511432038939215151126) (lf 6124958620587021942796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9372063017957968363702)) (node (node (lf 96217938911367) (lf 1144050654458658832) (lf 96217938911367) (lf 96217938911367)) (node (lf 499755) (lf 1135043460572610656) (lf 499755) (lf 499755)) (node (lf 1843297) (lf 882787995034877974) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 1302683) (lf 117659958689846) (lf 1302683) (lf 1302683)) (node (lf 1581245) (lf 747687708499165220) (lf 1581245) (lf 1581245)) (node (lf 13282128667113555558440) (lf 17180524600) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211591)) (node (node (lf 57727112241161) (lf 9298167906335885885470) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663115) (lf 138005219033168) (lf 1663115) (lf 1663115)) (lf 1958125) (lf 3506559))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1116998272784269364) (lf 1482805) (lf 1482805)) (node (lf 1007711) (lf 1044912086343680012) (lf 1007711) (lf 1007711)) (lf 1040507)) (node (node (lf 9731956873) (lf 94569274638376) (lf 9731956873) (lf 9731956873)) (node (lf 1466539) (lf 137997836746760) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 747687703466000420) (lf 1876131) (lf 1876131)) (lf 3490065)) (node (node (lf 1843345) (lf 123158724870216) (lf 1843345) (lf 1843345)) (node (lf 112713432342661) (lf 1130531060959739942) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726091) (lf 107758045757508) (lf 15906726091) (lf 15906726091)) (lf 3277145)) (node (node (lf 3154485291) (lf 7896107275837910876200) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097415308) (lf 140754334613612) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007157) (lf 12215148598)))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (node (lf 11611185293) (lf 8264961094718503436332) (lf 11611185293) (lf 11611185293)) (node (lf 16309215443) (lf 747672308692598792) (lf 16309215443) (lf 16309215443)) (lf 139104664330421)) (node (node (lf 11476770955) (lf 7527046280379342618640) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 7527172407557188288576) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 738668409583337486) (lf 6510321741) (lf 6510321741)) (lf 141304358953183)) (node (node (lf 1237015) (lf 16644407340) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1130537656284774412) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 1153049058962374692) (lf 15638241445) (lf 15638241445)) (lf 3391789)) (node (node (lf 99517413499013) (lf 138553498501216) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852103) (lf 17180327963) (lf 48933703852103) (lf 48933703852103)) (node (lf 16980484301) (lf 1108019656671526982) (lf 16980484301) (lf 16980484301)) (lf 3178861))) (node (node (node (lf 4630683653) (lf 954870334661230632) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 1117015864433705004) (lf 96218744414351) (lf 96218744414351)) (node (lf 990909030104334484) (lf 1044909887320539144) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204444672231)) (node (node (lf 918828891648401540) (lf 7822239221555506102288) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1107989974220161190) (lf 1135043458961997896) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8523604055) (lf 78070694854670) (lf 8523604055) (lf 8523604055)) (lf 17249050873)) (node (node (lf 118208171532435) (lf 109963242962996) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325175) (lf 137998642118676) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 107758045659192) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 127005875364007) (lf 7527082316872943042590) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595131529) (lf 129752774836294) (lf 128106595131529) (lf 128106595131529)) (lf 17114718439) (lf 3375485))) (node (node (node (lf 4764803079) (lf 918844286085726280) (lf 4764803079) (lf 4764803079)) (node (lf 864786797510852752) (lf 7896107279136445759534) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 135254360342678) (lf 6125057699778824273932) (lf 135254360342678) (lf 135254360342678)) (lf 9372058511608756486326)) (node (node (lf 6420178585566483398790) (lf 95668115193886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516123) (lf 698134917183275016) (lf 516123) (lf 516123)) (node (lf 1585320401457348688) (lf 82469278236694) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3514795)) (node (node (lf 10551816850382935736334) (lf 139650191573046) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 614467) (lf 137999715713060) (lf 614467) (lf 614467)) (node (lf 15638257865) (lf 1062977062656868408) (lf 15638257865) (lf 15638257865)) (lf 3244363)) (node (node (lf 57728185999369) (lf 8264916056523206393896) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710733) (lf 129752774836312) (lf 59928551710733) (lf 59928551710733)) (lf 17248919785) (lf 900809545336029200))) (node (node (node (lf 79791760605864921497911300) (lf 117657408552976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325255864357) (lf 8265060178308352278580) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 1153029266142167052) (lf 1810643) (lf 1810643)) (lf 2056427)) (node (node (lf 1187981) (lf 109962437656616) (lf 1187981) (lf 1187981)) (node (lf 2056363) (lf 1062934733338279944) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 90165322645540) (lf 1892515) (lf 1892515)) (lf 3277079)) (node (node (lf 319523) (lf 116561923440716) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 1130537658029604902) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 1044942872669519940) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 11611234443) (lf 8265060171711282511912) (lf 11611234443) (lf 11611234443)) (node (lf 130856783528078) (lf 6124949611188743929864) (lf 130856783528078) (lf 130856783528078)) (lf 68727329169461) (lf 12885450816)))) (node (node (node (node (lf 1597575) (lf 2031683) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 7822284272944942678060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610195) (lf 882780298319167496) (lf 64327403610195) (lf 64327403610195)) (lf 9298276040563618382004)) (node (node (lf 7453250302387237781643) (lf 6641611572038928285712) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633258023) (lf 8265060184905422045248) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369933) (lf 7231871352502177021966) (lf 8389369933) (lf 8389369933)) (lf 9445881521099733975230)) (node (node (lf 10256777044239291965458) (lf 100067235512366) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8523358271) (lf 1130511268139532302) (lf 8523358271) (lf 8523358271)) (node (lf 16443547845) (lf 1062940778772758566) (lf 16443547845) (lf 16443547845)) (lf 3457327)) (node (node (lf 8412490009117514285188) (lf 139654889193596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964745) (lf 138001863278660) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127590573) (lf 17180590160) (lf 139104127590573) (lf 139104127590573)) (lf 3244399))) (node (node (node (lf 11074084997) (lf 1135001675037114412) (lf 11074084997) (lf 11074084997)) (node (lf 1433773) (lf 8264952088618760306734) (lf 1433773) (lf 1433773)) (node (lf 1098999269653250196) (lf 1044909887320621064) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905775440055)) (node (node (lf 25840603750411) (lf 1116998270368350224) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737953558581) (lf 1117015866581188684) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 81369766608916) (lf 1843423) (lf 1843423)) (lf 17249050817)) (node (node (lf 7896026205551422750854) (lf 123157382692916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581121) (lf 1130534358286712852) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 140750642249784) (lf 16577847527) (lf 16577847527)) (lf 3473729)) (node (node (lf 8486322021408760414342) (lf 9371810767442782191646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15570903176) (lf 17180442651) (lf 15570903176) (lf 15570903176)) (lf 17114718383) (lf 3473789))) (node (node (node (lf 4764917767) (lf 1008918477656555596) (lf 4764917767) (lf 4764917767)) (node (lf 7717953587) (lf 7896161322331974303790) (lf 7717953587) (lf 7717953587)) (node (lf 48934106603593) (lf 1153011673955860492) (lf 48934106603593) (lf 48934106603593)) (lf 141303956283625)) (node (node (lf 44531361898505) (lf 109961766567966) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548467) (lf 747682759421771784) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 1107967979624726550) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 12819095703) (lf 117660629778496) (lf 12819095703) (lf 12819095703)) (node (lf 1728707) (lf 140754334023716) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 140753326932024) (lf 15638241481) (lf 15638241481)) (lf 3244369)) (node (node (lf 11342766217) (lf 7379508369780556333096) (lf 11342766217) (lf 11342766217)) (node (lf 59928551661581) (lf 17180876888) (lf 59928551661581) (lf 59928551661581)) (lf 140753462198504) (lf 11275624488))) (node (node (node (lf 9731907719) (lf 139647641436176) (lf 9731907719) (lf 9731907719)) (node (lf 134702322573477) (lf 1117015864970575924) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827027) (lf 76971720179724) (lf 1827027) (lf 1827027)) (lf 14020088513050138345532)) (node (node (lf 12013707411) (lf 16644374568) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 1130484879725854732) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 882795692287361060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927)) (node (node (lf 1368227) (lf 138552156323916) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 10402447416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792429613) (lf 5906235462) (lf 68726792429613) (lf 68726792429613)) (lf 3490145)) (node (node (lf 15771984011) (lf 8265105207707556298792) (lf 15771984011) (lf 15771984011)) (node (lf 44535388905489) (lf 630578720528236552) (lf 44535388905489) (lf 44535388905489)) (lf 136905641320629) (lf 13423370312))))))
set_option maxRecDepth 524288 in
private def p22440 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e2b5862f0f561ebc3da87370f0e1be4272800b024139ce25f84dc9ce31794326474f888a1d3a737c4df07111d3e1aa874e8523112c14d82909cdb0c44143474f839614dc3a782970a6510fe32082ba887710ec23b843e9cc701847314e6b8c82115a734c35b07051d3e728838a8e931d243da80610e9d325e7138c968deb1ecc37a4e67852e06c2732c48708a139761ad80451cb9398e22c8e5100f51db61e383f680f705dc03d44678e92108c3da876d08cd160e2b585829cc303ec0904e5f846237fa728ce510ea539761f183809cb7130c24843878dee1e841c34e579c32395c3a64e598c6213fa684c05708b114d629a8d089ca71cdc3d74e498f6a1e1c2724e1d82fe06fa3d4c7b30f51344628a85688e9f1d3c70c45358bba344203ec17700aa01ee29a8e1c800301ec000807c9a4b07f417d453382ee14dc0d8445986aa14cc221838a809f013c22c8c1100ca019c6808cc319de3494724839d1a0d39267298d0706aa1114724838a88b3116472ac1d719ed116622c8711876a341a2a5c54b0e21116672a8d010a5a013c22c80789caf1ecc36e80789cab34040168cbb1a0e14b41aa804f1c661e3c3d9874d071611140a08cc29ca7073467b4e518eee1c3a10dc48107c902ce00780190a06342c283821b19fe0f8c0594e4f8a06153a724ce490a9d39362a78e4b87123926705878e9c8f00b40a08cba9c8b13e430d44598dc61cdc3aa8388870f0d543a8838688af115c23f84589b77108c1b442919c8a0a44090479586b636ea2a5c7370f2a152a62dc02f0056316a08ec35507160474148c2910ea13916299844b0715390e71980570dc31e4c03c82bd8eee1b8215dc2bb05ce0af201ac17500691c360bb80fb052e06c4090870d05231e8437b428d85220b7c1464e41829a19bc259832b0d221f140ac4e3f898611426f2c4c90b7a1a6a538c33b1bc928365088a7106122832508c30305fe0c045084e3d8c76008271dc17d0086066a71cc31d096a1c22312c3c707e5187e31284eb0c3d38de336849f014e36142c0820f0f7f1efc38dc7a50e3538d61fc83f1013a035a719c52d0a9d38c60f7822c9c5f148c0d14e2d812a02ba30ec5e50c3938ae19982b49b6f08b43378db69c531cdc3ca4d258a5a14bc6924e27812a035a32ac0950165194632884f30ca938960bf81c18a860702711c4c708a11ca63d887289c43104c2f64e1f830207dc0134e1d853206c270dc01d09fd386629b838986aa0e2270bc35500c20e2a70ac4bf07e5384e705875a9c231d343d986dc9c1f0ecc1cc8aea8ec31ec43b04e0d85b61ce43e3872e8f730c6c1a146d38f721b4c3bd84d48cf70c0c33d436786a60d9a705c7b30e99278e14c89e28cf719b433d472b8cea1caa704c3530a0e0e941b3472b8bce124201ac2750a1200d40c8470b8a0e0ea42a742c985921c2c3d9872a9c0f185c3434e05825a131c0b240b7899a0cf435040b5816a004405b4e0388020392384c70909a937ee19886730c621ac434f4df5863637ea6c2c3090b0219fa65bc303093212c45d6c4d70e130d1c365c77f0f021d02344c3310d41113e22786d50dfd10be255868885630f3433b84c90b861a841748574855719c434386890bca146427f423780920dfa10ac6730c621a7c23f85ec831f135c349807386961de2038c33b0d45014e28a837c80a314240c7400781c2014c02b800719a9008619b869c800f0384038807301b2015402b8051009e001c0008cb71a4a0574118817f046e035c6ff8021079e360410a8d850a8207040de82b303ba35046c48d010a5614242a787910d961c240c88275028232f210ac04f1bfe36045d78bad0b4a0fc4261813f02820ac41558cbd1a820bec6fa834f042a3402215c42b085e1242700c4cf02e537fe0bf853d03c206f210ac1dd042a095a11bc09b046e035a6fec6110ccd37ee18183468edf37cc39646cd8d9a1dbc2324df992fa029c48b46a38ce61a8a141c27f05060bea6fac275000e000429485091be90f8628d83e106f937de2538490820f001400081068f371ecc3cd4df58a9e06446f987908de7148c0258380820f041c37984649be71ed4384409f82a6027a3b4c0d902e51bee3b486fa9bd337a437d46db8df61b6c3bc84d69be312644b94def8ce607042a085430d4537b62a181be9bd705fc0e04de98f8e1de2087c10b021e009a6f3c4a7086d379633984c90b961a823ccc7ad0f31375e2f2861a8de7375c3794de38ce21a226f0c7b50e911d8e3e387628e2f1eec38b4ddf9b661dea3b4c7c70f6d1d9e3c087688dab1b543b34ddd91da376e0b489669bb311943a48dd78f6a1db234ec6730d3937563a487b50f21374e39287b10f79374629f864e9b9f044c1bb843e9b9b0d2c3db4dcb8302060c17d4dc98ce20c4c2d0868a9b7b0c646de46ef9b7e0d0a36bc6d70ddd1c8e3dd87229b8f0d741af84909b8b103c2274dc3860625ca6e0c1f5061e0bea6dfcdb30e7536f612d82a69b77147c1c147078e0e36e63d9870a8f0b1f443a1c3430db31b643a146c98d921e142724db78d261f363e6871f8f4a1c7a38ec7c70e3936d620884389b671eec3dc4db1829a0c741a3815b1b5f1ce46d6c7c70df51f163e787038f021c0a1a5c7c70f890d263e287c70e710b361a582cd0691136e0a684b5063a056226cc4db08d213626d5c3cd07e1) (ReplayFast.packedGroup 6 0x6ba0c8c423006e37640d841778a2e00fc0cf40ff81fe09b208ec06b04710146284802f0dbe1b746f98db900a206440bb830503de0472003c00700f10476297805502ee047412d8321045a1c7c39841a18022026c14181a08f4b01ac3d2470b8a5e1c2a73fc739068d39362918e4c9cfb003c0cf4e7b808e148414281a08ecb1d942264e79808a0dfa73ac52300960e12738c20105f5001e00380009c9b012c7344787805614a4070878700ed34366ea8366844b08940bb45af8a5239322d6c0491a1913862d684e10b5d143e28783669cdf044414543c9879215d2733c261057137ae6f587909cc311d422a4db5822236d272fc1270205397628b819e9cb7104472d476f894e06fa165c275006a1dbc1654e558a460682729c523033d1d4610b819e8d9b1b343a84e51807e066a727c4c30ed937ae6f98190998f01041db808e87df085c05741778a5e073c0bb43e987d211e41f747ab8a0e1eac64b4239847215046f547a584721e92662ccc5088a331a680cd01192d390e19a82b89c6f0d440b9436980be0da2717c5fb09fd38a63bc84d48ebb00cc1ed875c9a0f135439a877a8ebb101c3ae875b1bc2382c6834e218a8606f270cc1fd09fd382623f848707ed381e242848f07e534162658164998334146604e0587b238226f7c3c707c937b6252868280bb140c2a4404f80ba013a233c46708c9379625084369b9f137c6e4c78f1c161eca64bc033192d36f60208d138a2a0e02663c44b1a2533166628443198d026604c80b09b77098c0814d858a76196c7384d0f83be019c1194d05888a111c68245538ebe1d2a2a8c5d30591137e2a984df0aa11bde03386f69a1b10cc3ca4d0b899a0592684c3cb013d2d5e5aa8b570921341e73783669a0337546774cff99de141c01b87911bc206c267bcdad02b133be283854c8817384c2054cc38f6632ee7288532992f0f6c70447c78cd6179433447bb8a360e023d8c47f090e0fca3d6c3cf004d08ce11987a58a8206f23c5c4750f151e3625f86248f1711e41f947898742390a03dc05500f51e061848e368eff05fc6f74777873a39d2028c17500a11dd63368d848ee719c47034745894e373a0abc14d02ad056e0a6815a8d0319b4340419182ea06421c5c2bf1b7905660a68158835f0d541c5417782ee06ba347c66f0d1d1a5633786948d2319bc348467d8cda19f233fc66d0cfd1a4e337869288cb0ea423247058e8a1c12378c7450de11cde3c0877e8da31cdc36846e78e6e1b9a399c7770e6500363bb800c8ea71ddc3a947138f4a1c4a376c7a50dd91c963d887248e6b1eec39a46cf8f761b3a3abc7c70ead1c9e3e38726878b1eb41e2475f8f5a1d7a272c78d09c91dc63c584e48eb31e2427244738eea11ca3abc77108e51cd63b98472878b1d5c1e247338eb20f1216dc73505b51cc639982da8d9f1cc416d400d8d9e0032368c6d1001914ce030853298b70e7c6844c1182fa38ba52bc6751c411ed63398de48f67018470c47a1829e3812217c671085d00d60e98034846f0d6c11b46898ce61a221f0c35b07c1014e1ad80528207054408145ed8cea17b2100c18104011a6e339869a8d3f19cc34f46a18ce61a820dec17f037906ee0bf81ba834705f40d141a182fa06820cec17d0339067e0be819e837305fc0dc437f86b60dfa1c2c35b070915d633b85748d0f19c434346858ce21a12341c6710d0509b60c1826c833705f40cd4165829e0592345c6710d150e061ad838086fb0d6c1be42b380da0aca3b5c06b1cbd02de33980b68de70d6c37947558956372237cc125004d03ee1d486f88007000c0a28cc301f6017c680474d80ce05fc0ef823103791c3623c83f68def077c047453581de035a1a9c3a906a5119601b8352883b01041dc43838a363972027c1cd009d03ee001814701f50a462ed821e837f0f1c1f540fb997614d4680852d19ee341c07d8cef039a1d5438640fb9a0214d467b8d07073a32ec2968355000605fc0338755198603ec22282910716343c3a687510a861ecc3d0876b0dee1194730841d084a108c1498d0d19fe06fc28f835b008202341c14755828a000a386ccc3088a1c3237cc0370e1637541a9462f8c5e394c37c42b382fe0acc6f6429186aa0a423a7c48708b5000e29a8c111caa000a388c4c308a91b8e26586e1878e0fc2001cc110a6a1c44001450181e2035a1a9c3530a0e36ea0e0c15502e5000e6838c110a6a000c22085471a020efc1aa852d00ae0e2c0e087530e9a33fc3bb87b30f261b742a78e4f00f214046858e5d18b50da61aa87b4838300c4370870a8007304467b8d0100ae000c66186e31c51000e6088d0100ae14d42a383bf1a0e1d3c2228cef0006295c11881c083630d4c1b4411d82ee06c2027c1770a5e399a001c2210a6a14b41aa8c1100ae0e2c3a687b30dba000403c80d90006316c08e804f02aa02f464b41c184660b22059c06d02fe0acc0e0404f81b214d4059804e8dc71b8c39b87550a6a39de29683889ceb14147194e4b805a01e2723c0cd004d38a672380788f6b11141c547af8a5a392a3d5cdd51c651e1e3718e290a9901c62e5807089c716ac272879d0f6a1e1a004c00901810fe62d584e30c5d063e259818e801714c400543f581f2023a164c3f509020fe203dc1cb05320b2403d46e58f661b923cfc7ad0f3d1cbe3e3872f05b5)) (q (ReplayFast.packedGroup 6 0x2d525a8c32516a12df625f876c96e312fc5984adf86222b7a56dc4c915b5143e25181be807300e42874b6d893a3a725b0c3091d552d1e2658b4683d3012c729417783d205da1dbc3b71b792d760258c1096b70cac6d6834b09762d540ac84558c4e045c22a4b599d5e08225abc7c30db237d25aac32b0d212d4e08b8cf696a312dc7014b4f89820cdc34f4b4b86020d025a4c4bb1b5a0d2c0ac829b0d212d1e19c80d502c92ce625984d4961f16fc35680b6961b2c3c58684909663128c26e444f889e056214fc34b0d261a3c238829f0e5d2cb6266833d0d4604ac74d85008363056c0d880e6964b0fdc23c84dc96471354589c0730d212c2622e8dc495ef133419e869e95e711d423f8ae78c223a52571c12b066a0ad256fc60b0d092b762de80b695b7171c31b869a95ab18e433245a18b4210ba47cc5c309fd218636d815a909b0cec2df869c8f0f18dc72c46dd867a133405b869f0b6e3962280c33d1a150a5618c81ef06820b6c14a822687df00fc0f2807686d300bc284878886a7129c1e38e5a85e301842d742358c121a1a119c3db11f106be00f8e1a8323010c0d7405180a217640c8421d809601da0c8c19100a100260048120832306441198235043a0d4a11acae3046a2bca119c191038601dc17181c3001e08ca171c2e315e62b7c0e68ae285c70b8c1784353971a07545a8421d83ae0872178cb8d039e2d82171c1d703962db211ac1d303ae2b7210ecaf303a22d6a0d7c51d043a067a0c8c145028e17640d7803f032208d45c68b5b038a2db211ac23503a607345a7423596a207245b04191807e010411a819116922cc45c48d0f172a14a40208b7d00520d4c1d487471c160da45bf4191807e01bc0e98b47165a2b9c2838b59075206442228b54846b0b8c178828716722e345ad827517462ce423e848b086e2f4c211893a835f070c0a882e308fa0bc42458153046a2ce45c681af050e2d6c0e2827516da05fc0338ef5004e2e8c21b8bd3084621321afc3b9011d08d60e1815102a606bc11a81d303922d840bf80671dea3bdc0134235891e0544242847d0916054c5a38b2d16a207345a7817f00ce3bd4013843716a60d7c5ac842310c22d5a0d7c03f00ef086475a4051978e123c24283f300a22c4c076807716ba08c40318af700d62dc40e38bb700a22c4c076823100c62bdc03b8b5d005e01a45a581af17ad08c6247848502a6053c11a80d68297123c23e8153016a02bc02283e480ef123c24283f300a22c4c021815301da0fba028cb91164a0144591807716e2077456d40779df62bdc58486dc80a33bec57b802b01c22e4456a814b16ba3bf45f183b303aa14241188b7100aa1e1c028807684632e445928153029e01ac118850095b701ac119c23315b53bf65c88b251dfa1dac5b84efd96ba2c8c77d8af7038e1b72591cefb16462bda36ecefb15ee015401580e10dba01da77dcb91164a123c2428535046b08d41f84b91891e12143d9c0b907e51b7636e8e0b0f662eda591c3b117ad2c260e58b9095fb12ec0ad453582a6053c03185348aa7154c1b34aed8a06073c2a64adb891e12141f84ad79b5e0d1206fc71b0e7d036e56d80df01b6037457640df95ae037c5844adb95b62bf40708b229df3053c0b941af888a06ba77bc48508fa122c0a38145086e2cc42298b4916fa2dfc5c4842310c311144304ef582a2054c1ad8041004d3bce35286869de317ec2f64e11897638420d1c0470345001e015800680f3015c0e880789ddf072c03c4eed89e2168a775c443035d2b9e573804b00822b72573cae7007e2d4a774c4b5059d3b9e29e81bc8ee70c741a246cd89520c443b9445988861b3422c4ee582220522771c5870b2613fa1afc35f08a53b8628d851908691cf62638641027a115209dc7290e7904de09b813b004d068e14281a29dbf16442c284fe9dbb180c30a84fe8c4313cc27386208de31bc43c14edb80ea03a276cc48709021152167c15b042337a426a420d84220b3c10643fb869636b41958eb902b6169405c83fa8e9f130c3a783fa9daf1044720c4c31c7e114c31381171c8126fe25984b5137d3ab61808eac9dab13e431141a38a42068a769c639098a1a7a768c4c3024e1152767c6ad0c721ed20d9c1b305753b363598ecb8b7e3b2a75dc64b1d753b2e19d86a08f971f2c3484ec986921a42763c71d044d3b162a181ba9d8707bc3c04ec18832040a75fc30d1bc53af603581b89d7704cc15c4eb9865612ec349427184e21cba75bc3cf013d3ad628e819e81ff17ac07f4eb38e5e1c54105468989921a22758c51d0339374e6e9827a9d5f0b6413d4ead83de083a755c581093e1a023bac49f0ee93aa63568ea78b7e38f2752c6b91d47182c3434595834a189c15d41b5836a38aa2c4c5950b1213fa750c31f0d213a7e16287b89d3b0c1c2fb867c9d371e9415d4e9984c20a2a74bc6ef0cf93a5608884389d271ca437f4e918a3e0e02747c1bb0b8e0b22746c54103753a2e1a586929d131054081419383260a22743c41108a50a960d382a49d0b16646f14e838f821cdc2684e818f7e082a708c32b0d221f140ad4e038c5a1a423b3c7670f9d3766290819c9917011c0cd4731822e189c15c46df8b02322a141c517033908e60ce819b09ce003c0de422d814e02f40ad8e0303631bb438041af80aa0e7c29b80791c22) (q (ReplayFast.packedGroup 6 0x2d520eccf611ec6076414e831f068e1cec38b8f69125625ec48a80a71d5a15dc7ae89949ed307647b3c3111e5e3d9635b89949ec70c0448a4efd863e036477e4f6183b226547afc5991ebb1adc56f4f258b4a3c927adc141168d3d66308811105193d5e29f865698230c3c60882869eab1a945384f53857204ac0b94f518ac60efa14ec99901b207644ca86a505391b7605b85b10db93d3e2b882009db70ffc76d448f891e114a7a6c15708de056a6d8c4b91b6107660ec89968eff371c155411d8efe04747554f3d8b7a3cf27a5c6a714e13cee264876c9e5f165c2174f2b8b4a189c7554f2581721db277ec3470e720d2c4a88b51131a2e26796817288d3159c33541d983b20c0c234831f1712098477e83468f8b1f140ac4efd86661ce46d6834b1e3a239c25d873196aa1cc40ac4efb899617047924b8988d2076406c8173063e0c0c1a38739069625445a88f2d13192afe0888263024911a60ec824308d2076477e8261133216fc5c48f391e3a0c0c473831d068e1ce439d8dad1df613244c684b902b602e43b68abe9dfb266406c81730b7e13345878f2b1dfa3c9606a876c9e0f051428081729e03060c78044af8b7e02da234c0d903b23c7c79281d901b205cc181831f068e1cec6d984691e5e0c3c19c8f070516042440a84ae9e0f0c0c19c831f068e1cec6d984691e5e060c7834b49863e2d22796c12d168d3c964cc80d902e607640fac5cb03e93c1e13184af863e0d1c39c834b12a220645a8898d1e1e1e82234cf071329076679681d908d22664495831f06060d1c39c8dad053e239c181831f068e1ce41a58261066a2b8c09581a50572189c34884af02ca02e479d44699256076479684689ddf19dc0fc82fa8df30c3c0cc860f051111a618d8303068e1ce439d8dad069636cc4cc84691e621be2234c261066a2b8c09582b90c4e150c34884af08d2059433e80d10bde064c0de4157829a36b438e81570e5d07664958ef506060d1c39c8dad1e5a26640ec88e7053f12ec77741d983b23bd418183470e76254439c8f2d13323bec3368f250172132c38e891512f607bc3b685a5053e08a2792cf4b03b23bd418183470e76254439c834b1e5a26645a88efb0cda26547a68109021a245440c881512f626340f78f25098e0a7c2d28f0f0ed93d3618183470e7636cc783873906962d44146898d025a07940a44f4b83b23d2606c825696931edc3e1874396921d0a5cbc5630ccd07660ec87688df32bf447341d983b224aa111c1290df107666fa873f0e261cec6d9873906963d2405c830f1e5a0c0c111899912a226545a88f07131a1e84125814705ce23f414482c3034e06140ed81d90a8e01d41df896e844737d439d8db31e9202e41878ef51e5a0c0c4cc82231e0e0a2c17387a112a237d439c834b16a22632111c3031bea1cec6d9824b13321ce41a5830f0cf219b43638f2b172e3d2c14682870bde096433e872f08d2088c3494f4b842e31cc06e8d4e9e9324ac77a83031bea1ce439d8db312a22654783824b11fa3ca43138f478cca17743334f4580c6023a7a1c1ef04153cb62de8f2c97af0c6c1178bd71be93d06307855d0cd53cfe0cc860f05193cf626486a09e773c9448a4f398d5a38f279bc56504ad3cb606c81731e5a02da092c1251d113c3e0688f0e9e6b0d04799cdaf02b13ca6393871d034e0b0c7944f31925602f44734e47864e056a069c0d31c8d3c360678f0c9e5f065c086828c9cb302f41938e589d1f3af47474f2d8d5a2652795ca0305862a4a794c2a505b2089a793c06d03793c9618d8df503de3b1e76387389e47186c1454f218c7619a278fc1731e3b04ac5a34eaf894e3aba78dcdaf068d3c661b583e89e2f0a3478ac1e908753c4e2ba84fe9e230c6c18e89b09e1f032c013477f81661dfc0358500823b04743bf806d02c93866264869e85eb0bbc17082f51c313c3606480269e1709942f64f0985120a2c023819e9e0f17bc308867d093a2612782c67f047b394c3e141f586763aac0fa80d5168e08f4159823a9e070f342ba4f0184c6009a6dec4a706d636f421a429d8b7a3c020abc227053a055a780c0b702e53a763248e9c891f121c1f8414b88fa123c0a583ea9c33372c70c82fa9dff010c72e4ef586363bd277ec2cd0e7625ec77dcdb30eea245277bc49f12f53bd618c8a469ddf02f40ad4ed189d6139c329428f98220a3a1aec35d07e117a62f484fe9d7702e408b8d049d6b019c0dc4eaf86d60f9204dc09b04013aae266833d0d4517262e484fe9d3b191427f4e03894e380a107c581041d3a6e0fc83c89d2b0c643774e598972056a3c0c3030eea1e043e182d51ca71b641a34e43866a0bea70dc1f90ae91d4602187509c070dac6f74dc5823612e40ac4dbd890e0f92685c11108753406130812b057133de1b5843a98230bbc10f4be38c6a18fc27f420f814e083a5ebc71d0e712f4e2d985b909fd2f1e1308e428b77130c1fb45b58b6a16ec27f41a182a60682116c32704592ede1c787ae8ebb0e3c3ae4ba3809602ba0c7c66f031d2c9625f8b2485e30e641784aed8a5e2bb25cac0551ddd01e61cf80788b5f0e642d747ab87321eaa5c8c3a51a01119e1d48466961312c45844b8d8a5201725c4c3371d752dfe20c8ed08e1707343854193861e064a112c05504490f161ab83c48e670d5c3994b558976) (ReplayFast.packedGroup 6 0x19aa652c5d3016d328e1918dc4994314ec32b4c9f83aa356a64ec04b1ca9326e08d84b9054e3a4c0ac4c93992629ac1628a8499270b041618a6c9923183427f4c8f8046005405844af8d4e12ba2e4c301041517162e285c8991b0a2c023828898a312ec195815898330c4430b84a90d151bde01d86f695fb0cac57e43ed894e0fb4243843c982f17043b645cb899a03541e385cb07ed303618c834083b3145c289828c80d3076412280689817130c7b644f989f213c43294c0986d6379a603c1fb1d6d301633b8d2496c31044253836b086904d609c8135004d0a8619284bb16aa0a840ac48198622182c77947678ece11323dfc3490e630c041a3472d89760cac6d6834b0e611ca62ea83f08e430a1c290828a81cb0f1c1fb85b301c91bfe1308e4285b70a7c38182da8d130a2428e8f0888cf029c2c0820c80d3076423386bf08ce01a418886850d0e173c31fc47908ea0fc22b9c4ab0b2e1a2a233c46703b115260d282b688cf119c04b899888cf24ac194830b132e19b47c58915061207bc034816911ce053414f86fd0e2e1b3c107825912f60a240c28209041602842bb83e908cb09440f443c9863e0d1a163c1ef04110aa60df83e5008a38b213fc63b057106d62b1866a80d301a40ec41ad9e6e177a01cc3d90071068625383e4827f0c245b087bf041d0386265876c80d305a403480e1102a206409f40e181c224ac30a830b1f1606b40f7867101b21afc79780b5069a09444cc88e71e6225ec47e829f014e1c04376871f01c6089c0e581c718a2316473e81a0827f1aac0da868880d3094403440e19f162452034c16901c20c2c0348261065a0a1c13f813f028209847c78cb5057109fe034832d0a9104fe034832d1e6203841858261050e24ac0d681411f1e069409f41ad864e0ca44e8413f827e0b22034c069012f0cc42a4406981c2025c75e892b12a223f40d38069028e0d447be409b81360bea04ec48d013a0f34738413f8b4a08bc473872113321c0c14f406981c20c2c143826504b2025c4958ebd00d20d4409f895111fa069c7be413f9256254447e81a701b2018c0a280d7013a2664473813f1ed2374422b413f835a18b44c6406981c20c2c143826304ca0bbc0c1809701b2183c362827f029201a409f80d70986009404e82a90cd218f427f85b31b550aa62ec85d30aaa3c4a14dcc17181a074c60c427f9256254447e81a701b23af403180d70022023c2b18f7b0cd106b6190829f0dfe1ca44c6811b0551025e04b80e11f163cc4495895111fa06b40dd853d1d6a0d4460541ad834e0b1c64e8c93189e30140e98145194a32442ec829b194e32a4103865b146d025e0b480d91f160384185834d012e0984143810d015e00640a08f8f1c420ae2072c3f70b7213fc771851f07c9025e1a685490616038479880d91f1602d4050892b12a20c840d680e501c6025c0088017001e005408680d703720a1c16382ef04ca09fc501409781423e2c4958951064206b407180e501b202d471680af0032008c012809703720b1c50185ff04fd0b1e0d38c9d03a2324a13fc06f04de183c13f802f058e32846588c9d03aa14bc28483b31bd6153a163c5d90aaa174c1e484fe84ff01bc1378c951926328403d865b193506b63748dad11ce0a7c4cc40e182d20d342a480e101b214847c5819f0022003c06b8285007e0d3413f81e906163cc40d682c7037a13cc278861b04020b8c17d848b08fa10da171c48908f610da163cf8b1f1e0adc09985e50c9a3614278820111fa0b8c1638b1d05f50b1e171846516360bea0d6c33f0d8a06b40de8dff0c7e19a20d6c29304de0adc32d81ad1962323c6558467195d06b6163872d1bc206b447e8465839a072c60441ad991a327c65284651945038606c85211f16067c008800f01ae00fc02181b9035a03822a4c6b51e790386501892b1e6225440d380e0835b03647c58521033e00fc0218011001e035c1428013069a00a400b827f03d205f418585ff037215242ec892b1e6225440708ca1035a069c6588c5119562e446564549837224ac79889510ae632846598cb118a2301c6558c9d0a0614bc1d6854907be3432650c8fd034e32940eb8c048ae715542e980db09fe052433b813f05f615cc2dd40e1989e32840708c04889f103c25c844e836b170c7ca412f825e06d27cac5c71db93e4e20b86330bfe3c2a781c5891e0613fa7c8c3c71ed11f1619584bb0f8a3ae27c7c26105693e367878d048d2f194c34b8e868e1b11d438641a18342035a7b4c4c307e130767b48c1c891f130c2474f8b849a0762601cc03180e074c6044cb997362fac0e98b5e996b150c03581bc9817302c65c81d719693e262d282c89f0f14ec3274f8580c6023c00880d691f3132456d88f90d413e0e25c832b16a2046c3e2427d84fa0bea7c0cf0f04c60bea7bfc14505711eb62f786668253132c787816507ee04a43d64f7d9a4230740e88cf29ef73484679828d03a6196c6974f7984c218ec15b41d983b225827bbc6270d293dd67468ec50d3938760338e1c83b30cfc0ec4f738c762bda6e0c3391b813dc626183370c963bf27b7c3371e793db63d884529ed73b140dc806d08ad3da660a81c918993d8e19e8f618d5a3cf27aec3030cf93bf62de86a28e371c6c380429d834a0aea0ecc0d903b23c7c14e8f6103b23d8c77e4ead8c4e)))) (q (q (ReplayFast.packedGroup 6 0x4e674681bd066a04e46824ebd89660c7c1808bac9d1f12cc18f8bac842717541094d2580d63492591c483091a0fc2109cb230d8a084c7004aa383d20f9a37fc49910f91bae201896884273a3c109468b892e21ca1aec14f0dfd0a562cc8c1884272c8c36284cf02e6132c370815d02c2034406a84cb029e2c8c3628ebd061e1a2c26785dd04960d744518d2504260a6c44386eb052a2e7c5778bc5075a20ba109c4cb06ba0344065817d032e084c55181291e023c4a7d0c4b309ad3e067c08d77072a36327c7c39318693e061d083ad1ac93af659186c50bba380426580d506ba095c7d186ea87930c0c1e442638832098a72fc31b0e61391618083c89a4b3af47108e6696472c8c35f83110ce2133c0b9814f09960d7414a4b23813a133c1a886c6957f04cc7c74aa389960d7445d4889880610044b448879112349444348a38de60df411b851f0519215628c8e450b45214e28985170511210e28a8e68907f18b455147d99b5e1cc23ebc301122d1bae45d88c68dd30c7c6f346d78632379a35acddf0cf90a3e24b849512ed012e025828e8d1717741df453586223b7434542fd89662c8a14ac17302c2231c6e588ba822712ac1f240b38166114204ec5bd0592044c04e85db04a6092c14a83c7094e06841f583771c590a5608982430496094c04e86a70d6a1ab42de8f811f4a14d40f281df00de1a5c264835d017219cc267817302ba051c19e8abf010a397c1468f0f0bde372c17e87d7052a039c3ec42958dd21bac37686d70e3a36cc39f877d0cfa135c4218855107e214c237847105291f5e34b88a31f421f5a7d2c11304a6027435a84cf1d1e05ca7d1c17d02fe07b27c0c11304a63e027d0c40110053e0604e86b5099e05cc0ae808d1dc9044e0898eed8b7a0b2272fc261066e0ad24ecc32713b1044e078811284c7098c72f4c9189ce3bb2351c31d068d044e35a84cf022605ca34bc499092e25fa148c06b0d450a160f48437050a10d208ecee10b45035e008800f01ad044e2de82c9013a1a5c648811d1e8a044c01d86b501aa0a44187825685231ad414382ef0522095a451c3fd0806228a648ce8f01392a5e2008a968d2f02742de80d101aa1a8c264835d1d560cf4356815d02223a3c0438c911f1e13f427b86969d1f04444634e65893212544c4409d8b7a02741644dbb8606266a68ecd7f1b320e8461e46a389923a3c71083370d450276078809c99e339941f84ced8a360df2609c3010606246204ec5bd013a0b22608c11b04211d366f48158842312d41088158813b1ad4267809d02e5065605388e0823b00fc7a241039da2375a04ec5dd0bb613242de835d0d4e1ad4356833d1d5603541f884871822092c04e8103023a07b4042814701960a342f2861b09de3c3c1118dba820716f42648eab06ba0984324812b15c605fc3a688bb0291027624380d5067a053c264835d02fa06547878263013a0a040ae8102982319cc26485bd06ba0cf406a82570426053c1878dcb07e20f1c06588bb18223954463429b982633c467681c903aa0a6a678cc1303ae073414d4ced981e073c6764c13982633c40e281d1053533c668e81c71845304e67c8cf10396304a463c15d029122ee08688ba9113100c1fe88888427053c1878dcb0426065c7c048bb82123c3a147c30f008a012414748a39176231c451831b1bcd3c8e09684529c770c04181883e9c5f12647ae4ab188062ac270cc73709ad379e181823d1eb9218625a831d10c12a6e55084631535371e1938ee893530c6c6fa87311351294e201840114a5349620089ea854b0c8415242cf896a0c741674aaf851617945574c9182ba3c3c1318e88955f1c84791489b86020c0c44d469588061004557444d8962113208ac01b001e04522fec5fd1921162e2548d24885f2b6c264842f0b160ac22cac4bb1b5a0d2c38e81590d2a08a408b859493a30c7c18e89d0885f10bc71782dd0d3d32c671d83e880a311f46f380509933096c7844c9386623862552c381087500965eb802509fd2a5664989e513c20afc4f442af952a2a02080c2af020117a66e385e9092106be1628aa4804b06bc01280d69807300c0eb8c98992b325465881d5180509b613682fa9f3f167c7cec6070d09040608085eb8bd609b264dc32319353e6e0a688e68f0b1e145a84dbf9b7e1ee27ccc6111cdd06c605e81b0853f0ca414f43ed9bb23ac471d8b5d19160fb27cbcdd91d621a127cac30d04693e2e39c87309ef728fc15f8a469ee70bfc1a34f6d860619fa798c6331e613cde319841708a13cc631e8ee29e2712240814f0983de0c143674681860e1a02779c63d08ad3ade38b86cf04e6082a2a4c6fd0e021b3c38f82590a92089a749c72b0c45168618985a09cfb36bc6064bd78046007406b41238c761a8a08fc1a517ad00160918005023d2a5615f8a949ce304ac6824235895208d272ac03b0161390e2cb8682965b0afc5964e2f8f0e1676255859c9bd704ac2804de78aee3afa2cec59d0c0e1a0a217c4ab085e1a1c2c5859d1c5d37162558597037d0aa62558597078e0aa26c2c6090cd5349630486829a1b1a9c56e4cb38d4a3dca657c1ef0636089c36781a504b22b8a656c6ad1ee52a1612d8a84965b0c645a5422f8c762cb2115c22f05aa08aa320c6410266115a655c187122932a62ec86689933074464c4ca78c1a) (q (ReplayFast.packedGroup 6 0x147458882338aae13fa03bc0010465001e000847b0912001c73d843500ed11662968cee884300045f68191162d0e2641a838887b727b42108bc280ef01dc00380011cf62f340ee8bc3084227b44fe8563077100ce0198fe486c7175c5e84077800e11641ec83db00ee0d8a1b2c51700021d4458a4077808e000428b8751000201dc58a436387b60f6400081dd077227b41b18365028e137c5888ad900ae2edc71944df800206445f2878915f111660008225106a07744f586770cea05f41dc8517071313fc2ad89f8800f2cdc59981dd00020b9433882f302fa0b8c00385210a2e1c845a083b90865001e33b86750906122400384511686110c41c89ef1402018664a84fe800f001c2228061165614dc1598b2e800f0b8c33b8675090612241c4845305662cbc0038e1716761d4c3c9870a800f19dc33a853b09fe001c41b865b08422d021c4c83913de13fc29d83b880c319d43398441088a2cac1598b2f00c20e24661875305261e4c32b870b0a762cea10ec5210439041e221810708b10bc6178854c886727cc4f685f713bd0bc657d81cf16f501f60e5807c843b000433a86711cf60b8c30d41dd871a077410e86f31fb90896000848d08f60f9c0c883e4843b08740008eff0002123423d8aa3091a11ec2cd83ea843b08740ee8af5176a0e7c7f0421d83ba383c57783a1175d07760ee81e780c6120c24683f283bb0e34000803f011e077412781e883bb07740f38bb3071e2f0a0f3c3a307222eba0eecb9d173e0e5c5d041c38de60156000848d08f608747e983ea80030774000402b89323f02003c6750ce6193432784410526001a000c00103ce1234241872917d5001e65d8e16800301540f28001000e2b840158ae88347010c10b802d81da1952015c1e515d60794015870b15e100ae1c980610f5d001e0e180070742137c1d080570f5d001e0008b9d00aa070c1d6850700622d9c7ed8793057a2b945d9400180aa00040038433005a0e840e181a305e200ac1128b94886700b4219854a85e30bc42a986710a06141458b8bed042e0f8c64842f1838601540008007005a068c1d08dc91fb5068e02b855316d60bc40158b01042e068c5bb85050eee1e3c7058c5b16f214fc5ba85af16d10bc62938789043214140d18b76805b0e8402b81c3005a2cbc7258225857a1e4c26f402d8742015c2a9854703ca070c1df8e57074200b41128b37166a0e0c7318b3d1686140c29f82f1167d152e2a381e5077e3932293cb730a061e22112c02b005a2bfa003c00103ca2b840f281c315e20e746e7400183ca2bac0008bb90bb62f02000c503038601542a9852716ce152c5de853f17762bb43c787931b720af41128b2117660ed40038001160e036410b809517452bb67f18aec8a97152c03e4ae5876a2e5202acb8100aa079c5c7405583ca2b945b1805507421ebc5768b930bb62e6a7f2c3df06cd3f8e1da8bb29fc32f541d08af09fbf2ea41ca8afa9fbb3f745788bb3072a2e827eecfdd15d20e7c5ce4fdd87220eac57545538cee19d40be835b0a4613fa206c3d90a1a154c20646c1861a1b02719c507072638ca7edc52f0a9d3f5618e84b517593a9618884a51d4937de1e38df69f9f19747ea81eb1f9d3f665f08bd1072e2f027ebc297108d01260248fd1808205227e7c65d1fa23f3c0208fd59fae3f647ea8d929fb30e7c1d88d8a9faf3124621839718753df67be81cb038a30527e7c65d1adb3f3c6b64fd18cba3f447eb8d930cba3f447eb8fd9076219746c54fd98cba30ea7ebcfd7072e0e7c6214fd798923f561cd8d9e9fa319747ea8fd71f9f3f447e78d7c9fa30e5c7e84fd79faa19746b6cd6d1b260e8c7e84fd5871a3f542e980f51e8a0b227eac38d0aba0e0473484a70bb206fa7e9c21703d13bfe10b8efe9c2f14dc70b4fd19aea0e446c54ec9863e12dc76483c89f9f0e3c6cf4e19896638647504073896a135c0398b549f9b11fc26e4fcb864a2c4e2598b129a63357c68c81c51a613f266aa8d1503a231227e3c4631b3d086e251821b09b93f1618686848d831b043434fc38d8a06d27e0c4b30606135c3bc877b069636cc750867d1f7f189c3d64e6f84c239ba7dec6bb1d7d3eee2cb8fb6885f1a942174fb9861a1afc7974f9588223eb41b5814507751bfe35d8f948d17125443a86ff0d16165c43d8fb78d6e162a2e3c5c71dcf13241f84c958ab60ee2035c06b1dcd300e6018c949f3f0ca417e436983aa0da203cc02f00f13bde1898f9e8def03d437b412582160492603c4991ded03360668c0696b30c145ac43fb89760fea7dac97908ba25da520c32514813a2e2598e8b09a933c62618cf094930c7c18d831914913ece184867c842717541094f158222184478a8f589f631dd44854213842603c416442638212098a7d7c4b3096a12c44e64dc78a3e0e12528c0bd1b8d29365208a511f062932723c0bd1c8d3eb626184529f57133c12681729f53006400780ae8e9b1d3426b4fa794263e0c5104f03863a1cc2610c045070107fe0ff8574983f307c1c98c209a8b34e41ca8d448a4b183c292404b80960dfa292c1990a4907e627f81f91e053e3e7c08f8e9f4b12cc5d64f8f985a3e3c6224f13890e11e421c4213842617541644e199c321f3a589cb1309ad3a2e74587789e0312cc7504e71866a39c2746c3cf07e5341617382dd0511) (ReplayFast.packedGroup 6 0x277a03cc2bd00f22f820a1c6750ce63e1a027c4e70c9900d65cd80011fb20bb465c8beb006a2fd42958422806b005c5e886770cea00d45bd817f0dee343c2a184ff16320fac5f8851b0a522e445d4403580022d7c284852f0a9e1e443c78df31b7200d40278b4502862d32211c00116be14242a787911be600d40a38b4485db005c7ec8b9b00022d7c33b867505ca11ec33882f3091207ac2118b7b038a20bc1768bf50a7613fc28988530a2a2fcc21a843285db0bb41798627056e278a211c6f70bb20fae5f78bd100022d7c17b848d05ca11ec1f58b19043e0f741038a26884337d46d7829e850f0bbc1708286841b061c10643f585fe1c221b1c31f096612641b143df89821a6a03ec4b300f90f6e35d8ade877b12647d941d5983a071c0ea8d2e875b075c0e98c1487431b142b1866885b70534337832b05b50e26369867e86cf0c6c1a3436586223a8a1b1c3030e110d7e15f82ff1cfa328a136c20104d90d6e24c83031c710c8e3538f6e85e30cf476942e39b5a328a13fcde909a506c619381b084670cd468042258c22342a10ec3130b321a1210cc3131d09077e0ef8d451845085e35f86cc83cf0c2c74c41e584c20cdc13f41df983e0e841d68d3283bb0c0c74b41c3860e1bbc5b641a3889633920cfc4c71e45064618f82fc82ef1dec6d98b6c820f0b1416640fb85863032079c3371ef101f620084d6802f005c03e85631041037625284c10d52137203ec35b0772005e00b87fe80b7188c335403f897a114a00bc0fb00fa005c2ee80dc803f1e8c37380c0802f03ec03e803f071a13d4276801f002e0d6c1c883a90746016c6c0808f0ad203cc0a385d70cbe31e465e8d8307d210ec21183df10b903ee1ad8d6c81bb0d6c06e8d67075e358a06ec39d072e35c203ec03f06b6037407d81eb00f9041625e84dc81f700fc06e80fb03be349a07dc0fb1a06037401f8d4303d636340a2814719ae32fc0278707006903ee06e81e5007d037600b801f071a0fd401f407d80fa35bc1c98d9880fb0e641c78d7680ef3e041cf83b50756359a030c391073a30ba01fc03f06b601846168c35071e30f2030c35b00c20e6c1d38d6480c30d6c6b783951afd017625a83230e99016e01f835b1ac60ea40f58d80807f00fc1ad805518520e5c615405587460e44619403f875600fa021c17902f61b3a01fc35b07620e7c6b140398c2e39ba019c4371d2210e2018c38f0e9200e2016c4a50d81001e31e84508003001c2a980610002001c0f4823f0386154c17682f3077e00b42a18f7f1d6900b600381c3077e015473a8001193a0b94179802d1f32120c176867305e612240a282b508a61942016c0070aa6148c1ad867502fa2f4c2a24007844a001c0168107177100b60038b9d00622ed4016803300de0ef411281dd00020f644f581d7170100c60198007173a00c4037802d044a077433b867502fa145c01f8bb90a1a0f641b3874b0f32010c1018583177614e427f83bb10b1010e0038b9d005a00fc5dc83d9006600c40ee850d06ce1d1c6dc8517000219dc33a817d1cba005c27f853b0a7a2ef45b3807d170100fe00385d7178100ce01f800715d605dc1018b9d0a2e00b411281dd0002041c3a88bb9160e14341ec80330e961e642c185d3177500fe003800115d600fc0f380f906bd00b65d78007844a010c0038b0b091a120c0164007844a001c02e804300b62f140838bc90a0e0774000848d090600cc6f08791170a07345b48b8d00ee2f2a02dcb23008617445e840439646174c02d8b23000e0894000848d090601dc02180dd020a068c58081cf01f62b62082cb1b039a2c7206ec48d09061eca021c48d09062c44016c043042e00b41f9405b964601740ee8001091a120c06e85d500ee016c5f28b6f0a1a1d24019405b890612340008b2300ee017402d8c971bc21e4402e85070a5a07740008b2901f60bc206ec225020d016e02d80dd0eb90176591805d0ba62e9202ec22503ba14b40828b1f006e1d4c3c9810700ba2e9a083c6770ce2147410c85a2820b151c003800101f62ba40e78b650f4a2c8a07dc03f00c603bc1af403780b639da003c007006e2e9c59185cd175100de0038b9f044a07740008671006e27cc4f5858107ba275410b8b04806f00dc1dc40778f4a0fca030c539164500de0038ba90ba22c8a003c22503ba000433b867502fa018401b8517000e0f641c489ea800f00dc28b8007020a0774000817d00ee0b8c33a86710c36188c32d826f17862f3c211810680ef041433b867508f6122421e8bcd07b6109c41b8232806f01840038037020a08940ee800108f6122403b8521087a03ec2968191179a109c67f41919c0a375422c40fb978a2fa41ec842713e901de030850d000e00dc0ee80770a5a153467f8791084637847028bc280ef01842868007006e08940ee80010cea05f45e283d913d620d41b383bd0e9600fc3cc819f0406160c5e98be680c3001c0ee806117920d8c5e2852d19fe108c5e14061800e04140ee80010cee19d40be82e300ee148410e80fb0322108c4f6883700c1064633b867517aa15542b1883109fd03ee000848d090611ec244852d01f61eac5ec8191161901de003810505c6077400080770a8e0ee44f68423084e2f6a03bc007020a0b8c11281dd000201dc210842713da20dc1dc8365000219dc33a817d0322))) (q (ReplayFast.packedGroup 6 0x381c1a940db88223eb2057c6a50469023619886b11da5007618e89d8802b0a8c06c8671002a0c4c0468dcb1df20d44124801c811b0d340c1816302c2005418980d9030205f42cc821f0c6e175406c876d191d008e05e8860803b01443ef401581b2005401180af1b8a0364338801d011a0c34197834d1b9609145eb80da811b060c04684cd067a03a400e8fa30d4e174c350418385461da2046c0e9011a090c40187e103060c043fa418388021fd424b86dd1f4a209a074c08d05460364338825702e6053c19c84af1b960c443218803080203a40bf818315c617f463640e9905a1b9c18f883c811b0a8c40a401d828e007403782a30dde190c11680e90482217c201808d10ad090620083ff011a216a116c8030fd61bb439f82a30fc209041168814848303640bf818302e61fd45718b2d0fdd08b619782410fb61f94018c4b50459007606c86430fbe051c37781450ce200741a8830d069a01446e5401d82fe00740c1817d04ae38ac2fe8c6118b2072463785d9198e31c413a8c6b006231a22fec5fd10920b0c42346ef830605f473646e7907620b44158833107a0c0424b8fa48dbb0c7c18d88448547207475282a2865f053c338832e868b0b0c1a246d38c721b060968456887f130421f42b58d662b72153c4c11d9908f63698815103a0a8c41182b50fde1b041538809093a0c64181818302fa379c1a385ef0e760a246d9830f0fc208f43ba84bd10061b0c59846d390460ad43f7881d0d820a9c404849d0c4e0c64181817d1bce0d1c2f785f70e721fac1a58d051e023d8441342a78c4e0c64181817d1eb20a8c3f58815057e096c1a1873906961c9c78082a7104e18e4407811b1ec61f6a360c81d056a1fbc411817d0d823d6436986d78bde3d1a369c2a3102a12643f586cf857e0c0c74a867c8d831b0441386cf1046202424e81e28d9f2074332881d0d9e1b0c40a46cf903a208c360882710122e5c3fd846306c51b0640e86c10bde1ab433246c19046202424e82b50fde1b5c41142b5856a207221fc6b316610ad6411817f087e203c0c18ae30fb612e418182b5022e0c7478d8158856b05fc0c182b505760cdc3138ec9104d1aa622e87088d471b641e4423d901e208c3f08e3b0fde0c6411e87df05860d0c39c873b103a0d2c6d98b510eea209c40184c10d5e2cc211ec7ef0632208c404849d1c76207411e88230fc23ecc2f785650d8619aa34fc49909a919de25986928cbf12646f34657858233f213ac17f02fa000c6318c6d18aa314c13a8fd6865f0cbc1868dca8ca312fc32842a38b8a208c0b882a30fe9195615f82cc85471fac151816b0fb50a8e361830702fe0c7432a882709760f2439c8dad0696314434881170c4e0aec3f782bf0546348232ac31d0d86149c3f782bf06821ce46d68ca31d9e203a328c6c309b9191e25084dc8c871f8405388028c6f005401180af0b42323a30dccc51982340a2fec2c1058a213a2e2c6b90a6510fe099843e8b872e6c6e545358bb63cf222cc6370c62102c7db40b18b0a02c435084750902378c170857481630b741748de308f215d2010c459004101de323853480c3185c6da405580ee3e3c02a80611851003e00c800f016116d626186248b5f08943798f588b5b19b424e87348b130c7478d8e468adb118420184d88acf125c18e855b8b02151a2a9cc0b0592045c2d287c48a9f144c6eb40e78de2039a28ac4b10a291536323864305e5152e25a8e468a8f0c0c7824543896612543698b6c803f007c2d545378ace37f229ac4c50d3514ce2528e728a5f13246fd452d810e0204013447d8d0e11d423e869f1b961142202c399080a384c73b452b8a7e378c2b682aa8a4f18ec5a7442b8e5610ac311451d87d22d740014215846a3edc16f82dd042a1a742db840a8a2f0c0c3514515892a13521e6c4bb065636b41a58afd0d2602e42d28b7c83f313241e685c307ed005e00b81f88a1b005c29a4509802e22ea217c017085d141e00b85fc826b005c09a4223802e088a282c0171e61140e00b85c481cb005c0724129802e04a227fc01717a513d600b88f889db005c7c640d3802e034a26fc0171e1d120e00b8f0c85eb005c17a447b802e1b7222cc0171d39114600b8786886b005c2c44433802e16d2211c01717c504de00b8136821f005c087440b802e3b7a1f5c0171dc50e2600b8edc86d3005c70f42ab802e0aaa179c01709fd009e00b802685db131431c869a806f0e64205803685cb12642598388857b01041bf42999c420ae40dc42779b9a2d520f1c5ef0dd1050e01d8e2c80f714f40f18e1c805f00bc2ea8b2280f338341a140359e121cea017c02f17d600d457d800116be0da45e0402f973600045af803515f60b941798be1028600bc5f982890cca09dc539839f178100be00b814317ea00d457d8b9b17c200045af81d1005e19dc33a851300f213fc29e8bc11dd62dea03cc14317ea00d457d8b9b17c201e40008b5f02fe2dec14c807b10a209d41d58b450b5a2ea20a1c01700f22e6c0008b5f0cee19d417282f30a76050c2ae865b1f9e13fc5f9828904ee212a03ccbc1002e01e40bf86770cea0bb45f5853d09fe078415e42ed80022d7c01a836915f501e61498b9b00022d7c01a8afb03a22dec5e0853300f21c3a15ecb9b00022d7c01a8afb03a20b9417985130a2a214c5f98fdf04ee) (q (ReplayFast.packedGroup 6 0x106402284ff02510d562b78de2864b16c405842d18c9601c20a8c4a702a103a635180e9102d054e2238d6a81d31f2c0a9881f064a1ff4017846108c6204440584c31d9e104441484b305a21f540b387dd16b603a43bc880507fa135a168c81f02a60c943fe846110223b3c414846310161b9c3f38329096619bc208840306aa1d44168814d0fba05a45d687f686ab0ca425987c90dfa1a442a586271c461f72192c153064a204422e880b0962207c2b183551ea20ee4045836b0faa20142008bab06ae135a192c81f06aa3b3c32088290fe219bc25983250daa11cc3e487dd0ea204b41b98bbe86b30dac3a643578ef61de41ac83570e6a1ddc3368829042a2092239c4b30cde053419584730ea2045c3e48ead08ad1b5634986910b4a189c67846ab9e6e0ee41b684fe80ef16dc03b44b79b7e1dd216bc5b705d9054e16b88110d46205c25b8497092a1264402880b104a19c40a944b78daa1fdc35188170d5612cc337835906ae341c0a684b68dab1a8c40b86ab096619bc1ac8357063e341c16887088d5720a416b87931021113619e87a085af0b5c3fb844d096f05a43ee444d8fa61a8c40b84b1029a113441487771c5111360a682d70fee1f4c351881709620d641aa835709aa341c3bc866d0ec6209422686ab0c4e0b5c64987f685af1a8c40b84b105ae1f4c25b88290f8a20943b2881f0d4a2f7a25bc66f0ec90b5e3e986a3102e1f7416b8829096e1d0439b8b3885af1f4c351881705ae2094258835906aa13543bc8763089a189c57b86a5103d12de3ee87d30d46205c414866f063e1b5425b86270fe204ac19a8e671ee61fb23e9c6a3102e1f2e24c8825092a202c24b88051f76207a3b3c6a70f690b5e25882d6896f12dc1ac83550c5a1d9c5a847c58cda1d9216bc303093219b41ac83571a0e0b5c384476586b20d5c0a68d068dab12c41ac8355089a1d9436a82d70f9510566fb841509bd1dde1ac83570cde12dc3ab476586b20d543b246a38d461dda0a9c7c506a505461e38e5b0822054c0a887d302623a1a3e9c10f004e0ddc21b47c586aa2ec23d9c3cd1cfd1ebe01780e981e203a23d5c49d0a8d1e9e1e384a30b2e1af46e281130d0601143ca46a3903e1b0c5b886a28f47111c5aa46a38d4620123c9cecf103d1a8e35187058d6613042de863f09b91a8e351870509421af473946a382d60d641ab88250cda127c41487dd029a12ec351470582d6202c414881f09360d6433783570fba053425d87350dfa1b0c3828afd017212ec72387e70b822c923b2c7510ec91e462bb85de86e73eb42478c0b082e10642e883b909fe0dcc26f478f8bde19fc3c4c5771b791c160b787d488e705341ac835708e61c140ac4787888e3b223bfc2971a4d0f2e1e5810e8d471a8c239477782e21fda390c4c91df9120e13087210846399a0b2c48302c901e618f866f03de0c0403c475d95622b0222cc45911b11d4e24f807c8ea30d5c1ac87348e9b158c1e0474b94fe2b242fb8ace8e93125c03e4747888e110c664472981de3d1231bc63705911c3e1818e8e8e1712fc37045fd999233342218cca8bd314642b782f2802b00542fe4215802a0852197c015065d008600a80208a5b0054296454d802a1532295c0150a55005e00a80168a1b005428645c3802a17a2284c0150a1110be00a842e8a0f00542834135802a04d2111c0150445141600a85048a07005428140e5802a0392094c015025113fe00a84fe89eb005427a44ed802a13b2069c01501a5137e00a84de890700542414163802a058a10fc015043d114600a8450886b005421a4433802a10ca211c015084504de00a8136821f0054087440b802a102a1f5c01507d50e2600a83888557005415542f3802a0bca013c015004d0cee19d8337037513f62b18e6889f73abc2438c0889ef12ac72144ef85fe3a3a242c3291b6d027604e8adc869f1774652424985d6121435041c998e6353c1ee8d5e838f3df46908cfd038e309a0bfc70d06c905f60e28d2e804b356c69081c919f90056277834f049200540bf817d01f2154401244ef802a03e42ee817d069e05fc14d434f802a094c3ef424981e200520eac3090eea1604740402583aa307467981cf1a2d00560128245002908f62008cb6804b1f4c3f2823d09fa13bc27d84f7004a00541a8834d069e092405e87da84932c9c5948dca847b053c0bf823d002a0d341a785c31b962dec12481c504a21f7a00ac0150fe908f600a83510fe9005600a823c8e0f16f479d46f7896a16222e1c351069a0d3c2e146f389323a0c5b646f19a7635641d28d4c8ddf12642a34015802a1f4a373c245048e1b745c4404783d2011c21d40078822130c00346dd8942194235cc6b91bd9190e3cc87a68c6f018c07781eb198d182631a8269057117f625486090d6e3edc2c885850d0e198416f855514ae0bca2cac4131bed163e2ae8ca68a4f19947e7866a88f7144c288868288b323ac5b688e2865f1ab479c863b0b6216dc2838664842b1a9422c860904290bde1908f2885eb053c6e041398f4a04e2082c4a1020902c635380b080730c4401c418185d20602151c6af0a4d09d62c78e9a849300045af424186521652116c3051d6d055e1908156843f19c43bf404b99da012a09cc5410271005e27f8016841f0c241074183814e3b6a0c0c2f705e9058e356847a81d3) (ReplayFast.packedGroup 6 0x1f638d807d0dd5063e14786950fba25d46e18e8e827b133c0b984cf00be1b1c2de80a9825a123a036c5991f6d017e02f800708221e647008e230c66163c00b405f899e05cc3cc8ecf00da1064355813d10e221fc02f85a510de399418f80a91d1504f63cc806d08321aac732823f1d9e017c2d2813d12ce2564201818f1b3e0ca42318a4a827b399409e84b3063e063c3498403070e1f4202fc59b09861db413a85df01a21574239805e827b262c4ba84031f8d01b611f84c304323bdc10e84770bf6005c27f863d0aaa151422d806d049604f40dc44198f3214943f6895d025a106428b8fc712b114960968419025a3bcc76788710a4a15747e7875c8fdb1e643f6812d083204b477984b3051e08fc03e86eb09ae1de41a58f010c4e388c33484170aba005a3f6cecf128a262c09687ed0ef61fbc20ccfad18163d4420c808709bd1fbe4ba871b0db51fb66d98b6d133d1f9e200857c8f33133c3f381728d57130c2b186ab1f2102a6231887480bf166c0968b7f0f2202a402f452590e221fc3cc88ab117a14944604799896621c4732879909aa1e0c36c83c910f91e663cc846307fa00ac46547eb8b4a123a3aece23082e005a375c4cf08021d746fa8a5280fb12cc73287410e6e135c03e86ea8fcf04b43f2c5d5091d04de2618373026e032c74647e19b5a0d2c3efcafd1e4a3ae23bbcdb30eee21f23eec4031536118c53d84ef15990e1e36c8dc3068d02a605681be80bf137c0544005800a017c1c3436988c6261a054c3690152009a3aac2ff0ea91f5675585d515ed1f2e2de863e8f871ec422d47b394de2aa42fb8aa08f3f0bfc71c4743863e1de43a187828f33231423188c28f2311dc7304777915e2db4464436986d2009a073c0e709b109f6000827c8ee30c7c1948a408e57137c20c8fac8e37100c2008ab282cb0ce40b246db88c613620fbc63303ed0da61b48d088a2f100c54b41318f861b6428b41279f5a04c4093452588c6150a21ac435002e157429246d18822129c5734127824e009a318ce350262123a1a8c3510045163635e85328047008c4c7450d816a320a011c1570b8a008c4c644fb8e360a7a072c3c70e560392058c5bd1e7a1ed456d80b105ba18c4228840b1f3910fe77b8450804705cc368802312be1634259843e87973c6475784fb1f520f2a21fc31f02ae165c25581bf099637bc0228e2d0eda16942dc85b30d2614343e8843f1ca516362c681568da3055c01185a10d6e263a011c95f10ee008c35782a312f2100475e89128d5f055c32f898e8047257c0ab80231e96264a011c87702ae1634011840112f1197e2cc86b71dee08742fd859f89fe005c2aa85de8b1b34344c942f584c20bd4738812b066a3494571443f85fe24f215ac18b031a0032011c2a31252008c47242a3892e25e20fbc59f0b1a0bca0abc99103ee05c40fb81570546257c15a830302d61e644c987b311c90ad6110816b101a23944c9857912f10a8e357898e82af257c0fb88770cbe07dc4c7830310ee24a421f89790546253c359866d056a1ddc4728913017a055a32fc16b0f9624a20fbc1f7067e1b6a0fbc98d03ee05ca2e5c6ad036907de4af86d110ee07dc11f865f1e3a1f520fbc95f0da221dc3b885cb03ed1dc60fa86d0845f04ac117863b03651b464c686db02e621dc36887710cbf0c0c1a387390696197c2f7849912261e444c98ebd09661a44201862712da2e5c4c746d190ee1dc410183030cbe1bbc1a387410e6e1ce41a5850b125220343c8899309661d4c34886930bc216a42d386d10b051dc618d89288db71b6c122895e8e671ccc3b8400d801a1dc238ac49909ae377c3ba46db92be263c4c6887702d2126412688e51252244c25a854b06121bf46d68db30ef219f426b85ef08063f0c4b64483861e053c130812b066a39c47778509090515f625a86db0a95055e10781ef02ae1c522bcc4bb063a127c18185471bce0d1c2be85790e720d2c7508eb90a6217843cf47db8aca198a3cfc5ab0f3e1d623eac31f06322a423ccc31f063a2732368c7990eb103a607486d0801703a4005475981d21d623b8c0e90ee11f4e0748e4889cb03a427246c981d21b22006c0e9001907de4bc8781122504d60fb81348f9723942108992841f07bc10747c5866e1acc79e46af8d5e29c2116cdb30cda3db433d846d04591e4e24b8ebc8f233d8c4c742a584b60a92321c7790ef60d2c6d986930cfe16943c845f98b06190c2fc478f8f1e19f2271c0e906120cac24c84d7031e1de43bd834b1b662d547d9867f0bc214c4285857b09c51e2605c87068def0c0c37b454986560534337829f017a07bc70886270a910a7614e82268caf061c32b475586362eb2089c5990996053c3aa84ab078e044c395851f09fe1b8a3bbc7b50b7a18c456d8435002e15742ef47658bde1e22150c32b0cde05346d6834b05421cba3a8c19b1bb2011a39ac6a704311a8e208819e8a5f18445b044f58aaa102a0f3c61103cd0cc6198852f0b1e13d2134c2691de1192e7c98adf0c16102c2f6c63d0cc911f6338881915be0c44305847708ea16442c2847d08a20b9c2f6869b0b6e102a291c2251eb218442918665036a19ac22885af0aca16c413a81e88adf00542c8858508e718f431982f286af02842bb81be825319c40a783c70b3a371425585971e5e12441f282dd082e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc4bd426796ba32c2085c26702163a223d2c1ef0e5d1726123892a8b77278412d89e486c3156c72f4357830e2682192c5c906ae0822191c3430f720c7c5344235867e08d2155c7d902b108d63d28a7e843f07bc72f80df0b9105ee192884d1d9611d41554077848e24ac19185bb12a201dc4cc893f0622265435b860b0c96087c11a81b5131a26144b788a30c5a0d843fb82c302f51fde69e8d1b04a63b122ddc915064601dc4cc866f0b751fd60c3817a8f0b061c4f245bb82ce3e6c3c244bb8d6e162a24dc6b705110c8e191816711cd0c8e03b8323127e3d942c5899486472454191864113290c8e7b2899505120c8c162817a864726644c689850936103c191434180060f7467d4323897619bc0f782ff029a0c6c1a087390e761d5c38b825311fa061c10583d7041101de495891506463bd403b421f834e05ee12988fc80ef01dc49f847d132901de0b388e703de0c04353895106be0afc4c68561098a1ce40bd80b90b7a3cf43da80770b76092438682dd043d1e1601a89508a9b1a9c03b854c83530c7c3c2400d835206ac006421d8d4a0872091c33702451e960d78a028bdb07bc3d241f78bda07da084c109021a009a0bdcdad1e9905e60bc817b0e5d1f6e1b08c768f4b075413887b68df3037c2b042b18562114217bc2f70e720d1618d83448d37061c62f403586360afc12d80350ac11a2605c8f88887f127c21f45b7857e096c03c455b85421ce222fc45f089d10fe18d855a843b0c9410c821d1dee10fc23a85b687f738f407983fb03c9162e188860b15be09842c885850d12108c3ed42898f4a162a13ec1871e8504d6187814f066a098474c8c8d05123bbc37c827d084604d22dbc5fb0d3616dc17947f181e2140229fc6a7043a0c9457b80b70a7e0e223f7c5ef1c5d1fb617782e105151f7635b86cc826b04d45e347d18eea21f23e1c62d05f91ece41f8a868f4b00542c8858508450ade33482b9056e15942aa8f268f330c04487478b86322eb228dc51b0a3e3f1238ac4010e291dde43680a712111d7625988ec8e7b24243ba89548e373c0c483469586022352295c32702b6056405c811705921e2c29586948063246c018887e8e1f0ff420088948d5f0ca43378c988a833d0427f4455812e26721fdc5411e4d0de61a58dad09860fec6288b55090e1152140c6a506f109f6140827c887f1a9421f464b8d6e192a28ac45d0a2919d636181b48a471ab429145958cea1652058c6a7016118d600286ae88fb1a9423e42d78d5a0b5a134c63504d1153e32d854e8dd70c04657442b8a3e10aa36dc31d1e690b2e0e982ca8d9f0c6c18f831d13651a061808e388a9b1a9c19283110d020e2423b86850b22102c2a68f0a8d8f0c0c4bf46c18f921bf45aa8eb918a2149457e445b8656116a34ac4c30f85116e2618dad0696056c0ac80b9022e0b243d885a51eee116a340c31107121a1a327c497124916ce18d85b28c432a243ba8a128b8729743c08a0a8b671604377458f9f6225922b7c56f1f6d158618087b8896f0c0c25b43c387860fda2a2c4990e1d14b67c9860f05e507fe1e881fe883b304c20e8a0c8097158c0258f50816702cc7d64005849a0012292c1170b4a189c05c874e8a2f19047b544ed8e1a10f2246c40312e90ee61dc845689130eb462644378ac20bca14bcde30d0a12a431042918f4a0a4202ec29700b90ee620b864e807b010401e843682a3130c0a8417d82fa19aa0fbc68503ee19920bec3b9077e01046e34025804a05f40e681d319e505f60be8d1688e7389422b427f896a09fc2a5405b8f8e016a21ac48d1ed110761838964870f374c340437985ae0c9417943738a5a231a0cfc19f12b10596263812d02c9067e231895c80c312a40304199898613fc370413786320c6c450404b883a04da002c387099e00140b9819f000a133c0b9804b08e6098c096863d1f260dcc21a81990c1e0de468284ec88e7133c36081728097133c0b986a300950e1e267847302e5012e02584cf02e60e1c00243739de6005a025c005099e05cc0968f931de6005c21a860f0aba012c1b9866a88e70274002422b9e5608aa20cc92d0a9623a21c3c09d033f3cb4096824b033e302c2478457196a105c0b08abf1ba10dde2de8f9086d30da44b8435588061b6a10fc355043d0db624b894a86c7104439e42d1898a0b42178c8e308c6237a13ac49912c904f624a895c815b0ddc05683e880bf1a941784005899e05cc3518e01000a166c1e384c3029e017c7c885b30b7204b40cf845708ee12242e1836d07c9017e02f887b00be0014089861f047e133c13a86c7027a1ecc1c38958827b04f44a08e6506c610645698ab7080613ba20cc54313390d8e566836315950e1e2018da0827b39943ee813d14e509d602f80050226187c7b882750f662a6c4ac84031b3509d67328941130e266c2fb86cf12a504f617f892d06360d1c39d8db3130e118c03ecb6d12e50016267817300be21ec002807d043211dc0cf407d80fa04b41b9407d80be258c0028d0d051e017c444899d09de2502002c4cf02e604f402f8add047e00143bb887f0f9212cc45388bf06361b52002c07d027a2b7402f8005031f10044be4005871a05542208d8b025a067c6708457091e105c00282931ba101f609e805f0c3e01f43d98a9b1b5101f611f813d15ba017c03e818f1b3d) (q (ReplayFast.packedGroup 6 0x11741a580f900fe260207cc50b1d921a4c31485f881070c3c07c899f0106044430885af15e63e647378f13172e09947ab83f081f3267c00080839cca262422e8f9f0c4e18b411989548003132c0a781111eb2184425387450872000420a87b0806f00dc041886a81ef3d8c4594083806e020a07ac4b1068e1c2439c845d069623345a888b68107020c077c1630d5a3d02041c86710fa16cc439831b11360d1c39c834b10fe132c25986930b4a1b8201bc037067e28341b3873906960c6c7b18943128a12646f385451e0217bc2018627172e24da01bcf63006d015e6098e650e1100de01b8057010503b6384840108ba2af2041cc1306ce1cec38b899f1236083c4c04057806e0c6c60983670e821cdc02b81570a2a01fe4cf898b196e04443088cf70919015e60983670e821cdc368898b0d560d544ba4037806e055c02b84b30636304c34b8367175a1ce4200834b16a23c0431382331295015e259831b18260d9c39c834b0d261694371403789660c6c609836700531ce41a586d48043089c00ec0b901c1004635b84ab06c9000e12a893f02ce258412988fd00ee093c5088011048e000c16283230e721cec6d6834b0e2e00745688a3914ce273c0c381ef064a11d43ef401d849e2454162801113a2070c336824700ee093c50883230e7e1c4c39d87170e721c7400183d301b2061c2e481ef058e08b405085770af615fc28e801d00421dbc4e34021829a010c784825f08121d7c3ac401d835608a429481da8023004400e86ad14fd00760018011048e28fc3c4824f141e094c7b781ef14da0c6c4f08a9514d615840d38ec68023094c47e82470006094c1278077005200445118a4f154e26f40c381ef0cda0534193802104ce00dc7b78253152a0072010c3050aee173c2ed85930b0e3acc0108a848053094c12787f101f21f540e7834f0566099c14d40118006094c127801104ce00a401bc5dd048e000c129824901de1c1a014c011058a093c655801d8006094c127826719f900461628077049e284412380030aee173c2ed85930b0e008477a83430e761c5c0088a3904fa299a008c2c5049e15dc008801d122900462ed824714ca00444d8401d860e061c0f786f90415004612385cf1e72291c12385cf05da0d7c531400382ce091c1298255049e01dc00185dd0bb20a0c0088a0513ae27844fb89a113ba0074014866d060e1dd42c0814d03de1edc1388d188023093c12980030506174c2ec85dd048e095403b80370022071402b80f5076e01fc6ff8d311a52348c63383d9040e28b202bc1c70ed60b2201bc0ff1abe33f46a78187145a28dc0e483d90ac615746108d3e800703e4123825304aa093c03b8003006e28144eb89e113ee26844ee801d0cda0c1c3ba814d0bd900de00881d103a630dc61f83bf01060e5c622401181ee0b145408a0f14ee047451f40038022093c129824700ee095407f80290202274450883430e720d2c01b800316ba01dc1e081df010500de4e88077030e06bc51c8a2d147628dc5aa849f0c4e1eb40ee400381b233f467c8c0f000600dc67a85db1806015c0768c5906821012080ca23030e03de51181d5153d00a650289d713d227dc25b89dc802303e4014834f039e1f54123825304aa093c3f882b300ee03dc0e5810105660cf40a7867300ee0a6c0ce819b09d20044100831505f503de07b8f631405073e2e785db016d072e50289d70b0227da07bc1cf01ee07340eb8c1a81ef34b40e58c4a8053095407b802884930a6c2de824883f31ab40fc84510f69073e6ab8c25039e347a11acc3f1a3a0e7461941af86ae2692041cab514522964556843f153100a60418077049e094c12380290bba0a0c1488a03046a06bc67e81c9030e28b2148c0290bba020c2ae82b10f6900a61238253049e020c03b80d90b7a177c3568a03049208d40d783d116ba37640cd8c8b00520a443a580f11c1213b2148cd5d1a9a1bc42068d3a84930a44164423594da08d407f4037806e000a0eaca4f154e04760f781d481ff2a045078a77147e12dc536409f934a0d5c4dc4083849e020a01bccf9006e33d2041c07704a63ac42ed85d9048e173c648811d01060cbc1768a95037619a431380f9053626844f285bb193627fa041c11d013e01dc1298eb10bb6176412385cf1922280c041833b07a1020e12486a10d3a11fc23a80ff0116020c3dd859d0879047603b82470b9e094c648811d1e722a540dd82e90a323b542d142e980ee094c75885db0bb206d467682e907a303e414d42e9940a27844fd89f10bee1bc208ec07704a6176c30f811d066e165a08ec07704a6091c50185db0b9e09242ec869d01f203fe758867305363dd471082ad00320c547a782fa813f01dc2ed85cf049217641238253192219cc27e8315013e0cbc334866b0f8e03fc2188507085a17a42b884910d320bea04fc07704a63ac42ec8c91140614d4174833b053601fc077810f013e0f4424384790239167628c861c89fb3ac403b859d0d3a13f408a8e208b3b0cdc2ce88550a32016a2cec66b0b2f2a543a58d6089fb051c14d88fc80ef093c03b8f670f71117e08d862d08bd01de48a89950fea01dc055c5970d6e12ac34185fb1f7616746e28def09fe02ac27e85de80ef05b4536807714ed1fd64ca87b90d6e165c0b6825312c2099c3fa88fd058a33f23dcc16d12c2) (ReplayFast.packedGroup 6 0x3e60cd82f902a102be00088e880ff2474005c92d0002002c03f824d015e03e446b419d9eb21194112419788c6067207cc4b502da1b1424c8869120a24c43f183090656138c38a8403124a248c7e185630d56184432189290a2a249a057c0af11ad03de7c985411c9d02be49786c50c16192c2c58931006e3f0c494891f0656117c491407f812e002a01bc92f0dfe249a005c92d000200dc005830f015e248436781dd00fe03dc0eb891e81ef00044968037001602bc49086cf03ba03dc03f829301f224a449381df02223d6411286d1071a3cfc0cb838081ef01fc1878679039e03dc0ebc2611f32249a07bc0f71141073e31a82931f0603dc454407f893201fc498891f0c8224a422e82cf0d123a2a03fc07f06061264498874303be118c59c40af800224b401b88d71242148c35681db03ae249c0578131148902be18e849912521174608407f826218d2005c92d0002002c7ac822503d2094c700400b83ba24b401b8001015e248403f800b039e249a098c303093204c2005c927120a1104498800b08c6077e49181cb81163d4203fc92d006e000405781dd12420c74181849900fe072c098802280ff298403f88a4839724840e5831d00fe21a2005c31d060612d424c869f059e084417281911d161dec3a180590afe36cc00585f11c5d072e45481cb0b86118c3558a5a821b04340a440bb893212d438a832b029a19b422e840f05ca0bf47748d070afe15ec314862b01761cca0eec00111ad02be29188d712420c0c25a80af0d5a076c0eb81cf14be290c08d86db0586094c4ed41d78d5a098431d8337056d073e1818499125204c622e8e38815f235c49084990d5a076c01180af08ba118452a81310fde06d2057c31d0422045c08d81e5039d00de49680371ebe24ba013c36f004d00de0e4892d000200dc49782251eb207a40448ee5022e0c4405780610072075c0ee8a4c83af26b40eb89a283b70b5c56a82ed0b6214b201bc001125a235c01b892e81f324c47c1891e806f24840ed80f912520c7425a8037005224c20eec4db1b5a1ce401b41db8c161a9456a80f91251075e4d986cf135e26ac3df8b5083ab116c39c41cf941204e452141cb941604e453040f9806e03e449341c9800238020b0c6cb1e05057e1808fd482730c0424a8e38806f3c0c4824001800200dc0b4892081df05a449a400182d2000401b8934813b132c09c86e0800302740b3803702d20002073c45d130d00064b180010022256c305831110de1adc7af864b01de2b7c1b281b5121602d44ae83e112b2029c3ed400192ce21bc4b280e7000a120c4af894716a21f3c39b80010ea6256a000c483128e2d443e78737000214544ae40e7865212cc48581ef06123b0c4ad81c9128e0f1c24c815f02c2039c4af41c986520984738823315c602e431381a50d221f34113416189322d4431687c916260bf46d9840308ba25643c7895c81cf053c3d0819b0d5602e4284895d118e256403784630806039a0afc4cb05ce0b740b0815f1f320fdc4ae85a51d161174605895e838f188454141af89be038200ec5a5003906ae09a86e0834318b445c419d8806134a0cdc3531f2a00ba0a1c353026a10d201bc167006d04d62dc83c70b2a13fc1f58375034103e609a874080bf0c041634037806e24b402f80371281017e02f803710f503d634587090602219a02fc0f500be00dc31a8671052a14fc0898143051e0c6c4be8401133a03e44a9414384960bd207ac037028603d208ec28f12ee262c08e891081eb1f5c1b387410e6e25f43a480f482c7125c4be414380be053c26584ab06223cbc6e285730426050c0724137892a261a02fc03710f600dc02f863513360c6c24c84b106061c2422e8cb70802100c3778577026d017e18d8c13068e1d0439b803713361bbc2bb805f02ae145465b8403080204de4be89871c0625c202fc31b18260d1c39c834b025a017c07ac09d1339017e18d84b30fd61a4a01bc05f0cbe00da02fc037067e017c07a889f097611f435b864b0d1604dc45088a90d9a008c31688a508ba0bf207ac05f006e21ac19f868b10ce12ec23e86b70c960c043668023063603d207cc62d1625017e01b805f01f2247208ec4011d7903e6305890508fa004435b81b51262193c5298ebc80bf00dc07c833f00be008c483811d1cbe08543a0893b026b1cdc28a411d8d6e241c4a28e5f0e721d041a5873716a2145449982891275017e02f831b120e251472f84b3005103e623e833f0c96008c07c8101892603fe35b836481f312c4305831b0976004435b81b51112135c5d6877906020d2c041c91b16a2242201bc037010503de524892f00fe24c2041c8691ec624bc498831f00ff12cc24c8de70dde0f242a285ef0a161ce4201834b0d263c042b586270a6217842d58b970f3a21043e94037806e18d403f8083116203dc31a831b060612642588de70e123b242f784610c4e2e5c45640839ec612c4101831b128612641818cb71bce1bbc3848403080217bc2bb845d010629f453c8dbd14e903be3088f991cde19ac3328265194101fe03f803701de21f443f868b06360c0c31a84b10e12379c76484610bde189c3168135172e22d2041c30309620d1c6f386ef01061ce203fc0370c6a0014077807e81070d2c07c407f8962080c18d808309320c0c6fa8cb71bce1bbc38487390802))) (q (ReplayFast.packedGroup 6 0x3360b68039021209bc023800702fe0c2c00580cd1cde17bc48b899b10f63ecc37d8e58819b254c7c18454807309bc023800b0212001c01c8131122e258c72f80cd0e7104c610b810984de011c00088e9042a09bc0238109000e261c4cd813112c508560b6826f0212399410a42258016088e26a81378f061b6472f88dc821309bc023800111d204dc1378047000e11040848223001612c426a87830db2245c06fce5f12c5017e72f80df00bd088e0b682231f720a3a111c26f042b011c005800708820424528887a8113022477242079f062552100cf830236077c10841fb88ba3e0c50a41df9466117451a41dd943e117451041db9f4e28920c7c18f11d9064625a84d503221de44c982e312ad011e123804683ab0c4435b860b0d0e11dc34286631e1613d20e2cc0b132506de0e5890c831f12cc18f81dc82cb118c0e588de82a3072c4ac412f9946055a086c95d12b6118c35589588213039c4c740cf8a2a2442066c2e312a5032624c8918818b1184073817f133625c43c7897c812717bc35a407180e21224613407180e2327c67e407183a20eb468b4047848a133c0b9816700e22c3c0234071808e01c40b484cf01aa3c1a038c047095e090c02380c90a0205040498071018a3b4419c82b3019a0bbc17082870fda2abc2f28503036d03362df823a819303240678109118d0316130812b025e140446380c9021101c62668070808f3c741218046812704b40868164808f011c5a38f5b028a084c062866b0cca1fb404940c581aa011c30785ff08660b22049c339118e052415985d30475011e0628efb0d2e02d40b48b471e5a3d6c0668023044612c4049828d008e063c0ed84d6812705a479680d50126054416441b79c121c3414240938046063c04981db09b101ee6aa8d1503a607146d2807b1a550596131816482ff12644cd4087810e0522062c671062205fc130812b025e0d7471581fb036e0424062417f83aa035435b85c102fd075612181691e5a3bec10081df031f008c2588093051e13540c781d4840305a479682010126044430b8f1684033bec7968169004613640ed81df8d9a176c60c41db8ef20d2c147899d16a2251c75e8a1883ab1de41a5887f16a222e2049c0e70045010e0a684d50ef236b43bd832b1d160bf457e8c51008615ac298862908921d6468380930789067e4c58f831299066e1cd8d8c833333742258d7e82a31864302843281ef35ec2258cd0818b0ce40a78c0507120a2a018c3b908a5009e18d8e5f0f0e3cca003c027000e01fc000803102da3ee443b8061854623943f38978806305b40ab4027800e009c0b6800100fe01840628005092e1f9c4338005092e1f9c04b8327096a00c407b8dad0696056c0ac8b550a4a19da07bc7b70fa10316030864b092e1f9c43d406182da03140028060818b192c474406190c6235476188ea804f001c0b6807f00c2001c000802712fa3e4c3628f41098613fc3184027804e0c9c25a887b1c8e1c0c3e786d508a90186003800111d22384013c6c51e823e4c0cc400780fe009c01180c512be001c12780f700c2244a07bc60b1ebe1adc23e81b51226125c4c9819b12d90316013898e80c310fc4c84007804e001c4bc4027800e01fc000806102a2009c0cf81d5092e076c3258c1301ee190406281df1c721b041008db3182612d40a684970e7a244448c87430cfe3d7426b83d5083e16b2100c1ef087e397c2ad895483bf246c21f899e81ef125c3f381df10ce12d407b41df91a2159c44e419f833e07561278004833f192c008c01111d505460ed8027092e192c46e87e710de093c0a1c9670d8236cc2c7402792b6076c32588e1004e190412786c7121e26044a581ef06c103160e585ae80c302bc4b1807f018a01840ef8917087e266a030c1df00c2125c3f3814302a20da42a68311064e12d404582130a5636b438187390f9e397c36a8a3c82a3125c3eb8e388297094c47741438a9a12d444c88cf01ef075472f40c5800e25f2013c4b5000a1e642c48872802316cc46a400780fe009c00380f712be008c1e38011094e2bcc573848b026a0fc2008c143049e004406284991306244c2318b571f6625b42f7808b042606d20a1c0111321049e1e385bd1dcd03de003898e80af100c13f400782a2004403f8027064e049c26181df1826015c00387e11cfd001e00386ab03be3b3c07b8a2b08c628ca07bc327096a397c39c8dad01ee056a02bc011000e015a093c151002201fc01382750d56001c0cf83271dd203de05c8e4f0baa03da003c4c31f26049c0a18007000a052a0a8c02700fe05440ef8327096a08040ad80b90b69015e19384b500ad08066d687391cbe245a0a8c07f004e0c9c1bb84b50b6a3e4405c85a502b61c0c3e78eb91555009e00088e5000201fc01386d102a1052e1f5814a82a3000403f802711ba3b3c35581df05e200444d481510e821cdc59c88ec83b71ab40ed402791ca03e401340f1893223aa013c8dd04c6077c07889a71cbe1ce46d68419110a009c1b441df849e18d2078c1df11ba380407882010966274a100c31b00ad03c6078870683bf0c442b986030c2a06620eec6950e11075e24a88e2839f12644c8419b87fa3af20a8c499092a2722093c52f0f5d03161ad899081871044261808b07760dc409383cf01860fca013c08b0b6a0eec06280c3004d) (q (ReplayFast.packedGroup 6 0x259c4ab84970f15020e0b3808310fd03be49c89350f262512049c49909621184293809309a1037e010814f099606aa067c443088e3352041c00702ce12c434584d70f061b643bc834b019e21bc0418e191cbe041c095862701e621a2067c68b1d7a22aa066c007128102be66f8d9d088a3622014c08b06b1008601489871ec60082014c02902d2008405786d312c502be0148021015e000436980cd1ee2011c166873b1b662db44cd40cd9a1a0082057cf2d005300a40578169121502de0bb8918815f05a40578001005200840b38023124214543bc877b0e3a1d8c6d98b6d12ca258c19e8cb30d4a251c05b8af7064216943138e311d762c22057c0290042059c0b4800701de008c28a877b1b662db44b28f5512c500a60b3833f004614543c186d90ef636cc010802900022db417f865506ce247c4978cb3125900a60b3833f004614543c186d90ef636cc0148b6d0caa00841668f1d14e2255435280468053059c19f80230a2a1e0c36c8007120e1cc418c8f1d1265008601481671222262c43a802102d2257408e831f0e621ce41a586770b4a3e42010c029004205a44ae40218052260c4c5816710ea2444003893b023a0c7c0448731129a1ce4095834b0e3a3c0433b86270b4a0aec0d28f1d124e07bc010402982ce02bc01480cd02d204ac738892112ce242c05c81ef019e008c7358962819f0ca424a845d0a2a3e7c3bc86270e3a0a72066c029015e00040b380cd02d2248443789671216251c3b881ef060a033c2318963021a25641e98401014e012c28640cf84b612cc337849509aa150c3bc896512c61cbc35b8bdc819b00a405781671bb605a424a894700461dc422e87c2805302bc00082ff019a00a473880b9068e1ce439d871d019e11bc23884b312361bac49840cf815e000406682ff067e059c014812b1ce202e406f833f019a033c011887f10ce21a425981ef0fd61212067c495019d00a60578001005211bc23884b31236255c01a8930805302bc00080cd05fe0cfc0b3802901bf0d1c3a087370e720d2c06f8023092a2eb40cb84010daa03d207fc6b7025103d64ba899d0d562602014c33f019a037c011887f10da12cc014865481bf1254258845d07e9033618d831f126102be0b38169015e3cb401140af82d2001c28a87790f060d2c36c8f1d0107020c06680af01bd03ce0d9886481bf259c5a88946819b25145a88932815f1954722895681132d441a48654808f0afc4a94039857e06a2005c40307fa220a003c0070926022401c826f008e000407f80f0800f02241378047000e000407a845d11c6002c29180388017037c05780cd011209bc01c8047000e000400581010222042422e80f2822312c4111410184de011c00380f508ba02bc06680890072000400588e31eb230640c28577043e237207ac26f015e03340448047000e12c4000822481e711844dd89cb1382272418d8ec91bce158c7df40df84de011c0008e01015f025c01c819d04de011c00380af08ba022400088e2815f09bc0238007096213543bd8db3015e033404480390002002c4768f9f0d8a189c1d088eb077a237c2f78526819f12c435440cd811209bc0664089820209bc023800b064e00e400384b1019e126473280c90d2e04443088f1519ee37c4230852701be09d46098e5f0b1203d439c8b530111037e35881e7040e267a067c10104de011c00583270072001c06f80f3019e118422e852312ba25ac4c48de70bde172a067c0f301be033c080826f008e002c1938039000e12c410884d5022e046c3bd878303ca36cc36c8e5f024e071a079c09701bf033c080826f008e002c19380070962037c079813108c211740bf8159004e16cc2a38de7131625d43b2898082b300e44ae815912b105fe01c898912e605663088f150116084c2344131896213543bd87831b661b6472f896512ce163c336830900870b942bf80428213094c78a40f384de011c0e480df819e04041378039008e001c005830b01be09841968f9901e611740b68989131621d4184854881e70cb4130826f0016001c2588a5109aa1de4396816d10fd037e01c826f008e001c06f845d033a067a06fc26f008e002c193800714a2084408d816d10d9033e080826f008e002c1938039000e12c422080df019e079431d8117042205642308dad0e7203cc0848c13068d04260ee8a1d0a6e3c52079c0f30d620fec0f08f20819f037c13780470072001c00084cf019e042422e81311221042606f80cf020209bc023800b064e001c258890b18261c22067c26104de00e4023800706163e64067832d04c21de4396891a81bf04041378047001600e400380df0a46042422e891082130c9c0a684b11dd2084405c811b14362854336840f099216f41e18d0681bf040401c826f008e001c2208001099e04240ed8c1301be04c678a825302e5037e06f8e38821309bc023800b064e00e40038441033a05b406f820114a22242080c039020202bc01c826f008e002c193800708821f7423e81d50976189c0cf845d089e064408d894681bf11040fd81de815f00e435d83db0c1617643354039807209bc02380ae819b011c00088d4807309bc023800701be033401c800b122e266c18489631cbe16cc39d80c59b66031206fc0df007205fa06fc26f008e001c25884d50f061b6400580cd0072037c48c8df51215) (ReplayFast.packedGroup 6 0x9e7768247004e0024048803900be004c0618faf0d9e001c04581cb122e125c0a6830103de397c7ea8e390e72037c6d6834b02ea136c0ad8059017e26743378f011d721cbc29884470b4e03f42f182b51279022e0458f511259017e0458f5112f900e6061801300be001c46a88d711da23644728301002200e4474849b11b502461238027012202ac06580e701d2039c17f849701822432074c2ff092e3f541fe80df030e094c47b40e7892e001c49b890707fa057a065c49700fe248c17f80c187fa3f52055c90f124a260472f873906963e2475c4091848e004c013805f009b013446f88d511ae23b41fe81371f41017e00988e0804f1c1c004802701160dac1dd40278012091c04880f900261b3c253802700be24b44c78007122e19bc25a814d060207bc72f87390e7636b41a581790e5e1c5c26d815b1d723c0407e85e3064a046405f85a90b4e0ad44a0405f81f2001c48d8931128a02ac6e280a100be094c0c38902804f0024123809101f212d400986cf094e0f4c0038fbb083a02ac06080e7019624344b98df1004e38e2073c66f029a001c4c881cf122624f45ab81ef1cbe19f439c873b0e5e1c5c1398324819711847c18e39093203244aa81ef1cbe1ce47c48240818319bc25a8905124624a449784610932010a055c9751326267c230835a8123091c0048087894e004c00388d911aa235c17f81ef1cbe1cec38b8325030e094c469404d892e2382004c00912ba0134231800902a2258a026c00912ba002401e84b5027a13543bd87170ef20d2c6d6814d000e013449a890b0fe6256c1828247124207bc193821102b6045c02c80bf1dda259c3378eb91f3e16a42d38f090b4a189c12f825d0e9e0ad44af820b0412103c1eb8d06809b002400389350e0e01344b3403d80262372010cdad0696007e3d18c50801300f4004828f003e24440108463036e245a010c0070f3e241a00fc009051e007c3408eed131600842a989828043039c23081cb12d5007e010830100120a3c18e84b5029a007c72f81ef0e7238e46d6834b08ba136c0ad811700b202440e2866f0b6e1a4c34880c10e5e16a404340919cbe1cec6d98b6d06020a3c71c8fd50156024406580df030e094c7b788f281bf017c1ee821e81973ed47b8894a81230534048803481571ab4353899a81230afc5cc401f863a1f6401084db022e007c39c8779020e14540488c0b048623ea00fc4db022e12d418e815b00420c0406c824701561454494801f125a3b3c0e240ab8f061b64083809184a623c200fc34b00b2053433786930d2214c400f872f01820a84043c25f0c5d007e0f881f3003d008618e84b50042045c1554021800e24ec0b08515181624f2004c0070012241c17f80210e721dcc162814a8043244424a8007120e36b41a587070f3e246c22e87df0986244a004c0210012124c23584950122201c180831d096a05346d6834b09b6056c02c8247124e397c0f780bf0e761cbc38b825f04ba1c1c192898b031a062c34980e90b52169c272400982c212d426a8009010e024639c8e5f048e249a043c31d096a36b41a584db0e0e262c34887df088e130c4c14009896a058426b84d500420f4c18e80d90a2a118c203875b0f361ea404887390f6e397c083865516da021c05580090e061f3c34986910a620fe2004c31d096a136c004815a812312d40b084d508c60f4c06c84d7080e1d6c37a851500420c0418e80071b5a136c0ad811700b202440f780c10e0e0712060c14d0cde0a84397825d0241024602c811707a60364203875b0f361b9418080090182032c04882a109c1032e1a58eb9048e24c44968929124619cc21786ad0c72131404585630e9a3b4c3308ed90f220bac21540ab84a6240a010c31d000e24ec7c58dad06961c1c010894508ba1f7c261893c80130164203875b0dca1bd4004403d8026238c01e816511d100f600981d71dda00f204dc00711b1021e04382471259021e21786ad125e3a9c4aa404d92ba150c4b280ab12c500f6009818e8043001c49d8139120d005600981d7031d004e0b480150b7a343406f81670042001c05a8315020205742478f63067a1c840ae80d10196043c6868013010e137c092810b04d63b44329861d1e26171a009cf63067a1c8406a815d01a2032c08785bd1a1a1334339814f0026042c26f863f07e20134243803c80273b4404d861d00262a92026c5bd0e4219cc009809b0c92191431f83f11b560bcc243837b087a148402641018b7a0cf43908d0d1ec61334738844d0a023b440a0861d1e260fda077cdf910f5026e27c85eb013500560b48021002a059c3518022802b059c06f801501de04040848401121d04260b388970e1e05a4010800702ce223c449808901e62242080c89d080228ba077c16902ce037c00a80830042001c0778401111224e44ad8089129603ce0958e710216032c068810f06e503be0b380df002a020c010887310de0ff443880f310fa03bc43d40f38eea1edc1a58b5110da3c7421f886881df158c35b8d84810721fc2008980802b005406f890f1236125c0b48007120e13bc485401582d2005406f899d12c6058c75e401582d2037c2588021000e03bc04180150d2e03cc38a89811d7a256a079c9651d7a267a00ac3050962005435b8627051203cc080895b128e125c7e5410181120db475e40f39302)))) (q (q (ReplayFast.packedGroup 6 0x24021887b0806206c01484548087009424c8679007a002c25a8009006a1b1429385ef1f661f0439b84d709aa100c1fe8461006e21ca012c03d00160024012887112e63ee44b48497048a01ea012c02504a20022012c025133600f4003894100120c3435f8fb9000e3e5c01cc0b511fe03bc34d4025801200d4005803d096a1bfc43e840304a2240403a81b10099002e0048251000e00d400587510072002400988e911a61b142b183a10cae009403888db05660204122832d055a0a6201cc0130135002e00580970011002e00988e90026237c0098009006a00f437f80f10d8a149c2f7800b0f823ecc475400b806a004c07887370eba135c26a800b08c200de07c8156806b00dc01a8910806f00d401b803d0086245c004803900ae11740ab808d1236246402f8b6c80af00e425a8495016e1352021c035006e00f40048fb9048a219c24a890f0fce241201cc007120d00de00988d5006b00d44c38035007a0024009803710ea238c73289890072025c4c540398612201c3628029080625ac0da83a10bde189c01c4037806a0024009867900863ee412288e3051e25dc3f38036808700d401e8874806b010c01a8009019a015c5b687b701220de422a405780ae00d44cd404380ae00f40ab80350012004c021805d002a033202ec15708ba125402e88ea8087001c457801510f900d601a80091f86015c36280070ac6016c29085190bde0e84313838d092a00f419f801300860c2433e87b70f7a0d2c3b0806102ae023435580b500e601f425a8b550e2a03d203ec1950dbe2382039c49506123f0c2f7867d0f6e0d2c1d0862710c62d5443f4061892a11742078d551b4a34541658428808700d400480570742189c01e801310fa010c0ab88eb0d560914004808d092a0182021c05708ba010a02fc3790f6d015e0048035092a017c02b80731f7225f43f38245125901ce00484950742189c00482451f72025c030c073017a1f9c0304073924a24c4200807280c338444c0405780be00f401a805708ba21dc43d80090d7e0c3400383a11f86158c122808d0bca18f42058fbd08ee11d405982511f2e0094720888c80af021c00486bf061a001c128805680bf00f401a805f002600247dc8195016a1afc045806100fa2712030c45d00121afc7dc80b5002606541d08fc30ac6091463985e51912018431e840b1f7a11dc23a80b304a2319c0e688d280c3004c03089ae81170654643408780123ee435f8013000e021c4358009092a001c045845d128200247dc8013000e0e847e182450c4e1794303807f00c20a0405e87e71c2229e2045ca510115021e05a8007110206544db807d8802320a02fc03d0026218a02bc8651f2e021a01ac03506d200d44b8805f006a01f424a80090806024425a8057019a1bcc0264091802623a203ec03512e2002401a803d0d7e3ee403e80b501de1f6c4be408b848a01fa03ecfb90d7e146c1be405f806a00f443d4035802600d4231845d001200f400386c500be055c046897511be022c03e8dad069631445aa81170c4e1994334855d0c46179c388407d8f6e01f2045c007126d017e0048013006a118c24a8fb9048a017c46f807b924622242be405f807a21c201ac009007a00d403d8157011a125419f8013000e022c04884b509aa1dec6d98b6d00bd02466ee854311d5022e4a1886b126e1fa446c8945080600a2043c1871a2901ee01e8035008714543bd8db30012125401e8013000e1164021801500bf21f402eca51009b091449740438a2a1de46d68ca3092a250c43587e912660c2452880bb00fe3aa44a2403580121b1424a8fb9048a00d412880b5190e00246aa830d0026001c7cb85170c8234ac021804d11a6221c02e40358012094424a80091f72091402f8013012e12547d784d50efa1bb403d814d006a294447889250306248a01ac30510ee219443f886910e6103c0c3866f006901ee3be86ed11be234c470818310c5017e009800700b301fc43588d90fce24e2026c7771295010e03d8fc8807b05b4004403984ee19f201ac1ef0ef21dec3ab871704160f5c1634029896a15f4271402796922db200ac1770a2900462fb86e8801300240098e008013004c00888dd001202e400a802712c6256c25a86ad0162163c3db8dad1e7a0c5c0ad4027802200544ad84970026237425a80090172259c1958afd1dd200f4381895d0f9e117436a895e802b004400a812712cd0056009801111ba001c49a890b001202e457e86fd0e2e36cc0638921002a094c47a401583de0c140c382c7041602842bb8dc50ede25945b6895c8023004c2678173004e004c4748029002a004c4708009018e235c05880108053004c4748013002a238400480c70396013200ac0131c020054013c4b5001202e418e815b1b5a1ce40038f730e3500560048013000e235446c801508de11c425984b111da23947b880c711b600d446b4015824e004c46a80b911da031c46b808703de238c00a848508ba16947c888e48013004c26781730012009c014803912c500a60138009005200f601e895b12c6259c021895f0ade050a021c90b000e24d41828f83128e126c4b2858f0b0200863db802105c900a60098009004e23744df8007126a242c4b3830501f2257c4b183d31f7600a44b2827512b219bc2308042807316f43868e090d5a07e42ae8ee10bbd) (q (ReplayFast.packedGroup 6 0xd1409d82a481d3039c1cc8c4481cf038407283af072e30da072c3b30762066a070c2351a3a0ed41cf8d8081bf1d1c6a340d18886111467440b1808a344a048c0b111aa05ac04840b1922e02443618091122e02c4485831d01a239cc48c84931bce02442f785270cea2432068c533012102c60b88090813702c4160809a819b091403540cb980e1ba2064c0130101031e14d807c818b05b4046400180023c4203bc00100ed030e0008a94818300047cd40bf80023dea05dc001132d02de00089508167000453540b180022a4a056c001131902ae00088e6813f00044e1409d800229da04dc00114fd02560008a2c81270004511409180022452046c00112c1022e0008812810f00044c2408380022652040c00110f101f600088fc80f700044fb407380022b0a038c09501d63952036c001133101ae000892a80d300044b74061800225ea026c16f00070004001403d800224fa01cc001141e28e45b68a30806b00045078a39038628c2015c001013d00a600082ae803f12fc2484015860e127c2c0813f05b20e1a009c00100d1002e0d088ce800b0004002400986362b5c72c400789721622002c785142d0006004823f002a023401a807b0996053c0058029000e004c00f80050c9e01ec0008921124a24b449780890802247c70c802b1ce2189c2b2806b00b100a60148008806b0054004800500e200a6002865f1259005601e80608017001401e8868800f001c4988005811a00a406c8005065212cc03d80010016002431a80350932005401c80730eaa1ba42a38ec90e72100c20085f30bea15dc315834b0d26169c2c187970d9220043fc8e03100d00e6014800900f6132c0a78039003e00a401a807b000203640048635002a257201cc07b000200d44b1800509320c1c194895b08021d24589877b0c4e36cc36b867c806b0364004863500f6001419484b3000200e41e3804d00e6022439c874106961cdc348856d0a2a189c089859b049600d402c8a8f1d5e2a2a02cc12b0575013601c800900f6044c4b2403981b2002431a800500f6000401c807301121d0439b87490a2a01344a5897f093625f2026cab90cbe2aea01cc009007225940368962807301ec00280d9001218d419484b3027a01f43bc896306961a445a88627128e0cd4738812b0c12034415d824b037a139c4b285990d6e167a00fc59b026a380c05680e1005e007a014c03d0d16002431a800500f6000402680590052022401c8b3908c221b4079887080731e0c36c803880b300f4004863500f6000400a8874809b00f4004887b0cbe21f2014c03d10dd001603d8169007a002431a84b1000a01ec00080870932001c040831b00521d542a384030aee013401e80090c6a005402c400580f6000404384990cf2001c01e800502ae12c4046808101061d52043c087000e00244cf811300f5021e03d8001000e00f404380090c6a12c4045809100521d542008ac700da2b12014c03d0051024617f831b0962021c003803d005203b43aa408d82d201ea045c07b02d20202043c007092e260203dc03d00f500e601c824b10c90206003896680ff3ee40b9407b9f560022039c2ff06cd01c603f892f002a249a02cc007131500a643f800780e200a4003807b047e0002014c0710052022c0004029807a002411f807100fe0024014807310d6020446c402980e21a9c10e87350b4200a4249805880e701c404b8087136a01cc045c1f50011021e01e809702aa3802040c6f7128501ce01e8071000201ca038c07b1ec601c203ec0050046145426b88bd08022a72038c03d00e63434038407b807a01ce04b8e00800b0014004407180e208fc004407180e2266c04b803d00120014011887b125a0c6c11e84b1060e126418d8df50e7603143844071812e258a030c6350011017e27f81ac80bb12ac26582a901c9015e2118668806f00dc555404d9c0625d2021cdad06962bf43448eb880530c4c2cc86a7052e00a201ec24f001100e617f8e9e806f11043d9401f8996007a01acefb013900a6353817a8017080c0054025862607da010c4c301fd007e0a784148013002c0048013004200f401488d5096a009400f8919000e241c43383070802135c3bd8db30cfa245c2f786c51f86149c4864029801600844874025892e243a010c00b122e002401a800b003e004c46a803d0086246c0108ed702ad00860058009006a007c0648919007a219c021891b000e241c183801311aa009448680211c0500960058009000e241c18384030d8a024a00fc00b001200d437f8916801700a4005803d0072007c25a887b0e2a25f200fc0290012007c3468454803f00d40128039061212643c787b7069636b401e83cb0aee19e4014800b133a0b9400f8036807300a4026899b004a002401a84a90d7e3afc2c2830d0d0e184c30082f30aae00f40148007077e09441f780391281013601480091f72266a014c009006a1bfc012800b00523f0c1d085ef0c4e025c02684991f661edc6d6834b0a962d541228930809b267c70880bd0099010e358833080431e3c2bb8020805300f400480350dfe0094005868b10fa3f0c1d085ef0c4e3ecc3db8dad06962d5443f832f011a04bc4364025805225c40148009006a0094005803d10e20c2400382510d8a24dc47b87510cae25241a68245065e248c2a489748053009424c803d0016) (ReplayFast.packedGroup 6 0x2d471b8c5f04a209141268255016a000c012807d019208e41418dd91ca200d403a8bf717f2073460040359f86020a00cc01904a205c403e401982e209340098091030e00f2001c003049a09440b88013012a01ec04e8187060a025c039803502d2015c04f400382e20332000c0770176091c0758019000216040304001818a059c00087ab0005006603b80bb048e01ac12a824f02ce023400c831b068e1ce40558127008601b2075c24f0121000e12980830006093c78a808681cf039c0d18da680670104019837e81d303a40758d73014e366a075c0bf014235e2074cd8f1ad2024c6c34033894200ca073c445088633aa072c0f71ac901761d5805c81c70ea402e407580ea0172070c3ff00b9036e1d3805c81b30e9402e40d587620172068c39f00b9032e1ce805c818f0e6c02e40c38732017205fc39700b902ce1ca805c81530e4c02e40a787220172050c38f00b901e61d7805c80df01e4037409b8d660f7a049c3a300b9021624e808680ff0d440118ebf02ad01e60688ce30896368a016cd971b1e336c22b8447004600b40ab406f99b236342238d9480d3106c219405580aa0f0402e400b801621da027c3bf009e017202bc4fb058d012623b8fcc800b19e402485c50009012602485910b0a108c35b8ca8809301a435b804900f23bdc03f821908f2386c179855500ad012603486b7048e01dc02486b91bc601bc2ef407980d21adc2ef86b700fe01a42ae85550aca0bcc042825700f20604252857509021372042c55d0aaa1adc03f82f300d23ef47e28245069a11e432d82b705de15d203fc5fb04d211dc341407984ae0ccc0fe857508f21a0c6f1865b05be3d4a034c5d300d101be32d82df05ba0ada034c6b70cd61f1c30384fe80bf10842bc405d80d225c402e85c512e5017602e895902e201a202ec05d00de25d202ec06900ba017c43884210ff201a41e485790e720f344b4406f8e0a01a202fc16f00d101760b588de80a3025c036403981aa37aa015c5a5023d00864a089870bee266a00ec0b7034e01aa00cc3030612024a002c0bb00ba00740108005049a01740098019003700f417f808c80330174009803d00ba02ec00e8021000a004c03e80c3047e01ac04680b701b203ec07587390c4e36b43b3806d053e18b401c80aa800b01f40028013012200540304005802619c435f830d048a03347cb805102d20d3400281b90376006400d84f309e209b2002c03501b202d40028c57034e02da002c0d9005602f400281a718c2313c0e881d301ae2fdc632809b0ac61ca2002c0050165008602e80bb003a00847dc876880433ee406c81131df6095a00ec0bb00ba008402f814f01b2044c265801d05521db42ea84f680bf017406c80bb00fe0086010805d04a21da201ac0d90069008602e80d901763434009802100c202dc01e806d057e092c32a80b50122009439d8b030d5e090c035405d817601dc0404035804a00d404a405b861206242bf820a809f038407380e501d230d2025c4eb009d01262528076803f128c1e3801e8073005c0114015807a005403e81870072119c02580ba807300e4046807d030e0c1438c871700b61c9439d80870092017413c404980fa061c1e9820301b202d40538048802b00e4046807d030e0c1400a80bb00961c6438b87250e7609ec02ec2d31695016e06c803900fa061c1e98203016a029c3a88c588097036401c808d00fa061c18283d3040602d4053820d041215dc16a82d91ee61cec391827916b201240438fb701050126213842518ba07a463a40398072004c06c8f1f018500e61018f48806b020405380608053156421b4025814e0242010c1690119005e00b816b01050076089805c802f190409680db02d603c43698f2d025a05a402580170d6e01a4036877100420094046803500520154037801c805319742eb87911bdd0076009866701ea189c28280bf00520fa46fa80a10e721cfc1a586ed0d1e0074071403582d205ac0788013002e1adc0468025078e008479686d300da1dc4337804b00d2059c09684c71c9a0124734855d0cce189c02d814700be092c20e85d5035e3b0412c8035068e02fc39c873b069636cc348803908e21e9201ac77101da0234009803500f201aa02fcf4507e5016e0a4811508e607b40634025809604b401282371fa20dfa012c12d004a121c7d6402582d6005c35b84ad009600bc263814f0922105c01284ff015100960b5804b01e2004c034812d02d2131c2ae805507e61cac04280c301e900860258017005e1adc0b580f1002604b43698169098e053c2f786590f223b642158e930a3237bc0654017809605ac0788013025a3bcc36981671e5a05a40128021078e005c2f7805f0f8e016c1f5851f07ca124c07c808d01e600a207cc06901eb03d469a8d37075e34e207ac0f51a920e946a840f587520e8c6a5405f898e053c2ae854f0f223a4a00bc6650cd618cc282855d002e017a012c16b025a3bcc36981671e5a05a407a85650aba009406585ef0cca18cc07c40259e5a05a407a856502ce03f4012825681fb3cb40b4856502ce15740968ef30bf603e600b825681eb05ac0968ef30da605a43e3866b01ea102c30384ff0bbd03d633585ef0197023403680cb017503ce374806c81e305ac0b380808097158c02586ab02f903b65c38b8303d60ebc5c540eb85fe))) (q (ReplayFast.packedGroup 6 0x122005c00b1a21003e00280010046009400a814500b6003629d80a70ad1001e003803b000200340218063007201c2006c001000a003c012805d070601fc003803b004e1e547348e791c9a13ac27381270c9a05140a3800d051a0234010400f800e00ec000800f1086007c003803b000201c4021400f800e00ec0008045001e39541db808f028e02740248413002d0116022800107c6007a022c027000e07ac2ee800b1a2201d201cc23100c206aa003c007009e00e42e8808a807301b40034027809a01b4000800f000e022401d808f0aca0092003c0150162013a002c039000e00140408027008a210c0274027804e027c03540278072001c04082bd00a6013a003c0050072001c0028026807301a4054803900e617447c84039800a00e41dd40ab917e0b0c45c40398152157c040803f00020e142a880390bba00ba054c005077d029e02580971da1029602c87b48133022401a807c8113010415e8d1307021834026866a8073170406b401b8072006c23d4037806e31fa02ec05d006a39e201ec0e5007a110c2228cd2807b054c667403798f6030c642402f8c7e00aa012c0a50049007e0178015007e00ec01a80891bde018c71385110462007a00ec03507d20f9c2eb84810079005600a801d002a029c61680a11869004e29c808a801714ec00080030bba012471f80230016004c6ce805b1b1203440a28c408027002c29d85390026364406380a1188e18dc6bd4013801614ec29c8093017e03546b586371871002e00080030a7617740248e3f004614e404c85590aaa14f400580a90886362c06a8c3a8017008c0a282bb00b60064009803700160384161808b151902a66c98d9f0896031c67381451891029e00a80c701b63592018c77f19ad00a67a28088800b05142478145005201340024029828a01a42de85b9005200c2052c0a700f20292053c0a7017e024c6b340a79ae2029c6c040a5804a032c0718d62810302942ee8080814b10447d68145009d028e01f88e8813f027c2ed81450009027e2ec804e805b027c05180bf0059028e69a80a71a81027e6a18d49014234da012c0251ade35940618d76804b00946bf80a91b31009605080d91b1900160128004801b003400240338066001204ecde50009010e0218004803f007c002409b8b1a001204cc09b000901260248004812f1f1400240958cea0012046c7a70009022e385800481131e3400240878c8e0012042c6dd0009020e153800481030414002407d8ca2001203dc3cd000901de06e800480eb086c002407396620012036cb71000901ae287800480d312f40024061897e001202ec4a100090166359800480ab1304002404d8d86001201fc16b000900f626e800480731294002403589460012016c0931a6500ae7398004805300a4002804902661f92014c005026600fa013c5dd00a9007606a80bf012630a200dc6bd0009005e2e885d703fe00a200ac0151ade30ac0688d62802b005402e80b31afd005661980a7187900060b78000802700d450040118586254a003c0071afa367c06d8c48800f001c6ba80d51861001e049805d1885001600080070122000c0468081002600f400282c5049601f2002c003000a01d405d808d002a0044055806d002e02b476486270256006200ac003000a01d404080bb00da004c00d803d011a02dc0168655015a020c39c80171b5a02ac14f80270dce01aa008c0030381001603b8003002202dc6f580b9099a0234041822f000a18ec091805900d600ac05d40118102004c01e8003011a001c048801100d60074056835f03ea02aa008c003011a0204009803d0caa1ce438e8039002a01f400881728073000c0468081002600f432a87390e4e02e405e80ab067a140408b838b0c4e1c8200ececf01050056003824b01210046001808d01020884149801300360bdc00e822a800f01cc008826f00d202dc001808d0602001c03582d1015a00e4055804d0102090c6d88015017201842648c16800f000c046801100d202dc180804d010201ec05580071ee202b203dc069016e00446568082802300040018173010601b400280bb0006023403480b7002202b476486270dae01a405b812b066a000c0468081000a02ec00880ad1d92189c15c825907921cec6d98b6d010e1e040308739063e19bc137830104061ba433d846d1e121cbc035820504860fb430d4011800602341b18087010a004203bc00302e50136137804c80d301a405d8075800a020a034c06900060234009803d0caa1cec15f808304b619b418c81c3010e01d406080ab1e120d7c03586e7015901d6009803d0006023415f83190386021c0418f63007a01d435180ac80eb000c046808900d901ce01e801300d30004040405b815e033c0cc401f81a6007c034870a80af17047c2405198f2032c6404027810e009c05b4043897e189404c8e14806b279c3168a06805b00f404480b6804b012401f40198bfa00646a1844b1aa5006622280de801b039c016400384aa000c0b88080800705c4066800303de010a001c003003200d40b480cd004a010c04580ab00a202f4193830700ae0b6c57e80a50146097c12e86fd0e021c5c38f805b0416089c2bd800c80870934048403584a201f2012c25100fa093400c81870121006612a80c90079000e0018fb90175000e0b4817100320934001802504aa) (q (ReplayFast.packedGroup 4 0x49c005800512fa24b472380090dfa1c5c1078091012e3cf40528011008e0b9c08188ff03262502006c00d0006258a006c09b1b76267433780a3063a002c0a683470e7205e44cd805f00f625f2000c00500060004011400b8002026c43e887b001a004c0058873093e003a009c013009a0164467401380561f2c43f400f800e078c04a400d800621ba005c03500fa21ea003c00b000e026401280070016013401f80010aca154402b802e800f002c003804f002a021400680528017000c003800b001b00d40df808b0b9a01b2005c00d0016000412580ee801b002c003800d03d600dc02880bf00f231f2006c00d001e31e40688bfc801f035405f8bfa801b31fc63d80c717fd002e005800f0002001c012801d002e002c00a8147004a003429e85690a26006c0ec843b004203a2006c00b002a05140038025003a00b400780050002008c00682bb007a02ac04980a101c200c4546400d80160094002800c8017003c00280010046004c00f800b009e01041c0808f00ca019c0538018803f000400b40138002007c0094019803201bc0618079039a349a009c013009d005e44580e113f1003e00780050002008c00b80270027004c6884027800a0004011800f002e013c00fc0410051005e002800b009e01040a281470702016c019804b00b2) (ReplayFast.packedGroup 1 0x20134003806d010a158c0be40018002003403b899a8003000c4b183030002028c25c800d00aa016404380770106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22440 : (runProg 6 (evenMask 217) (s22440,get4 s22440 0) p22440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h88 h92 h99 h103 h104 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s22440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4153 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,(R Z5405 u60 60),Z1091,Z1091⟩,⟨Z2045,Z6725,Z2045,Z2045⟩,Z2978⟩,⟨⟨(R u76 Z176 76),Z4771,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1350,Z5645,Z1350,Z1350⟩,⟨(R u109 Z2319 109),(R Z7010 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3183⟩,⟨⟨(R u65 Z446 65),(R (R Z5086 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1502 29),Z6052,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,(R (R Z7531 u99 99) u104 104),Z2522,Z2522⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5164 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,(R (R Z6500 u92 92) u99 99),Z1761,Z1761⟩,⟨Z2754,(R (R Z7770 u99 99) u104 104),Z2754,Z2754⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4180 u14 14) u60 60) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5458,Z1148,Z1148⟩,⟨Z2150,(R (R Z6830 u92 92) u99 99),Z2150,Z2150⟩,Z2996⟩,⟨⟨Z247,Z4814,Z247,Z247⟩,⟨Z1376,(R Z5735 u60 60),Z1376,Z1376⟩,⟨(R u109 Z2356 109),(R Z7099 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3261⟩,⟨⟨(R Z536 u12 12),(R (R Z5104 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1564 29),(R Z6136 u99 99),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3542⟩,⟨⟨Z933,Z5203,Z933,Z933⟩,⟨Z1828,(R Z6544 u108 108),Z1828,Z1828⟩,⟨Z2780,(R (R Z7816 u64 64) u104 104),Z2780,Z2780⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4381,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1232 88),Z5521,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2189,(R Z6861 u104 104),Z2189,Z2189⟩,Z3035⟩,⟨⟨(R Z323 u39 39),Z4857,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1415,Z5809,Z1415,Z1415⟩,⟨(R u109 Z2411 109),(R Z7311 u99 99),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3306⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z5124 u14 14) u60 60) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6224,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2614 113),(R (R (R Z7697 u92 92) u99 99) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3618⟩,⟨⟨Z988,Z5270,Z988,Z988⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6600 u64 64) u99 99),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u120 (R u103 Z2823 103) 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4652,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),Z5571,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2247,(R Z6960 u92 92),Z2247,Z2247⟩,(R Z3099 u108 108)⟩,⟨⟨Z366,(R (R Z5064 u14 14) u78 78),Z366,Z366⟩,⟨(R u93 Z1486 93),Z5980,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3357⟩,⟨⟨(R u80 Z758 80),(R (R Z5143 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1723,(R Z6406 u92 92),Z1723,Z1723⟩,⟨(R u120 Z2667 120),(R (R Z7731 u64 64) u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3710⟩,⟨⟨(R u88 Z1022 88),Z5347,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1967,(R (R Z6652 u64 64) u108 108),Z1967,Z1967⟩,(R u49 Z2895 49),(R (R Z4130 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4162 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1116 u24 24),Z5419,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z2054 u39 39) u56 56),Z6742,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,Z2984⟩,⟨⟨(R u76 Z184 76),Z4790,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1355 u92 92),Z5661,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2323 109),(R Z7026 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3208⟩,⟨⟨(R u76 Z488 76),(R (R Z5090 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1509 29),(R Z6070 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2526 49),(R Z7540 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩,⟨⟨Z896,(R (R Z5176 u14 14) u78 78),Z896,Z896⟩,⟨(R Z1788 u39 39),(R (R Z6506 u92 92) u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2764 120),(R (R Z7774 u99 99) u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3769⟩⟩,⟨⟨⟨Z35,(R (R Z4187 u14 14) u78 78),Z35,Z35⟩,⟨(R Z1170 u24 24),Z5468,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2159,(R Z6839 u99 99),Z2159,Z2159⟩,Z3011⟩,⟨⟨Z283,Z4825,Z283,Z283⟩,⟨Z1386,(R Z5750 u60 60),Z1386,Z1386⟩,⟨(R u109 Z2361 109),Z7105,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3293⟩,⟨⟨(R u76 Z543 76),(R (R Z5109 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1568 29),(R Z6168 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2576 49),(R (R Z7611 u64 64) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩,⟨⟨Z942,Z5220,Z942,Z942⟩,⟨Z1832,(R Z6568 u64 64),Z1832,Z1832⟩,⟨Z2805,(R (R Z7831 u64 64) u108 108),Z2805,Z2805⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4426,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1238 88),Z5531,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2205,(R (R Z6868 u64 64) u108 108),Z2205,Z2205⟩,Z3043⟩,⟨⟨Z340,(R Z4886 u60 60),Z340,Z340⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5844 u60 60),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7344 u92 92) u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3318⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5128 u14 14) u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6250 u92 92),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7705 u92 92) u104 104) u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3633⟩,⟨⟨Z993,Z5296,Z993,Z993⟩,⟨(R u109 Z1905 109),(R Z6612 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2831,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4754 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),Z5580,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2297 45),(R Z6982 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z5070 u14 14) u60 60) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1490 93),Z5992,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z7386,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3392⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5148 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1736,(R Z6420 u104 104),Z1736,Z1736⟩,⟨Z2678,(R Z7738 u99 99),Z2678,Z2678⟩,Z3722⟩,⟨⟨Z1031,Z5368,Z1031,Z1031⟩,⟨(R Z1973 u104 104),Z6664,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2933 113),(R (R Z4137 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4167 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1121 u24 24),Z5441,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2110 109),(R Z6798 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2988⟩,⟨⟨(R u1 Z206 1),Z4801,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1359 u92 92),Z5697,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2328 109),Z7055,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z501 76),(R (R Z5095 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1533 93),Z6080,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),(R (R Z7545 u64 64) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩,⟨⟨Z907,(R (R Z5181 u14 14) u78 78),Z907,Z907⟩,⟨Z1820,(R Z6514 u92 92),Z1820,Z1820⟩,⟨(R u120 Z2771 120),(R (R Z7780 u99 99) u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4276,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1180 88),Z5489,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2181,(R Z6847 u64 64),Z2181,Z2181⟩,Z3026⟩,⟨⟨(R Z295 u78 78),Z4836,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1403,Z5759,Z1403,Z1403⟩,⟨(R u45 Z2383 45),(R Z7122 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3297⟩,⟨⟨(R u76 Z547 76),(R (R Z5114 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1583 93),(R Z6190 u92 92),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2586 49),(R Z7626 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3591⟩,⟨⟨Z960,Z5230,Z960,Z960⟩,⟨Z1836,(R (R Z6574 u99 99) u108 108),Z1836,Z1836⟩,(R u120 Z2815 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4474,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5541,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6890 u92 92),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3048⟩,⟨⟨(R u103 Z344 103),Z4903,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1471 29),Z5868,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2456 u64 64),(R Z7355 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3327⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5133 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z6358 u92 92),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7712 u92 92) u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3647⟩,⟨⟨Z1003,Z5306,Z1003,Z1003⟩,⟨(R u109 Z1917 109),(R (R Z6628 u64 64) u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u120 Z2871 120),Z3886⟩⟩,⟨⟨⟨Z147,(R (R Z4758 u14 14) u78 78),Z147,Z147⟩,⟨Z1309,Z5606,Z1309,Z1309⟩,⟨(R u45 Z2305 45),(R Z6987 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R (R Z5074 u14 14) u78 78),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u93 Z1494 93),(R Z6004 u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z7495,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3399⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R Z5154 u14 14) u60 60) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1753,Z6430,Z1753,Z1753⟩,⟨(R u113 Z2714 113),(R Z7742 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3733⟩,⟨⟨(R u29 Z1050 29),Z5377,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z6700 u64 64),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,Z2952,(R (R Z4143 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4172 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1134 88),(R Z5451 u60 60),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2122 109),Z6812,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2992⟩,⟨⟨(R u65 Z227 65),(R Z4810 u60 60),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,Z5712,Z1369,Z1369⟩,⟨(R u45 Z2332 45),Z7089,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3256⟩,⟨⟨Z530,(R (R Z5100 u14 14) u78 78),Z530,Z530⟩,⟨(R u29 Z1554 29),(R Z6100 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),(R Z7560 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3530⟩,⟨⟨Z927,(R (R Z5186 u14 14) u78 78),Z927,Z927⟩,⟨Z1824,(R (R Z6531 u64 64) u92 92),Z1824,Z1824⟩,⟨(R u120 Z2775 120),(R (R Z7797 u104 104) u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4292,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,Z5501,Z1193,Z1193⟩,⟨(R Z2185 u108 108),(R Z6854 u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3031⟩,⟨⟨Z300,(R Z4846 u60 60),Z300,Z300⟩,⟨(R Z1409 u92 92),(R Z5799 u60 60),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2395 45),(R Z7162 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3302⟩,⟨⟨Z555,(R (R Z5118 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1593 93),Z6210,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),(R Z7691 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩,⟨⟨Z983,Z5242,Z983,Z983⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z6584 u99 99),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,(R u120 (R u103 Z2819 103) 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4556,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5546,Z1254,Z1254⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6948 u92 92),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3079⟩,⟨⟨Z353,(R (R Z5060 u14 14) u78 78),Z353,Z353⟩,⟨(R u29 Z1477 29),Z5956,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7364 u99 99),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3339⟩,⟨⟨(R Z747 u16 16),(R (R Z5138 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6374 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2661 120),(R Z7720 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3668⟩,⟨⟨(R Z1010 u24 24),Z5329,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1936,(R Z6636 u108 108),Z1936,Z1936⟩,(R u120 (R u88 Z2879 88) 120),(R Z4038 u60 60)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4763 u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1328,Z5624,Z1328,Z1328⟩,⟨(R u109 Z2315 109),(R (R Z7001 u99 99) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨(R u88 (R u80 Z396 80) 88),(R (R Z5079 u14 14) u78 78),(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u93 Z1498 93),Z6012,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),(R Z7516 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3430⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5159 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1757,Z6444,Z1757,Z1757⟩,⟨Z2742,(R Z7751 u108 108),Z2742,Z2742⟩,Z3758⟩,⟨⟨(R u93 Z1077 93),(R Z5387 u60 60),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z6720 u92 92),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,(R Z2970 u60 60),(R (R Z4149 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4154 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R Z5409 u60 60),Z1095,Z1095⟩,⟨Z2048,Z6734,Z2048,Z2048⟩,Z2979⟩,⟨⟨(R u76 Z178 76),Z4775,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1351,Z5654,Z1351,Z1351⟩,⟨(R u109 Z2320 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3205⟩,⟨⟨Z455,(R (R Z5087 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1504 29),(R Z6057 u92 92),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2523 49),(R (R Z7532 u99 99) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5172 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1762,(R (R Z6501 u92 92) u104 104),Z1762,Z1762⟩,⟨(R Z2757 u56 56),(R (R Z7771 u99 99) u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4182 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1164,Z5459,Z1164,Z1164⟩,⟨Z2151,(R Z6833 u92 92),Z2151,Z2151⟩,Z2997⟩,⟨⟨Z250,Z4817,Z250,Z250⟩,⟨Z1380,(R Z5740 u60 60),Z1380,Z1380⟩,⟨(R u109 Z2357 109),(R Z7100 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3263⟩,⟨⟨(R Z537 u12 12),(R (R Z5105 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1565 29),(R Z6138 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),(R Z7596 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3564⟩,⟨⟨Z934,Z5208,Z934,Z934⟩,⟨Z1829,Z6546,Z1829,Z1829⟩,⟨Z2785,(R Z7821 u108 108),Z2785,Z2785⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4414,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5525,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2197,(R (R Z6862 u64 64) u104 104),Z2197,Z2197⟩,Z3037⟩,⟨⟨(R u103 Z330 103),Z4859,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1418,Z5810,Z1418,Z1418⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7312 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u120 Z3307 120)⟩,⟨⟨(R u76 Z593 76),(R (R Z5125 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6228,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2616 113),(R (R (R Z7698 u92 92) u99 99) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3619⟩,⟨⟨Z989,Z5280,Z989,Z989⟩,⟨Z1871,(R (R Z6604 u104 104) u108 108),Z1871,Z1871⟩,(R u103 Z2827 103),Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4751 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z5572,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2253,(R Z6963 u104 104),Z2253,Z2253⟩,(R Z3100 u92 92)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5066 u14 14) u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1487 93),(R Z5986 u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2499 49),(R Z7377 u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3359⟩,⟨⟨(R u80 Z760 80),(R (R (R Z5145 u14 14) u60 60) u78 78),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1729,(R Z6408 u92 92),Z1729,Z1729⟩,⟨(R u120 Z2671 120),(R (R Z7733 u99 99) u104 104),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3716⟩,⟨⟨Z1025,Z5353,Z1025,Z1025⟩,⟨Z1969,Z6654,Z1969,Z1969⟩,(R u49 Z2908 49),(R (R Z4133 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4163 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1117 u24 24),Z5430,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6747 u64 64),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z2985⟩,⟨⟨(R u76 Z185 76),(R Z4796 u60 60),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1356 u92 92),Z5670,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2324 109),(R Z7030 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3209⟩,⟨⟨(R u76 Z489 76),(R (R Z5091 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1527 93),(R Z6072 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2527 49),(R Z7541 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3498⟩,⟨⟨Z900,(R (R Z5177 u14 14) u78 78),Z900,Z900⟩,⟨Z1789,(R Z6509 u92 92),Z1789,Z1789⟩,⟨Z2768,(R (R (R Z7775 u64 64) u99 99) u104 104),Z2768,Z2768⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1171 u24 24),Z5472,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2170,(R Z6840 u104 104),Z2170,Z2170⟩,Z3016⟩,⟨⟨Z286,Z4827,Z286,Z286⟩,⟨Z1400,(R Z5751 u60 60),Z1400,Z1400⟩,⟨(R u109 Z2363 109),(R Z7118 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3294⟩,⟨⟨(R u76 Z544 76),(R (R Z5110 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1569 29),Z6172,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2577 49),(R (R Z7617 u64 64) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3581⟩,⟨⟨Z943,Z5223,Z943,Z943⟩,⟨Z1833,(R (R Z6569 u99 99) u104 104),Z1833,Z1833⟩,(R (R Z2810 u39 39) u56 56),Z3852⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4430,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5535,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2209,Z6869,Z2209,Z2209⟩,Z3044⟩,⟨⟨(R u103 Z341 103),Z4887,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5850 u60 60),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7346 u92 92) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3320⟩,⟨⟨Z618,(R (R Z5129 u14 14) u78 78),Z618,Z618⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6274,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7706 u92 92) u104 104),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3635⟩,⟨⟨Z997,Z5297,Z997,Z997⟩,⟨(R u109 Z1906 109),(R Z6616 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2833 103),Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4755 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1299 93),Z5593,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2300 45),(R (R Z6983 u92 92) u99 99),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z380,(R (R Z5071 u14 14) u78 78),Z380,Z380⟩,⟨(R u93 Z1491 93),(R Z5996 u99 99),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z7395,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3393⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5150 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1749,(R Z6424 u108 108),Z1749,Z1749⟩,⟨(R u49 Z2682 49),(R Z7739 u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3725⟩,⟨⟨(R u88 Z1034 88),Z5373,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1974 u104 104),(R Z6672 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2934 113),(R (R Z4138 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4169 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1122 88),Z5443,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2115 109),Z6800,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2989⟩,⟨⟨(R u1 Z207 1),Z4802,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1360,(R Z5699 u60 60),Z1360,Z1360⟩,⟨Z2329,Z7082,Z2329,Z2329⟩,(R Z3235 u64 64)⟩,⟨⟨Z505,(R (R Z5096 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1535 93),Z6082,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),(R Z7550 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3512⟩,⟨⟨Z920,(R (R Z5182 u14 14) u78 78),Z920,Z920⟩,⟨Z1821,(R Z6516 u92 92),Z1821,Z1821⟩,⟨(R u120 Z2772 120),(R (R (R Z7781 u64 64) u99 99) u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4278,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1181 88),Z5493,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2182,(R (R Z6848 u99 99) u104 104),Z2182,Z2182⟩,Z3028⟩,⟨⟨Z296,Z4837,Z296,Z296⟩,⟨Z1406,Z5760,Z1406,Z1406⟩,⟨(R u45 Z2385 45),(R Z7123 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u76 Z548 76),(R (R Z5115 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1590 93),(R Z6192 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R (R Z7688 u92 92) u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3594⟩,⟨⟨Z967,Z5234,Z967,Z967⟩,⟨Z1837,(R (R Z6576 u99 99) u108 108),Z1837,Z1837⟩,(R u120 (R u103 Z2816 103) 120),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4506,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u120 (R u88 Z1246 88) 120),Z5542,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6909 u104 104),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3049⟩,⟨⟨(R u103 Z345 103),(R (R Z5057 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1473 29),(R Z5872 u60 60),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2457 u16 16),Z7360,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3331⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5135 u14 14) u60 60) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6362,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7716 u92 92) u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3649⟩,⟨⟨Z1004,(R Z5311 u60 60),Z1004,Z1004⟩,⟨Z1924,(R Z6630 u108 108),Z1924,Z1924⟩,(R u120 (R u88 Z2873 88) 120),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨Z148,(R (R Z4759 u14 14) u78 78),Z148,Z148⟩,⟨Z1316,(R Z5614 u60 60),Z1316,Z1316⟩,⟨(R u45 Z2312 45),(R (R Z6991 u64 64) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z390 80),(R (R Z5076 u14 14) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1495 93),Z6006,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),(R Z7500 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3413⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5155 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1754,Z6432,Z1754,Z1754⟩,⟨(R u113 Z2726 113),(R Z7745 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3735⟩,⟨⟨(R u29 Z1051 29),Z5380,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z6708 u64 64),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,Z2953,(R (R Z4145 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4177 u14 14) u60 60) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1137 88),Z5452,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z2128 109),Z6813,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2993⟩,⟨⟨(R u65 Z232 65),Z4811,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1370,(R Z5714 u60 60),Z1370,Z1370⟩,⟨(R u45 Z2334 45),Z7093,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3258⟩,⟨⟨Z531,(R (R Z5101 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1555 29),Z6120,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),(R Z7578 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3531⟩,⟨⟨Z930,(R (R (R Z5190 u14 14) u60 60) u78 78),Z930,Z930⟩,⟨Z1825,(R (R Z6532 u64 64) u92 92),Z1825,Z1825⟩,⟨(R u120 Z2776 120),(R (R Z7800 u104 104) u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4294,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,Z5502,Z1200,Z1200⟩,⟨(R Z2186 u108 108),(R (R Z6855 u64 64) u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3032⟩,⟨⟨Z302,Z4850,Z302,Z302⟩,⟨(R Z1410 u92 92),Z5800,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2398 45),(R Z7207 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3303⟩,⟨⟨Z556,(R (R Z5120 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1594 93),Z6212,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),(R Z7694 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩,⟨⟨Z984,Z5261,Z984,Z984⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z6588 u99 99),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,(R u120 Z2820 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4570,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),Z5550,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2241 u99 99),(R Z6951 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3080⟩,⟨⟨Z354,(R (R Z5061 u14 14) u78 78),Z354,Z354⟩,⟨(R u29 Z1483 29),Z5958,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7367 u99 99),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3341⟩,⟨⟨(R Z748 u16 16),(R (R Z5139 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6378,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2662,(R (R Z7722 u64 64) u92 92),Z2662,Z2662⟩,Z3689⟩,⟨⟨(R Z1011 u24 24),Z5333,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1937,(R Z6644 u108 108),Z1937,Z1937⟩,(R u120 (R u88 Z2881 88) 120),(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4765 u14 14) u60 60) u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1329,(R Z5635 u60 60),Z1329,Z1329⟩,⟨(R u109 Z2316 109),(R (R Z7002 u99 99) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u1 Z408 1),(R (R Z5082 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1499 93),(R Z6028 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),(R Z7517 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5160 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1758,(R Z6448 u64 64),Z1758,Z1758⟩,⟨Z2743,(R Z7752 u108 108),Z2743,Z2743⟩,Z3759⟩,⟨⟨(R u93 Z1082 93),Z5398,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6722 u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,Z2973,(R (R Z4150 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4155 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1102,Z5410,Z1102,Z1102⟩,⟨(R (R Z2051 u39 39) u56 56),Z6735,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,Z2982⟩,⟨⟨(R u76 Z181 76),(R Z4781 u60 60),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1353,Z5658,Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R Z7016 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3206⟩,⟨⟨Z459,(R (R Z5088 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1505 29),Z6064,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),(R Z7537 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3467⟩,⟨⟨Z883,(R (R Z5173 u14 14) u78 78),Z883,Z883⟩,⟨Z1763,(R (R Z6504 u92 92) u104 104),Z1763,Z1763⟩,⟨(R u120 Z2762 120),(R (R Z7772 u99 99) u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4183 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,Z5463,Z1167,Z1167⟩,⟨Z2152,(R Z6834 u92 92),Z2152,Z2152⟩,Z2998⟩,⟨⟨Z259,Z4819,Z259,Z259⟩,⟨Z1382,(R Z5744 u60 60),Z1382,Z1382⟩,⟨(R u109 Z2358 109),Z7101,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3291⟩,⟨⟨(R u76 Z539 76),(R (R Z5106 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1566 29),Z6150,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2574,(R (R Z7597 u99 99) u104 104),Z2574,Z2574⟩,Z3566⟩,⟨⟨Z936,Z5217,Z936,Z936⟩,⟨Z1830,Z6548,Z1830,Z1830⟩,⟨Z2787,(R (R Z7822 u64 64) u108 108),Z2787,Z2787⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4418,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5526,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2198,(R Z6863 u108 108),Z2198,Z2198⟩,Z3038⟩,⟨⟨(R u103 Z333 103),Z4869,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1424,(R Z5815 u60 60),Z1424,Z1424⟩,⟨(R u109 Z2420 109),(R Z7313 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u120 Z3308 120)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5126 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6232 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2626 u99 99),(R (R Z7699 u92 92) u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3620⟩,⟨⟨Z991,(R Z5282 u60 60),Z991,Z991⟩,⟨(R Z1894 u39 39),(R Z6608 u104 104),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2828,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4752 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R Z5578 u60 60),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6965,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5067 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1488 93),(R Z5988 u92 92),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),(R Z7380 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3382⟩,⟨⟨Z776,(R (R Z5146 u14 14) u78 78),Z776,Z776⟩,⟨Z1730,Z6412,Z1730,Z1730⟩,⟨(R u120 Z2672 120),(R (R Z7734 u99 99) u108 108),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3718⟩,⟨⟨(R u88 Z1027 88),Z5358,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1971 u104 104),Z6656,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2921 113),(R (R Z4134 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4165 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1118 u24 24),Z5432,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2056 u56 56),Z6793,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z2986⟩,⟨⟨(R u76 Z187 76),Z4798,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1357 u92 92),(R Z5677 u60 60),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2325 109),Z7040,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3211⟩,⟨⟨(R u76 Z499 76),(R (R Z5092 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1530 93),(R Z6074 u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2528 49),(R Z7543 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3503⟩,⟨⟨Z901,(R (R Z5178 u14 14) u78 78),Z901,Z901⟩,⟨Z1818,(R Z6510 u92 92),Z1818,Z1818⟩,⟨Z2769,(R (R Z7776 u99 99) u108 108),Z2769,Z2769⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4270,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1172 u24 24),Z5476,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2172,(R Z6841 u108 108),Z2172,Z2172⟩,Z3018⟩,⟨⟨Z292,Z4828,Z292,Z292⟩,⟨Z1401,Z5756,Z1401,Z1401⟩,⟨(R Z2381 u78 78),(R (R Z7120 u92 92) u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u120 Z3295 120)⟩,⟨⟨(R u76 Z545 76),(R (R (R Z5112 u14 14) u60 60) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1580 93),Z6178,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),Z7618,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3582⟩,⟨⟨Z954,Z5224,Z954,Z954⟩,⟨Z1834,(R (R Z6570 u99 99) u104 104),Z1834,Z1834⟩,(R (R Z2811 u39 39) u56 56),Z3854⟩⟩,⟨⟨⟨Z87,Z4444,Z87,Z87⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5536,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2210,(R Z6873 u64 64),Z2210,Z2210⟩,Z3046⟩,⟨⟨(R u103 Z342 103),Z4888,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1468 29),(R Z5851 u60 60),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2424 109),(R Z7351 u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3324⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5131 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z6292 u64 64),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R Z2651 u56 56),(R (R Z7709 u92 92) u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3642⟩,⟨⟨Z998,Z5302,Z998,Z998⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6620 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u120 Z2868 120),Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4756 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,Z5603,Z1304,Z1304⟩,⟨(R u45 Z2301 45),(R (R Z6984 u92 92) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u88 Z382 88),(R (R Z5072 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1492 93),(R Z5998 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),(R Z7490 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3395⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5151 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1750,Z6426,Z1750,Z1750⟩,⟨(R u113 Z2708 113),(R (R Z7740 u64 64) u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3726⟩,⟨⟨(R Z1039 u92 92),Z5375,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1975,Z6680,Z1975,Z1975⟩,Z2942,(R (R Z4139 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4170 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1132 88),Z5447,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z2116 109),(R Z6805 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2990⟩,⟨⟨(R u65 Z221 65),Z4803,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,Z5700,Z1362,Z1362⟩,⟨(R u45 Z2330 45),(R Z7084 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3237⟩,⟨⟨(R Z510 u78 78),(R (R Z5097 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1552 u78 78),Z6084,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2551 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3527⟩,⟨⟨Z923,(R (R (R Z5184 u14 14) u60 60) u78 78),Z923,Z923⟩,⟨Z1822,(R Z6518 u92 92),Z1822,Z1822⟩,⟨(R u120 Z2773 120),(R Z7785 u99 99),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4280,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1184 88),Z5498,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2183 u108 108),(R (R Z6849 u99 99) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3029⟩,⟨⟨(R Z297 u78 78),Z4839,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1407 u92 92),Z5781,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2386 45),(R (R Z7127 u64 64) u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u120 Z3299 120)⟩,⟨⟨Z550,(R (R Z5116 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1591 93),(R Z6204 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),(R (R Z7689 u92 92) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3595⟩,⟨⟨Z979,Z5236,Z979,Z979⟩,⟨Z1838,(R Z6580 u99 99),Z1838,Z1838⟩,(R u120 Z2817 120),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4546,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u120 (R u88 Z1247 88) 120),Z5544,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R Z2238 u108 108),(R Z6924 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3050⟩,⟨⟨(R u103 Z346 103),(R (R Z5058 u14 14) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1474 29),Z5935,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7362 u99 99) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3333⟩,⟨⟨Z724,(R (R Z5136 u14 14) u78 78),Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6366 u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2659 120),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3651⟩,⟨⟨Z1005,Z5317,Z1005,Z1005⟩,⟨Z1927,(R Z6632 u108 108),Z1927,Z1927⟩,(R u120 (R u88 Z2875 88) 120),(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z4761 u14 14) u78 78),Z160,Z160⟩,⟨Z1321,Z5616,Z1321,Z1321⟩,⟨(R u109 Z2313 109),(R Z6994 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u88 Z391 88),(R (R Z5077 u14 14) u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1496 93),Z6008,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),(R (R Z7513 u92 92) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3422⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5156 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z6436,Z1755,Z1755⟩,⟨Z2731,(R (R Z7747 u64 64) u104 104),Z2731,Z2731⟩,Z3741⟩,⟨⟨(R u93 Z1070 93),Z5383,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R Z6712 u64 64),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,Z2964,(R (R Z4146 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4178 u14 14) u60 60) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,Z5454,Z1140,Z1140⟩,⟨Z2136,(R Z6817 u64 64),Z2136,Z2136⟩,Z2994⟩,⟨⟨(R u65 Z233 65),Z4812,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1374,Z5718,Z1374,Z1374⟩,⟨(R u45 Z2335 45),(R Z7096 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3259⟩,⟨⟨(R Z534 u12 12),(R (R Z5102 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1556 29),(R Z6128 u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),(R Z7582 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3536⟩,⟨⟨Z931,(R (R (R Z5191 u14 14) u60 60) u78 78),Z931,Z931⟩,⟨Z1826,(R Z6536 u99 99),Z1826,Z1826⟩,⟨Z2777,(R (R Z7801 u104 104) u108 108),Z2777,Z2777⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4310,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1228 88),(R Z5507 u60 60),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2187,(R (R Z6856 u104 104) u108 108),Z2187,Z2187⟩,Z3033⟩,⟨⟨Z308,Z4852,Z308,Z308⟩,⟨(R Z1411 u92 92),Z5801,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2409 109),(R (R Z7257 u99 99) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u120 Z3304 120)⟩,⟨⟨Z557,(R (R Z5121 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1595 93),Z6216,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2605 113),(R Z7695 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3616⟩,⟨⟨Z985,Z5263,Z985,Z985⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6596 u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,(R u120 (R u103 Z2821 103) 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4596,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1260 29),Z5558,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2243,(R Z6952 u108 108),Z2243,Z2243⟩,Z3083⟩,⟨⟨Z357,(R (R Z5062 u14 14) u78 78),Z357,Z357⟩,⟨(R u93 Z1484 93),Z5974,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7370 u104 104) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3351⟩,⟨⟨(R u80 Z755 80),(R (R Z5141 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6382,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2665 120),(R Z7724 u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3690⟩,⟨⟨(R u88 Z1016 88),Z5335,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1940,(R (R Z6649 u64 64) u108 108),Z1940,Z1940⟩,(R u120 (R u88 Z2884 88) 120),(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4766 u14 14) u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1341,Z5637,Z1341,Z1341⟩,⟨(R u109 Z2317 109),(R Z7003 u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z5083 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1500,Z6030,Z1500,Z1500⟩,⟨(R u113 Z2519 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5162 u14 14) u60 60) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1759,(R Z6494 u92 92),Z1759,Z1759⟩,⟨Z2751,(R (R Z7753 u64 64) u108 108),Z2751,Z2751⟩,Z3761⟩,⟨⟨(R u93 Z1083 93),(R Z5400 u60 60),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2041,(R Z6723 u104 104),Z2041,Z2041⟩,Z2975,(R (R Z4151 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4161 u14 14) u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1114,(R Z5416 u60 60),Z1114,Z1114⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6737 u92 92),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z2983⟩,⟨⟨(R u76 Z182 76),Z4789,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1354 u92 92),(R Z5660 u60 60),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z7021 u64 64) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3207⟩,⟨⟨(R Z483 u12 12),(R (R Z5089 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1507 29),(R Z6068 u99 99),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2525 49),(R (R Z7539 u104 104) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩,⟨⟨Z894,(R (R (R Z5175 u14 14) u60 60) u78 78),Z894,Z894⟩,⟨(R Z1787 u39 39),(R (R Z6505 u92 92) u108 108),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2763 120),(R (R Z7773 u99 99) u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4186 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1169 u24 24),Z5464,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2156,(R (R Z6838 u64 64) u92 92),Z2156,Z2156⟩,Z2999⟩,⟨⟨Z263,(R Z4823 u60 60),Z263,Z263⟩,⟨Z1383,Z5745,Z1383,Z1383⟩,⟨(R u109 Z2360 109),Z7102,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u76 Z542 76),(R (R Z5108 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1567 29),(R Z6166 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,(R (R Z7598 u99 99) u108 108),Z2575,Z2575⟩,Z3572⟩,⟨⟨Z941,(R Z5219 u60 60),Z941,Z941⟩,⟨Z1831,Z6552,Z1831,Z1831⟩,⟨Z2802,(R Z7830 u108 108),Z2802,Z2802⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4422,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 (R u88 Z1237 88) 120),Z5527,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2199,(R Z6867 u108 108),Z2199,Z2199⟩,Z3042⟩,⟨⟨(R u103 Z336 103),Z4874,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5816,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u109 Z2421 109),Z7318,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3313⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5127 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6238,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2628,(R (R Z7703 u92 92) u99 99),Z2628,Z2628⟩,Z3632⟩,⟨⟨Z992,Z5293,Z992,Z992⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6610 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2830 103),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4753 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),Z5579,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6970 u64 64),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5068 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),Z5990,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R (R Z7382 u64 64) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3390⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5147 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1735,(R Z6416 u99 99),Z1735,Z1735⟩,⟨Z2674,(R Z7735 u99 99),Z2674,Z2674⟩,Z3719⟩,⟨⟨(R u88 Z1028 88),(R Z5360 u60 60),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1972 u104 104),Z6660,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2927 113),(R (R Z4135 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4166 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1119 u24 24),Z5438,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z2084 45),(R Z6795 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2987⟩,⟨⟨Z190,Z4800,Z190,Z190⟩,⟨Z1358,Z5691,Z1358,Z1358⟩,⟨(R u109 Z2326 109),(R Z7042 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z500 76),(R (R Z5093 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1531 93),(R Z6076 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),(R Z7544 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3505⟩,⟨⟨Z906,(R (R (R Z5180 u14 14) u60 60) u78 78),Z906,Z906⟩,⟨Z1819,(R Z6512 u92 92),Z1819,Z1819⟩,⟨Z2770,(R (R Z7779 u99 99) u108 108),Z2770,Z2770⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4274,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1173 u24 24),Z5480,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2179,Z6842,Z2179,Z2179⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z294 u78 78),(R Z4835 u60 60),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1402,(R Z5758 u60 60),Z1402,Z1402⟩,⟨Z2382,(R (R Z7121 u92 92) u108 108),Z2382,Z2382⟩,Z3296⟩,⟨⟨(R u76 Z546 76),(R (R Z5113 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1582 93),Z6184,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),(R Z7622 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩,⟨⟨Z959,Z5229,Z959,Z959⟩,⟨Z1835,(R (R Z6572 u99 99) u104 104),Z1835,Z1835⟩,(R (R Z2812 u39 39) u56 56),Z3857⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨(R u120 (R u88 Z1243 88) 120),Z5537,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2212,Z6888,Z2212,Z2212⟩,Z3047⟩,⟨⟨Z343,(R Z4902 u60 60),Z343,Z343⟩,⟨(R u29 Z1470 29),(R Z5866 u60 60),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2435,(R Z7353 u99 99),Z2435,Z2435⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5132 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6350,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R Z2652 u60 60),(R (R (R Z7711 u64 64) u92 92) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3644⟩,⟨⟨Z999,Z5305,Z999,Z999⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6624 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u120 (R u88 Z2870 88) 120),Z3885⟩⟩,⟨⟨⟨Z141,(R (R Z4757 u14 14) u78 78),Z141,Z141⟩,⟨Z1307,(R Z5605 u60 60),Z1307,Z1307⟩,⟨(R u45 Z2304 45),(R Z6986 u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u88 Z385 88),(R (R Z5073 u14 14) u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1493 93),(R Z6000 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),(R Z7493 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3397⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5152 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1751,Z6428,Z1751,Z1751⟩,⟨(R u113 Z2713 113),(R (R Z7741 u104 104) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3729⟩,⟨⟨(R u29 Z1044 29),Z5376,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1976 u104 104),(R Z6688 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2946,(R (R Z4142 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4171 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1133 88),Z5449,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z2121 109),(R Z6807 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2991⟩,⟨⟨(R u65 Z226 65),Z4804,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1368,Z5708,Z1368,Z1368⟩,⟨(R u45 Z2331 45),(R Z7087 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3243⟩,⟨⟨Z512,(R (R (R Z5099 u14 14) u60 60) u78 78),Z512,Z512⟩,⟨Z1553,Z6092,Z1553,Z1553⟩,⟨(R u113 Z2552 113),(R Z7556 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3528⟩,⟨⟨Z926,(R (R Z5185 u14 14) u78 78),Z926,Z926⟩,⟨Z1823,(R (R Z6529 u64 64) u92 92),Z1823,Z1823⟩,⟨(R u120 Z2774 120),(R Z7794 u99 99),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4288,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1186,(R Z5500 u60 60),Z1186,Z1186⟩,⟨(R Z2184 u108 108),(R Z6850 u99 99),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3030⟩,⟨⟨(R Z299 u78 78),Z4842,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1408 u92 92),(R Z5786 u60 60),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2394 45),(R (R Z7137 u99 99) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u120 Z3301 120)⟩,⟨⟨Z551,(R (R Z5117 u14 14) u78 78),Z551,Z551⟩,⟨(R u93 Z1592 93),(R Z6208 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2591 49),(R (R Z7690 u92 92) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3613⟩,⟨⟨Z980,Z5238,Z980,Z980⟩,⟨Z1860,(R Z6582 u99 99),Z1860,Z1860⟩,(R u120 Z2818 120),Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4554,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1248 88),Z5545,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6946,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3051⟩,⟨⟨Z347,(R (R Z5059 u14 14) u78 78),Z347,Z347⟩,⟨(R u29 Z1475 29),Z5954,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7363 u99 99) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3337⟩,⟨⟨(R Z745 u16 16),(R (R Z5137 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6368 u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2660 120),(R Z7718 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3665⟩,⟨⟨Z1009,Z5322,Z1009,Z1009⟩,⟨Z1934,(R Z6634 u108 108),Z1934,Z1934⟩,(R u120 Z2877 120),Z4010⟩⟩,⟨⟨⟨Z164,(R (R Z4762 u14 14) u78 78),Z164,Z164⟩,⟨Z1322,Z5620,Z1322,Z1322⟩,⟨(R u109 Z2314 109),(R Z7000 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R (R Z5078 u14 14) u78 78),(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u93 Z1497 93),Z6010,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),(R (R Z7514 u92 92) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5158 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z6440,Z1756,Z1756⟩,⟨Z2734,(R Z7748 u108 108),Z2734,Z2734⟩,Z3756⟩,⟨⟨(R u93 Z1076 93),Z5385,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6718,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2965,(R (R Z4147 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4179 u14 14) u60 60) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,Z5457,Z1146,Z1146⟩,⟨Z2139,(R Z6829 u92 92),Z2139,Z2139⟩,Z2995⟩,⟨⟨Z244,Z4813,Z244,Z244⟩,⟨Z1375,Z5720,Z1375,Z1375⟩,⟨(R u45 Z2337 45),Z7097,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3260⟩,⟨⟨(R Z535 u12 12),(R (R Z5103 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1557 29),Z6132,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2556 113),(R Z7583 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3540⟩,⟨⟨Z932,(R (R Z5192 u14 14) u78 78),Z932,Z932⟩,⟨Z1827,(R Z6540 u104 104),Z1827,Z1827⟩,⟨Z2778,(R (R (R Z7802 u64 64) u104 104) u108 108),Z2778,Z2778⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4362,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5516,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z2188 u108 108),(R Z6857 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3034⟩,⟨⟨Z314,(R Z4856 u60 60),Z314,Z314⟩,⟨Z1414,(R Z5808 u60 60),Z1414,Z1414⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7258 u99 99) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u120 Z3305 120)⟩,⟨⟨Z564,(R (R Z5122 u14 14) u78 78),Z564,Z564⟩,⟨Z1606,Z6220,Z1606,Z1606⟩,⟨(R u113 Z2612 113),(R (R Z7696 u64 64) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3617⟩,⟨⟨Z986,Z5267,Z986,Z986⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R Z6597 u64 64) u99 99),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,(R u120 Z2822 120),Z3877⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4602,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1261 29),Z5566,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2244,(R Z6958 u64 64),Z2244,Z2244⟩,Z3089⟩,⟨⟨Z360,(R (R Z5063 u14 14) u78 78),Z360,Z360⟩,⟨(R u93 Z1485 93),Z5978,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),(R Z7375 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3352⟩,⟨⟨(R u80 Z756 80),(R (R Z5142 u14 14) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6400 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2666 120),(R (R Z7726 u64 64) u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3691⟩,⟨⟨(R u88 Z1021 88),Z5342,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1943,(R (R Z6651 u64 64) u108 108),Z1943,Z1943⟩,(R u120 (R Z2887 u104 104) 120),(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4767 u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1342,(R Z5644 u60 60),Z1342,Z1342⟩,⟨(R u109 Z2318 109),(R (R Z7009 u104 104) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5085 u14 14) u60 60) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1501 29),Z6036,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),(R Z7523 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5163 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1760,(R (R Z6498 u92 92) u99 99),Z1760,Z1760⟩,⟨Z2752,(R (R (R Z7769 u99 99) u104 104) u108 108),Z2752,Z2752⟩,Z3762⟩,⟨⟨(R u93 Z1088 93),Z5403,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2043,(R Z6724 u108 108),Z2043,Z2043⟩,Z2976,(R (R Z4152 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22440 ok22440)
