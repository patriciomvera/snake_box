import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s37920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 7969876227838769135638) (lf 57349)) (node (lf 3154485291) (lf 963877535526600768) (lf 9076843038133824847960) (lf 3154485291)) (node (lf 128107668906121) (lf 8265105211006091182126) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 1130534360702631992) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004103) (lf 3424599) (lf 140751984590880) (lf 13490004103)) (node (lf 103916265447573) (lf 1008923970718318659) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192781) (lf 9298059833138968330294) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 891787497707929608) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295408787) (lf 819747502097350696) (lf 118759604551736) (lf 14295408787)) (node (lf 1564861) (lf 8265060171711282511912) (lf 1564861) (lf 1564861)) (node (lf 119311441649815) (lf 8855446071655795523656) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 1153051256106614792) (lf 16577880275) (lf 16577880275))) (node (node (lf 29140078370853) (lf 1080959575597277230) (lf 8707800052675719594040) (lf 29140078370853)) (node (lf 117111747322053) (lf 9298077842039919706156) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 1130494775867523092) (lf 16980353237) (lf 16980353237)) (node (lf 14020088509751603462204) (lf 9002839848374808018958) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1597587) (lf 3506487) (lf 882796790993436704) (lf 1597587)) (node (lf 11068532865973856059404) (lf 954873085252239432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551710789) (lf 7527136372163099492404) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 1130533262130511942) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472331) (lf 3473761) (lf 114360215797796) (lf 13758472331)) (node (lf 30239992635415) (lf 7084324435803647606824) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080987069898653896) (lf 8855401025763917086774) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298226494919463764140) (lf 7305658325498614562824) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642899) (lf 1134999476013858856) (lf 114362497499206) (lf 14429642899)) (node (lf 8389107765) (lf 9298167911833444024360) (lf 8389107765) (lf 8389107765)) (node (lf 48934106603593) (lf 9298167931624653324364) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664330421) (lf 7305739392490930634764) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1368103) (lf 107214463942708) (lf 8560181070686570725444) (lf 1368103)) (node (lf 127008023060679) (lf 6715425586424339398702) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179345) (lf 1130517865746268182) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304157569248) (lf 8781587005880947834894) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 882806686598234144) (lf 11074117765)) (node (lf 1071961176664260774) (lf 1008918477656555596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323589) (lf 8265060178308352278580) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404841) (lf 140754334449752) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95667109314694) (lf 3375473) (lf 1153030367264423972) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 7527082322370501181480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 8855355995265201438784) (lf 64327135043605) (lf 64327135043605)) (node (lf 131957436268718) (lf 7231952413996934955016) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14564139145) (lf 107213927071788) (lf 130856380121176) (lf 14564139145)) (node (lf 1581121) (lf 7822230229749414133804) (lf 1581121) (lf 1581121)) (node (lf 123709622493385) (lf 9298239993616737894484) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986667575) (lf 1044913185855111182) (lf 7986667575) (lf 7986667575))) (node (node (lf 8486285992611741450374) (lf 900819985864613942) (lf 1153055658179723332) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 8855256906177794457646) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990885) (lf 17181925408) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 1153056754067488782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 1044943972181000224) (lf 9597689991)) (node (lf 64324987412517) (lf 123151745400899) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920481182758518798) (lf 9298167918430513791028) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040943819) (lf 639585916024897544) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023081257484300) (lf 3416479) (lf 7674674288259443916838) (lf 1225023081257484300)) (node (lf 11511056563710617616424) (lf 864783492666884136) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9003002017000365523092) (lf 9298239982621621616704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363537) (lf 9002902895471056437256) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 19193397270) (lf 878301994572759086) (lf 17181868148) (lf 19193397270)) (node (lf 614467) (lf 864785691690139692) (lf 614467) (lf 614467)) (node (lf 1728715) (lf 1130537656016338952) (lf 1728715) (lf 1728715)) (node (lf 7852597305) (lf 101164599672846) (lf 7852597305) (lf 7852597305))) (node (node (lf 92919941079177) (lf 1135014320695902262) (lf 9076870049835984470086) (lf 92919941079177)) (node (lf 110514274869385) (lf 9298059828740921819182) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 16845930564) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 91269531746326) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 8560262110191096102934) (lf 1138821)) (node (lf 11611234443) (lf 1080969474624847936) (lf 9076870059731589120088) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 9298167915131978907694) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 1130512371275055172) (lf 7449944167) (lf 7449944167))) (node (node (lf 900812293645844612) (lf 3211609) (lf 1099008059235991584) (lf 900812293645844612)) (node (lf 134702859460757) (lf 1135024766928781398) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223433) (lf 8265060179407863906358) (lf 6510223433) (lf 6510223433)) (node (lf 132507057823949) (lf 140746615422984) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1745045) (lf 900827139132686376) (lf 134152767569976) (lf 1745045)) (node (lf 1564851) (lf 963862685006020648) (lf 1564851) (lf 1564851)) (node (lf 135804116164759) (lf 963882476215320652) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566579) (lf 78074720927756) (lf 8389566579) (lf 8389566579))) (node (node (lf 88255274414894044026257412) (lf 1135014320159031342) (lf 8560262128882793775160) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 1080958476085739564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2072797) (lf 1130512368053829652) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 7674728318260832927758) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 1098969576328445984) (lf 2483101701)) (node (lf 130304812884109) (lf 1008916274136809539) (lf 130304812884109) (lf 130304812884109)) (node (lf 59929625468997) (lf 8265006135112823734324) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781959) (lf 140754334302278) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 3162467) (lf 130852890460196) (lf 112711552835717)) (node (lf 101717107957927) (lf 8264916056523206393896) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933395) (lf 9298239977124063477814) (lf 5704933395) (lf 5704933395)) (node (lf 7584211047) (lf 1153012773199069192) (lf 7584211047) (lf 7584211047))) (node (node (lf 118209782145171) (lf 878300894926897196) (lf 130855172161606) (lf 118209782145171)) (node (lf 1581245) (lf 7084333445201925619756) (lf 1581245) (lf 1581245)) (node (lf 5973401673) (lf 1135023662652096590) (lf 5973401673) (lf 5973401673)) (node (lf 1103514964915290292) (lf 675618011578810382) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88859811120682653817520134) (lf 963869282075697204) (lf 7969930296323065118788) (lf 88859811120682653817520134)) (node (lf 963880284776317062) (lf 810743595673223214) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141302345474265) (lf 1130537656955863062) (lf 141302345474265) (lf 141302345474265)) (node (lf 141303352131776) (lf 8560262105793049591822) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 1062950674377408544) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 1080976068271767619) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 963869282075787316) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789159081) (lf 1130538761970434152) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1006739465) (lf 3506545) (lf 1153055656032239652) (lf 1006739465)) (node (lf 9076653868811560468630) (lf 8855247895680004816936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 1008911876090347584) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946281) (lf 8560117987306438590472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972878684649324680) (lf 963877534184423468) (lf 129757942218856) (lf 972878684649324680)) (node (lf 175926223011872) (lf 9297969755648862617644) (lf 175926223011872) (lf 175926223011872)) (node (lf 1008925627905638600) (lf 9298240000213807661152) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 135805928259766) (lf 1107963581577822222) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31338833174565) (lf 100060793167926) (lf 1153035867104346182) (lf 31338833174565)) (node (lf 57729796874309) (lf 864786791201767470) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 16845684774) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 17181081620) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3490127) (lf 972891874627551264) (lf 10134610055)) (node (lf 64324987297813) (lf 131954482479182) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412365) (lf 864791189248278582) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 7969633025762309292040) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3539325) (lf 7969885243834116915238) (lf 12013707411)) (node (lf 106115288719529) (lf 8855301938875533361192) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426915254343) (lf 8855355999663247949896) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419314385) (lf 8707800026287440527368) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 794657) (lf 900827139535339566) (lf 7969876246530466807864) (lf 794657)) (node (lf 1663171) (lf 9298023798844391161900) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 16845471756) (lf 1810525) (lf 1810525)) (node (lf 1693418338862825528) (lf 118756785979406) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 128104447402121) (lf 900827140743299136) (lf 8781623070961850581072) (lf 128104447402121)) (node (lf 128107668906183) (lf 8265060175009817395246) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693605) (lf 16846225512) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 108861718052886) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 747687700647411744) (lf 1138823)) (node (lf 15771984011) (lf 1135012667535679552) (lf 1153052362060709992) (lf 15771984011)) (node (lf 5302231115) (lf 7527091336166825705524) (lf 5302231115) (lf 5302231115)) (node (lf 7449927751) (lf 1130533261996294212) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3440987) (lf 1108019656671526944) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 1135030262339436640) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 963870381587415094) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057627309) (lf 7305649318299359805448) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147925125) (lf 92364211773480) (lf 114362363281476) (lf 12147925125)) (node (lf 2056371) (lf 7896161319033439420456) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061571270) (lf 7896161338824648720460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 9395503116) (lf 8389566517) (lf 8389566517))) (node (node (lf 125906229469349) (lf 864790088998453300) (lf 9003056044246666379320) (lf 125906229469349)) (node (lf 8412670172895966150788) (lf 8855392013067104190508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332555800657) (lf 1130537656821645332) (lf 53332555800657) (lf 53332555800657)) (node (lf 25636552814) (lf 9076680867865308987406) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 13288128544) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1135017070347386952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 7822320306140008218676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584161895) (lf 1130537660848177232) (lf 7584161895) (lf 7584161895))) (node (node (lf 122891) (lf 3178857) (lf 7305739405685070168100) (lf 122891)) (node (lf 101717107859607) (lf 7379481348182792060968) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 7896107289032050409536) (lf 16309215443) (lf 16309215443)) (node (lf 7449960527) (lf 114358336749576) (lf 7449960527) (lf 7449960527))) (node (node (lf 12416376981) (lf 864785690951942188) (lf 118761215164496) (lf 12416376981)) (node (lf 16980091061) (lf 7895990184446622285868) (lf 16980091061) (lf 16980091061)) (node (lf 6510288969) (lf 1080987063388209230) (lf 6510288969) (lf 6510288969)) (node (lf 974963) (lf 738668406630514702) (lf 974963) (lf 974963))) (node (node (lf 127005338443943) (lf 1008913530995081268) (lf 9002947964452679057476) (lf 127005338443943)) (node (lf 1646665) (lf 9297969756748374245422) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764496) (lf 138001863180320) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195139) (lf 8781695092272004923406) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 936856480001851424) (lf 2617319431)) (node (lf 12282405043) (lf 1135019269370642508) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 7896161325630509187124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1049465172316979368) (lf 140754334613612) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435940873) (lf 3408249) (lf 108862791794726) (lf 5435940873)) (node (lf 3825655861) (lf 7527091329569755938856) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771141) (lf 8265096213702441074752) (lf 134704738771141) (lf 134704738771141)) (node (lf 1657386792662171728) (lf 7674728314962298044424) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14832279693) (lf 1080958476085649452) (lf 17181769832) (lf 14832279693)) (node (lf 106115624304824) (lf 819749695416352812) (lf 106115624304824) (lf 106115624304824)) (node (lf 190221686292554) (lf 1130504670667014152) (lf 190221686292554) (lf 190221686292554)) (node (lf 1112522164304265398) (lf 7305649321597894688782) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 57728185999399) (lf 963877534855512118) (lf 9002983994349209714758) (lf 57728185999399)) (node (lf 57729259970569) (lf 8855301942174068244526) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 1130522264866586662) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 1153035863748902932) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 1098992666072973344) (lf 13355901063)) (node (lf 93091568007182266614972436) (lf 963886881576763476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 62127843434569) (lf 8855301946572114755638) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930637) (lf 82472499068936) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 3441023) (lf 8707800042780114944038) (lf 1220629)) (node (lf 12953526453) (lf 7822320299542938452008) (lf 12953526453) (lf 12953526453)) (node (lf 65426780905495) (lf 1080973869248528456) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731804368) (lf 1153035862943596552) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 319523) (lf 95668451000366) (lf 7969885253729721565240) (lf 319523)) (node (lf 46734143692805) (lf 7896107278036934131756) (lf 46734143692805) (lf 46734143692805)) (node (lf 6241820749) (lf 1130533258238197772) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 134149948997646) (lf 2072827) (lf 2072827))) (node (node (lf 128105521160329) (lf 105564055650368) (lf 9076843033735778336848) (lf 128105521160329)) (node (lf 128107132035269) (lf 963865983540903982) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 16846340214) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 135249997512726) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 1044925280483049504) (lf 1204363)) (node (lf 59926403915789) (lf 109962102161480) (lf 1153052362329145452) (lf 59926403915789)) (node (lf 13758980235) (lf 8264961099116549947444) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 140754334285892) (lf 6912794663) (lf 6912794663))) (node (node (lf 909820592747806859) (lf 3318163) (lf 8560036937906308562980) (lf 909820592747806859)) (node (lf 1499191) (lf 1135039055815114819) (lf 1499191) (lf 1499191)) (node (lf 123159329734856) (lf 8265096208204882935862) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298240007368016167116) (lf 1153011673687425032) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838659603) (lf 1008898686447255592) (lf 130855037943876) (lf 5838659603)) (node (lf 4362575925) (lf 8265105207707556298792) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002144061472918) (lf 8265105227498765598796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576213) (lf 108861046964236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8412526040113757855906) (lf 918833290969448500) (lf 9076897063737167347768) (lf 8412526040113757855906)) (node (lf 98530627489893313900199942) (lf 9298122878036193493036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944727638820388896) (lf 16845553686) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 141304224686305) (lf 9002902898769591320590) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 15972810784) (lf 10000343173)) (node (lf 1360147563759878158) (lf 954875276826345539) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 114912724082829) (lf 9298059832039456702516) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 1130533263338471512) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5301985295) (lf 3195245) (lf 1153029267752779812) (lf 5301985295)) (node (lf 135801968418983) (lf 8264925063722461151272) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 918839882334961728) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 130851011411976) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14564139159) (lf 918841537910636588) (lf 134154378182736) (lf 14564139159)) (node (lf 12953575607) (lf 7084360466799689891884) (lf 12953575607) (lf 12953575607)) (node (lf 14564384981) (lf 8855401042256591503444) (lf 14564384981) (lf 14564384981)) (node (lf 7986667575) (lf 882783596853854222) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005875364007) (lf 1135006070465912884) (lf 9076770969544670511172) (lf 127005875364007)) (node (lf 40136939708425) (lf 819750794927980590) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214430691536) (lf 138004547862560) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3416479) (lf 9003083042754686468110) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 3375437) (lf 1107993268392067104) (lf 4764852231)) (node (lf 16308953267) (lf 117653516173347) (lf 16308953267) (lf 16308953267)) (node (lf 61028197523471) (lf 8265105214304626065460) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960523) (lf 1130538762775740532) (lf 7449960523) (lf 7449960523))) (node (node (lf 5436088333) (lf 3187075) (lf 134151559610406) (lf 5436088333)) (node (lf 35737953542185) (lf 8855256902879259574312) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834406084) (lf 8855401031261475225664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 1153029265873731592) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14765490316) (lf 1135014320024813612) (lf 17181802604) (lf 14765490316)) (node (lf 140750441922744) (lf 8855256905078282829868) (lf 140750441922744) (lf 140750441922744)) (node (lf 2056413) (lf 1130522262853320712) (lf 2056413) (lf 2056413)) (node (lf 7986815065) (lf 7231871352502177021966) (lf 7986815065) (lf 7986815065))) (node (node (lf 57727112224777) (lf 1080963977066709046) (lf 9003056051943247773766) (lf 57727112224777)) (node (lf 57730333745161) (lf 7822320302841473335342) (lf 57730333745161) (lf 57730333745161)) (node (lf 8929278100447367282850) (lf 1130537658029604902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 90170020102166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4899020805) (lf 3490133) (lf 1062968266563715104) (lf 4899020805)) (node (lf 101716973740181) (lf 1080980471888609364) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965263) (lf 7822320307239519846454) (lf 7583965263) (lf 7583965263)) (node (lf 110016824881924623630630988) (lf 747672307484590088) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10182981059645083369476) (lf 774711505823563816) (lf 1153055656166457382) (lf 10182981059645083369476)) (node (lf 499763) (lf 9298059825442386935848) (lf 499763) (lf 499763)) (node (lf 135804250415315) (lf 8855392028460266979400) (lf 135804250415315) (lf 135804250415315)) (node (lf 13651122103080490516530) (lf 1153040260990173192) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1368227) (lf 954870335063883822) (lf 9002902921859335503928) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 918828887218683948) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305037) (lf 16845488142) (lf 15101305037) (lf 15101305037)) (node (lf 1711436585663037532) (lf 7305739393590442262542) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8560118005452542083208) (lf 954868679756505152) (lf 9076897076931306881104) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 7896161322331974303790) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 1130517868027969592) (lf 16443613413) (lf 16443613413)) (node (lf 3260711) (lf 8560117995003019984918) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 7969885235038023893014) (lf 155653)) (node (lf 3154468875) (lf 1008911880586788928) (lf 1153049062452035672) (lf 3154468875)) (node (lf 8560262142083443769540) (lf 8855401021365870575662) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 1130537659237564472) (lf 15369543845) (lf 15369543845))) (node (node (lf 11342520453) (lf 3473751) (lf 1071984262045827104) (lf 11342520453)) (node (lf 101716973625493) (lf 1080981565829988419) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 918834384776822838) (lf 6510223437) (lf 6510223437)) (node (lf 139104127639757) (lf 972852292208558088) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925139) (lf 878301994170105896) (lf 127555697705016) (lf 12147925139)) (node (lf 1548467) (lf 8855355982071061905448) (lf 1548467) (lf 1548467)) (node (lf 135804250415255) (lf 9298167929425630068808) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 1153052355618258952) (lf 16577880243) (lf 16577880243))) (node (node (lf 55528894341157) (lf 1080971124630487086) (lf 8781587028970692018232) (lf 55528894341157)) (node (lf 125908377215173) (lf 954857684640317484) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810645) (lf 16845537300) (lf 1810645) (lf 1810645)) (node (lf 141304224719085) (lf 9076626824669780443150) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 936839987327189024) (lf 7158066364012550996100)) (node (lf 11068532865973856010252) (lf 963880282359513160) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551710733) (lf 864790089736650804) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 1130534361642156102) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 3490145) (lf 118758262374436) (lf 112711552835723)) (node (lf 65424633159703) (lf 7379472340983537303592) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 9298122883533751631926) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 7674593206973476683784) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282159239) (lf 783720904101576748) (lf 118760544075846) (lf 12282159239)) (node (lf 8389107757) (lf 9298239969427482083368) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 9298239989218691383372) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980628) (lf 7969876222341210996748) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 30239724216359) (lf 954862087988478004) (lf 9002902928456405270596) (lf 30239724216359)) (node (lf 118210990497927) (lf 7084360467899201519662) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345490649) (lf 1130522263792844822) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304157569216) (lf 9002947934765865107470) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 891813885987192864) (lf 13221601413)) (node (lf 1071952929991475342) (lf 1008918473160097859) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724033677) (lf 8855355988668131672116) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 1130533264412213352) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11678113930) (lf 3408241) (lf 9002983975657512042532) (lf 11678113930)) (node (lf 9076653869361651925142) (lf 810740297138339880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 9298077853035035983936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436235950) (lf 7305739390291907379208) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 101165137297544) (lf 954857689941966892) (lf 134154915053656) (lf 101165137297544)) (node (lf 1441187618913452064) (lf 7896017206044386557996) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15101272277) (lf 8855446079352376918102) (lf 15101272277) (lf 15101272277)) (node (lf 135805995245751) (lf 1062927584633028622) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8486322021408760414342) (lf 900827140072210486) (lf 1153056757691367492) (lf 8486322021408760414342)) (node (lf 48933166964745) (lf 9297978763947629002798) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876163) (lf 16845668388) (lf 1876163) (lf 1876163)) (node (lf 3383707) (lf 9932374036) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 1071965570347876384) (lf 10134560903)) (node (lf 31339638464533) (lf 123158389325902) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920480632667160590) (lf 9298239976024551850036) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040943787) (lf 6124958618387998687240) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023081257467912) (lf 3441021) (lf 8560118003799113007142) (lf 1225023081257467912)) (node (lf 106115288719541) (lf 7822284270745919422504) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834291348) (lf 918844280381472840) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419347177) (lf 1153030365385375752) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 19193397262) (lf 864786796906020910) (lf 17181884534) (lf 19193397262)) (node (lf 680003) (lf 7822284272944942678060) (lf 680003) (lf 680003)) (node (lf 2056403) (lf 1130538755527983112) (lf 2056403) (lf 2056403)) (node (lf 7852466233) (lf 107761669537806) (lf 7852466233) (lf 7852466233))) (node (node (lf 128104447402149) (lf 900825483422728227) (lf 1153052359779008582) (lf 128104447402149)) (node (lf 119311039013063) (lf 918829986730311726) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 16845946950) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 7305658333195195957270) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 8781695096670051434518) (lf 1204357)) (node (lf 15772000427) (lf 1080969471201927232) (lf 9076897081329353392216) (lf 15772000427)) (node (lf 8560262142083443769480) (lf 9298239972726016966702) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 1130517868833275972) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3277145) (lf 140753326932000) (lf 1138699)) (node (lf 134702322458773) (lf 1080987066810892384) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965257) (lf 8855355989767643299894) (lf 7583965257) (lf 7583965257)) (node (lf 132507057823917) (lf 6125057697579801018376) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147925125) (lf 918826688060915747) (lf 135252279214136) (lf 12147925125)) (node (lf 1564843) (lf 1008898681950814248) (lf 1564843) (lf 1564843)) (node (lf 135804653068487) (lf 1008918473160114252) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852679221) (lf 7969633027961332547596) (lf 7852679221) (lf 7852679221))) (node (node (lf 99517413531813) (lf 819754099167117364) (lf 8707836081472738623544) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 1135001672419491884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321431) (lf 1130522263658627092) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345000124) (lf 7969876223440722624526) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 140748628738080) (lf 4630585349)) (node (lf 846771849111306380) (lf 1080973869248479299) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 8855301945472603127860) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1130522267685158992) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758734477) (lf 3195235) (lf 134151425392676) (lf 13758734477)) (node (lf 135802102669491) (lf 8855211866882985787432) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430150867) (lf 7527172407557188288576) (lf 14430150867) (lf 14430150867)) (node (lf 7584211023) (lf 101164197019656) (lf 7584211023) (lf 7584211023))) (node (node (lf 118209782145159) (lf 819749701120606252) (lf 134153707094086) (lf 118209782145159)) (node (lf 16980123837) (lf 7379481350381815316524) (lf 16980123837) (lf 16980123837)) (node (lf 53332287332425) (lf 1008923970718318670) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298262528114529304756) (lf 82472901722126) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88859811120685952352403462) (lf 963877534721294388) (lf 8560226106682844512324) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 7822230230848925761582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345474257) (lf 1130538756467507222) (lf 141302345474257) (lf 141302345474257)) (node (lf 1157563658807279808) (lf 9002983963562884136974) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1098979471933243424) (lf 1105927)) (node (lf 1466419) (lf 1080976073842098252) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1008905279020580916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110461640) (lf 140754334580840) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2214715405) (lf 3539313) (lf 1153056755543883812) (lf 2214715405)) (node (lf 1515577) (lf 9297969753449839362088) (lf 1515577) (lf 1515577)) (node (lf 102762974726246480931749908) (lf 1080969471202017344) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946257) (lf 9076626821371245559816) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118759605059720) (lf 1008900880973979692) (lf 130857453863016) (lf 118759605059720)) (node (lf 175926222979104) (lf 7084369473998944649260) (lf 175926222979104) (lf 175926222979104)) (node (lf 761939) (lf 1130484879457419272) (lf 761939) (lf 761939)) (node (lf 135805928128694) (lf 140747018076174) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 22542605918217) (lf 954863187500105782) (lf 8560262136579375169606) (lf 22542605918217)) (node (lf 44535120437257) (lf 7822284274044454305838) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 1130504672680280102) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 7305739396888977145876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 1044949469739221024) (lf 11208351879)) (node (lf 93089501971846011145191444) (lf 138546787237955) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843434573) (lf 7822284278442500816950) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930667) (lf 9076437670186895654920) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161191059) (lf 3359103) (lf 8560181054193896308774) (lf 14161191059)) (node (lf 12953526455) (lf 9298023796645367906344) (lf 12953526455) (lf 12953526455)) (node (lf 48934106488855) (lf 9298077857433082495048) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107210014928) (lf 8781587002582412951560) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6510092321) (lf 918829992434565166) (lf 8560172056890246201400) (lf 6510092321)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 6510321749) (lf 1130504670935449612) (lf 6510321749) (lf 6510321749)) (node (lf 1693418338862694456) (lf 127552879132686) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 101716168319113) (lf 918839888039215168) (lf 9076770976141740277840) (lf 101716168319113)) (node (lf 119310502125705) (lf 8855355985369596788782) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564549) (lf 16846258284) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 114359276273686) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 11006148640) (lf 1204359)) (node (lf 8633859947400709554314) (lf 1135014321366990912) (lf 9076897090125446414440) (lf 8633859947400709554314)) (node (lf 7181295691) (lf 819754093462863924) (lf 7181295691) (lf 7181295691)) (node (lf 7449927719) (lf 1130534361507938372) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3473755) (lf 140753863868448) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 1135030259721961539) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579145) (lf 1080963973643878454) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590605) (lf 7969732104954111623176) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295408773) (lf 107213658636328) (lf 118760409858116) (lf 14295408773)) (node (lf 2056363) (lf 8265096200508301541416) (lf 2056363) (lf 2056363)) (node (lf 8191327264458147414166) (lf 8265096220299510841420) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 828739301008474124) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517413499013) (lf 878307492533633076) (lf 9076843020541638803512) (lf 99517413499013)) (node (lf 1630279) (lf 9298113870836938735660) (lf 1630279) (lf 1630279)) (node (lf 53332555800609) (lf 140754333892628) (lf 53332555800609) (lf 53332555800609)) (node (lf 3129462) (lf 1153029266276384782) (lf 3129462) (lf 3129462)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 13959299104) (lf 4630683653)) (node (lf 1433647) (lf 112155421147203) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 7896107282434980642868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161893) (lf 1130538760359821392) (lf 7584161893) (lf 7584161893))) (node (node (lf 122887) (lf 3211625) (lf 8560118002699601379364) (lf 122887)) (node (lf 135802102669479) (lf 7527055300772736909352) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 8265042170506912530496) (lf 14430134419) (lf 14430134419)) (node (lf 7449731119) (lf 118756383326216) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563860629) (lf 900814488306475052) (lf 127557308317776) (lf 14563860629)) (node (lf 1548461) (lf 8264925065921484406828) (lf 1548461) (lf 1548461)) (node (lf 12691792317210438565960) (lf 1135030259721961550) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986896951) (lf 747675606019473422) (lf 7986896951) (lf 7986896951))) (node (node (lf 100616656707719) (lf 1080962877555081268) (lf 1153035866970128452) (lf 100616656707719)) (node (lf 44535120453701) (lf 7084369475098456277038) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564942040) (lf 138001997414432) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3219847) (lf 9003056021156922195982) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 972885277557686304) (lf 4764803079)) (node (lf 12148170899) (lf 116559171977294) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806791) (lf 8265096207105371308084) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080992019110232232) (lf 1130537662861443182) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436088335) (lf 3424633) (lf 114360350015526) (lf 5436088335)) (node (lf 35737953558569) (lf 819747496393097256) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311307415701) (lf 8855392024062220468288) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662138960) (lf 7969876220142187741192) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12617678988) (lf 1080971124496269356) (lf 130857722298476) (lf 12617678988)) (node (lf 1153027620231151800) (lf 7822239236948668891180) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827037) (lf 1130511267736879112) (lf 1827037) (lf 1827037)) (node (lf 7986913385) (lf 7969732108252646506510) (lf 7986913385) (lf 7986913385))) (node (node (lf 57727112241161) (lf 1008906383028650038) (lf 9076770970644182138950) (lf 57727112241161)) (node (lf 57730333810761) (lf 9298023799943902789678) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925283) (lf 1130531060959739942) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 10066591766) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 1107999865461932064) (lf 13356032135)) (node (lf 93091568025196665124454420) (lf 1008922871206674499) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436465225) (lf 9298023804341949300790) (lf 5436465225) (lf 5436465225)) (node (lf 68727060930605) (lf 7305586267904576503816) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801122323) (lf 3473791) (lf 9002947947960004640806) (lf 46732801122323)) (node (lf 12416622761) (lf 7896107275837910876200) (lf 12416622761) (lf 12416622761)) (node (lf 12618104419557713788998) (lf 1135017065582280776) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153054011597586640) (lf 8560262102494514708488) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 352291) (lf 95662746656814) (lf 8560181064089500958776) (lf 352291)) (node (lf 55531042086981) (lf 8265042159511796252716) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389369941) (lf 1130537656284774412) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 135249460641806) (lf 2056435) (lf 2056435))) (node (node (lf 828755251310133384) (lf 105558351306816) (lf 8781713142954398154832) (lf 828755251310133384)) (node (lf 114912455598217) (lf 1008901980485697582) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 2097403) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 17181098006) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335435) (lf 3522869) (lf 1098968476816801824) (lf 1335435)) (node (lf 11068316684945203691532) (lf 109956397858883) (lf 9076897093423981297774) (lf 11068316684945203691532)) (node (lf 15772246155) (lf 8855256909476329340980) (lf 15772246155) (lf 15772246155)) (node (lf 16040927463) (lf 1130517868967493702) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3375457) (lf 101166076067876) (lf 1155085)) (node (lf 31339772698647) (lf 1135039060579942512) (lf 31339772698647) (lf 31339772698647)) (node (lf 131955422757064) (lf 8855392018564662329398) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007368016167084) (lf 91268592222216) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838921751) (lf 1008898681950724136) (lf 134153572876356) (lf 5838921751)) (node (lf 4362575917) (lf 8855401018067335692328) (lf 4362575917) (lf 4362575917)) (node (lf 9076798001593970114710) (lf 8855401037858544992332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576181) (lf 114358605185036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8412490009117514285188) (lf 918833285130903604) (lf 1153055657374416952) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 8855446056262632734764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401323098144) (lf 1130504671606538262) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 141304224686273) (lf 9076689875064563744782) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 16375513120) (lf 11074084997)) (node (lf 1360147563759845390) (lf 954875284275494988) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 112713566560397) (lf 918833285265195060) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047028777) (lf 1130534362850115672) (lf 7047028777) (lf 7047028777))) (node (node (lf 5301985295) (lf 3285391) (lf 7969885242734605287460) (lf 5301985295)) (node (lf 135802505322663) (lf 9297942731852075089960) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610181) (lf 7822338327135587500096) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436268774) (lf 134149546344456) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12416360585) (lf 94563234840611) (lf 135253889826896) (lf 12416360585)) (node (lf 12953575599) (lf 7379508371979579588652) (lf 12953575599) (lf 12953575599)) (node (lf 123709622509769) (lf 9298122900026426048596) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986896983) (lf 891790796242812942) (lf 7986896983) (lf 7986896983))) (node (node (lf 127005338427527) (lf 1135014320561684532) (lf 1153040265016705092) (lf 127005338427527)) (node (lf 48933703852103) (lf 7822239238048180518958) (lf 48933703852103) (lf 48933703852103)) (node (lf 106994141370981130044981282) (lf 138004682096672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 9076870019049658892302) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3391821) (lf 140750642249760) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 117653516173379) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920481182758551622) (lf 8855401024664405458996) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040960235) (lf 140754334679156) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436088329) (lf 3219847) (lf 135251071254566) (lf 5436088329)) (node (lf 4362543157) (lf 9297978760649094119464) (lf 4362543157) (lf 4362543157)) (node (lf 8117540287063797563540) (lf 9298122889031309770816) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 7674737322161552801800) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120958896734348) (lf 810743601377476654) (lf 135255903092846) (lf 120958896734348)) (node (lf 140750441906360) (lf 9297978762848117375020) (lf 140750441906360) (lf 140750441906360)) (node (lf 1827027) (lf 1130531058946473992) (lf 1827027) (lf 1827027)) (node (lf 7986815033) (lf 7969741115451901263886) (lf 7986815033) (lf 7986815033))) (node (node (lf 57728185999369) (lf 1080963973643788342) (lf 8781713137456840015942) (lf 57728185999369)) (node (lf 114912455614661) (lf 7896107279136445759534) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 6789140491931134230550) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4899282953) (lf 3539285) (lf 1071975465952673824) (lf 4899282953)) (node (lf 99517816152213) (lf 1135023665269669972) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 7896107283534492270646) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824868412175078228012) (lf 9127067656) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1243039680132456452) (lf 783718705078321192) (lf 107764488110136) (lf 1243039680132456452)) (node (lf 499755) (lf 918826688195428392) (lf 499755) (lf 499755)) (node (lf 122610110881991) (lf 9298113886230101524552) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 8781695088973470040072) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 1008901984982138926) (lf 1153030368606601272) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 7822338316140471222316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980386013) (lf 1130512367651176462) (lf 16980386013) (lf 16980386013)) (node (lf 1711436585663037500) (lf 7674674275065304383502) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1044936279962468488) (lf 954870336271843392) (lf 1153055658985029712) (lf 1044936279962468488)) (node (lf 128107668971721) (lf 8265096203806836424750) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 1130522266074546232) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 9002839852772854530070) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 8560181045397803286550) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 1008911876090257472) (lf 9003074076237361938520) (lf 7181033515)) (node (lf 7969930299079227113608) (lf 9298122879135705120814) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9003074085041038983332) (lf 1130538758749208632) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13490004101) (lf 3490135) (lf 1099005860212703264) (lf 13490004101)) (node (lf 134702591025317) (lf 1080981571400237142) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965261) (lf 7822338321638029361206) (lf 7583965261) (lf 7583965261)) (node (lf 139104127639725) (lf 1044909887320227848) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220741) (lf 864783498371137576) (lf 129754720993336) (lf 1220741)) (node (lf 1548459) (lf 9298077839840896450600) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 9298239987019668127816) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 1153055654153191432) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274378863047984037892) (lf 1135002774548742190) (lf 9002947957855609290808) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 963864884029276204) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353229) (lf 1130504671472320532) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719037) (lf 1153022669206519822) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 872488965) (lf 3277113) (lf 972868784883023904) (lf 872488965)) (node (lf 130303739125901) (lf 963880277192015939) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 7822284277342989189172) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 1130537660177088582) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988677) (lf 3514795) (lf 127554355527716) (lf 11610988677)) (node (lf 11437512781245968695334) (lf 7527046293573482151976) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 5839167571) (lf 8855446061760190873654) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999))) (node (node (lf 14429642887) (lf 878297596391964716) (lf 127556637229126) (lf 14429642887)) (node (lf 12953559221) (lf 6641611587432091074604) (lf 12953559221) (lf 12953559221)) (node (lf 53332287348809) (lf 963886874261880910) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513980596) (lf 7969885229540465754124) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88858040197222780681601030) (lf 954862082686738484) (lf 9076689904751377694788) (lf 88858040197222780681601030)) (node (lf 127008023044231) (lf 7379508373079091216430) (lf 127008023044231) (lf 127008023044231)) (node (lf 141302345490641) (lf 1130531059885998102) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304157438144) (lf 9076734911060837531662) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 972878680487821344) (lf 11074183301)) (node (lf 1071961176664260750) (lf 1008918479804039244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323533) (lf 9298077846437966217268) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388457) (lf 1130534363923857512) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11678113926) (lf 3457393) (lf 1153040262869221412) (lf 11678113926)) (node (lf 9076626847213796245654) (lf 7822230227550390878248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 954868679756595264) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407344877742) (lf 7674674271766769500168) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118757323341960) (lf 954857684640227372) (lf 135254426697816) (lf 118757323341960)) (node (lf 175926223011896) (lf 8264952087519248678956) (lf 175926223011896) (lf 175926223011896)) (node (lf 14564368585) (lf 9298167937122211463254) (lf 14564368585) (lf 14564368585)) (node (lf 135805189939383) (lf 1071934784021987342) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8486322024707295297670) (lf 918841538581725238) (lf 7969930297422576746566) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 7379562416274619760686) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 1130533259848810532) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 90169885884436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 1107994367903711264) (lf 11208302727)) (node (lf 64325255864357) (lf 131952334995534) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 7379562420672666271798) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 78074452492296) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 3473789) (lf 7674728331454972461094) (lf 1543675923)) (node (lf 101717107974313) (lf 7896071247040891846696) (lf 101717107974313) (lf 101717107974313)) (node (lf 1761367) (lf 7822338331533634011208) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 7969930263337716285448) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 19193315342) (lf 900815587817930787) (lf 7305793459875714990136) (lf 19193315342)) (node (lf 1614019) (lf 7896071249239915102252) (lf 1614019) (lf 1614019)) (node (lf 2056395) (lf 140754333794312) (lf 2056395) (lf 2056395)) (node (lf 7047159865) (lf 108861181181966) (lf 7047159865) (lf 7047159865))) (node (node (lf 101716168335497) (lf 900825489529700416) (lf 1153055658313941062) (lf 101716168335497)) (node (lf 128107132035271) (lf 7822338317239982850094) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 16846028880) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 9076545764274534137878) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 9076870023447705403414) (lf 1335429)) (node (lf 11745452171) (lf 1080971125838446656) (lf 1153055659521900632) (lf 11745452171)) (node (lf 8560262142083443753096) (lf 7084369478396991160372) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 1130522266879852612) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3359067) (lf 1108016358136594464) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 1080987063388209219) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7584096337) (lf 9298077847537477845046) (lf 7584096337) (lf 7584096337)) (node (lf 139104396091597) (lf 90169080578056) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295408773) (lf 918826693899681832) (lf 17181376568) (lf 14295408773)) (node (lf 2056383) (lf 1080956277062484008) (lf 2056383) (lf 2056383)) (node (lf 122609976533143) (lf 1080976068271784012) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329415253) (lf 738667307118886924) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 125905692598437) (lf 878301994975412276) (lf 9002983986652628320312) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 7896161321232462676012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15034212566) (lf 1130531059751780372) (lf 15034212566) (lf 15034212566)) (node (lf 9445872513899808129212) (lf 8560172033800502018062) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 12348489760) (lf 2483134469)) (node (lf 1062952877763674276) (lf 1080973874818842696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 9298023803242437673012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 1130531063778312272) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891447050372) (lf 3309923) (lf 135250937036836) (lf 918828891447050372)) (node (lf 105015777091751) (lf 9297933724652820332584) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309199059) (lf 900825483825446976) (lf 16309199059) (lf 16309199059)) (node (lf 7584210991) (lf 107761266884616) (lf 7584210991) (lf 7584210991))) (node (node (lf 963870385950048390) (lf 878301994438541356) (lf 135253218738246) (lf 963870385950048390)) (node (lf 12685058221) (lf 783720898397323308) (lf 12685058221) (lf 12685058221)) (node (lf 6510288981) (lf 1080981565829988430) (lf 6510288981) (lf 6510288981)) (node (lf 1135041811574325428) (lf 7674521152677973508110) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 100617059377319) (lf 1008905283517022260) (lf 8707800059272789360708) (lf 100617059377319)) (node (lf 8486466154191170060422) (lf 7896017207143898185774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345441489) (lf 137999849668640) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162371) (lf 9076770939857856561166) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 140749836845088) (lf 1006706695)) (node (lf 3691421747) (lf 1135019267223158860) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 1080962874132250676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110461608) (lf 1130534364192292972) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5435940877) (lf 3391859) (lf 101166210285606) (lf 5435940877)) (node (lf 35737953558581) (lf 7084369471799921393704) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400518164) (lf 1135012667535769664) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913489) (lf 1153022668803866632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118759605043336) (lf 1008913530458210348) (lf 134155988795496) (lf 118759605043336)) (node (lf 141300197744825) (lf 7379517379178834346028) (lf 141300197744825) (lf 141300197744825)) (node (lf 761931) (lf 1130494775062216712) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 90169483231246) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 57727112241189) (lf 954863182198366262) (lf 8707836089169320017990) (lf 57727112241189)) (node (lf 57730333745221) (lf 7896071250339426730030) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 1130511269750145062) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 7969885233938512265236) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3178833) (lf 1062963868517138464) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 138551552344142) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465229) (lf 7896071254737473241142) (lf 5436465229) (lf 5436465229)) (node (lf 62129722662989) (lf 1152999579059339272) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14161207443) (lf 3383707) (lf 9002902911963730853926) (lf 14161207443)) (node (lf 12416639145) (lf 7527172394363048755240) (lf 12416639145) (lf 12416639145)) (node (lf 65426915254295) (lf 963880277192065096) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919587536) (lf 9002947931467330224136) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6510092321) (lf 918829986596020270) (lf 1153029269094957112) (lf 6510092321)) (node (lf 1613893) (lf 900814488709169196) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 1130517865075179532) (lf 6510321741) (lf 6510321741)) (node (lf 1693418338057388088) (lf 129751902421006) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 128105521160357) (lf 918839882200670272) (lf 8781695128555888640080) (lf 128105521160357)) (node (lf 128106595147913) (lf 9298077843139431333934) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 16846274670) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 118757322850326) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 828752495148040224) (lf 1335431)) (node (lf 1417261) (lf 918844280247222339) (lf 1153055660595642472) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 7822239241346715402292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798663) (lf 1130537660042870852) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3490139) (lf 91270471270436) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 1135030264486920288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353741) (lf 1135007169977630774) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590573) (lf 8560027915313891016712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295670933) (lf 954870334661230632) (lf 127556503011396) (lf 14295670933)) (node (lf 1126004373065187498) (lf 8855392010868080934952) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 9076798002144061571222) (lf 8855392030659290234956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852433461) (lf 140746883858444) (lf 7852433461) (lf 7852433461))) (node (node (lf 125906229502117) (lf 900818886352986164) (lf 9003074058645175894072) (lf 125906229502117)) (node (lf 47834058006599) (lf 8265105209906579554348) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332287299617) (lf 137998775877654) (lf 53332287299617) (lf 53332287299617)) (node (lf 3129454) (lf 7969885230639977381902) (lf 3129454) (lf 3129454)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 14496235552) (lf 4630814725)) (node (lf 61026049777679) (lf 112163272900684) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 8265042163909842763828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584161865) (lf 140754334384208) (lf 7584161865) (lf 7584161865))) (node (node (lf 385039) (lf 3309929) (lf 9002839860469435924516) (lf 385039)) (node (lf 135802102669463) (lf 783718699374067752) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309182611) (lf 8855337980866691924032) (lf 16309182611) (lf 16309182611)) (node (lf 110620845065368920025317422) (lf 127552476479496) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416376969) (lf 900827139401121836) (lf 129756331606096) (lf 12416376969)) (node (lf 16980091053) (lf 9297942734051098345516) (lf 16980091053) (lf 16980091053)) (node (lf 123709622509781) (lf 1135039055815114830) (lf 123709622509781) (lf 123709622509781)) (node (lf 974935) (lf 9529720846) (lf 974935) (lf 974935))) (node (node (lf 127004935774343) (lf 1080962874132160564) (lf 8560262135479863541828) (lf 127004935774343)) (node (lf 48933166964805) (lf 7379517380278345973806) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564942032) (lf 138002668584992) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260675) (lf 9076842997451894620174) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 1044942872669356064) (lf 1543626759)) (node (lf 16308936883) (lf 116553870327875) (lf 16308936883) (lf 16308936883)) (node (lf 44535523106831) (lf 8855392017465150701620) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080992018976014504) (lf 1130538762373087342) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2214699017) (lf 3449251) (lf 118758396592166) (lf 2214699017)) (node (lf 4362543159) (lf 7822239234749645635624) (lf 4362543159) (lf 4362543159)) (node (lf 134704738771093) (lf 9298113881832055013440) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657386792527921232) (lf 8560172030501967134728) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14765162636) (lf 1135001675037114412) (lf 134156257230956) (lf 14765162636)) (node (lf 1153027620231151800) (lf 7896026213243641315372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810643) (lf 1130512367248523272) (lf 1810643) (lf 1810643)) (node (lf 7986913369) (lf 9076536752677232869390) (lf 7986913369) (lf 7986913369))) (node (node (lf 31338833158153) (lf 1008906378532118582) (lf 1153040265150922822) (lf 31338833158153)) (node (lf 48933703852041) (lf 7527172397661583638574) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990851) (lf 1130533259983028262) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 972859988789952534) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 140751447654432) (lf 7305658333200028598407)) (node (lf 93091568025198314593222676) (lf 1008922877850550356) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192783) (lf 7527172402059630149686) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722466349) (lf 7969669054559328321544) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243039678052057092) (lf 3506559) (lf 9076734924254977064998) (lf 1243039678052057092)) (node (lf 12953526441) (lf 8265042157312772997160) (lf 12953526441) (lf 12953526441)) (node (lf 12618104419557713788950) (lf 7896161336625625464904) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1990771) (lf 9002983960264349253640) (lf 1990771) (lf 1990771))) (node (node (lf 417827) (lf 107214061289518) (lf 8707755016679445807160) (lf 417827)) (node (lf 46734412128261) (lf 8855337969871575646252) (lf 46734412128261) (lf 46734412128261)) (node (lf 8389369933) (lf 1130538755796418572) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 17181032462) (lf 2056427) (lf 2056427))) (node (node (lf 1044936279962468516) (lf 107215269249088) (lf 9003074071839315427408) (lf 1044936279962468516)) (node (lf 128107668906181) (lf 1080959575597367342) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 1130511270958104632) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 7305739397988488773654) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 140748494503968) (lf 1597579)) (node (lf 11068532865973856059428) (lf 109964249645128) (lf 1153056760509939822) (lf 11068532865973856059428)) (node (lf 1053954476615417994) (lf 9297978767246163886132) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577798375) (lf 1130522267014070342) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167751181) (lf 3408225) (lf 107763145932836) (lf 5167751181)) (node (lf 65424767508519) (lf 6641602578033813061672) (lf 65424767508519) (lf 65424767508519)) (node (lf 131956429430988) (lf 9298113876334496874550) (lf 131956429430988) (lf 131956429430988)) (node (lf 8855504637150434525356) (lf 6789149491433807593480) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10256777044238822162438) (lf 1008913530189774888) (lf 135253084520516) (lf 10256777044238822162438)) (node (lf 8389140541) (lf 9298122875837170237480) (lf 8389140541) (lf 8389140541)) (node (lf 1777753) (lf 9298122895628379537484) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 134149814779916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526037914533249156) (lf 918841538447507508) (lf 7674737355146901635140) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 9298167914032467279916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401323032608) (lf 1130511268676403222) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 141304224555201) (lf 1153030365788028942) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 16509747232) (lf 13221568645)) (node (lf 131403384938639) (lf 963882476215304259) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 7822338320538517733428) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807456308923179341512744) (lf 1130537661385048152) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95667109314694) (lf 3309935) (lf 8560181053094384680996) (lf 95667109314694)) (node (lf 135801968320663) (lf 7084360464600666636328) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 7896125303430559924288) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 135249057988616) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14563844233) (lf 94568939372588) (lf 17181573200) (lf 14563844233)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 15101272279) (lf 8855446078252865290324) (lf 15101272279) (lf 15101272279)) (node (lf 7986896951) (lf 936826793187606542) (lf 7986896951) (lf 7986896951))) (node (node (lf 6715398561535624495238) (lf 864791194952532022) (lf 9003056050843736145988) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 7896026214343152943150) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892581) (lf 138005084799008) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 1153052356020912142) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3457357) (lf 936857579513495584) (lf 4764917767)) (node (lf 1482805) (lf 117660831105102) (lf 1482805) (lf 1482805)) (node (lf 12322785372643846045710) (lf 9298122882434240004148) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 15906726091) (lf 140754334695542) (lf 15906726091) (lf 15906726091))) (node (node (lf 1224996691770441736) (lf 3375485) (lf 17181229094) (lf 1224996691770441736)) (node (lf 3825639465) (lf 7379562412976084877352) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406036) (lf 8855446067257749012544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363561) (lf 7969885227341442498568) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214780943) (lf 878300895061114926) (lf 17181818990) (lf 2214780943)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 1827019) (lf 1130533257969762312) (lf 1827019) (lf 1827019)) (node (lf 7986683961) (lf 9076545759876487626766) (lf 7986683961) (lf 7986683961))) (node (node (lf 10920940896786378440740) (lf 1080971125167358006) (lf 1153051260267364422) (lf 10920940896786378440740)) (node (lf 119310502125765) (lf 8265042160611307880494) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315726437) (lf 140754334040102) (lf 7315726437) (lf 7315726437)) (node (lf 3211543) (lf 7305649325995941199894) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205152082650513412) (lf 3359063) (lf 1098997064119549984) (lf 9740205152082650513412)) (node (lf 134702322573477) (lf 1135023662652096579) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418185) (lf 8265042165009354391606) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 828737101985218568) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220755) (lf 810740302842593320) (lf 108863999754296) (lf 1220755)) (node (lf 417835) (lf 7822338313941447966760) (lf 417835) (lf 417835)) (node (lf 135804653084887) (lf 8855401035659521736776) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443662547) (lf 9003056017858387312648) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 1008901980485607470) (lf 7969930289725995352120) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 7896125292435443646508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843421) (lf 1130531059349127182) (lf 1843421) (lf 1843421)) (node (lf 1711436585662906428) (lf 7969822180245194080270) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1044936279962452104) (lf 963875884313002048) (lf 1153056758496673872) (lf 1044936279962452104)) (node (lf 119311039013001) (lf 8855392014166615818286) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 1130531062167699512) (lf 15906676901) (lf 15906676901)) (node (lf 3326247) (lf 1153022669743390742) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1106053) (lf 3457325) (lf 9002902903167637831702) (lf 1106053)) (node (lf 11745468587) (lf 1008913531800387648) (lf 9003083083436616695896) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 8855446057362144362542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 140754334187576) (lf 1892455) (lf 1892455))) (node (node (lf 13490266249) (lf 3178841) (lf 140753058463776) (lf 13490266249)) (node (lf 134702591025301) (lf 1135024762163740739) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 7896125297933001785398) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 1098953083653980168) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1482901) (lf 900812289282998307) (lf 130854232637496) (lf 1482901)) (node (lf 2056381) (lf 954855485617061928) (lf 2056381) (lf 2056381)) (node (lf 118211661586583) (lf 954875276826361932) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 6051171644292049518604) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414891845003001860) (lf 1135002771931029550) (lf 9076734934150581715000) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 1008900880974069804) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810637) (lf 1130511268542185492) (lf 1810637) (lf 1810637)) (node (lf 141304224653501) (lf 7305793436785970806798) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1044926379994693664) (lf 1409359877)) (node (lf 130303739076749) (lf 963880284506996808) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 7896071253637961613364) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 1130538759688732742) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472325) (lf 3539297) (lf 129753378816036) (lf 13758472325)) (node (lf 11437512781245968695318) (lf 7822194198753371848744) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7718215763) (lf 9298167919530025418806) (lf 7718215763) (lf 7718215763)) (node (lf 7584211051) (lf 8560036922513145774088) (lf 7584211051) (lf 7584211051))) (node (node (lf 14429905047) (lf 810742501865848876) (lf 129755660517446) (lf 14429905047)) (node (lf 12953559213) (lf 6715398563727063498796) (lf 12953559213) (lf 12953559213)) (node (lf 6510288983) (lf 1080980466318344270) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513849524) (lf 8707800028486463782924) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 88859811084653856798556166) (lf 954870335466537012) (lf 1153030369411907652) (lf 88859811084653856798556166)) (node (lf 1035945575462789314) (lf 7527082325669036064814) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123709890961617) (lf 1130534358420930582) (lf 123709890961617) (lf 123709890961617)) (node (lf 1157563658807279808) (lf 1153035863346249742) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 1044936275599491104) (lf 13221666949)) (node (lf 1071961176664227982) (lf 1080976071694614604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121509793800333) (lf 954862082686828596) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108474212521) (lf 1130537662458789992) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95667109314694) (lf 3482023) (lf 1153049058962374692) (lf 95667109314694)) (node (lf 9076653869361651826838) (lf 8264952085320225423400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 963875879145553984) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 7969822176946659196936) (lf 1974385) (lf 1974385))) (node (node (lf 118759605059732) (lf 963864884029186092) (lf 17181638744) (lf 118759605059732)) (node (lf 1441187618913452064) (lf 8855247897879028072492) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15101272265) (lf 9298239994716249522262) (lf 15101272265) (lf 15101272265)) (node (lf 135805928259798) (lf 1098956382188863502) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1384489) (lf 100066497511478) (lf 8560226107782356140102) (lf 1384489)) (node (lf 48933703852101) (lf 7527136368864564609070) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 140754334023716) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 114359142055956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 140750776483872) (lf 13355786375)) (node (lf 64325255864341) (lf 131948912164931) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523156041) (lf 7527136373262611120182) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224444023324234301610) (lf 6789041405042750504968) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3506557) (lf 1153029267886997542) (lf 10134659219)) (node (lf 12416639157) (lf 8265006128515753967656) (lf 12416639157) (lf 12416639157)) (node (lf 48934106587207) (lf 8265060189303468556360) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419347153) (lf 8560226073697495678984) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 532513) (lf 900815593925050414) (lf 7674728341350577111096) (lf 532513)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 1126021967398977738) (lf 137998104789004) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1693418338862825560) (lf 114358739402766) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 128105521160359) (lf 900825483422752832) (lf 8560262142076933308496) (lf 128105521160359)) (node (lf 114912455614601) (lf 7896125293534955274286) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 16846094424) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 101165136543766) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 9076897045045469675542) (lf 1597573)) (node (lf 15772016811) (lf 1135012670153392192) (lf 1153056759033544792) (lf 15772016811)) (node (lf 1663051) (lf 7379517383576880857140) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 1130531062973005892) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 3391835) (lf 140753461166112) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 1080987068958376032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461298487368) (lf 954863182198456374) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104396091565) (lf 6789140484234552836104) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295670933) (lf 918841537642201128) (lf 108864805060676) (lf 14295670933)) (node (lf 1466539) (lf 1134999473396236328) (lf 1466539) (lf 1466539)) (node (lf 135804116066455) (lf 1135019264605536332) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566549) (lf 747674506507845644) (lf 8389566549) (lf 8389566549))) (node (node (lf 99517145063557) (lf 864790095440904244) (lf 9076770962947600744504) (lf 99517145063557)) (node (lf 8412670170696942895236) (lf 8265096202707324796972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 1130534358286712852) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 9002893891570336563214) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 13153894432) (lf 4630618117)) (node (lf 1062952877763674252) (lf 1135017065582231619) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344237589254090412032012) (lf 900818886755680308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 1130533262801600592) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3342691) (lf 17181212708) (lf 1171471)) (node (lf 135802505339063) (lf 7084333443002902364200) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 7822320312737077985344) (lf 14295916691) (lf 14295916691)) (node (lf 62129856700463) (lf 108860778528776) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10134659209) (lf 864785697394393132) (lf 17181491270) (lf 10134659209)) (node (lf 1548469) (lf 7822203208151649861676) (lf 1548469) (lf 1548469)) (node (lf 5973385289) (lf 1135024762163740750) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 9076473702282449567758) (lf 2023543) (lf 2023543))) (node (node (lf 96218610196615) (lf 1008905279020490804) (lf 8781587035567761784900) (lf 96218610196615)) (node (lf 1035945575395639430) (lf 8264952088618760306734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9445746397716005191888) (lf 2056224) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3187075) (lf 1153040261392826382) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 891820483057057824) (lf 1543577607)) (node (lf 3557187603) (lf 1135019264605519939) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132620) (lf 1135006070466002996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 1130537662727225452) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214715401) (lf 3252619) (lf 107763280150566) (lf 2214715401)) (node (lf 31339772813353) (lf 7379517376979811090472) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470319253) (lf 7896161332227578953792) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129722695761) (lf 7305793433487435923464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12684796045) (lf 1080958479508570156) (lf 135255500439656) (lf 12684796045)) (node (lf 141300197728441) (lf 7527091331768779194412) (lf 141300197728441) (lf 141300197728441)) (node (lf 680011) (lf 16845438984) (lf 680011) (lf 680011)) (node (lf 135805122822326) (lf 6789140487533087719438) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31338833174537) (lf 954870335600754742) (lf 8781623065464292442182) (lf 31338833174537)) (node (lf 48933166948361) (lf 8265006131814288850990) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990891) (lf 1130512369261789222) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 8560181044298291658772) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 1071971067906097184) (lf 11208417415)) (node (lf 93091568025198314593337364) (lf 963886874261880899) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412361) (lf 8265006136212335362102) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722662957) (lf 6124994647185017716744) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 945853788350218387) (lf 3408255) (lf 7969930279830390702118) (lf 945853788350218387)) (node (lf 106115288703145) (lf 900812289685913640) (lf 106115288703145) (lf 106115288703145)) (node (lf 65426781003799) (lf 1008916274136858696) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153054011731837136) (lf 9076734907762302648328) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 303139) (lf 918841538044854318) (lf 7674737348549831868472) (lf 303139)) (node (lf 46734412161093) (lf 7822320301741961707564) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389402717) (lf 1130531059214909452) (lf 8389402717) (lf 8389402717)) (node (lf 1693417238545760312) (lf 130851414065166) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 128104447385737) (lf 918841539252813888) (lf 9003056057440805912656) (lf 128104447385737)) (node (lf 119311039013061) (lf 954858784151945262) (lf 119311039013061) (lf 119311039013061)) (node (lf 6778560549) (lf 16846323828) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 134150485868566) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 891802890870751264) (lf 1597575)) (node (lf 59926403964965) (lf 918844288233209928) (lf 1153056760107286632) (lf 59926403964965)) (node (lf 15772262603) (lf 7896026217641687826484) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 1130538759554515012) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624500363) (lf 3539291) (lf 6789149506826970382372) (lf 13624500363)) (node (lf 9002857885867424645268) (lf 1135039058432458864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353737) (lf 7896161326730020814902) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127393965) (lf 9076536749378697986056) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 963877533915988008) (lf 129755526299716) (lf 1237015)) (node (lf 1548349) (lf 9298113868637915480104) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 9298113888429124780108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329169461) (lf 90169349013516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6641602578041397330052) (lf 900827139937992756) (lf 9003083065844430651448) (lf 6641602578041397330052)) (node (lf 98531217821735768226848834) (lf 8855401020266358947884) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1585320401323098192) (lf 1130494776001740822) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 25636552814) (lf 8560181040999756775438) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 15570108448) (lf 9463472261)) (node (lf 1360112928808026126) (lf 954875282128011340) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 114912724082885) (lf 8855337974269622157364) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161833) (lf 1130531064315183192) (lf 7584161833) (lf 7584161833))) (node (node (lf 647183) (lf 3178861) (lf 7969876235535350530084) (lf 647183)) (node (lf 100617327796375) (lf 7822203205952626606120) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929188018558074372242) (lf 9298059838636526469184) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 129751499767816) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14563860617) (lf 918828892922937388) (lf 130855843250256) (lf 14563860617)) (node (lf 2072765) (lf 6715425585324827770924) (lf 2072765) (lf 2072765)) (node (lf 119311441764553) (lf 8265105231896812109908) (lf 119311441764553) (lf 119311441764553)) (node (lf 974903) (lf 828740400520101902) (lf 974903) (lf 974903))) (node (node (lf 100617059360903) (lf 1135006073083625524) (lf 9002983993249698086980) (lf 100617059360903)) (node (lf 57729259987013) (lf 7527091332868290822190) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564909264) (lf 138004279394336) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293443) (lf 8781713106670514438158) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 1098986069003108384) (lf 2617368583)) (node (lf 12282388627) (lf 116561319460942) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 9298113875234985246772) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 140754334629998) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435924489) (lf 3539321) (lf 127554489745446) (lf 5435924489)) (node (lf 3825655849) (lf 8264961092519480180776) (lf 3825655849) (lf 3825655849)) (node (lf 134704470204565) (lf 8265105220901695832128) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 9002893888271801679880) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14765490324) (lf 1135001672419401772) (lf 135255768875116) (lf 14765490324)) (node (lf 140750441922748) (lf 8264961094718503436332) (lf 140750441922748) (lf 140750441922748)) (node (lf 1810635) (lf 1130517864806744072) (lf 1810635) (lf 1810635)) (node (lf 7986913337) (lf 91268994875406) (lf 7986913337) (lf 7986913337))) (node (node (lf 57728185999397) (lf 1008913531129298998) (lf 8781695123058330501190) (lf 57728185999397)) (node (lf 57729796874249) (lf 900815588220796974) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 1130534359494672422) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 1098960780235374614) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3424597) (lf 1044953867785797664) (lf 1122313)) (node (lf 101716973740197) (lf 1080980466318344259) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223439) (lf 900819986267308086) (lf 6510223439) (lf 6510223439)) (node (lf 68726792233005) (lf 738665108095631368) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1243039680132456466) (lf 3539327) (lf 9003083055948826001446) (lf 1243039680132456466)) (node (lf 864792845495992488) (lf 8855337967672552390696) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441748167) (lf 8265096218100487585864) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 9076770936559321677832) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351843) (lf 954858789453594670) (lf 8781541992974418231352) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 9298059827641410191404) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305045) (lf 140754333827084) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 7231952417295469838350) (lf 2072701) (lf 2072701))) (node (node (lf 1044928033423917192) (lf 954868685058244672) (lf 9076870055333542608976) (lf 1044928033423917192)) (node (lf 119310502109321) (lf 1135002771931119662) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 1130512370469748792) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 7674674279463350894614) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 11140382752) (lf 1335443)) (node (lf 11068532857727317475340) (lf 954873077803057219) (lf 1153056760912593012) (lf 11068532857727317475340)) (node (lf 1679437) (lf 7379562419573154644020) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 1130531063107223622) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988683) (lf 3440993) (lf 108862657576996) (lf 11610988683)) (node (lf 65424767508503) (lf 6715389554328785485864) (lf 65424767508503) (lf 65424767508503)) (node (lf 131956429430984) (lf 8265105215404137693238) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298240007368015970476) (lf 7231871349203642138632) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12282159251) (lf 1080956277062393896) (lf 17181474884) (lf 12282159251)) (node (lf 4094074925) (lf 8855446054063609479208) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348821) (lf 8855446073854818779212) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664461493) (lf 17181016076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412526040113556504708) (lf 98961281540148) (lf 7969885260326791331908) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 9298239971626505338924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401054597152) (lf 1130512368188047382) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141303419248833) (lf 8707800029585975410702) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 2097184) (lf 10000375941)) (node (lf 855780147877691534) (lf 963882483530252364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510062301381) (lf 7896125296833490157620) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404873) (lf 1130538760896692312) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597698182) (lf 3342703) (lf 9002902910864219226148) (lf 9597698182)) (node (lf 7010591510958326464662) (lf 7379508369780556333096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610133) (lf 8265060184905422045248) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 17180983304) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14564139157) (lf 94563235029036) (lf 127557845188696) (lf 14564139157)) (node (lf 105565935550638) (lf 810742496161595436) (lf 105565935550638) (lf 105565935550638)) (node (lf 14564384969) (lf 9298167936022699835476) (lf 14564384969) (lf 14564384969)) (node (lf 7986798679) (lf 972855590743441422) (lf 7986798679) (lf 7986798679))) (node (node (lf 8486322024707362447522) (lf 900819991971561526) (lf 1153051260133146692) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 8264961095818015064110) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 138005219033120) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 1153055654555844622) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 972886377069330464) (lf 4765048839)) (node (lf 31339638579237) (lf 123156241842254) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920481182758551566) (lf 8855446060660679245876) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906726059) (lf 76974940848136) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080049508360) (lf 3391869) (lf 7305739406784581795878) (lf 1225023080049508360)) (node (lf 4362543145) (lf 7527136365566029725736) (lf 4362543145) (lf 4362543145)) (node (lf 9002984002601856041108) (lf 9298167925027583557696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 8560181037701221892104) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 157232310435854) (lf 819750800632234030) (lf 135256305746036) (lf 157232310435854)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 2056415) (lf 1130534357481406472) (lf 2056415) (lf 2056415)) (node (lf 7852597337) (lf 1153012773601722382) (lf 7852597337) (lf 7852597337))) (node (node (lf 101716168335525) (lf 1135007172595253302) (lf 9003083073541012045894) (lf 101716168335525)) (node (lf 128106595147973) (lf 8855337970971087274030) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 16845832248) (lf 7852597349) (lf 7852597349)) (node (lf 3277079) (lf 9076536757075279380502) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11342520455) (lf 3408215) (lf 1108004263508508704) (lf 11342520455)) (node (lf 134702322573461) (lf 1135023667417153620) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 8855337975369133785142) (lf 5436448841) (lf 5436448841)) (node (lf 132507057873101) (lf 882780298318970888) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12147925139) (lf 878300894658461736) (lf 114361557975096) (lf 12147925139)) (node (lf 172627352502314) (lf 7896125290236420390952) (lf 172627352502314) (lf 172627352502314)) (node (lf 135804250415303) (lf 9298122893429356281928) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 9076842994153359736840) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 1008913530592428078) (lf 8560226100085774745656) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 8265060173910305767468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832804045) (lf 140754333843470) (lf 14832804045) (lf 14832804045)) (node (lf 1711436585126035516) (lf 8560117990604973473806) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1400875) (lf 963875879145463872) (lf 9003056061838852423768) (lf 1400875)) (node (lf 128107132035209) (lf 9298113871936450363438) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 1130533261190987832) (lf 16443547845) (lf 16443547845)) (node (lf 3457321) (lf 7305793441184017317910) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p37920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f631681c2901f23b443e47bd8f7a219a401c8e110051fd6929889c8f8723b446e47bf914a22123dcc7bb11011ebe2c386f986520562361c84911321fca33dc327257118c642188db111111862c3922e8827162437c42059086236c45940eb892a12442d684650f7e03ac969857908261e7436086c30d5a107c1028cf3016a11849178b6c88c30804339925e840b1ab405c879511d623bc47987c30f721ef446088dd119a203c43386d30da208e4230845f0c6e18c431982fb040a15342a7867b0efa1d7c8a046c397c22f5c05b86ab11be48bc59544138f461b0420f8413195a059c36146f9866e0562209c0b70d561e5447587c311821b4436986330c6218dc47987bd10ce203c47787b9119a1ddc230845f0a9e104c33d8bc502ce4a0233dc35f047608e40b8805f05fa080433d88b70f5e1fd442688a903520e742dd82990e6e139437a86f90e961d7c90452d399e22f7c05c86b30f2a23ac47987c30f7a20cc46e880f10ce117c2a692d3196a08e417d816706914b4e3ce8d050f2230dc192923706a22bdc1718c7f034608ea3c8c71106421df2075c7bf092a12442bc80eb0f3a1e4419483510652055c08382cb06520bac96947918f7e03ac0958790a5bb0ca41a847918f221efc075832925b70bac1a852d98c6e0604852479181d60ca43c852d7a47a1e4a95ac2cb06a11e462bc8491092a1efc075879d08ca48bc0ac844506a20bd432992b50c6e4b5c8a4867319e61e4464052d796da2d343c8c7370f214ad65778af915462afc3558711064219cc95a877aa5ab4b0436846fd8ee61bf42b352d39a0a30dc63f81570e220c8439b824d01e24b463c9826f11d623b440a52cf840e0902966c61d0c9541162de87488cab19543af876120891956823876320ed194e32985bd0ca91e4631b8790a597412c83e876521094b262e485cf0d754b1e2de85bf0d754b1631187488f231aac3c892c38da64b0647588ed11814afe36888c58f7a231295ac8dd24ff1f0c4758794a4ef1e4c93ad23d11b91e463558790a48f0c9c1a844cf85ea0d42095c2f1246903ae24a84910b5a16942bc87a302561dc42328167195a27944f48cb5016e1aac19b815902ae4af404d8439014211142b3878f0dfa133c07584b700461e54083812511d623cc39487c30f7a16f493a412b892a1e8c3df84910b5a16942bc846524ee04ac917833702b22dd404d831b069220e43de87d1256a0382095c77108ca4a8c917833702b2055c95e92bb013610e405084450ace1e3c37e84cf01d612dc011812b015e01a403080e10fa21ef441c834b0596052a095d24716da0c6c93f8349036e04ac41987c311d61e4c3ca872f0d4a4a6e164830f0491491e919831b2536491a95ec0a702b14aee0bd817d062949de93b8cb4a56f4adc1a352b9840e08ba95bd2310f2948ce3559232a56b02dc67852b38832159a958c30504814abe3b883350d2e1e3a956c7550ea641da955c0610112002405f52a9a4720d1a953c7bd0fa20382952c18b065a08aa40bc8e1102d4a8e1b4836b0acd4a8629184a5098d4a7e25284f4a4ab495436a529d816e33ca94dc0b716d94a663398220a52f19cc3bf529584a24a4e103832d06294a4616d8711068a1dec91cd2531069237e191867311871b4446088c30f861ee443088df24714a3e197928d820e055a945c24d054d4a26176814aa50f043c0a652858be6192a941c5ff071d49ee3f6923b91b21fd23dfc495092248ec3df927aa5031aac3ca907b11d61f0c41988c106961d9436947bf8f7e1b0c19e80c524ff31dc93ec73705aa1fa63c9923106951b0e06186c1018a2f5c05a86ad1e891b0636085c70d851efe67880b702c61fa43df88f50f2a1e4c359873717be0cf463f527ba4f632d46788339067631fc0618bdf0d6602dc39b8f451e92188c361527ba4ee0cec06180c517ae49e605a8f34a4ef32b4062c0b7248d030e0618011018948ee1868301092a12442d685a50af2119491d8167195a27944f49225016e05640ab809b08720284053844501fa041c2b38023196a27a418683010f461aac3c787950dfa1ca447588f3096e16f43e187bd024a49d63e788c110ce037c369846100ee18dc1c9814b15ba14641768748a4e723dc1a2883d8f8220f2409c7c1102549c63d788a90b75499646388f2a4c3048c0a5523b8af21e741a6833906760c0491d926106464992930d22f24c20c845bb526f8f2a49b611c926b91e6498e463880ea4770c0491d8bdf19e231fc0ac81570172028408380c324c630da91dd26524761f0c475926717ae49a63568794a4cf1aac3ca5265860233cc640815902ae02dc0508107018630e4931c2d11ec148ee460923b17ae48bc3568b6d0ce61b4291dc6ab016e23743ca830111e648ec3de867310ce117c2a6877d0e2249869178157020e2cea92fc6d124bb08e4460880b91da202a92dc0e70045496625584dca4af1b443bf92559186494e47088dea4a3018405f524f869249360b1924b9066492647687e0a48f1aac922c7952487058c920c8f5247f22943f4523d91da23aa91dc8eb11e61f0c3de88dd10ce48e63bf854d08bd48de1779235864a0d42919c795069248c647588ed106548be055922d86660562915c4750b3948a62e785bf066e16240ab92250f1e489e0838728a44b04240ab5223810e0532910c4170895) (ReplayFast.packedGroup 6 0x23643ed4447853606a2140c3650086111a13cc28104f20c52a08d3e727be4dd2114c2290d354dd60b89374a81f039408e53c38c3e0d9c1f493c2a81b08cc060540b86be0a8c9e593ed27bf4f7c429444788920e3221dc4470876159a9fec5f527f914162828566a813049c0a5540780a64f9aa02c6ff06290ae615c82bb062922ae46d88ab0b75070e0bc81c287bf187c1ef94038bea1942a00c4d7050e1ca29ffc17100a24dd630b9374a7fb0f7c32553fb8566070a9fcc35d00560df29f5c36527d54fde37d87830e454fd62868566a6c7083c18a4843a6c6210a9f9c02b0a314fc60b88617054606a29f7c6fb0e8d4fae02393eaa7db05c430c81a8a62b188498a53eb87ea0e3a9f4c85327be069a9f3c35f0c2a13a41ce53e589ca1d2a9f1c7c500f94f86442884ea7bf22643fd53dd8aba112a9edc5cf0d794f662e786c4a7af4d3c458451986ba17ac25d837c8a2f145c2ad8518a7ab01cc97853d3895614529e8c4bd06f94f3e2ff84d126a54a0e1b29282a79b0a8c9e053cb8c2a13c41ce53c9916a01f43e5c8990f950b1e314806707590b161628309058d4f1e01b9394a78b17cc32853c182e24f029e1c50107594f06306805b03510e9e1b383a6917705c4072829b035204743fc87df91761f7a14bc06d07550a4e14b830305254efe3c993bda48205829ddc5772773162c2d8487d80e621f29dbc1090b0613729dac4ff074d4ece1f885f50c954ec69d78c2d06462ce29d7c31d06320c6c5a453ada75a4ebc80c81d5208d4ebe0ec81db20294eb67428e7d03ae39da396c1770082065a393c5770a8216c2351c72d0b821c9a34fc6a30b7e1a7a9d5c5b307fa16d29d4c575013a4ccc33b8221274f2394403c8c7100d4e96388871519a94e8e3d185b6a743080411c539f8c06067a46fc6ab08f2237a9cec6fb0e494e6e37d85ff0e490abe15782ab06294e4619e82bea2ff45fc06993089f573eac9c853998b7a16fc35e4d0b88f2342a9c8cf7d1efe1d7c7c04faba7221d943b08faaa7233ea43b18fb29a1702e43578fa0830b11e424684851a1500b60b7802d043206129bec6fb25894c6e98d937d1ecd4e3e9c7939127254e5e04680bca72b0234056474f8ee21e923a5c74b0b921d3a9c9d135226e1b2489941c582f218ac0e252e186764b829c8c0d30d9a3daa9c7d13701a63dba9c6c57d0b614e2e356848524ad4e26199822c8b730d942bb8579072116de2dc85530b6d20be47b82ff107e20ba9c3c2a711e2207e46a881ea3f31cdc8fc538586ca17fc1c8858309ae055a9c1c7490e8e0af42895381856a144a9bfc33b0d794df60658f1aa6f7023405f531b81a603647845319a6324c6a9bcc17b0412008a9bbc61b0d754dd614e81a8a6e70cec1a85371802a1762905c61907370d7c1cd518fa4161d843af918ea41746643b2920aa6df189435d536d86be017c1ce536b84a20c529b4c7570eaa46229b3c1790c4e17629b2d23b0f894d8e46d87c6a6c348ec458486da69e21b2426c84d11b21f12475c8eb11da21ca9afcdef26bb1d4c6f8535b8ea638ca9acc3d7077a35529abc207047d4d5626188e310ef235443b535386ca0fdc01e838ea6a317643b987010acd234e30d864c8f771eec469437b86ba0dea1cbc35f072d4d3e46c884ca69b404c81b81cd203d4d2e14e8acea69305bc0c2534781aa036c78d46bf847e1afa9a2c3210ef54d0e30d864aa68336bc6f280db1a9d4cfe1ae85e107920dea049c207012602f299ec7210f154cee208856d085d4cbe997859aa67315fc1c0844ca66f02ec0b153358e3a1c642ec5333864619dc3bf53318b3a4cbe1a484359146229441d44318862153421a52578aea19c492b532d89ea4cae3dc87e48f1b16143c653298ee21e2c3c686fb0bf217621adc1770076180414281eb03390d661ad830106b14c9e023838a8f67006400980be8f631f1c00287b30f611986330841ca64b024421c80ac875f01c41d753238b3a4c863ca931fa47a226a1d7c3670a1e18a41d7531d8a1e4c0a98dd13f22061d748a75319a63244043ad9144a6331d943ac910aa62f17d41c4464f8bee078c327531582f20ac40f381c2a5ff0d9c97f53138c42070a981c2bd26054c462f9864ca61f18a437d930d856a1d32985c259062947c612882c0a3d70c741a4517fa3d645f48bf8759230d47ae8f591e70eba47c28f5c7650eb647aa984d3091f6a3eb43b28f82a6134c247d4875b1ef94c263ae87591efd209645d8824a60f1d6481e47d791b61f5a982c60300920e32424c89910911fbe46d87eea6071bec3a653018c3e4bea97fc50107c60eb297ec4ff0e99222e45d888a8fc3025405f47c38f861f821d4c36707514bee1b383aaa5f318943168240a5ef05e497b52f186ce4bc23e0c7eb0b3a1f0445352f7838618843168408a5cb4b943f052f58d4a0912979c45d24cb1ef43f34867a4ca219a32dc65b0d754bc631683aaa5df18ac0e152ed82f20712975c4910b614ba62be922ca5cf0ccc91252e591da226a086c101021a008a971c5cf0e494b861038244a44b160c91252df8afe136a969c367075d4a063fa859ca4bf0d9c31683aea45f05e431681c4a4130ca41ab48cd86560d5a430c8ed10c11f6645d87d891831bec39148b7916e35243488b9c916f1a3434b8b9a90371f0440d48a98ee21e32442c8db1085)) (q (ReplayFast.packedGroup 6 0x5372a72c5ed030d105e20b8666a9c7094416147f18c3e0a5a07cc7f101f10fd62fa83f50ca1538614d8acea9bf0fec32954dd87ca0a5a91bc339246d536e200849ea7af4f5c1cd54d986f6081431e54d783c20222a6ac03304c6061aa69c05b053606a2a68c877111d533e300819ca99b094419e82c2a997154c28a54c9824203baa63c11f26f153162fb819aa9870cec91b54c18506054aa5fc55b0b6152f625e837ca7eb141c9fa54758c3651d2a5dc5ef26921b0c1be54b98c060672a5bc32706a20c2c11754b5807a0fcc04454b38c06066aa58c03b032d52be3f78186a95b019c1f68088a843019ca1047f18fb21fc2a55c03d07f20222a54c107065e529e2c38156a8bf18340e981a6a87301440e9943aa81b186402f923b281a069a95ec23d25794f2ea2f93ca896b12d438180eea6070174a1c465f8c564c0a109c2250cbe084aa52c59b10562272a51c6cd21515286128828ca93f18ac0e0549d841e1762a4dd09b0eb642b23c2c7850d45526626b8390a92f171c34c4213811e084aa4ac75f2155234e96388d2a927186c2f886d70c9952462c39478a91f109499f548d8be219323c4c57b0f11111e02d8446a91715dc26d54898b06136aa43c41f06ed4f2e01793caa90b1beca2454838bd60df2a40c4d3071d51fe85184ed215951f618082c8a8f718743285299a53242840699012a8f30ca40ab5299a5324282a3bcbb502362f6aa3ac6dd0c954a6694c8f30a8e72fc408d8bb8a8e318749f752cba596426aa37c58702a951b62608ce4a8d74f841ce546989b6158422648718aba16c2422c8711089519e3f58550a16342f485d87652161519626b9282a8c7019c1d444198832026294dc33d2535518618782c89fb73f6c0ae90149e0f3c1c79880cd1e19517e102940aa8b7502c2f08033116622141be54278c160e6aa05c5e10c794fa690593d1a7be4fb29e5c427267d4ea62fd838ca7070cec96e5343a58e4d0a9b4d2c928914cf63cf8358a67715f40aa4f0781a6036478352cba14a074484a52bd8c4e070245fc657117d0eb631683aca533034c7a6524f8c3e0eb2914c62b270523b60b5932e91c3059c92748d98c224fa246ac3232751233e3ba9228918f0c8c94c46558caa4b2a457c36528b522b602f940a914b0d7c9e548a380be509a44cc75326d1225e3b8933c912b11a499d48938b0e4af20c4c16f0311061e0b7818686ef0d741bb437986ba0de21bfc35d06fd06ae0b881aa834b05c40d2439d86be0e720d3c171034d0e661af8398873f0d7c1cf483f879a4f42411c83f10451fae41f87ea8fa720fc3e9482d914a20b243cc8a5114521a6452887890bf22944344831914a217a3e6c8310f99105644c84148f6f22643db48539132214a42ec8c710b91ffe46387fe8fa3231c3e8481991aa2062415c8e110551ed647087b490b7238442d485791da215a40ec8ed103921c646788708f5b23643d645bb915e16ea448c8ad0b75154644b8550911f22442a8488d9126154242bc88d0aa120b644a85509057223c2a8441590ae105217fc82b05fd20a641682fe8f6b20a417f40058f6a00123d6c7ad00091ede3db8004a77714d49dd53ed80be4fb2a03c3c3280d0a5e1b38296a73f05dc9cf402d8bd200b2905c05f241519861b486608f1b1dc43c6532786ca4c9a923c33b248d4c5e1b29316a5ff01c497f464f8c42193a109c17b042507060bc81c0837f05e40df441d86d21072a2ec16b02c1067e0bb819e833b05dc0ce419982ee06620cdc177033506f60bc81bc87170d941c5439186ca0e42333c7750ccd1e2e3b8878a8f131dc43c443ad86ce0eb212dc17d04b512de1b584b6832f05dc0cb478f8ee21e3a1c6c36507190e261b28388a5df01bc97754318c5250c298ac06f262948be039922ea60b0d9498252af8b0a4abaa2dc44307195166187830b0581515e11e86c0a8ab12ac288530f8a1e4c3aa29c27f06294f4601993d0a8a3189497d52f180ce4bc2163c3eb06ce13fc16342818bf60a0294ac33d2529513e03281e527f51ff641887fc888f0744223544d85520c52a25c62327b24b12a24c6230e8d4d869b0863ca5df05e415e92eea7af4f5c31e54478ac2146aa22c29f09e231eaa21c179056618ac0df53fb82f24fea9dac6292769510644e887591c221d29e8c35d0bc24f42a1cc35f2871497e039925ea87f05c411a81a686fb0d741be41a982e206a2223c1710c1a111aa1ec331062950a615a874aa7d305c4a14823527d14fde2fc93f6856305e4158543b804e01f2a1cc4eb073921f60bc82b310f922062a8888111aa2242158c2b110f950de03692d2a86b1beca00c5ff28014fee31593faa86718ac3a348438f061a62285c84300f914162858504a78701c49e1543186ce01c428783ac9177016c45d542f8afe137246dc61f07570d9c03383aa9173236c45c40c78032031a45fc6b50ffa20c445f53eb8bea134c9f5482791da209c17f53fd8c3e4ff2a16c0e5097a00cc07c542b865a0a52a14c61108b20e6aa13c29b27d9509614c94238df61d22a10c3670c3e0fb41d5531382f221f2271c1792625137e26f855509c5504602f9410a83f17cc36e88d2871f0d941c7541d8b060552a0dc5f30c3a1932a0cc5610aba1442a0bc32902a5505619c82bf06060d42a01c3f92805504e01984bd01ca0df408e88410fb7) (q (ReplayFast.packedGroup 6 0x55ce2bd9572ab2717fc1c6557b866655ec09d959182d232cc2be8156aaf70a641658169196615f40ab80f1020e307c17b824d035e55e431781f702fe553c13855798e6e1e4caae87688557193c0b389e513d2319417682e702d22b7460f8cb3066611842be92e9014a027c9738157195e03f409f813b0e2a008c1558653196a18dcac8914d040e55ecabc559195ba2f148a68eb5016a540c7b590a500d6561a155c64f02ce05a465992e9014a027c4f289e9066615f40ab80fd004631941738c1f25ce32bc38a8131027e55cc35182ab178a02d4ac4c0c31ee10aae103833d036e090411f91431bde0c54a89852305565622ac7c58b093616c2ac6c1270a29562e25780eeab13145c65855878396435aabdc6a32a0655eaab9c7992ae5561639a8792ab0723743c85581845617f40ce557f84de2064471877caafb18dc36a555585ea01fc0a5529d820e0a42327d555253a1b1c327832706b20d443d0833902d231f423085890942339c0ab8485020e43fc1688c34aaf71e0c116557583160a3aaaad29d0d8e193c17a865302d22bd423086370942339c2429132aaa70c9caa855338956144a94ec64f253953fe2089568a8231c543b5538f8d6631da94ec32702d23404912846119ee339c2b8929d0f36340c387938f248e0d445ee830b067202d463e95450e6e23bc47888f524a61eec91f956d0ef2059461a8669022e041c11681470316147457a82d70ed54e3e17582f118fa54ec61a529daa460d5c1ac8c7d06760b2c17882f524372f7461a8af5240f093439b81a3054a207c4789544a01f1a8c8079577243e43de39a873718f5403e6408c3919fe33ec39b811b0e2a403a438c58b0a7a16ca227c871089d26fe08782908c9f0c9c91284612a4e15f40ab810501fa027c083957b0f3a1e7c351864f248e0b2c17582f50ca643dc4df8c3919f62be438a8637229926feabb89bf11de23c492987bb2aea0c846078abf0e6e18dc3b449bf8676081c3ca95450d4a270c4df92e10482477e0358022a1ef31fcaad90f697b32f845d28bd9176a465eaad956ca2ff1ab496a50f799f233a461b8d050ae21e42327c327244a55ec2be81570f3a1e7ca93809f01fa118406194ff06a20c3419c864f21ee1a642e785c70cba1d243259532a1ef17042de85bf0be25552327d5272af61e7c23080c3064e53fc1a88339061a0c2c912857d02ae041c04f80fd020a08b4abe818d244a549c2be8157020a03f4083879f0f3a1a8c36080c306a20c3419c957d038e126caa9938f0b62162c3a5917f0c96193c0f7861f0296045c8cb879521ee23d4abb923f253a05928cbc6ad0d562f5a87bd207232e486c8ef941121ed4e3e0bb879f0936168c099813d2546008c9c7864b0c9e187c03a55538d8233e461b8c7f1a0a554c38b82d1232d55f6329819d0b8216f42df95558e921074a99d17f0b4614f425b951ca2ff126c8bf54ffaa4e030cabd879f0d82118424d879d0afa0c9c0ab810701fa041491282eb069a0bd409f86530b62157c2c5957d2a6653fc18a81ff271e30dc67e8c7f2aa60c84aaa54ff861e096ca7f822caa67089418a825b0b8254caabdc57d064e055c1ab8359067604c4abd557d818633ec67f929d0a463da2abdc0c31eea05747f95579893616daabbc70f0e2230c2abac77b0efa19c42b98ce4aae71a3c454557191ce21e42cb556f8e6e557caa2556d8ae61e4296ad2d50f2955563a0824d2aa955ae293859ea487490c3c9556981761acc22f886310d61ef441587eb11e605942778796a01b219c22d4fbb8d661e52063c6b3017640340638fbaaacf494c3c855658f2a219c22f55638ae61c3c3be5561a4ea1df2aafc76b2abb1eec478555ba4ea5512aacc82d11e9555e43b84c2aaab20bc3cb555399e21acc5ef555186760d5aaa7d54710295536078954b8afa51e2aa4c7410f25551e91e95458e6e1e4aaa1c55b09b15506218809b2a4d54f62c5953caa7f0bd41ac553d8a6a16caa9dc73724ee1e42409c81310d554e631483aaaa6f20c4473520986724822804cfa920ee05748045535883a159a9d4c047275154ce2e78698a46b0ce41719234aa632bdc16e8c36aa5f01140cb552d822e1cbc161552b835a08faa94c7bd08b9549e2be86f8aa4b15f40ac43a980e20ea2a91c33905d60d527f1c7d10fcd3a8619e944d049139ce7f18e7300be01747374e739fc63a8402d8e729fc7013c02880531fc5548602883c30c32213603e884d0739547e2fb803b033554760a88566a4b701a492d551b8c32069aa1ec7290e460944a1e551990ae545e43984caaa2b03a412d40c780d2031c09648298472498c414551380da514228cc50b0a31520e2609482aa23180c1f788aea57b01ac95e550f84ba061aa86c5cf0e514f6e2e493daaa1701040cd54f98c0653e2a84c6df276553b602294ecaa0f1bfc12d5505807e0d9426b802301420e42a81c0450c020a2c0ce548180860e2a1eec3dd2901143628692d2aa03180c02483908cc3024433054ff8b820672a7ec02b00f953ee2e785bf0e510ac60ef82b0a9f301241c754f789f613dc2b340f981f2061aa2fc23528bd53d61ed88aea7af1824366845327ad53ce2fa83f1115d51960239464915f010c45754f1886653be42e888ca9db07b42fb94eb85060672a72c26529c953a60389300a9cf17bc1bd54dd8c3e) (ReplayFast.packedGroup 6 0xcac4f292250b12104c0ab878b2c0a026c078813f0cd21a1c39486fb18f230d463e826b15e931e69468c790a5a451a946c73722c52a8e6408b7515462dcc194922516de14b44f28b4d05ae551439b88f10f761dac383870f16ee16243cd878a99030bd46408b75267a05a45b94c8185ea320494692d12ba20ca426789e5271e575e61a8c39181e4894191856f2a8a55dcab0538f820e055c2c381691a062f7467388d584022352968d28d186e0c94a9f810702ae16243d0528d85ea4cf49468c3699033204a9f879f0f3a0c7c12e8329244a133c4f28bd917b631fa640d2d10652133c18f8c8117be08044f295e518fd320626782f52ba2279418f8c812a8a579447788f10402205c40f87bb2bae2f82640cc81176a15bc3c888dd247a4e3c3ca55f581fa57ae25980eea5a30ca418f84cf13ca2f7463e8bdb84025792463c2ab118e0ca45ed816916e6340c2c4841302ae041c96884cf17ba571e10080b50d5a49ba968cc3516e61cb457a86c70ca64b6290bc7152be1133e19d84ce97b70ca4912816916e633dc33983232ac6239440388c517b62f7410095c711aa026c3d78ce697b70ca419d8bdb2afa133c57a4bdb88f233ba463d5fb118d230e05b847911852cae195879d2a45231e1558b2b0d8e2f6c19492250afa549c0ab8c79013603c40838c0f063e231c640879d2c0a19a490b833b176a4ad610086ad016a571c11c880b1001485e3ce960506aa57ac09f95f4918f0c7c33985730e2e1dfc47188e51032201c46395c705fa2ed4137833b25692f6e5ed82ab165619cc90b83232a8a23bc92995630ef61c44194922502ae041c6185217864615a4aad877e97b715f41558b2b25a22f6c15587370f3a5814195878b0bf21b1c912952702ae041c39495eb0b921bec222864b23fa1b3490b52d1865248940ab8cfb01e2041c61c831f049a1cdc168871525a157d622285b697b70aac59596032bea2f6ab02c32b115157d659580b701a64b5433486730afa0ca4af48cf299eb0cac3ce835698670bd496e4bdb97b623bc3ca4bdb97b6162c29e857d0b6616c43ce84650f2a4b544798673118a57d25edd2532b7e2f6c19492250afa055c67a810718660c7caa8879d2ac633fab01c2ab1656080405a926e96e315f42d94b2b865248942be815716de041c59d96052a46580c5a6833b165602d435695bf10e22dc2adfc7412b7d58163ce8b772ada237491e926716d9580ea918355169a0b2c17a8aa32c031c54acf55ff864a0bc41aa528d864a4a32afec2f5270557ee19489e4abf301ac0de52118c6e4842afbd22515e14b6e96d88e2abeb119407586d10cea33aaaf9c7a106b155ceab9876ea20b44143c19108abe30c7c0c082dd04e9230e35588c2abdf041c0a948138472204c22f55ed867604aaaf5c79d0f1622a4a86c5f92a1a1a72af4c79d1151579e2ba877eabcb1cdc126882f0f25578e38084b6abc31c0ca8a55df8ed655743c955bf82361e5c9208164a5eb02bc97a4fe5813615a40ac4811902208e2135c31f049a0b3c0c0826b2b7e088a5d2cba516562dc40d187411fc92e967f081a3174a2f6ca9381810e821cb47ef4811a47e2042aeec33925b954f62bb953cabb7060410e95d985fa09b2aebc24d0e220b4439b826d0ed20a940bf862f034207d2aeac32906a9574e3889344aba31e6c1ac55cf8ad614b42cb41998332573630085fd0f1d572e1788358ab9314b426355c7840208823c0c6770aea1e02ae2c33711514cce2ba9332ab870cdc91255c1863656d441a8344ab7f206440255b59006205cada4433882210caadcc4a50a4613d2adac22105fa09baac7c6ab25a955ce40d88d6a5b721dc2634ffb836e4e427c0c7b711211a0634586810bb1279619c92da8c9f0ba41a842ab8c9e0aac0b3959d25ce32bc230833313d227942be959102ae03c40838c1f2ae632dc38b958f196214f4092814b00c201fc56e86a305ba3fec0ae8f80ab1f563c65555a1894a32ac2b885b708ca32b405b841110ae154444688730fd61ef4263816509d61172ac7c4a50e2e15c429184c72b6a21caab9c3330afa055c078846119564b9c65785712ae656e4ad0958f196256f625295bb8a461cd426388eb0f2556e6199857d02ae03c42308cab25ce32bc2b8851d0a7a56e46588873094a568426355b98a7a32c4adbd23d2b0956d642b8411195956ce19a9572ab6348f493355af84a256b60c5828cab571ef422f558d8e5e5632ad4c5fb071d569e41688e68557059c15555a5868a551eaa38832a51b15f49465239a4721dfaad1d537085955ee05b81648557193c15595a32af65672ad1c32d066a307c3888cb6aaf7193c155957b2b434b9c0ab8caf020e1c5460f557b8aee15ec657870f196d0aae32789e913ca55ec1558c1f065a5674ac8c57d2b214a7e28e853d0a8632c4657811b0e724a7aacfc6372af10aaeabd864f05564b9c657557f81e2045c0a242ab8c9e567432782ab049a55fc65b833513d227942bd9591a5d2055c01f809f01fa008aabfd591059615ccabf559181e20cccac8557b8c9e55ecacec1691965566e126957eaaf7193c155846119564b9c6578571066655ec5e282cb0afa055c05a80f1020e04fc60f824d2b2e32c42c585b12afe32dcab9849aab330684152557f864255faacbc11b0e72059415387e5903e1f92acac53d0b6d)))) (q (q (ReplayFast.packedGroup 6 0x4dc600b9370ac6b0fc4b1a5653888a126aa6ac5ef29a959462f0837aac9f0f6cb265281a5021dfab26c441260951ce0209472ac9717c4b1c5649824e051aa39c5fd044e066a2f6c23508b251ca07cc5ed04d203e2ad8c5ff2b614d2693d9348ac8f00dc044564585061372b21c5470a7a0e9ab20c5dd03a618f2925d24b068d58fe1518b26ac7b13aca90563b879a031ab17c5fb007a0fccb1756398dc61932ad8c3ef2c714b8e971869aa45748acad8889aac3f0114b0f563989a20e22b1bc053073958d62fd962eac670acc3a456318bf60fbcb17c441071958b60e7807cac5710ac1e8837aaa13186ca84540f809e503ab14c6210381225e27f82c28d13160419888968cff19fc34485d8ac4f0dac1b38512ac4b05ec0bc823eac47104c01f929ea443124c3468585095614dc1c095f709b2488499a5621895614dc26d561f8516403ab0ec20d0489586e1b2836908955866343867d0bb1585e38d871f0bb15856aa2931f0b35584e100960d81725832b08c5c90b7a1ca2b07c4130b120cdc0ab803f07224e14343878eac1b1acc937560b835a4e440fd830f0dba0902b04c169016e11dc0b192e50b3d581e2cf80e10fa71f4c453560380f6038aafbc63f0742100aaf7c5ff28ca0e3caf4c0a702b557160b18223a5ca166a10fc22305f6087aae0c5392a6156ee8d58ee70772471aad5c1ad048556760d982c4a6cb4d940d4426d866e1e2a063c0c704da059cace55a18b12571294fc589253d55ee16d95c0a43b041c149521b91c62064af8500f8c02067a7edc5892435091e17681b303e5090e123830b048532d6084941c8dfb0cbcaf742ab8d1a112a136c26d018e0aac0b38b5d271e307c18f86fd196e1c448078cb511ba48f4aa2879318ca1cbc39a8cb10a7a3f6a65ac77b0f0219cc65584951969403e2be8bd919621cd43c988ef11ea494c91f9563195e04242a18147022e55ec65646fda71e15f419b8413253e489407881050dfa2f646588caf094a1cd460f8715195a02dc80787992b761e4c65a854d11e611e435595aaa01f32b4454878b0bf21ca437d900f0d1a32d496486ab2439403e655939508da3e9237ed38f183e0cdc9128caf0e2a15f494f80f10826403c37e858b0b421694ad08cb08dfb104c2be929f020a0cdc80793250dfa1e6424d55db835a0b1237ec7710afa159c94f80fd066e48942d9878b0a7a1bf425b55d7ab4e1dfaadcc0230ba61072607c2db05aa303aaaed11b0ec6444aa98c10909b55166a2c8240a5e304940a54fdb824e145c0a592f105893d3e7ed8f4ea8231e4caae9410a9ff11acac7541185b65042a3fc83d0aa151de39a95b884db09b49c7c57d251d486e083929e84db031c155921b04d94aae39a84a5082215c4aac8792a437059c90d529f866e055a936c09b04d53a5e19b8e970825486e60f857b05960cdc0ab9225020a04fc657871524362f642db8cb10f3232b42918735196a557c933521b8af61c5419b815701e2104c807926d243632d2936c57b0f3216ccad0858b1961486e19b8413201e32ac232857b0e2a055c078809b16ba0c7c3b882cb272a02b433a808f25aa45fcada86a5178a23bc75087930e6e3192807c0eb1d2f11143c64ba581761acc11c426d85962e941768167018e0aac5ae8c1f196e2b747ae8cb50e220c8c2be826d0f0232ac24a8bd919621cd474b9563195d3a5e2be80c7183e0aac5ae8add030204242a181550b621cb42ad8cad2142137426d80b701b64e6c7aa92ab1d2d09b60c087110646238c4728819100e57c413680f105fa055404d821a9ebb1c4419186730ef6238c4728819100e576a67cd2310f252e9606382ab02ce2e945ae8c1f18ca093465a8cb70ce60c8c2be82cb0e224d1446e88e311ca203c4138819118a4a7c0ff820104de4e8c5e280f108ca055c36883010d4a091405795971962162c640c7a30b652e96165857d174a12545ec8167183e31946588cad18f3093405b9596974b059c5d24bd98b1614f42d84ba596ba307c65b8c6519560c8c388954524ea1e02063c329018d2a8e388871519f5231e39b921e902b15ecaf442ff8d6649b43cb40c78556231c551857d02ae32045ec813f05d60b2c08380f1244a0bfc3cf95510b6616dc2c58465092a031cafb8ab115da2bcc577857129fd031e15588c715463204912857d02ae03c40838bd905960bac17f879f2aa204fc2db81052a4e12540568011037a4e542d9858b0e9604c440a8c0f0556231c5518c81244a15f40ab80f1020e2f6416582eb05fe1e7caa8813f0b6e0414a938495015a00440de93950b66162c3a58131032e403caf486db102a2d3463d8bb518ee060439a947f018d205639b8ba502ba51dc0d18f5c85ff2dd457b8cf9186e31fc18f87152be21cdc126881510320bfc91e881d03fe08043cb82a517be1a940d0833b04812f662be8157020e489499e835906a2279457b9531186e1e7419d8c7f240e2f62551c32918f22a8c64089e5271e0d641ab82cb05e20cec0b4921b18f94e3e4f2938f06760d340b48c7d15ea2f7439b82d70346442c866954f8c5606fa9c7c9e506a204ac16595d7063e05a46818c7d15ea1c44126818125a3553c136528d8ade1e4263cc32b13ca2a8c6408c791a022bdc63f82d70e6e5514912858911e233e40ab87bb0a5a041c3b58715186d31e63cd835905e2) (q (ReplayFast.packedGroup 6 0x3d9aafcc32d2e793dae6a78ddf03b637a2795c1a1037e553c0de95f90c4201bc7b58ad72e063cacb71829f1ee53daeb598f6aad4f399472f80cd1d61531e391828e9ed73994b7181db1ed53d2632085d8838b1cdc9214193ae5e0cb41a88bcf2d7e064c0e281b32de13ca63d29080838b064c0c596bf065a0d445e781c503fa1884a6392ec838b5afc03281c5032607a4917832d06a231bc5e780871966024c05a8f3b1e923d0479b829f07823ca409b8f3e83275afc1968351179e281c5738daf205a5a9c128831503260b0c31581c1298f01ac93c4193a05a5a9c03781c10c4240dc0eb90130326531ab53c1a1037e5a9c31081db206d5afe1968351179e5afc0c581f300fe5bc60499278ad7f0cb41a88a0715ce5afc6d7902d203e31bc0e78251057e39ec031811f2de15cfe05a811b1e5d5cf60ca85f3051d5cee7038e4b03ae371ab9cc61d0e914ef6aa4811b27795cdeb9b81d5039e4042b9bce79039239dab9ac5c10c995c963598d308f2f1accb92926b0f2d5bc619683152de2042c9bc5733840e08fc96780af0d4a4912a4fc065293d1ade03281c284ab1a2c35b86b92cde1dcc12a41c580ca0712b98c6ad2d6e49043ca572f86820b4ab41c32d2d9202ac141822a8d171a2cb4157258d665c92b96c31d2e570d24b94c83324925adab4cc5832d315c9eaa7922f037a01bc28b5725817208eab85d70b194d5c8e18e877cae43551456b42d3820e4a7c169571990660d2ab83c72f0f255b5639b910aab5f5accb7642d3ae0e0cbc08382d3173a5c645ce831b0f4a56bc173971d194d56be18d8349106648f4ac28d45106a200c083832f2daa329c1288127051a05fc10d81ff0402302419e9677062a2c8416f8e0685a75c1cad782f305ce2c84653873719f20b4aad7d7070f4a0cbc083904d05be0b5459095af194d5c7e39786a50f2d5c7616a87372e3733e41a35719813602740ad85871a415a8623c9716830b0614b50846d1a615c5eb4d9715816e4a9ab89c47f2c055c460c7828cae1f11e4070570d8d1a1e32b85cb2103463022b84c5550a255c1e3bb97058f4a40fab81c0b515715c06030806902895bfe31a86d481f74c4c28b40f7824a0e8c28b400381f6000c07b552d8f2654b40b056fd8aaa158422856fb85be0d2ab7cc17d2d9d4bd63ca92f502c55bde2b4928eadeb1dd41058314ad2759ccb4956f380c20222b64c0ab2d915bc61968315051a064c9bc52a7a54e1f9ab77c473072a1172b76c0c31e695bae0a6814700c60222b74c53909564edab73d4a9197d4a4e1299292aa6f4ccca9b9694adcb0444af456e39ec257e486656e1816e33229cbd397000e4e52b6fc3812c415b763918290adb7040c0888022adb315fcb4e56978c925a5ab4ac5750cee5a52b6bc01d017d5b5616a904cada70c3c182949cada3064404381fc95172a2c54785d8ad9f094c0114255865a4a4c95d82550bb15b36b388cd09023204499b56cb8aea19dc04e933311ca21742198cc8ad93161c0ad56c784825b1412256c382ae5b0c0ac549da576527418a53fb80d64feab62c06b03855b0e01f80acad8305640ab803f27295afe0d1901ead7b0e4420652a59e2240cc0668f348127024c9cb92a4ad77035c78856b986ca0d9c20156b7816a058ab5ac5c10b7a1d3213bc32d04ed5ace05a80b717e55ac603480c0ad5f010c1c856ad8b0e41d42228158ad571c042ec56a9888a1272b53ce7b2d46407ab52c49d20655a8e03281bcad4302ac68f569f893a061489e569d8702112ab4dc0b702c509de116827706294a5e5898aa90ae64a5ab4cc11502b55a5e0d6808703f55a5604e843388da10ca418c67710615a4e41e8346aa631514a985691866602ac117568f866602ac95c568d863a4ccc474c8e92d1720f41a456898236058292ac671090a4954af3c6712bcd20c604e8220901320c44045687820e0cbc0ad5685865e055ab41c32d032a5a06103822cacdf1adc35c85d8aa0b17fca825641867659baa83c3b72a0d58b63069640ab730da4adc55ef80a258b2ae4c56b2b914f5e1de93d6a7970f249e555c18bfe57ba123c07f048d55d625595c09ebb0b747ae529d865e4a72a8dc32d2ae950e61ec9438a8bf0144a2f54bb806a52eaa5ec033297910561b08414a9cf00d4a73548380be546a9f9c3cf27e54ed601994828a1b1894286478186461e0232fc5030cbd0f7602383dca5230d9c9da48a580ba22928c7c31d252146368c787530eb61d648c656618652489213fc5fd2cc103a613f80e8a93317fca4c54b3809252ca40ac32b102909b62c4826caa3f07bca8f43ad80e60eb29cfc049273d59fe924923d0f26058439781170a2959f62b684810b395766aec821aacf70564b1180acacf3044c0ad5677835a4e42b3ac31b068557be1c485872bdd59ce924923d02c20a7c3c9559186665642996d32d02c10b4e169834aace30cbc912566fa5620d4a466c79b119959b62cd966ba63e1e4aa95c33d2a55477e1208245011a477ab34c31d2ac5599e348822eaccb161c0ac56638d2e1e32b30c041044e067aa83c02b0bc2182c03e87c70f8a22149a7837d0a4658da074c0e92a0d5266023949891b70fe446d565f806a17bc1be4f579e9a3d5c0e58e64acbb13fc3a5565b8f0659662d687a0acaf2214b285361a6c2069ab2ac089028207d246cc05f11b1) (ReplayFast.packedGroup 6 0x1bf4aff83092a154b46b308d3d0646060438b82cf049a4b42b64c3332d915fbe31b9254afdb074c86e56798b060ccc0529678a4cb499422f5783867a5e0abf5cb1f03022e6abf4c70f18a55f9e0c09012afa319ccbe857e5846a4372bf1c31904dd5f860538154afbf0c6418d8b44afbb104cb11967b272a5872bedc04327294d463149350afb31a8c84957d785ea5742beac7e32fa7080418f87b4afa31c443bd57cf8d225a42b62c6b308bd4f662e493d88d171f8c40b826e84c30cf40d696770d160b0210ec8030f6a098410e424b8fc61f9c3da926304965b1411b5663866a598ab12c01b002a5892be6c33506295f2e2ff87289e9319147a457c98bfa1a62be3c01b002a02f23b5c7390a461daab9ec2fd04965cf411b57c580ee051296fd2df27361372be1c7151a7d5f0637f87248e0b1c14259825aaf2b5f04bca8c28af830b6c1688c6eaf7f096416057bd835a0cf4b9957bb835a0cf496757b9a49248f497a57b78f42554abdac3192f1d5ece06197b18d823dba327c3390c9d09ce3838272af5f020c0fe57ad82ee05e40fa445f882211b422f5725ae4a301cbd5c6ab17e55c963569724af53095c16157a7864e0d5abd2d24910665e3abd1d5b7106507fe39b81feabcb11e422d5599860a5dcaaa4c1f52a9207ea0ffc2d1049a1e4c92195e511e202bc0ff881f2b3208fabd0c6690e0e1e3abcfc1b925355e7619c82e906a55e6e27581608e2723bc3c9470b8e161c4c2dd57998c3e1762bcbc4a509895e5616a8c18af271becb088748af2306b494d5459867a06b41749791247e23d43c987950e5e1a94a2c579185d2058c0b080af022e54ac1879676af1f0b6c1a3578d84ae59daaa4c03b201d097e17e825f04354e1e3a093872a914b8e2fc92e2856f0adc11f578b840e4ae4bc4c22d2f0f0104bc2c5f703395e0e924923d2a5a0c3c97a5781a4ea5612bbfc5f30c9a172439247c38f861e42a5cc49f21411f9602494b8854f046c15387e502c15df62f98724aef708bc1168041299d5de61f38512ae8b1cdcba2577781a239ea466c33b1199024e7ed8092aeeb04b40a25773848a0904035937aaee3004400380acaedf2e6c5ab959f15515db619887210b021e3a45bc8b716ae2aa431b82d72af156be54786ab14c50b4e197976c8127024cad782d319bd56be17895ae8127024cb82576d820e542c37e4093a46a024cb8243258c6e1c3cabc409385e2024a0e2c32526e5024e04994a92b5e0b4c5b38c6f197e1e9482681c5266556be19793732b5d5dae0338088aed35d446645767841a028420c576581365d92928c24104860834928576581e2056abb1c6a5015e090abb0c53709565d7e1c092de91af3324a9b8cbe9047208c46b575d8e6e02dc921575b82f605e41205625817e5892bacc28d2e76066ababc06126f55d562fe869aaea706c412153638eea4d8aba8c6ab08f24b52ba7c4ab0a6e15fc1c084d8ae9b1a943ca574b9d4e090aba4c245047e189c0e157478dc65a9e3a990369d0b3a1473c81cd1ced2116422848e9e135a9c78480c901a23c6ab72c587065e5b92b88c6fb208a1c8a088c32f02225c42918d2312e870c6c1a4415fa492202c0af8237022e5cf60d082be948329045228022aa175ceca85828caa5b492491e952cae770a343008290ae6b02e4359846d0822204ab73c85b10ea10bc2a784c2a74f4e9cb73572f8646558ab81c1f503fa019497656ed8e6e5b8e05a92429fc73f8c06e56e18b0a1a343c756c583420b02a73c42529cd08e63568238a74f0c8c3c093a710615a8e314874889eb1ce42528523023613d2753c62b0e911ec63d8807c9d3b075c86b4e8b9d3a3a2c0eb8ea6ad07158c2ac84daabf311b405c80e0a9831ce4a60517f890a45faaf9c62f03f1561e39b903ca5274a4c85295871d694a4e94981d303b24252a8dc06100ca08fa049cfdb01253fee0918ffa84fb0c3c13e822ca9772f3c05a96eca77f3afc86e81cb215d4a4e74681cd1d353cae1c89501008608aa3d3c5cb0ba21aea345c72f022e4efa13bc79b04ab1a3cad041038c3a5cd43a44093ae5e040c049833b067a31bc39b96e124850716b3988dc83271cd49214093ae0a0bc4af981030672064c917830b06120cb410a81c5038e062ca8d822d051a1a442fc949906b21b8c37381fd00ca024c97685c92d661c8c7a08f3b1e623cf479c84b9077a52ea0e2c1030672064cb518f2a8327040c185832d2be6064c0c5822d032b07d437183588327040c19c832d03262efc56b80b52d6e1f9c3e8810702a640b480f809b039e03720c9c1c52e060b5c816409380c2024a081c10305ce0952081c2772e5e040c5018a070326095412881b9035a4a54ba18ae7032a1a2cafc87a72e750956081972f1406281c0c9929304aa064cb97810318de081c12280af03895306252932ca527040cb978cdd018a332213bd73303250616355908e82075cf413b81790326081c19696e3030a172c313810323be53041154185ae7a064c103968305c60bbc13b81792d8a070cb63801704aa127495281852065040e08192930ab25a12ba2c735193d5d0e94a87730eea1762ba0c3b71db509deb9e8193259e0cb41ab87a1040e1b646d78276ae7b491c0c956f184a20afa0c9d03f0f4a0bc40c956e3865a04440528152ad7f407c79a823520713c267328f0901ae))) (q (ReplayFast.packedGroup 6 0x15fc26c46c3806a5394361837eb0d719d455658698f3a1e2ac33c57d02b549662bb853524b14936926834ab0cb0c742cd966d113a229c929883d30c75c8c3ab8346937f094417389beb0c314b43878575094a573c44d889d10ea494c26187790842215ac2fc32713c96176195879b2e1960fe30f83a6a4e7167c21a978e8d070b6c93944178d06105a417c201105e49a2b4bc5270b354b6eab6871725b54c6ec1f83d1078a443a952d31b254954c62c19530acb70bb4b4b55078dce596a94bc0532a0d1436176929680e301c4286575b805242828efd75b23bd576618f95d8abaf0c74aeb55b5863e56d2a09c35d28254a062b79280ac170cf4b055321a642166ac2dced307923bcac06cf69301a4352c2cc3230ef9615e18082c2b0ab58545a551c581fe4712c29ceb10396434ac28d1111d620ee4890584f8bfe0e42735c0db01a639aac26c0b52b893bbe77780cf1f49612e8718650867f0cfc18a4e959d2a1672c24c62d0bb142662249098b08f4bbc28858458ada15ac57e58438422199ac20cec1076e3b0ac1fd115077244928b5d16b077245cac15d8291da660ac779583d9d6a3ab41db8eaeacd759ac2ce583ba1fe44ec3ab9138b0730c24180828e8033041c0a6400b8032002c056582d82ee60b2c1bc5890f1d60d60e98dc8ad330cbcb4c58339cf640dc0e9901ea3530f448d458318d1e5db2c17c36b0baa172c3a48510b05360a48da83b9239560b60bd822cb0570edc76e5829878a0f448cf58278ada15ac65d58258ada15ac5f258238bfa1a828e2c4b32389608609396f0b03f1224241852d19c960762c48413011a59eac0dc5f30bee0a3ac0cc56f0ad63352434c86910755ff619c833b245d09f6196827cad7715b42b58a3aab970cc4b0b878ea68f5aecae5934701b2397ab7cd0a321aa072c75956db865e5be4148828f02ee5b6abbbc58708955abe3d2874f0b12159a871c17721c533fe2988cfea99317142e986a0a38b094ca644aa195425ff2871c17903e542ce8e291e7078a3b921c4c5fb071142662fd96aea12f019c01d80889d2b4b940b04e8f9e6a5ddc819422384460582745ce95212e3a3c0e681d91d15425e74a81db03a23a2a747ce8f03a6425a74ace95213207240ea8e8aa133438c0e58ec89d2b42cc84c81cf1d29605e304863cad7740ccb5d8e7aa1af605c86690d703b63a6ac0bd8171d6a0744755581783a6073c88158158a4e14b46675719a4925c62c09c1c9202560462b7856d19855b3e19792bb2d9e0c52c07c8790b39603611a9140b01717242de8722a98f05dc0be94c691d30c744749722a98f175c2e294c6b01359a418e92a8b00f16749728162b00b14c42968caeb00715bc2b6856b1a2d600614886fb2dbb5cecb6e57ff96520c8c5e94aa195d60c8c55057fd95c6558c57552f5a47a4924103833d25e95fee08d8164aff311f4b7f5273a4e65612bfbc5d50b861ca287cc1a321f15fd62c093350f155fce12697d2afdf048c0db82c4afd3059c57357e18d465b148b057c38e5a54bc0a942a9862a0aa411f578d8212056abb7d2250e515da618e88e0ae43180439256c5ad8a5f0c63056c58e225fa2abac5832ae93ebe7d78f850ec63efa903d7c7240e1762b55c167140d5a7e052810502a5572e9a38eb09053093441453db9e2239ec0648f34a6e3002400380bea4db4a8cb558566a40f4dc400e80bca3fb096c18a500f83ea07cc043864a916f1c0c12d4325a07e059c192478d81725b12192c8b7064a1e3419a826d2b4217e47ed9225201e31bc39487370df6458a807c78d064a104c04f88b71406281cb11929f01fa008c19a92251fb65684113826d0bf233741238ae72c2218dc32691508f1b0c9445b8cdd16ce0cdc3c69768968b0604573478d8cd219d43c68cbe916f0c941958b452a4622dcb3195532a7e09b4ad096612c464a7c7ed85f90cd20d64a67813b2c2206fc3269293157245fc58048b7a07e0c941959523168a1ddc13695a12cc2588c94f84131fb61c1c2fc900f01d2481c19d84cf26c60d5434e9611059604ec09f88b708921114a11864d081a031c24590a123fa3064acf8ac6a3fb06048fe926b8e6e2b5a903c32504da0caca91929f2b42588c7ed900f0bf259845a2835905ea04ecb088729037e19349ed929322ba1ab455c4b45864a0caca918ca506b20bd41788b1f0e6e2d14aa98c0703461e5c6984b4598be2c7c1959523194a2e6cad0929f082619a4078926c864b0c9481f8b4502ce337a5a2d20724d62d12903d03f064a2d140b39206a5a3161c08297e0a52f047cbc6526b88c25a7a903cb67199219ccba84b45864a40fc0b38cdc864b0c94193955306b20b2c5a28c092a460bd41788ca71642481c6304b4586b20c94aa992d105d6118417a82f1168a0c84ae58baf24d62b1a5a2cb45252e49acb90525d85f64972b90d7ef17d149ae35681a324d5572e5df8c890ce245fa935c0b50f2a49ac11d529795724e2c5804b45977e4e2c6444325a5a20d6416582f505d60bc41928b21194e318431b95792cc25f0a192c3252b962d12192c3232cc24a5c7ae8c19064a314a94bd72124ea4a5aae5c7112edd4e1e08d9386a5a354fc96883272aa6548cbf995cb18bd5fce6038b1f059e3292bf8c12500c2052a167c2cf240d4b46a9f8b1f1a922e6c1949523194a4b4462f82f1020e) (q (ReplayFast.packedGroup 6 0x1dc42ef87530ebe18f46f88de70d8e188c6f98ded0f424f5c2d68de480d3627c458934f00d237b431286231bc637c49e694071b3204e46f34069a8be35e403496311bc901a6458860d00d235a406a8dae80d34d3c301951129ea02346f38de3260650340348d98ac63036c6d753df8f8a4d3c9f2936ca7a30a14b904dab85064e7a63dc77506260c343129513047e1b120f6c35303da37a2607d5112c6208ba1cfc7730e8e1d24272829927a10d4e1a981e103f50d4ec688ddf073e0784183855f061a0c442b181770bee5e649ef86410c3a190c1608dab18f61444b9c8353181e1dcc1838771062214e409996dc98f75ce4b1a8c7b2c6f1cd472e56358e6e3972607cc0f18ca0b4460f4dab82ee17dcbcc8dab29f2378c1e183bf2e72012418983070622390471a93eb09a258d4a798291045e4e7a9efc1770bee5e64c688ddf073e07843ba8773313e17646f193df077258dc6f88311061a0b040e398d331aa192439b89c2b1ab5ce46ee58d3853a1cd49e856378ee61d1c0938748a7a34f449b653df838e1dcc6e6861931a6385c3a3874909ca140c14c81ef27da4f7cb1b58d39b9a18640e393ff0ff6214c02987351c320e74b9c83bf0dd2382ac68c1e11a9d633e3748d64af331dd43b983672f3163363ba85650abe156470b8e0906ce4d42285c50b27f1632e0638db0b1931dcc3b88722b187180c3b987711b1d62fe3b08d60b16b1d6c6b158a58c3e07eac4cc7710ea662a470184d1301558ae3b89659315153f63558bde804b00942ee962aa88b10ac1bd4e738eae1d747238e371b1f13443914bbd8eea4dba4e8c3d129f91d4602883670eea1dcc0bb989f0bb218044e898c90ea213fc3b9855f0ac61d2428a49d193a21dcc7248e0f1c8e1d44015807d09fe1f1c71b888527e527463b989d11c92383c3a883cf09fe38da4e8c77307b20f4470b92fd1c1922b61e283d11c110e7e188830d057e07840e3855f0ac607ec0f589d10c0e1904321861b0c3e146c1cf97391cb90e7e7398313061a090418882bf1bbe378c1cf8dab115a51146cb48ad853a22b463f88bb0d5a369a1cfc313061a09041cf8d971bae0a7c27888bb0d5a32821cfd3750ff6214c1cf8d9891771cd45de439f853a13c41cf8ca111761d743558d8f27d638ea6d5d7391c52362670c83b91ac927460bb8311061a0afc0f081fb0bee07ac3ba8773313e17640fd855f0ac60d9c28d8311061a0afc6d58d89313227446b18e270772385a4e8c9d1053a0a8c6cd58999a9a373c1dc8dcc9b570d9c188830d057e071c1d886491b565ce46ee855f0ac60d9c28d8e5d053a274639a89d0ae730c1c186877128c70d443d14dab9b96366c6fb88ad1c0936262af856306ce146c188830d057e270c51387411c0a376c14d8daa83df07bc6ac8e1d077238320f7c1ef1aa60f0c70441ef876a0f3c6aa41eb8ee65ce20f0c1c703c207acc5283b103de62d4a3195391b120c4418682bf0abe158c289874aac5f37ec1e08df69b130ec401d830706220b1c6c4860329f24f3c2698291033e58bcc5f8df6ac5f0b1c6c484d3279e6264188830d057e0ec41898307077a1d2c27298c32c5e37e433498aeb1871d846ec8d91117636a26c4d89906220c3415f8d89076e36746e68df50ee61dc43b087490e9638542de84e50e4622ec26a8d869b136264188830d057e1dcc3b88df71b9e367c3a584e5117636243b087491c4a16f4c5bc4d50e45518e0f798a503d6518cc5b98cb319a630c3ad8df6b1870edcc6158cd9c4e0edc70b58cba79e6256c4a8e0531931d8472c58958eb66252c5fc7611c49518ec5a98a50762157c2b198bf0a2a518ac63ce33318b1d6c6fc58c39c2e63063ad8df4b17f0c1c2ac98bd827a055ac5dce070eb63972c5ad8a5076262d4c5d83a98a020ea2c49d897312562ee0f598a5076262d4a1881ef312662d4c5283b103d650c4c4b81eeb16b6294c5a81eeb17362e41de83c91c1162e670d83b71c1562de6f183c13127624c6fd58b5826e378c1e08de6b16762cc1db83c11c1962ce70e83cd1c1162c63b28e1cb15f22bc11741ef83de37a2c53c6010e4562960f78de9314a07ac0f081c7314d62b60638dacb15737dc02f8dcab1531d6c3ac8dfab14f48ec6e48ddf088e36643ad8df10eca379c16385031bc661fc3a558a583d607bc3b888411bd2377c3b08def0c021d6c6f887651bce4f3c6f088c10bc212e41be84d50066360ac51c6cd1bc662863128decb13f1dd43b9817706ca180c2ec45e58bca12ec2128376b13b08cc362589b8eb63952c4cc60b0c1a373ac4bc7650eb23812c4ac7531c05624e3ad8e3eac5f37fcb178df8b123387c70783b91ab5623e2f085df1c29539ea7c84912a012116a738425108961a61959868b11b01940f28088a9af019401d94d684f709eca8a439f80ba13c41cf53618c1a4d82c45ce8503b2074c80842b7861e0adac32c56f30c9622629698878ad6166a940c3230ce64a02c03c0b708ee601ac42c2d5068d620e01585e706f95fa60b497e8b1030ff4b2353c98056076c30593c92815521e2a484990972521ac3fc29927d961f625f8ac4b0f7451c89783b5223d61e60e490dcb0ef0a6491d93eca6db18649b658758c2249c28d8c2652361062601a818899f333e48f557ebafd6317ac39c5610aae1362c38c58b2a6561be424837eb0db) (ReplayFast.packedGroup 6 0x64426881ef1aaa38241e58e1b1b3a38a2456c4d105c206441d880691b3e194c45694f31bc64bf66a78e1f877e37926cfc4d105c20644183830d03de11346cf8e1f06ae36762d68d9c9c3f1dc47148da38dd21e8a6cfc06909a21134170819103de367c24a94de9b3f0b84268844d1b1236763b88d9c889b01a42b28559089a51cc2254d9d8dd21e826bdcad31aaa386c1ea8e1c95a72b4c6ab83bb1ab12b4e1df83c31c5522b603485650ab222b4a59844d0dca1142456c313060e599a268cde905c206441d88069060e20943f294f9115a0f141ec8e1d09a214e471289bf0e965b72456c825060e35541e08d5909a214e46b089bf0e961d4c6b14825915a35541db8d528bdb1b9c1ab4447a6b2355c1e28e1a85c30644034803b25fa0b84bc287e50bda387cc59806500c6367c6e780611af60c341888141088e37da2f6c06905c21f9401d97851bc20edc6f442e183220b846f144478596074414d82bf016e2b4a170d2fd04ba0c34031806500d21dc418885ed07820edc9e882cb057e209417083070622368c2238d9c904b0c1c1888dd11b9a111e09e951085c30a6c0e8844715b61fe43ad88250f260b8447b831d02ce5a2a9e8c30706224f440a0813d1bea54469e78290a7a306441d885590ac662ccb1794f906b659122f6d2fd061a01842af806300ca064418983110ac608fc9e88de90c3a186c164851b1bda35e46e485ed1b314f4697e80170eea1dcc0bb85d90bee37a297ec03b076201a404443ad9c3e383c1d98e2c83230ec40c892fd2a2106461d693d107ae0f6403481912966627cb2e875b0ea662649eb8e31009238f2b2ec55f06ce05dc2ac87750aca180c9a88069296638fc0248e3283231dcc706964f0322385ab27c75b0ea637d49eb8e14aa2305dc9e88d530c06157c1b385590eea15949a88d630762078c6ad964f2a22355ab27c3b129f20f4c6ac84d10ea63582a88c0692966180c18983072c9e62ba9e8c3ad07a20ec46a792fd80d2425a2ddc1710dee0a8c2dd88978ffa06aa1d6cde903c705dc2fb979883bf1dcc31492fc83174c4c44b83ac80d301a40c58de280d301a40ef81e302ee0a2c30093d0a867013c4e853d19bd2377c3b08deea79b1dd436386c90d7637b29adc0c71b6d39ce701875f1bf5303e015948e85171dd43b98367309107866fa8e0f0ec238520c5c18b03c239cc6a98c0f00d2078c6ad860b03be35440e387730ee24d6c3b08d611aca5c84391828b2e7212e46a586c728b54f263598bcca6b701a40f181e10316356c0ef8d510c0262fa739c06903c607840c58d5b03be3544c4f862b3169303e03481e303c2062c6ad839303be0c1c18883b1076e4d641e08d531aae356460794f883170e4c03481df03c60784183831126b6062c1d883c3077e6244a7c8e371c5a303e26884d30522303a6bec307061a21362d683510e9d08f63ba86270d8a1aec11e8d7d08aa38b43708e4a831701a40f1935b0eea1dcc0c586070c2a18447248e450e9206b4362418b80d2078c0ef935b1bfa014c0e3818b0c02180c7238e0f0eae00ac426418b80d2078c0ef935b1bfa014c0e38e731c1e00ac0c58e470eae21367248ddb09ca21320c5c02b00d2078c0e387750ee61dc4b908723031612e403e87c7110a620c1bc8e43083e1a82739c06903c6077c6fe87730ee2627c3158e731c914d6e034935b313e18ac9e487610eca1d6c71f98c31cb14f26034935b313e18ac0ef98991c094d6e03481df1bbe4d6c03481df1bc24f341e2805327921b1cb9c8e5aa79b014c0e387730ee218044e887c7110a1c8c25c93f8a6b701a40ef87611bbd376e3b99432873f0e7c6e893d71bb236ac3a98dda9b571dcc0c8439f86ce1dd42b2855f0ab205dc3ac8ddb26a218043af8dd880d301a46e443538ee65a8a0f6c3b7276901a60f080691a9d064631484ff0e8d01a60f68069247622c40c881c7073e0d4a6bac7750ee2455c6ba82272ea90e7e1e280510c1a4f5c6f78753279a0e7c6f8419180d248ec45887f7110a07b43068353038e1dcc3b881911b5654449e8989f0c060d943ba85650abe15640bb935b0bbe389471e93510eb239626d5cdab2a234f5c6f08de727e637baa7ace150ebe38329fcc5e107a24fe26d5c7730ee24f44a7a8dab07b6378aa7ad64f1c4a517e3af8e1c9b57180c18983070ab2158ca7c88af09ba08bc6d5419180d248ec45881ed0c1a0d4c0e383070ab205dc9eb819106ca180cc4f945f26b6303ca88828302b5517e2ef8deea6b74d6c1eb98a30c794d6e3ba85650abe156470d8e3126a24d6a0c8c35327ae01a491d88b10fee22140f681c7311e0644a2f83d707a2382aa2fcde10c1a18f40159651090a37920c8c35327ae01a43fd87cb00a207b40e389d10ee2382470a87531c32385c2d6965d05d21e92034c1ed06a601a41eb83d907a20f146f393d728be06446f0836502ee53d2b6ec7531c4d58d63a98e54a9eb1dd42b2855f0ab2378c6f7935126b9517e6f08de5181f4e7c024c04906260c1c6074069838e0d4c0f68069281b183402881a905321dcc6f093d71bde50343a9875f1be2379c3a4965d279a378aa06c8b50f9627429ebc7730ee24f42034c1ed06a6071c3ba85650ee6157c2ac877102ee0d94301806926a237c43a993d680d301a4c4f860d00a21dcc3b88de3279a4f5e9e88deea79b))))) (q (q (q (ReplayFast.packedGroup 6 0xb84334842515da0ddc29b8541110a2bfc45987351b52392c72487a128921bb26d4c60b0d9e502a170c06905c253ac6d2c5fd1bd50b8603495031ae6365c6d2947305c136966ff87611c8535ce0348e4f28e635ca6cdc5e10bd6391a6cbcad11b2317dc0c880690eea1dcc3b88177084a2bb448785370a82176457f861d0c7e1cd43d08e5c9b1b1dc45788d878e1e2be211ec23d1adf06ac6f24d6b960a1c3c57e4d53805e51126a6c6e31c6908f611e8425084e2b426a5c6e31aed2b460348d6928e637aa170cd6b1ae61d846b7423d9b0606ac2268393032201a45768afd047a53b409d8406847b06ac22680690ee22c143878d83047a01a40d5844d03222bb4a81839305c21f6609e84068d5f394c2298afa85c3380c034890f0eea1dcc186831102ee17dc2ec86210c3a0b046ec8e59053a2b4211ec069035611343b88b050ae6243c0c88aed07261dd43b9855f0ac605dc20185f70bb21874288870f2b7a2bfa0d5c1ab0a3a07bc35781ab0a3a53d40d5851d0ac6156426c86af047a0b841c9819100d24a5c3ec8d4b15e2102409d875f0c16364441f8841269e4c0c09a8da89a9712ec25e8d61027636423eccd4d0d5d197e3af865e847b0b843ec8e0f035614741c9823d081206442ac87710ac607bc26c8e4715461d8c25d8755186237f472482832db91f6611e81ab0a3a0e4c3b9855f0ac61d7c3ac81ef1ac239640e992291bb108f60d5851d03de06ac28e82e10ab2158c26c823d1c1e391c3ec87631bf91f6625d85eb0a3a0e4c0c8855f0ee2158c09d8d8d297a211c3ec81350a263694275942d0e2234ea11ec1ab0322182cc47823d1c2a352c9818da9026a353611e865f0355352e0c8884f110a52f46c8813b0cbf1d94701423d8ebe06ae0d5865f047a352c3b08dfa9a9708f432f81ab1a9606ac6be4d4b8ec2381a11ed65905c2392471b8e0f035606443b9830d0622352c2de87470e9213942818da5057e08f4b2e8d5a847b01740c8802b2cce01f43e2934f073a0e64308823d1c89352eb2c82e11c9206ac71b8e0f0cbe064403487750ee605dc6a58d4d0c56376c2ec96670a7e24226a6cdfd032201a418683111ba635346ad83fd026e369415f966729c1353602f802b039e4f8c91d88a3026636926a5cdfd1c1e1c1c03487750ee60c1c2ac83110ac605dc14884e11b1a067413384c1001e00ec56285d91ab618ac0e78dd28cbf197c357c2e11bd1197e32f85e10bba623c7068e112a0e386232fc6af116622c445a88850f965a2c6f7934f2cb2064403481770c02540c32f8d4b1c2e361c6a683fd1aa6014ca1d4d4da69e48ec3ba87731212176431586231b9a384c90586b32905352e03495030c02182c0c887730ee21c8c25c837d27f20004019839d1a9613941fe8543290d1abeb45860b032201a43b987711bde1804a81865f0c7a1b1c9e88723097238646c9803306fa212c3e686af1aca0ff40638dc08d5f014c4e8465f80d2540c300860b035659640c887730ee21abc7028df51b0a00cc39184b906fa21049a78d4d0cbe376c6cd84e500ba0e726a6c60b0726064418683113156372c1ce81d309ca35443a58137057d1abe0c881db03a21abc6a683fd31591abe30087730ee21abc6b187230a72376a357c1910d5d07b60638dae83574f5c6f796591be2379c17081ab1bd207b444bcdc90ee62156315963283db4f5cc4786c7032221546f081ed027e360a42ac60b110a22cc31e81d31a9e1abe6d783fd018d06ae6f382e103221dd43b9813f2dba182c35787470e92139428182990566365c02f81ab26da1af442a8233112d365e6e68d811b2e4ed402e946a8d5f379c9e8862b1bba188c3158de727ae064417093d1027e5b740d582990e961394b15936c8357379c9eb93d10d5e017c0c881ab284e58aeb15884e8d5f58ac3fb41ab80be379c9eb988f0c164f440c881ab0d5e58bc459962b910a58aa357c6af1cad58beb1783fd115a395ab6ece0f1b1a4ed4420923b269e5c84303862b0c46374c722805f26da482c27296dd0e955c863b987470e921394159936d1ba558beb17863cadbb0a6435981aaacb359649eb82e11bd25a8e3a98deeacb30b84b2c98a91c6d5a2e71e81ef8c0207bab2cd65905c235f4725566783223dacb2ec3fd26b559663ad8ddea9bf1d4c9e894deac8b1dc43d0534b8582073c9a5562f9aca074c6ee562b9cb638640f68d92a9d70114a7554dfa7ae38f29ffc72f2c5662ea9e8c7712cb1134654286ab14b90b8626883fb05c217dc0c894df03de4f447068e3d27fe362ca7687571bf54ffe30a8053276a21049a7873507394f46a6f875505c2537c26883fb0e5e17dc0f7875d280e213c44281911c2a380c9e894ed097a36429e8c02b31060de49ff841f27a1589e3aa8deeaa23360ca818deea9bf13441fd85f703de01a43ba87730abe05dc6f8861d0e921d1c2ec864d2c4e1ba415a8de71bde1d8c88653ff9c9e38e43aa91569b3f073c9ff41ef80d21dcc3b8950303dd22b635986ad19e10b8617083ff09a313443748df289a301a432942e18bee01a4c6782e11ac2194c32683fb0c3a35643aa8d6285c317dc03487730ee2540ca6f81efad061c8a0c8c3b103220b8426888ad260a07bc6cf93591b3a36229e8c7750ee21b9434c5359a6b20efc1dc8e0aa6b3355c1d98d529b3f0b841d888ad260a) (q (ReplayFast.packedGroup 6 0x644034818b27ae0ac4729839f0d8e395c9e8875f1c750e7e3b8839f1bae074cb16875f116638ec44283e31b0e620a1cfd313056658d2158c7750c4a1b1435d82330d8e0ac4c1a8191073e01449b0418b8a02081430483e3114a0f8c317819100d20c341888e0103b61cec97f818b057e369c6eb8acf053e1d4239dc629313518261b38501040a1dd43b981770c12181c2ec86010cbe37ec3b0968a8c1318bc03b8f6b005e17740c88609110a22cc31e93cd0c524c62304c3670eea1dcc0bb8ded1bce18949f985d90c0237ba280c205005e1774317819100d2195c3648609122a2b445818de11a9e377c7b5835d005631ec31e8885116a1f2ca198d990a02379c3af883f2bde243c6f7450187c61404483943115e622ac39d8df0921f01a40bb86012a06243a63dc6090d9217740c88177116618f4b1681db1b960a2c3008e030ebe4f541f18dfa96072b4448a802f0d922c0c458923b0322353c1588dc903a65032581c02f0322353c1588afdac5a3722568c0591bc5245602c8de30cd701a433542b180d2157c2b1862d262601cc15882b325f64b4c1f18514921f0a2c6c0402f80b2378c0f18de906ce1dd43b98177005e18942ec86bb0bfa1b8472848a5a7aa31ea357ce4f0ea636ac8ab402f82ee00bc3578da505151abe0348dc903a6353c335c3e7212d00be017805902ee186e70885fd06ef593cc66402f805e0d9c0c887750aca157c2ac81771bda37ac30485fd28164d443638df127fe37cc3ac94de805f064403488b3110a37aca398d69005e594420f88970dce37ca102c0591c36078c716820500b2386c0f18e2d06ce1dd42b2855f0ab205dc300935127ae631a170c7750ee2608a102ce310ea61d7c7198dab1c55016602c8d6e83571dd49bb40598eea19ac02c861b0d761b746f940598cd6378402c8425084e06ac034820528e61b646bb42059bc201642128dea835706ac22688971c86081417040599bd206ac2268059112e19ac1c9819100d20c4c18382e1040a026c117837700764b1c0cd43779bd6101c3678ce885c31dd4189830d0d761b04313823e80b337a433586af1bc206ac226819100d21dc42f082051af2115402c8d0f109e2214b28837700661c3ca88420580d24af46b48dc9008208140d5839300d2074c0e88d4f1bbe018417046af8cd6378410286af019a064403487731bd637a46bc85e71aa64af44208dc9269e074c0e8936d1a9e377c272835b28924d7a357c66b0db237ca335cded035611346f084530cd61abc6f588978eea1dc4be4466b835611346f0866b0d8e225c3788de100d251cc452890b884e35a2452cde108a601a40d5844d0bfa37a42f083930322338c203890b00760dec0ce88851149242e0349473005e35a2452c45303220c343b8886f091e163c09587a4912f06ac2268de10cd61bb239ec427146919ae2fb84530eea1dc433586991bd61abe21286cb1a1919ae2fb81910eea1dcc0bb86c70cd610942138deb00d251cc6a5466b9a1a338c51a863f0bb10b860448141080508161028de080b3016422a9426847b593c70b4205835611341af819100d21dd43b9877102ee08f401982e10bce08142fb86af084a2bb4582890f12160dec2ec88410c0e186c30e863f16061b2c3358e550e6249c2357c2050bee0b842f3823d006603c40d5844d032201a40bb86af319212e4b41837d1082212c9a787cd0e7a355c200813728f636844528e328e7b014c03e46af81e21dd43b985590ee2158c2708e311b1a13046b58b17122a19c42ec863f16290816170823d006603c40d5844d032201a42ac87710ac61abc30084e10e7a182c1028e3109822c5c57e867128b50816a4782051b511cf67168e47084a130457e46af85c2179c11e8033035611341af819100d21dd43b9877102ee1abc44b8e2d084a2c14487890b06f62c0c33585d910821b2c303923b1c8a49c49b386231ba6392439e93ec912f1abc17081ab089a01a46b784250d9e2c0a357c2e10bce08f401981ab03221dcc3b886c71bd2182c31e945b116612e42608885291e1aba170c23d035611340c887750ee61dc41708e2f0bfa1a643638d4d1c5a182ca2d84b909821abe3918e3085c30b840f7823d01e20b84b4181ab0726064403486af0c5e100c57884bd098238f2357c23d01e20b84b4181ab089a1aba170c23d035611341708d91112e1abe5688069084e2bf42608e4f0d5e524c7234897835611341708d91047a01a444b842715fa13046f74897847a06ac22682e11b22182c078819100d20c1c3b883111ae64ed4260875310822c5c57e945b269e1c44363846b158a35d49058897052136463b98771314d0b8611e80f1035611340c880690ab2158c270860127ae0b846c885370a6a2bb457a846915dd36460c880691b22365c39a8af30a822c642348b089b2f1cd457f4d919be251c46f44d839c8651c48ab42e189721dd43b8860b28b61b1c36686991ca237fc72687a10eb64eeca429156847b06ac226819100d215642b18d832a0608f425c84d91ade0b84017842715da243c1bc85370a8221044428aff160248ec45987351b22366c6cb860b279611d457d4d9b8eea1dcc3b881770bee176430e863f0d32455a6c8c1911b5236446cbce491bb61d2cc3f8dd285c335bc0348d832a06158c2ac823d09b212e40d5844d03221dcc3b88d971b36) (ReplayFast.packedGroup 6 0xed42d39080937f188c1b383651b62416c82783bb0d5e414a48ad03f0762172c2e1864b0dd240ca487c6e90c95242e1e383b320bd241e1b3836520b60ecc83348a58b96170c325489787a25d023a8c2e73041169e2d38db50d5e41d2311c7510c460d942d285ab1b624a8a3a8c36520a11cee2e585d50e8d1abe2d485a3254519ae23b8a348cbf024c4d844758a4e29c2234c469146a1204534446988d211d452545a78b5a16842d38dc12545188e1b2905a8c37124cb5c460989820dfa303d14509e23fb2156c2ad289917f62de85c70d3917762f1863c89a74bdc19e9628889b0ca4aa8439f9ed23acc067903486ef4c6cc1e435b8e4226fa170c3230ce615bc3bf42c38bf21e0c9ce41e383c641dc83483bd20bd0a1626d959309b907be3ad91d283c7078c83583c120b9078e1e983bb20c107862bb85b083230d641a8832b0f41035e06b8b1f0c6a2bd206bc6370c763402034c03506f901662bd98688093012402c80d71c5600bcc4f80690fca07846fc82851c621d7c3aa819083c31d743b281919c66187471640d780d200bc30194b306260c1c0f0802f01ae078c03487e5050a540cc4f819107e60fc41ed81ef005e0fc40f187651bd107be6c28dfd1aa237dcc4b862b1b9650e40e981ee856303ac2d941e3809206440f182b101d63902158c1e300d2035ca8180491b1600bc3f282851bf6627c3038191260a0fcc1f883db092e356471b8e1d112e009c0ed80531c7201f42ee87cb116a624c31e86230d9238ea0f1c069005e52cc0f1806901ae540c0248d8b005e1f941428dfb313e181c0c8930507e60fc41ed8d591c6e387401381db00a601f43e588b5093a1b1c31e85dd1c721b9c72041e386260c1c2218441045d035e0248069005e180c2ac87710ac6035ca7584dd29f2539ca80849303c61e8472041e380d200bc02480d70c0653ac2ac856309ba539ca7c83f12a02124c6f487710ebe1e8472d40d7809200bc0f183f101ae39cc6fe40d7805e078c1f880490562012406b42b18ec2197c71e40d781ae391a0f1c069005e0c1c30194b306260786b2698ae81af1d8c71b404980b200bc03494b30092379202cc02f00d21f94183831101ae078c02c93cf09a60504148405980b20784145cddf0eca379a02cc1e301ae00bc30180690ab2158c1ad8058847b388c72a84e91c7508166f18df109d2379a0f1c02f0c06035c9a98de7005e180c0f087730ee21c8c3af8dee83c3035c01781e107f237a20f0c0d703c2078c017989f00d21f94a59930529f2081408783070abe0c442b18291279e37a430e86530a221a446c18dff0eba38e2102c02f29f24c1406b80690c06158c1ad94eb028250ba06bc0d71a9d07be3e2987727bd035e03481e31bd651cc06b8d6883c758c46a78069005e52cc3348313060e08bcbab8d7901a636ba0f0c069005e0f8484b4059a9d61372017cad103c637a40bb8ad1040a0a2c3008069262601640f181ef00ee00bc232844d032207842128def047a3dac159935c847b2bb43a9840d1b5637c20f0c17715a20814145860103c60784568820500d24c4c159823c840b37840178059032207bc56881e31bd21b3c607888511662bf202ccdeb040a00bc0349473121605dc56885fd03c601641bb8e0e840b378456881e31bd207bc015807715a2078c01784650586103422681910bc24cfc4208885247622cc10282e1112e0ac4363981685c3081456881ef05c23754306805103520a6439b81df22ad0b8656881770516180435742c3805e1194226819100d22bb4102cad103c607bc0bb8de91bd6074c2fe828b1b9107be02c81ef03c6378a0f7cad1040a37a40f78d4e85630d9c3ba877302ee17f4c5085d883df01640bb861b05620d9c0178465089a1dcc0bb81ef05861d7c3ac8e4f1cb2225c17086290d010b0e1b387750aca157c2ac81771c7238f42fe875326a238fa158c02f08ca11340c88069061a0c441f582c705860ac409b80c72626109c6ca8c751b5a0a8c6df42b1832201a41f580c71b7251cc6b3420586ce00bc232844d03221dd43b985590ac605dc10282b1073e383c72284250c4a17643008e470c1238dc26c84bb1c6e11942af85591b6e16c42ca8d128c130fac9ad439f83220e7c709860907d6632a304c1770ee61dd41b386250bb21804a7a439f80d20c34188839f26261824161c2c7026e0504161460982ee0e7c14586011bde1d7c6f3439f805e10941b38465089a06443ba877302ee37b431285d90c020e7c6ec86090ebe3742304cdd90ab2158c1f5813d1b021384a36439f873e07446f78ddf0ebe14060a08de6873f183431286cf0bba1dd431e88b3110a523c000989d26c10ac610283670eea1dcc0bb8d5b1abe18942ec86011ac21d4c3af8d631b563562102cd4f032200bc232844d0562180436586a50cd211942ac85631bc21bb46f7842519d20fac1028de6856300ec01786cb0d4a19a4232844d00d20c340bb828b0336378437692cf084a2fac3598d0c840b136425d8d14805f00bc568418b9bee0c34188861d0c42389c9a58dce805f078c6f4820500b214040178e091c262ef43708e18805f1404102802f00b20ac41cf8d551bee062cc58439f8eea0e7a158c77505620e7e3358d5f0c4a1aec3708d6485634f5c02c8d551c4a517c0c5c19107fa031c6d9402f95a21404102802f0bba))) (q (ReplayFast.packedGroup 6 0x5c1b2801d0dca1ba424a85b3018e285c50e858b0822289c05f80b72d363cfc79d8f391e861f8c2738429105506260c487711192242c2488ad10af6003c00e8413015a09b494792e72fed260eb3087289193172c11485c306ce0d94325864d010e101242fc1672e610e6e208846d2ad106260c48a9b14d2243c51685d10452170c1b3836510be10141cd84910d661a6452589832a6e254c199857d005e4a3c464816714192326267978a90bf06244878a2d0452172c2e18afc873706244878a2d0ba2172c35d836706ca10148ae8ded15a106262e885cb0d7608a4317890f177a119463c8189146229b452883ff0d56217c464839b137e35ba464cd5f15a1217e8478f030737033c369845f10be23220c4c5d10b8631e434c8bbd0b961aec114862f121e352c50e8a3507fe19c40c48ad122b10626338836706ca01246ae8e4d1c4238446e280530d520e6c2f79255109e0c8419187ef0311352e00e890f045217442e586bb177a31e42e18699005e15f400b80c7017e0ffc3558d610b4a352c6ad92a29ac33c0c0678fbc9ab7012418986ab1c9a08b46b14c79977a172c11485c30922192a5decc79177a29b435585d10b961aec2e1869914a211ac8f98a6d08d6356a5dec5d10b961aec2e1802f0afa16c42c5873b181e31e434c8d61177a28d4338816722fe27d49708974977b0d9c3558d6b0ce2359c5de4d6186ce35848ab8d650d5635ae8f991db08aa3eda6b2c73514b931e62e885c30c46118434d4bbd88f23e8257ec0870c99242e452822891ff162c288422995fa08a45de890b0ee208a400b801d15a231e405f88fe921735ac114cafd045217442e1836706ca100c248890b0d3235d46b289ef142619c44fa85d10b961aec35592191c9a2b426b2c49108ca35cc5368d652b1d35d65068a9b1ae7059c017490b86ca0d9c2018afd04521dc46b98a0d14d2059c4854d7384520d941b384031aea1aac6b94d7593ea059c3b88ad1207d35ce1b2836708061dc42328ad10f2a56844798669257d35be568908e977b243c5168a1d0d5617442e586bb018e2ef4483906e95fb2bf43cc8d6b06ce0d9424b84029ad7243c51d4afd921e16dc24a8497142e2bf46b5809d25d224d26b5c5b7092e3c5463cc90f018d2bf62db8497121e15f42d9855f018e2bf2114c22918f20d626b3c0b7146935962328a9b1ab629426b1cd61149619dc4a94d618ce219cc49c4d5b8ce229b46acc4111aaf1aac05b956498f31e741148c791a960d441868ad09a970c1c5684c79921e0d9c1b28403147508a6487836706ca08a420185b70f3a28ee51880c7005d23fe4878aed143908a61b383651aae102424b84910451181e126938684530b2c17a82f105d604d409d8d4b2fee01646ac874b0452240c489891718f223fa114d7f706ce28ec11485230c0e448a114c5d10b861a644d582290e2a45526acc36706d629e62c58512947717442e18699147629e453f86370ce245226abc90f0b96170c00b800f05ea0bc41758909033a070c063934c9aa3449c84f82191e31353635d82429a030cec9ab490f9a02355c1dd8d51121e0d94888490f9a02355c1e08d5106ca44541d8890f1a99355e1b28d5106ce443a6a8cd4d1a020ed41e683c707620d9c89091251bc61ba46a84d4d86ce0d94c3d4d4b86ca0daca454d0186ca353468091471a960ec4487c5cb0b86243a6a5cd4d06ca352a215c2190855354e30994d29aa32b4424f4d4d86ce448a6a5d13f076e444a680d1310766444a215c42b127131eea2084c4960760a41e183d9079e4682542c3b507823b52522ca7f0e2a26ea51fc5d10b96170c2ea8a8b148a19c454a4269898209a44d34229947e2a143388a88830b0f3476f402f8afa00bc0c28b030a8e00bc0c28777160631ec2e885cb0b621aec2c5873b1a0208a481e4d0186ce40c2114c36706ca10142e885c31a0229a452e84e909e241ec7ea86cb025e41e40aa822902ad340622a8453181e3d1263dc5d10b960d9c2d3906920ba16c435d858b20de1cec83984e909a1303e00b96d69607078c2e885cb145a2ef458186bb143a1aac8374bbd945a17442e583670d76287435590629607078c4834185805e06142db907506ce419c0f18547120f287422a8453248906160178daf0309188e2bc961a830b1abc1b38365030a188c20186dd2071188e35781e306ce0da41b5857d0ace162c3ca8a270e7623d439a923f20fe5e6c832418586ce40c41b4836506d6061431184530afa159c2c5873b14ba1cd482c418583c640cc1b4836508a628740c28669084a5ddc51a418586ce0da41b2836b0afa159c2d1858b08061cec52e86e30e6a455a017c1e306ca241c0c28495142e2874a9b893506664ba457e8313005e3704373822c95fb078c50e801715a24dec576c0b71e95061648381e30ba2172c5168aed15a2287435d818495db241c0f18a2d143a26fe2e885cb137d241e2e885cb0922125c4838a4b146a242c4dfc6bb0d5636ea483c777092217442e184970d32241c1b286770ce2254c534833312160c4c017822c9217125c2e885cb0d760d9c00b801d15a2419c8478459017e3d2a483d08b1b722b420f1c9bf03c60d9c6d983b7076624546db41e3920e26fc1b4836b15a2078c2d185a90acd078e1b3890b122a078a568c36906d616942d58566920f26fc1b39067120e) (q (ReplayFast.packedGroup 6 0x36c620f83651bc20d9c6f48de30bce012414a80170c16370c6f680350d9253640e381d93102353a57ecafd0ab21be26b8ca17126a19dc5184d6d860e0c34374835695fb003c00e80ac94270d9c6f14825904a5954c4683508bdb17b434d473d9bca16a401084770ee215641b283690e7a112c334851d0b52008453689410ade0c8c3bf88e710f205a42cd473d852a0d9c3b885a9004217442e1800f06ca007435080ad085638847268e111c5e35c4229873c8857003c00e80ad00921dc41b2862308ee4284705842b1ad9188e5368a350cee2502234c5d10ee2170c350855908d22a6c71745a98ba2170c0178a130f3e1e742d485a30b5a2bf434d8623153637ac9514afd864e00bc50985a30b521e743cf85d10b862bf4230869895fb4a8c1898afc942715f45094dad877a0f5c7674da985d64cf253fc29506ce417479d845720c5064e05b819292eb1ab43558974942700bc1948157122b04fc1ac47a788b202d44ba4691b0a6428214ac5d10b961e9c3488021052a1e7c48a49bb8f2a242e93a93328b431e64b8696c2852b1a44010802f0a3a14f42a1938f2fee242c6d4826d052a284c53f8a890b4226ea14ac29512171a44010938f005e151c2a1853d0a3a27a45108997144e168639a9410852b1a44010802f0a864e3cbfb857d1b520a542d0826984d2242a6d4c691004215f401787a706ce0d9436e86af060e62f441242958d2200840178543271e5fdc1b38365052a47048fd83b323c9358e86681cd220526ae05d9265266d1a463488d6302d240ca4a4c2eb248d245e48b89ab03022522348c6910cd7120c3354da782d25ada6d2c4830912285a6d0c3090255366ec5b828c9b2f46cc8e483b91de136561b3836508f644cc88883b72241358e34887a70dc21b6c6b184650d4a05a49914d8d8aa6146a6b1d5a112fd35761b2836b0212357248ac44d0d891a4634887a706d20d9448a97770db244f248ac7a70d22124c0b487a70dc21b6cad086a5122a15bc9914915922a28c2348c36906ca1194bbb87a70d2219a42328189123a5d3447792530ade1dfc19184771281291614a8a449537358c54d89590cea29426c2c46109392bf6024822c904b2094c484ad180920c4c183822c951f0d9c1b28a8e952b4a9c0b14a8f880a172c2e1836706ca2bf4201446986d20d94232844b08d1240e4c68903030224b2464c48d119129d62b7831d266124561b2891520b529062468489145928ee1b38365147656ec1db8a3f878a3b4251dc36706ca467444b91c6940f10d41a349d7aace22724d8c68d2b4125fe2b7856d14a125369728598923b11dc53642258b0e4a8a0c8d5a1066e1234b5640218322281c0108325044a095612a8412844b005c2e58191140e0ca401095232aa24bb44eb966114ea2a541ac8d9305ea1c3c51d891c80430644503966114ea00843cd8a950e1e364c19485cb0baa279456889d680430644503966114ea17442e18021002e003c00e8a8f129a29042428225152a364c34c8a3f1b1908960c88a072cc229d419485cb0042175400e87710b12104c7ed967b13625fdc38a878f13ca08944eb874904b61cdc1688315069a46624a6ca8f0322281cb3083290b96170c00787af295211842c3809b13625fdc4a6819f063e365454a878f0cd24ad44bf84cf1b0936565478191140e11844a6966114ea52a44d887152fee17442e187770ce61a6c8aa4d938b8617546c8c7252ce21c8a6c6c70f093a47d26c2c91d0c9a4b62531c73722ad06461a096ab0321197e38a92a08323197c0c88d851b1a1e6c50383192f1e20cc924969b14c536366c28191003a362e2c483372b425c346c441898b0a06226c4c68f2cf5361e19b8589003a59ea6c2cd850cbd356e6ad916b1d911cee1b483650d221cea6c2c25d0b862a542ea8d818e4a35de388903a9023080405d8810941b16345064191832235dc50341918cbe0c946c0894d04ba003c2e1819f04ba172c2ea9013030224746c281910e92561c4eb4d85951e17442e5897f0d7a1ab481c4d8386de41426c0ca8f14c61e9cad7847908c212748374d7786822ef26bac5811ae71e6c6b7c68f2c0935ae347968083230cec2e1800f05d206b41a89247060a067c12081f50dba06426b3c7a106ad359619b872484ab003c00e985d0f3609540564d61a53e1c926afc33702b535762c184e09ab761041e283d122c9352e38a903a98f30c64bd1978e977b1ea41924ad18e9229c639b915e9477554487c897e941b1dc42c492a2852b1c3c14a49bf84a20b8c19c82be922b0d9c8338915076e421a134c269254510a62a380c6852b1c444d3426986220c1c0248429052a26fc0248dc706ca38641b58d9309c209a24dfc0491b8e0d9c7148365027a04fc6c48e071b820994063853f137d0a5614a813f051d27be2e585d514e21d1cb1b49bf8b9617543a39637135510a61b28e1906d6136472084bb1c8200bc53a836706d610a423a490b86d20dac72d8566919311dc534473b8b0e02ac22844e789061672214c513024e60ba155c6c7093908a698f859683130da41b282aa805f15f411481890852125c2db86dd0f3216c42c5873b005e1b8c311879f002e007405f816713ea27bc500846d016e1cd47d2402f805e29b4544873520e6423422b92428853062448784290b6e1e6451d44298afa0624114890f06ce) (ReplayFast.packedGroup 6 0x11bc1b3836506d61cbc28b8511025e154c26d84590dd6295c44d98888337003c017802108de20941b38465092610ac2ce889b247a066c29f86ea833700bc01088252b0a601c52e400f805e0084412819b0ade15b40079249247e226c47a87930f2a0894547825508ca55ac268400f805e00840cd846f28ba10ac2b7800f0f5220941b38225151e11940f18833107648f437588790f261e542cf84ed09a108960cd842b005e00842b5800f0f52151429f89ef0b1a0892215c02f00420d941b595312d75078e41281630b4e598c0f1846884ab003c01787a908de008441283670e5e145c08b812728ba1bac91f883311ea1e5421585ed2e861aac39e966314d9066e017802108de20942ea84650b3a226c924923d0b961bbc017802106ca0dac12a95310335095601788250b96003c12a45cb805e008441285ca8bab00bc0108825151e172e28e853f0b364c8444d923d2b0a13422d3c8252d3629b214ac16f0bde00d47c041e388de2094ba1402f8b961754017853d0e8e1abc412829506ce078c2d38a270e6a490c50e890708ae4782412c16708dd1abe2a3802e88df11bc00785c313f62294010800f0a5a20922e1d6710b8511be357802f08dd1abe46486af08dd170e2e185d5244a35946ae46af801e28042e585d5271e150c3a389932fee27ec39a87151cb21abc90f48c98a7a11ba452c00f005e151c0f189e8904b58244fa4459852a11623ecc70f0ae656f23d3c09b043d1dfe2c087aa8dd7492491e86ea8e7b254c93389408e770c7447646ef86ce1bae3c9872f0a2e045ca2e45a98d56484212ac7a92101003e2d4802102d20a54007801d002e02fc97085a900420954464836708c2127479e906f0f4e4172243c339090d1a867ba97e522b9188e19d92ce84ab16a4010816904a9174686d823522b50956b3085cb0ba21a842ea85c3240e005c37592ed04aa188c2d48021052a5afc4b089790a5a5852375d85f001d1a860078327052a172c00b833b259e1a844f281c28d43003c19384ce8c47003c2d480210e7625fa114c2292a8917b652586ab1469121e17194e288eb1c3cc2c4469816e2502134d2cb1ac6072474e419b8a5a11d2007c00f0b8609a40cd85a9004259842348d93090e29140b4903a890f0bc490e4269abfa09a42d485cb0b86003c00e8487015a1bf40cf85ed0939121eafe82690b96170c00794a9033e121c2f6c2f52bf60d643749702890f11a4afe85a900421e840b485cb0ba217542e19207052a0d9c84790670f4e3d2a234d661065209a4007801d082616247ed80ad088a5fdc3c7442baa8a27721b4c141026a145a134c469085609a42d48369044a2a3c29f858c86d311a430d85a9004210acc2e85c3001e0da41b2836b0b0e0ca4bbb9531251e055c0cf95fb090e42842f689028c370d9c1b28649010e101a2f6c5cb0baa1d242e1872b148a47e2243c47714ae29142e185d50e560d9c1b2852d02d2424c83e86e30fb111be0b4802088b311bc53f906f08b23cf2237c29514fe114c22a8f4488d310ac234846f126a121c19485870b5200845208a2d052a170c007928f20de067c4cb90a1030224242678974890f031c237c469090e22942378a3a890f243c215813d292111be2d4802108de121c5344469885611a41b483652eee0ca42c3890f0b5200840ab813d09120d9c1b28a3b0dc6365a234c5a9004210acc2e836906ca24d4518856f06465ddc334877f11ba48f4aa295fb138510ae2d480210bda369421591350ba2170c234869c8857188c33482952726188c2f682950cd210ac350861b0b5200846ca8a4a8d431e6c375442b8c4610ac54d46238cd217b42d48021052a172c2e186230dde1e6c4bf86511ae2243c28e86a112b2165c44d889d247a494caa28791125a48dc49446a18b5200843118669052a1bbc3cd85ed1ae2243c28e85c30b9619444bf86a114a2165c44d889d247a494caa28791138a48dc4ce46a18b8617b42e586230cd20a5437786510cee1e6c2d480211ae2243c28e897f0b2e226c91e954513c219ae17495dc8c4717b4452461b926a285c33a8a2c8bdb17442e185ed0c361a7431191350d4219ac89946a1852a44da335c00f003a02b43648a4b12a6027478d46238c362a3c007801d015a10042e885c30c361a742f68d8715363c9c77480d520d9186e30d800f003a02b49a3461b801e007405685a9065200842f6836708561924200951f21422794b6186fd0aa660bc8988527122d17b62d4866b004111a612a86a088570a542e885c30de21bb43cd86a084d317442e1877104d21a846f585a9004217b421582698b5200842f6846904d2243c18683070ab20d941b4844b0c36287423b8de48c37186c371835688d315643b885d10b861a6cb0d84688bdb17b42d48307061a1dc46b345ed981e0c4c1868295048a17b42328269121e1dc439e86e71bd6209430d8623124a25bcb098988924b24e4492841114271acc05cc0b92ac925be33b961312dd209649a8a1d2c2625a239ec367052a09a4487873d143a35fc71484591cad1cf614a85ed04d21dc42e885c30c361a845098d7f1cae394422c86228bdb1dc46b685a90f4237ca134c55f0ab2172c39e85ed07f636746b6928504d117b639e8307061a1dc42e885c30bda2bf439e8049060e0c342ac8367002e003c1b4836508a237ac6d883b11049)))) (q (q (ReplayFast.packedGroup 6 0x197632e80910839003e007925a8ddf003cb6d46bf801e572a357c00f2d9d1a0600797f48cff003ca4e461b801e5b4a2ecc00f23bd175600795908b97003c34045c3801e59ba086c00f0219169e0079618888f003c910442b801e19fa212c00f2c2d0eb600793788753003c9b3428b801e4cd2102c00f265107b600785d88047003c01141df86be61d20d5c7a10649062e6f981ab03160a2c10281ed1afa0eb41d483ad061a0c4415f81df085610942238e330792385a223c44707926312223c425318110ae1d6830d06220afc0ef9894875b0c4418384470c5e0eb49e78773061a0d4409b874f057e62543a4874b0b7a4eec9a942059be606ac0c5828b27aa0c1c186820508562134223442b840a062c31781ab009207f47b5877115f237cc1458307061a0d443a78add0a8614f45788af32f0259a2102cdf303560a2c0c58049060e0c341888d7d040a0d443a7813d051a150c063842a840b4f5410245018ae64b6a145c1ab0516062a276d5390a251166351939b09b50b8e1718459167a19c45a344598cee19cc62142e3988a2d2433a8c62831737a40d58df30eea1dcc3b882e308b25df40c58d9d2e72169c0248ddf1b8613b46a78de503aa14022d3c00f21c63d22280cabf07960efc6f083df1bc5062e3b88df303560c1c186818b0a021914a3145018ac61dc43b984592efa15640c585f509b2194c3748de71bde37942768de11a9e12ec1ea8c308317003c02487750ee6062a22cc00f00921dd43b9830706220a3cc0d845903171404bcc85d90c42062c0f98652831718743748d7b0c82172c0c58d548a031734c2542e39be606ac6f483070ab262f4186830706a20b8a276c0491bbe370c1328dee85c7157c2ac87710f461d3c37485b0847b01246e18d69043237aa0d5c1ab047a37cc1718d4f1b5e13b46f383d9018d13b61838559027e055a1a9c16915ad0b8e0f684ed0a021dc41e083cd0eb21d7c6f18de11be237bc1a982e3273513b63a785ad1bce0f043ac8de32a7237c211ec23d03d906ae0d58de8847b06ac6f481ab047a37941e98de6847b379411e83c91b5637846f896a3084b1dcc3b885ff1b1d0eb6c5c83ac847b37a4102cde5077a378a0f5c0b7165906ae0078df3035618840f3964b0ca61ba42ac85650ee61dd40bc85d90bea112c36e93d51bca37b46f185a71bd63784229842519c506ae6f9877506260c340d5861f040a07ac3748d9d2766194c0f88de71bc236bc6a783cf018d081630f95130dba1afa0f5c61f0aca15642b1820503d60f7cb2593c509b2112c6f38de51bd637846f78425078e12ec67241eb840a01243ba8313060e157c2ac87710b8607c40e380491bce37246f28dc31bda353c6f5861300a20f5432b85e901a235e4036924f03d650c46f8823d0e6e05c40d489c10fee1cc4455423d8ee61dc4172977d2c4d07ae0248dc3005201442af85630a2a07ac14c936500f9081610281f1268108166d593c30c3e0f7cb2593c50ca2176c2ac856508960c4418682c900921dc46e48de51bd6370c6f68df11bc236646f781710c26195c212803506ba0a8c37b8c8d11221c3cc3741ab9be6378c1028d9d0356194c36e814104790fd60248dc2847b08f40248dc91b86072c6a7423d86260c341208d4f1c3e2ac411e8aee8357003c6ce8de30eea0c4c3b9830d03e206ac36e86410c8a09042ec8d4f1c3e28644b3823d8d6637b20d5c1f11b3a378c0d592fd06260c3412085d51bd908166f9877509da37cc1fa8de30b9607c42af83131bda0c3412085630a2208f410285ed8bda1acc3558c028bdb2fc43568d2c8bab22b4a7e8bd6847b003c2b1855f0a221dd43b986e90c82191456985d9144628644b386b30479172e32986dd0dd2158c2af85111bce08146f28ded0776114c67645c38be21b8c3d0869b0d3208ac22285b089db1b749bb43f58abe158c0f584ed056a144c6f1800f1b3a13b40f5861d0eea1dcc0f683f503e20ba49ac874f0bea14d42ec800d071d0fd66ce83f50b4f37841d98de489db1dcc268c61d0e8d11be39b8ace88b301243b983070ee20c442f98d9b2ef910ae3b886a31b7a0dae551957718710d9e180815686cb11dc2ce4255895614d426c4189891a4cc2017c181043d008684c97cb0f1d005e08395ac801f00bc0108365001e005c0c4851d121e14b4aba8a20831306242e18017005e0084412873704aa045c09382230ad6273a12ac18904aa0dac1b3872f002e363494742558e5e10ac0078737138609544c6442b801e2094215845908d2287412a89a088d33eec920933688b3003c4b4825512b910ae00b8367024e145c29c800f08de00bc01088250856288450e89970ad60c6499095c508ae49ca215c01706ce049c28b853908de00bc010882504aa269cc44889b114e4bd441e974312510956017802108de209418c848924e5089618c927283c70b9ca664017802e078c0c4802f0a4e00820c4c02f00421e4c47a8879001e2094b36859f0ade11946d28a41031224720f1c02f00421e4c47a8879001e2094513819b8a620076244859e802f1cd4017802108de003c5138531104a61945068a88801f003c0cd861b03c6005c52e97a30449005e00e8017017e209422c41e3801e066c30d882506ce005c1b2801d0a7e101405f81e30f2623dc41e8459044b11bc41296fb1225078e0178021104a) (q (ReplayFast.packedGroup 6 0x27064db89890ee217142eb8725060e0d5c22587a11bde25e40c583510aca15642b194c90dce4ce422484e1027e13624ccc4932d39112e4c4830706ae0b644db85c50bae26243b887250aca15642e9879f03161a6c1d88deb133203ac225838112f237ba16cc9b70b8a175c4c487710e4a0b646f749b793120c1c178835092ab1cdc4ef494f82f205dc6f48dc3039a372249bc99912aa253c3388936935b1e54365859c934317342e2864c9333266454b86751499266633b8673148d25e64cc871112f1267685590d903963aea4c9c177215d25c684d8eab03964332486c17b02fa0c9c18a48fd935a1c4454847cf941203144f8444f8af2113a377d88b1d0a409c0e590188d33174c2e2846106661a64c1646af82ce03122d7c0b72e1d086624885ae82bf15c41cd40dd882253c2066c4910b6d02fe0068015003623f435787070dde23f405f8971019a086403b89272c4a05f44ad890d040203740af87ce92e302fc10c80770d5e1c1c47e80cd02ee0cf4c1c890d12b63f8cb5b496f8ee2264a05fc015003602fc47e81790d5e25bc19e817b047d25be0bb97c712de02d405b897092df3cdc1328f308433086447e90e28d5f23f481d896f0d5d25fe006801b294e02b24b7c301244a0c044b785c50bae489a46cd01f1e6a40e446c903092df17142eb817d02ee0a346b046afa07605e447e817d058217142eb86af0ee23642357c5c5001a05ec00a817d00361abc18a83372739243605a895a91fb0bb410c4435886a0d2a1a1c7a3207d0b66493871112a90866066821905b20d0c47c42d991f22434816800d003602b447c95dd125e52a416c8926843303347888219205a003400d896f0b9a17140bd80150bae05f40bb8daf202625d419e867f0d5e053c47e82631f8525d64d188fa92df08644b5c975205924360bc81771e1a3c3c0e48f12843317142eb8219066e0cbc1a1872b9242360447e4343853225ba10cc29912de08642e685c50bae05f447d833d1b5e19fa10cc2eb04310ba647e871112410866165829912de2414b949674819b05dc04d80cd05d202741a1890d08260ca41978921120a23f410c918e86870d0cbe382e9013a1cac04d82ed1e6e032405a8e7d133a25aa1a1c33d2c490ba639580cd11f22684174892f05ca249c18c8343106649244bf49a7816a49324d0d02d0e571cac165817902fa2684160833d1246268ebe3927893431cac16585cd0bae1d1c397817902fa049c9c896e31245086610c901293270cdc95d490d81365994486472b81361bf465a84130e56264c4ccc9b70e2a29ea4c9c09b196a1bf4165809d002a05dc00d89931332267473b80c9017e3cc24ccc9990e2e28da4cec17902fa161ca378159025e265e18082be932709944bcc70f13451cae04d86fd0b8a175c2098cb50e5640ea066c0cd12f1263619c898986524aea4bfd69b127925e614c902d12df05e480f8177202605e49a681c7001a00540e58e7b026a050404494ad29563f4c81a83b1027640c4817805b09d63f0c2f79412819b071c006801502ee05e4b9b80890136006c4b781c7001a00540bb81792e6e022400d81c903ae409c1ff9023019a02fc799497582f205dcc09901e92df40440e8901907fe428405f8f0692d306b48f8496792ce462c3aa919492cf1d5c3ae920492c32a14767495d82360b4439c928a92b3148ca604953a49605824a0c10f24b124e612882e7052124d62b9882a925b10bc2a784c4882f083c20b41bb8376090a292d69b08ee5c5200ec525003924a62b6891d89064cc2487c90f03b332940ec8c7102da0764638891d16b20c6c4878ca5192611dc998856f0ad632a4ae18c9a923b324c4878ca508c2127423b9032921f4e3c60d81d918e20b6c18c8167068e24a4419468386321a0a484c7152b7922b62f988c083b322b4652857d0652055c0789661193607643ce8ca90ae64e3c60d87172b7a32845ec858b0a7a243c484891c915b598464d856b02d2601c64941d986b2598464d81d9125a04ec09f88ad1df124b60ec83592cc2326c1788c1b0e2a0ca494f81570d4615f47828ca5028214b490641d9925a0ca40ec81570afa05a465241d986b2598464d82f118361c5417a8ad9027e22b490686a32b4258442fc81d8915b14b42918ca5115a32820ecd4eb0c9a24d4351921503b2432249ac26d0e521bec49a90c5218e1d64865493583b24542496c3292aa2324c2348bc092534924b4d8c92898f1c542634435886a166a492c31d24720d2248ec4611915044e19b8589022657a248bc6972d1d244ea2084c6921f097464d857d0b662d646499613178216c44848c8b09224b4463f890f18e21e7419484cf19521a8c56c81970e2e14bc0c090c29213107c24d857d12124e3c60d85470b6216cc649841112262d6418f953719521dc419b879d2c46104c9128c71264a326c2b382db0ae2128ca3f834492274e3c60d89d90baa244c5098bc09227004c97480a5040e02dcab286a5121e31c419d85d8921f0c640b397a52d352426232847f0b62151c63f490782ce5cb2481c16723d5232635292e0915b162c5b848a58052072c0289349035121b614f829b21b50a767f8829d1fc102160428081004521361de848f10da509a007c08d007e003a034c5ef097a01a2412ce6b1ddd1d3e2c594548e7b1ba432946f7808642641c885ff0f1d) (ReplayFast.packedGroup 6 0x5b24a818b0712c611a455b45ddae8620cc924969b160d044e2b681130a4e582457d4113822615ac2939609160d0d6e19b96ad2b41044e4bd835b0d1a5db419b81132dc2533c38386c702d2152c29387352b0a582492188f111ea02bc05987b90f7621e427987672ad60ef4a13860b08ca214c45a85dd25310d6eb30835a938f12344e1d56b136756dc44d435b86b6268e08496c886b725ec19b8109043a026c1ad899388ee1234586435b82d2264c1ad8ae92e862aaa1adc1692ad6226c45092490fa25a241ad85af15c10d6eba18349153e0c641ad8a9c932705a441d88792ad52636140821c92f715bc2b58b1712f65984575497b8ade05a458796092d3602dc924924310661d741a54977840e5f3a4b7ca070b351a6600d869892bf1dc4be6495b866660b249ec3190fd124ae17989848fd3270c1a347cf82f2264c86e81cd22a111f623e8d828b431ea4ad0401b866e25bc4ad85a10fd2006c19e89df13d2257c05f401b8b42256c3f48fdb131e006c3f189df2d3627c200dc8170f9e1c1c4ad87e9066e162400d892b127a27acb61982d0b42256c3f48a030ada282424687cf137a05e43c189df2cfa3a54815889b05464b5a49ec95b0fd21f3c38389bd049a4a7c078893c9257256c4de824d253e03c4495893d88c224bc18f82d104dd24ae19b8589003625ea3e7c3370b12006c3c787cf2dc236223e7c7e912b616844ef87ce8fd3256c2d089df0fd224f449542cd859a0934bf1493d866e16842e685d712be02fc3a4958713a524ae2d087e90826026c2e985cd0b8a175c54596a114bd1fa619b858902ee006c4bb87e92d8635ac49547e98826026c2928461017e24f491887e8925725dc19b8589003624ac4bdd6c312bf1a3cc16492b88c202fc93e895f1256584c4e34977866e25dc18d8413013614942d08a65127a123423096a492ef0d2441992492d36299424693310ad648945294963866a35aa4adc01b12b61e6cc2e832b0b1235bcb61495b92de0cec4b18771131a257c4ad85cd0bae1d24ac3496392b625bc19d89a292b716844b7816906765f1c2e985cd0d7a17142eb897b151602d43568f6e921b0cec48647e9aa8a271a2d0c01b0af60cdc3f495b30b41217e38a8a708fd3258c9c787e912ee26cc42f895a92ef258c0b3833713f61fa42e985cd0d7a5f1c91281792d7e352c4bb49cb82ce5caa3f4c96f067a258c9c789cf066e48943f4831913b256944e5498b82ce5c6a3f4c98b0e6e059c3f449d992c64e3c2eb833713f615ec3c78669253e104c04d922500421c540b38319271e273c2eb85cd0e9203c40bc81772096415c848901b20520d1c09d81310bde185c41a8e871fae0a8cada88a492c725bc19b857b0b9a175c50087990f3a28249c7922513f6263c4fb878f0e2a19a44b1833d13ea26f43a482d1049a55e484893870c6a27f40638bd9092227624b1c5d30b9a258cbe386bd13de02d47dc4a0184da0cdc4fdc5c50bae4e3cbb749f582f205f439787370e6a26f44fe8127067a0b224f7ca090d5a258a4f4c9632e6228224f0c3191251277e0b48167140527766d380b5254d276650489f129fe27aa4a7d82d2c96253a4e7c2db05aa262a4e2c17d02ee50aa4b4c2e512d126160be81771309270e4199249247a17424c2c28d021e531a4c1c56f02d60c7416d92a90f2125ae1808747058125660f085772a85250e2b7972290db046c4ac45d182c65d8c3ca42ef8b161452147c56f0b3508f62b788e8843b16246af40bd817a0bc42eb823d067217343a4821d017a0c040bc817d02ee0a3c14682ef21c604bc14ec5d110da0a747f3486d854621b486645d1a21621b47f842ef8b9a17140bc8737221621b47f8813326320d64326879b1285087605e823d06720c040be8177043a2404177828f051a17444a1c5c50bae045439148fb82f205dc85798792219087610e83390bae17343a481c70b8a05e40bb9095215a42bc1a68269213619440e7875d1d1a1004851421d843a072c0e488fb05e2443247dc1c7067217342e2817902ee0d341348eab12d6193432886e908021e7c87f91010b2a274a10ec5d7067217343a481c70b8a05e40bb90dd21b60d3413490cd0ca207543ae8e9b0802435205ec23d067217142eb8177043a02f43bb89430e4a23ec495898b120206048554943847a0ce419d88fb12be24ac05e8777043a17342e281790bae05dc3929161069a403c8b0879f13a6248c493c8dd2492369a47dc0bd0eee087411e833911f5248e2b7985891f717342e285d70e92248a2e8c2f50b9a17140bc81770ba102f647d823d0676005400d80bd043a17142eb80b513063dc2491c72514e123ee11e833b124626144ad83390676257c2e685c502f2175c0bb87490e6e42b40c088fb05ea1746ae8900e88971acc05d95be843b1c1c11e833b06720c042e685c502f205dc225821d124e24ac4918715059e250c47c85810f161e6c1a6900e843b1c1c225823d060260dc22585d7047a0ce42e687490cd21c1c13683390676174c2e6879b069a4dfc2e889d91316257c934831f0402087447745d18e6e55144799263138205e44ad89b30402174411c49c18e6e0b4488549b7863e0934417444bacc225e216cc7110e6e262a11ec5c5001a175c00d89890ee215641838565136e1c9416c844b06ae1e840c58def12f2270411e89990159))) (q (ReplayFast.packedGroup 6 0x1b9496645c5863a61942b783470eba1d8cab087928b8711dc35993228b4f15b4273442b866e6072212c31b26610d9e100973485d30804b4a88090c350b660498c34859320ec43c8833247a15bc4d689f0801f499c23c92c2801b00340074085801a0212145c00d0d7d085e006926c840b003434041ed801a172a0e5c00d0b850436006810c82fb00342d3417b801a10aa0bcc00d084905de00685d4817f0034a8240bd801a0a2a034c00d0409008e00681ec803f0034011401b80b64fc200ad4050f1500360bc801f02ee02fc13481c7001a00542eb801b02f65df403489eb2136433488494ad29560224200821721f60ec488086190976597c420934f26063f9c09784df12f101a603482df003d01a60bc801f02ee02fc13485d700d2006c50780bd06660cbc0e5892e817b02fc00f81c7001a05f405e8a1902f2007c0bb80bf04d201a400d8a0f017a24bc2eb81cb931e5df40c082e9215502f60bc801f02ee02fc13481cb305901a60bc801f02ee02fc1348069017a0c9c34c86e33059072e034801f038e17342e29638817f02fc0bdc97f1fb64b9c4e240bf817e01a400f81c70b9a02f4193894f039502fe03485c50bae02fc39282c9003e071c2e6817b02ee283c4c782d92c960ba48558181271224ba16cc2c9017e283c2e285d70e4a0ba400f817902ee42ac86c81cd2299072e034834d131102fe94f82c900d2007c0e385cd02f205dc09f813b05b24a4c0e589a12c961ba434885950e5601a400f85c502f2175c0bb8725133a23f43cf80be859301a400f81c70b9a17140bc85d702ee0b24949964b06ce1cac392899d021225e2395c5c50bae042439489d28d37225c2b0975e8ba70604aec436782ee05e4164801f00d2071c94989a10dd21a442e685c50ca2175c0e5929f0e4a26744bc85830a8a4edc16c855b0b2a16c447e41cb803e05e40bb9013203e072c73d42c986ce0d04034801f038e0bdc3d1813502760d04034801f038e17340bc80150bae05f43d2857d02aa055c18082c90e8e2f6424b964686cf04ec94f43438d66204216cc01f02f205dcb7c4069803e05e40bb88fb277e04ec0344217803e05e40bb909f21a2072487e41f782ba3fba034cfc9003e05e40bb93bf11f61f3c86e90af038e17342e2865128060ec420083ed223e451c89780690c3221049a79303026a3fca07cc03101f106562b68319266102fe1748a0e803f085c0ca85c50bae02fc0fb801b12561c941a189df05b217340bc85d702fa4894a9e896b003d0d0e10b80bf032a277c10b81f705da171400d85d712561c9400f82d992f245820fbc1f7017e085c1a1817902ee07d437481f3032a17342eb817d003626143d2857d17b21d1c16c82c5058204bc1b342d98b8a175c3928195003e0b621a1c217032a02fc2e285d700360bcc17687a50e4a0d0c00fc57d0b8a005400f8543196a0424b7484dd09be04b42ad81450b62021c4574343832a006c17682f305b317342eb87490b8a1c9416c816713ee217c4de42d982ce263a0fbc217032a006c3d18217017e0d0c0bb817903ee5eb42e285d30d32006c34d81950b9a003400a89df22b224dc16c80c72caa4bec09d93a330f6110c99d43438b9a171432585c50ba61a6400d869b042e065405f9159126e0b664ef8547019902fe10b8195017e006c1a140bf8036085c49585cd0b8a175c392903b017e25e481e96e90e8d02fe16c85c50bae1c9481d903f017e0cccba3982c85d31c444c742d98b9a175c3a4903d12aa171439282d920750a862be8bd8832b02f434c82f5017a0c9cc16817902ee065210bc01b12420ba4395891912f6085c48280bd1b5e24344ba421785d205e40bb831d118e23e4809901f124a0d2410b8833106a1ed4924945d054202fc48048c785d22494334895a8e570ba42e285d7271e1caa174c2e902ce2412174ca1d017a006c2e685c50bae57ec9c786990e921c9417489010f3e231a50ec1691231286608397588473080411c4a17a10e07348154a0d8ade0d92504c0b72ed1281e2469280940715bcab8956c938b17142eb897f020e1c8c4e24a018a62167a4aac5cd0bae1d244aa903c93fb1cd481e49fbaac256124bfc32f020e25fc37e49f58302406a495c32f125527c62b7892493df12ac29a8514930b0cbc4c249eb82f205dc4b847ada626611a29dc53b2771015607280550f5927a612b95ea8d3b173c34e49d989ca503a07cc0e501f1274e19b9836939f0bac3a5450b8056142a28cc02b079e14624ccc63b00f614bc779496f85b625ba44bc57f13311826019860890a70f0c54243c98792225a15bc309056d17961e385e48b43191c2d0474f8a6a1d3a12ac57704a919762f9939c888f0c2c223443d887a1972154c33d055120c618f97d084bf0be412f461b864620c22eec09d2e25168617996d0888f0c4c30d42258912123457b411382d225ec2b681130bba089457f96e92cc21c8456f8ac105b60c641a3883324925a6c57d42258bba05a44bd801b0b421a34c2e976d10a6111c4e78ae115de2b0c24485310449273e2ee897b02d2042410e809b0a49214e2ee897b022605a4084821d0136149458445a18bba044c0b4897b0b422c6c084821d01365a8458445a192f617742c78109043a55d4b3084490b4117760b4897b0ad661142ee8b15018a2c1a2eec33730ba5b8457185dd154e) (q (ReplayFast.packedGroup 6 0x20b43cc877108264a7cad08a3d087a4ea42c58567234e13dc3da48fb8a5e23ea395c72b14b51c5e08680c7021a119c50a87170562147444b853d14491c5e086858b144a31e438b42b18af20ac42d8496b86ba0d7c90191d527fa46ea4b4c58b13dd256e2388a3292ab28bc535847188e224ca395c4730e5525060c585668e57059c395493386be0d843f54867891611e450d44c3a64e5204c33446788ce570c2614467898632d4973809b08ce24cc232816710cd24ce0868a2f27762466543882d8a52225a233c575021a0d741b18361105a2234473885d266610bc4998467127d219e3958a6a8f6b15ec4aa44c389861ed40868a1f10ce29dc4a0841f0a5229bc2c5847f0afa16cc3cc891914f91ed61b083630ae2215c419810d0a5e031cbda8717a71e2652261c8670f6a29dc1ae857106c60d8442b8873098a03c4261857d2d0a4a7c4da871715311ed63da8167021a287c23f872b14a91ed647d857112824e3c3da89b90d46059c4acc71520f925563cc85b28f6b0d741b183610f3209b438387b4928314f428e8867083e225c5418959097223ec543879906ba4e3c94f960f135204fc16d916c911f5344262472b816e1caa433c94110ce21ac4aa8571111e4a7a4acc51d0a8614f444b8a6e92ab0d741b0836310ae2164242842f01362504209886692830d8c1b0894090cf219c535492f90665ed2433d26710ce247a480c82b1201247e1af83610d5657922a0c5410b651cae1af836125e6058a086c10d125e1e643ce83610e5602dc4a78a0b02ce11a4b4d92431302492439787371066276cbda833d136a25a4b7d891e929f1aac23c95648e570434497879d0e56059c4f9472b8e560434497879d0af627cc29d894f14b51cae086892f0f321e743958491146627b43578a48925f1cac1b0892f08ca124424b8a331aae29224a7cc7912b124469c789b490d70d7c1b0846b0fd7499c355900c8e5704342a3872b092e1e642db472b883e04341af8361129e2554488845d10c621ac42d85450fd615c40b181670e56570c4fc491192aa04342a38a670af6256c4f98b2b0f3a24444e485b312e6162c35695bf14b5256e470831912b34e3c4cf4955883e253c086835d06c60d8405b8337244a104c52a809b0ae22516a77842e92230cac595879d00b20cec1aa84cf13921c1c165959f122124be2a385b68e4f0d8c1b08726924b125c29d49039066240a480c8ef2b0915462488900885b02840538067003d0e0618e83468433492491f883311ea0d1c3ae879283c315e410c410d8aa204342a3892f0702125c2db879f085a07844fc442d8a4624044ff41e18a8e10b40f089250ab65614baf88ef13da15d42a2442d81e2157408489f8870315444978547085a2554aa5846101e20e042ae888f128a02dc46f8a768abb0d741b183610ae61c3ca8c438188c224dc2ae84912ce20e04b6c92e312b125562a38551125e10b424893a2885b10b44a7c94f08da11e4524494f94661214533442d86c60d8421689ed146659844958919126a218a216c35d06c60d842ba885710b210b421786710136549c505492f925e151c2db816706ba0d7c83383db20b525062ba86712bad24de2bc92ea925f0d042a8810d0f46125c48685690aea15cc29d8497120620cc91e9585147a05ec537490d86c60d8442b882b11ba23bcb9187550f25231e0848a76911f042452a455194d6223c2c58a870a8e15442db958511e623d43de923f06be0d8405b969b08ba059c23c8a110f3e2a62447c5470aa24e32393d46702c115461b0846506be02dc22e87bd11e6125c9338a98821b151c1ae8897121a2a1c2c585510aee12ac535888f07461c9c70696210ace043404a80b71f151c9e1ed8726911f151c2c5857714d612ac1ae835f1c3a54cc8cf8567024a04841c083852b72025405b8f948aa3225c4868a870b16151c53e88c70aa22844497888f14d524be2a38b70911f0d8c1b0879f153255649334551921a29f444b8a870b16151c463835d06c60d7c1b0816720be414c2a8888f07c21fac43b81612afe1312490c29b21d1243644b890d11f62484537857d0a76119424889189243225c4868921125e24dc2ba817b277628f249bc92106c60d8441688e70f224eec9c789a8925f243449083410a8e4e8a490c491092e24842ba8a091465248618e836306c220b447397230f221c1c49095e7147a25044cd4921950625044da490d86c60d7c1b08921124a1194248966113e624344f6492b86be0d8405b845c924b59849dd89fe924323f4480846509221f3c48cc36306be0d8451c8a55121b15d4482c0b72a522232480c57d0a7523f63e78a6e91f70d741b1870f0ae64d54b3448f9863a618a463c5690ae24bac5274809901212ba256c36306be0d8441584ac8f9f15cc3e7489786c60d7c279c735101213ca408c35d00b21c1caa684c890131ee447895848f9f0d741b183610e1e1ed6aab888e895b21fc256472b86ba20543349540899313242a584cc8d7f02d405b8bf48d37081c1818257045a4ae4020801e8b87170c2a68a128347068c11b454586c20d8c41544af8a9612b639a84f282f70e042a2857f021254c434d9469095e12b40bd80a1010a18fc2064699866e1624bee46818da64b043ca461ba082411c1db90428baf01b492745d58af61e3a2e6c05f076a4f9c9f0965e8b97) (ReplayFast.packedGroup 6 0x149c543442f80864e121c0c52709ed0c5e08a83170a4e0e020bdc49302f50e062438381147a10bc0b689ff2cc252a4537956d135110be2b7836306c2569a1c0c4870b2a15bc1ae83610702251c23188e510ba10bc04d922d0b0613de2968a6e88c7121c2ca8381128e0ccc2b7835d06c2118c217809b245a054c2c18a6f2ada041c4d444638ade118a243c56f06c60d8442b889b141a296a18bc56f06c60d8424392252dd20c5c38395a70ef9121e08a852d090d13ce04681452e0200dc00f448782d215bc1b18361090e27e4a3f85c4890f0d8c1b0872710ae20ac08b88dd11de1e443c99545134a1cbc24389cc895f080493743818cee1c5a08ac115095e0e02270c5830956148226ac9d70b35119e02394652b52274a1c0c11502d204542338897022a0e0426a859902291356b308109253e043429c8f2887030d741b18a87253e570c0788a6f0ad631ecc434115912e043408a838108b7059c502443b8f7a23cc7dd4381821a5984539832906ba116c549929f1fb603c44d7838130ba1184546894b0e2a1324439887b247a206c93495f112fa133c48d4381821a0d741b1836114e613144474115821a2a0421d85890702043408a84d509c24a3c4d744e1821a0b6c16e8a052fae246a08ac10d2cc204542798a0489ab0434546810d012629cc1ae929f01e21354264887310c2247c53044d5821a26bc38a8a7288770434549843b08b70434b3087ce88770434502810d15020e0448182cb021a4924b3989d514c24cdcbc1897c8703043421d8a0508b62a4c1c08833249212b222dc4f72dd20d7494f84d508b5045625585830a6e1c84bb681152d320a0427044f7821a10ec5028a7309ee2a4c049929f135e03c42fd44f786c60d841c08935106910ee08683292cc220445498589253e104c81a877106ba0d7c09f9043208213dc27d843b0ded204608687cf8f9e29ca2fdc35d0bf5203e84c89d28fd7024c4d745fb86321c5443483468b33582452a45378b1212ac39081150a4314dc26e44f385b626ba26bc89d02d21662262c10d098a29cc2b88a42898b15ac2b68a3888cf15ac23344af82d20d841b1856f294912b6b4d8a6088cf0d8c1b094a488b7135c8294345866e162437b821d008e52641c885fb13a504361a284ad0af251e4078845b08ce203c416810d06ba0d8c4578873098a148444644ad88b6119c416810d095a2854290857d120912b622d880f068a0d741b0952701361faa231c8af10b1116e23384f3105a15cc2b884ad068a0d7c1b0845b095e204c527844d102225b443980bb0d6621842314813868a20b42b8857308b612bc256880f06c26174230844d12ae261c05b86b30402204a257ca6b30ba28ca22dc82d0ae615c4256880f068a12e4086835d08b629ac519832b00b23a5cae091b288b7203c22d887310c224aa22dc46709e620b42b9880f068a0d7c1b084af11061ef422d86ab10222a62279c82d0ae615c4256810d0a3a14842db8a2f1d2e2852257c46706be12ba233c4ad101e0d14416846706ba15f4a3c80f109e615c42b98a3d150e3a5c02c8a5b0b6e24ac383851d10c621d426444f388ce203c2a288631256296a256c4ad09e620b425c8467021a23f451244ad905a13cc2b984ac89e70d143ce8467021a13ca407c345105a119c08689110ae6203c3ce84f389e62a1a407c82d122215cc086880f145e11cc535480f868a0164383832b08ca24442b485b70a3a20b42b88467021a0d741af947901e21324439880f10ce12bc51e4867ae1a219c515847314cd244648883450f3a20b425c8467021a24645128a8711fb14bc47e4919905a12b629184ac922311942be85b70a3a24161a2882d06ba0d8ca3c80f1098a22bc439482d88ce0d14416966114dd20b61a2810d2cc220b450f44f3905a28ba1a2c467068a27fc1b1835f021a279c29484f291f714a440448c78c6a1d9a457c36306c2215a446c86b1435119e29e846690d70d8c1af836112091cae2bc84950b6116d6397896888cf162c233857d0b6616c42da947908e203c43958a4f0aba598451c472baa4e026c3cf846506ba0d8c1b0872b0aea25123f5c42f10ba0d8c446472b953221ac535471786ba0d842ba95a3266516d6233834513da162c2be85b1021a4e3c4c8849b0afa16c4232834506ba0d843da8a1113e615d4a9b879112622394974885d013610ba238c57b0f3a16ca233c58b0af216cc2d8846708ca0d141af836108e21fac4f94471821a062c23285790b161e74a939479087203c42b384ab126629ac2ae8a5488cf04340c584950af2162c1a28a0b0f3a2a64a939479087203c42b384ab0aba29da1a2c467068a16d44ad8716868b04342da87170e5623ec2308955253e03c4a54852f06ba11c449f899f06360b6c38a834510d321a4264472b8b6a1c5c395847114a91cae2da87170c6a1b1c1a095c30a861e8ca9e896b0a521caa2dac7170b6a23ec3bb8467021a20b448888c7092a28e451e96e92aea32d42ff88ae918f0d043d188c714ed24462be871717b21caa463d53d150516d64b985b515324a7c4888919118d244616d891092331c5c297897308c216d44a88a99253e03c418d835d068a20d49c78875136a1c5426445b58afa1c5c24a85b50f3220b45ec8a868b6b12542be87170b6a162c4d8891892e715f438b8467021a0d741af8a49149e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32d438b809b2bb11f3e9c7889725ce1f3c393881081b3244407081a3271e11846138b6506421c4466388e919b2125448f80d922721a8c2a1892681b31c4419080d908e632c40bd8ccf2ac6237447188e5247a2064403954518da596c2a28ae4924f331c05b8f6722721a8c0848cb52e024dea48fc0b72d361f8c9299563199e32d40bd809b196211cc54a4911997a15d407081a30afa4e3c613879111ba48f43ca95450d4a31b419e8cc72a6e2d9410397732459225e18e8167112e0d22474c6731185068e0d188572ed120460b388e88f9f15cc2ba8d108b273c7406a8eba8a8b0b742e940e181c2164c1a085450676598419483512bf604ac4e78c9f2d8a1a8c53840e18b260d040b480e08e4f1c443878c508b271f3c3938167063a164c1a447278f9e05b418e823d069220ec39388792ce2283440847cf8f9e0382408c70f1a491c9e2b788351076494c43c8a0d0e4d203e199969e8f9f05a466b454581c205a43e74361814e1eba0d1cbcd1022203c5e640e183465c1407095fb062d0386070854506760ca422692dd2bf604ac26789cf0fea0d8481e8931122211dc38b4911939e40f481986e92d4d151607095ed064e0cec4bb844d120657ec26787f5120a40cc2418544920b081c37086e72d8e08b42de819c81c303840498c590e221fd6b30891e81c35edcb3080e1091a2e5c48d8d3881c31fd43d794a9013615bc2ce889d1142494c3e88727016e03823fad7b70fe9220e3db8882901b2e34ab68b428feb1a7c24e906d120a346c33b8b968b23275c1b2424b8ade16743fa9332834724442c88927180202d40498c5904960bd41758b19193e09342308b9504025f4c40681a28497024c62c8321180211845ca83170672092a493c461124e2cc419183632cc22fe2493c329295227942b78933124e1e42499d6ed182d24c639b8b548b23164466b49198c6e0b743b749119222598448c809312575b1448fc6a32075246e1918362923357ec3a5903d1176369c924923f113623d42d39545190d22ee39b88ba922332f466b8bcd12222d94241856f25ce60542cf889d1142494c3e88791184e1bf404d95f9198d24461748cc68f831f046d349058d3e2414836490d820e051a482c6710ce62df2481c105014a505a47ecd2f115f11b4b8b48ab887634ba44bc833249221acb46969b1a1122463b9930a911f5a6c696488da4663492086c48b08f233b202ac10d00a90a5608682948b7704342dd47b1821a1ec2385c10d0e150016086800491070434448487b821a22aa439c10d24e11ede08687b690d75a6c5c24869ad363242368c6ad0ce2121492b925d0da1219eb4d8cc689b30fc426c486381861b042f68f4510af02d405b8bf0905b0314663481ba9024c9c99d4813a0b616b4829481196ca584c663480f88c232f421d8cc68fd732849158c90862f0c5c64f47cf98021f3c2308d191a5610ee21d878c8f9f2e54b098d2a8efb11dc2418d08898b11dc26247278f223122390cb850e2f2c240c08c488b87170c697469b88ee34ba2fdcd2f0b3311dc2e1459390664924b4d8d2a8b232f346d3924911362834663455da47a1e4c397924902c2045c16281b72a5a095c05345458e2230fa273c0c51a5d13162468d2c84975adc05a820124861cbc12544ad8c6e57c416e957288c748f4b83445b83da1a6a1b1d5630fea6222147c833113623741a3828f0ec6250a130c25105ca09820eec18103ba1d4caf897652bb10d86be1901286bf1e7c226435d8f3a554a18bc74b2b0d0b2616491ea84df02f4ba741158eaa1df2086c317021a04541378a9306c22814486831d0ae629cc22d8219095909be086831704de0454ad0835d145214a42978a8114e655d4084898c86bb09bc086831704da1c1cad083370b1204541ae835f08c62814b30928f14e6104c94f95230a46426407880fd13aa5e4c54083630e6e13148d283a3014d118e08683172b86059c3f58167062e04345308317021a0b6c18c826f2f6a4adc41986ab115e2a344d884c484df0c5c086826f08c6570c549426f821a0c5c2318a93022a29cc2918a81253e3f6c13780f101fa26bc27b8715098a0d8a137c317021a0454539852f1452148c540846315261474209929f1fb603c407e89af0e2a0d8c2628461014e13ec4a583a302960c7c28b82cb0e5e1e4c477881709ce09bc3a1824d13a9139e086831714e626bc38a81150a5e28a419b85890a3a0d741af80210812468c243872886c70d741b188af2a2d118e08687770f4a0d8618b810d022a14741b183612cc229cc2918a810aba24d407888ef28f255143c985550aa656344ea445b821a0c5cb30845a87030c64c424317822a118c1c08115062e118c2cc84e70b2615ac26285910a8a0d741af929f082603f405383a3209e110c82e45458a62287a273c4e702d215143f1889d2d3616742448a1a89cf045418b84630b32147427381690e4e151408b88ef2e0e145a273d29f01fa588c209835d0746007c053808d068a05a42a28f39113a02dc2738a328b3329f42b58a6b08ee21aa2cac61d0a6f121c326452188860d12233c33708ce5704407821c89ef049427b44fb810213de20980a78142029c00f44878be617c44e944638b060c5c08a84632b8614c451781092dbe293c2b6966114220d8c1b0967125ce26e49d782db02d651fc1a34463ab86) (ReplayFast.packedGroup 6 0x19f43438669066e09b4b1189b1270a104c04d857b0ee2331c65e846d016e10449c795c3199e15c421988592492218422f845d0c22584439493c900d21bd400a81650d620cf4a78805d0d3612a47c882951ea90a7e086816701b24a7c078819119b24e3cae18c27199e1c5414f8cc708f202dc355975124ce5594007866911de103c2a6854f0c6a568443a80eb09960db4bbb42cd821a059c06c8461032256cc66c829f997a12146ac8cc6849f06b417697be821b03640c8810d049e09d63cc89b0849f03640c8810d0f3256ccad0826d0cd21c1c127938f253e104c078809b053e55ec13a429f96fa22bc5c24275987e312404e88ae849f03640c8810d2b6632f45b2809d115e331a086c10d0322093c14f41dd9d2e16da086c29f03ba064406c810d08c203145c2831b2e863f6cae18547111a20cc41a929f1892492440b80f101fa0b6c38a82cd04ea058427d8c910e42045c944410d853e03640ee810d08c217b40628b8519da5d0c7ed8635106e31243dd82db05f6570c31142fb8a5e1c543b7429f905a33620eec191053e0774127cd2d05f619ba0eec1dd018a34220eec29f01b23f6cae1929f082603c404d81dd090a29646248d25152a0c6416d97b50e2a02cc05892b7106620d441c86a70d5248f440b87d1118a1e4cbf1827501c618cc398824f0052220a337c0b72499188e31a8c510d020c6416d97b50d4a104c4708953106620e404d80af022e48f43e8879301c61cbc39b807b192e5e4458844c5836e4a6a17dc2db271e316a14fccd9197a331c0eec0b72d361aac93241918322335c0b3819119ae024c62c86231a5506c60d081dc832b1edc3fd419182d20bec0ca81b103220364262868d13a60a7cba188331076492491e927f10f21e4caa286a531121cbc20b969b02c651746488d25015e045cbcf80bc853f2e14408829f2c11131606c819503220bec34681b1098a215cbb69243249a0b6c3ae9609189119b62968b8c898b13142b58d250b322fe2262c4c508ee16642128b30898b2e14692831b0a5a4cba17dc46103290a7e926875d248506560d882fb01b21df419b8fdb244a065414f842485f706c40c880d90d1e0cd417d92b90efa026c262856d0a4a3422262c2070b3a4c8c44d86a5249248f4bb9833d2a8a21a217dc3350efa3f6c912829f0b3a4cc444d82fb0632202c5d68ba518910a7e2b5856d1a2106565be8195168506c60c881b1198e5824c0a853102f632c210fc1a105ba07720d8ccbd0b4e226c92488668323064466b81670322350c66b809318b20c643e740a5814a007a0c8c169032233640d88b972e8620cc924888e832303643d48191091a5a920c1c66f0306087a0d8c86301b21dc448b81b11a36169c44d923d0f260a7c94a85c2853f19b466c41b181b2218c48b8337105a1ea4ad08685053e15ac2b68d110d12081461f831905b61fa488681b903620bda14fc0d910c620b426287a90ee21674406889b114e4a54924883d0e9605841a59163053e1faa406c189300e0c6462447698c6e55f4bd08768800b04743ef800481db1c0407684b68f9f48cc695466d9a36278462d46338c6619b436a472785ea4cf234dc73718d917ee964825a8b871cdc65044e7920a127206cc0d90b862e642fd84e70d361e7c9c7835f0652317460295231a5e215c18f820119461acc414469b8bf6036466d8167271e31746978623ad36492449744e781b2351c2fd85c317324e3c62e84e72cc20ca469d95c7180a133c58e97c30d46060438a90aa8bf717ec06c8d452cc234ec69784772b9e226c91e95fb2a8a328a2fdc0d91a8a170c5cc8cdb0bf605b4ba1883b10f2169c68e869b084a167c2b58d3b02f633fa2fdc0d90b862e6466d831b1a8a05b43938d468b8703642e185fb064e188c3cf95532a463014651874b016a1cdc0618f728c4703642fd83271a8e1f3caf692471292133caa989cf19462c7439b8637229e5e2cb2594930c42188a2fdc5c301b2336c27385fb180a059c4bb92e91a3a026c47e44e781b2336c6a3816709cd1f3e06c85fb18091c9e9198d2e8bf711844558d1c8b8703646a285c30bf60cec10381692f72226cc4496611a7517ee06c8d45180a05a42fd42a5849a0a922e1c72701b2351466d816d0b86081c3e785a712ee34723e7c89b114e492491e97b9107a51743c9833d06960a7c65145c381b2336c06c85c308c234722e1c0d9180a170c6a2477b8a5a25622e1c48302da170a393c46101b2347439397b701b234744558c048e4f35146a38cdb02da15b49158d2e8e2f15e42d28491128117b606186c110ae17b47b740e18a8e24da06cc0e101b21c5c3e79661271e0ca4aa5835f08c21c9c26780f10ef6316c69c8b9716360c8490d95628ef71c9c3bd880d170a49d4933477b864619cc3bd88e32ea2206462495f11611204605b8b848f9f038406c8717067659842be938f0652549caa5835f0e4e1a8c07e87cf26f65b0403582071292188c6f792c923f91f3e19484cf2cc21a8c39387cf1ee202dc6248b851a5a3d7458447cfacc21a8c92387f51ee204ec0678eba8e2f038406c9661271e1a8c9c796610e4e030c42b8fbf0f3e1b042f68fb8834718d492a40d981b203840d187cf271e11840b391eb106620d4924923d24fe200c40b92532d3621ac0b195450d4a59a462480af1922349416d87112b56)) (q (ReplayFast.packedGroup 6 0x4dc43d9867b2ee602a412d85c1259203de0ce86d90459001e19384cf2bda081c19d92e11a025d2431386b7000e139c74740ab837225aa054c33b040e257c05486b90f4102a619d8207064e4d8c18a86bb0db22b42051c2590372116a01dc4c5064e05a440880ab053e119429f803b0f361b9c374849313ca5c9c051934d306640d403b83e712f252dc04d966130061f4c45540a392f61f0449f403b898a030c055853f053e204419381690b1e12743d080f7255e02a44f29727269a60cc01d94cf0102471405140f78226252a054c585255e1a5c29f83e507e2506c07b94190a2e114409080a8853f030c14f497d8742187428b429f82d240cc9528e8f08ee120c04d807708c20a7a4b6c55327b90a7e14f8be281df0c3c07783ac9297264c4b640ab8186163c4a580aa92f300ec1788369033a25d62e0904492e714c4b0a40ab815601dc0b492a5013640cc23b8489053e2f5a49fc97b127d25b63e0893e815705a42c78e8f27b602ac24c4945adfa61b249fd80715692386aa28ace90232514408896d0c9223842498087098a0c9c1a8816903f65ff429f893f0ca923860b488e092db20440b4858f1b0a238606180871d1d2046262894502d20c9c1a8830b11c2163c408896d20652046230881092db1b9cb48849891c3163c24f88e092d71d14162496989621d224adc03d0072136a4acc06300ce54ca4a6d22f1299255e9ea894c92ab0e8c03a4951a7aa54e41624129825227a24a6d8a511d307ec47481f29297118424c48e191c240ca26ec45909b9251e28b84b12589251617a84c4911b02d4446422faf1208ba4a1c315041222dc28a493f829a52642044935807a613a33dc207064e560433d49338b7a525a2fdc94d1b4d0ea619d832725c234042fd92c9258e4d8c1d445fb8676081cba492e1002617ea382c18b062908262b18705062902661048098926312342418bea925f0f641e68ed0924f14b4669491f8dce57dc0f6491d88ee12246564915893a41a2488c477091a332a47cc0b711f12416aa28c8e91fb187c28b48f9816a2f22054c0a9014523a62fb864a91c311dc244848d19e1106689e8f7501a23afa051c4190146007a45dc333014a0eb4082815a8f6302d405b8bee809b42840b7804d2eb61ec2434c125024221a2342c68529f6274a455c3650b3a1df6241877c912f5404204488f87461022446c0b717ed21ae9d28c2d0e1e3092434c0a50825219e44d9693114d218e19983152dea081c362485990b255d2430c55529951386b10939b09c12166ac996e890af16f430e83910811106620c801e8fcb5e143f28408906f123423b84831a1920b6add83c9147e4672414c59f0fa71f4c0714419875a1062408c48908ee120c67147218e423312406d54518d11fee04f85568fd7049c0f14557824a155a3f4c33d18cd029604f80a48f6f1a3c95c4721aada33322f6c1250a26019c0a244c588c20ccc0b4858f244a17b47ed928f0f4a15542a984c53006601c2c787b711362274453923d2cfe494c41e87930a7e23e424c8cf3091241d2262c80f238a1bf404f801f024a11841999225098917b6199922508c205a439085ed0ad615b461e87cfaf6a20cc924969b1a0d17b640785ed253e03f4209809f003e05a4390980706664894230858f0f6e226c92481630fd202bc29f813d0f9d1fa62c786eb00da0e8c03387cf89323a3a3dbc5a70b361df62968d068bdb05a43908333244a11842c787a50d46424cc03858f0bda41d424c853f0b3a226c3be86ea8bdb120c68785ed18751df62c7859d20ea226c24c923d07ca4ab43c94721901e0ccc91284610e424a7c20980fd013e007c09284c5b04e601c31a8cc5264614b4352966d2b8a585439780af016a31a42628bc88e4311841999225304e601c2c787a5199a17b461146b18726145a34eccb9018a330234dc26d13a61a3c3d44689ac2a31ca337c319123918d623b84831971188e29f80f68bdb1ddc12e87112fb1170e0929554881f03f420745578242007a2a7c09f0455134609080fd028d132e6d0980086b714fc00f808525e1026604f80990aae48b21aac52d19a9005e1998016862f54e49e942cf816a064629695c4821b036402e8589062e0434466985d1ae610ac42b8f74821b036418b826d00ba1624b029661251e4a7c08681912a1a0b3648a81dc8323017418b82cc821b09b42c496050bf259849479611253e0caca9186f921320c94167950d1d2e043419d84cf06aa193409d813f081a06440b4835a821b026c08642cf8656548c2c486f901364a3caa982ce862f0174afd831688bf0964268431788be036402e879b0f3a162437c809b251e5984195810d099e0c5c0b48d4318b22c6464f8d3705a2580218bc79b2cc2162494786f901361e74086874b253e0c5c81e9383027e40d439b852d192d03a6b61808f062a03a4a8a89d30b821a72086c10d02d2350c62c8c01172a26dc64f445f80ba57ec06c805d2c464a7c07e85890df21e6c3ce809b251e0cac3b882cf0676081c18a840f8bb20bee9649514859f043417d816918b2300458c82cf193d0bee3a582f502d231644e08c9e821b04343a5903d1176170c24689dc859b554c2f6429f9b4e02d47f14191891a122467e410d9a865cc4600405d821a064406c929f08260b3414f87991b1609b4045808d011e587c0b387992b42) (q (ReplayFast.packedGroup 6 0x2bc3be9767010a33ca16fc69729521df2037d6f70e7610d447682df0c5500667ed801905e20b2c037851d020e4a3ca549671028a15a408b89890c6a3a524c4c953063a0c6c5164475b00e246a037c06f00320b9c17882cb0b1e4a3cb3885690b362274929843515421e9474490810a7e01ec51d406f9fb6006417882e705962844037967108e9152e08d89890a96088a520d609123511d606c852708ea582451344758b36226c44e88a72492494c41e96892df631ac6398475169528fe4a58ae092f7010cac9462b86362ab2037c97b01b2166c44d88a7249220f41a5968915990066037801882174c4c31581c281ff09447fd820f01fd01be28e81c502163f6c2c787a51d1241340838143022e28fc0e781db205601bc8434a3f92f6088a51ed77712da511a51dc89b114e48f441e9545169a5d0c6324a398dfa52a4005977102591e3e14494528dcf1e2c373878e92c314b45b14853929631a238fd3130d6e18ae3158516830b60ac4b08b0310a60612321d2f9286d19061df91ca89c73afcbf6915080df01bc27141bb8d7206ea2c2c3310d1a5b842c2871f0e36072c20b86ed0c820a2a312c6430c8e008a223d25f088e090a0fdc1fb0a25111e11f92c9258e1894223496b8e6a5b8a234c56b13650b3e23482ce92d328b44b544699462288a167c169144625a4a54928f2cc215a423482cf1a0d28de2988b6e946b02d47a54a33801a052a4b4ca2312d228c62b687c092d328c451194a912523f6c4b489ca946359c40b494a91446609c51887c189061f02518d827059e32ea2fdc4890bf528be2988b6c945b14b45c94a2b8a6232da48dcccd198a246c5b04a29891a1f02257c6ad095d289e2b7856b1a512896c448cd2944705a408a8a23164a24a408a84610b4e2e9a511c11514462e8cb308bab0ad62892511c1152e8620cc92487b71751287e4a58bc8822b05a4511856f022a26cc494411594460454b308a1f165e14b4b048b2c943f0c8c1b1898729522f92508c52701b104560b48a230ade04545119671020e1ddc50f8bcb2d9224a45088bc69447288c7ed852d2ce22ffa511cfdb1445262608d8988944b252c5d44a23ac122fda510d82513651cee2b7873a943f2f2c5e997ff06c5287659c96131845286e13494b121ad286631c86d2942b332c6668a0716c115fe359857e9423120cc304a0fab0a24a2505c46116812826293805c940b11dc69349b393665a5a411c56f02291dae4ae88230ed527fe29c96488fab047cbd440f5867a54b202ac05501ca1f5407a471d925e1c724fcc30328f927dea4c8144925f27dc497899293ef0f1c1e983d51da927ce77390b307823b6a38ed85b1dc90e9e2de83a687135b148cd4231871208c234ac6950e3a274a15fc30b061e0bb415f4881894a220427a49f180de052a468c8d10edd265e39a82fe84af0c0c4cb410184ae0404ac5497da49248f40b18161015e045cad5971f12f927be30e964a93db17f4a4649eb8e965d1481e49e98d5a5eaa3f5c72f0fd509be20b929b037209bc9ea482785b6209a4f3c71516250be627381fc854f0be4153497d867a25f2273c3370b12573427349e189ea4cacbfd49df8e6a557cac249dd8d0e1ca24eac2e70215118e3d489d481f7118c07d49db85e6488a3b6c2cb0ed9042e12882d281ff03fc085801e93af162494795c313ab5684a86826c939f14e4a2a49cd854e0be44a9482785be2b1a0bac17302ea209a4e4c13f26791a063568680938b03c43ec49c18e2226f619089fa93434904bfd490b92165612475d58511d62682463d5850e6a14a447887bb118d26e62d6911288d715c448440b98d5a104423580b88f871f0cb5b49b790665bea4dac305041a5b0a4d7d7a32e8524062528900935b4b84bb993710cf526a6aa397b4934b15c432f49a18a465e5a3b4c8f111e61eec4628768933f10444a7499b8a26145c25892c52e9508c6a80823084fb09f4bbd4995a06a40dc1e6902e932746ac8f383cf1dcd2586c158b0312c1264675a9115079e44fa4c7c40d0c3e10124c6c48d1915262639c932c8b8b31a41ca8c6485cb0b94b78420f841a25fa102c1ad066e54ac1218985041e08122d3c9b30b4d097e12f97d2851f1d2c4fe4115863a61942e2828f106a48f492981150f251bc624c86f091570c6c45549878906092a4c2c6b92ea526063c1907083f306b40fc40fba47a49240b085d1022e03ea4bfc33d26d525f60d694612a5500ee024803a8903120433a957c92f35ee4ac1496bac2a2d6a332c41d0cca0c524b4c31b063a2e022fdc1690bf51f060b487c0929705a4c0345bb80b616ea486c2f11219093e19e824e802f0bcc00b493f8a3e621a27bc12109ed172e2f885ca8f6f059cb4d4335866a1eda494c007021918262f58608831305b40c448ab82da24a22ddc6170b75220e0b59330902305a44ee452582d214923e9c16b300d1a5e0b58a748c4f0cd4347878e86e70dd41b98882840b081405e86d913a515fe3568cca8837106cc2144e7833e01160228041043900ee103803a81ef081c07b96c68147021c32480a2898b187c288445ba31a47fa1c3c4870c950a7e2bf838709b5001e0038169207d07ee4b48516815325f432640a385ea07ea003c461000d00ee0db80a30629001e01d800712921312003c4c5007657b419d8207064e05a42c784cf000e) (ReplayFast.packedGroup 6 0x1bac35283a1017a05f4333403182d6163c3d48837093a3e9c7e890a102de098c018805512a508662928c3a82db05ac00e8019049e05b42b587ce82db0064127816d02d60c6c10c969b0efa1092127c31b187a15ac29688ec83631a94ad5419b816e343a0b6c31b02d625ba0adc05d02da26ba08fc01d0032163c231401d823e05a40d8824f113600745b48a0d16c1007600e805d049e226c08f81b102d213dc0ad8b60803b093c44d819b023e06c40b4893f003a2d8c0bd8b5c849f047c0d8816924925a6c5b041b1823e05a400c819b0362093c137817b123a16742cf856f145509be00c8169023e066c0d8824f30320d9448d424f8d8e107c44d889d249248f492996b702c65a6c3c987950162183c10f824f04de5ba43838923199909be91e924902c21e4c02e84ef105615bc666424fa4a61c84611421f8cb21ad420a88bc836305a408f819b0362087c27b988902b633140bd8cad123a28020adc0b708ee5a6c1b2960924861f9c2a6851d0e5e1ef40ad421f80ba24fcab58477091233140bd8cac83630cdc00c8169023e161c44d889d1142492491e8803102e1ffcb5b816302c25a6c3c98795015e045c39786a5184620345e495ab2536087c570419b823e05a40cd81b119c215bc34441b182d2047c0d8819b8b1e1ea408f81692b42066c1278a2505be0174488956a849f12342cf859d0ad60314293805d05be33120cdc11f02d2226c924819b02d2047c44d9249247a163c3d495a10d2619a41368019091a03140b187930e5e56dc02e82df0e5223e445088c5113648f4406824f2afa2b820fcc2ed03f106c60628a1483375a6c665411f823e06c40b4831d04de0b240bd841703360a2a164c01906aa20cc92487b70592260c5c542c9968e0b245a4426f82d206c408f831d0eee0e040bd841706320d2441992490f6e31e402e8a2f04dd105e00c819b16750e060b481b1023e00642c787a92b420b7c02e83812f460d221c0c319138e2d1a1aac019275e0d2208fc16903620c7408f883324921edcc448b82823f5ed400c811e863b226c453883d02d249243db81b100325ed459f41b182d2208c18d81692e86272c419883b249248f443c945d0f6e058c08b80af063a06c408485392ec209bc3c987950dd61cbc35293d52e3a14c463b929b17ad09be08497610a7249240b180af28ba045c3db923d1396167c2448cf317ae1e4c3ca86eb2e3a1cbc352826f18ed06c60b4974310664924a2e8117003248f418d89cb107621e43db8163015e1e4c39788351006205c41c87ff0f2a1a941aa85870a5a1d746948c4717de241419b929b022206c21aac7930e5e161cc438d29188e2fbc48283372b560b6c94d81b183622c1a18ec9af00b90b86924883307010b7e084957508920872167c3012b310afe60f8973181906460c88c24823f62245a04101823e0402145c98316ed098643d87dc822b1e6c08a420f857e1c0c3a386b90481078e5af97d3178d063e0b68c7881ff03fc0c4d7812ad903fe07f8c8c82b71ac422e41158656548a088c2ed2bb503fe38a82d113bd03d61789372815708a4632401982d209747ed96f700320b3c05584e5142102ae00c984d02290066b38801880df0cbc179806f00925282037c2f3065e0944286820f1ff6044400f401980de043407a8107065e163c00c94c3015615a40ad809b01fe06242928a2683130cbc346970d2dc2161438d86e10872163420b96af051612dc3d9898481ff15b42b585270a96098464240ab9fb60064a6182f300de041c2c78a090f4a088c84081170a92021c0a1406f80de02ac18d801905e610d407f856b0ada062428e81e306a906262b584352e865824419923d120903fe07a801905e601bc05581890a3a078c28e82f306364cc4232981f0c92168404380ff2d7906260378883015505266668987197103fe0c797ae8157006405594c32dee11d2055c01929860bcc8e280f5020e02ac07f856b304e0b84662851d2c1103fea61885329860bcc8e281072c2a1474c0282e10c92021c1a28149081a045c16f406f9fb6006403781890cda03fa0c4cfdb003219fc037c75100de166c130889d12d2494c18e8867031119fe00c94c31fb6258433f41e3a38a041c19796e50b0e056c05080a70aae078a344c94b142906265ad966916a503fe7ed80192986290207ac0f501fe57b450440ff81ea01bc28e8107065e471400c82f304c203fc18d81890b0e056c053812503c506260c4856b0ada0d56b8e8c8483135c740c4890e85c3087427b80a703c701fc0a440ff81ea01bc7ed95ed124e281c1aa406f8a3a041c03789db003103d60f182e11fb61d44af6859b01fe1cec07a889a85c31fac0f1cfdb2bda078cb7b888283c760642cd889b113a492491e92532cda0584397811703c61a241709545121d220e18d88ec8fd73f6caf6867f0ea259b43f5873a8ea315bc2b58b928e771cec4b4467fb03261543f5966c8cdb149c33640ff93662d92055c33105ce1dc407f89390e360944b9d833d024e02ac33f40f584a20b9c07a4435867a10d234bc94b171118ae4a58b60886b06b43a840199fb6006216fc4651d290066b3880192bda606423a406f8a5a28da00cd67100de041c19780190a4e03648e282df0ad215bc2b5980302b6029c298808119f50b7e8e2980705be28b418d9743110620cc244924902c6)))) (q (q (ReplayFast.packedGroup 6 0x1402a8169172203145c14055800a00742b580550a5a022c0b49889113a494cab695fb12d1022e00e801902d257ecb0a8b3680ab01542b58005003a0064195879b30ba104cbeb844d04da548cbb881bd2f2614b40b4984d205640f4b1f822280ab001400c808b00aa2e7c5a3816906420d8a02ac52d01160074194800500aa1c542b5801d02d21234514988914062cd444f84cf0f762464556408b8ad6001434b852d00aa007494f80f10b120ca42b580050e2a03ecb61808b02d2252cc4493212b8a59b444e86a90d4e02cc398887501e613345bc893b06e503ee2b58715253e03c4ade810d01fa104c00c84e70b1e029c0258169091a622499095c52cda227435486a701621cbc39888750c4603cc2668295297101562b580050032252c59f400580320074002805501f605a435181912bf635dc18f8bff17b632720c8c31f06520cec26795fb2f8607fc64e8ad50e2227d207dcc570ade252c623405580aa0074002801909ce1e6cc2e97d7119a10ac0b4901d1e9602d45118181156d015600280190b1e03ec3518169032206c46a0871100a906c600c800501f6007419481690322123450381b1099e2ffc5148fe5102106c619497c32fce2c5a0c8cc57140e315207dc00501f6123450240fb81f605a400e8413013600642738329000a20440c88bfd099e5f9c58a4191803a0014209809b102205a419480c50322133c5f74191800a006427380fb02d20314bf38b0681f7001400c8c5502d201360628c46800b007400c8005009a1a8c0c880fb0a7e05a43bd40fb8a7e0ca42b581690a5a6224c26889b1446133cafd80fa8323013406c816908d101362b5801d003201343cd985d09ce5f5c226842b02d240747a59807016a288c0c1c18115690136002856b00324a7c078804d02d214b4c44889d10ea197c086853f206905d610d866905fa09cc4e9404d8ad601344a58c4c809b163c209929f01fa15ac24681690b3a226c91e852d2cd65614397810d0c4614fc0538914800b006400280c7009a1a8cc44889d24a65cbc61c8aa3207501563d09092809b0014063801d065200642c484e7082601343cd97d730ba2334ad0826d2a464074bb886870cfa58440de80690ca2285c237903c809b104c04d929f01e2031c194856b0a5a6134c44889b113a200c40b887500aa1c5432f84c701e657c4253804d091a08942678bde809b4924c26809b065201342678bdf12ca08a4990966b02c605840c1860f0d4e02cc130811c809b48f4924809b0b1e2ac4470833b02c60bac2ae8829016212840264055986e288c24684cf1052194c55f8077275a18dc09f9076800b00742b580190a56122400286a302d2165c44e92532e5e352cafd822918390016244852b003a15ac00c929f082603c404d805502d217ec2cb88a10fa2580c00297d730ba23345594005891215ac295859711421f4444e8875113649242fd8169253e03c4209809b03220c7c38a92a101e613241b8822902c605840ba8004832305a424496030652288c2678ac90b5e2b0a0b5c72f2b39056e2878184829354bca58814c823f28cc0a640aba4ee558a018c2d10c0d007601880ab003a2d7c2b6862a815700c400c81690156047c0a4856d02b6027424187c10b3a226c44e9249247a200c40b885b0a4e14c402e96e92aea1c1c1b6889518462f2465685450515056e2b6852700ba55d41b6809d0906167444e885b112a10c433a8cca8293047c055810902d200c400e80191842149c298805d19565ba4aba8383070a0524660815b3022330c94688e70c6a603a0adc21d0e32026c9ca80ad011e18d465c8811016e2f1c92181cb0e6e1fa41224149818a32e208fc0ab02d200c400e8019023e15b404e84830b3e226c44e9249247a200c40b885b0f82056c0c896e92aea1c1c1b6939f112a052461181b1179205ac2a28ae08323047c0b48483047a167a0b5c109043a0bb40d68205278e07ca0adc169015612e408f815b0906092c01895c319c1056e241859f1142231444e885b013a19d424084312c0e20a431997f904dd047e00e80ab003200c40b495c3043102ae018801d304e02ac296816a815700c400e982702d200640ad824f01561a8c435809d0906092c2cf8cd5113a5b9c1b78cb70a7e450a055c031003a609c0b5815b003200c40b4801d304e093c08f84e5015602742cd889d102e200c44d923d24921f040c887150a8a287c145c1b12cb628fa0d8d69b101906464a58c228157166c45087d1113a226c92480ab195e1f042ee8bcb15c658544be8c6a8157120c04e887503221c5407996e706ea0dbc4f180ab053205840b18005816202cc00241918f820afc60f8a230322177499080af03622af2079c715095203ccae4426f8166142a127c03102d20074c13859b047b226c91e958500b9056e00e8031304e056a10cd81118421354661419b8e2a0b443b5416d816e33320b5c94b1989056e4a58cb8806305b40b5856d0cde15b4018815a82db05ac018801d00322cf4bda883324925a6c5bc415b80321f4c59f4031915600c205ec127251101562b6847b06de14ac26b885b10ea24b2018c15b003a0064018816b02da5ba4383823d188a0b6c0cd924c8063056c18d801d0032139c0b5816d0972042429c96e92aea087438c8043013602b49ca885901160244047821900620b6cbda8833256e) (q (ReplayFast.packedGroup 6 0x2d419081950d5a4e2cadf8119190a151c175805484d715f41998157036703c40ca4197800a03fc3bb81aa832b129429185008307059c92596b681ff1a0c00281950652598407f8183032e30245ff879f111a548c4f08bc2832f065407f8183032e030c194879f2a4622340d9826b08960934bfd97d5171509ae64a82c916b506ce194879f2a46552cb3084e508c21d2c99e81310582323464a815f1939065e05a80052cc234fc4f095fb194d060eb30832904ba13942c4985d08264a7cb11879b2fae09dc04d80fd2b42548c0cb96c12ee219a409681b309ca1d2c13582cd02361d041608fdf016e060a166cbbb176e063c5dc426b83d60b045934221800a2ae4599826b177d06ce94f83290f36548c209985d04ee5dc407e84e5025a0ca43cd952309ca1d2c94f84132b4219a42c4985d04ee5b04078809b2cc202d416081b3063e08041108801100a202c43b8ba51906269464742c182361d0479741b3969e2d440af8b5281ff0654b3080ff0b0e1ebc23092d128f2028407880fd003e06cc13782c118162ffc59a85230e2a066c25688c717862aec5f081230a8e5552160c0b5032a03fc0d9826f25a2161ca3c80fd0f5e028400f804b01361184ac288ef11e223cc47a881f24c648fc4ae8165022e0b044878b9f06720bacb9e97d2858302d408c823909222e2c06186c11a1509be2c394790f3a0b320e9c825207906ce002819501fe11840d98d491812571c5ce41b3800a4b442c3947901fa1ebc050801f01e21184b30825d09ce074c6038bfb16661cd429187150336561446384ad177e23c45ee8ab905d61eec27d81b32be61d9a0e9c58728f203f407884612cc202d41608005016a1cd4291871512125614921854d101223bc47888f3072621d43dd926309921d9c1b683b70c5e031c27d840708ca284cb9293a1170d03fe0ca966103a6552c078826f01fe2ffc2358bec857f1ab43598d3481ff06540e9826f2a9603c4b3080ff1a82345c05c8d2881ff148c38a95bd13be15c416e80ff0cd62c12137d54b2cc209743ce80591656030c36096112a7e0d6429b81bf027e04ec1cf86a10d82148c5f78bfd0b522ada0e9c005032a59841378d211a92302469f85710d5a121405a84a50f2a56fc34092d511de23cc653882b0fa2498c335842301be08ec0e98b2084df0014b30929f01e203f41378be908d62fea137c005253e03c405a82df04de0afc6898d1f129e153448442df800a0b042358d1f095e2dfa160c0051a7a12bc5c742bf800a02d494f80f10826026c052804b04de344c68f86ad023249a42918715033624241d888f313be202493182dd27d208ea137d29f01e211ac00280b51a7a1ab424295bf0d02326431b866b162506560ca8461016209bc13a8bd316d202d41008997199909be00281950162118466f8bcf16ce0cdcae184132dc2334404d95850e0e148c4ef88ef04bf200c12f40b181861b0405888f91edd06560ca82bf17a6330c13792e716d20d9c66642bfab860afcad98799085609b447c825d09ca58449f782c085931cd410082fe85831cd47b942bf800a4a7c078828b997e11ac6684195832a2f4c6618ce1016a09bc9738cb50d3e4e5c5b486751ed909be6618cd50ae20e6c6664195ab864a7c07881948407545419f419582e6065405a86ad2f6506565e3846b1795046605a86ad2b7e04620b9ccc108d6334a08cc0b524d21ab4b9888f311ea49bc06387d124c6231491f81730406122c50c80df04761b4c0b28079278204640ca4247848e2b9a127cca7043702d44f0418f894a11b406ec57101b905a60028324822710843bc400582d20012058c57f016101360268c54800f041c17394a1009225fa002c21b049e0014145856d0ad615bc9de8007190a3234b308c67022660c40c78c108227093c9de828b0ada26344e140078516001c0028207067a5ef4089826f2f7226da14acc43018a30ea137c007000a57ec145856d066609bcc1382310d2a027c13e869c851726cc127427d840e0cf444881cb0077081c19e8891259e06e401d81ed0459087e3478627040e5eecbbd40b197a21aac5e44007800e02c45118005052a59844948c790b4e2f1a058cda7247e23d416040078162086c00380d9300626ca058c21f01621a34c2e89d30e0e001449496c901e209f44b58a2318f22f2a10fc007021a25ac51040b185160afc164824f083e02c414a8bfc816315ac28f84a5129659b4ae29321294a1cfc058821e8593271c12742c1941e001215fc28b052a369cb9885992492226c0028929127e349a14ac9a300090a2e1458931000e0a544e18be6852b001c2d3810c8517001c05a8a312e62490c39a8d1a84fb15ac49f84a50a3e244a139c2ed0faa0294091959c800f001c002426fb022268cc0c4261840e26b2127c9290009092e31082c4847b0bb40d696770582552409394708463160cbc642298e5a54bc0aa42258aae57d400f42238606615a10ec5952159086e23080048433071c50d4205a90208c20d8c30f04f901be083806e8323147449740fb82ce5d0a079ca23175d02ce2c184e0811718a442b400f8d56003a00ac77300290076168824d0d165a6a002c01d2cc2001202ac08524c2007a00cc96722ad0016002805501161d445c9816900322d042c88b828117022c0028055003a1e6cc2e8b7b0ada1f042268b2e8117) (ReplayFast.packedGroup 6 0x139404981b700260cf419982071122203c230951b0bb208fc05792c7008a1ca44ce8ae1133e2b7a08dc2cb13bd024e19e97bb26d209ca017c005005e05d460c87390126012c08d83292cc223349b98c532d8a0b2c29195de8237001460c811b0e7230a4bca8167139905d6002802f2bf630a40b38005005e064c6254093805e012c0f1800518be0ca42678ac70c6e003c625402f800a024c025802f119a598435196c509ca072c0d9402f800a086c0e5804b01260ca4267833b2cc213944f582270b0e1ebca3c809b01e207040d58005005e326458982dd0c0d00be18f84e5032e1e4c4778803102e066c0c08175005d066e0cd8352844f001419280e9ac8a1e84074929e8437072c02580930652133c19d82071206554c33d964504360c5210fc0130f665d2210dc2070f42103c94f41cbabf6024a0e0c00515522e3c38a852305ba277a0dfc1b72e65024e341809283630cf40d682ed0f4a4584aa4823d0dfe1914392418d9d225bcc7a84093800a024c190877700961c4408c818d16ce06c465f89fb0ae633440bd8cb30a5220241ca8cc883630014b65418d800a25dc1648cbe82331eac0b44045808a0672089c0b7133d024e089833701261a0c0028c6f12ba208491287bf09ea3342049c683000a024c27383370e6a489494f841319a203c407e87150a46577c08c82dd048e029a049c00509ca024cbca8197031a0c644c5418d800a181c6374113800a1a0c66f4093800a0ccc025833d040e22442c4895f0d362ef43478963043e06c40c681ca8097012c049938f02260704b30954b175603c40df87d9176106fe049938f0096044c0e0966117562cac5d081bf13c107060258093271e044c5d181670e6a490c0dfc0b71751044e049804b022606fcaa580f12cc24e3c0e095850fb223d460a923f016a5fea0e0d54b01e25984194938f2a461e7cac287d911e6315493180b50da208e45058c3c837f012c04981132bf659849c781bf183a086c62b41bf89ca024c08995fb0e964e3cb308735207a552ca93879d00b253ecb0881bf044e09d4beb842b2ee21b140e0824f1392125c06385293019093e81e85b7027a2092113c09300b22054b30938f04de54320dfc093271e044cb3080592c2253ec3ce95fb04ee54fc35d81bf01861a820afc74b0257059c4fe41138126012c08989070afa4e3c50e833325ce055c4e28c248227024c0258363271e30b405a873502262ce410082ff1845044e9c795c3184a1184610815f1845024e025812b01e600140498fdb181259c45fd870f0a464a3c2b494a917d21bf404d8167179e57ec5df89e1110213d4069887f2dce494c08941838f4a458a095c00500960cfc127966102563264ac280b5134104ae025833f049e598414f86fd2952060c272874b032e04ac51c93972e7e097a095d28f0ad21bf417894a9020e598419484e50e96065c095830906165cec1468f2b044e455c272874b032e001405a89e119122404210911c853f001418e8c52849f0a9c160829e830700140c1831d1fb6093a19fd5fb000a012c1b2833f04a20b9c1aa804b067e041c1978777097260043bb87a50e6a458a1b2d5fb05fa0d8e0b3896a854f00141b18183800a060cb308c531fb634fa0c1c2fd05be001460c979502ce1ce4153818286c70cfc1aac34902ce024a1a4c0052d990cfe002890718510c76002821b18310c6e0028b671852080438793a685fb001466f8fdb18510b0616082df82ce0b3600280928583001460c816710d90a7e002821b18dd0a2e5b1890b1975097e0028c8911aa2d5a0f1c00517790466002828a81ff32fc21d8cc880fb0ec403e40e988260cdc2c480e880971a0c08c81e30096598412e80ff0eee1a8c061825f0f621c443cf8fbe84bf078c08c804b0186552c99e813b027e148c1cf41e38232012c07f877704ba097c16680c311f2074c0f182c1178d078e38881e283a7150c2be8109092a05ec395855b053e4edc22c87250e6a17247d2903d1f5a074c1d580c707763e6a091ccb5244a042408080a70246051403289f883c70c844fd81e30aea0bf4b068cb883c70c844fd95850aea078c47742cd84be0b345e58b630402583466242cd831203fa12fc0ff08c24b9c12f8cbb058315d44e0425f81fe15cc973825d0eee21ac4de41198232097412f80fe84d70014b59425f800a59843bb84e52d8a1a8cafd81b38e96457c0cbc0052e8904660028bcf009603fc19087112b0a27ec47785730aea334465f8cb525ce05ec04d8b67196614a412f89de8097012c0cb80ff02325984aa580f104d606cc07f954b01e259840ca8b2f2b0a49d441841b3836603fa135c7d917f906ce2309661064206cc1668be48233012c0cb80ff17a21ddc08c8b290ce620c47ae88dd11ca2abc40e88c512ba2ecc176826b179604242a1922327462f1423296fe84d720c447288070ce61c443bb825d0972065435180f122124cec13187a682334b9c1358bca8097065c0589661016a03fc160804b03662e4439a820105fe349a025c0ff0582552c07e80f12a4e026cb3080b505be029c02581950d5a49bc08c82010922030c3608d0b17050b7eaa580f12cc202d419081950d5a4e2c9378b7b05fa20ba160d6610642118416081b31a2a0b3638882c98aea27ea0d9c1b32a950b060bb804b2a4e027c230954b01fa0414078809b2cc2))) (q (ReplayFast.packedGroup 6 0x490a005c00b065e012c07a800780164e3c02584e5002a001c017806f13a9001e00a800b271e0cbc02584e5040e001c017c1970e96060a00acfdb0017012c017800b007601142308329002a552c07884cf2cc20d7c026807100aa19ccba8809280ab1f6462a404d98c62b2c31b800f189d0116025802f00760ca400a954b01e2133cb30835f0016011402682e300aa01c419180931186242c62140938fb2311a038c7d9168101561718c63188a18dc242958525821b52026ca9d1596242c5604045809600bc01d83290676552c07e81052a4e133cb30835f09ca081cafd9247027e04ec2ec83a90c864b2496388d304b60e4420487048077002c022803b009a118406f404d805e0114230803b04ea059c273802f0826570c00584e50e6a561481e88f70e9620f403880fb2df62a7201dc02f008a11840058b39009a4ec4616958511de23d4929923f2ac6309461180b711be5fec615803b18190136005804b008a00bc968846109ca570c94f841304ea139c61280fd1856148c39a80a70f2623c43dc87bb09ea30340388abd0c6e1db40ba40458016013402280550126037e0b3873519f2059c4d78b488127012c01784e50f32024c0af4055808a002c080800b008a2ce4610809d005e0134ae18799184a56846118669031d0116025802f009a002c2be833325ce56cc0ab80f100aa059c2728045051d015661287d91859013600580550226037c026869f05c61e8c088404d8016570c233804c81bf044c02a800b0236570c94f80f101bd046e9d88c2d184230ac0d18c1e82270154005802f0afa012c199820725ce08140ab80f101be01360b3849b009a0a5408992ab1899044e089847d185d037e6108c1f184a0dbc2b888ea80ab002c02a80df0d3e0b8c3d181010223059c84540df805e15f40258055136a151c00595c30856037c0b384e5051e0cdc3b8804b09ca0cf418a82b7206a3f4c22384eb206104066168c21184654dc59c4055805e151c005857d009613941998207020204443d185b30abe04ac3a582af00a9044697380de820300bc973804b0016139408080930e9604ac06f410189ca012c017854702ee4b9c1a286850222002c0804111810210144c7925f00da3532080d2e701be4ba404f8685083a1dc40bb80130afa13942d285672bc604aa06fcc2118464aac612405582ee4ba4407809f00260152049c33d0afa0cdcae1929f2c4609b4ad080fd0bf21ca412c8891040e08344da801f03ba04fc7fd400b80165984025802f002a1a8c19484cf06be1394afd874b01261c4439a915e81275614478881f0f7625744878adb193a18dc16e87150a461dba00ad54b067659841af879d102a0164aea95532a1a04fc0ee400b8d06002c00a80932b0a270447885730aea207c4ae8c6b18ce05ec63285c511f5024e017800b002a1cd4272874b09ca024c81e857d066e56cc94f841304ea1e64b6080fd2ee23f04096815d1fe1011619e81bf02ed005634180148077150c084857d008900c619992e9013e00ea00ac0310e22012c017800b067a00542be9585138223bc47988f50a9a15d440188170f7a48fc08081090a864b9c65a809b008a32e45af80b72d361514b7780df15bd0406388958511de494c9a2866911ea48fc47987bd102e200c4e085730a9a15f408d828b16c6040428e8547101232bc1ca8cc4820312542278cc5013602dcb4d85452dde2b8c06fd65b018d011639581230ab64b7a018c04b005e002c19e80152b0a23c447988f50f721f4491f80310212150c0808cb50136333405b8165022e0514279807703a6330c23680de80631cd419e84e519aa21ac29194772bbe045c16582dd15d606b4088820f2ced00562be83372b8656cc13a8799136a005413689dd2b41002e39a802f09ca01143a5903d00621ddc3d1857d0e22487c35181090a864b9c65a93a30b66483c2ad852909b6031c22183f300165dc4bba40318d06011439a802f0062024e0498c72819b0b44aef403180624a7c07e80f12b8631ac48795850e2a148c47788f11212231c40488750f7615c4632839309921d9c633854706da18bc27d840881270b44126816d2b2d0116341804b005e024c02287770d461e8c43580cd0312334a066d093118e270406385730aea151c0668cba82370c84199846102ae03c40ca82c91975024e19e857d2b8604242a19225196a1e8c18285b30ab6136c9db85ff0e4a4b24bb940458d0600bc2be80452b8604242a18cb50f4633849d185b30ab6136c66684430226330a022c0450126338466984130e2a148c08d4093808a00bc0498b6319aa104c273873500e22b8c0c0821d25b1024e022802f0e2a148c049841302374a7c07e9623009613940b980a7023605d619e8ffb2fde0c3c12c94490bb105ce01784e700e24a7c07e83370ee2012c19e857d09ca5b044da96c313ae1a6411f82a911220244a2481b9096e159c29b85a308b653ec35d40718096139428682ed00e2029c03f8ffb2fde117c0fc4071809606b4286929f066e1dc419e857d09ca5b044da96c3068a275c12488910122512425b8567022201c42d185a5025e4b1c202947503f1024e3d186a3241a424c4638428808b00bc2be804b066605dc974846102ae03c40b984e501260ccc0ab8461008a335465d8ae3090a1cd4ac282dd0ed1011607884610e2a01142358cc2808b) (q (ReplayFast.packedGroup 6 0x494aaa879f0026126a020c041162e1c4456240418e1e1c5456540138016043409280130022188c1d1808106b6030c0204031802a240c230809900ea046c01880d702a257ec4ba819d01de0334a3d944b0de103be005810d011205b407e812102890336002803103160054b30800b021a035c23081512bf602644ba807502365c9cb6286a30666004c45b80cd28f60d3418a80c32896126437682132549033600289032bf625d40ce96610e5e0ccc96e830b02ea40ec13480cd018e14bc58940d7800a00c408d807501320054481846100160434b3083330ee209dc434929f08261a142ca80d701fa027c00f80ef2f265c9c4ba95e113a609b4089819d04260c541a6812c81df001417587452fe21af40954031800a046c03a8099002a240c230800b021a598419995fb2f265c9c4ba8391033a048cb62815100625e9c184830b0456027c2ab82250102030c4aa403182a60b2c481846106660d34080803102da03f409084b501de247c116416d86660eb4052822a82a7240c19984d125ba0d6c185854e82a300140d5412384ee4a7c209859501fa027c0528085111d04060028125020202040a2899d01e22c0456b8ac7164215d4acd411b80ea0054481800b021a30cc2e18309023501d600280990e5e0054481800b021a598428e853f00ea048c13b95fb2d8a553c4ba819d28f6033416595de819b0014afd826915ae03345634123800a002c08680152cc214fc09186a32d8a054a096c26913ce2b1a091c01508c259843428413013e002c086809909fa1dc427c85892a6901d6005810d002a240c619830900ea046e08d822480eb026400a8c330cd60c3417a84610016043429f84f909fe140c27e801100fe050c0618499254a01d4a8e8ea70b9e107204cc0151206002c086809901f603f40918005002a04b4b3086a301320544b62890308c2002c0868333024a188c43085170716054c0ac807300ce0e9403684992bf605cc1cf8e8f27b21b1406381ed041608bc0c841518016043407d80fd1206170c0914099800a0054b30812d2d8a1a8c481846100160434199853f02a657ec0a880c3093202642ab801f044a03f42598309254a055c6198553037a022428d945102e505ae002926a82a3001400a812d2cc21a8cb62800b021a14fc0a995fb08c20ccc009812502da030c24c92a502be054409f81570aaa154c2ac851b00e60e940b993d90d8a05ac0f6820b069a08bc379417382e6267413f97870dd905ce002817282d74f6412d886282a3240cb3084610a7e0e2c19992dd06b20c2c186817502a1057e092813d00ce055c2aa8d8c82a34a9429f81431d1e0544063816b02bd05d6371822e82bf1bb421e815e82e72b5c563885f162505b6005810d002a04b4b3086a30a7e118417a807f01861264747983b01a6036c732416b8dba19840afd4f706ed054e48184612cc21e84a9f8112825b001400a84610016043413b8869253e104c07e80a50c46128409695550a2e035c329806702a504b6002801504ee1184005810d08264a7c07e80a50c46128409f813d2bf604b406b865302a75c943608efb23da036c841412d84ee1184005810d08264a7c07e80a50c461284b30834510d225340618075036a3a3c1c38377018d04aeb92900b1f6205748414123803e046e0618098822700141c584a101ae194c84291ef237a031c1d983cb23b25dac77e4111a05a40dc3b0903a82030e8c04087e481ff3d8487f80d3205903ee407833302ae054c3fd886081bf00146048d332e161e5a02ad2932fd10106a21807480630ccc2aa84b31176082200ac3330016043400a853d0b1615f45ec8177244a118440785b3024a0154103803100da0184bf885170a26158c15781fb2f2616f430e808b1e56061424d80c70f320dac81d403180aa0054005810d0b1615f429e85b302ee04945ec80410f461b840dd8031048601cc0fd40718b6624943d140558016043400a8333244a11842be81570b1614f42d9804100aa24945ec86e909861a8c29e80c300e20b2c09d804b01860e7c06f875f01eb40dc4c880c68127059c0498f4081bf5624049c167111a60243d840718d4601c404991030ec644fa049c7610ebe4402038d14d22121d948a14055802a01042be800b021a162c29e8c80809b059c05b8f4680971a8c43588f91ee10106005810d002a05dc199857d101e118491292e917b2162c29e95b30dee1a143b880110016043424d841d0c460e8c040808b0812121c10b40158016043400a80410f4a04644bb804b06661a8cb3c82312aea216404f939b0bfe188cbe0822480975ba400e4045800a30a466f8cbf18de15d4a9d4041800a0054005810d040e0ccc0228bbd0d361a3c4b183352ef60104300809f04fa5e54ae187290dfe08940d7800502ce012c625975d1831012e0b3893c808b001400a8917040e0ccc6148cbf1992104423680b7177a1a6c34789630e0e5594bbd817f0d4a5eecbca8c6f049a1cdc3c988ef102e4a7c0788270802b00141999225002a1a8cb6287a522c1005694f80fd08260294078800b021a21a4022869b0e0e059c00a82cb005f5c640174045800a118407f8bce803b0014bf04015800a0054bca801c80770014a5d401d800a269c0798bf3177e0c6400e4015805e49244198014805f00143db96b717e5005600296fb2f6a03cc56380b502d6) (ReplayFast.packedGroup 6 0x1a44d886e50dae10acbb8930100aa04fc098851680ab001406b95ab2f2a4432018c03b0062274c37187a88063570c01d84872c4600bc1c7800b021a1e0cb088729070e12c437d86e900aa00c427b896d0a2900c6002800b021a570c01d84870e521bec02a802f2c220e1c37486c70e0e588c1c7929f0026139c209842b2ee24c0428b8127026200c202ac03b005e570cb0883870dd2121c39486fb0ca21e0c3839623071e4a7c07e801309ce104c005810d027e04cc0f98055014e01cc51e4055800a1b1c209809b09ce0cdc2c4877108565b0c04894f700aa582c018d7950061015603a8099018e11ccc28402fa53e03f4ae1803b0026104c19b858900160434017826d2b425844a7d80690c46029c9bd89d70dca1062017c00b021a14fc209929f01fa588c01d84870026139c19b87710f521b8c37486dd0c9218fc46789d3019a008c37d86ff0c464dec11280bf011e0c542698243005e5fa434880d31ead011606d91388077002c086803b008a02cc0898135028204ec02a85832dd212ac9128cb52aea256c18185ff27360e34af5842d0a2d044e059800b021a0154071c1092dd232d429c957501c625ea080c17f018e40ea071d2d1028a51bc0508556816700ec005810d01c6015408480b30a7e060a077c00516ce235c66f404580160434077804500aa03fe2c18109095632d429c895b10b213440a38125014d0156071803b00390116005810d0a7e004c077808702920334071803b03220154084817b2c9241340b3804481df038c01d8013001604340778539000a5b14351812b21263c14bca80cd0232033c0d880c31f7d03be00280e30076002c086814b029a049c08497950255038e01d87a480ab001406686a32d8a42d48258167020100ee009800b021a162419b929f0826570c07780e3027e04c401d826d2c2253ec0c4816880774a7c071813b027e570c07784670826026c00984e7066e01543d496e10e0e0b2c01d80ff02e6031cbf4818527aa4a4a02ac7a9253e038c09d813f0596570c07784670826026c00984e7066e16243b896c3011e00ec07f82f7055a044c0a986e70e0e01540b94113800a031c3778af481ff0bb407b80fb82ce265207bc0c702e900ee165812d00760bb407d40e381de570c94f800b021a038c13695a10bf203dc09e812f0245038eae180ef08ce104c04d929f2c46004c273833701ee01dc09787a90d8e03fc06680892de6065c03280672ee25b84071861b04325fa207fd29f01ee04f407e96230026139c20983370ee201fc00f808f02264a7c07b813d2b8603bc233902d220643ecb1d910081ef0014ae180ef08ce004c273800b021a05ac0a5812709ee5e540fe80ff093203da0b5c00b021a004c94f80fd01de570c233962309ce104c2c4877102660be406680ff1ab613fca7b8091003e01cc74582c52fd205ac81e40ff800a031c9d68af481df104c94f80fd2c46570c00983370b121dc4005810d0a7e03bc13695a12c2253ec84c80690c46029c00f842b13ae023c0d181310276145c206839308ca1b6c07f41a381de1624ae1826d066e104c94f80fd00160434b0894fb00d2188c00980a7085606540978087019a41347fe815d1f0903be005810d0a7e4a7c07e96232b86004c20983370b121dc43d480ef0276064c1c983a3014e007c21583450122023c206850508ca1b8407fc0ff073e06760b3819ba60e40da07fc005059630a465f8cc9016e10ec2088bcf08ba0aa4121886518de068440f8737054903be3d486c70762104c04d929f01fa588cae1801309ce0cdc2c4800b021a0d6c050808d068a065403b812f010e03340cb80e30dce03fa071c0cd0f06059c00280ef209240548208347106620e492487d10f6e2114071419782023d3a0cac4132c464a7c07e835b012214fcae185890ee2052c9fa8193881614842044191819a06440b3902c832300145b38c2919ba4b64573418fab4209b419b85890026002c08682812aea5844a7d8387031301a44d885172ee24bea0c1d14722c61d648a8417fa29a3aec1ec914282ef110ca404175800a30d44d48c7c81f700146688cb301f631ba0b9c03b01de0d1c41a88391006205c3e8817302a611944c880e307b20f448894173800a2dcc61a85d315e900ee0028cd119662664573402f805e00ea0b6c387259a23f20a9c71d0322054c4c983cb2369054e1eb91a8825b0014614871519a104ae00286a30711048eb0887290df60eac28b411b8c7e0fb41fc85172aea508c3a187288153021c0544113800a0334bca81f505724c62080c00516ce2d1461440fb8a5e55ba07bc71d032246241e8916881df0014bef40d7a72e1062066c005104e30a416e8ae6806343fc7b0803108aa43f204cc0050076030c03a802f05b622bc6204075800a00c403a80cd05b603cc04c8c40819b00145e78cbf013302d423f8f6680eb001465982db186900c60029105213643fc87d8eab07962112009c0151206002c08683330026081c19d84cf2bf6554c33d809f0aae01d4130809900621b649628ad1045a03ec13d831481330cec10492c901324b141774099ac8a1e8418a82fb253d01d600a80132aa6491cafd8333099e0cec10389030016043429e853f027e062c94f87a1062a00c410f825a806317042e480f680270054481846100160434018853d0b1615f45ec81770b66))))) (q (q (q (ReplayFast.packedGroup 6 0x1be007801700de0d2412e80d706360bf20fac3f9007a0e3a0f6c3cd107e18c40d94005800a5c920eec00513d1074e00282d88397001442641c1800a5faa0dfc0052d8906ee00297948373001459941b7800a30220dac0051a9106ce0028532836300145df41af800a31f20d5c00518dd068e0028ca6833b001467b419b800a33420cbc00519ad06560028cde8327001465f4191800a32ca0c7c00519b906260028c5883070014630417f800a2e720bdc005170d05d60028b7e82e700145b3416d800a2e6a0b5c005171d056e0028b18829300145634133800a2ae2096c005155104ae0028ad682470014573411b800a2c8208cc0051625044e0028b008223001458f4101800a2bd207fc005091d03ee0028d3081c7001458540dd800a301a06bc005179d02fe0028d1e8167001469e40b1800a312a055c0051a0502a60028cee813300146734093800a30d203ac00517b901ce0028b7280e3001462f857d00262d1c0058c5b0b1614f42d9800f0f3a01c46318c5500e60c8c05540738e6e57ec60d407180d2598461540698682003a032c00b021901562a3814a809715f4947800e80631dcc3ba8022805f001449540178026002c1798017020e043412986fd101e027c052855700fe050a007c01d0afa002c086858b0a7a00c401780550e56003c255895b10b1003e007801d0afa002c0868bd90a7a162c2d980550dd2019443581670095019600e802f001604342c5853d00aa1cac40d800f0d4615f45ec85b30dd240ec063914d22860f3488d4031801e002c086801d005e038c351853d0b1615f42d9818b00622f6400980550e561ba437096c11036030c1808305048201ac9ea87e1030a159c063836b096201cc42a865480ab002c086801d001e14f42c5857d1901012e81a875f206d00c6005810d003a14f4018800f0b1615f42d9872b0f4500ee75d8f71019e40ea018c031003a15f4005810d17b2003c29e858b1b4616ca018c00f003a002c086853d0b1615f42d98bd9005e038c351881b00621b8401d8055059604c499d8157059e012c1cf81010ebe024a02ac6550042056c063403b803a15f4005810d17b214f42c585b300621b8401780e3001e00eca928301060a09149ed8167009500ee00e800b021a14f40a28105029615f45ec858b006200bc0c580132ee2053c99280ad0ace023c258803b05ee080c4c292fb133500ee007800b021a007407186a30a7a15f40c5801305da0ab4114810125260102018c01d005e002c086857d007500be007801d0016043429e858b0afa01c2010c06900e9003e00e929f001e04ec01895c3066e104c2be800b021a162c3b88bd90026588c99285670962008407e853d0f6a00bc1588445014e233c4e997f100ca584435d824301f602c2017c01d253e003c0978337082615f4005810d0b161dc45ec80132c464c942b384b10a7a1ed421596c3011e00bc1018055093501d622d918d23221d7490940698e0e22648c692010ec6464a02ac3e7133500be009800b021a00742c5853d0f6a4a7c007812f027610ac2098771066e15f45ec80312d86023c01785d50936004c2fe800b021a14f42be8bd907ce196c28b82b9048602c40b38110805f004c005810d003a162c29e87b5253e003c097813b0856104c3b88337006215f4b61808f2b865844a7d802f0077126c5ec402f8016043429e857d17b2004c1d883e70d76145c15c8243043202c40b388d8801f002c086801d0b1615f43b88bd90026104cb1193250ace12c4251809b253e03c429e87b52b860cdc232800f0c5e121c39485d50cd2111421589ed0bfa0e1c1f280bd0e9207ec098802f00760b6c16a8c1b0d5e304a01dc0a9121e1cdc81e8ecb019e3e0a017c03b00d231a41688c22801f00bc005810d003a162c29e87b5066e003c2ea84130afa002c086965317b100be00e84130afa0cdc009800b021a2f6400785d5088a5b0c047858b0a7a1ed42fe842b0cd24a7c01782cb0ee2588c99285670946026c07895c308ca064c32d850500aa00ec03a80990152243c39b903d1dfe033c7da40a98daa232c41e8167069502663af87531f5a3bdc067903c80eb059c039d07d260e421201dc069198a308c38a803a80d35d4466080dd19a500ee6348c2316c21cdcada8712801f0074ae18337082615f4005810d0b161dc45ec80132c464c942b384b100425844a7d800f253e15f4005810d17b2104cb11932501fa162c29e87b50ee21aec24d82b1014e061403680730a0a0e7c121803a801f0074ae1800b021a162c2be877117b2004c2099623264a159c25887290a7a16cc3c1802f066e1ed40708193258e10acb618505011e01541cf819d001e243c6658737016e3dca007c0690d56003c3ac915a80d332e45b08c690cea298a02acea1073e00ee0cd8167016100be00e857d001604342c58bd90a7a1ed40a5819509ee126a00ec00b021a00ec017803100aa0074b7495750cba0fe446d836901fd015601d802f0f4a00c6005810d253e104c24395c3027a04bc018826d031e046c0544031890e00c437189d30236048a018c487015205b2017c00b021a00bc02a803101c6007202ac03b0016043429f803100aa04240a6814502d2049c32482f680ab00c4017801c80631e94017c03b0026002c0868589066e4a7c20984872b8600bc018826d2b425844a7d83870ca2) (q (ReplayFast.packedGroup 6 0x7e400a4075830a0052039c6f9001d005600a858700e60ca403a80930016548c59580d901d62f62049c01500ea031c071858b0a7a0ac203ac073002a161c37c809b018e01d405996a1015101d603980c7002a0b34c2e82250fe901ce077804b032100560638015009601ca00ac075065201cc00a811301861e7c51a407580e60054194811301861e7c5768bd6802b01cc194857d002a33a403a82152d865b0493c8bdf0676587467a86a51376341203ac01519d201ccaa58b7500ea2f7c19d835d040e491c6828575031609e44bc8c3680eb005467496b70fce1ef43c68cf080e703bc0c8809300ea0cec063809903a602ac2ba809d00e6081c4bc409d859a19dc04e85750eee08943c088e510ba10cc05440ab81de06440638329002a02cc05580bb0b121e6c13b979d028601ca049c0ef0322031c1948015016602640498073015e02ac05d85890f365e740a140af85d202a2049c0ef0322031c0e98277015615d43e14015802a031c049825d03a5024e00a8093002a026406280af11ca231406388dd247a03bc0c884852afa5cc43c9810100ea516411040c581de064433a809f00e502be00a80c701321b1cae980ab02d2128424280af033a1c544c0906c802b031c07d80150d8e0314057938f0d460dac84480130d3d031606380c519c503ee07d80f78f3a012a00ac0f701f61e740778cab0cea00545ae40f7831603dc088954b018e048c3389731022e2f52091c0c703165cc45f081178676081c9238279002504460778cab0ce232da07dc0c7207d03de11386710ce62daa077c1bd018e0d04166800e815f598402580ef018e01cc0e9825d015e0644bda831901ee272c41992f500e902be06381d301f602ac2ba879111ba492491e81632d6e1e5405788c900e903ee20f80c71aea03ec05940ef818e048c47787e3106a045c0e9831f2f6a5adc0c88075067604442c0814328b207fc07741438656074c12e821502020664bf34111818e5adc03a809d03a6097408882252a8a238c47285d101de206440381ad0a8a040208bc0c702461f8c0b08117106a23bc0a1890b0f2616d408641238246492441992532666050eae180c72ce230e4bda9661196d048eae192532666031cb4d8cf2822302ac0e986772ba503ee2508485206500569c7801481df031c0778c65035e03ec2308c75022231fc1af8c77176a1acc4d540fb969a03ec63f8111818a31da07dc0ef18ca06bc1af8c7706862ed2077c341009606ba071c74b21ee40f204fc9032cc20c9c009800b1fb6041c37e82f1021a027c8e28557003e24340a184cb02bd037e05b80e3016206040bd40dd847e01c205dc0b3017603747ed80131fb6003c037c79b089a01bc1ac40dd817602ccbeb821e819b06c416880f2817708c40d180bb05ea1cdc3c988ef11e623d4931923f270606dc05a8165022e005c0bf966125ba5fcc1008309030608dc94e81a12e220a7205dc1a30176033417881c50e6e037a066c0130236060c0bf818101760ca4b3097c30d4606fc85540bb8236068c16b822f05ee1e948864097812e0c52059c1690176078c17882f5069e01c405981b50e22004cb3097c303821a8c85540b383c603340ec87370f2623bc40b80bb05ea044417880712b864a7c00980b301e2485c0b640bb8176037407780fb2706063a07dc0cd03b2059c166816305c201c2077c0b701f502ee07780bb01f503be0778122814b17b40524123846603340ec879511e623d4931923f04760594360829b220d03be1198004819b0334077800e819b048c06640ef81de0cac19c835102470bac0f140ef8f424822003c5690aa615540ca85830b0e066c0c9800f0456001c083809b032e471400e870f01de005c05281230bda147429f819108fe0dbc31d96e711a103be2c380ee841f0b9c066420b8416084c107821b1db908fe38887151a8108f68a486cb229508e611c823d30d62c1211ec6730ce22a9211cc0bf155619dc5914231801e08be16f819484571bf400742298c2650fa113cceb0cea2dda112c0930e2202aa110c737035d087e7ed800e83db12f40f6421d8c9a263c329421b84260ef477942138416083c1e983bb1dbd083e1eb83d50c81082e4f990b307b20f0c8e342058aaa52fa101d3bb0a760e3a0fcc1f9105a0f246d641f9905a07e41e583b31dbd07e676a83bf234102e656f8ae115d202e455741c390c22f62087c10f13fd02fe05f81c3271e01c20e1c0bf037a02fc66081c30376348cb308d150ae654ecafd8c8a838702fc66081c319162cac6918d1b2a96598407887d91a29070e68d895d10421efc27a96611a2906f61a0804a8377162c29e847083570f9c1d541738aee1502096c2f1267904a635b89f10385044e3cf955080df1e6c0b983290b121e6c454867d0f1619a4c2e84e7244a0bac209929f0856026cbb8961101e204ec0de86c500de04cc089812d06ce038a037cf5700de0884b5f80cf025105ce2c4954b027e002c2d9858b021904a605a8e6481af0a0c114406f816202ec079401d80de007416f81ba803b007416580cd84a2002c083832f2ce23f6c08694a13002049cb2482c5028614fca6b406f859601bc066812305ae06ac128800b020e0cbc16986fd25ce4a3c7ed810d025260042aa8553024e029428d8067028501be03781bb0356005c0b9825d06920bf4191955b2ac5) (ReplayFast.packedGroup 6 0xac09190ab0002428c09c84bf1f8a404c06d80d5019e428478b8f4d08865f6c04f8107001d04e600090a3035e1d7c44390a5269e0fc40cd81972142184423c90a90dba02ca091c3930002428c2ff809b097206bc443934f0336182c3088619214a42a484a83f103ca507a04dc6fb01362302015c01b213a000485190ad0eb2429400ec3f10161006e1c980012146006c85684e9280e21443ae888b213604340d78517097a04c47e2401b80020e4c03b836d08121874202801b092e00ac02990a307ea00740e386470a3201f485587c50f921bec9a7888b0046048ca90819b035e425430884b9215222b4394866306620ae49be41238002428c27284eb0e9a3f6417682bd201d0076000839300ee0db4204861d2146506c32690ab09764fcc423888b0245006e000839300ee0db4204802b00a6428c00d8841108e212c9a7888b0f9a501c03e90ad038e187400e864d262242ac25d8123835e1d8c27284eb21365ad415a8fd8803b00041c9807706da1024851934f280e42b430e81c7080a014c36f86e52152429c30885e70cae066c27284eb1fb24bbc84a8171039e077c84d86f52619006e000839300ee0db420490a327e642ac202801b038e082c00e409b9fb61ca200ec5f30002428c326941b0b9242b4274940710a2222c0d784b92c223f6c391401b8002428c9f990ab072601dc1b68409080a00ac029807d0f8a4d3ca0390ad00361274857841f033a068c2f384b927ee429a00dc00121461b7c37290a9214e18442f3819b0a4606b2000c01b214a026c00083fd07c60fbc746909f213a014c2f0802b003a151c4e887c7110a067420f85e10c161f2c45a82ab0365024e9f69094803b026c00083fd1d1a006c85281db21364a4c0e383e3213e14fc09c810d20263f6406784f11e9a4fec85640018136151c04d8001213e0fac091400182aa4274850801b0726024c94c815b00023c5c0a0813d2136007404f9491278d00060c4801b214a109c0b192bd294642a4229800082c7006c0c481b704d1056e0b1815500360e4c04981890016056a0c4c0870135058e29f809a82ab026c1fb81239d1a02c606890a08137006c852809b2142058c09180b08137062484e809b088610fc00d90a5041e427c0b68e8d027a0552107c09b0312427421f843707ea53dc10783a707b9083e0c4909d013610fc22181548313006c852819302a602c6746909f0282062204dc09b1d1a050400d90a5016242740a9909f03130b1ca4d40b181363a340a0909b003642949e787612155026e00d90a502da064c091909f213a4284ad890ab003642943a982168037006c84f82131d1a100404d80b12142050c84e8543022102c6107809b84263a3404d8141213602c43748359003902c61098e8d29b6026e1098e8d013607c40de409b84263a34200801b213e42840a1909d279e42ac9f58fc50222426c14982670a72062404d80b084270344850801b213e0fec0af909d29e64faca37941d262d083e2d690ae81a3036c809401b87d2508474680d1214205ec00d83df21390346a1082151d19006e0e393c31fb20fa4a10821303ce425410790ad00361fe43ef82a31d1a05ec068909d1e9a4fac2eb89d91f89085e94890ac842b53747a680cf2025084e9ea81f2841f0fa494840d183e20344746420b8dd242ba0f2c1e503ce0262103c57d001621c408642038bea51d2089c51707ce044a0dec1bd0276552c0db420190c221c20ffc1f920c241dc0a8905483f307e40b28191209d07e682f815320a507de438855510c254e453c41f58b1616dc9d583e72e1107662c594b507c2081428941d38aee0a120e5d1bd23fe05448ec41c58b1608142768112838744548928151227d07068898165221d06f602581b780d206d617582e7001d02968688151219d01a603480a5026b52a407140a5814a0bda034c0a500d204ec17b8fdb065a001c0ab40a585e2027c09a813b282e598494f94910d4606fc9e38f7103ee40ea034c13b028201761a0822b00d2002c94794a900ba15542a980e3238a02920d9c3b10c7906be1d881b2835b0ec41be41a387620de20cec3b106f5066e1d8839c83330ec41cb419787620e6200ac3cf0029065631c801483270f4400a4191879a005203dc07b002901e603c8014831f11fc00a418588e600520c1c52f002905fe245801482f70f2c00a417587aa00520b6c3c5002905ae1e1801482cb0f0400a4163877a00520b0c3bb0029057e1dc801482a70edc00a4151876a00520a1c3b3002904b61ec801482470f5c00a411787a60052000c3bd0001044e29e81c280e75a1c039409d87fe027202bc057045103b628480ec822317d40fa41018062085a07fc3c7002903ee332856681df102404c8491293102de05a80b7156903ae09680e381de0bc496e8fdb02a20cbc37e810701de0bc41848291085e0cec9cb950b1fb6083cbb896710d8e02ecc00980b01c64bb4051801501f606e407580b50e6e3e4207dc0ef0676083c36380bb01c60cbc08382f106120a4438396850ad2556cc2c40ef859a041cb428fdb02ce001a075c17506de05aa071c25f0361031e9c980c7047903662dc8202818f4e4c36686cf22a5031610e80aa815f18940fe40ab82a6103400a40a9802a194c0a9409d83e21cf204dc3950029000607f81cb10de0004b2b40998816082c00a4093880e))) (q (ReplayFast.packedGroup 6 0x2a202ecfdb0162139c4e980f30372087c02e813305ea5984afd979303620334b6a40b19fb6004a055c945001a137a051d11f225e057c75f409d9d66057c8894093838607040a98191224501be00b849880bb0604000401780ba125c04982cd002e027cb30806f005d024e02e8017092e124c049809f06525f0cb30806f000206fc35180df1ee2030c9b89373272a06f42c94093813e03aa02ec497000e0194007853f020e0172003c007001d005e04980168137087c3d240938cd657f43248493010e0bd405180652cc207f4917853f112d005e24b8016812304f4bbc407d80fa3e2c7ca81531f5101f603e8f8703223e5a03ec15102ca3e32029ce8102a239fa027d3092e223eaa021c975004100b67cc8fb302a63e3a015d80b0041009e095919702310076048801c802f005c09a800e800f3f6c003928e803b10e420e401b803605d407f8eac80373ac400a9110801700040b7800b0036071c0f881e7004e00ac021816b002a44b400e90d1221e17cc30b94f32a1244bc78c91290dd24a142e3804f224e35442f4802d0cae22943f6873310e5010e01381831d363abc75e85cd0eaa3ab475f8ebb0bea53cca8486e9250a397c75c85c700863adc027c4411085010e30c805f02de17a401686570fda48ec0ef8733035100ae013800102de18742e5802b1d363abc75b805f0c3205442f48ead29e6542472f8eb9005a195c3f6923b03be06a437a82990e9100ae30e816b002a443c9d986e9225d009e0138eb102d64482013c16102ea3aba00dc1bd003605d40b591210e7a44ba00dceaf02c2006a00ed12b0eaa44b2005c61f00160f7c1d5801d02ea0054888873d223d007675680ff00373ac439e8ebe8017187c00081c703e2079c0058e9b00363ab407f80350bde3ac4a6e8e65003a192c2df85f10be63adc75d802526de3ae2012c16f0c26015c32b87f70ffa1c2ca57401d83e21ba475f401ba7fa1b1c00d8eb1003a0a0475b87f11cca009475c82031d7d009622b861300ae08d445f401d8036187c14b8f0880374ff4a7994dd2a121b9472f8e651d723adc016927b00ad002e0f38175002a002c00d90cf21a61ba49fe401b838e002c00a8175000205bc00d91110c3e1ba4942911b0eaa447432585f1222e1704a6e81e7030600747b181c705e60bb496291190486184c02b82350cae1ff43858baa803b187c374864b0b824a140c5987305ea0bb43a6850504aa1dfa00dc0010052187c0b793fd0bea080c36386e90dc644dc89a86130cae17a400d8043071a107c3f88f6700ae1fdc45c87ef10f619e40c386f50eee1c2412e87252271006e78d80c9052e3d9a005c01502ea447c89e94f329ba3c7c0648f7480030004851801d1d1a002c096817502d6005485290a1213e427430f820b2765002e005801d1d1a0004851804f00a2014c7ec9095213e006c84d9315214a1d64049401b803a3a34028909500a6427c316804f1fb2000485187630eba42ac98e90ac8017002c852801b213e0f94850801d01a23a3200dc01d00363a32005c01d0002428c31787650eb2426c856809b00560004851875f21561d6485687652136026c857800b003a3a3401383db213a07b44e88fc50f8e0a1c44282c32026429c0128f17021a033c1d1937b1e99009e00090a30ebe42ac3ac90ad0eca426c04d930f1fb218a437d862f0016007474680ab28023f1401380e500fa1f143ed94250239026e00e8e8d0036427a015c1c70055024e1d790ac803b027400e83f9214a000405890a2803b027400090a301260fb400e90a48127427400580ef2142027400090a3213e100c09c81232152114c0cc884f110a050404990ab0eaa179485690af13de429a049d09f0002027407784030272002c85081232152114c0cc88511116026c049909a813717cc005809d0002428c3ae81af215a12e404d4141810e0272091c09d010e427c000809d01de100c09c909d001642848519493214e048c85587630eaa179484d90ad1082513c9a7909500be066a091c0ef0002027409184028273000485186150c22186485690a9212a07a4a27909b0ec642ac091d41f215d03be00090a3013a0ffc85280b18282024c04ec001214602c484f8165214a0584850820b0002428c058909f02c242840b290a5215e03bc04e909a81df000485180b1213e05948528151213a17d4966875d215902c61d580012146187c31490a50eb242b204cc5bd0755024e04381bc805721f4949401d810e06f40a0401b8002428c0b58001214600ac04981c7003613942758fd925de42540e794292135006e04981c70056006c84e839300ee00048518123003a429404c92930ebe124497789f72155007600d801d2139024e00d909d0002428c04990ab01620fc43af90a48127006c84e80ef0002024c0158077286a052a077c0012f8a024e015801b213a014c1c98077000202c41f890a50272182c0aa80ef1f8a009c03e87c524764d3c04993e503350556058801b213a0fc48528001292a428a049c299057a024a09cc0012146429409c81418eca426a09cc0012146048c2758fd909ca50a401541238056006c84e805300ee00048518123213604e41f88765214904e685783930002428c85080990bea04e4428888b035e1d8c25c809b215504e60cd81970c22186422a90a9212a3d3436e9456824742bc029801b213a) (q (ReplayFast.packedGroup 6 0x428400285f50be6191c2de85db038e00341d5829729d2032400d8051003a014c7bd8fa11aa63cb200ed0e121e63a8c00a90ef25220072029c0571dd6460c6cf801523ee4a448f44051a1ca46bc02b8f8880371fdc3f7818700361fdc3f7818700a246148708ec523063dec7fb80150cae08d42dd917d2522461a028c2651dda3e8c0679070801b17dc03890a1000a17d42f981c700a21fdc3f7800d2221014600280710bea191c0e38025a1fe4444869912102a2017c45193ed22624dd47f582992276140cb5a401d8eae43d200dd1b122cd00660699110801b00d487f94e52271002e2fa864700160064006801b003a4f54051401d9d523d7c067902a803700340058024801b006400586470c8a126c20f849f000a17dc2fa85f30b7a176c2d6800d03d20eac05290d4801b16b40e3801b001a3d6c81280cf1d49003600694e9003a398c73c815d1cdd007600a8f59019e4082006c5ad00a600347ac80cf1d3d006e2d681c727aa0e7c0068ead02d6443a00cc6450c8e127c2de82970032006c00e85ad00a203ac75940518c8a191c24f801d0b5a006400581e921a90076005801d004b07a486e401d8c8e17d42de82970145006e2de8647052e002c2fa801b21ce07a4051401b80321914323849f0bea26e200cc5bd0c8e0a5c2fa8019221e191c2f985f50a3a16f414b8019000a006c02c816b00a1006e00585f503d2433a00cc5bd0c8e0a5c00586450936107c00285f70bea17cc2ed81c702a200340f490df0ec643b2006c0150a3a007402c400b8c8a191c24f80050bea17cc2de81c7004a16b40058019052e00348a1912b02a2446a006c5f10bea126c24f8579011a06842f9800d00c2006c060400d8b7a0a5c24d85f70bea003403c801502d61d8c8b240798b7a0a5c20f85db003a01463b18ec0803b054425d8e910d863b0a006c5f5093e16b42de829700a617c424d8579011a17dc07f800d1da63a4c76e803529ca1fb491d88a3290639d411996b0801b16f414b849f0b4a16b424d841f0bee17d42f885f30b7e01e402880d5001a3c8c85b919f003a539405f87ed2476228c9ba9001237202ac076400d8b7a0a5c2fb815f21763c94a7287ed0fe648ec42493430c12473c7e68613001a534c801405380a63a0c409815f20bd014e029801502d6413a00cc647004a062c322849f0b5a126c2bc80050bee17d42f985bf0b7a071c00c8f71013a025479c8e61002a3cfa04ec3ab0139025604a8e691ea63e2c7be807900a2057c06a94e51f2a3c2c3f6983f003a48ec28293751f59025604a80150ec63dda04ac7631ccd016607c80f2803319142f985f10c8e127c01280190016068400d401980161914323849f004a16b400285f70bea17cc2de85db038e4e6447c801900ae1fdc3f78059012a03bc06f82db030e00d4aae40958342001432286470b7a23a202cc3ab12ad006600c83ab29d2052a005c6450c8e127c01285ad00150066894911902a24502005c6470c8a00140d0800b018617cc02c80050bee17d42f885f30c8a191c2de81f30756027435f888d06520d44327830b12ea08b400c8673016a07aa012c1a10c8a191c0029343004a0334b2080c2811b02540468450819b16f43238025052e19149a1849f0be217cc3c481710936107c00285f70bea176c0e3810d22c2036c0668ecd1e063b6474c8ee30cae00d4a7287ed0fe648ec0ef8849020e520a06dc0ef225e447c886826502a200d40c380db0fe604f442486091f91043603b8079019a04348e0815f23c9043602885db021a45b485c91a729ca1fb491d937527da470c14c8974821b01440b8815f23c645ec86086130cae53943f687f3247621cc42481a7020f0dfc38682be804b191c32293430be217cc00285f70bea176c0e3810d023200947818f051e023b640838e98804b01e40679093211e422c012901c823339b47c28faf1f263efc0af87571f3a4a447e0410da68617c42f985f70bea176c0778f7522b2447c8b0915d020f00d401240ff9d8e45a40af917081f303e476b81511dc103e60b58015234503ce8db91d102be3bd206fd0fb21fa0544880409d9ed23d8c0a88f6480374d0c3d185d506024ac2005c33b06a24d0c958400583e201c42fb85f50be6191c0e38001000a444489c801b2262034c9e18feb001604fc7e3400b898203e2002c0050bee191c2fa81f100160274a6e839e800b191432381070c8a191c07980ff2732037c002915c820f16b424f40ffa9ba079c9a1824281e707c42fa864701e616b405140f38c8a191c24f409d8016027489140eb82be448a072ce651cf6057473840df8b7a590a06dc7a3228d034e758815f224102fe2d5894080e3191432380df00e2063c05f407181a617c42fa84650c8a037c059857912da17dc2f985b10002036c0f8911b21f604f4132829300e1036e2fa80d3205e036c75640d38c8e050c0bd80ff0c8a037c0c285f70be616f406980e50001034e0bd83ab052e39940698e7a81cb44ac757912303e207a409b90fd21a23fa4132829b00e2324cc1c82e481bf191c0bf40d182ba401a066cf0123ba057c8df4097812e159a064d0a12eb600d476840b184720062054c5530aaa4e04288405d9fb6568402e879b001d01760f1805d016256844e9833b066e3f6cb3095fb00ca133c96e929f2f2603a4034813f01fa0d84311849f08ce) (ReplayFast.packedGroup 6 0x3c82059c111017e00f4063906101660024b7985571f2e03060ae90048167031c062811100ae015405f81bd01020fcc03d80b3012e24d409781270f5a0a4c8ec8fcf018243aa063c765018b044402a80bf007a472c0628fcd025e029404b83f32506030a062c05700aa02fc08891cb007a06f407896eb00f624d4061c76123a1030613181c930f902fe01e806707c20222008c5170c3a015c0fd40098012004404440bd80824aca005c0570016009426240a38016009447e402b875654e4015402d815212ac09780a2800f00b400340bb81ee001a05cc0bf000d02d60fa80068167076400340af840e001a055c727000d02a6c388006814b29e400340a383a6001a050c551000d027e1508006813b06ec003409b81b2001a04bc205000d025643880068097012c00340918e2e001a046c0e1000d022e395800680ff11c4003407b926e001a03cc74f000d01d612a800680e7552c003406fa9ce001a036d38f000d01ae5ec800680d354940034061aa4e001a02fd53d000d017699d800680b34eec00340578b16001a02ac53d000d014e2bb8006809b1e7c00340498b66001a022c57d000d01062bc8006807700ec88981931d6500ee09681911d5900c647f8006804f001c2af8559003216cc2b285630e2e02fc00b801302ae0564018830d0ee20c4c9c79225009a009a009c013000d00c618692dd000e1dc42af8559003216cc2b28563017e005c3d1402faefa136200cc0070b5a081a000c001003225c200dc933291900660e481d51d35001e003801b00a60064b3086a2803300bc00d80532cc20062017c01b000e0ca49b9801b002a014cb3082f505d606fc35180691d7500a60969124803f0ca400f402780ca00fc0068209004704bc048401580ca005401496610046005403b8053037e1a8c01d4023804600bc29f9661002a001c029807b001e0524013811a805f0ca426780c2805352a404f80e28047005402980232cc2027c0718029037e1a8c022802e805301bc24e40238f5e02841948893292211842c3801500ee014cb3094a901fa155c1b0814b0b86035c0df86a300023fbc01d9143005201ac036899d21b258f4895401580ee014c19495272a9615f401f8013040e4e3cb30806501fa2f642d6879f0b4a1a8c02a8023069a0bd4006849108860d8403d873d002a010403a80cf00da3dc2006c6a3264a5b0c34f849b011e0032011c07700ca15f45ec82070b5a01542d2879f2a4e552c01f80132cc24e3c02983290296047c0928557003e023c34f86a3007e4c9403b849b001a0c3419d951d0d8200ec25880ed0a0e199c02483910046067c2048621000202bc0188040809301dc2de92ed26320014a628041000200c60ea8970801b08242b383110092003428883e507420f6c3028030801b25d404580310e921c04006405580ca0baca0440538652014c3bb8357067201540b486c70175015610380538f3a0154061879d00a60156119833b00ba1e747ed879b2bf60154349809f01d101563cd879d0b124b74b30807305ea426494f96a9036e04fc06240538f3a1e6c059826b03ba5ec200fc7af2922224c05080e7003e0494032402d896629e200ec01d005a01343d1800f0a7e049c02a8113010e527ca0a404d85d61e8a016c7a1003b003c29f812702d2007417581f500a9007600781690a7e16dc00781690a7e049c00e83e514f21554438401d8d8205a4061800f0a7e162c0f0812702e607d4100814b017a0acc17384e30d421a8c05c8041009a2ad2007c00f2bf6006a007c07900ae0074093858b0a7a16ac029805912a254cc53c938f096603dc00780731b5205dc24d806103fe029c03f97f1011a00b4020819501b900b602f802d02ca0342046c1ff011a072c3b19008811b3fe40ae8f7e80a714f402940618ca60bb4002806080f3081c904801a80bf46dc8e8815323fd015e02b95950036482402bc05f0a7a015c02f853d2bba006a030c0250496192a02fc12700be018403c814a803306fc00c407985d602a45ec801a80e345cc088916480c3018419c805925b9018604d81270389017e093805312a2016617681bc80a7049c0da814a804b194c00292cc803b009402c8b2b003a014a02cc04b0049014e012938f0d4500960298025024e006c17589e5282a0cac11193d500b1014e91a801a804b009435194fb2c221e0c00d879b0166127c94286bb018d0096012805300af0bac00d4015a06a39ec00a902e80a70094029816900360ce4aff81150d45014e01281270a72014c9ea85172a661d0c3a2855300b2015c195801a80a700940938257058a1d0c3a2853900a654cc2a9805700b314e43a1810f27365df40494057915205f40b44053824e14e44a8814a804b54f402982e7004a1a8a029c0530a7a5022029c53d024e07da028d6f1137e0c2c3d1866702f100962bd8870803b4eec29a858b024e0bacc3893d3029618a40d54013a71e004a00dc007001d0066061826b1ee1003604b80fa800f0b34a5480e3013e059c003400b8ca6192c002c0710bea191c005800503d24f5400c40058bee01c400590a1000a17d42f885f30c8a191c2de81c7001a46048d691f521e200d4a7287ed2476006c1d582971f3e4b1c029401b800a01c400585f1001a46042f991f50bee42840e385f5235a00d4a7287ed2476191c012400d8c8a4b1c2fb80710016)))) (q (q (ReplayFast.packedGroup 5 0x1c00881ff018201f2003c62f03f201f4003819102ba3ffa003c15d2005000e0018039006e0172001c00900aa139404483e707fe001c09780172342472c7e784bd006606bc44488850fae06b42f78035217a533c12e8002802f139402a81bd001204bc00b80230eca467a011c4e500aa06f4004812f002e049c04480230eca3f3402890e90c1a074402d94d5217601543b091d100da533a02dc0330bc21fcc3f78849116606b40d984c10eb647448e991d527ee4df48e686c9239d014602a812f09ca06f400480170eca4bbc0f74017a2ca45c48b981ed1f95001e02a808907fe0f9c0de8147000e540c00b9171018e45ca01ac035234217ac8ec40358bc2177c8d1401780e201dc8e5400780aa02241ff83e7037a42c40048055011200d400385bd016a0f9c28b8017004606f4028805b22e2437c0e6875f22f24fdc8ba942321be18347fa85db05324f04963923b22ee22c4037400780aa0f9c0038085014a158c05a8517037a051c00b805700f60ffc011871f293e083415c809b0c0a1e1c34f89490f45026e144878480b701541f3809b00b61d94874405b80aa02d41f38007010a02942b18517037a051c00480230e3e527c15d820d00e2016c15c409b83ae176c02a80b507ce145c00b800900460684306809b0eca0a6480193c1258e01c491d91cf27ee22c48e6806f8d9206ca028c0510111016e3c7878480a30f9c1ff9124806b01541f38007010a029425885630a2e005c00483ff004606f403780512342472c8b990050bde00d402d90eb0e3e527c15d820d287a01de3b191d880b7072402d829b00ee534c0d2861304661b048eb40778fee1fbc0c394e504ba1ca48ec405180aa02d41f38517002e002401181bd00ee014404d91710ebe45e405d88c0813702942588517258a075c3b291cf01362b643b086c923a24fdc8e6409b9242400a028c055016a0f9c0038085014a12c42b185610aaa145c00b80570012008c0de82990e8a0404108809b00e24fdca1e872900a20cf4360409b8bc645948b88ff521be00d40e693c10ebe1fdc8bc87ef2a1e1ca203bc05507ce001c04280a50962158c28b8009004606f438f949f05760834a1e8071018e45c2038c765018501be02a83e707fe06f4858402380ae01540298059095625644ad948900460222004c05700aa002402c89592969002601e80090c0601bc04d4009817e00f403b8071202e02cc004818d0aae05747ee40b380ae015405f811100e242f485d807b126a1d7c85f407180ae015405f836d037a02cc8b88071018a01ec49a80c78ebe45e2062c36d00aa02fc0de807122e2410c01e96f3022e3de48b781770196) (q (ReplayFast.packedGroup 4 0x414992951d01da0082016c02d00aa052c092814d01ce0d82016d57500aa052c093814d2932008428493b7008e25d41c840278ab201ac1838026805302bc026804a802f5dfc98882f1002d0096012802d02d600a2016ceaf02ca3ad200cc0b900320122015c09f00c9009689f8eb302da448a011c03b01e9005e943980a800f000c1c9805500ae010404680050956256c05480790316001a004c0870102015400495fb02150026afd805500060e4c19d800924a1003e04380030726015402b83ff012e144c288812702050016007800480230bd40de400580aa000c1c980a3000a024a007c12100c604bc04f805d014e126a004c9470149001e02b85570a1202f2002c055007a0e3c9418111001e000c1c9897506d20082001c05700aa000c0418087001e0014004808b0096001c17a8111071e4a0c0214009800a000c043808300aa0e341c580990059001e02c805f0956126c21b8090800b001404f8003000e002402580870106015c02a82f50156051c2ab8507031602f424d40098012021c02b80550276012c03f802a8013021c02a8057095652240978316800f000c0028055010e024a002c003000a02ac02540058006021c002864b0c3e009402a81f1224644b43ae90fc8007001c001809e800f00240de805500c65fc40338081001e) (ReplayFast.packedGroup 3 0x18940308029007e02b40a7841b099e1b02002c09f00aa000c014800f029a009c02b8061007e4c94a8e4003813a00540018029000a015400a83290026011401480072d860184047977100e604bcb60801109a201b404e8003004e015c04380090216250c19d8219016e013a004c09d0052007409380088007000c1c9805500ae014c03684ab139e02a409784dc802b006401080450652004cb60801501c90086010813100e5006602a80a1004600b402a8145008201ac02b80a1086e00642838024805b04240108041012a0d3c03580550142008c0bb8068804301b4016805502960534013809d00ae1a8c030802b0026))) (q (ReplayFast.packedGroup 2 0x32002c10500e500060018029001e01540a6810500060154003861d0c4200a404e80a1000a006c00780170026531400040078026000c00280290c9a17dc2e08055001e052c0938129013a028400d80170e92000600080b0800b00a4050809d000a004c34f40058026000c01480a100aa003c0a680050962) (q (ReplayFast.packedGroup 1 0x27402a800100a601b402c84ab07ca0fc401780310df601d2000c0030052003c002800105d60bc4050809d00aa015c0228061065200ac0578013069a) (ReplayFast.packedGroup 0 0x960194001802900020154051800b012e007c24d40018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37920 : (runProg 6 (evenMask 217) (s37920,get4 s37920 0) p37920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h24 h60 h63 h64 h76 h78 h79 h80 h88 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,Z7355,(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z4532,Z7821,(R u29 Z1044 29)⟩,⟨Z1864,Z5572,Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z6520,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3719,(R (R Z7473 u64 64) u80 80),(R u76 Z176 76)⟩,⟨Z1345,Z4675,Z1345,Z1345⟩,⟨Z2044,Z5670,Z2044,Z2044⟩,⟨Z2764,(R Z6784 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z489 76),Z4266,(R (R Z7636 u24 24) u88 88),(R u76 Z489 76)⟩,⟨(R u93 Z1484 93),Z5385,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2224,Z5779,Z2224,Z2224⟩,⟨(R u113 Z2933 113),(R Z6877 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z894,Z4407,Z7707,Z894⟩,⟨Z1749,Z5479,Z1749,Z1749⟩,⟨(R u109 Z2361 109),Z6184,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3183 u61 61),Z7125,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R Z7413 u80 80),(R u65 Z32 65)⟩,⟨(R Z1119 u24 24),Z4564,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1930,Z5599,Z1930,Z1930⟩,⟨(R u113 Z2605 113),Z6584,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3761,(R (R Z7504 u24 24) u88 88),(R u78 Z282 78)⟩,⟨Z1374,Z5316,Z1374,Z1374⟩,⟨(R Z2082 u72 72),Z5694,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2785,Z6809,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z542 76),Z4306,(R (R Z7652 u24 24) u88 88),(R u76 Z542 76)⟩,⟨(R u29 Z1507 29),Z5410,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2244,Z5809,Z2244,Z2244⟩,⟨Z2991,Z6983,Z2991,Z2991⟩⟩,⟨⟨Z936,(R Z4440 u103 103),Z7735,Z936⟩,⟨Z1799,Z5509,Z1799,Z1799⟩,⟨Z2466,Z6264,Z2466,Z2466⟩,⟨(R (R Z3311 u124 124) u127 127),Z7148,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R Z7434 u80 80),(R u65 Z67 65)⟩,⟨(R Z1196 u88 88),Z4602,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1962,Z5620,Z1962,Z1962⟩,⟨Z2661,(R Z6652 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3826,(R Z7538 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1408,Z5343,Z1408,Z1408⟩,⟨Z2156,Z5721,Z2156,Z2156⟩,⟨(R (R Z2837 u103 103) u127 127),Z6829,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4340 u103 103),(R (R Z7669 u24 24) u88 88),(R u76 Z611 76)⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨Z2279,Z5848,Z2279,Z2279⟩,⟨(R u63 Z3018 63),(R Z7076 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z985,Z4475,(R Z7767 u64 64),Z985⟩,⟨Z1826,Z5528,Z1826,Z1826⟩,⟨(R u113 Z2508 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,(R Z7172 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R Z7455 u80 80),(R u65 Z115 65)⟩,⟨Z1316,(R Z4631 u103 103),Z1316,Z1316⟩,⟨(R Z2002 u47 47),Z5645,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2719 113),(R Z6733 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u24 24),Z3875,Z7580,(R (R u8 Z377 8) u24 24)⟩,⟨(R Z1434 u12 12),(R Z5365 u103 103),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2187,Z5748,Z2187,Z2187⟩,⟨Z2874,Z6853,Z2874,Z2874⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),Z4376,(R (R (R Z7686 u24 24) u64 64) u88 88),(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2322 109),Z6020,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3067 60),(R (R Z7107 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z1018,Z4508,Z7792,Z1018⟩,⟨Z1848,Z5549,Z1848,Z1848⟩,⟨(R u49 Z2525 49),(R (R Z6456 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,(R (R Z7320 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,Z7377,(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z4538,Z7828,(R u93 Z1076 93)⟩,⟨Z1868,Z5579,Z1868,Z1868⟩,⟨(R u49 Z2576 49),Z6536,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3726,(R Z7480 u80 80),(R Z190 u72 72)⟩,⟨Z1352,Z4688,Z1352,Z1352⟩,⟨(R u8 Z2048 8),Z5675,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2772,(R (R Z6792 u64 64) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4276,(R (R Z7640 u24 24) u88 88),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u93 Z1489 93),(R Z5391 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2231,(R Z5790 u103 103),Z2231,Z2231⟩,⟨(R u60 Z2947 60),(R (R Z6889 u24 24) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z908,Z4416,Z7712,Z908⟩,⟨Z1759,(R Z5484 u103 103),Z1759,Z1759⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6200,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3205,Z7129,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R Z7420 u80 80),(R u1 Z38 1)⟩,⟨Z1141,Z4571,Z1141,Z1141⟩,⟨Z1941,Z5603,Z1941,Z1941⟩,⟨(R u113 Z2615 113),(R Z6600 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,Z3765,(R (R Z7508 u24 24) u88 88),Z292⟩,⟨Z1388,Z5322,Z1388,Z1388⟩,⟨(R u45 Z2090 45),Z5703,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u63 Z2792 63),(R Z6817 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z554,Z4320,(R (R Z7656 u24 24) u88 88),Z554⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5420,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u60 Z2250 60),(R Z5821 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2996 u124 124),(R Z7053 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z960,Z4447,Z7741,Z960⟩,⟨(R Z1813 u103 103),(R Z5513 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2473,Z6284,Z2473,Z2473⟩,⟨(R (R Z3315 u124 124) u127 127),Z7152,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R Z7439 u80 80),(R u65 Z71 65)⟩,⟨Z1200,Z4607,Z1200,Z1200⟩,⟨Z1969,(R Z5626 u103 103),Z1969,Z1969⟩,⟨Z2673,Z6668,Z2673,Z2673⟩⟩,⟨⟨(R u8 Z354 8),Z3831,(R Z7565 u64 64),(R u8 Z354 8)⟩,⟨Z1412,Z5348,Z1412,Z1412⟩,⟨Z2160,(R Z5727 u103 103),Z2160,Z2160⟩,⟨Z2841,Z6833,Z2841,Z2841⟩⟩,⟨⟨(R u76 Z615 76),Z4348,(R (R Z7673 u24 24) u88 88),(R u76 Z615 76)⟩,⟨(R (R (R Z1630 u24 24) u31 31) u64 64),Z5441,(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R (R Z1630 u24 24) u31 31) u64 64)⟩,⟨(R Z2289 u124 124),Z5864,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7080 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z991,(R Z4483 u103 103),(R Z7775 u64 64),Z991⟩,⟨Z1830,(R Z5534 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2512 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3355,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3686,(R Z7461 u80 80),(R u65 Z125 65)⟩,⟨Z1327,(R Z4636 u103 103),Z1327,Z1327⟩,⟨Z2032,(R Z5655 u103 103),Z2032,Z2032⟩,⟨Z2734,Z6741,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3879,Z7598,(R u65 Z440 65)⟩,⟨Z1444,Z5369,Z1444,Z1444⟩,⟨Z2197,Z5757,Z2197,Z2197⟩,⟨Z2883,Z6858,Z2883,Z2883⟩⟩,⟨⟨(R u15 (R u8 Z786 8) 15),Z4384,Z7690,(R u15 (R u8 Z786 8) 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2329,(R (R Z6056 u24 24) u88 88),Z2329,Z2329⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7111 u24 24) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z1025,Z4516,Z7799,Z1025⟩,⟨Z1852,Z5554,Z1852,Z1852⟩,⟨(R u49 Z2529 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R (R Z7334 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R Z7398 u80 80),(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),Z4547,(R Z7839 u64 64),(R u93 Z1088 93)⟩,⟨(R u45 Z1873 45),Z5589,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2587 49),Z6552,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R Z7486 u80 80),(R u65 Z227 65)⟩,⟨Z1356,Z4702,Z1356,Z1356⟩,⟨Z2067,(R Z5681 u103 103),Z2067,Z2067⟩,⟨Z2776,Z6797,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z502 78),(R Z4283 u103 103),(R (R Z7644 u24 24) u88 88),(R u78 Z502 78)⟩,⟨(R u93 Z1495 93),Z5397,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2236,Z5796,Z2236,Z2236⟩,⟨(R u60 Z2959 60),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z924,Z4427,Z7720,Z924⟩,⟨Z1763,Z5490,Z1763,Z1763⟩,⟨Z2446,Z6224,Z2446,Z2446⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7135,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R (R (R Z7425 u24 24) u80 80) u88 88),(R u1 Z43 1)⟩,⟨Z1146,Z4584,Z1146,Z1146⟩,⟨Z1947,Z5610,Z1947,Z1947⟩,⟨(R u60 Z2633 60),Z6620,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3793,Z7513,(R u15 (R u8 Z302 8) 15)⟩,⟨Z1394,Z5330,Z1394,Z1394⟩,⟨(R u109 Z2121 109),Z5711,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z2801 63),(R (R Z6821 u24 24) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4327,(R (R Z7660 u24 24) u88 88),(R u76 Z594 76)⟩,⟨(R u93 Z1533 93),Z5425,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2259 60),(R Z5828 u103 103),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7068 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z969,Z4452,Z7745,Z969⟩,⟨Z1818,Z5519,Z1818,Z1818⟩,⟨(R Z2483 u80 80),(R Z6312 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3319,Z7159,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R Z7445 u80 80),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z4616,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z5632,Z1975,Z1975⟩,⟨(R Z2678 u124 124),(R Z6688 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3859,(R (R Z7569 u24 24) u88 88),(R u8 Z360 8)⟩,⟨(R u60 Z1417 60),Z5354,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2176,Z5733,Z2176,Z2176⟩,⟨(R (R Z2864 u24 24) u64 64),Z6840,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z715 78),Z4355,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u78 Z715 78)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5446 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z5988,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨(R Z3051 u127 127),Z7086,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z998,Z4492,Z7779,Z998⟩,⟨Z1834,Z5538,Z1834,Z1834⟩,⟨(R u113 Z2516 113),Z6424,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,(R Z7271 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R Z7465 u80 80),(R u65 Z129 65)⟩,⟨Z1331,Z4652,Z1331,Z1331⟩,⟨Z2036,Z5659,Z2036,Z2036⟩,⟨Z2748,(R (R Z6767 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨Z459,Z3883,Z7607,Z459⟩,⟨(R u76 Z1451 76),Z5375,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2209,(R Z5764 u103 103),Z2209,Z2209⟩,⟨(R Z2891 u88 88),(R Z6862 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4390 u103 103),Z7698,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1727,Z5467,Z1727,Z1727⟩,⟨(R u45 Z2334 45),Z6084,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7115 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1035,(R Z4522 u103 103),Z7806,Z1035⟩,⟨Z1856,(R Z5560 u103 103),Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,(R (R Z7341 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R Z7405 u80 80),(R u65 Z28 65)⟩,⟨Z1114,(R Z4558 u103 103),(R Z7845 u64 64),Z1114⟩,⟨(R u109 Z1906 109),Z5593,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),(R Z6568 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3756,Z7495,(R Z244 u77 77)⟩,⟨Z1360,Z4715,Z1360,Z1360⟩,⟨(R (R Z2078 u72 72) u103 103),Z5688,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2781,(R Z6805 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z525 15),Z4294,(R (R Z7648 u24 24) u88 88),(R u15 Z525 15)⟩,⟨(R u29 Z1501 29),Z5403,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2240,Z5802,Z2240,Z2240⟩,⟨Z2978,(R (R Z6973 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z931,Z4434,Z7730,Z931⟩,⟨Z1787,Z5497,Z1787,Z1787⟩,⟨(R Z2457 u47 47),(R (R Z6248 u24 24) u88 88),(R Z2457 u47 47),(R Z2457 u47 47)⟩,⟨Z3304,Z7142,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R (R (R Z7430 u24 24) u80 80) u88 88),(R u65 Z63 65)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4595,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z1954,Z5615,Z1954,Z1954⟩,⟨Z2647,Z6636,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z310 8),Z3811,(R Z7530 u64 64),(R u8 Z310 8)⟩,⟨Z1401,Z5335,Z1401,Z1401⟩,⟨Z2136,(R Z5717 u103 103),Z2136,Z2136⟩,⟨Z2820,(R (R Z6825 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u76 Z601 76),Z4336,(R (R Z7664 u24 24) u88 88),(R u76 Z601 76)⟩,⟨(R u93 Z1580 93),Z5432,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u76 Z2272 76),Z5839,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u60 Z3009 60),(R Z7072 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z980,Z4463,Z7752,Z980⟩,⟨Z1822,(R Z5524 u103 103),Z1822,Z1822⟩,⟨(R Z2487 u80 80),(R Z6332 u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3331,Z7167,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3671,(R Z7451 u80 80),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R Z4625 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1996,Z5638,Z1996,Z1996⟩,⟨(R u49 Z2693 49),Z6704,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z368 8),Z3866,(R (R Z7575 u24 24) u88 88),(R u8 Z368 8)⟩,⟨Z1424,Z5359,Z1424,Z1424⟩,⟨Z2183,Z5739,Z2183,Z2183⟩,⟨Z2868,(R Z6847 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4364,(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5450,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2316 109),Z6004,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3060 60),Z7097,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z1005,Z4498,Z7784,Z1005⟩,⟨Z1838,Z5544,Z1838,Z1838⟩,⟨(R u113 Z2521 113),Z6440,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R (R Z7308 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3713,(R Z7469 u80 80),(R u8 Z154 8)⟩,⟨Z1336,Z4660,Z1336,Z1336⟩,⟨(R u8 Z2040 8),Z5665,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2755,(R Z6780 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R Z483 u12 12),Z4254,(R Z7631 u64 64),(R Z483 u12 12)⟩,⟨(R u29 Z1469 29),Z5380,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2218,Z5770,Z2218,Z2218⟩,⟨(R Z2916 u61 61),(R Z6868 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4396,Z7702,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R Z5473 u103 103),Z1734,Z1734⟩,⟨(R u109 Z2357 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7119,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z1039,Z4527,Z7815,Z1039⟩,⟨Z1860,Z5566,Z1860,Z1860⟩,⟨(R u113 Z2553 113),Z6504,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3503,Z7347,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,Z7363,(R u1 Z5 1)⟩,⟨(R u29 Z1056 29),Z4534,(R Z7822 u64 64),(R u29 Z1056 29)⟩,⟨Z1865,Z5573,Z1865,Z1865⟩,⟨(R u113 Z2558 113),Z6524,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3721,(R Z7475 u80 80),(R u76 Z181 76)⟩,⟨Z1347,Z4679,Z1347,Z1347⟩,⟨(R u8 Z2045 8),(R Z5672 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2768,(R Z6786 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u78 Z491 78),Z4268,(R (R Z7637 u24 24) u88 88),(R u78 Z491 78)⟩,⟨(R u93 Z1485 93),Z5386,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2225,Z5781,Z2225,Z2225⟩,⟨(R u113 Z2934 113),(R Z6880 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z901,Z4408,Z7708,Z901⟩,⟨Z1752,(R Z5481 u103 103),Z1752,Z1752⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6188 u24 24) u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3195,Z7126,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R Z7415 u80 80),(R u65 Z34 65)⟩,⟨(R Z1121 u24 24),Z4566,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1934,(R Z5600 u103 103),Z1934,Z1934⟩,⟨(R u113 Z2612 113),Z6588,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z3762,(R (R Z7505 u24 24) u88 88),Z283⟩,⟨Z1380,Z5317,Z1380,Z1380⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨Z2786,Z6810,Z2786,Z2786⟩⟩,⟨⟨(R u76 Z546 76),Z4314,(R (R Z7653 u24 24) u88 88),(R u76 Z546 76)⟩,⟨(R u29 Z1509 29),Z5413,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2245 60),Z5812,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2993 u124 124),Z6994,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z941,Z4442,Z7738,Z941⟩,⟨Z1800,Z5510,Z1800,Z1800⟩,⟨Z2467,Z6268,Z2467,Z2467⟩,⟨(R (R Z3312 u124 124) u127 127),Z7149,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7435 u80 80),(R u65 Z68 65)⟩,⟨(R Z1197 u88 88),Z4603,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1963,Z5621,Z1963,Z1963⟩,⟨Z2664,Z6656,Z2664,Z2664⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3827,Z7549,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1409,(R Z5344 u103 103),Z1409,Z1409⟩,⟨Z2157,Z5723,Z2157,Z2157⟩,⟨(R (R Z2838 u103 103) u127 127),Z6830,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4342,(R (R Z7670 u24 24) u88 88),(R (R u76 Z612 76) u80 80)⟩,⟨(R (R Z1627 u24 24) u31 31),Z5437,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u76 Z2281 76),Z5853,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3041,(R Z7077 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z986,Z4476,(R Z7768 u64 64),Z986⟩,⟨Z1827,Z5530,Z1827,Z1827⟩,⟨(R u113 Z2509 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3341,(R (R (R Z7190 u24 24) u80 80) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R Z7457 u80 80),(R u65 Z116 65)⟩,⟨Z1321,(R Z4632 u103 103),Z1321,Z1321⟩,⟨(R Z2003 u47 47),Z5648,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u113 Z2720 113),Z6735,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u24 24),Z3876,Z7582,(R (R u8 Z379 8) u24 24)⟩,⟨Z1440,Z5366,Z1440,Z1440⟩,⟨Z2188,(R Z5753 u103 103),Z2188,Z2188⟩,⟨Z2877,(R Z6855 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),Z4378,(R (R (R Z7687 u24 24) u64 64) u88 88),(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5457,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2323 109),Z6024,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3068 60),(R (R Z7108 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z1019,Z4513,(R Z7793 u64 64),Z1019⟩,⟨Z1849,(R Z5551 u103 103),Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R (R Z6460 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,Z7323,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7384,(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z4539,Z7830,(R u93 Z1077 93)⟩,⟨Z1869,Z5582,Z1869,Z1869⟩,⟨(R u49 Z2578 49),Z6540,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,Z3729,(R (R Z7482 u64 64) u80 80),Z194⟩,⟨Z1353,Z4694,Z1353,Z1353⟩,⟨(R u8 Z2049 8),Z5676,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2773,Z6793,Z2773,Z2773⟩⟩,⟨⟨(R u76 Z499 76),Z4277,(R (R Z7641 u24 24) u88 88),(R u76 Z499 76)⟩,⟨(R u93 Z1490 93),(R Z5392 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2232,(R Z5791 u103 103),Z2232,Z2232⟩,⟨(R u60 Z2950 60),Z6894,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z920,Z4422,Z7713,Z920⟩,⟨Z1760,(R Z5486 u103 103),Z1760,Z1760⟩,⟨(R u109 Z2409 109),Z6208,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3207,Z7130,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R (R Z7422 u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),Z4575,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z5604,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6604,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3767,(R (R Z7509 u24 24) u88 88),(R u78 Z293 78)⟩,⟨Z1390,Z5323,Z1390,Z1390⟩,⟨(R u109 Z2110 109),Z5708,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 Z2795 63),(R (R Z6818 u24 24) u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z558,Z4322,(R (R Z7657 u24 24) u88 88),Z558⟩,⟨(R u93 Z1530 93),Z5421,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2253,(R Z5823 u103 103),Z2253,Z2253⟩,⟨Z2997,(R (R Z7056 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z962,Z4448,Z7742,Z962⟩,⟨(R Z1814 u103 103),Z5514,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2475,Z6288,Z2475,Z2475⟩,⟨(R Z3316 u124 124),Z7155,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R Z7441 u80 80),Z88⟩,⟨Z1254,Z4608,Z1254,Z1254⟩,⟨Z1971,(R Z5627 u103 103),Z1971,Z1971⟩,⟨(R Z2675 u124 124),(R Z6672 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z355 8),Z3832,(R Z7566 u64 64),(R u8 Z355 8)⟩,⟨Z1413,Z5350,Z1413,Z1413⟩,⟨Z2161,(R Z5728 u103 103),Z2161,Z2161⟩,⟨Z2843,Z6837,Z2843,Z2843⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4351,(R (R Z7674 u24 24) u88 88),(R (R u76 Z616 76) u80 80)⟩,⟨(R (R (R Z1631 u24 24) u31 31) u64 64),Z5443,(R (R (R Z1631 u24 24) u31 31) u64 64),(R (R (R Z1631 u24 24) u31 31) u64 64)⟩,⟨(R u45 Z2298 45),Z5964,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7081 u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z992,Z4486,Z7776,Z992⟩,⟨Z1831,Z5535,Z1831,Z1831⟩,⟨(R u113 Z2513 113),Z6408,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,Z7239,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R Z7462 u80 80),(R u65 Z126 65)⟩,⟨Z1328,(R Z4643 u103 103),Z1328,Z1328⟩,⟨Z2033,Z5656,Z2033,Z2033⟩,⟨Z2736,Z6746,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7599,(R u65 Z441 65)⟩,⟨(R u76 Z1445 76),Z5371,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2198,Z5759,Z2198,Z2198⟩,⟨Z2887,Z6859,Z2887,Z2887⟩⟩,⟨⟨(R u15 Z787 15),Z4386,Z7691,(R u15 Z787 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2330 45),Z6060,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7112 u24 24) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z1029,Z4518,Z7801,Z1029⟩,⟨Z1853,Z5555,Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3467,(R (R Z7335 u24 24) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R (R (R Z7399 u24 24) u80 80) u88 88),(R u65 Z25 65)⟩,⟨Z1091,Z4548,Z7840,Z1091⟩,⟨(R u45 Z1885 45),(R Z5590 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2588 49),Z6556,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R (R Z7487 u64 64) u80 80),(R u65 Z232 65)⟩,⟨Z1357,Z4703,Z1357,Z1357⟩,⟨Z2068,(R Z5683 u103 103),Z2068,Z2068⟩,⟨Z2777,Z6799,Z2777,Z2777⟩⟩,⟨⟨(R u78 Z503 78),(R Z4284 u103 103),(R (R Z7645 u24 24) u88 88),(R u78 Z503 78)⟩,⟨(R u93 Z1497 93),Z5398,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2237,Z5797,Z2237,Z2237⟩,⟨(R u60 Z2961 60),(R Z6935 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z926,Z4428,Z7721,Z926⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨Z2448,(R Z6232 u64 64),Z2448,Z2448⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R Z7136 u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R (R (R Z7426 u24 24) u80 80) u88 88),(R u1 Z44 1)⟩,⟨Z1148,(R Z4591 u103 103),Z1148,Z1148⟩,⟨Z1948,Z5611,Z1948,Z1948⟩,⟨(R u60 Z2639 60),Z6624,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3794,Z7516,(R u15 (R u8 Z305 8) 15)⟩,⟨Z1395,Z5331,Z1395,Z1395⟩,⟨(R u109 Z2122 109),Z5712,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z2807 63),(R (R Z6822 u24 24) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4331,(R (R Z7661 u24 24) u88 88),(R u76 Z595 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5426,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R Z2264 u12 12),(R Z5830 u103 103),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u60 Z3003 60),(R Z7069 u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z970,Z4454,(R Z7747 u64 64),Z970⟩,⟨Z1819,Z5521,Z1819,Z1819⟩,⟨(R Z2484 u80 80),(R Z6316 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3320,Z7160,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R Z7446 u80 80),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),(R Z4622 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,Z5633,Z1983,Z1983⟩,⟨(R Z2679 u124 124),Z6692,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z362 8),Z3860,(R (R Z7570 u24 24) u88 88),(R u8 Z362 8)⟩,⟨Z1418,(R Z5355 u103 103),Z1418,Z1418⟩,⟨Z2177,Z5734,Z2177,Z2177⟩,⟨(R (R Z2865 u24 24) u64 64),Z6841,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4356,(R (R Z7678 u24 24) u88 88),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1654 u88 88),Z5447,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2313 109),Z5992,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3054 60),Z7088,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z999,Z4494,Z7780,Z999⟩,⟨Z1835,Z5540,Z1835,Z1835⟩,⟨(R u113 Z2517 113),Z6428,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3399,(R (R (R Z7295 u24 24) u80 80) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R Z7466 u80 80),(R u65 Z130 65)⟩,⟨Z1332,Z4655,Z1332,Z1332⟩,⟨(R u8 Z2037 8),Z5661,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2749,Z6770,Z2749,Z2749⟩⟩,⟨⟨Z469,Z3884,Z7609,Z469⟩,⟨(R u76 Z1453 76),Z5376,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R Z2210 u47 47),(R Z5766 u103 103),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2892 u88 88),Z6863,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4391 u103 103),Z7699,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,Z5468,Z1729,Z1729⟩,⟨(R u45 Z2335 45),Z6092,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7116 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4523 u103 103),Z7808,(R Z1036 u88 88)⟩,⟨Z1857,(R Z5561 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2550 113),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3570,(R Z7408 u80 80),(R u65 Z29 65)⟩,⟨(R Z1116 u24 24),(R Z4559 u103 103),Z7849,(R Z1116 u24 24)⟩,⟨(R u109 Z1917 109),Z5594,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2602 113),Z6572,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z3758,(R (R Z7501 u24 24) u88 88),Z247⟩,⟨Z1368,Z4716,Z1368,Z1368⟩,⟨(R (R Z2079 u72 72) u103 103),Z5689,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2782,(R (R Z6806 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u15 Z531 15),Z4295,(R (R Z7649 u24 24) u88 88),(R u15 Z531 15)⟩,⟨(R u29 Z1502 29),Z5404,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2241,Z5803,Z2241,Z2241⟩,⟨Z2979,(R (R Z6974 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z932,Z4435,(R Z7731 u64 64),Z932⟩,⟨Z1788,Z5499,Z1788,Z1788⟩,⟨(R (R Z2458 u47 47) u64 64),Z6252,(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,⟨Z3305,Z7143,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R (R (R Z7431 u24 24) u80 80) u88 88),(R u65 Z64 65)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4596,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z1957,(R Z5617 u103 103),Z1957,Z1957⟩,⟨(R u60 Z2648 60),Z6640,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u15 Z320 15),Z3823,Z7532,(R u15 Z320 15)⟩,⟨Z1404,Z5338,Z1404,Z1404⟩,⟨Z2150,Z5718,Z2150,Z2150⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6826 u24 24) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4337 u103 103),(R (R Z7665 u24 24) u88 88),(R u76 Z605 76)⟩,⟨(R u93 Z1581 93),Z5433,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2273,Z5841,Z2273,Z2273⟩,⟨(R u63 Z3011 63),(R Z7073 u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z981,Z4464,(R Z7753 u64 64),Z981⟩,⟨Z1823,Z5525,Z1823,Z1823⟩,⟨(R u49 Z2505 49),(R Z6336 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,Z7168,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3672,(R (R Z7452 u64 64) u80 80),(R u1 Z102 1)⟩,⟨Z1304,(R Z4627 u103 103),Z1304,Z1304⟩,⟨(R Z1998 u47 47),Z5639,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u113 Z2708 113),(R Z6708 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z371 8),Z3868,(R (R Z7576 u24 24) u88 88),(R u8 Z371 8)⟩,⟨(R u60 Z1426 60),Z5361,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2184,Z5741,Z2184,Z2184⟩,⟨Z2869,Z6848,Z2869,Z2869⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4370,(R (R Z7683 u24 24) u88 88),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5452,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2318 109),Z6008,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3061 60),Z7100,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z1009,Z4499,Z7787,Z1009⟩,⟨Z1845,Z5545,Z1845,Z1845⟩,⟨Z2522,Z6444,Z2522,Z2522⟩,⟨Z3422,Z7309,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3715,(R Z7470 u80 80),(R u8 Z160 8)⟩,⟨Z1341,Z4666,Z1341,Z1341⟩,⟨Z2041,Z5666,Z2041,Z2041⟩,⟨Z2759,(R (R (R Z6781 u24 24) u80 80) u88 88),Z2759,Z2759⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4258,(R (R Z7633 u24 24) u88 88),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1470 29),(R Z5382 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2220,Z5772,Z2220,Z2220⟩,⟨(R u113 Z2921 113),Z6870,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4402,(R Z7704 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5474,Z1735,Z1735⟩,⟨(R u109 Z2358 109),Z6136,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7120,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z1040 u88 88),Z4528,(R Z7816 u64 64),(R Z1040 u88 88)⟩,⟨Z1861,Z5567,Z1861,Z1861⟩,⟨(R u113 Z2554 113),Z6508,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3505,Z7350,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z7364,(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),Z4535,Z7824,(R u29 Z1057 29)⟩,⟨Z1866,Z5575,Z1866,Z1866⟩,⟨Z2574,Z6528,Z2574,Z2574⟩⟩,⟨⟨(R u76 Z182 76),Z3722,(R Z7476 u80 80),(R u76 Z182 76)⟩,⟨Z1348,Z4680,Z1348,Z1348⟩,⟨(R u8 Z2046 8),Z5673,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2769,(R Z6787 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4270,(R (R Z7638 u24 24) u88 88),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u93 Z1486 93),Z5388,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2229,Z5784,Z2229,Z2229⟩,⟨(R u113 Z2939 113),(R Z6882 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z906,Z4414,Z7709,Z906⟩,⟨Z1753,(R Z5482 u103 103),Z1753,Z1753⟩,⟨(R u109 Z2363 109),Z6192,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3197,(R Z7127 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R Z7416 u80 80),(R u1 Z36 1)⟩,⟨Z1131,Z4567,Z1131,Z1131⟩,⟨Z1936,Z5601,Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z6592,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3763,(R (R Z7506 u24 24) u88 88),(R u78 Z290 78)⟩,⟨(R Z1382 u31 31),Z5318,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2084 45),Z5698,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6811,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z547 76),Z4316,(R (R Z7654 u24 24) u88 88),(R u76 Z547 76)⟩,⟨(R u93 Z1527 93),Z5418,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2247,(R Z5817 u103 103),Z2247,Z2247⟩,⟨(R Z2994 u124 124),Z7002,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z957,Z4443,Z7739,Z957⟩,⟨Z1811,Z5511,Z1811,Z1811⟩,⟨Z2469,Z6272,Z2469,Z2469⟩,⟨(R (R Z3313 u124 124) u127 127),Z7150,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R Z7437 u80 80),(R u65 Z69 65)⟩,⟨(R Z1198 u88 88),Z4604,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1966,Z5623,Z1966,Z1966⟩,⟨Z2667,Z6660,Z2667,Z2667⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3829,(R Z7551 u64 64),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1410,Z5345,Z1410,Z1410⟩,⟨Z2158,(R Z5725 u103 103),Z2158,Z2158⟩,⟨(R (R Z2839 u103 103) u127 127),Z6831,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4343,(R (R Z7671 u24 24) u88 88),(R (R u76 Z613 76) u80 80)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5438,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u76 Z2283 76),Z5855,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3045,(R Z7078 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z988,Z4480,Z7769,Z988⟩,⟨Z1828,Z5532,Z1828,Z1828⟩,⟨(R u113 Z2510 113),Z6384,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R (R Z7203 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R Z7459 u80 80),(R u65 Z117 65)⟩,⟨Z1322,(R Z4634 u103 103),Z1322,Z1322⟩,⟨Z2030,Z5653,Z2030,Z2030⟩,⟨(R u113 Z2726 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,Z7589,(R u1 Z408 1)⟩,⟨Z1441,Z5367,Z1441,Z1441⟩,⟨Z2189,Z5754,Z2189,Z2189⟩,⟨Z2878,Z6856,Z2878,Z2878⟩⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z4381,Z7688,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2325 109),(R Z6028 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3072 60),(R (R Z7109 u24 24) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z1023,Z4514,(R Z7795 u64 64),Z1023⟩,⟨Z1850,Z5552,Z1850,Z1850⟩,⟨(R u49 Z2527 49),(R (R Z6464 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,Z7330,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,Z7393,(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z4540,(R Z7831 u64 64),(R u93 Z1082 93)⟩,⟨Z1870,Z5587,Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z6544,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R Z7484 u80 80),(R u65 Z221 65)⟩,⟨Z1354,Z4695,Z1354,Z1354⟩,⟨(R u8 Z2050 8),Z5678,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2774,(R (R Z6794 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u76 Z500 76),Z4278,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u76 Z500 76)⟩,⟨(R u93 Z1492 93),(R Z5393 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2233,(R Z5792 u103 103),Z2233,Z2233⟩,⟨Z2952,(R Z6932 u80 80),Z2952,Z2952⟩⟩,⟨⟨Z922,Z4424,Z7715,Z922⟩,⟨Z1761,Z5488,Z1761,Z1761⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6212,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3208,Z7131,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R (R (R Z7423 u24 24) u80 80) u88 88),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),Z4576,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,Z5606,Z1945,Z1945⟩,⟨(R u113 Z2617 113),Z6608,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3773,(R (R Z7510 u24 24) u88 88),(R Z296 u72 72)⟩,⟨Z1391,Z5325,Z1391,Z1391⟩,⟨(R u109 Z2115 109),(R Z5709 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z2796 63),(R (R Z6819 u24 24) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z564 u79 79),Z4324,(R (R Z7658 u24 24) u88 88),(R Z564 u79 79)⟩,⟨(R u93 Z1531 93),(R Z5423 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2254 60),(R Z5824 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2998 u124 124),Z7060,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z967,Z4450,Z7743,Z967⟩,⟨Z1815,Z5515,Z1815,Z1815⟩,⟨Z2478,(R Z6300 u80 80),Z2478,Z2478⟩,⟨Z3317,Z7156,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R (R Z7443 u64 64) u80 80),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),Z4614,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,(R Z5628 u103 103),Z1972,Z1972⟩,⟨(R Z2676 u124 124),Z6676,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u8 Z357 8),Z3835,(R (R Z7567 u24 24) u88 88),(R u8 Z357 8)⟩,⟨Z1414,Z5352,Z1414,Z1414⟩,⟨Z2162,(R Z5730 u103 103),Z2162,Z2162⟩,⟨Z2846,(R Z6838 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4352,(R (R Z7675 u24 24) u88 88),(R (R u76 Z617 76) u80 80)⟩,⟨Z1639,Z5444,Z1639,Z1639⟩,⟨(R u45 Z2299 45),Z5980,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3049 u124 124),(R (R Z7083 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z993,Z4487,Z7777,Z993⟩,⟨Z1832,Z5536,Z1832,Z1832⟩,⟨(R u113 Z2514 113),Z6412,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,Z7258,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,(R Z7463 u80 80),(R u65 Z127 65)⟩,⟨Z1329,(R Z4644 u103 103),Z1329,Z1329⟩,⟨(R u8 Z2034 8),Z5657,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2746,(R Z6747 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z447 65),Z3881,Z7602,(R u65 Z447 65)⟩,⟨(R u76 Z1447 76),Z5373,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2199,(R Z5762 u103 103),Z2199,Z2199⟩,⟨(R Z2889 u88 88),Z6860,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u8 Z797 8),Z4387,(R Z7696 u64 64),(R u8 Z797 8)⟩,⟨Z1712,(R Z5465 u103 103),Z1712,Z1712⟩,⟨(R u45 Z2331 45),Z6072,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7113 u24 24) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z1030,Z4519,Z7804,Z1030⟩,⟨Z1854,Z5557,Z1854,Z1854⟩,⟨(R u49 Z2531 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,(R (R Z7336 u24 24) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R Z7400 u80 80),(R u65 Z26 65)⟩,⟨Z1095,Z4555,(R Z7841 u64 64),Z1095⟩,⟨Z1894,Z5591,Z1894,Z1894⟩,⟨(R u49 Z2589 49),Z6560,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R (R Z7489 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1358,Z4704,Z1358,Z1358⟩,⟨Z2070,(R Z5685 u103 103),Z2070,Z2070⟩,⟨Z2778,Z6800,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z504 78),Z4288,(R (R Z7646 u24 24) u88 88),(R u78 Z504 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5399,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2238,Z5798,Z2238,Z2238⟩,⟨(R u60 Z2962 60),(R (R Z6945 u64 64) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z927,Z4431,Z7724,Z927⟩,⟨Z1770,Z5494,Z1770,Z1770⟩,⟨Z2453,(R Z6236 u80 80),Z2453,Z2453⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),Z7138,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R (R (R Z7427 u24 24) u80 80) u88 88),(R u1 Z45 1)⟩,⟨Z1167,(R Z4592 u103 103),Z1167,Z1167⟩,⟨Z1950,Z5612,Z1950,Z1950⟩,⟨(R u60 Z2645 60),(R Z6628 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3799,Z7519,(R u15 (R u8 Z308 8) 15)⟩,⟨Z1396,(R Z5332 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2128 109),Z5713,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2810,(R (R Z6823 u24 24) u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u76 Z599 76),Z4332,(R (R Z7662 u24 24) u88 88),(R u76 Z599 76)⟩,⟨(R u93 Z1535 93),Z5429,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2269,(R Z5833 u103 103),Z2269,Z2269⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z972,Z4455,Z7748,Z972⟩,⟨Z1820,Z5522,Z1820,Z1820⟩,⟨(R Z2485 u80 80),(R Z6320 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3323,Z7161,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R Z7447 u80 80),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),(R Z4623 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1984,Z5634,Z1984,Z1984⟩,⟨(R Z2680 u124 124),Z6696,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z364 8),Z3861,(R (R Z7571 u24 24) u88 88),(R u8 Z364 8)⟩,⟨(R u60 Z1420 60),Z5356,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2178,Z5736,Z2178,Z2178⟩,⟨(R (R Z2866 u24 24) u64 64),Z6842,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4362,(R (R Z7679 u24 24) u88 88),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R Z1655 u80 80),Z5448,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2314 109),Z5996,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3055 60),Z7093,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z1003,Z4495,(R Z7781 u64 64),Z1003⟩,⟨Z1836,Z5542,Z1836,Z1836⟩,⟨(R u113 Z2518 113),Z6432,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3412,(R Z7300 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3708,(R (R Z7467 u64 64) u80 80),Z139⟩,⟨Z1333,Z4656,Z1333,Z1333⟩,⟨Z2038,Z5663,Z2038,Z2038⟩,⟨Z2750,Z6772,Z2750,Z2750⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3885,Z7610,(R (R Z481 u12 12) u14 14)⟩,⟨(R u76 Z1456 76),Z5377,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R Z2212 u47 47),Z5768,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2893,Z6866,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4392 u103 103),Z7700,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,Z5469,Z1730,Z1730⟩,⟨(R u45 Z2337 45),Z6096,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4524 u103 103),Z7809,(R Z1037 u88 88)⟩,⟨Z1858,(R Z5562 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z6496,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,Z7344,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,(R (R Z7410 u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R Z1117 u24 24),(R Z4560 u103 103),(R Z7851 u64 64),(R Z1117 u24 24)⟩,⟨(R Z1920 u103 103),Z5596,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2603 113),Z6576,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3759,(R (R Z7502 u24 24) u88 88),(R u8 Z263 8)⟩,⟨Z1369,Z5314,Z1369,Z1369⟩,⟨(R (R Z2080 u72 72) u103 103),Z5691,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2783,Z6807,Z2783,Z2783⟩⟩,⟨⟨(R Z536 u12 12),Z4296,(R (R Z7650 u24 24) u88 88),(R Z536 u12 12)⟩,⟨(R u29 Z1504 29),Z5406,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2242,Z5805,Z2242,Z2242⟩,⟨Z2989,(R (R Z6979 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z933,Z4436,Z7733,Z933⟩,⟨Z1789,Z5501,Z1789,Z1789⟩,⟨(R (R Z2459 u47 47) u64 64),Z6256,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3306,(R Z7144 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R (R (R Z7432 u24 24) u80 80) u88 88),(R u65 Z65 65)⟩,⟨Z1193,Z4599,Z1193,Z1193⟩,⟨Z1960,Z5618,Z1960,Z1960⟩,⟨Z2651,Z6644,Z2651,Z2651⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3824,Z7533,(R (R Z347 u72 72) u79 79)⟩,⟨Z1406,Z5341,Z1406,Z1406⟩,⟨Z2151,Z5719,Z2151,Z2151⟩,⟨(R Z2835 u127 127),(R (R Z6827 u24 24) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4338 u103 103),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u76 Z606 76)⟩,⟨(R u93 Z1590 93),Z5434,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u76 Z2275 76),Z5843,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3012 63),(R Z7074 u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z983,Z4470,Z7756,Z983⟩,⟨Z1824,Z5526,Z1824,Z1824⟩,⟨(R u113 Z2506 113),(R Z6340 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,(R Z7169 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3675,(R Z7453 u80 80),(R u1 Z103 1)⟩,⟨Z1307,(R Z4628 u103 103),Z1307,Z1307⟩,⟨(R Z1999 u47 47),Z5641,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u113 Z2713 113),(R Z6712 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u24 24),Z3873,(R (R (R Z7577 u24 24) u64 64) u88 88),(R (R u8 Z374 8) u24 24)⟩,⟨(R u60 Z1428 60),Z5363,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2185,Z5743,Z2185,Z2185⟩,⟨Z2871,Z6849,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z729 15),Z4372,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u15 Z729 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2319 109),Z6012,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3062 60),Z7105,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z1011 u24 24),Z4500,(R Z7790 u64 64),(R Z1011 u24 24)⟩,⟨Z1846,Z5546,Z1846,Z1846⟩,⟨(R u49 Z2523 49),(R Z6448 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3424,Z7311,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3716,(R Z7471 u80 80),(R Z165 u12 12)⟩,⟨Z1342,Z4667,Z1342,Z1342⟩,⟨Z2042,Z5667,Z2042,Z2042⟩,⟨Z2762,(R Z6782 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4262,(R (R Z7634 u24 24) u88 88),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u29 Z1477 29),Z5383,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2221,Z5775,Z2221,Z2221⟩,⟨(R u113 Z2927 113),Z6871,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4403,Z7705,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5475,Z1736,Z1736⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6148,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7121,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z1041 u88 88),Z4530,(R Z7817 u64 64),(R Z1041 u88 88)⟩,⟨Z1862,Z5568,Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z6512,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3506,(R Z7352 u64 64),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z7367,(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z4536,Z7827,(R u93 Z1070 93)⟩,⟨Z1867,Z5577,Z1867,Z1867⟩,⟨Z2575,(R Z6532 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u76 Z187 76),Z3725,(R (R Z7478 u64 64) u80 80),(R u76 Z187 76)⟩,⟨Z1349,Z4687,Z1349,Z1349⟩,⟨Z2047,Z5674,Z2047,Z2047⟩,⟨Z2771,(R Z6790 u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z4273,(R (R Z7639 u24 24) u88 88),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u93 Z1488 93),(R Z5390 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2230,(R Z5789 u103 103),Z2230,Z2230⟩,⟨Z2946,Z6887,Z2946,Z2946⟩⟩,⟨⟨Z907,Z4415,Z7710,Z907⟩,⟨Z1755,(R Z5483 u103 103),Z1755,Z1755⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6196,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3199,Z7128,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R Z7417 u80 80),(R u1 Z37 1)⟩,⟨Z1140,Z4568,Z1140,Z1140⟩,⟨Z1937,Z5602,Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z6596,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3764,(R (R Z7507 u24 24) u88 88),(R u78 Z291 78)⟩,⟨(R Z1383 u31 31),Z5320,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2089 45),Z5700,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u63 Z2789 63),Z6812,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u76 Z548 76),Z4318,(R (R Z7655 u24 24) u88 88),(R u76 Z548 76)⟩,⟨(R u93 Z1528 93),Z5419,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2248 60),(R Z5819 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2995 u124 124),Z7011,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z959,Z4444,(R Z7740 u64 64),Z959⟩,⟨(R Z1812 u103 103),Z5512,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2472,Z6280,Z2472,Z2472⟩,⟨(R Z3314 u127 127),(R Z7151 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R Z7438 u80 80),(R u65 Z70 65)⟩,⟨(R Z1199 u88 88),Z4606,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1968,(R Z5625 u103 103),Z1968,Z1968⟩,⟨Z2670,Z6664,Z2670,Z2670⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3830,(R Z7556 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨Z1411,Z5347,Z1411,Z1411⟩,⟨Z2159,(R Z5726 u103 103),Z2159,Z2159⟩,⟨Z2840,Z6832,Z2840,Z2840⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4347,(R (R (R Z7672 u24 24) u64 64) u88 88),(R (R u76 Z614 76) u80 80)⟩,⟨(R (R Z1629 u31 31) u64 64),Z5439,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩,⟨(R u76 Z2286 76),Z5858,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7079 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z989,(R Z4482 u103 103),Z7770,Z989⟩,⟨Z1829,Z5533,Z1829,Z1829⟩,⟨(R u113 Z2511 113),(R Z6400 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R (R Z7230 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R (R Z7460 u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z1323,(R Z4635 u103 103),Z1323,Z1323⟩,⟨Z2031,Z5654,Z2031,Z2031⟩,⟨Z2731,Z6737,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R Z7596 u64 64),(R u65 Z434 65)⟩,⟨(R u76 Z1442 76),Z5368,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2191,Z5756,Z2191,Z2191⟩,⟨Z2880,Z6857,Z2880,Z2880⟩⟩,⟨⟨(R u15 (R u8 Z785 8) 15),Z4382,Z7689,(R u15 (R u8 Z785 8) 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6044 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7110 u24 24) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z1024,Z4515,Z7797,Z1024⟩,⟨Z1851,Z5553,Z1851,Z1851⟩,⟨(R u49 Z2528 49),(R (R Z6468 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,(R (R Z7332 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7395,(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),Z4546,(R Z7832 u64 64),(R u93 Z1083 93)⟩,⟨Z1871,Z5588,Z1871,Z1871⟩,⟨(R u49 Z2586 49),Z6548,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R (R Z7485 u64 64) u80 80),(R u65 Z226 65)⟩,⟨Z1355,Z4696,Z1355,Z1355⟩,⟨Z2051,(R Z5680 u103 103),Z2051,Z2051⟩,⟨Z2775,Z6795,Z2775,Z2775⟩⟩,⟨⟨(R u76 Z501 76),Z4280,(R (R Z7643 u24 24) u88 88),(R u76 Z501 76)⟩,⟨(R u93 Z1493 93),(R Z5395 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2235,(R Z5794 u103 103),Z2235,Z2235⟩,⟨(R u60 Z2958 60),(R Z6933 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z923,Z4426,Z7716,Z923⟩,⟨Z1762,Z5489,Z1762,Z1762⟩,⟨Z2435,Z6220,Z2435,Z2435⟩,⟨Z3209,Z7134,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R (R (R Z7424 u24 24) u80 80) u88 88),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),Z4583,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1946,(R Z5609 u103 103),Z1946,Z1946⟩,⟨Z2628,Z6612,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3774,(R (R (R Z7511 u24 24) u64 64) u88 88),Z300⟩,⟨Z1393,Z5329,Z1393,Z1393⟩,⟨(R u109 Z2116 109),Z5710,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2797,(R (R Z6820 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u76 Z593 76),Z4326,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u76 Z593 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5424,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u60 Z2256 60),(R Z5826 u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2999,Z7066,Z2999,Z2999⟩⟩,⟨⟨Z968,Z4451,Z7744,Z968⟩,⟨(R Z1817 u103 103),Z5516,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2482,(R (R (R Z6304 u24 24) u80 80) u88 88),Z2482,Z2482⟩,⟨Z3318,(R Z7157 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R Z7444 u80 80),(R u1 Z90 1)⟩,⟨(R u29 Z1260 29),Z4615,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1974,(R Z5630 u103 103),Z1974,Z1974⟩,⟨Z2677,Z6680,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z358 8),Z3854,(R (R Z7568 u24 24) u88 88),(R u8 Z358 8)⟩,⟨Z1415,Z5353,Z1415,Z1415⟩,⟨Z2172,Z5732,Z2172,Z2172⟩,⟨Z2852,Z6839,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z714 78),Z4354,(R (R Z7676 u24 24) u88 88),(R u78 Z714 78)⟩,⟨Z1645,Z5445,Z1645,Z1645⟩,⟨(R u45 Z2306 45),(R (R Z5984 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7084,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z997,Z4488,Z7778,Z997⟩,⟨Z1833,Z5537,Z1833,Z1833⟩,⟨(R u113 Z2515 113),Z6416,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3392,Z7259,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R Z7464 u80 80),(R u65 Z128 65)⟩,⟨Z1330,Z4651,Z1330,Z1330⟩,⟨Z2035,Z5658,Z2035,Z2035⟩,⟨Z2747,Z6766,Z2747,Z2747⟩⟩,⟨⟨(R Z455 u77 77),Z3882,Z7605,(R Z455 u77 77)⟩,⟨Z1450,(R Z5374 u103 103),Z1450,Z1450⟩,⟨Z2205,(R Z5763 u103 103),Z2205,Z2205⟩,⟨(R Z2890 u88 88),Z6861,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4388,Z7697,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5466,Z1723,Z1723⟩,⟨(R u45 Z2332 45),Z6080,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7114 u24 24) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z1031,Z4520,Z7805,Z1031⟩,⟨Z1855,(R Z5559 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2532 49),(R (R Z6484 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,(R (R Z7340 u24 24) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R Z7402 u80 80),(R u65 Z27 65)⟩,⟨Z1102,Z4556,(R Z7842 u64 64),Z1102⟩,⟨(R u109 Z1905 109),Z5592,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z6564,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3741,Z7490,(R u65 Z239 65)⟩,⟨Z1359,Z4714,Z1359,Z1359⟩,⟨Z2073,Z5687,Z2073,Z2073⟩,⟨Z2780,Z6804,Z2780,Z2780⟩⟩,⟨⟨Z512,Z4292,(R (R Z7647 u24 24) u88 88),Z512⟩,⟨Z1500,Z5401,Z1500,Z1500⟩,⟨Z2239,Z5800,Z2239,Z2239⟩,⟨Z2965,(R (R Z6947 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z930,Z4432,Z7727,Z930⟩,⟨Z1786,Z5495,Z1786,Z1786⟩,⟨(R (R Z2456 u47 47) u64 64),Z6244,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),Z7139,(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R (R (R Z7428 u24 24) u80 80) u88 88),(R u65 Z62 65)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4594,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z1951,Z5613,Z1951,Z1951⟩,⟨(R u60 Z2646 60),Z6632,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3810,Z7524,(R u15 (R u8 Z309 8) 15)⟩,⟨Z1400,Z5333,Z1400,Z1400⟩,⟨Z2133,Z5715,Z2133,Z2133⟩,⟨Z2817,(R (R Z6824 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u76 Z600 76),Z4334,(R (R Z7663 u24 24) u88 88),(R u76 Z600 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5431,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2270,Z5838,Z2270,Z2270⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7071 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z979,Z4462,Z7751,Z979⟩,⟨Z1821,Z5523,Z1821,Z1821⟩,⟨(R Z2486 u80 80),(R Z6328 u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3325,Z7163,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R Z7450 u80 80),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),(R Z4624 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,Z5636,Z1987,Z1987⟩,⟨(R u49 Z2682 49),(R Z6700 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3864,(R (R Z7572 u24 24) u88 88),(R u8 Z366 8)⟩,⟨(R u60 Z1422 60),Z5358,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2182,Z5738,Z2182,Z2182⟩,⟨Z2867,Z6845,Z2867,Z2867⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4363,(R (R Z7680 u24 24) u88 88),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5449,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2315 109),Z6000,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3056 60),(R (R Z7095 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z1004,Z4496,Z7783,Z1004⟩,⟨Z1837,(R Z5543 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z6436,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3413,(R Z7304 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R Z7468 u80 80),Z141⟩,⟨Z1335,Z4659,Z1335,Z1335⟩,⟨(R u8 Z2039 8),(R Z5664 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2754,(R Z6779 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3886,Z7627,(R (R Z482 u12 12) u14 14)⟩,⟨(R Z1461 u124 124),Z5378,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2217,Z5769,Z2217,Z2217⟩,⟨(R u49 Z2895 49),Z6867,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4394,Z7701,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,Z5471,Z1733,Z1733⟩,⟨(R u109 Z2356 109),(R Z6100 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,Z7118,Z3158,Z3158⟩⟩,⟨⟨(R Z1038 u88 88),Z4526,Z7813,(R Z1038 u88 88)⟩,⟨Z1859,(R Z5564 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z6500,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,Z7345,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R (R (R Z7411 u24 24) u80 80) u88 88),(R u65 Z31 65)⟩,⟨(R Z1118 u24 24),Z4563,(R Z7852 u64 64),(R Z1118 u24 24)⟩,⟨Z1924,Z5598,Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z6580,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3760,(R (R Z7503 u24 24) u88 88),(R u78 Z281 78)⟩,⟨Z1370,Z5315,Z1370,Z1370⟩,⟨(R (R Z2081 u72 72) u103 103),Z5693,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2784,Z6808,Z2784,Z2784⟩⟩,⟨⟨(R u76 Z541 76),Z4299,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u76 Z541 76)⟩,⟨(R u29 Z1505 29),Z5408,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2243,Z5807,Z2243,Z2243⟩,⟨Z2990,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z934,(R Z4439 u103 103),Z7734,Z934⟩,⟨Z1791,Z5504,Z1791,Z1791⟩,⟨(R (R Z2460 u47 47) u64 64),Z6260,(R (R Z2460 u47 47) u64 64),(R (R Z2460 u47 47) u64 64)⟩,⟨Z3310,Z7147,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R u65 Z66 65)⟩,⟨(R Z1195 u88 88),Z4600,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1961,Z5619,Z1961,Z1961⟩,⟨Z2660,Z6648,Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3825,Z7536,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1407,Z5342,Z1407,Z1407⟩,⟨Z2152,Z5720,Z2152,Z2152⟩,⟨(R Z2836 u103 103),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4339 u103 103),(R (R Z7667 u24 24) u88 88),(R u76 Z607 76)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5435 u103 103),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u76 Z2277 76),Z5845,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3016 63),(R Z7075 u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z984,Z4474,(R Z7762 u64 64),Z984⟩,⟨Z1825,Z5527,Z1825,Z1825⟩,⟨(R u113 Z2507 113),(R Z6344 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,(R Z7171 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R Z7454 u80 80),(R u1 Z104 1)⟩,⟨Z1309,(R Z4630 u103 103),Z1309,Z1309⟩,⟨(R Z2001 u47 47),Z5643,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2714 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3874,Z7579,(R (R u8 Z376 8) u24 24)⟩,⟨(R u60 Z1431 60),Z5364,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2186,Z5745,Z2186,Z2186⟩,⟨Z2872,Z6850,Z2872,Z2872⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u31 31),Z4374,(R (R Z7685 u24 24) u88 88),(R (R u15 (R Z745 u13 13) 15) u31 31)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2320 109),Z6016,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3066 60),(R Z7106 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z1017,Z4506,Z7791,Z1017⟩,⟨Z1847,Z5547,Z1847,Z1847⟩,⟨(R u49 Z2524 49),(R (R Z6452 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3427,Z7318,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3718,(R Z7472 u80 80),(R u76 Z175 76)⟩,⟨Z1343,Z4668,Z1343,Z1343⟩,⟨(R u8 Z2043 8),Z5668,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2763,(R Z6783 u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u76 Z488 76),Z4264,(R (R Z7635 u24 24) u88 88),(R u76 Z488 76)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5384,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨Z2223,Z5777,Z2223,Z2223⟩,⟨(R u113 Z2928 113),Z6872,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,Z4404,Z7706,Z883⟩,⟨Z1737,Z5476,Z1737,Z1737⟩,⟨(R u109 Z2360 109),(R Z6168 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7122,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z1042,Z4531,Z7820,Z1042⟩,⟨Z1863,Z5570,Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6516,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3512,Z7353,Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37920 ok37920)
