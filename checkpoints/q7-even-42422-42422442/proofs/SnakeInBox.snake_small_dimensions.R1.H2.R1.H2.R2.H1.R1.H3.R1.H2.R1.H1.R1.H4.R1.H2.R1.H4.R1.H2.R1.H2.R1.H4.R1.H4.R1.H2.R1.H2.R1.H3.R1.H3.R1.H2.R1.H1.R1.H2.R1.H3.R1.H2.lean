import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s24260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 97318524510351) (lf 14362001480) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 1130531060959739942) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 9002947964452679057476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9195012228) (lf 16644333688) (lf 9195012228) (lf 9195012228)) (node (lf 101716973625493) (lf 8264961095818015064110) (lf 101716973625493) (lf 101716973625493)) (node (lf 16644751572) (lf 7305550239107557474312) (lf 16644751572) (lf 16644751572)) (lf 9298276040562678857908)) (node (node (lf 14295670933) (lf 1135023665269669972) (lf 14295670933) (lf 14295670933)) (node (lf 1564851) (lf 1008911876090298432) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 9076861008551869251592) (lf 1892581) (lf 1892581)) (lf 1024121)) (node (node (lf 10773348927598900822020) (lf 1116979577060179998) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 9298276029010826690656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196226605860044872) (lf 7305793441184017317910) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3391797))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 131955623329876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16107839692) (lf 1130512370469748792) (lf 16107839692) (lf 16107839692)) (node (lf 132507192107185) (lf 9003056057440805912656) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5167489035) (lf 1135002774548742190) (lf 5167489035) (lf 5167489035)) (node (lf 65424633159703) (lf 9298167915131978907694) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 7674521149379438624776) (lf 2056403) (lf 2056403)) (lf 135805189939383)) (node (node (lf 963870386419851410) (lf 94568603549726) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 9150539929242110165056) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 8781713105571002810380) (lf 7852597349) (lf 7852597349)) (lf 8121098305)) (node (node (lf 819750800901554310) (lf 100067101294636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 1130534357481406472) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 8560226089090658467876) (lf 1941613) (lf 1941613)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 107212987547678) (lf 10000375941) (lf 10000375941)) (node (lf 1080969475564880044) (lf 7084360466799689891884) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544308438262509879316) (lf 1130533262130511942) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16443662547)) (node (node (lf 86871016292486) (lf 954868679756505152) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925158) (lf 7896125296833490157620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353229) (lf 8707655911099364409352) (lf 16980353229) (lf 16980353229)) (lf 136905775554793)) (node (node (lf 1548429) (lf 7822203200455068467230) (lf 1548429) (lf 1548429)) (node (lf 12953575607) (lf 1080980466318344264) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 8781478919489890746382) (lf 16443547845) (lf 16443547845)) (lf 3408145)) (node (node (lf 26941055082509) (lf 131953073193006) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1130511268139532302) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 7674674293757002055728) (lf 132507057823949) (lf 132507057823949)) (lf 3375445))) (node (node (node (lf 4765048839) (lf 12080930868) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 8265105209906579554348) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 1130538762238869612) (lf 14430134471) (lf 14430134471)) (lf 136905641320629)) (node (node (lf 1225023080049508360) (lf 954875276826345539) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 136902151184567) (lf 1008906378532159542) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269340830) (lf 8560181037701221892104) (lf 123160269340830) (lf 123160269340830)) (lf 8389500989)) (node (node (lf 15101075615) (lf 7527136360068471586846) (lf 15101075615) (lf 15101075615)) (node (lf 614467) (lf 1080981565829988430) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 8560172037099036901396) (lf 15638257831) (lf 15638257831)) (lf 3162407)) (node (node (lf 6936768500368374268044) (lf 123157516910646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 1130500273559961622) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 8560181064089500958776) (lf 7449960527) (lf 7449960527)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3162487) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 16912449608) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223439) (lf 1130538757541249062) (lf 6510223439) (lf 6510223439)) (node (lf 7584211025) (lf 9076843027138708570180) (lf 7584211025) (lf 7584211025))) (node (node (lf 1122436) (lf 783720904101576748) (lf 1122436) (lf 1122436)) (node (lf 6936804533563976614036) (lf 8855301942174068244526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761939) (lf 5534689829625983565832) (lf 761939) (lf 761939)) (lf 8121147447)) (node (node (lf 5838659603) (lf 1135024764781297750) (lf 5838659603) (lf 5838659603)) (node (lf 2056371) (lf 7896125303430559924288) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 7674485122781442850828) (lf 1876131) (lf 1876131)) (lf 991345)) (node (node (lf 810742502000967812) (lf 8855392005370522796062) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 1130481580922486792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465828) (lf 7674737329858134196246) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424567))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 62125695688749) (lf 131955757547606) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 1130534360702631992) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 9076861061328427384936) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13758472325) (lf 1008905283517022260) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407757334) (lf 819754093060210740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321741) (lf 7305649318299359805448) (lf 6510321741) (lf 6510321741)) (lf 9150697582724241866934)) (node (node (lf 1543675913) (lf 10603790366) (lf 1543675913) (lf 1543675913)) (node (lf 16980091053) (lf 9150548936441364922432) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 6493929531958414721038) (lf 7315693637) (lf 7315693637)) (lf 3162371)) (node (node (lf 1400875) (lf 11543363628) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1130494775330652172) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 9076734923155465437220) (lf 68727060930605) (lf 68727060930605)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 1008913529518686238) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685164) (lf 8264961094718503436332) (lf 131954281685164) (lf 131954281685164)) (node (lf 16443482325) (lf 1130531063778312272) (lf 16443482325) (lf 16443482325)) (lf 2007157)) (node (node (lf 783713206178758790) (lf 1080969471201927232) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653868811560468630) (lf 8265096207105371308084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 8560117987306438590472) (lf 6510338127) (lf 6510338127)) (lf 136905775456441)) (node (node (lf 10551816850382935736334) (lf 9297942726354516951070) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 1008918473160114252) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 8781695092272004923406) (lf 7449944167) (lf 7449944167)) (lf 3375385)) (node (node (lf 90673421238057828838834188) (lf 105565196386356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 1130533258372415502) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 7674728336952530599984) (lf 132507057627309) (lf 132507057627309)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864341) (lf 9150593961442522431532) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967038103) (lf 5239505895649074839560) (lf 14967038103) (lf 14967038103)) (lf 139104933028053)) (node (node (lf 1204243) (lf 117660831105102) (lf 1204243) (lf 1204243)) (node (lf 136351858475188) (lf 8265060179407863906358) (lf 136351858475188) (lf 136351858475188)) (node (lf 1843423) (lf 9076689871766028861448) (lf 1843423) (lf 1843423)) (lf 139104664527037)) (node (node (lf 319523) (lf 9298023791147809767454) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1117024657037197390) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 8560181044298291658772) (lf 16577781959) (lf 16577781959)) (lf 3326247)) (node (node (lf 8707709974640019669132) (lf 12885491776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 1130531059885998102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090799) (lf 9076734934150581715000) (lf 132507192090799) (lf 132507192090799)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3342711) (lf 1597573) (lf 1597573)) (node (lf 105015105872015) (lf 131955086458956) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223437) (lf 1130512369932877872) (lf 6510223437) (lf 6510223437)) (node (lf 62129722695729) (lf 8781587036667273412678) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9597722763) (lf 1008900885470511148) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 1135002771931070510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 7674512142180183867400) (lf 778315) (lf 778315)) (lf 7986798647)) (node (node (lf 47832447049751) (lf 1135030262339436640) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 954868679756595264) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 6789194529629104635916) (lf 1892515) (lf 1892515)) (lf 925761)) (node (node (lf 8412526040113556504708) (lf 9150548917749667250206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 1130500272620437512) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355549880550) (lf 8707908120375079010326) (lf 136355549880550) (lf 136355549880550)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 10940039198) (lf 2483134469) (lf 2483134469)) (node (lf 7583703085) (lf 136354475212896) (lf 7583703085) (lf 7583703085)) (node (lf 16309182611) (lf 1130531062973005892) (lf 16309182611) (lf 16309182611)) (lf 1085498367919587536)) (node (node (lf 1171471) (lf 1135006073083625524) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 864790089736650804) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389369933) (lf 7305658325498614562824) (lf 8389369933) (lf 8389369933)) (lf 8121147509)) (node (node (lf 1261038683465875464) (lf 123155906297886) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362592287) (lf 9298167925027583557696) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 6493992582353198022670) (lf 6778560549) (lf 6778560549)) (lf 3293443)) (node (node (lf 15772000427) (lf 131952938975276) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1130512367516958732) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 9076626837863919976486) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3457353))) (node (node (node (lf 1543577607) (lf 1116979577060089886) (lf 1543577607) (lf 1543577607)) (node (lf 7717953587) (lf 7896071249239915102252) (lf 7717953587) (lf 7717953587)) (node (lf 121510330671253) (lf 1130538760359821392) (lf 121510330671253) (lf 121510330671253)) (lf 68727597867061)) (node (node (lf 3288457225) (lf 1135012667535679552) (lf 3288457225) (lf 3288457225)) (node (lf 66524279136309) (lf 9298167918430513791028) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 7305793433487435923464) (lf 778327) (lf 778327)) (lf 16712114361)) (node (node (lf 86441664369572064459407374) (lf 9297969747952281223198) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568176) (lf 8265105227498765598796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927751) (lf 7674521155976508391444) (lf 7449927751) (lf 7449927751)) (lf 3408159)) (node (node (lf 130303739125901) (lf 131953475846196) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1130494775867523092) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 7674737344151785357360) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 13690830883) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337364) (lf 9298276000423524368428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 8559919828922833928200) (lf 135804116066455) (lf 135804116066455)) (lf 139104664461525)) (node (node (lf 14161207443) (lf 138546787237955) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 8265096208204882935862) (lf 499755) (lf 499755)) (node (lf 843877) (lf 9002947931467330224136) (lf 843877) (lf 843877)) (lf 1139548160517701820)) (node (node (lf 1368227) (lf 7896125284738862252062) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 9298239993616737894484) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908841) (lf 9076861015148939018260) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 26941189316623) (lf 117660629778496) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806791) (lf 1130504672546062372) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080995317913796782) (lf 7674737355146901635140) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 16107044942) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965257) (lf 1130534360165761072) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 9003056051943247773766) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 819750800632234030) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 1135002771931119662) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 6493929528659879837704) (lf 1810635) (lf 1810635)) (lf 136905775538359)) (node (node (lf 118208171532423) (lf 1135039060579942512) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559221) (lf 1116998268757852224) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 8707800028486463782924) (lf 1990819) (lf 1990819)) (lf 8389599297)) (node (node (lf 88859811120685952352403462) (lf 9150666011339979096094) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 936823494652682248) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 7674674287159932289060) (lf 15906726091) (lf 15906726091)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 864777994370547742) (lf 9463472261) (lf 9463472261)) (node (lf 132503030849709) (lf 138555109113976) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995510293) (lf 1130538759554515012) (lf 51132995510293) (lf 51132995510293)) (lf 1085498367650955440)) (node (node (lf 43433863667727) (lf 105557948653632) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 8855301945472603127860) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843421) (lf 7231916385199915925512) (lf 1843421) (lf 1843421)) (lf 66528440295481)) (node (node (lf 253979) (lf 7895981169550786134046) (lf 253979) (lf 253979)) (node (lf 516151) (lf 112155421147208) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 7674638246268285353998) (lf 15638241445) (lf 15638241445)) (lf 3514795)) (node (node (lf 1417261) (lf 105564793733166) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 1130534357749841932) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873069) (lf 8707908129171172032550) (lf 132507057873069) (lf 132507057873069)) (lf 3539277))) (node (node (node (lf 2617368583) (lf 11544059948) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 963864884029276204) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907479) (lf 1130538761970434152) (lf 65427317907479) (lf 65427317907479)) (lf 112434676557187077582258228)) (node (node (lf 5435924489) (lf 116559171977288) (lf 5435924489) (lf 5435924489)) (node (lf 8120639541) (lf 9150449851752004452406) (lf 8120639541) (lf 8120639541)) (node (lf 778271) (lf 8781532959386884407304) (lf 778271) (lf 778271)) (lf 2056435)) (node (node (lf 105014031999119) (lf 819741998834958366) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953526449) (lf 9298276018015710412876) (lf 12953526449) (lf 12953526449)) (node (lf 6912794663) (lf 7674674278363839266836) (lf 6912794663) (lf 6912794663)) (lf 3178789)) (node (node (lf 103915728511117) (lf 12214403126) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 1130512368053829652) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7674728341350577111096) (lf 1957999) (lf 1957999)) (lf 3473761))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 8855247898978539700270) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711950551) (lf 6051171642093026263048) (lf 16711950551) (lf 16711950551)) (lf 9298276040563618513076)) (node (node (lf 12147925139) (lf 1008922875703066708) (lf 12147925139) (lf 12147925139)) (node (lf 1564861) (lf 9150593966940080570422) (lf 1564861) (lf 1564861)) (node (lf 827427) (lf 9003056017858387312648) (lf 827427) (lf 827427)) (lf 909375)) (node (node (lf 29140078338053) (lf 9298077834343338311710) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276964839618) (lf 9150666042126304673878) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108807751488355205487820872) (lf 9076590800270807924758) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522863)) (node (node (lf 91277957943850287122169894) (lf 138551351017536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100948774286038799349235726) (lf 1130504672680280102) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 9076689904751377694788) (lf 1974385) (lf 1974385)) (lf 3244397))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 131403519221931) (lf 15033172040) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436465229) (lf 1130533259983028262) (lf 5436465229) (lf 5436465229)) (node (lf 7584211049) (lf 9076734940747651481668) (lf 7584211049) (lf 7584211049))) (node (node (lf 9195012228) (lf 16644595832) (lf 9195012228) (lf 9195012228)) (node (lf 134702591025317) (lf 7527136368864564609070) (lf 134702591025317) (lf 134702591025317)) (node (lf 16644833494) (lf 7674485120582419595272) (lf 16644833494) (lf 16644833494)) (lf 2023543)) (node (node (lf 954862087049461892) (lf 1080981565829988419) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 1135012667535720512) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 9076897037348888281096) (lf 1925349) (lf 1925349)) (lf 1024113)) (node (node (lf 99517413499013) (lf 1134993975838097438) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028488) (lf 7674728322658879438870) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3424565))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (node (lf 131956429430988) (lf 1130517868027969592) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192074449) (lf 9076843033735778336848) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5167751181) (lf 819754099167117364) (lf 5167751181) (lf 5167751181)) (node (lf 93694038668630720082395158) (lf 9150666020136072118318) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 8559964864919107715080) (lf 2056395) (lf 2056395)) (lf 1117028513516142806)) (node (node (lf 963870385950048390) (lf 95668115193886) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548469) (lf 9298113881832055013440) (lf 1548469) (lf 1548469)) (node (lf 7047258181) (lf 9076861010750892507148) (lf 7047258181) (lf 7047258181)) (lf 8120967233)) (node (node (lf 1035927981531652258) (lf 105564659515436) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 1130537656016338952) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930667) (lf 8707800041680603316260) (lf 68727060930667) (lf 68727060930667)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 954852741804097566) (lf 11074117765) (lf 11074117765)) (node (lf 131953275027628) (lf 7896017206044386557996) (lf 131953275027628) (lf 131953275027628)) (node (lf 14295916741) (lf 1130534361642156102) (lf 14295916741) (lf 14295916741)) (lf 16443662515)) (node (node (lf 95667109314694) (lf 963877535526600768) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925142) (lf 8265060178308352278580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810637) (lf 7231952413996934955016) (lf 1810637) (lf 1810637)) (lf 16712130805)) (node (node (lf 12684796045) (lf 8264925058224903012382) (lf 12684796045) (lf 12684796045)) (node (lf 12953575599) (lf 1117015860944044104) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 8707745986390446866446) (lf 16443547813) (lf 16443547813)) (lf 3440913)) (node (node (lf 59926672416781) (lf 136351119769646) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 1130512367651176462) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 8781478938181588418608) (lf 132507057823917) (lf 132507057823917)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 8855401020266358947884) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 1130537662861443182) (lf 14430134423) (lf 14430134423)) (lf 139104664576213)) (node (node (lf 1225023082331226124) (lf 963882476215304259) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 136902151184565) (lf 1116992771199664182) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 8707754990291166740488) (lf 1843297) (lf 1843297)) (lf 68727329366077)) (node (node (lf 1843393) (lf 864777995108745246) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 1117010363385823310) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 8707745989688981749780) (lf 16577847527) (lf 16577847527)) (lf 3211559)) (node (node (lf 8707709976289488486564) (lf 131953610063926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 1130511268676403222) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 9076689898154307928120) (lf 7449927759) (lf 7449927759)) (lf 3228003)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 131403519221903) (lf 13690847308) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965263) (lf 828759092217905179) (lf 7583965263) (lf 7583965263)) (node (lf 7584210993) (lf 9076861041537218084932) (lf 7584210993) (lf 7584210993))) (node (node (lf 1138699) (lf 810742501865848876) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759972) (lf 9150449847353957941294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761931) (lf 6493920521460625080328) (lf 761931) (lf 761931)) (lf 66528440148023)) (node (node (lf 3691241495) (lf 1135024762163740739) (lf 3691241495) (lf 3691241495)) (node (lf 2056363) (lf 8265060184905422045248) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 8559928838321111941132) (lf 1925351) (lf 1925351)) (lf 991329)) (node (node (lf 1026919682631049378) (lf 9298113863140357341214) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 1130484879457419272) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621465828) (lf 8560181045397803286550) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 4362477615) (lf 136353804124246) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 1130537659237564472) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 9076870070726705397868) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 112711552835717) (lf 1080962877555081268) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957927) (lf 8264961099116549947444) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 7674584199774221926408) (lf 8389402717) (lf 8389402717)) (lf 1117028512710705334)) (node (node (lf 3825393685) (lf 112160789856286) (lf 3825393685) (lf 3825393685)) (node (lf 2072765) (lf 9298122889031309770816) (lf 2072765) (lf 2072765)) (node (lf 7315693605) (lf 6789077437138304417806) (lf 7315693605) (lf 7315693605)) (lf 3187075)) (node (node (lf 3154485291) (lf 116559775957036) (lf 3154485291) (lf 3154485291)) (node (lf 12101424440460528091144) (lf 1130500272888872972) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129722466349) (lf 8707908128071660404772) (lf 62129722466349) (lf 62129722466349)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 1080953531370700830) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 7527136367765052981292) (lf 1466419) (lf 1466419)) (node (lf 16443416773) (lf 1130533262801600592) (lf 16443416773) (lf 16443416773)) (lf 68727329415253)) (node (node (lf 1006739465) (lf 1080971125838446656) (lf 1006739465) (lf 1006739465)) (node (lf 1515577) (lf 8265105214304626065460) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 8707691939896383438856) (lf 794719) (lf 794719)) (lf 16712130745)) (node (node (lf 10551960965571011592206) (lf 7084360459103108497438) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 1117004865827618892) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 8781713106670514438158) (lf 7986815079) (lf 7986815079)) (lf 3408153)) (node (node (lf 97318390292645) (lf 12080185396) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 1130534357884059662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 8560172052492199690288) (lf 139104127590605) (lf 139104127590605)) (lf 3359067))) (node (node (node (lf 10134610055) (lf 589859) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 9298167914032467279916) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650887) (lf 6493884492663606050824) (lf 16577650887) (lf 16577650887)) (lf 139104933028021)) (node (node (lf 10134659219) (lf 131954482479182) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1008906378532208694) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843421) (lf 8560226073697495678984) (lf 1843421) (lf 1843421)) (lf 1139548161054703836)) (node (node (lf 352291) (lf 1080950779504295966) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 1135039055815114830) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 8560226080294565445652) (lf 16577781927) (lf 16577781927)) (lf 3375405)) (node (node (lf 8707709976289488437388) (lf 112163071557696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 1130533258909286422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 9076843020541638803512) (lf 132507192058031) (lf 132507192058031)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 136353133035596) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965261) (lf 1130517867491098672) (lf 7583965261) (lf 7583965261)) (node (lf 7584194641) (lf 9002947965552190685254) (lf 7584194641) (lf 7584194641))) (node (node (lf 11476770955) (lf 1116987276527599660) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 1008901980485697582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 8559955857719852957704) (lf 680011) (lf 680011)) (lf 7986667575)) (node (node (lf 118208171532435) (lf 1135030264486920288) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 963875879145553984) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 7674638245168773726220) (lf 1990891) (lf 1990891)) (lf 794689)) (node (node (lf 1368103) (lf 8855446048566051340318) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1130504670667014152) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880548) (lf 9076861016248450646038) (lf 136355549880548) (lf 136355549880548)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 13087522846) (lf 4630618117) (lf 4630618117)) (node (lf 7583834161) (lf 138553498501216) (lf 7583834161) (lf 7583834161)) (node (lf 8929188018558074372242) (lf 1130533261996294212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1085498367919587504)) (node (node (lf 3154370575) (lf 1008906383028650038) (lf 3154370575) (lf 3154370575)) (node (lf 135802505339063) (lf 7822284277342989189172) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 7674593206973476683784) (lf 15101305045) (lf 15101305045)) (lf 66528440393833)) (node (node (lf 153935386165268) (lf 131951999451166) (lf 153935386165268) (lf 153935386165268)) (node (lf 532543) (lf 9150666030031676768320) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 7674584203072756809742) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 11745452171) (lf 136350985551916) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 1130517865075179532) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 7674728331454972461094) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391821))) (node (node (node (lf 2617319431) (lf 1134996726899245086) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 8265006130714777223212) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 1130533264412213352) (lf 134704470204565) (lf 134704470204565)) (lf 66528305913909)) (node (node (lf 5435940873) (lf 1135014321366990912) (lf 5435940873) (lf 5435940873)) (node (lf 4362543159) (lf 9298276004821570879540) (lf 4362543159) (lf 4362543159)) (node (lf 6376054815) (lf 7674728314962298044424) (lf 6376054815) (lf 6376054815)) (lf 16712016057)) (node (node (lf 10671546511) (lf 7084369466302363254814) (lf 10671546511) (lf 10671546511)) (node (lf 12953575609) (lf 9150548943038434689100) (lf 12953575609) (lf 12953575609)) (node (lf 7449927719) (lf 8707538824106122330132) (lf 7449927719) (lf 7449927719)) (lf 3440927)) (node (node (lf 103915728511141) (lf 136351522422836) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 1130500273425743892) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 8560181059691454447664) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375457))) (node (node (node (lf 13355901063) (lf 13691805772) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025196665124454420) (lf 7084360467899201519662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 8707493781512778776584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664461493)) (node (node (lf 945853788350218387) (lf 138551552344142) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516147) (lf 8855392018564662329398) (lf 516147) (lf 516147)) (node (lf 876645) (lf 9076734907762302648328) (lf 876645) (lf 876645)) (lf 9335178535360133824700)) (node (node (lf 1400995) (lf 8265060166213724373022) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 8855446079352376918102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 7674584207470803320854) (lf 62129454227529) (lf 62129454227529)) (lf 3408175)) (node (node (lf 61026184060967) (lf 123158187999296) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523106831) (lf 1130517866685792292) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436268718) (lf 8560181070686570725444) (lf 131957436268718) (lf 131957436268718)) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 8781442908838841073806) (lf 16643981390) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7584096337) (lf 1130537658700693552) (lf 7584096337) (lf 7584096337)) (node (lf 111225344864161882050265136) (lf 9076843028238220197958) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 909820592747806859) (lf 1008901984982138926) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 65424767508519) (lf 8265096203806836424750) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 6789077433839769534472) (lf 2056413) (lf 2056413)) (lf 136905775440087)) (node (node (lf 118209782210711) (lf 1135043456478969976) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 1135012667535769664) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 8781587004781436207116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8389533793)) (node (node (lf 100617059360903) (lf 9298239963929923944478) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 1130517864806744072) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 9076626836764408348708) (lf 15906726059) (lf 15906726059)) (lf 3473729))) (node (node (node (lf 10000343173) (lf 878307491057238046) (lf 10000343173) (lf 10000343173)) (node (lf 132504104607919) (lf 7084333445201925619756) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327135043605) (lf 936857579513495579) (lf 64327135043605) (lf 64327135043605)) (lf 1085497268139327664)) (node (node (lf 96217938911371) (lf 107215269199936) (lf 96217938911371) (lf 96217938911371)) (node (lf 100617327796375) (lf 9150449850652492824628) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 7305703361494888349704) (lf 14832804045) (lf 14832804045)) (lf 8121131113)) (node (node (lf 221195) (lf 9297933719155262193694) (lf 221195) (lf 221195)) (node (lf 4228243487) (lf 1080976068271767624) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 9076590795872761413646) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 26941055131685) (lf 11677532206) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1130537656284774412) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 9076861025044543668262) (lf 139104127639757) (lf 139104127639757)) (lf 3359055))) (node (node (node (lf 4764852231) (lf 13087637548) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 1008900880974069804) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 1130534364192292972) (lf 65426780905495) (lf 65426780905495)) (lf 112434528969722038816768052)) (node (node (lf 5436219405) (lf 131954482479176) (lf 5436219405) (lf 5436219405)) (node (lf 8120705081) (lf 9298023804341949300790) (lf 8120705081) (lf 8120705081)) (node (lf 15101321431) (lf 9002893888271801679880) (lf 15101321431) (lf 15101321431)) (lf 2056427)) (node (node (lf 999903581552427150) (lf 8264961087021922041886) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 869299194305118384) (lf 963886874261880910) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 8707691946493453205524) (lf 16040927463) (lf 16040927463)) (lf 3195173)) (node (node (lf 130304812916909) (lf 112162400469046) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960662733) (lf 1130517865612050452) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211023) (lf 8560172056890246201400) (lf 7584211023) (lf 7584211023)) (lf 3490145))) (node (node (node (lf 73735) (lf 15033983072) (lf 73735) (lf 73735)) (node (lf 134702322573461) (lf 9297969756748374245422) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711950549) (lf 6124958618387998687240) (lf 16711950549) (lf 16711950549)) (lf 9298276040563618382004)) (node (node (lf 14295408787) (lf 1080980466318344259) (lf 14295408787) (lf 14295408787)) (node (lf 1548467) (lf 9298167919530025418806) (lf 1548467) (lf 1548467)) (node (lf 942187) (lf 9076842994153359736840) (lf 942187) (lf 942187)) (lf 7986864223)) (node (node (lf 55528894341157) (lf 963857187447881758) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 9298239994716249522262) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13282196226605860044900) (lf 7305739397988488773654) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178801)) (node (node (lf 91277957943850287122169870) (lf 13690830920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 1130511269750145062) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 8560226106682844512324) (lf 62129856946281) (lf 62129856946281)) (lf 3309933))))) (node (node (node (node (node (lf 548871) (lf 3178869) (lf 548871) (lf 548871)) (node (lf 105015240155303) (lf 16107044936) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412361) (lf 1130534359494672422) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 8707908145663846449220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9195012228) (lf 16912769148) (lf 9195012228) (lf 9195012228)) (node (lf 134702591025301) (lf 864786791201767470) (lf 134702591025301) (lf 134702591025301)) (node (lf 16644833492) (lf 8559928836122088685576) (lf 16644833492) (lf 16644833492)) (lf 8121147507)) (node (node (lf 1237015) (lf 1117010366271782998) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 918839882334961728) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 6493893502061884063756) (lf 1990885) (lf 1990885)) (lf 1024097)) (node (node (lf 125906229502117) (lf 7896161313535881281566) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 138002668584987) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803303) (lf 8560172038198548529174) (lf 136905372803303) (lf 136905372803303)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622125) (lf 138552693194836) (lf 35737416622125) (lf 35737416622125)) (node (lf 16107962577) (lf 1130531062167699512) (lf 16107962577) (lf 16107962577)) (node (lf 132507192074417) (lf 9003074071839315427408) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11610988683) (lf 918833285130903604) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407855638) (lf 9298276001523035996206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967398977738) (lf 8707538817509052563464) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 1117028513516142774)) (node (node (lf 963870386419851398) (lf 98966650126366) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091061) (lf 8265105220901695832128) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 6493920524759159963662) (lf 7047258149) (lf 7047258149)) (lf 7584096321)) (node (node (lf 1035923583015338118) (lf 11543314476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 1130538755527983112) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 8781587017975575740452) (lf 68726792478797) (lf 68726792478797)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 954849988058832926) (lf 13221601413) (lf 13221601413)) (node (lf 1080969475564880044) (lf 8264952087519248678956) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16443416787) (lf 1130537660177088582) (lf 16443416787) (lf 16443416787)) (lf 16577880275)) (node (node (lf 95668115988618) (lf 1008911880586788928) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076626847213796245654) (lf 963869282075787316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2072797) (lf 7305739390291907379208) (lf 2072797) (lf 2072797)) (lf 136905775554745)) (node (node (lf 120958896734348) (lf 8855220868584682405918) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953575583) (lf 1135030259721961544) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 8781587005880947834894) (lf 15369543845) (lf 15369543845)) (lf 3457297)) (node (node (lf 90671650296583557193433100) (lf 138550143057966) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59929625468997) (lf 1130517865209397262) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091597) (lf 9076626843361478115376) (lf 139104396091597) (lf 139104396091597)) (lf 3424597))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (node (lf 31339638464533) (lf 9150548925446248644652) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038151) (lf 1130538762373087342) (lf 14967038151) (lf 14967038151)) (lf 139104664576181)) (node (node (lf 1225023082331226120) (lf 1008918479804039244) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 105565532897460) (lf 1135007169977581622) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321745) (lf 8781541966586139164680) (lf 6510321745) (lf 6510321745)) (lf 14020088509751603462204)) (node (node (lf 15033958558) (lf 7896071241543333707806) (lf 15033958558) (lf 15033958558)) (node (lf 1614019) (lf 1117015860944044110) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 9076680871163843870740) (lf 16040911047) (lf 16040911047)) (lf 3260711)) (node (node (lf 8707655931444491223180) (lf 136351656640566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 1130512368188047382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 8560226100085774745656) (lf 7449731119) (lf 7449731119)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3277175) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 116561923440716) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 1130504673351368752) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194665) (lf 8560226107782356140102) (lf 7584194665) (lf 7584194665))) (node (node (lf 1006739467) (lf 819749701120606252) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 9298023799943902789678) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 7231790284410349322248) (lf 761883) (lf 761883)) (lf 7986896983)) (node (node (lf 5838725143) (lf 1135024766928781398) (lf 5838725143) (lf 5838725143)) (node (lf 1126004373065187498) (lf 9150503900445091135552) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990887) (lf 7674521151578461880332) (lf 1990887) (lf 1990887)) (lf 991297)) (node (node (lf 1026915284114751620) (lf 8265105202209998159902) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126458200121538) (lf 1130485978969063432) (lf 126458200121538) (lf 126458200121538)) (node (lf 131957033582820) (lf 8560226081394077073430) (lf 131957033582820) (lf 131957033582820)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 7583703087) (lf 138552827412566) (lf 7583703087) (lf 7583703087)) (node (lf 16309215443) (lf 1130512371275055172) (lf 16309215443) (lf 16309215443)) (node (lf 132507057660081) (lf 9076897092324469669996) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13758734477) (lf 1080962874132160564) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957911) (lf 9150404814656219037748) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820749) (lf 8560027915313891016712) (lf 6241820749) (lf 6241820749)) (lf 1112522164304265398)) (node (node (lf 3825393673) (lf 10603839518) (lf 3825393673) (lf 3825393673)) (node (lf 1564735) (lf 8855446067257749012544) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 8781325797102559870990) (lf 7852564549) (lf 7852564549)) (lf 3195139)) (node (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 12101532526851584983048) (lf 1130504670935449612) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 68726792233005) (lf 9076861023945032040484) (lf 68726792233005) (lf 68726792233005)) (lf 3342663))) (node (node (node (lf 1105927) (lf 1080950779504255006) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 864785691690139692) (lf 3691421747) (lf 3691421747)) (node (lf 14295802005) (lf 1130534362313244752) (lf 14295802005) (lf 14295802005)) (lf 68727329415221)) (node (node (lf 3288457229) (lf 1116998268757762112) (lf 3288457229) (lf 3288457229)) (node (lf 35737953558581) (lf 8855401024664405458996) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338079) (lf 9002839845076273135624) (lf 6510338079) (lf 6510338079)) (lf 16712114409)) (node (node (lf 10551960982613777399830) (lf 7896017198347805163550) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 1135019264605536332) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 9076861011850404134926) (lf 7047274567) (lf 7047274567)) (lf 3424537)) (node (node (lf 97318390292621) (lf 116560312827956) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 1130537656418992142) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 8707746005082144538672) (lf 139104127590573) (lf 139104127590573)) (lf 3440987))) (node (node (node (lf 11208351879) (lf 1335368) (lf 11208351879) (lf 11208351879)) (node (lf 93089501971846011145191444) (lf 9150666019036560490540) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430036119) (lf 6789032397843495747592) (lf 14430036119) (lf 14430036119)) (lf 136905641205941)) (node (node (lf 12013707411) (lf 136347495546947) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261812) (lf 1080963973643878454) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101305041) (lf 8707800026287440527368) (lf 15101305041) (lf 15101305041)) (lf 1139548161054703804)) (node (node (lf 417827) (lf 1134993975838048286) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 1135043453861691470) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 8707800032884510294036) (lf 15503777959) (lf 15503777959)) (lf 3391789)) (node (node (lf 1433647) (lf 12885540928) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1130534358420930582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436268774) (lf 9076861034940148318264) (lf 131957436268774) (lf 131957436268774)) (lf 3228009)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 131404458745999) (lf 138552156323916) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192777) (lf 1130531061630828592) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584161873) (lf 9076734941847163109446) (lf 7584161873) (lf 7584161873))) (node (node (lf 13624254603) (lf 1135001675037114412) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 1080959575597367342) (lf 1499191) (lf 1499191)) (node (lf 12765570287955020955674) (lf 8707529810309797806088) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 113038991888536552793096246)) (node (node (lf 118209782145171) (lf 1117024659922944112) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 1008911876090347584) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 7674674273965792755724) (lf 1925315) (lf 1925315)) (lf 8389599345)) (node (node (lf 10847144907794593103878) (lf 9150593953745941037086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 1130511267736879112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 7674593222366639472676) (lf 7449976939) (lf 7449976939)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 774706001822973982) (lf 2483200005) (lf 2483200005)) (node (lf 11216124835161333678124) (lf 136355548954736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1744981) (lf 1130534361507938372) (lf 1744981) (lf 1744981)) (lf 8892402629997261095088)) (node (node (lf 5301854223) (lf 1116992774085738550) (lf 5301854223) (lf 5301854223)) (node (lf 101717107859607) (lf 7896071253637961613364) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 8707610875103090622472) (lf 15101305037) (lf 15101305037)) (lf 66528440393785)) (node (node (lf 153935386165256) (lf 136350046027806) (lf 153935386165256) (lf 153935386165256)) (node (lf 4228309039) (lf 9298239982621621616704) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 6494001589552452780046) (lf 16443580645) (lf 16443580645)) (lf 3449251)) (node (node (lf 15772016811) (lf 138550008840236) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 1130531059214909452) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 7674737338654227218470) (lf 139104396091627) (lf 139104396091627)) (lf 3457357))) (node (node (node (lf 4764803079) (lf 1134993975838007326) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 9150449846254446313516) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1130534363923857512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329169461)) (node (node (lf 5436219407) (lf 112163272884296) (lf 5436219407) (lf 5436219407)) (node (lf 8120639543) (lf 864791188845625398) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 8560172030501967134728) (lf 778319) (lf 778319)) (lf 1121531563521933496)) (node (node (lf 12819095695) (lf 819741998432305182) (lf 12819095695) (lf 12819095695)) (node (lf 12953575601) (lf 9150593979034708475980) (lf 12953575601) (lf 12953575601)) (node (lf 7986798663) (lf 7674584206371291693076) (lf 7986798663) (lf 7986798663)) (lf 3473695)) (node (node (lf 97318390243469) (lf 138550545711156) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 1130504671472320532) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855504637150434525356) (lf 9076861030542101807152) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408225))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740197) (lf 7527082325669036064814) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101255893) (lf 5460875831733246869512) (lf 15101255893) (lf 15101255893)) (lf 139104664330421)) (node (node (lf 1220629) (lf 963886879429279828) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 8265105215404137693238) (lf 417835) (lf 417835)) (node (lf 942181) (lf 8707908112678497615880) (lf 942181) (lf 942181)) (lf 974959)) (node (node (lf 1466531) (lf 8855355976573503766558) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 9150593984532266614870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 9076545764274534137878) (lf 66527500738633) (lf 66527500738633)) (lf 3457327)) (node (node (lf 61026049777679) (lf 131954281152576) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 1130537657895387172) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436235950) (lf 8707755023276515573828) (lf 131957436235950) (lf 131957436235950)) (lf 3178861)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651726) (lf 16912449614) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353741) (lf 1130538758212337712) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 9076861042636729712710) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155085) (lf 1080959579020197934) (lf 1155085) (lf 1155085)) (node (lf 65424767508503) (lf 8855392014166615818286) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056415) (lf 7231799291609604079624) (lf 2056415) (lf 2056415)) (lf 136905775440055)) (node (node (lf 819742003734659206) (lf 1135043453861691459) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581245) (lf 7896161332227578953792) (lf 1581245) (lf 1581245)) (node (lf 1876069) (lf 8707908114877520871436) (lf 1876069) (lf 1876069)) (lf 8389402689)) (node (node (lf 127005875364007) (lf 9298275992726942973982) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 1130531058946473992) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 7674728330355460833316) (lf 16040943787) (lf 16040943787)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 86866250981406) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607917) (lf 8264925065921484406828) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308438262509879364) (lf 1130517868967493702) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7986913395)) (node (node (lf 96217938911367) (lf 918839882200670272) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968320663) (lf 9298023803242437673012) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353237) (lf 7674638242969750470664) (lf 16980353237) (lf 16980353237)) (lf 66528306077753)) (node (node (lf 1220749) (lf 7084333437505344225310) (lf 1220749) (lf 1220749)) (node (lf 516143) (lf 138546787237960) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 7674674275065304383502) (lf 15906676933) (lf 15906676933)) (lf 3391755)) (node (node (lf 26941055131661) (lf 112161863598126) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710789) (lf 1130538755796418572) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 7231952435987167510576) (lf 139104127639725) (lf 139104127639725)) (lf 3457359))) (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (node (lf 16308920467) (lf 8265096202707324796972) (lf 16308920467) (lf 16308920467)) (node (lf 12617996332616565440534) (lf 1130537662727225452) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 112434676557187076642734132)) (node (node (lf 5436219401) (lf 136347495497795) (lf 5436219401) (lf 5436219401)) (node (lf 106115288719541) (lf 954863182198407222) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321375) (lf 9076680864566774104072) (lf 15101321375) (lf 15101321375)) (lf 2072701)) (node (node (lf 1581215) (lf 8855256897381701435422) (lf 1581215) (lf 1581215)) (node (lf 565315) (lf 1135023662652096590) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 7305793440084505690132) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 130304007577741) (lf 12214452278) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1130533258775068692) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 9076680890955053170744) (lf 7584210991) (lf 7584210991)) (lf 3514795))) (node (node (node (lf 73733) (lf 16107044899) (lf 73733) (lf 73733)) (node (lf 103916265447589) (lf 819750794525327406) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034138836) (lf 6493893499862860808200) (lf 15034138836) (lf 15034138836)) (lf 9150688575524852891828)) (node (node (lf 12147925125) (lf 1117009266760155220) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 9150666024534118629430) (lf 1548459) (lf 1548459)) (node (lf 942147) (lf 8781713103371979554824) (lf 942147) (lf 942147)) (lf 7986864191)) (node (node (lf 10773348927599370608674) (lf 1008893184392675358) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026932878448541828) (lf 9150666047623862812768) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960349040712) (lf 7674674279463350894614) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244337)) (node (node (lf 91277957943850287122137102) (lf 639048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 1130512369261789222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211053) (lf 8707800059272789360708) (lf 7584211053) (lf 7584211053)) (lf 3285391))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 16643981384) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465225) (lf 1130537658029604902) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913457) (lf 9003056050843736145988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1122438) (lf 16913031292) (lf 1122438) (lf 1122438)) (node (lf 134702322458773) (lf 8265006131814288850990) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 8707502788712033533960) (lf 778333) (lf 778333)) (lf 8121147479)) (node (node (lf 3691175955) (lf 1117010363385823299) (lf 3691175955) (lf 3691175955)) (node (lf 1466539) (lf 7822338327135587500096) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 6789041407241773760524) (lf 1876163) (lf 1876163)) (lf 1024065)) (node (node (lf 125906229436549) (lf 8265096195010743402526) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 1130480481410842632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 8707745990788493377558) (lf 136905372803301) (lf 136905372803301)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 3288719405) (lf 123159664394326) (lf 3288719405) (lf 3288719405)) (node (lf 131956429430988) (lf 1130533261190987832) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507191877809) (lf 9076861048134287851600) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11610988677) (lf 954862087988478004) (lf 11610988677) (lf 11610988677)) (node (lf 93696104703966975552176150) (lf 7084369478396991160372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321749) (lf 9002686722688942260232) (lf 6510321749) (lf 6510321749)) (lf 1117028513516011702)) (node (node (lf 7896026205551422750854) (lf 105563719991326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548461) (lf 8855401031261475225664) (lf 1548461) (lf 1548461)) (node (lf 7852630117) (lf 6124994650483552600078) (lf 7852630117) (lf 7852630117)) (lf 14167657960940944228416)) (node (node (lf 1035927981061849222) (lf 112161729380396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 1130484879725854732) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 9002947946860493013028) (lf 68727060930637) (lf 68727060930637)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 1008895937332641822) (lf 11074183301) (lf 11074183301)) (node (lf 131954281685166) (lf 7896026213243641315372) (lf 131954281685166) (lf 131954281685166)) (node (lf 117112149942421) (lf 1130538759688732742) (lf 117112149942421) (lf 117112149942421)) (lf 9224480056519836713138)) (node (node (lf 95668115988614) (lf 1008913531800387648) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653869361651826838) (lf 1008905279020580916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 7674674271766769500168) (lf 6510338135) (lf 6510338135)) (lf 16712130793)) (node (node (lf 1302559) (lf 9150368773764572102686) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 963882476215320652) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 8707908115977032499214) (lf 1892455) (lf 1892455)) (lf 3490065)) (node (node (lf 90673421238059478307651596) (lf 100067638165556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 1130531059349127182) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 7305793455477668479024) (lf 139104396091565) (lf 139104396091565)) (lf 3473749))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864357) (lf 8855446056262632734764) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577716439) (lf 1130538762775740532) (lf 16577716439) (lf 16577716439)) (lf 139104933028069)) (node (node (lf 1225023082331209736) (lf 1117004865827602499) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1116998273120780468) (lf 7896125297933001785398) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1585320401457348688) (lf 9002902895471056437256) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139104664527069)) (node (node (lf 303139) (lf 8855301933377975222302) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1135030259721961550) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 7674737328758622568468) (lf 16040911015) (lf 16040911015)) (lf 3309863)) (node (node (lf 8707709976289488486540) (lf 138550679928886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 1130517865746268182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110620845065368920025317422) (lf 9002947957855609290808) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3309943) (lf 1335429) (lf 1335429)) (node (lf 131403384971407) (lf 123158993305676) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 1130511270421233712) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 8707800060372300988486) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 80396297311661228071944203) (lf 107213927022636) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9002839869819446395028) (lf 95662746697774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778323) (lf 7305577260705321746440) (lf 778323) (lf 778323)) (lf 7986896951)) (node (node (lf 5838921751) (lf 1117015863829921888) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 9298077853035035983936) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 7674584201973245181964) (lf 1892547) (lf 1892547)) (lf 925793)) (node (node (lf 1026919682161262724) (lf 8855401012569777553438) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117661100425350) (lf 1130494775062216712) (lf 117661100425350) (lf 117661100425350)) (node (lf 136355080093924) (lf 8707800033984021921814) (lf 136355080093924) (lf 136355080093924)) (lf 3440955))) (node (node (node (lf 4630585349) (lf 3244417) (lf 4630585349) (lf 4630585349)) (node (lf 4362477613) (lf 131956428636256) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 1130517868833275972) (lf 14430134419) (lf 14430134419)) (lf 132506789224625)) (node (node (lf 918828891447050372) (lf 1116991674574110772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091751) (lf 7527136372163099492404) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369941) (lf 8707601867903835865096) (lf 8389369941) (lf 8389369941)) (lf 2039929)) (node (node (lf 3825377289) (lf 116558836432926) (lf 3825377289) (lf 3825377289)) (node (lf 4362592311) (lf 9150593972437638709312) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 9076473702282449567758) (lf 7852564517) (lf 7852564517)) (lf 3219847)) (node (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 12101532530700077006856) (lf 1130511268005314572) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 110016824881924623630630988) (lf 6789194543922755797030) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424585))) (node (node (node (lf 1006706695) (lf 1116982328389730334) (lf 1006706695) (lf 1006706695)) (node (lf 3557187603) (lf 7822284272944942678060) (lf 3557187603) (lf 3557187603)) (node (lf 16443416725) (lf 1130537660848177232) (lf 16443416725) (lf 16443416725)) (lf 68727597867093)) (node (node (lf 5435940877) (lf 1116999922857476160) (lf 5435940877) (lf 5435940877)) (node (lf 3825655861) (lf 9150593965840568942644) (lf 3825655861) (lf 3825655861)) (node (lf 6376054863) (lf 9076626821371245559816) (lf 6376054863) (lf 6376054863)) (lf 136905641238713)) (node (node (lf 10551960982613777399822) (lf 8855247890182446678046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362543153) (lf 9298113888429124780108) (lf 4362543153) (lf 4362543153)) (node (lf 7047274535) (lf 7305586274501646270484) (lf 7047274535) (lf 7047274535)) (lf 3359007)) (node (node (lf 130304007577771) (lf 123157382692916) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 1130493676355878932) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 9002893910262034235440) (lf 139104127393965) (lf 139104127393965)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 1597512) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 9298239971626505338924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650839) (lf 7674476113383164837896) (lf 16577650839) (lf 16577650839)) (lf 136905641074869)) (node (node (lf 12013723795) (lf 136352529055822) (lf 12013723795) (lf 12013723795)) (node (lf 499763) (lf 1116992771199713334) (lf 499763) (lf 499763)) (node (lf 1843409) (lf 8781587002582412951560) (lf 1843409) (lf 1843409)) (lf 1139548161054572732)) (node (node (lf 1351843) (lf 918821190637289502) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 8265105231896812109908) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870068535266164902) (lf 8707908119275567382548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457325)) (node (node (lf 26941189349415) (lf 116561118134336) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 1130538756467507222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080995317913796782) (lf 9076870042139403075640) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3260777)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 7010555477762724118670) (lf 15033172046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223433) (lf 1130533260654116912) (lf 6510223433) (lf 6510223433)) (node (lf 7584161841) (lf 8707908146763358076998) (lf 7584161841) (lf 7584161841))) (node (node (lf 11476787339) (lf 810743601377476654) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 1116988373153202222) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 6124994647185017716744) (lf 1810643) (lf 1810643)) (lf 136905775538391)) (node (node (lf 100615985488007) (lf 1117024657037197379) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 1080969471202017344) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 7674728317161321299980) (lf 1990851) (lf 1990851)) (lf 8389599329)) (node (node (lf 10847144912192639614982) (lf 9298167906335885885470) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 1130512367248523272) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 7674638258362913259556) (lf 16040960235) (lf 16040960235)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 810737553727979550) (lf 4630683653) (lf 4630683653)) (node (lf 106114751783085) (lf 138554572243056) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 1130537660042870852) (lf 46734814781461) (lf 46734814781461)) (lf 1085498367919390896)) (node (node (lf 5301985295) (lf 1135007172595253302) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 8265006135112823734324) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 6789194527430081380360) (lf 16980386013) (lf 16980386013)) (lf 8121147497)) (node (node (lf 153935386148872) (lf 138549069316126) (lf 153935386148872) (lf 153935386148872)) (node (lf 4228309023) (lf 9298276011418640646208) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 6789194530728616263694) (lf 15638241477) (lf 15638241477)) (lf 3482023)) (node (node (lf 8633859947400709554314) (lf 100067235512366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 1130533258238197772) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 8707800042780114944038) (lf 132507057873101) (lf 132507057873101)) (lf 3490125))) (node (node (node (lf 1543626759) (lf 1135014319085289502) (lf 1543626759) (lf 1543626759)) (node (lf 16308936883) (lf 9298023798844391161900) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1130537662458789992) (lf 1761367) (lf 1761367)) (lf 112434676557187077582389300)) (node (node (lf 3288440841) (lf 13086867528) (lf 3288440841) (lf 3288440841)) (node (lf 4362543157) (lf 7896071254737473241142) (lf 4362543157) (lf 4362543157)) (node (lf 6375989279) (lf 8707745983091911983112) (lf 6375989279) (lf 6375989279)) (lf 2072827)) (node (node (lf 14966579343) (lf 7527091324072197799966) (lf 14966579343) (lf 14966579343)) (node (lf 12953559225) (lf 9298167931624653324364) (lf 12953559225) (lf 12953559225)) (node (lf 7986798631) (lf 7305739396888977145876) (lf 7986798631) (lf 7986798631)) (lf 3490079)) (node (node (lf 130304007577765) (lf 105565330604086) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 1130511268542185492) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 7305793459875714990136) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3440993))) (node (node (node (lf 7305658333200028598407) (lf 15033720928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740181) (lf 8264952088618760306734) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711868629) (lf 5534662808028219293704) (lf 16711868629) (lf 16711868629)) (lf 9298276040563618513108)) (node (node (lf 5704687637) (lf 963886874261880899) (lf 5704687637) (lf 5704687637)) (node (lf 11584834534455200006170) (lf 8855446061760190873654) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 827459) (lf 8781695088973470040072) (lf 827459) (lf 827459)) (lf 974911)) (node (node (lf 1351717) (lf 9150503881753393463326) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9298167937122211463254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 6789194535126662774806) (lf 66528037642313) (lf 66528037642313)) (lf 3506479)) (node (node (lf 91276186993368266130636814) (lf 136352327729216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028197523471) (lf 1130500274633703462) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 9002902928456405270596) (lf 131407344877742) (lf 131407344877742)) (lf 3195245)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715618958) (lf 123159530176596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15034097868) (lf 1130511270958104632) (lf 15034097868) (lf 15034097868)) (node (lf 132507192107217) (lf 8707908152260916215888) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3020005387) (lf 1116988376039227438) (lf 3020005387) (lf 3020005387)) (node (lf 65424633258023) (lf 9150593962542034059310) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728715) (lf 7305586267904576503816) (lf 1728715) (lf 1728715)) (lf 136905775308983)) (node (node (lf 963857191810515078) (lf 1135043458626453624) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980123837) (lf 8855392024062220468288) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 8781695091172493295628) (lf 7315726437) (lf 7315726437)) (lf 8121098337)) (node (node (lf 127005338427527) (lf 95669054717996) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 1130533257969762312) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 7674737337554715590692) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 918821190502998046) (lf 13221568645) (lf 13221568645)) (node (lf 105564995961004) (lf 8855220876281263800364) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544200348022960848916) (lf 1130531063107223622) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16577896691)) (node (node (lf 783713206178758790) (lf 105558351306816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 1008905279020531764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810645) (lf 8560081958509419560968) (lf 1810645) (lf 1810645)) (lf 8121032761)) (node (node (lf 1548437) (lf 783713201413275678) (lf 1548437) (lf 1548437)) (node (lf 516127) (lf 1008922871206674504) (lf 516127) (lf 516127)) (node (lf 15906676901) (lf 8707691943194918322190) (lf 15906676901) (lf 15906676901)) (lf 3375377)) (node (node (lf 24741897609229) (lf 123156980039726) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 1130494775464869902) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 7305739412282139934768) (lf 139104396091621) (lf 139104396091621)) (lf 3539279))) (node (node (node (lf 4764917767) (lf 13087653934) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 9298113870836938735660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672278) (lf 1108015258624950299) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104933028083)) (node (node (lf 1225005487863463944) (lf 138551552344136) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 136901614297269) (lf 963870381587365942) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967038111) (lf 7674737322161552801800) (lf 14967038111) (lf 14967038111)) (lf 8389566573)) (node (node (lf 1843359) (lf 9297978755151535980574) (lf 1843359) (lf 1843359)) (node (lf 581699) (lf 1008923970718318670) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 7674728321559367811092) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 130303739076749) (lf 116560447045686) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 1130537656821645332) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856700463) (lf 7674737348549831868472) (lf 62129856700463) (lf 62129856700463)) (lf 3162467))) (node (node (node (lf 598025) (lf 16107724912) (lf 598025) (lf 598025)) (node (lf 103916265447573) (lf 7822239238048180518958) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354475983060) (lf 6789041405042750504968) (lf 136354475983060) (lf 136354475983060)) (lf 9298262528114529304756)) (node (node (lf 14295408773) (lf 1117009263874179139) (lf 14295408773) (lf 14295408773)) (node (lf 2056381) (lf 9298239977124063477814) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 9003074032256896827400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1720439936224313406)) (node (node (lf 10773348923200854310916) (lf 1080950779504345118) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276495052932) (lf 9298240000213807661152) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196222757368004680) (lf 8707691947592964833302) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375413)) (node (node (lf 97318524510375) (lf 14227767368) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 1130517866820010022) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 8781587035567761784900) (lf 62129856946257) (lf 62129856946257)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p24260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dfc36281951e6f07b406146c581ae343c1af87630ed2205c3c987a10f5a0ddc1c48457027a1b1479b4f818876369a7bfc2b91e3a35ca7bec3650a6e01141be837f07c20f4422184a508ce3dee27484829d4b0d9c2ae8ea49ef33cd46cc4f778402073c04b81b69eeb14b46d34f738c860c327b8c62b0b153dbe699812f1aaa054c77a4f6d8f2620423f0c8170fc213fa762c1291ae51ba62e885d50dd23b127b5c7d1101d3da640a88089ecf11b479a4f658abe14dc2c74ee180923bca3d1c453050a19f2394c0910185015e14a8f490ab205a402a835f057235cc0948d55027a343c2c785371b3a0f1c1ba87a30f3e1f4440a87670e521e9c0cc838903da042400380571dc13d8e0b480531dd3155c7744f619b320adc0d34f5f86ba00bc1bb4f5d88ae0a540914f5b8da636627aac3651ea93d660da830c9eaf05a42ab82a1032d3d56024837e9ea705a42ac81969dc33b84699473d8ac23aa2047c73d011d3d3e21a844d06ee36727a5cf4b1ae63d3c15b812d1b313d4640e87d509cd3d3e2b08f4d82e2069a7a5c56102e20af40d34f49804e00bc0158d551b3a11347a3c3650a6e0dfa7a2c1f103293d0e1048ea29e8308240d24efb82d23bea78acf150ed13cfe00480190a82112c1bf4f3d809a01c40358d951a6605a405b81949e773cc40ecc6bb1b4d07360ec81cd06193ce608783888f53397c3d44f379b4e10ec6aa4f35825a35ca799c7930f593cc600480151e5f113c14281029e5b0d641754f2b8fa21d9a794c6b71b513c9e234857f1b46148c0ee8d9d07c602ba234c51f0afd118e234846309493c9676587e89e4707cc0ca4f219a663c7e0a981209cdb01d473645f586ca17d278ec1291e37035c6aa8f19827a343a78bc2a11e153c563c987f30af53c4e2aa845b07110b1e2b4806907250b161628301058d023629a86cd0b1d015e02b808d000d3b0e0b38ec29e1705a47854f1182d20a6c0cb8ed50b013c3e006800902393c36004811e9e17153c02e81968d8b18fc36286a89e130d9c1c6429380de0e42147c29305f60a3a3dec0750f793c1e235838c9e0b1c4c781c7071465049601c8081002602ba090c125002a0482491c16f00860622340c0b5016e248a33dc6810a0a19ea780c8210edf200c3b74eff8ca2194c5914efd8a9a15fa77dc7610f4e065405b8ee49df306ac0fd4447888e129268cc0a31a313bde1a382be9deb03ac08f4ef381d6040a778c10105193bbe04880be8d57024405746a78d4e14343554ebd86863af23c4c8130f113bb63f58807902e201a775c091018106be0b981af00493ba614d81969dcf07b42f84ee58ab23b8e1af83869dc3022c0614edf86be01841c44edd84a60c3276dc1710ace146a405c0f108c610ca3bec80b0ef93b662be8ed7832a3b562f987e88ef720543bd4e9b802a3a6a5efcc2b04ca2f7a3e2c8130f893b4e1b2803f06fd3b4628d86d90c8a1292767c2f70f2a209c3c54ecd86ba0dd2765c8150f4d05fe0b3817e9d93019404146418db21902763c35d0a460e8c1ba4ec5839e0c32320c64109493b0e1328525006a0602760c6750ddd3afe09c833702160532338c139067602e40a746638ce2198c28d4ebd835a08dc10e4ebb88be1cd639a875296ff2dfc596870316612dfe388870716fd1bc626086f09d731b5c37786f10c7e14ec28d4089811200240434eb780ca021a75ac04906f51cbe003872f0e591d36409874c9d6714dc1bc4eb18a721632757c6070a921602756c52502fd3aa60b88ea89d570d9c7414ea9856a069a753c62f0b213a9623583929d4705c42b081a49d43025c10680be9d3f1a5427a857e9d3b047c74dc01b01813a6612d830c9d2f094c1604e958092040a749c8150fd10e3e1b3838e89db13b41ea841e9d2314f41ef83789d1f1514025837c9d1b1f443d14e8b82a63a2608e801b017d1d6e40b875a9d0f054c062438f88da0e3a742c55f1ced3a0e23683929d0303b41864e71808e0a1c081475f82a639c2399c7330ebd39fe10281ff061939f61dc84a4813302640604e7b894a0bfc0a24e7986ce0e3a73bc367072139d62b2856d043139b61b38e6c94df1c3c3828a6e9ccf0d0c1ad474f9cce1d3a1fcc3f91ce71cdc3aa4e718182006c08e4e6f8b2e17b2736c56d072139ae2b581a681df03bc08e4e6981d60472733c8270fa50e561b383949ccb0d9c2b683948f77209c3dd47f990161fe2731c4b507cd20be405882e9cc31b5c3784e5f902e1e823dec56d034d1cde39b87bc9cbb1f543b6c81d0ed91cd639a87c89cb70c6c7234e3189fe38c43cf4e59800a000429183750afe395e3d088170fd5207e3c18813103d39560d682188b27140435245918b2214042c94e538a1a144c2f64e518a02140c2f64e4f8ac61a92400c737100139361648e4b860e0882724c17302ea0c32723c1ad03cd391636b83290b9e1bca721c00b0181390603580c08e8f1cdc3a280e28e731ce43a34e3f84e21e5c3c0c81d0f0138f61b4836b094938ee03983909c73094c3efc1ad06420c323cec24d054917d62a0837e8be720543b040c78be6142c2fa40c5818a004c063473b8e761e723bcc73b0ef11cae39587df09fd20ae0fd882b0eeb200c3ba4771904e1dc240dc81d103538de413874e9c6b20b43abc7dd0ead209641388249c6713fc3f48e31902a1f7a717c3b507c9) (q (ReplayFast.packedGroup 6 0xe841af8481086a11341ab844f1b3a369c35d802f06ee0e4672b8efc84ef147c308857c80af368402b855f06ce09dc1c88caa84ef368402b855f06ce1fdc3bd827705423a746d44e3b80e63e2a3fbce3b1ae51dee13b816900a63a746d48557032e1da43c988111b42015c2af87f706ce1dec0398d73025235547988da70c7a1ac47a4869488e30d9c039847107253d2622b838c9d3b368402b855f06ce3c1a13bcda100ae157c1b382771b291fde02b8da10abe0d9c3fb839180d20e423fbcd991956015c3bd80731e691ad602985570d6a3daa3bdc0571d0a368213bc0750721015e6d0827700ae3d6a043c6250b19015e04380571956019c6ca80651ae60a646cf855904ee1abc0268da10d8e1b346d48da708b618f434a880d0ffa1d947ba405784ee367c02b8da107363674369878b0ef512ee40b87f6810f368413b86d3010d09de6cf8057097609dc6ce839b1d3909de6d085910c4a369429b858f0aba09da25dc0890975070e0e18529078e3e3225dccab1b42015c1cd8d9d0f1635546cb81291ae614dc25d80451ea912ee1b28bf306fa0dfc25d84431e920f447aac0d71a1d3d262318f7b09493a260b48f53032a0a540f68e889d8b3b146aa40879e92021c6554f499b3e366402b8da1073636743c585549e8b112c240478b8a6e149a3bdc5551b3117c60a9811e8aab04bc6aa4527889a3d52159c8270f160bda13fcd730483366403bc12d1955015e6d0805700ee0904369806f1a6601a465580190abe03446cb85910c4a369478382778dea36a2120c069195601cc7bc40778112368402b8f890da636846558f4900ae3e242aa8d951b3e156403b82771b2e01ac6998169009a2fcc1ac82ed05d6094c14a82b1048209fc18682b303321da43c987ad1f0636943128203048d0ace6cb8da103da07d46d2855b0c4a16742f842418ab205a41af8d55048206643b18769102e1e4c3d087ad1f0636942ad86250b16147429b8d9d0ef60dda120c1ed03ea36942ad86250b16090429a8321052109de035820181a234ca0e7c1691e8901de2aa8d9519563e246cf804d17e635cc03b81291aaa3cc46d38f711b523e046cb835905da0bac13b827f052a0acc7a9830d04021d8c11f8247102e06e40e785f90c4a1fdc2934f819ae63c7678e8caa8a4f36946d185950a4e1b7c2d8420184020c8c1864f7d8c7e1a8a3bdc5370a6a3e046ce4555995601b469980711ae63e246cf804d0da604a46aa8f311f2e155417583591ef915566d3835f052a0adc6d485551e2618f43bd4f9788ae116c6d482b70d4d3e260448cab1b323de40358f949e33032c78c4f838aa20fdc7714f7d81a2365a7bac2991ea53db60b887bc9ed73ba431e8f338d2a3db43b44f1f8d3e0b12752c44f0909015e02b8e9d811232aa3ffc36506fd1dee3d587d1101e1ac434a45e78076020227cc77b0ec113de29a858e89e700e404140579b423a1402b420d8532065a02bc0571eb63ccc6cf41cd87c60e02061c365008a3a9203ec4f709ea13c422d8f13053a1eac7b5869480af367c7998d99041a365c03e805500ae13e427b84f109e60d6417582ed052a073468780cb1f1234cc6ca8f530ed21e4c3d68389018635cc0a98e9c81870a5402a8f530ec6205c396825317e63dc409481091b52355400382b304fe022c1868201018507361ac82ed05d6094c14a805517e604f46aa81291ae63e5c15a82b11b5236540e68f1f1ea608fc1248d330ed207b42fc86250f2636943ff83f70bcd3cce096812f1ae63554075813d1a1e032c7c48d331b2a054c799811f08de36a21abc44d089e3dd46ce420d81ae343c0688d3300ae2fcc7c18d991efa36a47a18d9502e2158475481a5034e35cc108820d055604a41868d5506ae09fc1764f7d8a3a2fcc7be8d9d0a5a369c31f8f991aaa04a46b981531f3711bc15c81209f330a14227867c9f2f0ae41754f9184fe09dc1864f879e563ba202bc0571eb63e447c34ee982d23ba27c8c0570d8e36a47c88d951e663e567c18d331f27032c6874f919f123e0c6874f3380a60a6c7b88f531ae61da47998f2c9f1f035c68780d10d8a34ca7c6c5950b6538c62ca8e309eff155c0b481951efe065a7c5c55f1d553e2606b80cb1b2e3d84699405780ae3e1e7428d9e9ec3081c7514f2d82a6155402a8e9c80af015c6d480551e5a36547b88d7302d215547b08d0f019634cc0a98e9d0f561f443b38f53032a3dfe14a81ed1d153a761af838908ae3a727b8c35f05423c4c7a98f2b9e561eaa7b0c0571b523d0c6cb80551e3e34cc02a8f831b320d6417582951ea61da43c987ad1dca0fdc6d2855b0c4a39442c54f1f82d2155478f4f4382d2155402a80d101ae34cc6878f1f9e3e1eac3e887671ea6065414a82a103da3a2c6b94f2d80ae36a47968f431e971bd46d24f2d9b2e035c68785611f0636647548d7302523dfa78fc35f1e2635cc362c1531dd5015e2ae80570a663dc43628d969d4b0f8c1be46c59d4a3c7c3628d949e3f15740b88f6101a234cc0968d73057a11bc78f43e187c20f44252405780ae3a967528d9e80af3d2c6ca8da30d8a365c2ae8f871b32015c79646c581ae1b146878f831b313e1e096812f1ae635542378f831dea3e166878153019634ca7c1c12f1eff04f46aa46c581ae343c0688d330122156402981690aba2fcc7a48f7d1b3a) (ReplayFast.packedGroup 6 0xd941d08d9f01de365c120844d00920dfc28e85090a0214f42a08da31b4e0e3422b846b08da36a46b9854b1ea21acc31e8695101a1ff43b287ef1e1615ec6ca85fb00ea3d046d24241848232ac02b8077074e36741b283a11b3e119c236807304020e4c6ca85470ad215946d48da508d21da43c987f30572369c29086b308e3180c2bd446986ca01cc1c985651b4a05a42a38197032a0a540fa8f2088cf3b1465544518ad23c1a120ccab00ae01dc1d38d9d06ca0e846cf8451089a01241bf850104821fda228cd990aaa32aa223c81d0f85022e228844680ef03bc6cb8cab00ae2fcc03b808b08ae11ac2368da91ae601440968d9908ce3d443d18d9502e201d42b687bd034a0aac0948e7f027e3552233c057011601dc2358f28839b152c30b408b80ee32ac0e68f3100ee022c6b9846700e636a41b383930aca3d2a233c077011635cc13fc56908e1041e1ae83768117073402b827f1b2a153c0458da91e2e1da43c987f3020e15fc29085231b4e367415cc6d11e89041e408808b84fe365465581cd00ee1b2c0948d550572022c79e8d9c811704a46aa856900ae153c0b4836717e60d74291802f0afe1fac3f48817102a1e84396876106ea3d3c78583bb08fe0a5408384eb09d21aa400385130c8a022c73e42b98ad20d9c02b8f3b072509fe3bd8076841b180c2be41cd995636640e6804d00a2013c7b78d72839b015c6cc81cd1b521ae42a5807704fe08342b685651b2a36943018f10841b01dc0ecc0730729073603b8569195604b42388d72834f05a40cb407d82d2153c106407781de365c65580571b3e0d7c2a6805500ee01f422b83890f561f443b387f1101e069c77e84f50a42148c6d38d9d0da2112c0e68f931a660d640ec8d55025235cc237806b08d236a47bf8d9483b30a1431f82e71b520a5434a41a780ae01f40d3846f1e51069e02b8f291ae61abc6558d9f00aa01dc02b854d06be01f422b83890f561f443b380ef1b2e119c0d38d9502d2065c14a81291aaa0d64173828503b1080e2cd8f76834f35cc6cf80ef1b2e05c415b856b034e068c0368205041234cc0ad8da507ee2774085892c80fb367c03b8cab00aa03bc6cb805700fa36a415c8d731a1e36846ca8809052a080c7a986d10ed2369c3c987f31d412026655812110121eac3e887f11e323e12404ccab00aa015c2a688091a663e4c78c87e9102a3bea78cc0571d423bf46d385231b3a112c0e6c0450399080e02b854d06be2fcc14a82b1055a3d4c3b487930f5a1fcc1c38ea11dfa16046d3851d0a4617e46ce85db089636940638e53040619dc33e8e9f864a0c326d0cd9f00ee0ae46b980ef1b2e05c415a80711d5206842b382071b4a34cc1fb89fc9a1f01f4408cd0f1b5120260358f2c88d30ad417542b980fa36a46cf8077195601541af80571e26116c3d587d10fe23a846d386d10d6e28aa03ecd9f00ee1b2c03e82b90d4d01f66cf80771ae61b2c6d040779956015402b8d9900fa365403b8d7308d211bc22b8da90d720a6c3d144699b3201f46ca80771ae632ac02a80570a9a03bc6cb812f1e3a35542348013001201ac6998efb1f263a4c793407d9b3232ac02a80570a9a0d7c0778d9702e2202422b83890f561f443f8880f102236a435c8efd09ea01f434a8d73052a01c40d082071f29204665588091b3211bc79a48099b3232ac1208d7300e204bc6aa84699dea054c78c8d32839b0d9402b854d1dfa11a428e81cd1b451e8e2a78169032e1da43c986178fe6204474f420182e23c6a077ccab00ae03bc1b382010d5e1e8c36586d11e6236a46d386170a96148431e857b0fd220543b088091e863d241c9845708da1a546b98f51852a0a847b68d949e9315b42b28d951b4a3c8e0b48f22840332ac03f82009e87015c03a806f1b2a073c6994f3d889a1202100ccab01de08046aa81291e7a35ca798c0531e6205c46ca4f3d80e63e3a3e4c7c910261f32100c0ef040211ac6d48a071a1f1adc02b4201840236640778cab00ae343c6b9807301d6048c15c8da90902281c22786b31b4d343e02b877b1b2a343c28685010ad215947cc8da91b4a369c3598f171daa3aba687c0d11a1e34ca798c05300a236546b98f1b856a1ef20e7c54f039d08060778cab1ece3c6c07780731dea08046554f1d8d7e015a78dcf351955343e03783948423148c2a486070af903be65580571b3e0d7c1d0805504221e8c36586d11b52369c75087e9102a1e9c7898d731a1e03bc6ca47a3995636640978f1b19550d5e7a887c2842332ac6cf805500ae0e842a6835f042236541ab8d990f46115c1c487ab0fa21d9c3f88f53039e0a5469982e91e3a35cc237806b1e8636a278ec057074204a46aa82851b4e3a7629086bb1df91e8e1ab8d99042236546cf805719560e842a68e9d1ae61e8c6d48d0f0c2e1adc2c04ea18a421acc77e4d0f80aa015c1d0854d06be1fa440a87610f4e0e1c79e8f428f4708047cd463f8c7e15043d14357842236546558d9f00aa015c1d0854d06be04b46b9835708de115c6d48f8707110d5e6558d9f025e0d5a108ccab1a1e366478e82109d3b367c6d0ccab02520d5e1ab8d549a1f367c02b8cab0742015c35f8a06842303bc6b9414183a20c32077c2b500e22fcc06880d71a66343c0a98e8b01de3a841088141061908060a982008ef701d4732435780ae))) (q (ReplayFast.packedGroup 6 0x1cf43ae8e8d1d9a0eec060815f083d1cf629880891a0204f46b881291e221cf46c94f238a6e0ae26ccc0491b310ae602282b88aa7154c7914f418286375479ec0891a0203446a64f378a723cd6140818e8f7b04bc6f6414382861ef47138d2301120364680459f876a167a759c0d91c4d050e0a187bd8c5e0ab23d6c0891a023acc1cd80451c150ab627784248287389c0448d0102860ab46dd87bd0f590ab60448d01055a1eb60698d4c855b0ab43d64f2d82a6364a3d6c7ad02a601ac7754ea780de3a123d6c1931bda364c162829913b10ab60448d01074a0e7c7058e1d008a14dc3ff8ea700de11dc3f3414386b202246808e271e5a050c63080d31a9a02447938d930da6054c03582eb05da02fc15882ad0fbd050e0a187ad1e6e38720a1cf2d028614d412485870dda27a4503871914113b8e29b8e0a82871eb470e81431e6a35c23d6ce2b0112340402a855107e23b8c06987ad047e353423481ed0f7a06546dd4f3b9e42364a79cc6d30b213cde2af86d30b1d3cd60448d01025238ec6c94f318252364a796c0891a021b4c2c88ea70c5e38741cf8e269d4f02246808f651d4e382c1d28e269e570224680812d025237b41408d7083a7074c13e81889e53072c1864f27811234040948f25827a35c2759c0891a020e7c1cd8eb29e4304a46b84f1d80d213ca30cc619073a15f278dc3c113f53c6601e818c80ef01dc7714f139d9a395c2be41c1806207040bf4f11806e09940c04f0b807a3b2224ac7c509293c1e2a1818e9df7019c1f74ee58a0239da76cc50103193b5e1908e469d8f14e40c64ec58eb63b063f5857c9d6b1ff40488d228e7b1cf46f64eb39c4e382c29b82b89d6300e41c941a58ac214e47a681a5031e19140c64ead8a8a063a754c30303cd3a8603384f29d2715140c64e9183aa0632747c1b903aa1f746d64e8b80c60fba741c7fd0f3d39f63018e2a9a670f6421344998a9e34ca1f7c03d01010fa61f4849907dd20362ac806103e60fc440647fd8ab201842f98f3703290e4629183911029084e10987fc9aab355440a4e6b8a9a1fac3f48e5f1d963b1c2018ee28fdf197c28d41d183a2166e2cd80928f9b1a543e687ee836b06d428d445388a60e02726c50b0ba1024e04981b69c8b0efc7634e43896e1baa71cc51f0c1e15e203ec05d00f934ce0e786191a6536a625a83e49b4f148435e857e902b00cc40a4da58a5a041a6d1c10f021a25526d0c1a71e560e22360c2f90591160e29b837c8b0315743608f7c89e3160c27885809b3f1fa42bc4d9d8a42065a6ccc4530be9365e0348e789b2b0d1c7264d738d9a11526aace57104d34ce76a88269a1f209c29180370fd6397c0834cab8a9a3b8a0e7c059039d2fce2a78194904f148c2be481d8aca0e5240bc6b30af520561e08ec6901b203440448138a421af42c148118a7a0df2406c7ad08d20652401c2090ffb159c0d247e78abe0e52374c53b0dd10e362a7838c886f153c21b437f8a9e0dfa3afc06b1d151ad6035875e85730d9415c460185361ad20e1c60103851f963688f988fc70d7c78947dd82ce3ab23edc6d71d81052609c8148829f04e40a7417d82ce05f20c0c16703010dc61ae837086e70d741b94151827205420a6c1390299052e09c814a833305a40cc438986be0e220cac16903291f463ee87da8f6f1f743db40078fa2001a3d5c7d10f551ed640187b48f63200c3d8474590061d123d7c8130f5d1e0e40987828e632074398408f903a023a3d9c81d0f651e3e413878e8f0b209c3c247cd8ffa203227fc7e709fd1f2e3f284fe8f231f8c27f44958f9a12523c7c7cb09290bde3c882f68f1b1e3c17b47318f1a0bda003c731000d144e28985d2901f1594784405b80b63e0a405c0611ea50b1e1b382c685270d9c149436b86d6202a404c0611dc91bc636b86f08ce3135c33847f786ca3ad21c7c073071d1fce1b28e908fe30d9475947cf80e23aa23e4c0731d551f0e2b08eb08c8f1b6432341b782e606da0d2c1710349068e0b881a287730da41dc419182de06420c7c16f031d062e0b7818a831b05bc0c641a182e206821bdc36506f50e061b283808b3f1b6c2cf46ef8dae1bba376c6d70dd91bae36b86ea84bf05d412f443386d610ca0c4c16f03111bce36b86f286fb0d941be437986ca0de2120c07104811cf6038873c840705cc10147bd80da3d823d3c3651d1d1e8e2608e4485730f641be41eb860e0c0c16041978a9e05a415c819683cb079417e81ea8f4317ec2bc463f892a0bdc31f87ce8f2701a404147698aca39da3b2c5970ba11d860a381648e5b00ec764445f8a9a117c7498efc818714f406146a982d215341af8efd0fd220543b087a71e72065a322c3471c7118fe3ee87908c2f00ec2aac0670101015e044805688d31e4c3b444678696059222fc16906be1d843d381971eba0e221dbc3b707d510e6155830c886f05a475781f31dad0e4e0318082871b05a40f986071db10e1e76a857c807f00fc7644375806e0d7c3b18769102e1e4c3d087ad06e90dde01b835f0fd61fa440b88150f421e9c1bac37506ee0e241c38439086e133c1d984950f92117a1bfc6b91dd20ae676a857e848305c415e8e6a81df390c04040779e4a15f202bccab00ae01dc1d383a11b3a367c1b280ef009a014c0288d951ae615b474140ef9956015c03b83a71b3a) (q (ReplayFast.packedGroup 6 0x38a4713855b0a72072a015c2b3008200ac3b48e1c80570acc020804f042636ec0448d0118c20dd47148539084635c40158503019203c46c9859d04ea0a0c13e8e2d0c8606341bb845f1c160d940d7830d02b20ac408e4377811234042ac8053009e1e7c2f98ecb10160e2414a845706ee049a321c0891a0200ac027800b0096190c705459d8a06022468084231ae200ac1ba8e290a720acc020804f042636ec0c7800b0096010c705859d1c5a190e741845e8b3b348c020855b01123404367858b0c463aca078c0891a02108c79040c98a06022468084231ae20dd471485390082156c02782b302de3184006818f04ea0a0c13e8f310046006c07886470a361674186821502b20322281c0891a02108c3de8d7088bf10ec6d2442386ea38a402082b3009e084c6dd80471e6e050c075855901123404029804f02a617c47348457052a36821bac2b301123404020804f042636ec02983751bda050c0978d71050e054c7348e2d052a1af46ce43758082013c1098dbb0ab20acc0448d0100a6108c79582810506364c6b88e2d06ee14842818e8901123404020804f042636ec2ac82b300a6317c1ba8e0b009606340628eeb04163b5a211c041009e084c6dd8559011234040298c5f0846364c22f8d7106ee190c71685430da2063c174804b052a382c0d3852306e9190e6c98041009e084c6dd8559011234040298c5f0a42140c0c7804b1e1e382c14a8375034d140e29080891a021564029804118be140428185451c1610ec1ba8d0f032a17e4773445f856602246808041009e084c6dd8053008e0a1c075818f1c5a147435d845e884702246808041009e084c6dd8053025235c40238422856702246808041009e084c6dd8053001201bc0358e1d1b260acc71483a102523cac6b88423831e0a1c28e8e2d0d761aa2159c04f00d6364c00485391e56063a109c06d0425050e0a18dec809f35340448d010196348c09e804e855b010431182ac848b0acc3b581c68397188c2c6405180860632027cd71011234043de8d71039638a479e8dd50112340401580511b76353402780410196034c6918e2706b213bc3138d331c16108c29183a7077602b476682450f3e07b42f98bf289db3b343d488088403151410041cb811234046a681cb0082189479c43d58c46389a1e6c0471e6d0836321825e840f01141bd41d38a8a012c1c041cb81a237520e0c59d036d050e6c98089025a3402084c0891a020e6c771858c80a335340208567011234040658d231e4e364c3e78ded025e3c92020c20700a2364c0208d23011234040658d4d00d6074c0448d010082348c1e680cb1a9a1fa471581431c52072c6d681c1021237520e0c5250a92181c76281c0840f38ac1e681431c52072c6d685250a9208320e5c0511b26022468081cb009a074e02980551b7638742368e648397022468080411a46050c7148e2b0196035c6a68dd50c0604243f483d4821301446c98e2b028638a42a485f30d6a3a1c14a8207034e36ea028c3cd011234040208d23028638a46308051021236b4094812d1e56036406580d71ae237b47138d4d1baa011c277835902ca063c0c481d305ca0bb40aa851d03960a54357830d032e0aac6dd4287808e0a1c78343d5879a38ac0a18e290a9215f4413851d0a42382c716844b0403012c3ff4109811234041e680411a4638ac0a18e290a92149406c8e2704023874106809f86be059c02880290fd61fa43ad8ecb0fba0e24084809f0e5d08060a18e290a4a0f340448d010082348c0148e2b0a92080470584ef084a107c2fc83bb1e250f361ea83cd1b250f560a18e29011234041d0838f1c390f360a18e29011234041d48e27074238741d38e0b18c204a46b8844d09de1fdc23e83cd07aa11962328461094908060448d0118c2032c6a6806f09de39e4276841f08ca11841e684a48083050c71480891a0201041d483a1074e389c70e8e0b008a0f6415c837b0a0211343e48f3a808301040448d01009a01440278d930d8a3532020c1431c521d746d68525008238747158549011234043b38e270c0a034c2be8d4d0fd201bc2f9813d1ae204a409783771b2637b477782010e791d9e0a18e290082387471585491e4e364c3b382b91c1604f46b884ef08da11f421a86031a1d1d9e28087c88ebb010470e80891a02010c09e8d710eba353409480d11b2637543e481d51db11d7609e8d71008238740378eeb06ef022468081291e5906960fa8bf28083022468080551c56050c714854918be069402280411c1635c4291875d0afa04a41bb475d828639f4714473d83da2fcc6dd4733889a1fda298c54505710dce06e8dd4834b0694705853106e6389a298c0891a02015471581431c5201dc28e852501ba36b47488dd486e713bc1ec841e80ef152430283f100ed069609e8d71028638a429180891a020154715854918be04a41bb820c8287022468081431baa037471380d71a463c8c705802f1e823a9c70e87ad034a010c6d6853106e63b342a8c3bb0eb90dce0218dad001202443cf87a50ffa1ccc39e8dba834b022468081431baa037471380d71a463c8c705802f1e823a9c70e87ad1c56154402a81a51b7607cc0ca87630ece397c3d5838908ae1d741dd8373086a13bc23e475d89de107a0d2c0891a023c8c705802f1d4e38743d6809118c201b40d28dad0a62) (ReplayFast.packedGroup 6 0x3e2e1988f549f130c041444f8787fe03927c2c6db03620c327b0c4d91ec107f63ba81fc9f0702b47b847478e8e1d527c0c3a11bc93d4619d814e8fbf09543ef40bb817a02ea0bfc17f1ea1318607e8c609eff05dc1444eef9dde00243554ef186463bc27a8c4b10b5a3d4205dc0bb00493df657a810d12b53dee145828d008e06327bcc66d0da93dde19087df1c92095c28d4f758ce20cec3bc4f71898605127b7ce8d05213dae11789ae80db0864036821c836b39240da830c947b08ac1178a3c9ecf010c763406d80da3d327b2c25706193d86059814e9e5304440a446818d02285a13ac32104ea3ca27aec04507013d6e11589be9eab02d426b814e9ea704040a24f5181461cf6201873c9e7316b479c4f4f8146038a7a5c327015a079a7a4c79506a13a460218e909e8b127c1f24f438642040405681449e83146c79d819d05813cf632587e0848f07940f481ad048d3cee34c869d0a353ce605181c69dcf0c8411c8185035a078a771c5e90bd6146a691c4c31a4539ae1cb8e6a9cfb153c73e41bb862606ea03bc39d00ed0e461ce83908c33153430c4d558746355224cc3a30931389e3378e269a03150468047a18a921e826b8c5211dcd14be2978ee28be310046b841a580d617c209dc0530349023e09d808e8e7f0c9439f409f80c2027a22fc03708bd1d7618b875c8fc714e40c7445186ce114202fc05f0fc53c8613d8f2088a715042294e9380963a4a3dfc31f0f7d207e262881e9e6f1e9c06181e09e6303fc0a24e2784a604047134f2d8d321a742db4f2b862208bc1a84d0186f2130c6804f278936051275dcebb02993c960a780c901c91d06269810d02991cfe33586ec85630c84158828a84fb038c39f87411c6e1ecc13e814e81170124045859c9e47173c37842f389c6059214bc29703ed0aa61e783df09490a9e15482f3054d052e26b83f902953c86076820c97e7014c5f944538092114a3d0c51f0f413c4e2ae86c70b1d3c4623586a69dcf152c359857e9dc709ac0c043878c06209a14cc3870329065e14c81969db3014c1c64ec587763ad62918ecc87af0f5c3d34e8d80863a32759c04b1d113a7e3858b689d1f18ac2b08dec9d1b14fc0ef818c9d13075c3d24e87869e27b2741c4d9029d39f628f857c9ccb3c144f94e358e1a28c2716c6d10ddd072e31181ca9c57165c2ad861d0bd938a632f86ee9c4f0b7c1464e1d8aca17b2705c061071937ee29e83d706f937b6299858c9b5b36b437746698cd21bba6eac50b0bad36ee0d386890af536b629a86cd0b111fee3fd8e8d1d99369623582c28fb712f419287da8b6f16dc2e0851a9b430cac262881f1cc2197c6a64d9d82e605c410b442b88e610ac2424d93836608726b8c4a90e7935362df85b50a3519ce33286730a3534ce28685010cf9348e0a28d9907d134062a08d990ffe3186054814498bf37ec675839b1c1920ae1cb83a51989208e25f8669103f0cac37747fd885211023acc4c50eb1089618882250ff9087e03784728437087c181821a8ffb06ac0e347dd8b8a0f923e7c5e503f51efe25b8e608f7b179441586fe834715ac0d147b7885e03ca3d6c31f1cc11eae03681a08f5309fc73282c08f4b14fc0c641af83f606bc1fd4245835609120a8c6ff1c6a05423bcc1fb0eae1dda3b3c5430a7e1bca3aec5ad09621b923acc32b1cc11b1639d87b884df1db43c086c483770bd40dd826e8e7b0ecc1e546c5838e0bd413846a98cd61bba247c48f0881190e0cd8ef68b73170c2dc851a88470ca4211463f84a60a322cec53d0ffd140e24f83ea89db0ca4248c4b70ddd11163c48752884712dc1c443d98ace068a1eac1e10a7e063a1c4c5c71cc10dde3d983ca86eb39cc1fd43738ad23c22159c81f04e10ac618381e2855b0c0c0f1427d89220f2a139c445094906fe0df82728397156c2c641af8ef21efa0bfc7b7104505661dc84a48287011c0c4410980e639e2064c7450ea9027e2ac8194809f19f433b82531d3d0106214863e805b03b412f402b8082013c0788e1d00820224680809f1c520ab4713802b0c4a0dca015c09f1c520ab471380410ab6013c1098dbb01920224680802b1b5a00b42c68a050a3a14dc705840b082613b204fc0c90082013c1098dbb0ab200ac6d68525021201ac6c981431c4e05645028421013e1c2477e409f877600ac6d685250082013c1098dbb0ab203240448d01005a1fac04f8e5f1a463b341ec8e0a82b300ac6d6852501920224680802d0082013c1098dbb00a617e4313857d1baa1fac3f4875b0be605fc1138bf282870324027810900d6050c0158dad0a4a01041098dbb0ab20224680802d02b217e42be80d901ba1fac6918dd50eb60d64747820b047d04260158dad0a4a010402782131b76156406480891a02042471381590bf215f406c8eb50fd105660648615140904260158dad0a4a03240448d01005a013c0208109140a05643ac817f037208c46ea820b048505660448d010082013c1098dbb00a617cc3fe8bf3012e07b40158041009e084c6dd822d0ffa37540488243048e0c6c0f44109805636b42928041009e084c6dd85590192022468085f90c4e15f46ea87e901ae3ad2064c04f0082022468080f11c3a0e840648e2881e301bc3b440c98082156c0448d01073e0f54084402b8082022468082b300561da470e83a1073e)))) (q (q (ReplayFast.packedGroup 6 0x2396129866d0cc23d02424c6db1eb120861a48071042d206e02788198632399a3b8c3371ea9199636c8f648b3726bc1188a2e8693087410b85671e99070619286a8812f025c0e042f785ee1dc2027c81902ca19940c183250dae013c40d82530692166c18646e19f72341406580d31a25166e26283250eb2207c2cd86e09037013c40c86651f360baa40cc665064a1b5c027818306a613143ac881f050a09e47ec81448ef3068c5ab44c389860c8c63047719f3a2cc2332c66502ba39923b5c5e709e60512332c04f02ca0b8c59641338ea61d3409942ef9c7a130c47241fb8cde3bc2028c1fb00a20a22112c9431b3e2a020fdc2890a860a32027c2ef103e19ac3328f7f06460bbc7c986650666013c40f866b0eb216840c181fb0ed62df47e681ab1e561e543cb87710eda1f3c11280a316911dae3358d2e8ccb207c335804f165e34fc027818303f62a1c52981ab06463e4c58585df16290bbe02782ef1e0a2cc22efc33d016e179426a8403076606ba17bc7071f4d0716191809d027a0712177c04f053f1c1c4f9420385ee3d820fdca3d1faa2a1a0f7c1ab0bbd068e2018f4e809f0a7c40f866b02ba013c0d18183137e013c7d9829f103e19ac191820303563f2c059833d06823d843aa877503f607bc1aa8f268407299c3848a68809f0c8c0ae89bf053e207c332866b0eb21f6c36b81831f2626bc3b5893106b618ac4d7833d0a76168405982ef009e166c1018a0f1462028c68586bf1a0d0bbe0d582271ec21d443a9876d0f12283c05181c705de28c44f0868902160b54152476b844e1d641a0876b108e21244ca897312b61a246a680a305aa3f1c77783551b8a34dc7278dc31b8a07d42b58dae8ed70d041aa80b3044e3ed44f0448781661de47b042f78eae0bda14fc76b0646121c7de829f0272060c3de824b137e06ac19e8f6114661d4418b87308f7b0a2c29f8f7a853f0a7c3b5476f89aa1ef23b5c15d12610a7e4df833d1f7a121c0c1829f1ec21d443aa87450eda02cc0d581390646060c51983171e721cc4507824b05160a34749813d07d20ffc7d480e482631d4c3a681308e7320b437f44878e7216844df815d1f7a089c0d58487132e0c5c3b588190ee21f3c4be476b8c921b942578701130e19bc4ca4487864619244df87390b423ef4243809d1ea60cf47b08a330ea20c5c40d86e5095e287a243c0b30356089c19e8a33062e071c3b5876f1c6e20840a784870dc931ae1b6843d09260f2239cc32318d602744df815d1fae3ef40d580a31e0225cc340897d0f9e1ddc39c8d229e0331ac7de80a3137e3f5c04e8323067a02cc7b087550e8a283c691cfa91f0e348a635cc6b044626fc0ae833d126202cc7b087550e8a3ea406f4c6b937e0c8c1ad8301165a19240c1866d1fae26bc780832301123ea4635813d01523f22780c1ab141e3c045194fd98b360c327ebc183053d3f56115822714a509f6059827c9fa7064c1604fd18d5a11bc7e7c4df02b53f363868a6896fb1c3454f47cf867a02dc3e741fb96fa0cf42ee81fa9f97090c1ad4f01862e1d747808f389f93063414445df8bbe3dd27e3c3551a213ef60c189ae9f6708b41138a66852f1d443aa87310eea0a5a7c7c0d918fd2cb67c78a32853f26fc11389ae8307060c40f8183053e19ac7d98f7e853f0a7c7d98b2d030619ac3848b2e9f673e540c14fb18ad61b527d1c3cb1eb7124c2204ebb89a63aea781c3371e4935063fc87ec9a7f1c245964d2f9f4627ca693cf5b13e5264e2e382ad855a0d6a3d5ca310e1228ba14fc183053e05061a986d70642131440f8759050a09e40a081448dc30a140a2429f86420a7c1a1823706b50f6628785150bd909ee1908f230dae09ea14fc183053e08f451781831f361c24518429f937e0c841ad8341068a2784340881f0eb219ac2e38fb71f6909ee262881f0eb216f40ee86e904f605120f7caf70e122be20d1c9930e1226520c1cfb103060d0c23341a19f7a1d4a0c1cf0313e63ec41a98fb10682060c1ec81a30f5606840388341068a27843408931021634bc37a8d2c83073ec41a089e11f620d147e38fb306820cb41808a33137e1a044988f61027213643a88757105a042c06281ef1a4e060c7d48c7a83df3f240f981ef0dfe0a6c14f8d2b1a821cc40c186e118fe34fc06e861f1a793f2669b8d29053604842378d3a9f8f0d547d84af595f21a1c57a4fc59b3e24c27e1c39919bd3f0612982be9f7f042c6944fbd8e9a04d27d8cf0313e628cc7d88fbb85c63e3a7d8cf0313e63ec4190835a9a0b31f468280d91a713ee663e8c6b019e32f27dbc22d145d3ed64988a311e4f042c16a8d370ebe35da13ac32104ea07541408f269e8712fc7a1409b861a128c04d4fb39f5e28ca7d8ce65146608f47d7c703145d060e1908065030602027d3c701165d060e0c18fa683fb02cc7b085dd03fa1d52158c18505613eb610e82170ace019c7a64ee78b863b9a7d5c10b05493d4e25f8f529b3f136475f46918d1e1a443958d9e9f5301fc50142a7821e1a4c1534fa780760a227d2c2d313c13e8e16d8a308ef317743bc4fa1864a3e4a7cfc5c70e7d3dfe386871116f907167bf81c49f3b1c345c04f9b8cd6207a7ccc09d014605142618b5683cb17240f24f9788163d5405a874684fb104c256827c9f2b171c3ac4f938b8a1bc27c7c7011461) (q (ReplayFast.packedGroup 6 0x28be3d3828e933f08bc1158888930f14fc78c49438a023752224c00b001202fa139c44904e5248629e8378918b14f47ae484986020be414843ef80d20fba416c74f029920a618382fd0521200611789208d031a044dc822713451eae28685010ced1bfe20889fa8dcb12ac25484a7169d1a06117822b133d19e625e86630ddd07e62ee84d90272093419c822916ae06ac41487510ee61bfc63081f88c3709345ab459b8a8619e2268c327098a344c3ac4487859e34aa222c6030bfa351a077c06301dd104e005800901810f6e00d8015017d0bd62e686670dd90bc612683370889095626a80b70dc908961938f82837f013c0df89ce841b12fc19380a71e6106fe4628a2f037e27ca0fec145050e07820e6c33909a106fe3d581bf0636013c0e6815d1226166c36b84c5103e07f40d68343061a3c841068145002a09520fec1bf0636244c0ae82f507b6207c324866913c226fc4988225090e1d4417887811286287a0e6c1bf046e088c18d87030e12013c2cd86d71e46131440f87590cd2192433385a10b7a07740ae835906aa1ba40a28af5049603b407a81031e42004400482951e761a044df89310bba0cf426c8f6103fa121c3a887550eae064c02982f10f02200441682c504e21bfc77a8ee908ae283c234807f0826073430d4681937e283c498868108260cf44c3481b867a3d823bfce7311c906fe46287ab009e273c51781bf13e516ee2f3803b002a040a0dfc1bf0b7626ba098c33909b2042c09845bb863a166c40f86690c920c4c4f08a1f049a0b3c07b82710efe38dc0ae8fc48b371c0c51941bf837e26ba098c131029906fe3818d3f06260c74170815d068621ec43b8a331262207c3ac866902720cfc26c86490cce197c50f80f70b36028c50788490b7604147a0814d04961d443988781037d166e19f859b103534fe2cd815d135e26fc49881ab090d212618f82e110921bc40ce82c49a5f0c7c489c3411225348e18f86689a2707740a24d0b861e09c2682c04703c13186150814c86230c3c1888a448cdb054c11042b3856619b234dc42d09491a5e34b869b0b712dfe2b48ed096fb103c0734b7781ee1ff258acd9f0d121d4c3c48b1496af06ac1898730965b17247a54b15849a0b3c7d546e58bca2392336c3150dc908963368f610449250e07b82cf04e10bd617a824d12b6250c5404b0b814e05120fbc7510eaa1cc43ba824b1fa607da57dc3291c512bd6724832912212a1e194830c94d714fc2e84a67803a005c05f42a5859e0a92529c25b058110c62188646928708b424344d189a2250a51ec3291e4526366a085b292270b841ad4669897a19a2472c3b308060fea463c5c50dd523163888a2e8cbb38dc32e45cb8982172a424c69d0de1206e7cb8a168fdf12f4377478d863e1bba2e5c5cb0cce1baa378c4c10de21bbc2dd85cb0fdd121e19d84868f07157c28d477985ae0d423aec7830f1919b619e8339150119763ca8f2a865f1764319420f865e3caa04bc20f012d0aee15d82168cb3078c0ffc0430fc507ae0ff81ea89eb012c75644458222134c15284450299130e11d8e6688cf010c78343db9f6e26fa177caf50d121a4c5ba42a78cba13d432c409b9a2a331c0658d3c809f026c40f866b1c6a013c4f94051827a0142027c09b009e207a14fc013001202ba027c09b009e19ac3d5428589b20cfc0a642559dd60d220e2c3250cea12f4379419f867e3a0a027c04f0686026c192823b06b60b740ae809b064a3e4c3ed84c50eb2207c2d08285028a02744f08a1f141e3f1425687510f661cf450b41879f4a27ca0c1c0af0289026e7328a33009e026c11d8fae82ff14e429a828e813728cc04d829e82933df4087810b1319045e0648148813728cc7dd804f0306206c0bf81171222244c0b281c50135045e38381868137067c1298117068e0c8c14680fd01f204f404d85071ef5026e01280bb0366026a0e2c25306460d1c42488e505ed067e1a381711b3a054c7e04187903627ca08bc1170c8505fe0bf881b16fd05fe233881b009e060c0cf824b060e05fc5358afb16620cbc117816505a62d9c79587950f361e143a28187042e064c15382a316ee04147e74187830629ac02780b102ae1de412a830902ea0eec26182ef017505fe0cf881b08ce05fc0e282f7009e059412b8a87009e17ac12a825702ea3b8c2c38187017628f20c3c0fd030e0a3a0e2c17f1036067c183846705ee013c10c81c500d905fe40d82f7009e067c40d82570cda0f6c0cf8649009e0c1c40d816508ce060c10e870704aa05d452988c7162a02ec2618b0b02fe1d720e2c5851f61067e233881b0646013c0c1819f1222244c5358afb16620cbc188822f02ca0b4c6068f2b061a1e5c3cc81a90eda1d340e28d111f3203d407e80f9017634dc0658136833f206c17b881b009e067c4628a670a2e2a1e28383da94cf060c40d816508ce067c191828d118a013c07c80fd051605bc05d85eb1ef614142c38a3d9fa23de2462c32305160a3407e81830f7a3b1c319419f9036013c3368661033e0f6e46283db1dc5231638388c4833f206c0b2804f0646119c4248183033e0f6e38388c6833f265c330866d0646146c2c286330c72175c1ee83db0986051407c80bb1b26086c0cf802488cf206c233804e932f05cc0b88218930f1364792497d8a7e174a4a1c6930dfd) (ReplayFast.packedGroup 6 0x12741b3816f09361b6c251854516fe112c35d8c66839f1abc36c80730b3630e2039c6af0d721acc60f872f186d01a61b386db0946127424d816f00d23a4c2a284f51b4e1e9c10081b91b8a2dfc13085470aca0eec21a8073039e31942258c630c7a196c40285f307af3c5c1c78bec839f369c2a3847100a61e9c1dd8e9303721fac3f484bb0be6073c15cc5950bf616ca0e7c3830572312c75981ce857312741b3816f09361b6c251854516fe0f5c0158f17071e2faa039cf53180a16542fd898d1e6101a66178069186e0ae45fd8f6d00ea1dec14a876908ae11ac61a8c390a9201cc31e87cc8573064c2a780531efa30d403987e90be6069c14a838f1e822f8c1508c3880e715ec7988607186625f4607406986ce0e0c36d86d902de150c0748dc50a363d8c60f8bfb1efa151c7b08603186900160348f9d173a2e5474984f50f4e0804002851f0a4215cc2ba8b9f174617243378a34800b01a45ca8da70aca2e8424e836702de126c36d84a30a8a2dfc5d28dc5171e080421a854709ea09847ce8b9d08d213f40398b9b0c0a112c5d186b30cb62014403800480e711a40348b951b4e15945d0849d06ce05bc24d86db094615145bf8ba51b8a2e3c2a38e931f3a2e7418582ff07ae0ae403981e70fea12ec7a580058be61fac0028dba88d305bc0348b950a8a37145c781691b4e15945d0849d06ce126c36d84a316fe2e942a382011f3a2e742348b9b07ae01cc5cf87f90b2a1e4431e844b174511a610084351b4e151c27a82610c0a112c5d186b30c7a196c40387eb0af501ce6d3856517421e9c1dd8e93037215147ce8b9d06160bfc1eb82b903ce2e7c7a58f8c80d33e641d3816f00d20fbc36c86db06ce146c2b28ba1093a126c2518b7f0dea2e92034cf9907460e9c02683ef173501362a1853f0a02148c1ae830506120a4c772804d00e601d40348b8d171e2e7c5d18b890a9e3df45d0859503ea06645d28c1b057e3d020ccc1690c7a0a8427f846903313e667ce8f991f4f0fbc5ce4f9d82de14e43c14f99874a31247cc8c1b18b20e3c7ce8f6d1efa1bd462a4f7d8db615947be8fa58c4e17b27cecc1b060a0c2473682c89f330e3c5f44f418db215a47a04da59eda36943bd4f87827a2f625f4cbe918493cf60178e449b8b1b6c36c83671b8916be25d8f3d0b5d3756100844d1ba93dfe77e857f9cae15fa788c6d90ad61a8a5e9c3a701d2301c60d8c091ae21fac72f8bd298371b64365859a97a7117c5e8813d01ae2ea2397c6d90dae3dfa2cdc56908d61a8a2bfc523074e3d7a2a9cc450d66311a0e7cc13039e154c6268c3d01e22f12298c04b06160bfc29840e98db21b5c14186d10b3502862a78053034e0a540b48c0f005e148c33f8c1b014215fc6b886af183a3c4474e8c108143148c017835d0fd6397c75a8f5f08be10d45e980470502040c074872f014204f45d5467f8a461b6436b82830a8619fc2cd84350d5e041c7c1ce570ead3dfe141859a9efb1b6c18583050aca03c410b85f68a6314c46fd81e69ef33a6c0d247838db61b641b387829ecb0eec355c04303aa1aaa4bec62d12f93d8e36d84a3093a126c61c8c2d06ce2dfa7b0c6b91e2a3d8a7aec12f17b13d661e38ecc9ea72ffc5fd83d718053d460968bea9e9f014c1bf497d8db61b5c4be4e1d8db638727a5c6db0dae17e42fd8b9f12fb075c4be419780a60d9c36d86d902de369c28d851d0a863d2c5f48f4117de319c35e819697d304b45f44f4b8db23d2c7a08c589e971b641d38c391e8311ac3564f3987420e9c6164f318a3e17ec2bd4f29974a311c1cd8c389e4f2e3c5fe839b17f53abe36d85650bed369e36d86d902de0d942a2851a84ef1b6c13b8bf9183e153c1088827185217e470e427786ce1b6c25186d9093a126c0b7827716fe146c2a385651b4e30d461c86b91d5d369e29182110afe1ae4632481398b6084461942778a7e150c13b854f1806301c308881284ef09dc6d38c5c9e4715342a78bfc80b7016c5e18bbf1c162f2a02dcecb0be6073c602805b17f93c6661f8c3107362e72780c2e309853bf629183991df91d5e2a7857e8e730a0449142998a9e0a62338c4d9067a19c42f287570e710aee18382ba9ddf172431b41ef817207ba354c325096e1aa2774c10b1d7e0b3c09944f9805e14a408344678506119a030c06103e6154c27c82349dbf075474947fb83aa3d9a2acc5591dbd070e1e380330ff6070a768c71113ad3b1e13f877b057d2cee20b841116753ab603f8a04855b0c6c1564e8386060d6a263c31f0dd90d5e25384c706ae1ff2739c4b90289399e18f8f929ccb157c7844daf9b5e0e9c1d08dc69c4f1c4c7bf42f586520bd2297c3371e5110c61918e26806b00d4297425d84ba10c2137c31304dd1ea603987a8856314d41584e4f851636641444e3585f20b0a714cdc9197a0e6c6e84dd588960a326e9c3310e81372e0598f5098df1b8406880cd01aa31ba634c0dd01b631a26e2c56d0a352316022837c87c70f8c4624dc38952129c5064daf9b960e6c6e94cbf997e32e41cc8cba945f28bc22a401b803600340574d9d895612a450a492786463d4a400c801124d364e29f85d68dff105c37f4d478f4e0de43fb8541051d34fe7bd850d0ced34ae29a85390515344e25584a716453186344869316512d3e6368cb701b6331a57ac70b1425))) (q (ReplayFast.packedGroup 6 0x1a4c2ac4055806e1814002816f0a7230bc36d86d910de146c2ad8c3507e227f201bc6050ae600140a18383031614e40a1852900aa00dc302800506de0e4421a810701d21e7c6118ecb025e2e6c01e8ec91e262f9c02f8c5087231b6436b86cd0ced0dbe6dd8c4e8317050c02a803701ea18142b9800509361b5c250818b0a8611541c8854d06de313c21d8a25141a169c687436f9c8a395c1b743919892315c1df843b1419062e0a1852900aa00dc302857306be001436d86d90dae05bc1c8818b18920efc50a887310e23b3450885a30a361e7c2ff85470be631543958edb0ac6300462c868f1015062e1c881430c0a15cc0c583bf0c1e28420c5c54d028614a402a80370c0a15cc1af80050db61b6436b816f0afe3a440c58bb30bf60f1c5d38c4d142a21cc438879f1cbe168c28d87eb0e56158c77e868518a115fe1c881430c0a0014609861114090e462fc81430b42015401b86050ae6001431d8e9103160e0c624418b8a5215342be87eb1cbe39145d38bb2828701543028573000a1b6c17f83050dae05bc0a18c4b0a7e175c2e881d70bf2304c0c58c490a9a343c21d8c4f01d220220a1c0550c0a15cc0028143072215fc3fc843b13fd15fe07a82ff093602740a24391800a1b6417f83050dae150c33b80e90d5e1b342bf83910c32309c5db8e910d62305a30cc0050db60bfc18286d71d1a175c5d681d70d622eaa2bfc0050db60bfc18286d718a630942eb81d70f85050e02a80f50c0a15cc002849b094211540a189fb000a18642bf8581140e11ec501461988ea18564fd8a030b0310044fe457f8d5e00142bf8687140115fe2a180050db61b5c2bf8e8d0bae075c2c08bbd01b630722c0c6d90b023c443518c151802158c4068c548aff314c2c0802a828710d42a686151a1d01563028573000a263478d898d0f9a01543028573000a050c1c1c3bf13f50dbe2a6860f104d050e143836f070610d4002857f08e20a0429f8143176e314c0ea8c170c321fac3f48e5f1d96041c1b88001080632aa2bfc2870ff20dbc21a80890afe309c5cf8c530d7a3dfa2bfc0051d1a2e1c2bf8bb48ff331747468bba8707148c2968c5686df0a1c0238383079a1fe41b783cd0a72001424e83050612128478585e71e2611cc03182c31402056c4ec8da30d262fba3fcc6d7077e285436f87f8931b1f341438055008e1814184898d18920f3477887e2931b1f341438605189e15cc4c68c4b17c6304c7358c03176539ae36b83c71c671b7c50a4be3931a312c2a68287189e14b400286110afa192e3f58e5f174e2f8a2bfc57f1d3901563e680470c0a15cc002805501122e6c3258bb313f60f1c6258e8901ae304a325c2870c0a313c2968573000a1b6c18586d9060a1b5c0b78e8d1896300c609864b0a721b7c443851b0ac2156c5ff8219189a07cc4e24dbb8dae35ce36f8a088c970d7c36b8c490a9a18444ff886b141227ec2be864b0b4a38ca601c6050ae6001436b81d5141227ec2d689a497d707540924be3827a2eca5d3c0331eb12636023800505fe0c1429f8e8908e2304c404c6b11845062e36d86d90dae062a02ac7cd008e18142b986db05fe0c1436b87f5077e0f0402a8539079a20247468e890ba22eb45d5861d17720d6c1f88e86901314e400286db0db205bc5db8e91182e21bc28d85610ab6300c4068c5a86df14e41b78e8d1d222e7c06e8c1686df2e1c5db8e8901ba2eaa02ac3c1077e0a1c002880913fe0dbc044813d175a2eec5da8b870d7a01547358efc90130a1c00286d708e20a0429f86b918b91fd630287f4900b10a424a87fc8ff330ac43986db0db20c14184816f0a72146c2b0855d0582301c633829b13b51f363028bdb0f9a1fd62b9800513f51f361df83c117ba3a345d346019e0a18023e1c6b11829027e76585f30db61b64437851b0ad6158c5fd8c351012179404f47918db215ac15b86a48d7328244ff865513951ac61ad859a8c0b001436b8a090e0a13bc501460193e616ce38289f88b370d3c4f44575800a2812238c0471e6911a635b86b118ad073e50285dd1375062e4378a090a361c042c28a06800b001404484690a72062c3d38f131e5211c427f81cb039e1bd45d041cf8112062c3d3847108d2001427f853903963c4c0e78f2889ff13fc1cf839b185d13fe5cd8397172911c6044818b0f4e001423485391e263ca45cb8c2d074a30f40e583ed8dea310a0e7c39b0dea30d20c5c4690946126c27f82010ae6062c4be87fb07d9062e23485390112001427f82011e2615cc277847d08ae121436685751e520c2c182818b027a11c42c687c30ab63c9c10c81cf172e30843008c44839f166c5d08b910c16073a0c5c46909fe08042b984ef05fe15d429c84850d9a0c2414682250315166e1cd8baf01ae303a2bac6d3090915ce251849b07ce3a341f244ff89fe11a402387e306120f341438ef089ff11a427f859108e23d9c7a181fe88e3128c24d84711d260f9c31483ec89ff11a424d84a109fe13d46b944ff85fe0c2433786d3051911c618584a305fe126c2e483eb0c5e079a234c4710112001478c8e9309ea11a43d34471800a022427e84710f4d13f679c8b9707322e52238c005011213f45cb839908e22e5227ec005074e0e8461684719d2613d4234cf430401001603f83ef0009073e0f989c080d301a40e782010d6e) (q (ReplayFast.packedGroup 6 0x1340c28e5f14122814034802f1d6a16b44d2823d0e0e27a20c2c5490bf6147c0028ec0809b009c28f80051d822e54013851f000a397c5d38b87009a3a42050c05100ca152401385fb0a3e00140c287eb0fd2397c2f980a101d239b40c48b9517462e9c22f8b8703162e2a0c4c0e91cbe009c28f8005031204ec5fd8c07174e117c5d48bd10317075439c4189804e176472f818d01d2147c002818b038606245f941c397f62efc5d3806f0e522ea20c6c51f000a0c2c18281ed04422fcc5fd8ba7005e2ea47b28eb48317147c603818b03da2fca0c5cc37179a2e9c03787291775062636b86df0bca2872050c005172239b40508bf6830b009c28f80050af21abc3978027000a041c35d8c671cfa1e4460341078d5e1cbc2b8846880a3152401385fb0a3e00dc0028c2d182201440838e5f0fd639f42bc8bfd0d5e1e443978552820f00145d38bb103aa119c4918c450502117c5ec40518a9217ec28f800505fe0c2441387eb1cbe2e9c5d881d500a2248a032c03707de018e01e85d9000a0c2c24e83051df60e4c0428bfd1786088403281f5151e056c05a893e80b7010402d83ef0082016c2a480270bf6147c0028063172a15f43f485f3020e05b67368bfa820f07cc5f940638082016c013851f000a070c0318107170e119c5d1816d1cbe1fac108416d800a117c5c5804d08e1041e00282110fd6397c002802f0aa23ad2031c6d70082009c2fd82230ae2168417f830500c628dc383835b13e9018e111832e80b7009c2ec851f006e001461681c3176208443f587e91cbe016c5cb8063000a119c0834063800a30840318107988a117c7c34063850e3d7202dc0270a3e0014279806300ce016a013c037004e31047468bb112fa30440838b97007a03340b5c3931785041e7468bb112fa035c60840279f3a009c6298e8d12fa2ed460a80d71f4d009e01380339cda3df2013c3050612009c4be8c5b0dea00ac60d846b1d8e3d02013c107006605ac60b816d1cae009a0b5c16b18b63a344c38bb901ae2e820b5c00504221fac72f8027000a05ac0c681890a02150c62e845f17ba0a043e48c271ea201320b5c2ff0936011c0218144804f00143d28391004e3b12083c00506160c140b78c33186a303c29f8dc517f60864083403386ce001436d84a3093a126c0b7816b02da204c1088e8d0a7e2ee46e28b7f0066301413b8c650cfe35c4631416d800a30642a4838682d70d9c36d84a3093a126c0b7816b1832305c29f8b7f0dea30720b5c7e90be60d9c36d84a3093a126c0b7816b18b614fc6e28b7f180a0f5c632416b800a181c50287eb1cbe148c1b380050db60c2c25186d905fe127424d86d702de05ac2b48b7f0b72150c0c281e718ba3c745cf8f5f086a1ae20b5c6070fda1df40dc830b060a1b5c73682190dea30240f989c50e0e08d2020c037000a1b6c18586d9060a1b5c0b78573187a0d9c1b78041189614fc2e880550b723714609856517fe0864626810783e626ea020c36f037230bc01b8c3d1f3a3124291835d06ce001436d84a3093a126c0b785a1078e313c0c58041189a16542fd85490f421fac3f484bb1cbe16c45d38bb303aa18d443e872b0c7a193462889d1030a2dfa020c037187a3e7462483c7189e062c1b78c2f0a46001436d8565008217e430885ef182607541048bb317fe3e0c5d3404186de00dc61e85651f3a31240208c23078e313c0c58c2f0a46001427887eb0fd2397c5d3845f17662f6c0ea81070a9e152c5ff8c5100ea09045f3812d0bce2e6a083cc2303ae308c6248c4f031630bc291835d0dae314431e81071eda2ffc0b4837f05361cac72c85a513cd041e182830905820b0c03a8eaa808300dc61e8f9d18920f1c627818b06de06e46178523170a001422a8bff1eda01d414a82b718a218f42a58041189a200c60986110af21fa47b4869508ae2072020c54b0c7a148c1ae85950bf61e843f587e90dfa1bec25d8e5f0fc23da415c85b102d6000c0b68695077a0f143718041020d115601b8c3d1f3a31241e38c4f031630bc22a8f9d1892148c002864b0ead115622a8f9d1892153c0c58523000a2f6c22f8e5f0fd615e43d085f91ca2313222acf9d1892153c0b4852306ba0d9c00286db09461b6424e849b02de2dfc238851b18a22f6c2b2863d08be38c462643c7806e30f41b380050db6128c24e849b02de150c6e28b7f01d231445ff83050612308c160829b13b10dbe6178037187a3e7462485230ae6001436b816f06de2ecc1c88c4b078e2e9c72f87eb08aa313c2a18dc5142a269c5ff85a91cf911567358c2e87231b6c36b8d9286df010c0c68543189e3a3462580051b75075e60986d905fe11ac7a086a31226166a0c5c6b30d7a314460d8c2282871b6c36b861d0ba1027e3578c010d761afc603872f17f1017e36d86d714d5015636d86d70a7e075c2eb4037806e01545eb805f027a2eba02fc03700aa2f5c1438c37008e181461785730dae017c6078e8918660f0c719405f806e181406d8c2e80ab181401b8c2f0ae61b6c36b805518663a3429f85d7175e075c06d8c0e80ab03d43028037185e15cc00286db0db21b5c0b785a100aa30c42a6851f0c1e15f43f4886f141227ec50285ad078626945d781d50c6a050c04f8edb1872017c5fd4143800a126c36b84a10a86061422a86b9186d017e76585f31016) (ReplayFast.packedGroup 6 0x13441aa827b089e040a0c2c81f065613140c28145004600442278ea51f36040a0d3c5c50eb1065e19483888277130409d41339ba6043409940b9835602e47ba418d8216121a0c5c5c70f5906263ae826c830b004400f8e671f2a02ba0b6c32b028905ae26081c082d31b5c2628e3c82871c1c386891e82770da41b287dc820f3a0c0f040e9846e396a066c70711bd028638288d2813f1c3c38988ca8103221c382887a80e71c1448f40698e1e1c1448c406589821bba031c3a71f85017e00c80110105016e11c8ed680ab0c647804053816a067a028c8850e0e21a2026c2af0871012e6d78cbe806f0f8c2298144804f12dc3c640058e0a28e2001c00309ea0bfc1848dd5004e000c0028da7006e15ac62886db06ca1b642a28edb0dea3132002c04d0006369c01b856b0db60d9436c85451db613d4141854704c2012c0028dfb040210d40288c5b18ca318c28f86df020e18342bc8eed054d014600187a70776012c6fd804d1b4e00dc2b584f50506151c74981b9000a1bd40158c670c1a147c15c86bb1a8215e2026c0031b4e00dc2b080271d2601342988c48806f009c0018da71d26013429880371892156c36987a71dde164201bc037004e000c749804d0a62314427a8283189e18f45ff8261000a148435987570fd6201c32d84350401013600184f5060a09d47494037800613d414180371dbe249c100403d8e0a28da01bc0031b4e158c2ae8569004e3a4c0028531182630f46278bff189231342908e0a804f02240138003006e3b7c7598b9f01b22eda01bc037004e037460b8e8d01b22eaa01bc027173e2e4474680db170d00ce1f983f1179500be2048b4a804f16841ff80031d26128c24d87a7015a0faa001c02f1cda00cc0178f9d0006009c0028037007a183c28f804d181e2fec0298065071a07b47578c34809b009c0198005000600bc7ce8037007a183c79e8e5f0fd639f45fb8bd304ed00f606e8c14806f00dc0178f9d0006009c1ff857301a603645e386ab176900de0198003004e0ffc2b980050db6183c28f803717f639f403287e903da17cc3fa83c3175e3a443558501178204ec2fb8c34806f00140018033004e183c79e8e5f0fd639f40178f9d013e13c2019c003004e0ffc2b987f5006630cc1e08bb701ba305c35580d3179100ce3fa802f1f3a0d9c001802707fe15cc00286d902de3a3429f805500be0e442dc8dc50aca00cc1e08bb517722eac5d485231db100ce0b7802f0a7e371401383ff0ae601547ce8003006e001461880331ec6303c5fd807300a610da017c02707fe15cc01b8005185a00bc6208e8d1e362ec2017c037185a009c1ff8573000a0e0a001c02707fe15cc01b800502de000c29c8f9d185a2e5c0178c41077e00f46218b391d16010201ec6db0db2156c46a851a805f00dc7ce8c2d0a72009c1ff8573000a1b6c36c816f1d1a050c5d88c430782235428d855d0dea311a001c03700062e5c61f803d009a2ec40408037005e31040338f2300b50136026805080b7009c30780371aaa30b2028c027006e30b461f803d18223bec5fe849902d501061fa8bc2805f00dc616802707fe15cc0028e8d00aa017c5d88c110bf2205472f87eb019a2f0c01782130422310a017cf231aa9000e01383ff0ae6000c01783ef173e2e54746805f00822e1c2fc85491aa9013601383ff0ae62faa020c367004e0ffc2b986db0db205bc746853f00be146c2fc85470aca35545dc403386ce1b6c36c816f186630d429f85650a3500be001802707fe15cc6298e8d00aa2ed406d8c1480070fbc01785a106ce009c1ff8573000a1b6c36c816f173a2e845ca851f0c1e15941ae83bf0a36150c5d18033008238e43f587e91cbe3da47228371000600042d784fb009a2e3c14c81ed1d5d01362b28f6d00ea0a541ca845708d61a545d24041973a153c5c78075100618ec50840338d661af45d28c1b172500be01385ff07de2e745ca8549005e2e440198d55170d00ce0138b95077e0ffc2b980050d562e241fa8b38805f009c1f78b95077e17fc2ec85a107fe15cc11186351421009e01b8041005e009c0198fa7187d00ce29c8f9d172e072c0318c42804f00bc0208037004e30fc29c80371e26072c1f68c46804f00bc7ce8041004e001436b803301d235cc62b40339f3a0014182830917d211b413f8a010f52316434989d8805f01040138037000a1b6c28f804d005e30b461a8e1d07de15942fc8b950bee07b4032816c805f0134020802f00a20fbc0198ba080a300dc0448b96805f01340208027006e0014017805100b603a46dd8c4480b700dc6108c43000a0bfc18285750c4e1ac460840518c1a009a017c04d0082009c28f800500b603a40288c630c1a00bc1ae851f0dae01a460281690a9e014c73e87eb0fd2397c2f98c1b09f23ad40d38a0918ca193c2d2869080d33db414a82b718ca152c359863d0af21fa47b4869508ae1dea028c6db0aca17dc2f6805103da17e4736800500ca2f4c5fb406580a60a6202dc04d0082009c28f80330ae2001418283091852016c3e48da5057e2fb460289d9053a065a02dc56d0ad230147a78c6480a31b6c2b28fa4809b0104013851f000a16542a4805b00ca0144050804d181e2e44606835d030a04b45f0846d10d609fc50087e10d1a3072026c04100b601440328549004e17ec28f80050dae))))) (q (q (q (ReplayFast.packedGroup 6 0x2284126813916ae1e1c38582d1071211d4484412786820d0c1a28701072204e41df838d0a321444352832d02e2005c01088af113e09345ab87510e0a0e2423a8127120a0444349852f1aea07c46bc43bf916a19444514391909e194441b414182c605041c887050e02243a1c8c3910282058c36b891b0e1624420a0c39102820dbc36b8885077b1c1443b414187221b5c44283bb07220bfc0a043bb8e0222021c8c31d1c910e361c6891b1162194c480438d871a229c32788ae871b194432a88fc8097012c4364389921e22a43288910870f0d1418f8e48870702cc44e437f8a22005c73b42a58d260a921b7c00f06de11ec010810310c211e423d8509001e1ffc00b8511072a020c27780f710da0dc61b8837f1ace0e946ae437f87360e7c6af4371991e32341cb8c9086df11ec23c836f02be210a1b7c8f5002e14441ca8021028e043408f88d90a12003c3ff8017010601fc64e8c9f072e13bc65040af801e00742118f93015d0da632e8f5486cf1b5c1958e4886cb224c445865111290a9612682a485e30b34178432f8dc231bc6348c8301ae342217ac21d194235f40978d50843b0874648812d1ab108760958129198d02ee10e899701750b4608882d10d160cdc3ce42bf899e101c1c283fc856f12b463542a7854e058c57b42af84de1d42153c15d12ba133418e82af15e6129c1538e370fa60adc27342af8e0a1c2c1578afe857313346e542b788122bb2157c66915f90a9e19f8f5515d90a663fe87410f8a1d4a141c7030e2227e2140c9f50e0e28da0edc1db063e092213fc32915f60bd473085bd014103362b18e610b2e033213ec06f1cf1052e05a83b30806052a13cc4cd105a139a13bc04507c60e042a086f2812b166404a83b88023004433c427580221a5a136c0110de102ee00880ba84d300447bb41b5802206d2101c0111e59075600885b883970044771418580223cea0c1c0111b4105a60088d4c828700442db413b802219ca083c0110cc503360088eb88143004428d40258022009204fc319039502162a58521102d02062268ee080e7113474a4069800601a45f88bf504d22f3a034cbdf04ce09ac5ea4033998a33241ce8cc68047008c16c82d713ed008e4e482db13a5007e0068f0c80331c2c3898b0c8023004443d801f01420a0c019809e802305a400c801100d2020c03984ef004501ce00f80cd117501a627584e91c7900ce1958f930305008e1b383650285007e019887b00e6008c034815d0276006400f80c11d7a041a039c023006621ec7ca827e804702042628033030a01cc18e808510f614542838023002239842ea83dd028a040c7cd81d483a30cfc3a0407380e60214019842480e705740e884bf1c7a00cc43d818509c211dc03941f982720cfc101408584ea021446d80330e1e21ea042c08504ea00cc43d81f9098201a20fcc08504ea09b40fc85150a0e0da41b283e50ba60c7c13c41f984ee07e213cc50f1b5909b6042827504da0064279426d86d20d941f3826d07d109de019887b080a10544754275806621ec0428e6704fd0216019887b05320d9c00c801106ca09d413c8e0f1bfa0214676839b04ed09e601985150a0e17540c285d684ef23544478011003e02bc68c42758276168413b863104fa09d213bc5a10a1e141c2c782810d9a131a13ac88f11aa16ac46d41d18dae0206019808080bf0c2c13b403389d613a40194041873a0ea4668403380661b5c71e403389de04ec0b08019003e13a40608e3d00be01040198c4d07ee2f12020c13b06ce310c0208c3c80bf0d9c011801906ca23cc420870111de11e402f88d7023e074413c414389fe30f45cb83a5185904ee09d887b02c604ec43d84b90046006400881430dba09d471e82af054e11e40af88bb0106047c461883b00fe04345c642af8e0e050a13ac13b09d221ea0a1c13b10f605a409d887b028611e4274890d11be04ec43d84b906ce008c00c801106ca38f413a815f10ae047c041810d04f109d61ec8367003200441b28623010609d20a1c13b10f6050c0b4c4e902d1050e0a188d2854f050c38088ce850321cc44385ad10b504ee140813b054e0f620c1c0230022007c0c142a78046004400f80a10506060e19584c51f363e54334810303050a66208841711a90a0e389870b119d0a0613f83d909c6061209dc3d90276187c3828759110d04ee1ec813b04ff1c14443427d80be07e2050c713014101ce385807284db1454283826d0ba909ee26484e684f313fc5f242778006078a13ac4fd1e3109b626085d284830c640a0421188362cea0fcc36706ca07e462f839904130e8466941f986ce0d946f880631c19075e2f884e70f6a1f620e8c10d11d1070e07b8ee8836f1d3c273414185c60d6a083c18510f6041c00f8515147a06dc12181410386074469781d591061c7c43f41c3903e0cac36b82790385074619586d70046145c12f81c386a60c320a0ca3d04860574195835b068207547cd885b10c6217c419886703f221fa083c1850eb21684262832b0dae145428380230a2e17540ae81c3020e051404e81d102820754691891304be0c34196887510be21cc419887f045a09f20eac8830e1221fa0a0c759065613140a281df0282072e7c4835a820f06143ac85150a0e17540e1881f065604f428380230a2e113c3f28e71020d070e40f80230022) (q (ReplayFast.packedGroup 6 0x36642ce8262877b039c1ae836306c20f2445e84a90e16207c3ac88cd0c92168441183bd11810f2607381a70e1e23221e3c0950eb1039e0738878878b0f8c13143bd887a1f1c3da841107910eee478840907790b461ae836306c2129c16843919a461c2c4284381907e20e4733841b109909de19584c504ee049c0248453070214f4131414f8e262342073c16301ce22e40a78407117d053e07388bf01ce053c0af8838829f0cfc0a740e78e1a039a1c6c73508b90d7e32f81ca81cf039c1af88e708f2238c1c6815f107d0d7e0af835f08f20eea1afc35f034e1c1c1c843c3808a17d21ddc8dd11da101c1dd435f8e220d7a1ddc851077623b21afc91708f20d7c48143c19e1239e4280800906f90efe3fb82071ce50ef642a814f11e10eee198814e87570dec1bc80091dc9053e05a814e8723242c1c6885486bf0e341d542d1892a10fa073c2d10e0e0d7c073839102be21521c8c71107220eae0af884c8723108c0af883486bf103c1af40e7814608bc073835f82be20f2073c07f06ba0d7c07383ab0f5e1d0a168c4d90e1a1c1c168839108f611d41c68906872323fc1c6847911ed0b4609c835d06c60d84256878f0f8210f4324839108f20e34168890a8723207c48e438d89a60e3439a8dd2829f0d7c1b084d707f2053a168c35d06c60b4421e438d86c60d7c086845c87130e2405b80b312fd0e2654a80b512890e1e09e8d0502050bde17b871305ee1c141c341c5838a057c382804e838b057c027871302ba0c8c1298101124e07140af8b3108620e1a0e2c1c50cea3dba1c3c70b166d0e0e0d682fb04b2078c13d804300490dfe16782d315750dbe03787e686cf12dc37943658356089c2ef4345809e2afa166c0470fc50aee1808e4a85071c3c3818b4485030a0c140426d8a4a15ea007c00f04d9033600780cc84ff003c13f42b5801e1e0a008c00f002109d600782748407003c10141d5801e07520e5c00f0395061600781848307003c0c14169801e05a20a1c00f028504ee007813a820f003c08340a1801e0282012c00f00490ac602e8f5685573dcc37740b98bca02e2153c823020501463158758801f003c442805102c60ef2028c00f00a10a5e126873084db0c7c136428784b21eda13dc2391c8d098e19586ec845314d429986ea82470034004812281e70ad415580f2810f156c29c808683fb1c544fa40638746018a0fcc301057507be11481ee812b0f4c04a405f85fe017a0fbc32703f907ce19b8b1483e30cf43b7418d8a660ac20bac70f144105ce3878a34828b1c3c0a28021028e0bcc73384a71442348c3858a3482df096c3234155882e106c502414580420476254832b1b8619a457a40bf86561e8c2e780ad044a0a1c12340af835a2cb2010c4ab00421c2c51c40218956008438989f88043139425384ab144a36742468489063a1c3c51b815d126e00844ea8f01124e3d0c4e2809d136a012e11381f28043008423b8a2c80430cfc08687411d761a0c34989e70682244c1708223047a08ec4da89c5062606ac05981f6803b1b5c5434017859a0934685400f86ce003c194804b02de02bc131835306aa0d0c1a0899302e600740df813d02ea1c3c0108017023a0a9c4258145031a22aa00ec017003a055405f41458706212a007c6d7001e02bc18f83551c91003e00780af809621dc38988688097005c25b836706560a5c0fc8423015e3e4c0a2881f0eb2057c22981f1068e267c533827b0bce0cbc1bf8629009509ee1a6823e83e307e4211815f052e0d9c13d832d03e21c3445a884f112619746cf41f983f20a5e0b1886882b310cc0ac41f984f607e2142c347059109ee354836e82e705cc0b7831f03c2003a131c6d7070d07e63868711122907ce15c80b30e8d05d60ba816f06420a220f8c2db05a622d20ddc2910da20a220b8c4cd1d7d05b626088c682a30c8c7394141881209ea093c4c502d9003e0078141068621741138858801f05041a28341001e054417c817502de0b8c145828902e219ac0938343065a2164418885d110a06ac09c84d9062e042c75f8d7701660a5a0b8c0171cd1054628c814106821444352812706860d141968171002e008408e81bb1062136442e88810d12042c6ba81f103e605420ddc83111021a240858d78824f05041a08864801f003c1dd836f077a003e0a083451062049c0a08343001e06ec444400f804205041a08017068a04741a1801d017e003c42c80b3044e3efa007c28502820d0c00b801d068a02fc1a0800f004205bc44688b7114606ac1138d23062602cc0fc8d310206098c6924285804205041a08017068a04741a1801d017e0cb428885190d4a0a1444688b51146089c05982d906a634da142c17101660a14113836511150a1669a8d3b054234a20ddc3410686226444b8139068a005c010811d021606ec3a8828483770d041a18899059e0934189832d0f021cc40dd83531aed0d9658a8892824f05041a18341068a0cb41688127112a22c442988b706ca2282093c705024e0dbc0a0834306820d141968891108e22cc44d836511510b46324881e824f1924093802705a2224c385889085a3049c0a0834106860d1419682d1115e213c45a889f06cb04e41268b570ea2206a168c649004e0be438586491152194c3f788f8824f05041a18341068a0cb41b2838d024e246c4588853116e) (ReplayFast.packedGroup 6 0x1eec0db892d04aa24aa036c4e100da08f40ae831b09c602bc02a82e3048203141808303165a107c044832f027a027c14681df0d9a18ea057c47701121384036823d063602bc1ad8303165a1b9437f84e3083e0cb40ae84c3018a02ec2fc84ff065e0dec09e82f50572041413c8368815f11dc270806d047a022405d815d0bf20d340dc84e304be07b4057841f0dfe073c03f8cbd046a1b4436586d30efa33c46798ceb0fda021212fc2cb09c208f412f85c9044a2cb40f2847103620f3428083e684bf1bfc372825e86d301fc38283f9131625444af836d059e330a15cc2b9036e0da215cc70512d906de26681b705710da63828a9084bf132c0e784e700fe1f4c3eb8e370e9a04d409b825f0572042c4db425f925e03dc49241cf8e0a2822036c4e100da05741b484e3084a055428781ce80db1384271842502aa057418d84e30a1e244c1c481ad068602242848b9b061a0ff474d825f0a1a394c03643fd868606b41a48ebd002a0ff21c4c4e3039f031c06281cf00fe022465e8c830a2233ba141c13d05e9073e0638283039e0e246a245118c160e22287c4e3046e0314044850919061c3c1c4450980fe0a0c75645078e1e24ca224c1e10a0e11c21edc3db0892040a283c1e70a7e078227fc0a708920cba27ec0b70166260227dca8d0e2e2a2a270c4e11f2a13aa27cc705161d13c63828abc89d71c4c2d944d38e26134a270c7130e1e27d2269c7050e1e2cd2268c70b0e1e2cca24dc4d10936258a268c0b5016e24f2263c6390c6e16140ea44bf892e3d1225dc2330456270224dc0b315091266100859d03d10dfe24d837f09322b6224dc37f0935127654c80b51291126e16d82d71559126616c8aa6892b125455d8b370caa2c8224aceff157a193c55942d585aa275a246c25f0a1a3d32243c327061a3e140d685f686ff0b541bf446984a60b221f3c5f70c65022e1f3808b07d5119e06381cf1a8a33bc0658d1a8413317c03182091be1117e316842688bb39b40788e5488ab10b4050403b8076049a229c103004a0294093442d885a191a05fc3c5017d05e605281788883173433e443d84b2007220dc1ad047207821fdc40908222c121fcc9791f2a25d21fbc7050e1e266a1f8c7050e1626721ebc3d702f6058c515870b144d013602683ef039608621f2c0150012040a1ebc19902f6058c1aecd2308f905ee0cc817b07ae0d741f289f10e1a28aa1f2c41d096e108c2e286eb0b96197c366863b0c62072c11f435d833205ec1eb842313e20d740af83e5045e0fc21f2c3e507e20fe438683f716a50fe63868b62850b067414243f18e1a29921f2c70d13210d764f8819902f60f5c21183f90332208c0af86a9103e19243ac85a108460ccc1f883e507f60b5c1ae8f2b168e2d6c3cb840b814603dc13743fb95822b141fbc0a307910f9619983e508a6290a1f8c97112f624e44a6898501460ecc20182d7095a0f2c3628f2a87af0fec0cc817b07e20fdc20d898f16c20cc41eb8e370f2a102c5bc82db1e5628f4531440b8d5228f4566835d14c50fee38883f7964e0fc40bd8199087a2c9c40f882302be28f43248b1d12ca0fdc26c833f1626102c05a8f971eaa176c04e87510eaa049c223873701ea0fec2458f5a87e311041f884550e1a2de21f8c441033205ec22a8b610d522b34187815f131e0cc47aa8e370f2a0b5c1f8835088ab1c4422044539c6e0c3c16b8f4888832c9c584841b12ca2c4c05a84d700a6176c3bf443d8e122ca220dc15f02f7106c0cc81a702f62c9420d819916a22d7c21e804f15963e5453080a3045e0ccc18788230eb22dbc2d084ad0e7a1ee439d8778887b1c345ba417b883606640d3841b0e262c240cc84c5032e29440518411103e19243ac85a109961c2c59488231f362ad458e84a901ee139c3ea87b3088e3e8a0bcc0a70049001e0bc817b000d10e607b8440886f0cac7cd8669020510d62e685bd0141106e20a8b250e222dca20ac7130e1e2c9a202cc6115ad0fe64d6822f13e10fde1fc83f687fb394c12f43f187e227c21fcc22f04622c9a1fbca510466298a1f6c5050a25063e280818e800f001c1f643f394ca1a245234199833228b21e4c403016a0f221f2c3e512710fc61198a2887df1b6474c43d796c23d544c741998e0e0f5a073c0e703310fb607387ca800f039c00343e580a629621eec36f0c710d8e00f8ec881770c6c1b140ab814606ac11381c680b70d2c2e48321035a08e4773805b0cca017c05581cb0fbe02ea1ecc07f16f90f5e1c8816313e103860cf80c9819203821e4c747033d0f1611c80ae83cb02b40f243bd813a249a1b4c23706d1090611e82408777042c13c4391944e1c1451643838c5a1d621c0c1d50705062e262818a86d30b8c40c4363847a244a008c31f00210d8636a858702de02821aec2d706620da2168c55d029f053c2c5426386560f2468083c5024d053e29a853304c5039e073870501ce053c1dd815d05a20d741c8884486bb0d34265835d06c6129c40f8649087a111c3ea84e708220e02168c70b06c20ef4733813909961c3c48b88fb1f360b4407b88ac877b399c691870b0e1e245a1b0c3610272132c1de870b11cd0ef66918f9b11c2229407b82d086c304e4265836306c212a43c787d30822139a1ddc14f01ce057442a833f0775053e073814f01ce1c4c1de43c98092))) (q (ReplayFast.packedGroup 6 0xbaa187c27d02390a5e0d68347087904762b28e6d043500f618a8296805f043c08689568033100408e870b007a0044200830f1f360f5c00c802e861f100419584c50dde1924389803d00220c3c1eb8019104605745578b0701ee0fec1ab401982ba0062187c401098a0cac37786490e2600f400884e3081a0c3c411835d155e2584583833f09f10c3e206870b007a00be187802f0791103600883d688031c1401e8a14856f3e7c15b402583660092187c70b12ed064616b830f06a100f638980110322103401e84c50656207c20a83db038219a4324870f15722c7c07b840106ad10360ae82c8807b1c3c0c8803c859300440c8821107ae207c324832b098a12a438782c9081a0f6c0e88669088d0b26008821107ae12a4208870f103e19241e483cb1f36348c164444783821d4458f8ab9088e2dda27cc0f705310b264a782c913110f26086833f04f10876387821c8723043c0868952832306441c8815d0792138c7cd86008793004428481910722057426584a907ae143c3ac881f10461684324851307f6139c1e487d50f6613e21e4c6490952139c3ea87b3088e2ddc1e445139482293c20882c88a1f143c1c8c19105e60e44271801106b90ade192866b0e7e0b7c12987bc83231424002851302ba132c15b87590b4212a420880a309ce1f543d985f10321144e00883d70e16132c254841109ce1f4c71b81d1126911fe3ed847e8a133e5428445118caa2dda284c5090a1f057427545099f2a0e4600884e30e0a0e4449b84a9021a0cfc208827889ff08c452a44f981461cf455843c9949e028c39e8b1087773a0408142c981ee0d5a0cfcc610d0e2b6204fc6210eb10046389809f002227aa04fc09f00221c3c508409f8e0a027c1648011063a130c0cf8a1485931c2c509801188220b241dd80110e26132c3ac85a1014612a427387d50f661cf44f642c980221c4c16443bb802213aa16ec7130e0a295a008c15d00210b2600589a2833f1b4440f401189c605940088507013e0044164819f03d90b2638589348023138c0088164856f1c4c3858a5480230044164870f0822133425482b709cd0b2616482dd0022002c69782230772028c38783c914310ee638789b085bb004410842c9802205ca083c70b0e1e29b2008c09f0022041c0cfc31f098613147164107813e08ec0088467082212a4382833f0776279a008c09f000a041c385833f0022104425483bb13c90046051881f0c921d642da85bf0b420c7c26182cb0dae08ec1a18411099a12a416e804d060e06cc00889d3144603dc27383b90fa61f5409b8e3704de03440cf401184760d0c00841078e16002c4d94011820e00442f586a10592390410d44d18e0a1c2c5384467863a244a22fc3471db900463ed8011033a0ba215cc00305711036389870f12cd0fe607a863e87b7138c71384d0838713340e143cb8e160f6a15bc7d31c6e3afc4f141c78fa21dda04fc09f137a103404f81c709fe0adc69184a90e1e132c54e800b147e104427380a30faa1d6440f8f9b0f66111c2d0864914f20f2c07b8f5a856f103427f881f0c921d642d081c702ba027c20884cb1a4612a427184e70fa61f5471b87b3088e119c6cf845f07f20adc53e445f8eb2060c2c28d2304ee0b84697845f011213e410489ba89ff027c057440d813e1c2c4e143898e161c3c55142878e160e2204fc09f038e0574143409f838e027c206815d1255103637f81b6813f071c0ae809f081a160227cce6d09c311b478f448f867a186a041c0390105119e49f82b712810fe64a08d9f14fd039e19383f880bb017407343398a4a0602152c3390549039e2ab80e6854b043c15241c78e260fec0e3413b864a04ec377440188022c5a224c7230e4a2a8a213c4671515071e38981c7084e10e63828b1a884f071c27c84e1038e1c14546836514ad075e3828a8c838f131419584e1038e292c5418b0509960cf42f281ab003202dc11387cf035e207c33481c10ee6122c2498649160e2abc2238438838f138425484ff1f361d642d081d7150a29345588427099606ac1138313038e397427341d789521324247844903ad13fe0c8848f09fb1c2c545448f899212a427387d30f760952238c70f1571119e38f8a88889328ec0518a82884f2c140518a4c83231c2c58c404380721e4a01dc191008e010c0934039807200ea15cc1ad05710ff678382ac87731d2c3a684470fae123c27343698f4e3cdc0f1400b801613841dc836887f30894056844886ab1b5c3ac84c506a90f9e5b485e515450f6e38789988773062c00243898e0a2a92002c70b00090e0627e8a97016a251a1b4c00b02e50d56155843482e71c2c0b9432d865a1c7c38b8a36865b28d438d8a388573066c15c830c846b067411a42b984b606741c0428d8e0a279a143c4a9028a24aa12fc5050b2508de69e8dc101a2331a11ac6a1058904560bc813d022a0a1a0f3c65903cd08763828b6a84231c3c01e41f78a023932036c5050a1a1632005c4e100da002c262881f147a348c7ca815d0636138c21382110da20d6c181832d011207dc09e8dc30a0e087413c400b89c201b47cd8d230eb2077409383e506aa28f42de86d7103e3e5437480ed08a6002c2dd815d046e0f6c262827709c6109c10886cd0772119c232820883db1c1449b41df8e0a29ea057c7051389027e26584e70fa6) (q (ReplayFast.packedGroup 6 0x141a24149800a05220c3c005030d13ae0028d2689cf001455044e5800a2e02271c0051691134e0028b5489a3001439344cd800a2a02265c005155513260028ae88983001457044bd800a2be2255c005167d12a60028af0894f001454d449d800a25ca24bc00512b5122e0028994890f0014580447f800a2cba238c005148911a60028ac2889300145644439800a2b3a219c00515a110c60028a48884f001452d4417800a2972208c00514d1102600289ce880b00144df43f7800a26ba1f8c00514650f6e0028a1e879b001450743bd800a280a1dcc00514610d560028b6686930014575433d800a285a19dc00515250c960028a9e862300145634303800a2d920dfc0051689065e0cb81be801f170c00742ef8a661d9216ec9690e06259a15fcb2b0e062c9a15cc6d90db6028213fc4b704fd0a6617c8ea8831f063c27f8b32851b00147b540d9996e370406c8d1084f3034c69b4243800a24c211ac0050621084600289f283fb32dc6de83a51b8107c6002870d168507be11b80d501ba31fa0f6c1ed144a19444e641ed8c9e194c4ea41d782f207820e7c00514621a244f041c58c3a079a0e1c4c502eb00140ba41738e0e05ca0e0c69902dd06fe0df87070e062cca0dfcb830e222cda0d5c7010e1a27e20cbc1970e3207f20cbca370e4227e20c7c233045e29b20aac4c5103e1d64699809502a905d60cb81be82e71c34569404f800a013a0b8c005009e2ada0aac64102d1051600289e081d3001417740c9800a06fa05fc5dd0bca2daa055c313015502be71682c4803302b405f85cf01d1003e0d6834707de072c11c81ad068e0fbc19a819d057207540f1400b893a02dc0598982800b1c4c002800f0016070400c400f8032069c007400b8016001419282bf001f002c0f880058e1e0014007871313e9003e0078171003228f400283b8801f1c3c0ae80050a0e05c40648019001e06e440f86491a460014057814501ee070c19f89e305320b8469783d7048608d40aa827882e3001410840c9800a05ca057c175000b12a40024021816a03243b8400589d602bc11d815d063a132c0028913039e105c01081ed09ce1f4c71b8171051902be0c781c5015e13aa0c7c0af031e12a40eb418f815e063c25482dc831f12a405781ab03dd02be00c818f0676399c057418f863a098411e85c9044a2cb40f2805f008e0c1c181835b079a18cc0c7848686770574733833b0e0a26d219dce67044e1c140f680b914390cd611c8e54865b0bec71a43258e1e274214cc4a7053107060e084708633161c19e41c183820f6a0e9c20703a50bce25e841085c70c9c1aa42d5895e1442164c31f0985077e0ef8a76809b0d1c02642ab8db20aaa13cc10504f104ee26287590b6a04ea10ec22f1351031e695858e80ab250c318400b80160062025c29f024d002e10e804b04c2002c27180c700aa0592063c0c704390a1e1a3819b08d109060ce8468843b084419a817282d738bc2f6404b8032012c271816b03f7057430041ef8e2610e20dbc4970a0506be366828e828308bc4d841079a563dea025c0190096031e7d08004804b00941a4404b82ba0f6a008c5050a021ab2005c00b020e00442718457086211f2008c2f3020e06bc0ef800b09c60064063801108ae012c23e40c7866a115c09083f70166043410e80c7018a17946964107800a002c22b84e308fd012e33782e30632249c08081fb051e0c0412b835b1d223d9c28086ad0da9004611e824106062cb2005c3d7064a0bcc0ef810703be06dc0088e6700160504272847709a20ef402541b78016004473381410956129c14381ab14bd05062668dcb1c6e1f4c16a81410e0a399c59e41078016041c196847714de08740f78409059206da083c01102d6041c0598227067613346e587550eea3be40a284cd1b9638dc3e981b70282182474f433d8b0a1894315859f01410c960ef81af067a0c921e5c6370c720e262c28142867b1c14005801102d624ec4c181ab867a17940d5432585e606bc1e581af0022399c1f842d5882e06da164c4ab094e2dc2143c4ab094e2d720efc28703be0b2414382d51cce0c92164c2d5069a0a1c0d782c914e90a1e3828287066a2712179c1af05e5075e38981d6850f10141c480191cce0a1a202c4050892109a202c0191f4213ec39184f8864b1c3c53c41af82ba06bc16ac71314e6006427e816b03ad071651e8018835f1c4c0e2815d035d0afe733801883e31c144ea41af88e200640d384f08357089c0d584c9016e102477c81af0eee122c3e88140838f0b544fb419f833e10120e0c4d3098207020e2c15d0032071419284c11f26070421941c58e2600640e3819908721c142f280b7057e3d0c0e282dd15b606ac11381f0857f10242658d1309ce1f4c3dd82bf1605071e27182f7001611dc16e8d130356089c21c87cf038e0502219c433003107c634981f0820f0c9451e816b1f26041a0e0c1c109a513e638e8aa48953069c00c44339f260f6a19ac1c1098200620c4c24d066a06221f6c3ed0865117e6638cc90746330a223c2fb0d81074e49081d2823b047473b443d939e09344f0441585ae38fc0c8403b865613143b3803a8823030c22586ea881b156c0a744018b0a07540f343fb8b0e072a1e4c5870b8618ea187c30f1e110bc634982f086bb094c14841d383a607a21abc2ed08be) (ReplayFast.packedGroup 6 0x3e4c0ac8041018e11d415341599d26393a099cdc1196e0e7c6df4127865e07bc02281fc823f022403f804f0a5207bc65b411b85be393a07bc4f90ffd0106020803a81c70db401d40df87520e7c6f040b7888612fa01dc0b7007627a205bc163077900ee383803b141102be2e48244807702bc01d870d140d02be1a681bf0192006c0f8403b82be1c4400d80df12d5009e784850d0a16004a00dc6dd0036005c01d80af0da2009a057c03b0dba006c00b86a905c901de28880771abe0ea46b04077874e0e946b540139cf2004c00a815880771b7400d801709de1b7400d801702be00ea025c07f08bd00ee36e801b002e11ec131801b0dba17e400b84790242022421186a901c61b5c357804b02f6069c195881f0076060c36685470c7208fc05b8f211cfe02bc03b807f00ae32cc22f8ceb1942149403e40b781120bd403b80af816e27a44e582f1125101de207807f0a12117a025c6dd0036058c00b4037888e02ba00dc7590b8a171c07185bf0b6a061401b82b70306161407b81270036012c40f816300ee11e436884ef023e046a07bc2b70eb2171c2df85b5006e060c2c2804b02c601dc0c280e301ee11e42778ef5023718e4162819d047d03de3ac85bf103e197c3f2407782be00de3ac807705c216fc2da81851a5e18ac36a865f02d21b9c15b85c70c5a348c18f85c501c600dc025876b08fa03dc2b68041077903de270856e80ef1d642e383f70eb2171c15b85a10b8a208c40f8649042208d41e68333045e028c03b844906761e5c07b835080ef08bc0c88797045e0b5c03b826e81c7038c3ac40f784220b5c20440e390461b7407180170c4234bc2df85b5030a11f4262832b03060594716856702360b12071c0e30c3a1b3472140e3903e038c07b86210f7e108c11f40f781ee11e440780e308f6108c31d85c5124204cc4dd89fb134a0d944fe41338112010207bc61f0eb1038e333835e81bf1aa41a689d110462d04099847902f502de05b8ad502c6130205bc0b702be130205bc70d15c6130406f8aa90d5202da06fc955098211ec23c8add02662b7a05bc70715c902ae23a837a80fb3c5403e40598d5e016204fc701002d020e12180b506790166380832480a3005c36e82f680870f240e584c6802f0fc4055804300a213140ba82110192016406483330106027c0d381910f361d143cb8781103e192400b80f5024e027406f80e300fe185204fc70d0979020e19981910f2e0b5c0d38759103e208c2d08649010610c4264840b0951020e40f864910460ccc0c887970f02005c03bc0f707b50166027847109960b4c107879b0e8a069c23480a307b20d12028c3f10156070c0f9404387e203247ca83f1015602dc0648051103e059402783830086069c411804b05ca061c13b86490446013c02c807f0106117a02cc4ab090e0d142608333046a093412a40438192027c1c1804f007601440b882e703be03a43538d9b1bd637a429280d3199e00e42aa8db100b237bc03b80431bc5077e40f86d709be077c0938485078e09ca0efcea5103d02de0b280b703bd095607b841483bf07cc0c3817b009e0844199823506a21e543c28145054a102205bc0b1016e0d2c7e788210352077c0f9c28d0421077e02782e5030e302c1088333046a0d440028ece80970cac33481a707ca012a055c4fb01921d841f88e670592013c0ef80ab0316399c0f984690a2e11c20f9c18b09b207cc691847f094d07ce26c82cf049a3afc3a887811a4604e42478271082d02ae26484cd0996206c3a8876d1f2a1d6421885a10155077e164804f09b2399c09c82551d7e1d440ef83250872123c0c5841083bf07cc34481df0ce20c4212ac4c9099a206c3aa873704aa0d22164c04f098a0b2418f8e2d05d20b2219dc7b3014612b439e8310816702cc05a833a87e71a1c1f941ed83da146e28d8a388a6339d473b450f821a043c4ac402f8a1e00bc57341b5857206d2294c40905b20ee228dc6dd03da288c32a89d2886710cc28cc7010871145e188836503bd145636b81968a271c0458744ff8c1a180c67e44419bb2377c1cd8cc685571bbc73082ab088110161938b0a837f06fc243435d880a089c1fb41bf8e0e06fa159c0f705650b6e67a861319d5071e16d81c686430c841ae42098522094c1754063873e3e02020c4ff0412018c0204511991a32441d18c928a1f00bc08589708a1327ac16989da85b70b6c16989e483770a240dd82ea8a0f1c1c4cd43678a820d9a281c5db152d13fe10484ff074a0e5c67044ff99aa0e7c6f942a78a0234fa0d0c6a9054d053626c833f03420532099c2d701ee04ca27ec4050476032227dc15d04850d4e0ae848a855f0abc6a98d7f025e3292157c2af1ab604a466542af825a04ac64a416b9cde05aa125c10d021e2572122c41d0c75024e0b1831d098a39842da824b024e024c122424b863a131473080f50dde19242d08e67059605741218409080a0f341fb881b0146089c157424586a60c742628e610b42399c36b815d061a092c1218409080a0f341fb8139067e028c1898227048911fe12682cf1d7e1d443c0827181ee131418e81750dde1924138831307ed0ace167824d0caa0aca05bc405016e0cf20b8c47f05b60b640b8447f88fe0b5c027843889f314dc29e863a89e30fc421ec701077109061a386a104810016002843c868b)))) (q (q (ReplayFast.packedGroup 6 0x136c0548475048a3d1c25f80c1030a157412f858e8163022420e80010116016c0af8479024220040bd80b108f604440aa839119350446117821d135604444d0408b8446016c044841d01160b94057c0ad0065022e20e8223015e3bbc2ad808b0b1e0bac0c6408b8446107477780af0ab602240008479079205ec09d808b08f205ec0aa8089083a000402d875f02b6043c4eb415b8da6326a09dc1550bb2016c115808b136e043c09a8749104a0732045c21503f9016e09d815b00b602240c3813b02b6107400081c701be0b2c111868102fa035412b84e9011503561e583fb01a9022e20e808b093e0ed40ca85850b0e1b1c050c64701410656251849f083a047c1548244811712d4177808a82fb1b3433080d481170a3c145813d05fe022a0adc22d038e061c23c817b02aa0d3c044822313da0c3c13c814309de337a09dc509051a05541a781c701be061c165808908f6351c4f780e309de334a02dc187038e0d3c0aa89d701be3e6c4fc80890446107423c80af0b923bbc000817b0426043c09d875f00b6048209dcc97194a0a6c36686c70dbe340a06fc1cf13ae0b3c4e440d5823e18e427c81ca8003056c06f8223065e0d4c00086390c7611e406183288003088c06f83530036000406a81550da61b34363813b19e233cc1a789f90dbe33b430e819e82b7088c1af40018446000409d8155190609e474340018446000436983528003055464281ab1eda056c2a780df0bf2088c197835305ca1abc130863b1d1a31e413685250fd61fa43ad85f3067205f40008227032906ae0aa8c85190608ec640415b98f6035465940df84460554197822d028206b406f835306be04f40d5815b05ca04ec09580d908f204820adc22306a63e6c14040df84460d2c06f815b1f5a13741afc04f06bd036606c8ca086bf061c172813a86a70bac0e3813a86a31c3451a434599ba08a4674433b9c06385411b8cf2817b088c05e833301ba08dc709433399ce08a46784325864a18e2194c80f00810c9631d80af101e248402042338ef60102118c329162108b625d822c80b301641924141828208c411989a2828305044fa432981c62c1218fc70714490c4615882a11e650c2e00487fe85fb33e471082551c310afe381895e8223135c214811102860e3429741c3857e1c440e142f788f61672178c0ef1f590bbe7498da91d1a398a11ec163017308f40ae84fd0446090c1fb80b906790b5e044804085930e5402041fd8bd207f215cc09f091507662b281d8856f112c0204247865210d4123405d8b2a0172107c20f126508b64fa822d137100ee1d6803a854f0ebc01d42a5874e00ea146c40f007509e6203803a84e7106401d4271874a00ea137c3a3007509a61d0803a84ab0e7c01d423b873a00ea11bc39b007508d61cc803a84530e5c01d421f875200ea107c5770075046e129811a80fb153c03e40438472010a105c61d05dd059e29b8ed2800f059c00341fd857209a20f8c701163107be386870716b1077e386870716d9073e16b82d3138d070e3838b7a80ff2ccc169810b007601fc0a641bf82f61eb40cc418580d6087a065c185037e17f42228cf5019634720dfccf71a92032c68f418589fe180c3068d4b019634820aac07f007504ee0f7823704f232da06cc0d518ed00ce06c8033169d047e02080f10c71031e383870d169a006c5a5409b8136047c7c78d06812b12dc11484e90656207c3668095018e157c2c4813b02aa06120d5cc8b1922035463a41858abe39cc1f28e76818f025413b881f0d9a1d640b184b7045213bc01d81850b22022478985c70c56031c03f8cf3033f1bd467740c7818e103c4d3822f13d5031e0638e29074a0e7c6e341858c3a103204ac81f0eb20cac27486d7089e09cc04a8e72822700ec01182ed0112044a0c1cd331ced05c62ee850282d315b42b0804082b3044c01d4077807601dc3f3837082af20441b3837c82870e1401d405980b2139a099c04f0811049e0ae83c503e501462e0805102850096012803a823333146bd81291aad03a63538127033e08bc1f989b281bf0d2c35a882080a30ae434d4025804a01440b082ea817b336c70080dd1b9d0146012804f05d10096012805102c2071a028c04f0097027c25e82cf08710096044815f004900ce06e80d71a2900960258051004a02f406f8119026600cc35380e9024f37a406e8cce8067009405e804b00a2055c06f81190066054c29b858f0aba10aa08cc0bd069603c4742830f0a6218d418583cf07be119206fc1fd02263a14149845f0ad203740e78de880a310740a38051013e0d4a025c0df09be009408c82930a0202f4742823b05d6071c044820b0472014420e84750c6211842e287ab00963a4c29382a9051e07b4615411981be137c11d82eb038e02240128051083a044c019847502a618ac29b87ff1e2601140db847281bf08ec0448025017a39e417581c700a212d420e811300661204315844b0dd6018e0d589f70e0e28e2019c03300c6037c6ef4025804a057c24140258232009208fc0d3019e31b208cc23b02be069c17b4113888220ac661839f1bad031e65d8cbd072e32e2012c02505d60ba40b0804e804b0d2c7e78821035a0bf40448025083a01fc0278529196e130c0f9402586963f3c41081ad05fa0c1c04481130232009408e811f02c2031c1bf8126818f) (q (ReplayFast.packedGroup 6 0x7e40ee875880a300141a381ad001e00f414b8423064e12e4028840d0442069423a82aa80a300f4010802305da001439684ef0102042201ec005001e0d1c19381ad097200f420280ff055500f6002800f0846008417682c505a206b41a38327097200f41c980cd044100f60028327097213bc24882e3055615a415b400f800a0d1c19381ad02be00f473980a500a20cd411c800f038a085c0f18eb1018213d4037805280a30084028819680c3039416e4059800a11ec0e94051800a0c9c0d6834707de0144277804280a30084140404f800a13bc36382c8807b06b41a3832707de008409e803d050101360d683d51c8d012e2108108807b0cd40e585c304f500860b18004802f1a645294005800a0ee4380802107e1001600280c902ca02e42338144800b0504121833d009e102419b8f550ea61e240648295002e04e43a8816502aa02e40028343063a0d6c165810b02820134126803d054606a40c982f1042e1ad413c8ca0800b0164002835d028e031405980c902ca02e40aa808918f900860038164800b0014064808b02c900160258061019200142e485a102ca05540ae8021059611dc028814d02160512028c017092e04cc24e892f062a12c415940218192059405c804f00c20014049808904ea057418d86d508ee3404121802108120144084409384ea0c6c2c281d50da60d6c18086cd08590016030816502ba032418d804f0172024c00285850b0e1b2436781e7060e06c422a400582ca032405c863b000a0162049c1650636013c06480b906b60ab414c81ff0486008431d406182ca05540ae80c9002e013c05c8149024201840448ca50dbe11f4653820d0da20ff2030c16502ba052409080c90b92170c0b281550172022423e820d06fa327402c802101b2047c650836f00b708a464f405989f60592025c05b0192005c0b2804f0282146418a804b0dba02e411281e5078a2cb407a817700b206a40ca818902720ae202dc195013e059406485f9002e013c0a08519049a055402581b9069a122c18184d3067e13640858d9f016a100c0a5875300b63c0c3c480610545020e08782bf049501e603c80d701ba0a0c686404d8192008412140078262058c02780c9063a1b7400b875901060d041ad8093098a1bbc29d86d7009a06a473385a102ba090c1e6833d0812100c00340d981b23262098c4c502c605d2070c1551e49031e0f78513161902760b883e680a713bc0204025818e2c12010c021047a0014233804f083e399c2194021847a0014233841f1cce0ffc010835509ca055405a805305b203843a9809d0e9a06ac09b4021847a0014233843c800b013c20f84d9047a04e400b833f004a1d440028b2d0352102401e8144800b136419f80250ea20554027841f07fe00142138471086200841678131013a06ae07a831d1ee100967aa8ebf0691001600b8317067e013c09c8025000a1cc2012c15507fe00940de833d00420512012c155028e0ffc0124195813e12f20c6c1ad08ba085a0b2c18702c9062e259844d0886112c517401380261434784418782be0506064815f02ba08440a083f100361c341dc41418dba057c0fd4127824e05020c2c4b5076d05fe139828d142103a60748cee82a305446e440bf99da33c467786df017d05f66ec8ddf046e331a005c7010015056e2ab8310828305046fe40e981d237fa0a8ccbd046e37420a0ce0f046e33b209dc27916d5049e093822904aa335a093cdf504e2338a08bc20905d90446649823b191d0426088810904e209bc66441119bb2331c1528de48213330c10f8dda81e336341388d8481d308dc1388e1081cf1b4c0d740e58e22141a06ac2371b1102f61b9880f02123652048c0911c2633c411b8e00817709bc1528cf08163387c1388cf4815f09bc1528cec815305fc14787ab0b1d02460488df704aa336a048c2710665023e6f28dd9046a377a041c23d019101ee0d683470c8a0eea012c0830486051407283370216045a003c13907ee0f3419e80250626028c1d980530bc202d42f186f901c21d4403d876d0e62023c0e48251000d022e05d818b09e1001e1278006804b0cf401283cc80b7122c2698303004b0ecc0124051859e0512012c4d5016a0dd402940018446022402d802502aa0144000808b012200cc6638207198609bc1148cc91d4e3312048c2e50122022c0448051000200940aa832302be0efc0548cd30d6a328405780e313be042c49740af9256042c4ed40a9804a025e14682791415022e04580918122013c172409180a200940aa805b0112331c146827909c5022e0448051000200940aa805b044611ec1758033198e09cc1468a1108ea022c661811f06de08a4662408b89f22312028c4ef083e009602d80890446009427581f3035a0594093842500a100962778025028208b40d6805b0112088c028c0e7015d00960448223083a000402880f1004a11e41ee402581121074000805100de088c045868100b60bac0198091004a0302028c08b0112107425a805b044602a42e085c5012e0bac074803309b6030c1e98e8d00a2143423a8677027a02f414781ec812f11ec111808901161a0420e800101aa02a4058808900021b64111868105ca1b4c31c8041012e08541f18f9102a102a620e822301520bac369863a8153022c3408089083a000402d82230066024405880e9004a) (ReplayFast.packedGroup 6 0x1341ac8f79055d01d6209804d01b1012e0148039024e00c467685830fe205fc022805918e61d6414680db198208f40634031807200a40188ce319da08ec67a40318062087c12a8e168063387c1348e0e805300e40188029015e02c2018c02100723994029875901b209e40aa8cec805301d401880eb017a012c05c8e6d1b720e3c2288d9100560ac43b1875b01a2017c230803702520f841008d6f1a3a36ac29380290a3a14040c08e7704c20f92068c38f1b2203b422681291add02e605c804b806202f47028e3b1b0e03cc0188e051cca01d4068804b00a61642068c075027a0fa203ac031017a01d4702855f0526350c06984210c5e03446e640f38252358a03ac3c100ea002473b8501006e0de2075cc53186614dc15a40d381a637f205ec03119ae33d405cc5371cca3a1400480370ffd00c60758cd7017a00dc1d580bd006e0804657852508da3294235802b08c2014c02f8457173e0f846398e6d006232d415887630eb6060413080b919fe3cfc0c140b98d6602e205ec77b196a00e40768ced00b2112c67f827d190e0e3c228880f194a00ac67e82a10d6607d41fa8aef017a2a5a075c21f01d603cc01c80ed089a35b4094838f1b1d03ce10f845708d611b401580391b1e04a47368d6d1b6e1adc6cc815b0c7a3892076ce791e12140418540eb843e00e46fe40e581ca08ec1378d5c81cb35a41148d6081bb044464840d983be07c458d40d7811203360668039003b0074674821f1c29033670d808919f6095401c8e2281930cec1a2827104aa37e205dc0510086081a05cc63d02b502ce736818c81431b342c380a0815b008c1768108813f027c6b540ab84763612053cca1193a09bc65140a599f202ec66d409f9ace08d46af407d8a4601f204ac52d00f9024e3d584f6800b0614002408b8316001203dc2f7000901e604a800480ef398c002407581560012039c3bf000901ae739800480bf136c002405988f60012029c479000901462598004809f1374002404d82c20012025c41d0009011e25c8004808712d4002403d89d2001201bc475000900b6016803719e609bc67d4037854a09c4711402d9c12337410f8e02803b08ec1348cf2801f18e41404003800a12e40d683270042003c026804b0ed6000c7398225080a05e400e834707de096418684a101e600b40118005035a13bc02c804300ee05fc0978b9a805b00145c984ef18461dec12a8c20803b00147a6850109de0df40b440038006008401b804b064e003c0d6802d068e06747408179003a08e41718196805b000c0258327001e06b47a6850d005a39fc09e806a8007008401b832706120c1409e8002806f001425c832700961dac026800f035a011c01b86d30079011e002800f0042014406f819d068e057c026804b1dea12e4193876b035a11ec01b80470612013c1614047800a003c026877b068e12e4193804b0ed606b403d8e81014e011c00e81e909de3a3c0204051800a12e4193804b0ed6013400781ad08f600dc3bd805300a23d34277816880a730845c98237183d0146002834709720c9c025876b001e06b4740807b02f2007402381e909de3a3c084404b800a0144010800f00ea005402980730095014e002805108f60f92028c0050042003c0cd80df05ca019c0388075064e06b4112811909de0bd4028805904aa08a46614051800a003c038802103360b94033822509de0bd406f807502320024028823b04aa160c6644051800a003c01084ef00ea044a026c005001e008419384b9009a39cc112840500a211e427780ab022501467b6807502290136002804d08ea0f92026c00500a2003c010832702f2007411c820508f20014001848d04b6067423a8103008e091c0cb401d864e06b402680ff070d000e0d6801d061a000c03c4051801e0084193800d002a10bc07680fb01d6014c7a6834700be1a7c02840798836065a02fc005058611e41764053800a136c2b5856d08e501460d68f4d068e0fbc03d81b50a2a170c11c805e807b13bc1194013821a0e44383895e801f001427780050112004c0078021007a01441bf82e700a601e423a867b02aa333424a870d0a3501e6002822502be048417a8079051a00ba03ccc9b00f235da029c00f00420144173837f007a022409e803280a300f40288053035a0c9c056806b83c2011c0264053800a06b4028803708f60f940af800f08f20484010817b007a0224009832700d6010436386cd00a61004166825d03ad01ae00287e7072a0c940fb813d1c8d0146002815f001e11e4090802102f611ec01e80890026089402886d3064a014e030817f02aa04346504051800a11e4090809705e900f6010823900260a0201bc00508f60c9c02c8049015a126200ccd831b1208d46c64013811200840098019007a001401b804b89de044a01ec005001e008400982e706fe00642118037007a053c025403d800a00dc173837f0846157c0254037800a0c9c13b820d02ad004e002803704fe142c00c88230dae12e423c84e9002500e62778004806f001400c882304ee13b421186cd08420b5a007c005035a057c1a3800f003200f4411827f04ee00dc01c84130442156c2b28052806f001401e800f04fe1a744118759052e0d1c19381ad097206842298e7303ba085c0358036807b00140078297068e06b400e8327007a0144739817900d6))) (q (q (ReplayFast.packedGroup 6 0x9c6698cb300fa33aa013c01f008a014c01080050ef600bc084802d053a0b14768401380a2014c00f80590026013c0134013803601140178053003e00841b98012804b00944b040138ef60b140bd810f002605ea01dc0530075018603081c280a300e400f804500a600bc0028e651b2e0424046812d173501161c7801e8077399400f4035803e014c6cb402f80a6007c00280cd1b2e00e4045401f800a007c01c802f0112016a017c045006a1b34010805300b2061c40f817b021a24bc01780e3004900be01a8039030e0164029802102f6043449786cd103e1b1c00f8005007600bc4bc84af00a100ee00286c700a600840bd809101ea061c02c810d125e10a42b884ad087e1f1c3d8808900750246048845b1bae04ac6ae40919bba04ac6b24087818e0322028c4290ae20b141968051087e1f1c3d8803b0c2e019c279806a80770564064812d08b600ea028c0f5025601ac7508158808b00d436386cd0ae2007c010805300b2061c40f817b021a0e44497896112d20cb421480e3095a01143e382d5087e0fe44a540458f620a340aa82a6804b1c1c4bc4019804a006201ac0050072012c020801f0042014c02c817b006a0064095809f0b76179c0338187008a3e6c0108060808b1abc2fc801b008a050c6f88e0d00fa36d2022c10d13061c1c4b1403584f200940868187051a25ba012c0c10156360200fc0050042014c02c8039030e00d40ac80410d9a1b1c04880c9003e025c05d812f19a610ec37a80e91c561d64014831f0dbe2c8a00fc0390192010400f8121027e3bd409e8ef300f201c4129828b1d2e041c140804500a209e4146802480a31bd40744045810e082c14c403580a6061c1b14005811200e400280cf006a0084029817b001e0114008810d0162061c49640118022327a022c12d007f01446c5821f1b1100160c38059007200fc0028f46807f01640b3803f0f1600e47a380450402039c363802100d60cb406f809a80c3043403040cf80a6016407640cd80a63992065c2f5191a09bc649405b80b6360c06a8ca080b7016c12a82711b01031e0ac82f5018e032c097805a818f04b406340cb9a9e0954644400580120012063c45b0256323a060c26f0452362a01fc053003e01647a3803e8177357c64882371acd02ae05580188163050c0aa82790072337a041c203058901ee086808280af010c2b2816a807f00e40074035816200d46ef821f1bc100d613482551bc900ae22d8011994608ec650400f8066029c007802104c6014c031400f82aa029c01f807b005200cc0088081001e076406184810d5e0804015805719d6337c295860d0a9a15ec3f5875b1d8600d405886d119e100ae053803f00f600a401980110102003c0ec80c309020804309802b19c232a428f80bb017b3384357857b0fd61d6c761803501621b4467340bb99c2153c2a58cb1057a0332015c0a7007e01ec00781d90066004404080c30902080411d8cad005602c413280bb078617d4638800d034a033c64240bb805202f43ac82fd0dbe2752015c0a7007e00cc1008cad008e01ec0df80290022020400781d90186120408282cb0da20b7c09a875905fa1d2436f826b1c6e0744015407b814e00cc24080bb00f50016002841306f500162098eeb01821674002408184020204191811b0901003e01980a70022080424080bb06f616740078081027e046a007c6310eb200841128249001d030e0aa80dc817b0b7c14740bb830e007a05cc0330901004600880b7830e048200ec01d1c4633ec12a8e1a802300cc053803f00a611bc236801101723c3c2ce87ff0d6a023c197823d1ca2035c06580b6817301340a9808f85d6071c04d4069879e2482008c033014e080405d83c3040e0f4409e80c30eb20044029846306120bfc14882e900d205cc01082e9038e12546154011806604f401e80450ffe14141b58207078608040908481009a0f84008830905fe023c36a40b7946a1a244f1409f81ca027a053ceb7071e0102047c1bb05c902360468b9d04de2e52046c21f04e230c2045c0a701e20a9410f8d8280b7016c64e40338042016405b8059011600e40198089011e056401181c704a601642c88039124e3bc40808323011a0a242ad87fb1d1a18da047c08b006e3992045c03900b20224019808f015900ce010803280a309541348d8c806700e4225808900b2014404580b90fb60bcc3ac816d0dde0bb401181db0065022e02c808b016f0bb4047c7db00c5022e02c808b011e00dc05b87590173016403140b78112008c0618155013609f4058ccc7198a08ec664408f806e1134225808900b2164429b858f1e26142c2ad8561011e1e9c2c180450162022c01180630eb218ac01940b185da0bac08b87db109220a419084470bae007c31b866d047d023e02c8591089605b4031404b8096023a018c03102a102be176802302f901d622d8cde8097012c114826f1bc1012e6ed823b1bad00c6018822904e232ea018ccb904aa371a015c18712a100a60aa804b008600a401c81270062338c676878b04e601d402980590da61b3436381bf04023d1c665828f19fe00ac22d8caf008a099c65281b707d6274409183b50b0a0d8203ac7590072012c014812700622e7c03a80451e8e02dc01e83e080eb00e467682790052049c018878b18e6033c06d8c87198201d47a3803701b2) (ReplayFast.packedGroup 6 0x1e01c8cea8007005c3848001800a00840318007030e1b5c0078009003a007c26b80b50662000c51e802500020382001c01d00123e2c3aa87370e8a02d426b801911ca00a40118027000600940d1801a8003000400a4029800201fa013c00101390096000818e8047000457e401f8002266200ec0011665006e0008a6c8033000450840038c8a000a009c001041d00460008932801300245b4400d80021642005c0050002003c1a889f4800300840058039008e061c00c8089003a003411c81ad00063b9c1b4800500260004059846d003e0c04182801b07160d5c2c781088003002c00c8089003a003411c81ad06d200140018ee7001209e40c38039008205442c78f130bd615840088000803f017c0598461023a0c14012401d86460cac00482790072001401982ed004619ec0f68de6801b00640448039001a0a7c035800500661ccc1f2801d00260014044800b00721144236806f050e023a006c0890032061c0058039000a00cc0098073001a3bac0138e6d0ed23a14228846d0576365400f82eb0211009e00c803300e600140048279011200e405780411ece04f403c8093022e02a2006c019006601cc0028089007201ac006801d808201e4031400d802600140448019001600e473b8e8508da0034056881f048203f407c8f2f0039009604c84a4803f002c1658ef7038d00760e381088037002c1658643038d002e0c38021001600660d3800500c5002e0028021018a002401c806300163e5400c840314261c344f540198d0208fc69c400b80160e0200bc0091431003e384800e802b09cc13c8b688027001405c401184360d1c10c830703663904142400f8e2227da004c021001e1c3400786af01b200e40c38963001e3e540d38759149a002458285a1014600441eb803704ee08c40aa8cd3024a345a008c33f0d0e04340e88ebb0ea2124c2448376801f001450d400b80161c34003849a801b17ac02a4009851a282a002c039000a1b4436586d300a61abc00485f9001a003c3bd8089005a004400a8019002e022c00d821f054a004c6d9401b833e09bc37a8cd88033014c407800e802b148c29080a5043e3802009c54b0af63b541584011800a1b4c00680110112055466a401180a6003401c80050da6003c04486cb005a0044138880f0dea33da008c0050da600e4044815519d5003e00286d3001a00e416b400d8072001436580590da6002404480cf003a003410085f90da20b2c3578155001e08ec2a58ce7195218f42908085017a1fac3f680c3026e201c41780490e9a03dc2ce8799044600a436f865709a21bdc0c8400f8012033c01c800502aa1b4c04486cb003a006c0298ce1001e00ac0cc400d80b2001436980390012022400d8053001a01242ce8631002a203c01c80050da6004c0084015810202da009c039000a1b4c36580d700a6066422d815519bd003601c80050da6014c02c800d01da030a006c009003600e400286cb0da6014c02c8199001e03b406b8011025201d2004c0050da2207c0c3800d00a6365c0098053001a0164004859d002a005c01c80050da60184045401780720014369800e802b00e400286d300a60b840538199011201ec045400980a6002473c400d8026022401c80050da6010402c859d00921fcc03483e300a600f40064011807e0042006c00d080a0fb473d40138112001436980390052004c306815505b5004e029801300720014369819900521b440aa80b116d61b7c17e8cf10476339a009c0531b2e014c02c801301da00a43098039000a1b443698015043e029436f813a802b00a43098039000a1b44369813b0dbe381c13880a4802700a401c80050da21b4c02c80cf0026055467580a519a6183436f8a1101c62dc2009c0050d9600e4369802d0052014c3bd86d107d2015c1c7808b027a004c67580a5196602fc677851f00b9004e0948d6b054a357a002c03900a600547328005004205ec04481590026005c16980b113b9005e00a80531cca0224010802502f5004e00c801700e2001402980151cca02240ac802102f61b1c36680131d46007c012834f006218ac0f584bf03820c62012c0b113d9007e00a80170ac200846f687590501005e0028053002a399400c86c70d9a004c0108059003e005c160836b05f6019414080430b0a0e247178360803f001400a80890d8e1b34009802100b20c0417c834700ca007c1b58281002a1b1c0098043000a16141c48e2f0141007e0b7806d097e1724315868100610066044800500a6005473286c7004205ec043813d00a60054732800500b61b1c010817b02b204b4064845b00260fa471586f519c9005600980050042014c02c8019008204243bd817b071e022c095812d021a043c0658e7906e60054004813d030e00b416286d5086e01dc497895908b2257c32483b104f212bc5cc88048033007c00280531b2e003c00c401f80a6365c02980050026008402c804b0256027c2dd8f9b003e019c09e818702f601dc1f4810d076224bc030810f021a012c09581050d5e17e4041850f12be050c2678279095e37c47068c3b1b6a0254402401f800a012c09585e7013d004e0238039008a00bc00f80050042014c02c803b0026009c36182c7021204b40c3881f02f604340bf892f19a6038c0124027802600ec022802f00a6007c3bd80050d5e00d4084812d02fe)) (q (ReplayFast.packedGroup 1 0x4c139800680070014001814704f20554004841301de00e4006800119d61adc35d8cf319e2114415b85f5008100260aa800304f202d404480391905) (ReplayFast.packedGroup 0 0xa0004001800b01120554026800d0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24260 : (runProg 6 (evenMask 217) (s24260,get4 s24260 0) p24260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h63 h64 h72 h76 h78 h80 h84 h100 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1177,(R (R (R Z5376 u20 20) u84 84) u100 100),Z1177,Z1177⟩,⟨Z2032,Z6428,Z2032,Z2032⟩,⟨Z2844,Z7745,Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4302 u20 20) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1347,Z5527,Z1347,Z1347⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6739,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z2998⟩,⟨⟨(R u78 Z504 78),Z4666,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1489 93),(R Z5712 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z6876,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R Z907 u20 20),(R Z5289 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1763,Z5866,Z1763,Z1763⟩,⟨(R Z2653 u20 20),Z7353,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1200,(R (R Z5399 u20 20) u84 84),Z1200,Z1200⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6500,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2870,Z7805,Z2870,Z2870⟩⟩,⟨⟨(R u8 Z251 8),Z4414,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1380,Z5579,Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z6771,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3045⟩,⟨⟨(R Z561 u76 76),(R (R Z5193 u20 20) u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),Z5735,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z7027,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u64 Z3282 64)⟩,⟨⟨(R Z983 u84 84),(R (R Z5315 u20 20) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1828,Z6016,Z1828,Z1828⟩,⟨Z2734,Z7540,Z2734,Z2734⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4224 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1249 u84 84),Z5432,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2159 u44 44),Z6584,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4527,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1408,Z5619,Z1408,Z1408⟩,⟨(R u109 Z2363 109),Z6824,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3080⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5228,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1580 93),(R Z5770 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2556 113),Z7124,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3393⟩,⟨⟨Z1107,(R (R Z5336 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1937,Z6132,Z1937,Z1937⟩,⟨Z2772,Z7635,Z2772,Z2772⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4262 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,Z5494,Z1307,Z1307⟩,⟨(R u108 Z2217 108),Z6684,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z2976⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4595,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1446,(R Z5667 u100 100),Z1446,Z1446⟩,⟨(R (R Z2433 u103 103) u127 127),Z6850,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,(R u64 Z3173 64)⟩,⟨⟨(R u80 Z813 80),Z5259,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5824 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z7251,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3498⟩,⟨⟨Z1142,(R (R Z5358 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1968,Z6248,Z1968,Z1968⟩,⟨(R u63 Z2801 63),Z7699,(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3850,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,(R (R (R Z5380 u20 20) u84 84) u100 100),Z1181,Z1181⟩,⟨(R u8 Z2039 8),Z6444,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u64 Z2848 64),Z7757,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z4314,(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1354,Z5538,Z1354,Z1354⟩,⟨(R u45 Z2298 45),Z6748,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u63 Z3006 63)⟩,⟨⟨(R u12 Z516 12),Z4686,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1495 93),Z5719,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z6893,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R Z930 u84 84),Z5294,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1789,Z5960,Z1789,Z1789⟩,⟨(R Z2675 u100 100),Z7362,(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1205,(R (R Z5404 u20 20) u84 84),Z1205,Z1205⟩,⟨(R u45 Z2084 45),Z6520,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2878,Z7835,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z291 78),Z4450,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1385,(R Z5588 u100 100),Z1385,Z1385⟩,⟨(R u45 Z2331 45),Z6797,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3049⟩,⟨⟨(R u12 Z567 12),(R (R (R Z5198 u20 20) u84 84) u100 100),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),Z5740,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),Z7056,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3317⟩,⟨⟨Z1042,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1042,Z1042⟩,⟨Z1837,Z6052,Z1837,Z1837⟩,⟨Z2749,Z7544,Z2749,Z2749⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5449,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u108 Z2174 108),Z6608,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z2946⟩,⟨⟨(R Z352 u103 103),Z4539,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1412,Z5633,Z1412,Z1412⟩,⟨(R u45 Z2384 45),Z6833,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3087⟩,⟨⟨(R Z745 u16 16),Z5233,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5791 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),Z7159,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3432⟩,⟨⟨Z1120,(R (R Z5341 u20 20) u84 84),Z1120,Z1120⟩,⟨Z1945,Z6152,Z1945,Z1945⟩,⟨Z2776,Z7644,Z2776,Z2776⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4270 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1323,Z5500,Z1323,Z1323⟩,⟨(R u108 Z2222 108),Z6713,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z2984⟩,⟨⟨Z406,(R Z4628 u103 103),Z406,Z406⟩,⟨(R (R Z1463 u76 76) u84 84),Z5675,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6854,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3202⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5266,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5832 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),Z7259,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3506⟩,⟨⟨Z1146,(R (R (R Z5363 u20 20) u84 84) u100 100),Z1146,Z1146⟩,⟨Z1973,Z6272,Z1973,Z1973⟩,⟨Z2817,Z7710,Z2817,Z2817⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3857,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1191,(R (R Z5386 u20 20) u84 84),Z1191,Z1191⟩,⟨(R u8 Z2045 8),Z6460,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2853,Z7772,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z221 65),Z4350,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,(R Z5549 u100 100),Z1358,Z1358⟩,⟨(R u45 Z2303 45),Z6756,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u63 Z3017 63)⟩,⟨⟨Z531,Z4702,Z531,Z531⟩,⟨(R u29 Z1502 29),(R Z5725 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z6971,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z934,Z5300,Z934,Z934⟩,⟨(R (R Z1814 u100 100) u103 103),Z5984,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2679 u84 84) u100 100),Z7383,(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4190 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1217 8),(R (R Z5409 u20 20) u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2128 109),Z6548,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2887 u128 128)⟩,⟨⟨Z300,Z4462,Z300,Z300⟩,⟨Z1392,(R Z5600 u103 103),Z1392,Z1392⟩,⟨(R u45 Z2337 45),Z6809,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3053 64)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5203 u20 20) u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1556 29),Z5745,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z7083,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3325⟩,⟨⟨(R u93 Z1077 93),(R (R Z5323 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨Z2756,Z7586,Z2756,Z2756⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4243,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1261 29),Z5458,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2180,Z6624,Z2180,Z2180⟩,Z2959⟩,⟨⟨(R u8 Z359 8),Z4547,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1417,Z5645,Z1417,Z1417⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6839,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,(R u108 Z3094 108)⟩,⟨⟨Z750,Z5245,Z750,Z750⟩,⟨(R Z1627 u16 16),Z5802,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2587 49),Z7180,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3462⟩,⟨⟨Z1131,(R (R Z5348 u20 20) u84 84),Z1131,Z1131⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,⟨Z2781,Z7652,Z2781,Z2781⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4277 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1330,Z5506,Z1330,Z1330⟩,⟨Z2235,Z6725,Z2235,Z2235⟩,Z2989⟩,⟨⟨(R u65 Z447 65),(R Z4643 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),Z5688,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),Z6860,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5279,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,Z5848,Z1733,Z1733⟩,⟨Z2628,Z7285,Z2628,Z2628⟩,Z3536⟩,⟨⟨Z1154,(R (R Z5367 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1983,Z6360,Z1983,Z1983⟩,⟨(R Z2836 u103 103),Z7733,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1196,(R (R (R Z5393 u20 20) u84 84) u103 103),Z1196,Z1196⟩,⟨(R u8 Z2049 8),Z6480,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2859,Z7784,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z4374,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1368,(R Z5564 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2315 109),Z6767,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3029⟩,⟨⟨Z556,Z4716,Z556,Z556⟩,⟨(R u93 Z1527 93),(R Z5729 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),Z7011,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u64 Z3277 64)⟩,⟨⟨Z962,Z5307,Z962,Z962⟩,⟨Z1821,Z5997,Z1821,Z1821⟩,⟨(R u113 Z2713 113),Z7514,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4211,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1231,(R (R Z5415 u20 20) u84 84),Z1231,Z1231⟩,⟨Z2154,Z6564,Z2154,Z2154⟩,(R Z2891 u128 128)⟩,⟨⟨Z320,(R Z4515 u100 100),Z320,Z320⟩,⟨Z1396,Z5604,Z1396,Z1396⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6819,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3061⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5216,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5753 u100 100) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2552 113),Z7110,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3337⟩,⟨⟨Z1095,(R (R Z5329 u20 20) u84 84),Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z6088,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,Z7618,Z2764,Z2764⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4254 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),(R Z5482 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2208,Z6668,Z2208,Z2208⟩,Z2969⟩,⟨⟨(R u8 Z366 8),(R Z4562 u100 100),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u12 Z1429 12),Z5660,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6844,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z767,(R Z5250 u103 103),Z767,Z767⟩,⟨(R u80 Z1649 80),Z5814,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2591 49),Z7240,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3488⟩,⟨⟨Z1135,(R (R (R Z5353 u20 20) u84 84) u100 100),Z1135,Z1135⟩,⟨Z1963,Z6200,Z1963,Z1963⟩,⟨Z2787,Z7689,Z2787,Z2787⟩,Z3761⟩⟩,⟨⟨⟨Z141,(R (R Z4295 u20 20) u84 84),Z141,Z141⟩,⟨Z1337,Z5517,Z1337,Z1337⟩,⟨(R u108 Z2274 108),Z6734,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z2994⟩,⟨⟨(R u78 Z491 78),Z4654,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1484 93),Z5699,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2494 49),Z6871,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z900,Z5283,Z900,Z900⟩,⟨(R Z1759 u100 100),Z5857,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2649,Z7341,Z2649,Z2649⟩,Z3543⟩,⟨⟨Z1170,(R (R Z5371 u20 20) u84 84),Z1170,Z1170⟩,⟨Z1999,Z6408,Z1999,Z1999⟩,⟨Z2840,Z7739,Z2840,Z2840⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1178,(R (R (R Z5377 u20 20) u84 84) u100 100),Z1178,Z1178⟩,⟨(R u8 Z2034 8),Z6432,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u64 Z2845 64),Z7746,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4304 u20 20) u84 84),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1348,Z5533,Z1348,Z1348⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6740,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z2999⟩,⟨⟨(R Z509 u76 76),Z4679,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5715 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z6881,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z926,(R Z5290 u103 103),Z926,Z926⟩,⟨Z1765,Z5869,Z1765,Z1765⟩,⟨(R Z2654 u20 20),Z7354,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1201,(R (R Z5400 u20 20) u84 84),Z1201,Z1201⟩,⟨(R (R Z2080 u72 72) u103 103),Z6504,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2872,Z7806,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z263 8),Z4422,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1381,Z5581,Z1381,Z1381⟩,⟨(R u109 Z2325 109),Z6773,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3046 u127 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z5194 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5736,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2525 49),Z7029,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z984 u84 84),(R (R Z5316 u20 20) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1830,Z6020,Z1830,Z1830⟩,⟨Z2736,Z7541,Z2736,Z2736⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4226,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5437,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u108 Z2164 108),Z6588,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4532,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1409,Z5620,Z1409,Z1409⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6829,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u108 Z3081 108)⟩,⟨⟨(R u78 Z714 78),Z5230,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1581 93),(R Z5780 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),Z7132,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3394⟩,⟨⟨Z1111,(R (R Z5337 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1940,Z6136,Z1940,Z1940⟩,⟨Z2773,Z7639,Z2773,Z2773⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4264 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1315,Z5495,Z1315,Z1315⟩,⟨(R u108 Z2219 108),Z6692,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z2978⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4599,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1452,(R Z5669 u100 100),Z1452,Z1452⟩,⟨Z2435,Z6851,Z2435,Z2435⟩,Z3176⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z5260 u103 103),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5825 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z7252,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3500⟩,⟨⟨Z1143,(R (R Z5359 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1969,Z6256,Z1969,Z1969⟩,⟨(R u63 Z2804 63),Z7703,(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1184,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1184,Z1184⟩,⟨(R u8 Z2040 8),Z6449,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u64 Z2849 64),Z7761,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z194,Z4318,Z194,Z194⟩,⟨Z1355,Z5539,Z1355,Z1355⟩,⟨(R u45 Z2299 45),Z6752,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3009⟩,⟨⟨(R u12 Z518 12),Z4687,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1497 93),Z5720,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),Z6895,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R Z931 u84 84),Z5296,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1811,Z5964,Z1811,Z1811⟩,⟨(R Z2676 u84 84),Z7364,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1209 8),(R (R Z5405 u20 20) u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2110 109),Z6524,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2879,Z7844,Z2879,Z2879⟩⟩,⟨⟨Z292,Z4454,Z292,Z292⟩,⟨Z1388,Z5593,Z1388,Z1388⟩,⟨(R u45 Z2332 45),Z6798,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3050 u127 127)⟩,⟨⟨(R u12 Z568 12),(R (R Z5199 u20 20) u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5741,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2529 49),Z7057,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3318⟩,⟨⟨(R u29 Z1044 29),(R (R Z5320 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1840 u44 44),Z6056,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2750,Z7552,Z2750,Z2750⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4238,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5455,Z1254,Z1254⟩,⟨(R u108 Z2176 108),Z6612,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z2952⟩,⟨⟨(R u8 Z354 8),Z4540,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1413,Z5638,Z1413,Z1413⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6834,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,(R u108 Z3088 108)⟩,⟨⟨(R Z746 u16 16),Z5236,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5793 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),Z7163,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3433⟩,⟨⟨Z1122,(R (R (R Z5342 u20 20) u84 84) u100 100),Z1122,Z1122⟩,⟨Z1948,Z6156,Z1948,Z1948⟩,⟨Z2777,Z7646,Z2777,Z2777⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4273 u20 20) u84 84) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,Z5501,Z1327,Z1327⟩,⟨(R u108 Z2223 108),Z6719,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z2985⟩,⟨⟨(R u65 Z434 65),(R Z4636 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5682 u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6857,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5273 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5833 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z7266,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3527⟩,⟨⟨Z1147,(R (R Z5364 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1974,Z6276,Z1974,Z1974⟩,⟨Z2820,Z7721,Z2820,Z2820⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,(R (R Z5387 u20 20) u84 84),Z1193,Z1193⟩,⟨(R u8 Z2046 8),Z6464,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u64 Z2854 64),Z7773,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4358,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,(R Z5561 u103 103),Z1359,Z1359⟩,⟨(R u45 Z2306 45),Z6758,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u63 Z3018 63)⟩,⟨⟨Z551,Z4704,Z551,Z551⟩,⟨(R u29 Z1505 29),(R Z5726 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),Z6974,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z936,Z5303,Z936,Z936⟩,⟨(R Z1815 u100 100),Z5988,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2680 u84 84) u100 100),Z7390,(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4192 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1221 8),(R (R Z5410 u20 20) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2133,Z6552,Z2133,Z2133⟩,(R Z2888 u128 128)⟩,⟨⟨(R u8 Z308 8),Z4494,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1393,Z5601,Z1393,Z1393⟩,⟨(R u109 Z2356 109),Z6810,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3054⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z5204 u20 20) u84 84),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5747,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2549 113),Z7087,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3328⟩,⟨⟨(R u93 Z1082 93),(R (R Z5324 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),Z6072,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2757,Z7589,Z2757,Z2757⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4246,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z5459,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,Z6656,Z2182,Z2182⟩,Z2962⟩,⟨⟨(R u8 Z360 8),Z4548,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u12 Z1419 12),Z5650,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2395 45),Z6840,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u108 Z3098 108)⟩,⟨⟨(R u80 Z755 80),Z5247,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1638 80),Z5804,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2588 49),Z7183,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3463⟩,⟨⟨Z1132,(R (R Z5349 u20 20) u84 84),Z1132,Z1132⟩,⟨Z1960,Z6188,Z1960,Z1960⟩,⟨Z2782,Z7654,Z2782,Z2782⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4280 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1332,Z5510,Z1332,Z1332⟩,⟨Z2241,Z6726,Z2241,Z2241⟩,Z2990⟩,⟨⟨(R Z455 u77 77),(R Z4644 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1473 29),Z5689,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2491 49),Z6861,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3209⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5280,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,Z5853,Z1734,Z1734⟩,⟨Z2640,Z7312,Z2640,Z2640⟩,Z3538⟩,⟨⟨Z1155,(R (R Z5368 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1984,Z6372,Z1984,Z1984⟩,⟨(R (R Z2837 u103 103) u127 127),Z7735,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,(R (R (R Z5394 u20 20) u84 84) u103 103),Z1197,Z1197⟩,⟨(R u8 Z2050 8),Z6484,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2863,Z7785,Z2863,Z2863⟩⟩,⟨⟨(R Z244 u77 77),Z4402,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1369,Z5567,Z1369,Z1369⟩,⟨(R u109 Z2316 109),Z6768,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3033⟩,⟨⟨Z557,Z4722,Z557,Z557⟩,⟨(R u93 Z1528 93),(R Z5730 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),Z7012,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u64 Z3278 64)⟩,⟨⟨Z979,Z5308,Z979,Z979⟩,⟨Z1822,Z6000,Z1822,Z1822⟩,⟨(R u113 Z2714 113),Z7520,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4212,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1236,Z5420,Z1236,Z1236⟩,⟨Z2156,Z6569,Z2156,Z2156⟩,(R Z2892 u128 128)⟩,⟨⟨Z340,(R Z4516 u100 100),Z340,Z340⟩,⟨Z1400,Z5605,Z1400,Z1400⟩,⟨(R u109 Z2360 109),Z6820,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5220,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1567 29),(R Z5757 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z7116,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3339⟩,⟨⟨Z1096,(R (R (R Z5330 u20 20) u84 84) u100 100),Z1096,Z1096⟩,⟨Z1924,Z6092,Z1924,Z1924⟩,⟨Z2768,Z7625,Z2768,Z2768⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4256 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R Z5483 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z6676,Z2209,Z2209⟩,Z2970⟩,⟨⟨(R u8 Z369 8),(R Z4576 u100 100),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u12 Z1432 12),Z5661,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2409 109),Z6845,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z776 u77 77),Z5253,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1654 u128 128),(R Z5817 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2602 113),Z7243,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3489⟩,⟨⟨Z1136,(R (R Z5354 u20 20) u84 84),Z1136,Z1136⟩,⟨Z1964,Z6204,Z1964,Z1964⟩,⟨(R u63 Z2795 63),Z7691,(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R Z4296 u20 20) u84 84),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1343,Z5519,Z1343,Z1343⟩,⟨(R u108 Z2280 108),Z6735,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z2995⟩,⟨⟨(R u78 Z492 78),Z4659,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1485 93),Z5700,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2499 49),Z6872,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u63 Z3228 63)⟩,⟨⟨Z901,(R Z5286 u103 103),Z901,Z901⟩,⟨(R Z1760 u100 100),Z5858,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2650 u20 20),Z7344,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3545⟩,⟨⟨Z1172,(R (R (R Z5373 u20 20) u84 84) u100 100),Z1172,Z1172⟩,⟨Z2001,Z6412,Z2001,Z2001⟩,⟨Z2841,Z7742,Z2841,Z2841⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3842,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1179,(R (R (R Z5378 u20 20) u84 84) u100 100),Z1179,Z1179⟩,⟨Z2035,Z6436,Z2035,Z2035⟩,⟨Z2846,Z7754,Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4306 u20 20) u84 84),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1349,(R Z5534 u103 103),Z1349,Z1349⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6742,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R u63 Z3000 63)⟩,⟨⟨Z512,Z4682,Z512,Z512⟩,⟨(R u93 Z1492 93),(R Z5717 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),Z6889,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z927,Z5292,Z927,Z927⟩,⟨Z1770,Z5922,Z1770,Z1770⟩,⟨Z2659,Z7356,Z2659,Z2659⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1203,(R (R Z5401 u20 20) u84 84),Z1203,Z1203⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6512,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2873,Z7809,Z2873,Z2873⟩⟩,⟨⟨(R u78 Z281 78),Z4435,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1383,Z5584,Z1383,Z1383⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6774,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R Z3047 u127 127)⟩,⟨⟨(R Z563 u76 76),(R (R Z5195 u20 20) u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1533 93),Z5738,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z7041,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u64 Z3284 64)⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5317 u20 20) u84 84) u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1831,Z6024,Z1831,Z1831⟩,⟨Z2742,Z7542,Z2742,Z2742⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4227,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1251 u72 72),Z5438,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2165 108),Z6592,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4534,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1410,(R Z5626 u103 103),Z1410,Z1410⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6830,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3082⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5231,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1582 93),(R Z5781 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2558 113),Z7148,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3395⟩,⟨⟨Z1116,(R (R Z5338 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1941,Z6140,Z1941,Z1941⟩,⟨Z2774,Z7641,Z2774,Z2774⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4266 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1321,Z5496,Z1321,Z1321⟩,⟨(R u108 Z2220 108),Z6696,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z2979⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4604,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5670 u100 100),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u64 Z2449 64),Z6852,(R u64 Z2449 64),(R u64 Z2449 64)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5262,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5829 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),Z7255,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3503⟩,⟨⟨Z1144,(R (R Z5360 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1971,Z6260,Z1971,Z1971⟩,⟨(R u63 Z2807 63),Z7706,(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3855,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,(R (R Z5383 u20 20) u84 84),Z1186,Z1186⟩,⟨Z2041,Z6452,Z2041,Z2041⟩,⟨(R u64 Z2851 64),Z7770,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4322,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,Z5540,Z1356,Z1356⟩,⟨(R u45 Z2301 45),Z6754,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u63 Z3011 63)⟩,⟨⟨(R u12 Z519 12),Z4688,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5722,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2512 113),Z6924,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z932 u84 84),Z5298,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5968,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2677 u84 84) u100 100),Z7371,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1211 8),(R (R Z5406 u20 20) u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z2121 109),Z6536,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2882,Z7846,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z293 78),Z4455,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1389,Z5595,Z1389,Z1389⟩,⟨(R u45 Z2334 45),Z6800,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u12 Z573 12),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1553,Z5743,Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z7064,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3319⟩,⟨⟨(R u93 Z1070 93),(R (R Z5321 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1842 u44 44),Z6060,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2754,Z7559,Z2754,Z2754⟩,Z3651⟩⟩,⟨⟨⟨Z88,Z4239,Z88,Z88⟩,⟨(R u29 Z1255 29),(R Z5456 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2177 108),Z6616,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z2953⟩,⟨⟨(R u8 Z356 8),Z4543,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1414,Z5639,Z1414,Z1414⟩,⟨(R u45 Z2386 45),Z6836,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u108 Z3092 108)⟩,⟨⟨(R Z747 u16 16),Z5241,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R Z5794 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2578 49),Z7165,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3434⟩,⟨⟨Z1124,(R (R Z5345 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1951,Z6160,Z1951,Z1951⟩,⟨Z2778,Z7647,Z2778,Z2778⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4274 u20 20) u84 84) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1328,Z5503,Z1328,Z1328⟩,⟨(R u108 Z2224 108),Z6720,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z2987⟩,⟨⟨(R u65 Z440 65),(R Z4639 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5683 u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u80 Z2476 80),Z6858,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5275 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R Z5835 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2617 113),Z7267,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3528⟩,⟨⟨Z1148,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1148,Z1148⟩,⟨Z1975,Z6280,Z1975,Z1975⟩,⟨(R (R Z2834 u103 103) u127 127),Z7725,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1194,(R (R Z5388 u20 20) u84 84),Z1194,Z1194⟩,⟨Z2047,Z6472,Z2047,Z2047⟩,⟨(R u64 Z2857 64),Z7774,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u65 Z227 65),Z4362,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R Z5562 u103 103),Z1360,Z1360⟩,⟨(R (R u45 Z2312 45) u61 61),Z6759,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3023⟩,⟨⟨Z554,Z4710,Z554,Z554⟩,⟨(R u29 Z1507 29),(R Z5727 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),Z6984,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u64 Z3275 64)⟩,⟨⟨(R Z959 u20 20),Z5304,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1817 u103 103),Z5992,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),Z7493,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4195,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1223 u20 20),(R (R Z5412 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2136,Z6556,Z2136,Z2136⟩,Z2889⟩,⟨⟨(R u8 Z309 8),Z4502,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1394,Z5602,Z1394,Z1394⟩,⟨(R u109 Z2357 109),Z6813,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3056⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z5205 u20 20) u84 84),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1564 29),Z5748,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z7095,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3333⟩,⟨⟨(R u93 Z1083 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z6080,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2762,Z7597,Z2762,Z2762⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4247,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),Z5461,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z6660,Z2187,Z2187⟩,Z2965⟩,⟨⟨(R u8 Z363 8),(R Z4556 u100 100),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u12 Z1423 12),(R Z5653 u100 100),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6842,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u80 Z758 80),(R Z5248 u100 100),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1640 80),Z5808,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2589 49),Z7207,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3464⟩,⟨⟨Z1133,(R (R Z5350 u20 20) u84 84),Z1133,Z1133⟩,⟨Z1961,Z6192,Z1961,Z1961⟩,⟨Z2783,Z7680,Z2783,Z2783⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4288 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1335,Z5512,Z1335,Z1335⟩,⟨(R u108 Z2269 108),Z6731,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z2991⟩,⟨⟨Z459,Z4650,Z459,Z459⟩,⟨(R u29 Z1477 29),Z5693,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),Z6869,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5281,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5854,Z1735,Z1735⟩,⟨Z2642,Z7330,Z2642,Z2642⟩,Z3540⟩,⟨⟨Z1167,(R (R Z5369 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1987,Z6392,Z1987,Z1987⟩,⟨(R (R Z2838 u103 103) u127 127),Z7736,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1198,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1198,Z1198⟩,⟨Z2070,Z6488,Z2070,Z2070⟩,⟨Z2867,Z7789,Z2867,Z2867⟩⟩,⟨⟨Z247,Z4406,Z247,Z247⟩,⟨Z1370,Z5568,Z1370,Z1370⟩,⟨(R u109 Z2320 109),Z6769,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3034⟩,⟨⟨(R Z559 u76 76),Z4723,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5732,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2522,Z7022,Z2522,Z2522⟩,(R u64 Z3280 64)⟩,⟨⟨Z980,Z5310,Z980,Z980⟩,⟨Z1824,Z6008,Z1824,Z1824⟩,⟨(R u113 Z2720 113),Z7523,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4215 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1242,Z5426,Z1242,Z1242⟩,⟨(R Z2157 u44 44),Z6572,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u49 Z2895 49)⟩,⟨⟨Z343,Z4519,Z343,Z343⟩,⟨Z1406,Z5606,Z1406,Z1406⟩,⟨(R u109 Z2361 109),Z6821,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3067⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5224,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5766 u100 100) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2554 113),Z7120,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3363⟩,⟨⟨Z1098,(R (R Z5331 u20 20) u84 84),Z1098,Z1098⟩,⟨Z1930,Z6096,Z1930,Z1930⟩,⟨Z2769,Z7633,Z2769,Z2769⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4258 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1299 93),Z5489,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2211 u44 44),Z6680,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z2972⟩,⟨⟨(R u8 Z372 8),(R Z4579 u100 100),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1440,(R Z5665 u100 100),Z1440,Z1440⟩,⟨(R u109 Z2412 109),Z6846,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3158⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5254,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5821 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),Z7248,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3495⟩,⟨⟨Z1137,(R (R (R Z5355 u20 20) u84 84) u103 103),Z1137,Z1137⟩,⟨Z1966,Z6216,Z1966,Z1966⟩,⟨(R u63 Z2796 63),Z7695,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z4297 u20 20) u84 84),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1344,(R Z5522 u100 100),Z1344,Z1344⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6736,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z2996⟩,⟨⟨(R u78 Z502 78),Z4662,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1486 93),Z5702,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2502 49),Z6874,(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R u63 Z3229 63)⟩,⟨⟨(R Z905 u20 20),(R Z5287 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1761 u100 100),Z5863,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2651 u20 20),Z7345,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3547⟩,⟨⟨Z1173,(R (R (R (R Z5374 u20 20) u84 84) u100 100) u103 103),Z1173,Z1173⟩,⟨Z2002,Z6416,Z2002,Z2002⟩,⟨(R u64 Z2842 64),Z7743,(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,(R (R (R Z5379 u20 20) u84 84) u100 100),Z1180,Z1180⟩,⟨(R u8 Z2037 8),Z6440,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2847,Z7756,Z2847,Z2847⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4308 u20 20) u84 84),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1353,Z5537,Z1353,Z1353⟩,⟨(R u45 Z2297 45),Z6743,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u63 Z3005 63)⟩,⟨⟨(R u12 Z515 12),Z4683,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1493 93),Z5718,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),Z6890,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z929,Z5293,Z929,Z929⟩,⟨Z1788,Z5956,Z1788,Z1788⟩,⟨Z2665,Z7357,Z2665,Z2665⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u8 Z1204 8),(R (R Z5403 u20 20) u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6516,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2876,Z7810,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z290 78),Z4442,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1384,Z5587,Z1384,Z1384⟩,⟨(R u45 Z2330 45),Z6776,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3048 u127 127)⟩,⟨⟨Z564,(R (R Z5197 u20 20) u84 84),Z564,Z564⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5739,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2527 49),Z7055,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u64 Z3290 64)⟩,⟨⟨(R Z986 u84 84),(R (R Z5318 u20 20) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1834,Z6036,Z1834,Z1834⟩,⟨Z2748,Z7543,Z2748,Z2748⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4234,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5448,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2171,Z6596,Z2171,Z2171⟩,Z2942⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4536,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1411,(R Z5627 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2383 45),Z6831,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u108 Z3086 108)⟩,⟨⟨Z724,Z5232,Z724,Z724⟩,⟨(R u93 Z1590 93),(R Z5790 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z7158,Z2575,Z2575⟩,Z3397⟩,⟨⟨Z1119,(R (R Z5340 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1943,Z6148,Z1943,Z1943⟩,⟨Z2775,Z7643,Z2775,Z2775⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4268 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,Z5499,Z1322,Z1322⟩,⟨(R u108 Z2221 108),Z6704,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z2983⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4611,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1462 u76 76),Z5674,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6853,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3201⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5264,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5830 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),Z7257,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3505⟩,⟨⟨Z1145,(R (R Z5361 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1972,Z6264,Z1972,Z1972⟩,⟨Z2810,Z7709,Z2810,Z2810⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3856,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1190,(R (R Z5385 u20 20) u84 84),Z1190,Z1190⟩,⟨(R u8 Z2043 8),Z6456,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2852,Z7771,Z2852,Z2852⟩⟩,⟨⟨Z218,(R Z4332 u100 100),Z218,Z218⟩,⟨Z1357,(R (R Z5543 u100 100) u103 103),Z1357,Z1357⟩,⟨(R u45 Z2302 45),Z6755,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u63 Z3012 63)⟩,⟨⟨(R u12 Z522 12),Z4698,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1501 29),Z5723,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),Z6951,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R Z933 u84 84),Z5299,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5980,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2678 u84 84) u100 100),Z7372,(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3889,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1215 8),(R (R Z5408 u20 20) u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2122 109),Z6540,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2885⟩,⟨⟨(R Z296 u72 72),Z4458,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1391,Z5599,Z1391,Z1391⟩,⟨(R u45 Z2335 45),Z6801,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3052⟩,⟨⟨(R u12 Z579 12),(R (R Z5201 u20 20) u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1554 29),Z5744,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),Z7066,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3320⟩,⟨⟨(R u93 Z1076 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1844 u44 44),Z6064,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2755,Z7567,Z2755,Z2755⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4242,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1260 29),Z5457,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u108 Z2178 108),Z6620,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z2958⟩,⟨⟨(R u8 Z357 8),Z4544,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u12 Z1416 12),Z5644,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2393 45),Z6837,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3093⟩,⟨⟨(R Z748 u16 16),Z5243,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1624 64),Z5800,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2579 49),Z7179,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3460⟩,⟨⟨Z1125,(R (R Z5347 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1956,Z6180,Z1956,Z1956⟩,⟨Z2780,Z7649,Z2780,Z2780⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4276 u20 20) u84 84) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1329,Z5504,Z1329,Z1329⟩,⟨(R u108 Z2225 108),Z6723,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z2988⟩,⟨⟨(R u65 Z446 65),(R Z4640 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),(R Z5684 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6859,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5277 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,Z5838,Z1730,Z1730⟩,⟨Z2626,Z7278,Z2626,Z2626⟩,Z3531⟩,⟨⟨Z1149,(R (R Z5366 u20 20) u84 84),Z1149,Z1149⟩,⟨Z1976,Z6288,Z1976,Z1976⟩,⟨(R Z2835 u127 127),Z7728,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1195,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1195,Z1195⟩,⟨(R u8 Z2048 8),Z6476,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u64 Z2858 64),Z7782,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4370,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1362,(R Z5563 u103 103),Z1362,Z1362⟩,⟨(R u109 Z2314 109),Z6766,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3028⟩,⟨⟨Z555,Z4711,Z555,Z555⟩,⟨(R u29 Z1509 29),(R Z5728 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),Z6993,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z960 u20 20),Z5305,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1819,Z5996,Z1819,Z1819⟩,⟨(R u113 Z2708 113),Z7504,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4202,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1229,(R (R Z5413 u20 20) u84 84),Z1229,Z1229⟩,⟨Z2145,Z6560,Z2145,Z2145⟩,(R Z2890 u128 128)⟩,⟨⟨(R u8 Z310 8),Z4506,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1395,Z5603,Z1395,Z1395⟩,⟨(R u109 Z2358 109),Z6818,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3057 64)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z5206 u20 20) u84 84),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1565 29),Z5750,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),Z7107,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3335⟩,⟨⟨Z1091,(R (R Z5328 u20 20) u84 84),Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z6084,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z7607,Z2763,Z2763⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4248,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),Z5462,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6664,Z2189,Z2189⟩,Z2968⟩,⟨⟨(R u8 Z365 8),(R (R Z4560 u100 100) u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u12 Z1425 12),Z5657,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2397 45),Z6843,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 Z759 80),Z5249,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1644 80),Z5809,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2590 49),Z7239,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3465⟩,⟨⟨Z1134,(R (R Z5352 u20 20) u84 84),Z1134,Z1134⟩,⟨Z1962,Z6196,Z1962,Z1962⟩,⟨Z2785,Z7688,Z2785,Z2785⟩,Z3760⟩⟩,⟨⟨⟨Z139,(R (R Z4294 u20 20) u84 84),Z139,Z139⟩,⟨Z1336,Z5516,Z1336,Z1336⟩,⟨(R u108 Z2271 108),Z6732,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2993⟩,⟨⟨(R u12 Z475 12),Z4651,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5698,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2493 49),Z6870,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u64 (R u63 Z3218 63) 64)⟩,⟨⟨Z883,Z5282,Z883,Z883⟩,⟨Z1736,Z5855,Z1736,Z1736⟩,⟨Z2645,Z7332,Z2645,Z2645⟩,Z3542⟩,⟨⟨Z1169,(R (R Z5370 u20 20) u84 84),Z1169,Z1169⟩,⟨Z1996,Z6404,Z1996,Z1996⟩,⟨(R (R Z2839 u103 103) u127 127),Z7738,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1199,(R (R Z5398 u20 20) u84 84),Z1199,Z1199⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6496,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2869,Z7803,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z250 8),Z4410,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1375,Z5578,Z1375,Z1375⟩,⟨(R u109 Z2322 109),Z6770,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3035⟩,⟨⟨(R Z560 u76 76),Z4724,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1530 93),Z5734,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),Z7023,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u64 Z3281 64)⟩,⟨⟨Z981,(R (R Z5313 u20 20) u84 84),Z981,Z981⟩,⟨Z1825,Z6012,Z1825,Z1825⟩,⟨Z2731,Z7531,Z2731,Z2731⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4219,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5427,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2158 u44 44),Z6580,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z347 u72 72),(R Z4523 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1407,(R Z5612 u100 100),Z1407,Z1407⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6823,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5225 u100 100),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5769 u100 100),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2555 113),Z7123,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3392⟩,⟨⟨Z1101,(R (R Z5335 u20 20) u84 84),Z1101,Z1101⟩,⟨Z1936,Z6120,Z1936,Z1936⟩,⟨Z2771,Z7634,Z2771,Z2771⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4260 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,Z5492,Z1304,Z1304⟩,⟨(R Z2212 u44 44),Z6681,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2973⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4584 u100 100),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1443,(R Z5666 u100 100),Z1443,Z1443⟩,⟨(R u109 Z2421 109),Z6848,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5256,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5823 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z7249,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3496⟩,⟨⟨Z1140,(R (R Z5356 u20 20) u84 84),Z1140,Z1140⟩,⟨Z1967,Z6224,Z1967,Z1967⟩,⟨Z2797,Z7697,Z2797,Z2797⟩,Z3765⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z4300 u20 20) u84 84),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1345,Z5525,Z1345,Z1345⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6737,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z2997⟩,⟨⟨(R u78 Z503 78),Z4663,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1488 93),Z5703,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),Z6875,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z906 u20 20),(R Z5288 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1762 u100 100),Z5864,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2652 u20 20),Z7348,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3563⟩,⟨⟨Z1175,(R (R (R Z5375 u20 20) u84 84) u100 100),Z1175,Z1175⟩,⟨Z2030,Z6420,Z2030,Z2030⟩,⟨Z2843,Z7744,Z2843,Z2843⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24260 ok24260)
