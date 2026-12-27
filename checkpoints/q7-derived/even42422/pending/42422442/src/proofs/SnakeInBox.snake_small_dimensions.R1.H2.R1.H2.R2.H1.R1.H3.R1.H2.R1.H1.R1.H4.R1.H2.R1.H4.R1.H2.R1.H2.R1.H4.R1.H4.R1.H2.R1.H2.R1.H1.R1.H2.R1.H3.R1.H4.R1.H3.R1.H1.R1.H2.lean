import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s31261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 9002902921859335503928) (lf 57349)) (node (lf 105014031999119) (lf 6715398552731947221016) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 123157516763190) (lf 1400987) (lf 1400987)) (node (lf 5973401625) (lf 7969669057857863204878) (lf 5973401625) (lf 5973401625))) (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 7822230220953321111580) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217785703672605851654) (lf 936833944576983060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764496) (lf 134150351650836) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3288440841) (lf 3383707) (lf 3288440841) (lf 3288440841)) (node (lf 61026049777679) (lf 7822338308443889827870) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 8707502788712033533960) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 135251071254566) (lf 1908841) (lf 1908841))) (node (node (lf 118209782210711) (lf 123158390014004) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 900814488709169196) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 9002650696090946486284) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 7969876235535350530084) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1597587) (lf 3490079) (lf 8707755023276515573828) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 900825488791502872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 123159665180758) (lf 1564735) (lf 1564735)) (node (lf 1008925627905638600) (lf 747675606690611214) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 80396297311661228071944203) (lf 3440975) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 128104447385737) (lf 1008916278163341340) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 747687708499165220) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 8560172037099036901396) (lf 1990887) (lf 1990887))) (node (node (lf 14161207443) (lf 819740898585133084) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176664227982) (lf 1008901985317273640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 118756383326216) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458493610) (lf 129754720993336) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 48932092846089) (lf 15033958563) (lf 48932092846089) (lf 48932092846089)) (node (lf 7010591510958326464662) (lf 7379517380278345973806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 130851279847436) (lf 134704738771093) (lf 134704738771093)) (node (lf 974953) (lf 8560118003799113007142) (lf 974953) (lf 974953)))) (node (node (node (lf 13221568645) (lf 3506473) (lf 8707836089169320017990) (lf 13221568645)) (node (lf 30239724199943) (lf 6346391615862070296604) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115624304824) (lf 747682759421771784) (lf 106115624304824) (lf 106115624304824)) (node (lf 1827027) (lf 8560117990604973473806) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049477) (lf 3440987) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 7895963155152276619294) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 130852286480432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564549) (lf 114359276273686) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190661) (lf 900806791725080606) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 963875884648546344) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61029271330887) (lf 1044909887320358920) (lf 61029271330887) (lf 61029271330887)) (node (lf 1958123) (lf 135253218738246) (lf 1958123) (lf 1958123))) (node (node (lf 972861642219094152) (lf 117653516173379) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719541) (lf 1008922876441165870) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232641372183) (lf 882782497342357516) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872483031964266987576) (lf 1044942872669356080) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 4764917767) (lf 3522869) (lf 9003074076237361938520) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 7379472334386467536924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 698139315632504846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304989) (lf 8707836058382994440206) (lf 15101304989) (lf 15101304989))) (node (node (lf 43433863536651) (lf 3342703) (lf 43433863536651) (lf 43433863536651)) (node (lf 130304812884133) (lf 1008905283181117470) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 630578717843881992) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 11006246948) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832446984211) (lf 819749701120606252) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702591025317) (lf 1008901985585709100) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 8560226073697495678984) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 747687701318516772) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164980977407000588) (lf 864778000074522648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516157) (lf 1008918478797242420) (lf 516157) (lf 516157)) (node (lf 118211661586583) (lf 9002893890470824935436) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 1062968266563715120) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 9076734934150581715000) (lf 1138821)) (node (lf 999903581552459926) (lf 783709903281045528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 954873085050912840) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 91268994875406) (lf 5973286937) (lf 5973286937))) (node (node (lf 92919001325701) (lf 3293511) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128457) (lf 819740899323330588) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035945575462789314) (lf 11007123492) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123709958062288) (lf 9002749779680795328532) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1225005487863463944) (lf 105563317362712) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 91277957943850287122169870) (lf 963857187447881758) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 6051198663690790535176) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257833) (lf 13959299120) (lf 15638257833) (lf 15638257833))) (node (node (lf 7896026202252887867526) (lf 109964048269379) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104703966975552176150) (lf 918828887218683948) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974708232082422267924) (lf 675616913140924428) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986667575) (lf 8781623046772594769956) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 8707800059272789360708) (lf 1409359877)) (node (lf 125905692598437) (lf 963875883574804504) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 123158724722760) (lf 12953575607) (lf 12953575607)) (node (lf 1008925627771322520) (lf 828740400520232974) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 1044928033423917192) (lf 1008918477186629660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852101) (lf 891802896575283236) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925315) (lf 8560226080294565445652) (lf 1925315) (lf 1925315))) (node (node (lf 46731190542357) (lf 900805692213452828) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703017) (lf 7822230227550390878248) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629901) (lf 135249057988616) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429720636300764741676) (lf 108864805060676) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330573028832560971784) (lf 918844288233209928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651826838) (lf 918839888777412654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 7231862344203410636812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986815033) (lf 8707836071577133973542) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 8560262142076933308496) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 7822131141761518780444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 891797947497889800) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 7969876223440722624526) (lf 1728667) (lf 1728667))) (node (node (lf 774704907278172292) (lf 3514795) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926672416805) (lf 7527046288075924013086) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 972885282054144068) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 130851950936086) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525670533) (lf 954849988058832926) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987412517) (lf 1008916278968647720) (lf 64324987412517) (lf 64324987412517)) (node (lf 100948774286038799349235726) (lf 1107960283043069960) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958063) (lf 127557845188696) (lf 1958063) (lf 1958063))) (node (node (lf 972878684850651272) (lf 123159664312387) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719513) (lf 1008906384169156660) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038939215151126) (lf 1044912086343614476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577847487) (lf 1107993268392067120) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 7895981168451274506268) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 747682759824424974) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826911) (lf 9003056021156922195982) (lf 1826911) (lf 1826911))) (node (node (lf 783713206178758790) (lf 3408249) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062952877763674276) (lf 1008906382692761630) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906121) (lf 7969624018563054534664) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 118758262374436) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834835) (lf 105564794544174) (lf 100615582834835) (lf 100615582834835)) (node (lf 6936804533563976614036) (lf 1008905284120641580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933395) (lf 8707908112678497615880) (lf 5704933395) (lf 5704933395)) (node (lf 16309182643) (lf 8707610890496253411364) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572181645) (lf 7895918115857467949080) (lf 121506572181645) (lf 121506572181645)) (node (lf 516139) (lf 1008922876843819060) (lf 516139) (lf 516139)) (node (lf 9076798002144061571270) (lf 8707836057283482812428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 1099005860212703280) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 9002983986652628320312) (lf 1138823)) (node (lf 319523) (lf 864790094702608408) (lf 319523) (lf 319523)) (node (lf 499741) (lf 954875284074168396) (lf 499741) (lf 499741)) (node (lf 119311441764505) (lf 108861181181966) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 756688309476966532) (lf 3457353) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168335525) (lf 105563585888284) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575395639430) (lf 13154607172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 876647) (lf 7231952420594004721684) (lf 876647) (lf 876647))) (node (node (lf 1225023082331209736) (lf 954846689523949592) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 131403384971407) (lf 864785697729773608) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 8707538817509052563464) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 15972810800) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13745439023113) (lf 12885540931) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 963864884029276204) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530389) (lf 9395634188) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781975) (lf 882796790993518630) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 8781623064364780814404) (lf 2483134469)) (node (lf 125906229502117) (lf 7896107267041817853976) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 123158993158220) (lf 12819292335) (lf 12819292335)) (node (lf 778323) (lf 972855590743572494) (lf 778323) (lf 778323))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 3154485291) (lf 1008923974744850460) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 91269867372582) (lf 48933166948361) (lf 48933166948361)) (node (lf 8929278100447367282850) (lf 9002983966861419020308) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321931657363) (lf 954848888547205148) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691405331) (lf 7527091329569755938856) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132620) (lf 747672308155727880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 129755526299716) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715094462601) (lf 954873077803057219) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655861) (lf 123158188638254) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 9002749775282748817420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958521) (lf 891813885987192880) (lf 958521) (lf 958521)))) (node (node (node (lf 1006706695) (lf 3522863) (lf 8707908152260916215888) (lf 1006706695)) (node (lf 100616656707719) (lf 864783497901178908) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 1071941932593037320) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 7674737325460087685134) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046286980775231620) (lf 3211625) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307651620) (lf 7379481342685233922078) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906183) (lf 1071965573368102982) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 1071939182068629526) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957885309074) (lf 810740302842593320) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337380) (lf 963862685006020648) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 7969876220142187741192) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 129757942218856) (lf 16040927441) (lf 16040927441))) (node (node (lf 221203) (lf 6715317487938654404632) (lf 221203) (lf 221203)) (node (lf 101716973658265) (lf 123158188687412) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441748167) (lf 1107962482066325516) (lf 119311441748167) (lf 119311441748167)) (node (lf 15973728446) (lf 1062958370958917680) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 13355835527) (lf 3440955) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128487) (lf 7527055294175667142684) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172896167502018) (lf 936833944174329870) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321431) (lf 9932505108) (lf 15101321431) (lf 15101321431))) (node (node (lf 95668115988614) (lf 3219847) (lf 95668115988614) (lf 95668115988614)) (node (lf 1062952877763625100) (lf 954868684722700318) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262138234951729288) (lf 6124958618387998687240) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 135250937036836) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171548823) (lf 123156979802158) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 1008906383632285740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 6124958620587021942796) (lf 16309215443) (lf 16309215443)) (node (lf 958517) (lf 972867685371478052) (lf 958517) (lf 958517))) (node (node (lf 990895282651873420) (lf 1008898685708599320) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548467) (lf 105565330718774) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061472918) (lf 9003074034455920082956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3358987) (lf 8560172056890246201400) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 9076897063737167347768) (lf 1204363)) (node (lf 1466531) (lf 1008905282778464280) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 117660629778510) (lf 12685058221) (lf 12685058221)) (node (lf 123709622493385) (lf 129751902421006) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 900812294652502150) (lf 3457357) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128105521160359) (lf 7527172387765978988572) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 15838961772) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 8560117993903508357140) (lf 1990885) (lf 1990885))) (node (node (lf 10134659219) (lf 711654507528044572) (lf 10134659219) (lf 10134659219)) (node (lf 855780147877691534) (lf 864786797241417768) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 112713566560397) (lf 101164197019656) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 108863999754296) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945346057) (lf 116561320345684) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669479) (lf 864790096179003438) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007239381) (lf 114358605185036) (lf 134705007239381) (lf 134705007239381)) (node (lf 974965) (lf 1044926379994775590) (lf 974965) (lf 974965)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 8560226107782356140102) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 963853888912998424) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564847) (lf 698139315229851656) (lf 1564847) (lf 1564847)) (node (lf 1827037) (lf 1107963581577953294) (lf 1827037) (lf 1827037))) (node (node (lf 42334217805837) (lf 3490135) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452171) (lf 7379454321087469649950) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 108862053597232) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 10066722838) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525670547) (lf 774708756708950046) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308936883) (lf 900825489865244712) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806791) (lf 882780298319101960) (lf 61028331806791) (lf 61028331806791)) (node (lf 61030076637231) (lf 118760544075846) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 119307280490633) (lf 112155421147203) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339638497305) (lf 7896125293534955274286) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426915254343) (lf 7305658327697637818380) (lf 65426915254343) (lf 65426915254343)) (node (lf 860249) (lf 1098979471933243440) (lf 860249) (lf 860249)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 8707908156658962727000) (lf 1543626759)) (node (lf 6715398561535624495238) (lf 6420241642551826022428) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 85221546786828) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 7969930266636251168782) (lf 6241755165) (lf 6241755165))) (node (node (lf 5301723147) (lf 3309933) (lf 5301723147) (lf 5301723147)) (node (lf 90673421238059478307602444) (lf 864790095105261598) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 1071971070926241872) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 8707836062781040951318) (lf 15369543845) (lf 15369543845))) (node (node (lf 1237015) (lf 123156577935400) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 864786797509853228) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 7969885227341442498568) (lf 5436448841) (lf 5436448841)) (node (lf 15973843152) (lf 134156257230956) (lf 15973843152) (lf 15973843152))) (node (node (lf 1269907) (lf 702645109988229144) (lf 1269907) (lf 1269907)) (node (lf 864792845495992472) (lf 7896107282434980642868) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415303) (lf 7305793435686459179020) (lf 135804250415303) (lf 135804250415303)) (node (lf 3219847) (lf 972891874627551280) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 6715425576528734748700) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172895966150788) (lf 10403086356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967038111) (lf 114359142055956) (lf 14967038111) (lf 14967038111))) (node (node (lf 5435940877) (lf 3441021) (lf 5435940877) (lf 5435940877)) (node (lf 26941189316623) (lf 900806792127774750) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 7305550239107557474312) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 114360350015526) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488019) (lf 954862082686738484) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 954868685662224428) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 7969633027961332547596) (lf 64327135158341) (lf 64327135158341)) (node (lf 134705544077493) (lf 7305739405685070168100) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960965571011592206) (lf 774702704026288152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564843) (lf 1008916279908171830) (lf 1564843) (lf 1564843)) (node (lf 5973401685) (lf 6124994650483552600078) (lf 5973401685) (lf 5973401685)) (node (lf 3440913) (lf 7969885253729721565240) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 7969930289725995352120) (lf 286725)) (node (lf 122606218043535) (lf 864786796167675928) (lf 122606218043535) (lf 122606218043535)) (node (lf 855787295240175770) (lf 1008923976489680950) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973385289) (lf 8781325797102559870990) (lf 5973385289) (lf 5973385289))) (node (node (lf 92919001325703) (lf 3162439) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112224777) (lf 1008905283046899740) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 10403102742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764496) (lf 135249863294996) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5435924489) (lf 702645109250031640) (lf 5435924489) (lf 5435924489)) (node (lf 91276186993368266130636814) (lf 7896125284738862252062) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772246155) (lf 8781289765007005958152) (lf 15772246155) (lf 15772246155)) (node (lf 7047028777) (lf 12348489776) (lf 7047028777) (lf 7047028777))) (node (node (lf 6715326495144419672198) (lf 954863182198366262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 7822320301741961707564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 81373255860236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 7969885242734605287460) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 9002902928456405270596) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 918839887301017624) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 918844280381472840) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627905638552) (lf 7305658328797149446158) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 9597722763) (lf 3457359) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160329) (lf 918820091125661724) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745223) (lf 90170355744804) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 7674737328758622568468) (lf 1892547) (lf 1892547))) (node (node (lf 7748434236364146507923) (lf 105564056289308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 6715425583125804515368) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323533) (lf 127552476479496) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 130854232637496) (lf 1941613) (lf 1941613))) (node (node (lf 10330573011789929414664) (lf 15033958467) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 7896026214343152943150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 134149814779916) (lf 134705007206597) (lf 134705007206597)) (node (lf 974937) (lf 7969876236634862157862) (lf 974937) (lf 974937)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 9002983994349209714758) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 7379409283991684235292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953567420) (lf 85221278351368) (lf 12953567420) (lf 12953567420)) (node (lf 1827019) (lf 9002839848374808018958) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093893) (lf 3473755) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131685) (lf 1008898686111252510) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 1098979471933243419) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 118757322850326) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235077) (lf 918821190502998046) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 123158188589096) (lf 1482805) (lf 1482805)) (node (lf 52232104501263) (lf 1062924286098276360) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040943791) (lf 127557308317776) (lf 16040943791) (lf 16040943791))) (node (node (lf 972878684850667668) (lf 15033024579) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974313) (lf 1008923975952810030) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426780905495) (lf 891789696731316236) (lf 65426780905495) (lf 65426780905495)) (node (lf 958573) (lf 1062957271447273520) (lf 958573) (lf 958573)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 9076897081329353392216) (lf 4765048839)) (node (lf 1384489) (lf 7527046286976412385308) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 698140415144149006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 8781623034677966864398) (lf 14832804045) (lf 14832804045))) (node (node (lf 43433863667727) (lf 3482023) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739076749) (lf 864791194616905758) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668971721) (lf 6789032397843495747592) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927751) (lf 101166076067876) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832447049751) (lf 105564660326444) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 864790096044785708) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 8707800026287440527368) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662547) (lf 6789149506826970382372) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164998020038606868) (lf 7379409281792660979736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499763) (lf 954862082686828596) (lf 499763) (lf 499763)) (node (lf 135804116164759) (lf 7969885229540465754124) (lf 135804116164759) (lf 135804116164759)) (node (lf 3514795) (lf 1071975465952673840) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 8560262128882793775160) (lf 1204357)) (node (lf 999903581552459918) (lf 7822203197156533583896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499765) (lf 963880284305670216) (lf 499765) (lf 499765)) (node (lf 12691760790363645214744) (lf 9529851918) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 110511187370117) (lf 3342663) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 1008906382558543900) (lf 57728185999369) (lf 57728185999369)) (node (lf 963880284776317062) (lf 393243) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123709823844560) (lf 9002758786880050085908) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1225023080049508360) (lf 900803493190197272) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 91277957943850287122137102) (lf 123155906150430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928820162629) (lf 6124985639985762959368) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 14496235568) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026205551489900678) (lf 112163072270412) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407757334) (lf 7822338316140471222316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400518164) (lf 7231799293808627335180) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 65428660084791) (lf 9002983975657512042532) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 9002947964452679057476) (lf 2483101701)) (node (lf 99517145063557) (lf 123158188458008) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 1008922878185996360) (lf 12953575599) (lf 12953575599)) (node (lf 778333) (lf 882783596853985294) (lf 778333) (lf 778333))) (node (node (lf 13624270987) (lf 3424597) (lf 13624270987) (lf 13624270987)) (node (lf 1044936279962468488) (lf 963856087936253980) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874309) (lf 972867689868099620) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 8707800032884510294036) (lf 1925283) (lf 1925283))) (node (node (lf 46732801155093) (lf 900827138327379996) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369121227842879528) (lf 1008905283852206120) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8707854109071898132676) (lf 738665108900970504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 114362363281476) (lf 15906726093) (lf 15906726093))) (node (node (lf 84122774184073) (lf 109962102161480) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 105564793847854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 7305649320498383061004) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986683961) (lf 8781623047872106397734) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13221666949) (lf 3408175) (lf 8707836094666878156880) (lf 13221666949)) (node (lf 100617059377319) (lf 7895918118056491204636) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 936833943771676680) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 8560172033800502018062) (lf 1663131) (lf 1663131))) (node (node (lf 918820095354028164) (lf 3195235) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 59926672416781) (lf 7822194193255813709854) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013063) (lf 1044942876092203076) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241477) (lf 135249997512726) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136348821) (lf 963857187447791646) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 7822338313941447966760) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364581849158054887438) (lf 7674674271766769500168) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040943791) (lf 129756868477016) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269787) (lf 6346382606463792283672) (lf 1269787) (lf 1269787)) (node (lf 101717107875993) (lf 918839889180065844) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511405016791359471638) (lf 1062926485121531916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16510730462) (lf 936857579513495600) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 1008900885000323100) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 85221681004558) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376054863) (lf 82473304375316) (lf 6376054863) (lf 6376054863))) (node (node (lf 86871016292486) (lf 3424633) (lf 86871016292486) (lf 86871016292486)) (node (lf 1062944631225090188) (lf 900825489194156062) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443769540) (lf 8559919828922833928200) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 127554355527716) (lf 6912794663) (lf 6912794663))) (node (node (lf 118207768879251) (lf 105564793757742) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 864791195556429868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 9003074032256896827400) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 9002758795676143108132) (lf 2007157) (lf 2007157))) (node (node (lf 846763051944411276) (lf 1008893188150378520) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 417835) (lf 1008923976355463220) (lf 417835) (lf 417835)) (node (lf 8191327264458147414166) (lf 8781623033578455236620) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211529) (lf 7305793459875714990136) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 9076770962947600744504) (lf 1204359)) (node (lf 1351843) (lf 7379508360984463310872) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 963882483328925772) (lf 12953559221) (lf 12953559221)) (node (lf 123709622509769) (lf 114358739402766) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 900803497552822404) (lf 3490121) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 92919941079177) (lf 954868684588482588) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 13288824902) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 7305739396888977145876) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1204243) (lf 963853888912908312) (lf 1204243) (lf 1204243)) (node (lf 105015105872015) (lf 7527046293573482151976) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 90169080578056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 16375513136) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759301653) (lf 13087801422) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015777091735) (lf 123156845674540) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319301) (lf 101164465455116) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 891803990382477350) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 9002983993249698086980) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 1008916277894905880) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 123159664312398) (lf 12819292319) (lf 12819292319)) (node (lf 778315) (lf 1044913185855242254) (lf 778315) (lf 778315))) (node (node (lf 3020136461) (lf 3408215) (lf 3020136461) (lf 3020136461)) (node (lf 11745468587) (lf 6420223629252828135454) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 891803996086911014) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 8707908119275567382548) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190675) (lf 963856087936163868) (lf 99516071190675) (lf 99516071190675)) (node (lf 7717969971) (lf 819747496393097256) (lf 7717969971) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 8707610875103090622472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 134153572876356) (lf 15906480301) (lf 15906480301))) (node (node (lf 119307280507017) (lf 954873085252239432) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772715033) (lf 900815588220796974) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834291348) (lf 747674507178983436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852597337) (lf 936849882931986480) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1543577607) (lf 3178801) (lf 9003056057440805912656) (lf 1543577607)) (node (lf 127005875314855) (lf 7527028272577902870556) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 1098963530357309448) (lf 1630403) (lf 1630403)) (node (lf 761941) (lf 7969885230639977381902) (lf 761941) (lf 761941))) (node (node (lf 918828892453707908) (lf 3309929) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90673421184014633310388236) (lf 7822203200455068467230) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502125705) (lf 1098987168514752539) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676901) (lf 7674674279463350894614) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230218758660702340) (lf 105564391890984) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 123156577239080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523156041) (lf 8560172030501967134728) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906709713) (lf 130857453863016) (lf 15906709713) (lf 15906709713))) (node (node (lf 221195) (lf 864776900562878488) (lf 221195) (lf 221195)) (node (lf 106115288604825) (lf 7527172400960118521908) (lf 106115288604825) (lf 106115288604825)) (node (lf 119311441748119) (lf 7231952416195958210572) (lf 119311441748119) (lf 119311441748119)) (node (lf 135255903944894) (lf 1071965570347876400) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 783712102304301084) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 972862741193359374) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843423) (lf 101165002326036) (lf 1843423) (lf 1843423))) (node (node (lf 783713206178758790) (lf 3375485) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1433647) (lf 963875883977457694) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 639585917098639368) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 11140464678) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834823) (lf 123158389964846) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424645268) (lf 900825490133680172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 639588116121894924) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 1044925280483147812) (lf 7852433461) (lf 7852433461))) (node (node (lf 8117414155484147122316) (lf 6641602569237720039448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 123158188703798) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 81373390077966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3457291) (lf 9002893914660080746552) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1335435) (lf 3408159) (lf 7674737355146901635140) (lf 1335435)) (node (lf 1351717) (lf 864791194214252568) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 15033958478) (lf 12685058205) (lf 12685058205)) (node (lf 123709622493337) (lf 130851414065166) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 900812294652502148) (lf 3490125) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 128104447402121) (lf 900805692616146972) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 16375513115) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 9002839851673342902292) (lf 1876163) (lf 1876163))) (node (node (lf 12013707411) (lf 756694358065217564) (lf 12013707411) (lf 12013707411)) (node (lf 1071961176664260774) (lf 7379481348182792060968) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871693) (lf 107761266884616) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 114361557975096) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759285257) (lf 117660629778499) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669463) (lf 810743595673223214) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237781) (lf 118756651761676) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913385) (lf 1098969576328527910) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 8707800060372300988486) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 123155503497240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564831) (lf 698140414741495816) (lf 1564831) (lf 1564831)) (node (lf 1810643) (lf 7305739393590442262542) (lf 1810643) (lf 1810643))) (node (node (lf 95118293049483) (lf 3211609) (lf 95118293049483) (lf 95118293049483)) (node (lf 15772016811) (lf 7527028273677414498334) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 114359611818032) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258149) (lf 101165136543766) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321931657349) (lf 783715955963707422) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 918839888374759464) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 891787497708060680) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648378493627318350) (lf 127556637229126) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 119309428007061) (lf 954875276826345539) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825639465) (lf 1008918478394589230) (lf 3825639465) (lf 3825639465)) (node (lf 48934106488855) (lf 7969741114352389636108) (lf 48934106488855) (lf 48934106488855)) (node (lf 860217) (lf 891820483057057840) (lf 860217) (lf 860217)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 9003056061838852423768) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 6641602571436743295004) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734412161093) (lf 936833944040112140) (lf 46734412161093) (lf 46734412161093)) (node (lf 761885) (lf 8560226076996030562318) (lf 761885) (lf 761885))) (node (node (lf 3154370575) (lf 3162479) (lf 3154370575) (lf 3154370575)) (node (lf 130303739125925) (lf 7379508364282998194206) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 1044953871208480856) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 8781623039076013375510) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 30238650343447) (lf 123158389915688) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447589) (lf 7527055302971760164908) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 8560181037701221892104) (lf 123709085556937) (lf 123709085556937)) (node (lf 15973810384) (lf 135255768875116) (lf 15973810384) (lf 15973810384))) (node (node (lf 1269899) (lf 7895909108658213191704) (lf 1269899) (lf 1269899)) (node (lf 833265998702641304) (lf 1008916279773954100) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441649815) (lf 7969876222341210996748) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 1098992666072973360) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2751668233) (lf 3178821) (lf 2751668233) (lf 2751668233)) (node (lf 26940786647049) (lf 7379508363183486566428) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 738675560972320788) (lf 1630279) (lf 1630279)) (node (lf 1826975) (lf 118757188632596) (lf 1826975) (lf 1826975))) (node (node (lf 3288457225) (lf 3473789) (lf 3288457225) (lf 3288457225)) (node (lf 61026184060967) (lf 7822320294045380313118) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181295691) (lf 7674485120582419595272) (lf 7181295691) (lf 7181295691)) (node (lf 16577781959) (lf 127554489745446) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532435) (lf 963869282075697204) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508503) (lf 963875884916981804) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 8559928838321111941132) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706416615636) (lf 7969822192339821985828) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10551960982613777399830) (lf 7822194189957278826520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564827) (lf 7896125297933001785398) (lf 1564827) (lf 1564827)) (node (lf 48934106603545) (lf 675618012652552206) (lf 48934106603545) (lf 48934106603545)) (node (lf 3457297) (lf 8560181064089500958776) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 8560226100085774745656) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 7379481339386699038744) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 918844288031883336) (lf 1548349) (lf 1548349)) (node (lf 48933972287513) (lf 9002686725987477143566) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 110511187370119) (lf 3211591) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339370061833) (lf 7379517370382741323804) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821735768159698950) (lf 738675561106538518) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709958095064) (lf 738671705970737172) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 5436219405) (lf 756694357796782104) (lf 5436219405) (lf 5436219405)) (node (lf 91277957943850287122169894) (lf 1008918477320847390) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1053954476615417994) (lf 9002650693891923230728) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282128667113555558440) (lf 13153894448) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7895918115861830975622) (lf 123157516673078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 7896107278036934131756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 666609713886167052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134705476960436) (lf 8707755005684329529380) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 1089541) (lf 3178789) (lf 7969930296323065118788) (lf 1089541)) (node (lf 99517413531813) (lf 105563317452824) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 7822338331533634011208) (lf 4228309023) (lf 4228309023)) (node (lf 977398781112287384) (lf 7674593210272011567118) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 11476770955) (lf 3539279) (lf 11476770955) (lf 11476770955)) (node (lf 828755251310133384) (lf 7822338307344378200092) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166964745) (lf 828752501791981604) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892515) (lf 7969885233938512265236) (lf 1892515) (lf 1892515))) (node (node (lf 1220629) (lf 105563585798172) (lf 1220629) (lf 1220629)) (node (lf 3288719405) (lf 864790095776350248) (lf 3288719405) (lf 3288719405)) (node (lf 121509793800333) (lf 129751499767816) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 134152767569976) (lf 7315693613) (lf 7315693613))) (node (node (lf 10330573028832560988180) (lf 15033983168) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 1008906383766503470) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 135249326424076) (lf 121510330671253) (lf 121510330671253)) (node (lf 974905) (lf 7969930279830390702118) (lf 974905) (lf 974905)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 8707908146763358076998) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 7526983236581629083676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953567416) (lf 828747552714588168) (lf 12953567416) (lf 12953567416)) (node (lf 1826971) (lf 7305793436785970806798) (lf 1826971) (lf 1826971))) (node (node (lf 112711552835717) (lf 3539291) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538393350181) (lf 864785697058684958) (lf 33538393350181) (lf 33538393350181)) (node (lf 119310502125765) (lf 891820488761327684) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 127553416003606) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136316053) (lf 89620801503262) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579237) (lf 7822320299542938452008) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028197523471) (lf 1071931485487235080) (lf 61028197523471) (lf 61028197523471)) (node (lf 1958119) (lf 134154378182736) (lf 1958119) (lf 1958119))) (node (node (lf 7969822186296669536392) (lf 963886874261880899) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974297) (lf 864791196093300788) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151174) (lf 936825693676109836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711431637323710524) (lf 1071964470836232240) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9003074085033454960744) (lf 9597689991)) (node (lf 26940786663461) (lf 774704903049543708) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115943859833552900) (lf 10403037198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832803997) (lf 9002983963562884136974) (lf 14832803997) (lf 14832803997))) (node (node (lf 96217938911371) (lf 3473779) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812884109) (lf 7379517371482252951582) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311039013001) (lf 7231754255613330292744) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 108862657576996) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517546404981246148614) (lf 123156845584428) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 7379508371979579588652) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 8560262102494514708488) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 7969741127546529169444) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164998020038606860) (lf 711652309242986520) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499755) (lf 123157382545460) (lf 499755) (lf 499755)) (node (lf 135804653068487) (lf 8707754992490189996044) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 1098997064119550000) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 8707836081472738623544) (lf 1335429)) (node (lf 8191210140077751713934) (lf 7895990173451506008088) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 123158725656648) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509781) (lf 101164599672846) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 110512261111941) (lf 3375433) (lf 110512261111941) (lf 110512261111941)) (node (lf 89464347826477860678582280) (lf 900825489059938332) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035937878814244998) (lf 1269808) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 843877) (lf 972858889278455828) (lf 843877) (lf 843877))) (node (node (lf 1225023082331226124) (lf 918817891968114712) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 96218744414351) (lf 1008922875367424030) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 8707529810309797806088) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 15570108464) (lf 15638241449) (lf 15638241449))) (node (node (lf 7896026205551422750854) (lf 112163071557699) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 7896125292435443646508) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 90169349013516) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880279) (lf 8707908128071660404772) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 8560262135479863541828) (lf 4630585349)) (node (lf 125905424130181) (lf 900803493592891416) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 1008923977697640520) (lf 12953575583) (lf 12953575583)) (node (lf 761939) (lf 891790796242944014) (lf 761939) (lf 761939))) (node (node (lf 13624500363) (lf 3473749) (lf 13624500363) (lf 13624500363)) (node (lf 1044936279962452104) (lf 123155771932700) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120437257) (lf 1044925283906158628) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 9002947938064399990804) (lf 1990851) (lf 1990851))) (node (node (lf 46732801187861) (lf 918820090991370268) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 864791195287994408) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 8707601867903835865096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 118760409858116) (lf 15906726061) (lf 15906726061))) (node (node (lf 101715094462613) (lf 109956397858883) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 954868685796442158) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 7969732107153134878732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958569) (lf 9002983976757023670310) (lf 958569) (lf 958569)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 8781623070961850581072) (lf 13221798021)) (node (lf 96218610196615) (lf 1008893188418813980) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 972862740790706184) (lf 614467) (lf 614467)) (node (lf 999920077649821850) (lf 8707745986390446866446) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 918828891447050372) (lf 3309923) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926403915789) (lf 1008900885134540830) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 936857584546742342) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 747680004737122326) (lf 15638241445) (lf 15638241445))) (node (node (lf 6641530511650192507012) (lf 123155906060318) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864357) (lf 7896125290236420390952) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465358) (lf 7305793433487435923464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960233) (lf 134154915053656) (lf 16040960233) (lf 16040960233))) (node (node (lf 237595) (lf 6420169582758764707864) (lf 237595) (lf 237595)) (node (lf 106115288703145) (lf 105565196501044) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038939215052822) (lf 1071933684510490636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16510730430) (lf 972886377069330480) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061863) (lf 864786796436111388) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377247941) (lf 882790748645785614) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054815) (lf 90169885884436) (lf 6376054815) (lf 6376054815))) (node (node (lf 95667109314694) (lf 3449251) (lf 95667109314694) (lf 95667109314694)) (node (lf 1062952877763674252) (lf 918839887703670814) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7969930299079227113608) (lf 8707493781512778776584) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 129753378816036) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301511) (lf 95668451000366) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759956) (lf 7379517379178834346028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 78074720927756) (lf 16309199059) (lf 16309199059)) (node (lf 7852679253) (lf 828752495148138532) (lf 7852679253) (lf 7852679253))) (node (node (lf 990878240020267148) (lf 864783497632743448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11584834534455200006170) (lf 900825490804768822) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9076798002144061571222) (lf 9002983962463372509196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 7674728341350577111096) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 9003056044246666379320) (lf 1335431)) (node (lf 1368227) (lf 810731501045317656) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 123158994092108) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509721) (lf 118756785979406) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 900812293645844612) (lf 3375437) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128104447402149) (lf 963875883843239964) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453701) (lf 13959913552) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 7674674278363839266836) (lf 1892581) (lf 1892581))) (node (node (lf 1543675923) (lf 123155503407128) (lf 1543675923) (lf 1543675923)) (node (lf 131404458746023) (lf 7895981175048344272936) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 91268592222216) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 16509747248) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945346069) (lf 116561118781524) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505339063) (lf 1008922876306948140) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 107761535320076) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 936839987327270950) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 8707908145663846449220) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 7896125281440327368728) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564855) (lf 1008923978502946900) (lf 1564855) (lf 1564855)) (node (lf 680011) (lf 1062927584633159694) (lf 680011) (lf 680011))) (node (node (lf 5167620109) (lf 3424599) (lf 5167620109) (lf 5167620109)) (node (lf 11611234443) (lf 6715371534432717832222) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 936839992360697894) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315726437) (lf 90170020102166) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235091) (lf 123155771842588) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 7896026211044618059816) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 9002758780282980319240) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 135253084520516) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 119309428007063) (lf 963880277192015939) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655849) (lf 1008916279371300910) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 6789149493632830849036) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 972878680487821360) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 9003074071839315427408) (lf 2617319431)) (node (lf 100617059360903) (lf 7822176177757792567324) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 1107970729612066824) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 8560181040999756775438) (lf 6241820701) (lf 6241820701))) (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 7895990176750040891422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 972891879123910736) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 7969930271034297679894) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957683957892) (lf 900812295390167080) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593222676) (lf 1008922876038512680) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465229) (lf 8707745983091911983112) (lf 5436465229) (lf 5436465229)) (node (lf 15973843176) (lf 134155988795496) (lf 15973843176) (lf 15973843176))) (node (node (lf 1286299) (lf 7379400274593406222360) (lf 1286299) (lf 1286299)) (node (lf 7084382990303170461848) (lf 900818886755680308) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 122610110881991) (lf 7305739392490930634764) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 1098987168514752560) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 7895990175650529263644) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 1044920335231418382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321375) (lf 107762072190996) (lf 15101321375) (lf 15101321375))) (node (node (lf 1006739465) (lf 3391869) (lf 1006739465) (lf 1006739465)) (node (lf 26941189349415) (lf 123158188507166) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443753096) (lf 6789041405042750504968) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 101166210285606) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879239) (lf 105565196410932) (lf 118207768879239) (lf 118207768879239)) (node (lf 1499191) (lf 918839888643194924) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 7231763265011608305676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 1098968476816900132) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 864785696656031768) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 7527172402059630149686) (lf 1548443) (lf 1548443)) (node (lf 1777753) (lf 6789068429939049660430) (lf 1777753) (lf 1777753)) (node (lf 3375377) (lf 9076680890955053170744) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597579) (lf 3440927) (lf 7969885260326791331908) (lf 1597579)) (node (lf 29140078370853) (lf 7822239225953552613400) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 963886881375436884) (lf 12684992669) (lf 12684992669)) (node (lf 119311307448473) (lf 134149948997646) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1138699) (lf 3359055) (lf 1138699) (lf 1138699)) (node (lf 101716168319113) (lf 7822320292945868685340) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852103) (lf 16509747227) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876131) (lf 7305793440084505690132) (lf 1876131) (lf 1876131))) (node (node (lf 14161191059) (lf 774708756574732316) (lf 14161191059) (lf 14161191059)) (node (lf 1071952929991475342) (lf 783718699374067752) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510062301381) (lf 108860778528776) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 118759604551736) (lf 16040943787) (lf 16040943787))) (node (node (lf 48929945329673) (lf 117660831973462) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968418967) (lf 1008905284254859310) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771141) (lf 127552744914956) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913369) (lf 7305739406784581795878) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 10000343173) (lf 3375401) (lf 9002947965552190685254) (lf 10000343173)) (node (lf 1368103) (lf 1008922874964770840) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 10402988040) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810635) (lf 7674674275065304383502) (lf 1810635) (lf 1810635))) (node (node (lf 112710479093899) (lf 3359067) (lf 112710479093899) (lf 112710479093899)) (node (lf 15771984011) (lf 756691604051656734) (lf 15771984011) (lf 15771984011)) (node (lf 99135164195684672269221896) (lf 118757658394672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 107762206408726) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339658901) (lf 105564056305694) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308953267) (lf 105564391194664) (lf 16308953267) (lf 16308953267)) (node (lf 61028197556295) (lf 936823494652854280) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648378493627318318) (lf 129755660517446) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 119309428007049) (lf 963882476215304259) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825639449) (lf 963865983540903982) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254295) (lf 8707610877302113878028) (lf 65426915254295) (lf 65426915254295)) (node (lf 729145) (lf 936856480001851440) (lf 729145) (lf 729145)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 9076843038133824847960) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 6715389547731715719196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 1062926485121359884) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305045) (lf 8707800029585975410702) (lf 15101305045) (lf 15101305045))) (node (node (lf 5301854223) (lf 3244399) (lf 5301854223) (lf 5301854223)) (node (lf 130303739125901) (lf 810734799580200990) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 5239505895649074839560) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 8707908120375079010326) (lf 7449944167) (lf 7449944167))) (node (node (lf 47830836387863) (lf 783720904101576748) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447573) (lf 783720898397323308) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432137) (lf 8707754990291166740488) (lf 14027432137) (lf 14027432137)) (node (lf 15839592656) (lf 135255903092846) (lf 15839592656) (lf 15839592656))) (node (node (lf 1286173) (lf 1008892088638734360) (lf 1286173) (lf 1286173)) (node (lf 864792845495894168) (lf 7822338320538517733428) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 135804250415255) (lf 8560172032700990390284) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 1107999865461932080) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899151881) (lf 3195205) (lf 4899151881) (lf 4899151881)) (node (lf 57727649128485) (lf 7527082315773431414812) (lf 57727649128485) (lf 57727649128485)) (node (lf 47834058006599) (lf 85222083657748) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025179345) (lf 127553281785876) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5435940873) (lf 3506557) (lf 5435940873) (lf 5435940873)) (node (lf 61026184060943) (lf 7896107270340352737310) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302214667) (lf 7969633025762309292040) (lf 5302214667) (lf 5302214667)) (node (lf 16577781927) (lf 130853024677926) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985488007) (lf 123157383241780) (lf 100615985488007) (lf 100615985488007)) (node (lf 30239992635415) (lf 123158188621868) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 8707502790911056789516) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416615604) (lf 8560118002699601379364) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10551960982613777399822) (lf 7895981166252251250712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 1008918478931460150) (lf 1466539) (lf 1466539)) (node (lf 5973401673) (lf 7305586271203111387150) (lf 5973401673) (lf 5973401673)) (node (lf 3490065) (lf 8707755016679445807160) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1106053) (lf 3375385) (lf 9002947957855609290808) (lf 1106053)) (node (lf 999886538786652302) (lf 7527055291976643887128) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 109964048318536) (lf 4094074925) (lf 4094074925)) (node (lf 5973385241) (lf 90169483231246) (lf 5973385241) (lf 5973385241))) (node (node (lf 110512261111943) (lf 3227975) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728186064937) (lf 7527091322972686172188) (lf 57728186064937) (lf 57728186064937)) (node (lf 118210990497927) (lf 936833944711200790) (lf 118210990497927) (lf 118210990497927)) (node (lf 123709958095056) (lf 7305649324896429572116) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5436219401) (lf 774708756306296856) (lf 5436219401) (lf 5436219401)) (node (lf 91277957880799342247591950) (lf 954849988058923038) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679437) (lf 81372987424776) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 13288128560) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026205551489900690) (lf 123158390030390) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855638) (lf 1008916279237083180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 82472767504396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8707836070477622345764) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3195173) (lf 8560226106682844512324) (lf 872488965)) (node (lf 95119098552453) (lf 954868684320047128) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 1008918480139419720) (lf 4228243487) (lf 4228243487)) (node (lf 1008925627905540248) (lf 7969741115451901263886) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13624254603) (lf 3375445) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962468516) (lf 7896125283639350624284) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 882795697320525860) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 8560181044298291658772) (lf 1990891) (lf 1990891))) (node (node (lf 29139004497941) (lf 107215269888028) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719401) (lf 7379508369780556333096) (lf 3288719401) (lf 3288719401)) (node (lf 130305886822541) (lf 134149546344456) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 135252279214136) (lf 7315497005) (lf 7315497005))) (node (node (lf 10330573028832560988168) (lf 918844280247222339) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076626847213796245654) (lf 900825490267897902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 6125057699778824273932) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815065) (lf 8707800042780114944038) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 9003056051943247773766) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 711654508266242076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953551032) (lf 882790748243132424) (lf 12953551032) (lf 12953551032)) (node (lf 1728715) (lf 7674728318260832927758) (lf 1728715) (lf 1728715))) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 7379472335485979164702) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 936856485035114564) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 129752439291926) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626117) (lf 86866653634590) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 7896107275837910876200) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465414) (lf 1098953083654111240) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 135253889826896) (lf 16040911023) (lf 16040911023))) (node (node (lf 972878684850667656) (lf 123159530987604) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719529) (lf 7822239241346715402292) (lf 106115288719529) (lf 106115288719529)) (node (lf 103366625961301253300994070) (lf 972854491231944716) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577847519) (lf 1098986069003108400) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 9076897090125446414440) (lf 10134560903)) (node (lf 31338833174565) (lf 7822194192156302082076) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747322053) (lf 738675560569667598) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 8707908115977032499214) (lf 14832738461) (lf 14832738461))) (node (node (lf 96217938911367) (lf 3252619) (lf 96217938911367) (lf 96217938911367)) (node (lf 846771849111306380) (lf 819741998834958366) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035209) (lf 7305541231908302716936) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798663) (lf 114360215797796) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301523) (lf 123158389948460) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 8707836055084459556872) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 8560036937906308562980) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 7822131139562495524888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516147) (lf 7896161325630509187124) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 8560262104693537964044) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 1062977062656868400) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 8781623057767711047736) (lf 1597573)) (node (lf 303139) (lf 1008901984243531800) (lf 303139) (lf 303139)) (node (lf 499757) (lf 112163071574092) (lf 499757) (lf 499757)) (node (lf 119311441764553) (lf 107761669537806) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 110512261243017) (lf 3408201) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 918839887569453084) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8486466154191170060422) (lf 12349300792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827427) (lf 1098959680723877908) (lf 827427) (lf 827427))) (node (node (lf 1225023082331226120) (lf 83568118751256) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 131403384971431) (lf 1008923974879068190) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 82472499068936) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 15838576688) (lf 15638012073) (lf 15638012073))) (node (node (lf 1253401) (lf 112163273834572) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 1008918478260371500) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771155) (lf 91268860657676) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880247) (lf 828753594659766310) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 8707836088069808390212) (lf 1409392645)) (node (lf 99517413499013) (lf 7822320290746845429784) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 963882476215320652) (lf 1581247) (lf 1581247)) (node (lf 761931) (lf 936826793187737614) (lf 761931) (lf 761931))) (node (node (lf 7453250302387237781643) (lf 3539285) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 1008922875233206300) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 1098968479434702884) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990819) (lf 8707836061681529323540) (lf 1990819) (lf 1990819))) (node (node (lf 83418980840614172431630340) (lf 85767142006812) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 7379517376979811090472) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 9002749773083725561864) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 127556503011396) (lf 15906676941) (lf 15906676941))) (node (node (lf 119307280507029) (lf 109964249645128) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772813337) (lf 963875885051199534) (lf 31339772813337) (lf 31339772813337)) (node (lf 9002984002601856041108) (lf 8707601870102859120652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958553) (lf 8707908129171172032550) (lf 958553) (lf 958553)))) (node (node (node (lf 1105927) (lf 3506479) (lf 9002983999846767853648) (lf 1105927)) (node (lf 127005338443943) (lf 6346436651858344083484) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 1044920334828765192) (lf 680003) (lf 680003)) (node (lf 1810525) (lf 9002893891570336563214) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453707914) (lf 3178857) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 90671650296583557193433100) (lf 864786796570329118) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614601) (lf 972886381565771846) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 8781397859094644441110) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822122132367603810436) (lf 774711505823563816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 1008918477991936040) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929432590) (lf 7674728314962298044424) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960209) (lf 135254426697816) (lf 16040960209) (lf 16040960209))) (node (node (lf 253979) (lf 6641530511643681980440) (lf 253979) (lf 253979)) (node (lf 106115288703129) (lf 954868686199095348) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038389123694614) (lf 1098955282677366796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16510599358) (lf 1044943972181000240) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 7379481341585722294300) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 891797947900542990) (lf 117111747289221) (lf 117111747289221)) (node (lf 6375989279) (lf 91269397528596) (lf 6375989279) (lf 6375989279))) (node (node (lf 95668115988618) (lf 3187075) (lf 95668115988618) (lf 95668115988618)) (node (lf 8707709974640019669132) (lf 105563720106014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 78074452492296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 134151425392676) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985504407) (lf 107214061289518) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 7527091331768779194412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 6051171644292049518604) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 891802890870849572) (lf 958549) (lf 958549))) (node (node (lf 990895282651873428) (lf 7379454317788934766616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564861) (lf 918839889314283574) (lf 1564861) (lf 1564861)) (node (lf 9076770979996205891734) (lf 8707908114877520871436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 7969876246530466807864) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 9076843020541638803512) (lf 1597575)) (node (lf 1400995) (lf 7822230218754297856024) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 116561118134350) (lf 12953559197) (lf 12953559197)) (node (lf 119311441666201) (lf 127552879132686) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 7379454317793297612932) (lf 3391821) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 123158188490780) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 15570526312) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 7969822183543728963604) (lf 1925349) (lf 1925349))) (node (node (lf 82814444134824463330082835) (lf 123158389784600) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403384938639) (lf 1008900885805629480) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 9127198728) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 107764488110136) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301641) (lf 116561118134339) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107859607) (lf 1008923975818592300) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237829) (lf 108861046964236) (lf 121510599237829) (lf 121510599237829)) (node (lf 1112522164304265398) (lf 972868784883105830) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 9003056050843736145988) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 1008918476918194200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 698136016694919176) (lf 12819226783) (lf 12819226783)) (node (lf 12765570287955020955674) (lf 1098956382188994574) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 5167751181) (lf 3473751) (lf 5167751181) (lf 5167751181)) (node (lf 15772000427) (lf 864783498035396638) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 107762541953072) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852597349) (lf 91269531746326) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339626131) (lf 123158389817372) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 1008906383363850280) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806795) (lf 828737101985349640) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 114362497499206) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 123158725681224) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655833) (lf 918829986730311726) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 7231871351402665394188) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852466233) (lf 1044936275599491120) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4764803079) (lf 3244337) (lf 9076897076931306881104) (lf 4764803079)) (node (lf 127005875364007) (lf 1008898685977034780) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 10403020812) (lf 1728707) (lf 1728707)) (node (lf 761933) (lf 9002902898769591320590) (lf 761933) (lf 761933))) (node (node (lf 3154239499) (lf 3244397) (lf 3154239499) (lf 3154239499)) (node (lf 90673421238057828838834188) (lf 1008901984646184990) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013061) (lf 1044949473161969744) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 8707800033984021921814) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230220957885309060) (lf 918826693899681832) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740197) (lf 1008923975550156840) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465225) (lf 7674737322161552801800) (lf 5436465225) (lf 5436465225)) (node (lf 130857723298000) (lf 135255500439656) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1302683) (lf 7526974227183351070744) (lf 1302683) (lf 1302683)) (node (lf 864792845495992488) (lf 7822320306140008218676) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 122610110881943) (lf 7674674273965792755724) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 1107994367903711280) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 1008901984511967260) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 1071941932995690510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827031) (lf 108861583835156) (lf 1827031) (lf 1827031))) (node (node (lf 3288457229) (lf 3416479) (lf 3288457229) (lf 3288457229)) (node (lf 26941189349391) (lf 7527172388865490616350) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 7231763262812585050120) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 108862791794726) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782161559) (lf 98961281540148) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772796967) (lf 105564659630124) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 7305550241306580729868) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 7231952429390097743908) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551816850382935736334) (lf 7527046284777389129752) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 900819986267308086) (lf 1564851) (lf 1564851)) (node (lf 48934106603593) (lf 82472901722126) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408145) (lf 7674737348549831868472) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335443) (lf 3473695) (lf 8560181070686570725444) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 1008906382290108440) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 864795044384964764) (lf 123159530963028) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709622395033) (lf 135249460641806) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1006739467) (lf 3408207) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160357) (lf 7896107269240841109532) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 16510050422) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 7674728321559367811092) (lf 1925351) (lf 1925351))) (node (node (lf 12013723795) (lf 774704902311346204) (lf 12013723795) (lf 12013723795)) (node (lf 1071961176664260750) (lf 7895990182247599030312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323589) (lf 114358336749576) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 127555697705016) (lf 15772246187) (lf 15772246187))) (node (node (lf 48932092846101) (lf 15033958435) (lf 48932092846101) (lf 48932092846101)) (node (lf 135801968320663) (lf 864791195690647598) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 129751768203276) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913337) (lf 7969822193439333613606) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 11074084997) (lf 3408169) (lf 8560262136579375169606) (lf 11074084997)) (node (lf 30239724216359) (lf 1008923974476415000) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115624304824) (lf 738675560167014408) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810587) (lf 7969822180245194080270) (lf 1810587) (lf 1810587))) (node (node (lf 112711552835723) (lf 3391835) (lf 112711552835723) (lf 112711552835723)) (node (lf 8633859947400709554314) (lf 7822176178857304195102) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877768) (lf 127553751547952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693605) (lf 108861718052886) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525703317) (lf 105563720015902) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308920467) (lf 954868685393788968) (lf 16308920467) (lf 16308920467)) (node (lf 43435743043599) (lf 972852292208689160) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503516619794991923246) (lf 134153707094086) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 828746454143238280) (lf 116553870327875) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825541145) (lf 123156979892270) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 828739301008605196) (lf 47834326425623) (lf 47834326425623)) (node (lf 7047159865) (lf 972885277557686320) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2617434119) (lf 3506485) (lf 8781713147352444665944) (lf 2617434119)) (node (lf 8486322021408760414342) (lf 864785696924467228) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943860034904130) (lf 1098963530625744908) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305037) (lf 8560262105793049591822) (lf 15101305037) (lf 15101305037))) (node (node (lf 5301985295) (lf 3285391) (lf 5301985295) (lf 5301985295)) (node (lf 103915460010125) (lf 7822230222052832739358) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502109321) (lf 76974940848136) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 91270471270436) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832447000599) (lf 810742501865848876) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 7895990184446622285868) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 7969930263337716285448) (lf 15101206733) (lf 15101206733)) (node (lf 13651122103080490516530) (lf 135256305746036) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 10478020865789331144716) (lf 6420178589958019465240) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845361676440) (lf 7896125296833490157620) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 135804116164807) (lf 8707745985290935238668) (lf 135804116164807) (lf 135804116164807)) (node (lf 3449251) (lf 1044953867785797680) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899282953) (lf 3293509) (lf 4899282953) (lf 4899282953)) (node (lf 31338833158153) (lf 810733700068573212) (lf 31338833158153) (lf 31338833158153)) (node (lf 47833655336967) (lf 882790749048438804) (lf 47833655336967) (lf 47833655336967)) (node (lf 123709890961617) (lf 129752305074196) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5436219407) (lf 3539325) (lf 5436219407) (lf 5436219407)) (node (lf 61026049810471) (lf 1008916278297559070) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 8559928836122088685576) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 134151559610406) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171532423) (lf 123157382455348) (lf 118208171532423) (lf 118208171532423)) (node (lf 34638307581975) (lf 7527172396562072010796) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610133) (lf 8781289767206029213708) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706416484532) (lf 7305793448880598712356) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 86441664369572064459407374) (lf 1008900884731887640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466523) (lf 963870381587415094) (lf 1466523) (lf 1466523)) (node (lf 48934106505241) (lf 7674521152677973508110) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522835) (lf 8781541992974418231352) (lf 3522835) (lf 3522835)))))))
set_option maxRecDepth 524288 in
private def p31261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114c26491488bdf17bc32085f0a1c301dc87051cd8c22472e2b585eca3931d8436a86b0a38f15f423151c58daa16748a5508988a242228dec38123791b9e37385c309051fb646387eca38706cc033809687531bec035848e874f0e9c1fb83a8a38300ec8be51bf8d921c428dec211236946ee2ed848ea373002c0038182a36f001c0c251b58dc2017c123448988a612228d9c16511bf20dc402c8df100946c615184e901310dce038848c86df0dcc1f8836ea35f19743388682916301dc45851ad82e219e42f651ab827e19942d651a98bb212228d3c4350f9d062e0c58e73033a3c720c5c19b034239ea0c3c18b0026061a8d2cd071a4e0d3c68951a38426011411951a1877e28428cfc11902991e1632e86190d051dfe3c286990efd467600c80bd2121466e34284e50d0d46661f787d0a32f156c32f8534a32b23ec422c8e31089464e1588308a3231b6411d518f873e0e6c153518d8b2a19328c5c0a3019146263b0877c872b1d8436a877c84170fd41f7867504150e3e1ca838f08050986219843704c1461e21883a0a30b04640c248d590ee2352110c20f00620b3411051838e2a1cd28c0c0a301d945fe05180e8a2fb028c066516f885a110a475c3ed11d623ca853c1d7214e193209cc13922dd45ee10a91798dfa09828bbc42b21a945d607682b501460bba8b9c41522e310bc221468b87e60fe422146898d1618e4344486791da219a8b7c66520d145b617482f1056a032a0f8c1d503e145ae05180caa2d3076c0ea80caa2cf028c0755165842e0ad4011507ba0f60f4c0a65163885610f28b0c0150d614066375848188961202809d0190f6a1ecc8095019a0321efc831515f8896018c241515d866a100a3cfc79f0f3a402a8adc1210ba615d28acc2970df201a412e515780ca44e2413c82722ab23c43f5485791ce215a8a9c705048a454607888ce90a723bc429514f820a368a441c88311de1fa28a6c013003203aa455c8ed1155452e22884df2293010423b5147876e2fb2475c90110d91f7e3ef88ea88c311242305145904a450e47788829dd7450c8a28efb04ca3baa8a2c27d04e23b7a8a1cee11e1a09ac7795141841e088289fc067012544f622486b90956118289dc7630c9944e615980a901d144de89b810501ee384a89bcd6d01fe366289ac119029d034e33d843b0fa1033e067800901a5422e219908aa267198c233852ca26319dc3ca87cea25f1f341cc8320a25b073c212815b03f544ae0e7842701c607f2104c1d7041144a63399127885e1f42892c66d039e05740fc84478b92055e864881c82a305440058156888b084c01f86d706c20a7411c409b888e0fbc22240998136001c04c5123809611ca3ecc5730042004c2f685eb0df612323ebc0050fb21f5a890c71b0a09447e05385170199124603a8490901723b4405449188a6179c37d8490a23b10e43e9511b8d9611c288cc215072e0a6412f4eb980ae040475c8f06a2171aec1104eb98202014c75c810102063c240808055009e442a88bce171c2a1efc70650f788a643da885c4531de61bfc8855115886a1f322d1c5a10c45164e2c985a30c99444e19e8402a223198c298510f866a0e8a886c04b02a5442e87d90f309223c3426585e71e161e9c78a510988a2084c0268022a20f15ac3265105898e43e246dc8ef11b531de63b864ca20743fc46851018db2013423a487f918e21fa87fc8f1104d43f63b08796a1f7133487cc6f121e543de2ed84cb091d20be024836702a51f763ee882e815f076c05750f5815603aa245c453091543ce229848ca1e31bdc877c6ff0635438622990e0a1db42e463550eb844e008a874c66f1725439e2a490e58fc2207a871c2610df21bf43e950e18dfe123286fc21504c1437608f8182a1b704640c150d98ab61a0a839c66120e5435e20e81ee8293052409c8022828704d40a18022a1ab0acc18f41ef8cca07ba869c6630b5543462298490a19f085437f8260a19b105c22150c583aa431244ec9011139200646f880091af239c46b48618ec21dea3f2c7e510c1432e478887c91631bfc12f48a3920222c23f0c7e11145210e47b88429173232445c50c98fbe22d2863c8b9119221aa862c41703e1430e43f88c71059430620a90ac917721f447888baa0eb199c83a50bf90ba23b440850bd82e2071a85dc87d11e2234285cc1d703b603aa47cc85d11da23e285bc2b3063523f683888fca16b01ec68b50b3882a10f2858c3cf20f142be10b8219080542b615982eca157019404a800901d5203e3f087fb02191ff647b880e8fc71f8c3fe50a9844a106417350a78242082242dc8f710b5429622a84570c99428e1978352a14317e42b38586a13f103c32d906ea13b159c2e4509b86ae425a84cc335212f0acc20c8402a12b073432d81e2a127106c09e90688fcf1f9c45885c8a12307c40f6841b02a5423e18483eb070d42361978386a117075c0b78208a1131b5423b5087904a03c6477883081df03bc00880f090a31f9442850858796020c0b981c6909b238c426484992022122841c119004542060eb820aa0ff15ac2d648f591ee23d283ec06501d52066480881890432324410507b879a41e6209843ca0ef1064174507583aa031c839c41d03e141c63f18814a0df073405981e520db0434835c80f11ee1fda0f7c1d5027e07ba834c1d503dd) (ReplayFast.packedGroup 6 0x118a92fc15f090549762cf8476a4b71ae4471525985f209121d5c3ef0755495e02092558d9611d2929c6ef0e21494620b9068a49f0de48d94f7d8afa48e27b3c29b00d202527b1cf671efa3d8c1388f6ca49b199c0f6524ba3aa120a924c5ab0c8e14b2923c8230c6d027e33a8206805f0454017809f0fad49162d39088a48701ac245524180d6240291ec501015d42ee85d91e0a2a345448f05239a3c21ae401b88d12196118a919c6df0901481e02d82f90dc209128f0c6b90e09472637b848ea36740648c6c5d723c945e6286913ca123424480c51538da211d2897d2410dd60be4848510b8cea4202871c66103d94246445883b04893d9e8488f7304da3d9a848c275050e3d827c0c6f904b93dfe7bf8f83092a3e027bfc4a9093a3dfa837c6ff091d2406378848e9007065440148f7a14a4632477c435225d23b60ea909091cb103483748e38dc2454a466c6b5246523263719178918f018c8d948c5842a438a461c45124790d8e0dd8362918301548f0468f80be1a3a45fc45123911b9e03186e6917b018c903479f8f361e7a44dc20f2215078e0e681e283ef073c0fb41fd839e07f210fc20f043d088e107822283cb07340f241e7839a079a0efc1cd03bd07860e681e088bf112422f4465889211920ffc1cf03fd07ee0e781fa83f3073c0fc424984220922121c2110485120e2258482848b084412244858896121243cc4af2471045e43c8116904721e4411481790f2205a449c8c9113521de46488928fdf21dc3f747db918e1f6a444c8c711111f5647187d49133238c44c489191c622423fdc8e30ff52176476885c8fff23dc3ff47f191ee1fc244bc8f7112d21be480886e8143240405048639202218a002c8ef00091d7e472875e8d2723343494637918a18da439c8c10c6d21c6461863690df22f431b47ff917e18da1f6c87107d91fce43983ec8fe321bc1f641178ffe045a050c7f101411f563f980a0800b1f5400247db8fb60012920c6eb00c614ec24051fd83aa47f291fc6f70911482602e9208a35f18348d751e580c647921d4c45307510dce229837284c30854130519184264642110c6bf0441456e22b915aa033018c80c512188aa4482895c66f2255448e2289122a16710ac859511b88a2446a87bc07521ed41ce0ea90728247076409142bf842e0afa12ec21504b9096e10a825a8a0b115428241eb83aa07aa0f6c1d503d907ce0ea81f28477084c11d4239842608e211ac213046908de109823684b3085412c447388a211ca23cc45108f1123e229848e868308641a0457588ae15d2119c2130465081e0eb8206841b075c106420583ae081223ac45108e911c62288470a4331bec90c511980e64462898c4352261433e03b90cea2031144880523d8a4211d291dc3db08260f72178c16700450bae17583f305e1486e26490f2a36b01ac86848df80be084490d88df2369471e25791c6a47300dc8e35159829a0064064515384e2454a84cc06b10eb1bdc879481589a6114c2ec83a88a4b1b44292431588624262187c81507da232443a425f852e01a410a91590df20c3c18a825ea46f0d0c0a9523580d20a5c8f4483b90ee20ea919c2870e09477e13a91dea46318ec2f4425f84be0e361c68402a45b0194916515384220bec8a9522fa2a21c1245ac637116a1722916c091245700240765229a3a21c128cec667233947a610a91e8a3531bec8d448a991ee22a28e3c4490d72471a911c44b2445489e37e839921f9463689d864d024215d22d2c5a5231947de10883010489118e2248462848f084412351df84221b848fb51798422482418091de873f01cc10a839f22f14896014819d0101488e2dd8482a39f08448e752218c6e22d645a88ed1181487e35c86dd0e0948762098442a3d31bf48f448d591aa1fba90dc115032a0592906c1b72419177e2f285dea37701d48dd45918b22193290cc45300ea179c24752178cc616b290ac6f1091b114c035848c91cf010404a48dd91ce23728d8c1bd2361484e16586bd0a1e47d2908c01901e546ce1c085c323664792907c1b9241b00f404b48e18e7e20ec43b88e0a3c71b2c8f1520b8ce61a1a8f1c59f23c521b6480886d07d94786108826f23c11cf6389883b10ee238439e52098dc61514240520786f24792902c1b9240700f4049520188a61bc426a848c9163085445845b38356025a2d7c5af0c7616ca8ffc6750d0d11de2288476a3fb19940f6485380760252418c853106147ee1f98318a3f31bcc14d91eb89c247aa401c0370afa0454231816510f623bc401468f8d1e1a348fbc379048d149622880470a4947d63898728a3e704540b251bb8de2114c26891baa3e31a8c3528022a3df0bcc07646e788960e0437391e50baf175c44445258a4e11d228cc5250a3219322efc5df0c9923c63218686919723c44658692a3db085412f44c78de2131c8f5c6cb0e2147a61cc825ea3cf11240168462a3c711448f151558ffa206a43ed15510f9452601691488dd308443748381048d478e02591e2a3cb08443758246a2331bcc88c51e389ba11da8f0c2f90489477e44485d7048947764678704a3b710ec8ecc67b0411475e00380170daa167423b51d5a19622121b1c5a106c6054a8e9c7970dea44a22ebc8c71071174e2eb85d30c9947468a188cea39f0bec122514988921b042bd84628be3)) (q (ReplayFast.packedGroup 6 0x4f9e30893d0a7cb103405981e4a073409c6b0849b20714f8e125831ca7c31c5c28253df8ace17ec2c353dda5fa1932992c657264a4e6a7b4cd2d1f1a09dc7b453db8dae08ea190c6770f9d0c7619083f906394f6609f91fca767106c9d953d78e924f3a9eac6610d0d4f4e01186ab0a094ee63ca93b8a7a304fc2d553cf88721f429e6c66121254cc61579330a79703749c146838ce218543414f6d9f724ca47b653c9865e4e0a9e3c42b06354f161e4809aa7871b5c11b53c18dfa096a9dfc57302454ef61e9809aa70b105c44144418cc2105c834842f0ce64e1422053bb80de09629dcc17707494ede30d9378a76b19dc89353b3827a07aa428c30910a215329d8c11d275f1d942ba53ad872e01cc86d53ab882e45c29d4c0e327052086410830891fb1b4c11a484f8fe221941c148219042213a47cc8f906a1079e9cd88fd03cd4e9e2af865f24154cce32e9332a74b0fac1a853a384960c6a9d0c41708814e7e4248308a73b10bc220539b8e4e195c3e2539989f2144a3edc255230d1a4e3ed8692a72f1e3c3c993958e621cb435853938e021d529c8c3c708794e3e1e7809aa71b08941b4538b8c8614c29c4c6d108ed1f963f288aea70f19848399069008602ec0988022a70b06ec3425383884a19b40b1878903fe0e1c9c0c86710394dfe30a8688a6fb1b5423a537b8df2096a9bcc673266d4dde3a48439063601bc18f53758ade048a9b9c2691f314dc63398684a6df205c457536d85ce4dae3698238a6d310542215367827a0db29b2c22506d54d8e20a9346a6c315ac2f5535f847e0e129aec6710c2a1a129adc06f00454d663b7877117ad4cb614e932ca6af43942a653558cea422a9a9c6fb09114d4609381e2a69f0ff4174534d87f20ba29a5c14b20d14d264558582a68f10ac22153458b1e19322e6c47d0b994d0e3309250a68316ac99fc6410d094cf6197886c85af0d2416b53338ce24cca997d32f0a214cee09681e6a673186c99bc65d0d094cd699781e6a66718343425331847a0c6a428c85111494cbe44c8812a65b00fc04b532b8df61232994c6d704694c9e282864ca64b23ec44c851290131ff44045323885241e61e09078a6430124119531f84960c6298ec7e10a914c6e3668234a58f1984862527b8cc207c2920c0750915220e214927a8fe71fec40f47d580aa129437580811106120a27ec6c5258d0dfe01f823686fb09e496342c5858613540bb80968587135492041e9808605540ea81e90c990586107844b0fd61fa487f80f1228645048f2848109060b14161837f06fa05843f987d709fa1f5298bc06f262d420e0369082a6331bac122517980de45e2908c5a1105d0636036921103194c5e18b80ec9d733ae40405315861221343f95313887619ec3e753118ce61f3a987c07110e9471e014922510fa471a930c58124c14c3636c84d711853e060378f80a61700a425892a4a5ef1b6497b52e380924b8a91bc6c5246d4c2636c804d25254c1e02486d706ce08e2982c8b30b894c0e0238472a4bb131492e53018d764b1a97fc6d9009a11e297ec0a722414bee0168080a5f31aec36e92a1258d4bde02684768bab17542e8864c825f04bc11152f58986230a979c8d123c14ba635c92e8a5e3167c89152298dba14e491452ef8d8a11848a08507058245f2976c6cb09b2230a975c04d2529491602592449187011c46152e988c61184973c6510ace4b96289889910e14a5614a9294a39f1b948e752e3853e1b34970c35f04714b6e1a692daa5bf01d487c52dd8d8a118294ec6f125394b6e3618222a5b313fc3904801866a0e92097c801025d4a5e2be9296a5af1b2c26e8710a5ab1bcc3668710a53b13341b944d18de21344388435b86b64a72969c06901214b460348096a59f48ac04952cd893e1c12965c1b3227d48a69148480a5474a8c23052c980ca028c93f52c780620b1c8a052c5806e0d2c11151c389d200fc15091c2a587017c1bc8246a583176c92152bf8b0e22ac43952bd8dae08e295dc6390bd94ae634a90f2a56f106485652b582d24592959c0670362025a958c2a1007e01a494a52af8d9a08da950d0ff25414ab637f921aa557190434152a980721b14952834b254f22043ee8222a54b15f423152a3a1964a864688704a53f09f42579296a53b0b7c119529b8dc24a0294cc5bb093a120a94bc6c52282430c23152958de61b34949d1ed04ba08e418a8236a5230fe4176528f8082136c04a528d8db208da945c06703620242944c03f04654a1e03584d5012920ae03592009003200441552858082138404a4b35875a0e9c1bc8b34a50704f420d866720d14a0601c86bb0e0a234486590ff08c2450428382c1238148de01c8463044615dc91b51518dc2454229ac6e104ee0912297c52f0c7a14d2931c0f124fe479400c9262a1231bac03182fb0a72424293fc6eb00c649f607891ef048945e618b86f921bd3e0618b8f80a17742ec8bc459b8dbe234446790cb228644f42aa84808b23166c2c8522380c2488a93dc3c9087949e619a8368a4130aec35851d5a3aa482293bc5a708f11c7638e80a5057d49d613688bca4e7142c89e5271886a100a937cb0902b62ffa8efc05f23bd49b601d8090a4d71bdc86852698cba16aa897c05b225d45468a89206a4cf10ec932c67b2101498e1ba8188a2f300cc8bc52618d82) (ReplayFast.packedGroup 6 0x2c6ca2081cb18c6192c638845318ce513c0238c7a98cf51040e58c630c9631c464c81d903b631ec8848c731dce336465d8cb50d76319a63dd0b9196e31b607d8c6c98e71b4497a4c71993251dc00391688c97318c0e594411932192c003807128c631ca325cc630c962c6e58d8c61217231c2630c74f19312c6e64c874f1975192e63086b918c6072ca208079195a10041fd831b0c9632c465d8cc100aa31a4021804518fa0aa48e38cbd099643bca378b1a98d3518c64c464ba17203ec634864b18cf01544714c6198c6072c229944100ee513c0218c8d01f6504c6308453289e011437f80770d7232b407d864b190a1b7446888d3247243fc3f6857d18f6020485c8c7e98c3114ca278045008601dca0a8c6118ce31ce65d8c7181f631c2633ccad193207542919417019e0b04633805101f6471c65e4c6798ce4a5c6394c6198fa03ec6304c85a43e192a63fc05121ee31c2325c64b0c8a18fc324943498f7321463bc12b0445318e6318007020e03f48764c6398c6510463b8c9903aa076c08380c91946430c6544c77a2d25102631c1cb08a6510403c8c9903aa076c012802d005600a4a27859b0da2149c292847901a213141718cab28d631ea2cdcca718fe1b4ca3282e304760d7c15541cba88201e464c8c770396166c012802d005600a463185511912149c6484c8983aa076c06882e3194e31ec368852508f2167c2794c63993207540ed947701a20b8c7738ca718f61b4423c94210b4e32bc655459b995a32640ea81db18c6041c06594630192322416082e31102166c7734c898a0e51c4a3b4c63993232b400380431912440c2838c63219651c40839476991301140218007195a0b0463190ff11363222631ccb303b2075c3f58885010203ec0c78c930dbe120c2da90b9030a31840c88c629967076c0eb805700aa0144659510383aa033a0e5c1cb197132a628385230a4e32ec89e8cb6994732b464c82c105c6226c65141cb80ae32640ea81db28ea32b464c81d503b6072c06594630192141c2938cbb05820b8c65b913d194622042cdc7dd1135072e36f80b1195a072c0ea8047008a508c65b8ca30b36033c160889b104a20b48a1887f0902120c23084f90cd61554974459b808e32dc36f8cad1932148c65d859b23c131dea208c9918ee32e4660805719a200946544cd183aa076ca2c80ca99531b7c0588cad1932072c0ea8047008a508c65b8ca3245232ec29180cf0582226c412882d228621fc6684c779932192c322863f0c9203ec0838ca9220631dc66c947328c5502644d91450901440e36f8cad19320754881947722d2033c0128047008a0b0465386bb2811440e36f8057016232b40e5802d243e234446790cb2286334624084830a8214f49744ca9995a32640ea8cd1199a148ca319455019e00940228cc5058232a490f9103113551de2918527198d51d6012802d005632dc651852705c60342a39c007217151c635c846091831bac4604cbf997e12cc65b546f860231aa656cc9904c651b4a38946f195a32fc1418ca2995b0a2413d8caca8e351b4a2d82632882310c627946504fa30faa37d44128cb0114a32546d87f619143a687d0994332846588ca304d2310aa35c5a7195f1ecc657546982ee070aa33c1ab0121519636982e3046d47ae37791eaa8c7148c8b4546189920252a2fc6450fa5516ea2d945d80765102a2dc1d503b651048b494598e66032243ec87d244904be361834f025d134614f84d0a85b1b54a165457a10e4502a2ac0470a4245a2a29c40107ea07540ed80cb019e0114174545189361202a27c1d903b6085403b8022a89b00ec065544b8c3e185424451f1a3e243caa24c00701e5511e35a82770e09235603290b8919b235446654458a1e2d6aa21c1990b761f52a20d43d191a315c07b810118ca019461e543d991a315c07b943e89fb00e4362943d09f950fe85c8c64a83f1b4402084db283d50f68618460a8774c0435d92a0a873127c2558cc4962702d4589543789924c3aa1ad0b918ed50b626b942ca7b701249ed542f892621d4a1a84bb0966129ca175435989212646235433a86612cc25c8cc6a867312c2558c46a86316743d68c52a1df10041fd81db03ae03cc8778372a1ef01440298c7321ee318aa17ccc9282e3312a16c59d08e150ae1cb82aca8531a9c39a542780c6238a980c27d2601509602b8482a8471ae435d8cb7009a328aa10c6d109ae507e28f8474a83b09cc0d08080a837253c059891aa3e307640ed91f09d733ae4110541994c202d45bf5417899621d2a09d0b918c131d685c8c749d7320b43f68eb8996731bca098cb2a82b076c0eb9413862e03ca652c8d910fe118242ad0ff10a932160ec81d7031e066c0c88ca5190a0e5c0c151f380a606448f954118de60972a07c64507f61f42a06c70f09dd3286650826504f63102650cca104de30faa05c27d28134a8444d540782ba07e2984c6ff00ee4c22a02c24d049e4342a01c0b903c9500612583cb05554ffe395872f0d614ff638d864ca7f7085c10a8318a7f31994055864ca7ef05ec0bf8022a7eb15ac30785aaa7b70d9c9ed53f388a211542954111865201ec08853f1886619e40c08208a7df1a8434a8780840f19e40b88206a7db15249f5c7e1116d4fa633c817104110f96219817d04090b66194807f02210b4e16c83e505a5))) (q (q (ReplayFast.packedGroup 6 0x2a415f536581ba19bc0fe535b88ce18742d753518cf610ec3e9534f8f1e1ac265ac66519694d2e125808f05554c7e05b93198aaa4e6293bc72724ed4ba63a492e8a5f318749e852e98e1e1d5a96ec66d03f94b3606d92c582b607da3a5c74b25b14a9e39b80d2a54b10cc201529f883643b294cc1630cda07ea94bc65b27c94a363a187548edb1db44655277816e0b52930c893108d497609e841b03e5496e20d9068a4b3023c11282ac8e8f0acc1744111816e04423a1c7430e8e1ac2663ccc5198d0e2e24c838aa4af1b84a23524b83aa4fe291bc45527a548be02a941c9d7300c475c51c7895e471a914c039253d467636f92cca17712ac85d515189564542130c009233901de03b8260a40f015ca2851f1886a4ee28d4c56b27cd469e3369406a323106c9b3518788124d428b0c41926c9452e13e92f883a700dc95241d180b6496208bc1d1022d02860e980a0997f103465f4c7b882231ea620c06b1881452601c92dca27b018c98c510989624522881c03724c143de0d693aca1df103c9cd50ed8cca4d2a861c04b24b90d6e022835aa12309c4903506f88a646a2809c42d22153df62a286e305fa1c4c39f4e65a0261e6c3d487a72021336620b81ee98a71b4c6294c398daa30e266bc453289d3356026928c99a3138492b4ccf80ee41ba666c04d2321331e33d80d32626422c37a8796998b10b49f44cc1a74a0b3a65fc659280532f633a861b0d0932e6880852505cd32d683481f101460522659c25100ca0aa2658c653025210440f14caf8496461a655c673234d32a632f855f0d0131c632c8c70994f10749c3424f849e1d1c85b4447888e07ea3f9c1fd0fe6043a651c66d02ba07ea644c431263d321e27c86510c6d32160b784330741320618d831f01464d6a63fc419269e0daa63dc65b03c931ce21d842f08722e9c5758c0d180e44ac40d87fd18f6193c330865f18e531ee217843b15d610e45d38c072256207c3f087fb0cde03bc606867301b610d45f683ef0d0a1a1c2a893a7180a13e42a68c6118f6043417d8e09073e37dc0b1815b181618545104c7d8aa2043263dc0b1016a07c45464c73951a30142088c71816a0792637c7230e6e1d62634c4390e921f32630c66f0f9e1f2c210873726ae07f262ac43b0409314e02282e30475314614891e8871700b435c86df071602043f587e92196450c23185f928490e2e36f802d0d72181c300924b08c50e261c583e70711312e33790e703f1098637f90d10cf209841044c498cd6159c9f685c68a6b015429a4c41899e214a170c6d305c208da61dd0cb21fe48da61cc04b24ed30de270921492df00e436284629193019c08c81ab03111b9e30486011859192e73287ad1cbd19160ec81db0c950fee00390f2839748bc122402f839631ec0178c4b1886191407f8c36805f3264322840107f600bc3a7831e805f32643a988c9042a1b9c0e58c7b0c8a30dc0178c4d188651046568c99189e318462882fd0dba25bc6248453289e31cc0218c47187212bc7be496f83b2076c23d84a30a8a25bc5d98023008e13c2464c1cb18f6191461b802f189a32b464c8c4100b630ec6248c53189e128c464874f18a1314e3a98c9898773104a208c4318e61d3c6238c5110761d4c627483b8d7212bc47146e7a882326400394628c8b510464c90b9000e518c0e58c7b217201c4624802f189a01b461d806f18821bac32286490bd6013c6218cad1896127484892990dce31444458c5510761bd48f2837521fa1ebc6294c6387a60a9262dcc5b199e33342548cc498b7316c664849d198d316e24b849519a926ae362803918f900be4d5802f00d6134ca2e91f0987f056c6414b1b812602540de82a6935f001c87c49ab839630f2017c1cb187a2c6c61f8c9928ba31a4017943d0a4a316c6498c95135614eca1f49ab83b2076c4d589af0045316ea1c8ccd0932331a017cc69163630fc0328c7f005e333407f8c6e805f01946328cad187e2c6c6348c7f00d2019c027945d193207540ed802f288203fc29280c9019631c466382c10a0e3b9c35c8c62805f112c6568c990932127c6638cb5190e1b448a585250422481c2cf8c5b106600bc6404c7f87f601a420080650632075c65c8cbb18d6127c29d8bb301b62be2634d45d18d12c6e58d8c9698c700e46314c7da4c20d3c9534c3f89262c6c0e58c99187e31eca208c431892313c620806318fa51543a78c4724b6314263ec1cb18f62c6c6279441193213bc36880470a4e50c423c4c7ba8b6326261fcc99187e01a4a1e803b19a130fe2498b1b039632b464c81d52882312462786df18f651542918cd1188e033c02291e1058230fc46890ff18e931ee6278c490dbe08542498cad193207640ea81db09de312c22886d1008e149c011847901a2013c037859f05820b8c61b8c39187e14ec01a940898eb00e4362914098d331a4a204c7183aa076c17180c898db01bc8b34c67802e4582631c461218645020e5c1cb163751b464c459b8d8a4b120e5c079193251040e584930a4a32fc2cd84a7096650cc6628c69000e50bc8778c6c8b37072ca208c990926149465f8ccb095a335ca3180070b35192e10980450045072e0e58c968b3703ec63a41cba88201e464c81d503b6072c2298c630c960094016802b0052513ca3b859b01a231cc1718ee68c97318ca20864b18e2) (ReplayFast.packedGroup 6 0x4d2c5a1947d15ea19b411b822b0483037460d4237866a075420d813d23220da436b9209046e4474022946e84572bd45be8329081e2a5c0599297101a204c40c87fb108a07f40fc810907d2056403c82cf037e09fc0a0946282df0cd48f88c21086a2df44d089a517620c9444982b1182a05bc57a80db084e19b40fe881b103e1ff4426929706062a5c11e81d5083604f433383a108060da40f993c302e605a4052822b004505be5d882b1064a0cd4642816f250608f462a8a9701aa4a5c4068849254e0c1a0e2d0b90e322f445f98b7d183609045d8909b15ea0374337842503fa206c40f87fd112e1fec94b931f152e305420d813d0cce07cc0e2855d0e1e023c97482ab0a4e13d427786172809071620d813d0cce07cc05e80c301622df44d089a516864f0c19483b5065a0cdc0849383004601e461081750c2e0712120c9a3133e224c60a80a125062a5a050c0df08460ac4192840f039a196c05988e5252e2034409884910da1fec422830306120cc4199810905aa0b3c37282410e7214dc392802b01421a4a85cc71917a249645a190b928ba2ec41939484a5bb036c21392dca90b2ec419a84191836037ca42948781de382aa42c43503ae32140b7840318aa0ad403780eca1731c6485c8bd0a8db08fc77a50b998362fcc92c8b43076a521c57a80dd290a10e43a482b328da505c9bb911d217219dc84b8c21065a4e0aa42cbf315ea306c06e8b43076a5212a43c67b0876521c3a4946d2239521e21d867b17e649645a183b517625156193823f01a651547c7548581de3832a41d41327655206117916aa827420405193ac85df10ec33d947901a61d143a08419087619ec0eb9081275a504c05184190e6208c4177547f80e60972a3ec67b211551ee08181a6a8f3420405493aca8ef1dec1b648958562225494b54759092203209bc137028e008aa39c77b06dd51be31c81f2a8db0acc85b86fd287249663879258a8d719bc89654639b26462c706534b8e1e4d2a9e1c41b232204f40f9836901864f0aa2fc4670a5d517619a874908720acc84b941726ee42e298fc6570e4e4c7aa2dc5012759231611282a7055a021c4625459918a01bc9325455a2f22314039820ca8a302c463d471d87fa0fcc200871ca88f28fc0b189ea81cb039401150a78412429c0c4542f943e300c0ae8ae8a73f0c5c932535b8cae196c5544c51866e008a38ccbd118a21c649cf8b7d17620c949ad539f97622df415883250e6e306c06f882115ea075c3a28741112630542ae82bf0e5e4d3e385875c904344ac2138820857f2df45d88325056226844d2867b08764c4c15f88ef152e2fcc94b8423112b4e7c4064893864a0ac420786570e4e02dc93b8847112650ba38ccb7d081e511c39187190e561cbc3a4855d134226949e780d318d21d6c60d86690cee2bd4477870f0e0e03746108bf307ba43f40b1934f03f2307c40d876f0ca623d43e24719a88e2df460a8657016e225438c542fa632306a38cc7490e31225639187490aa251449e780d31836225444c86690cee2bd406e84f9103222742a48c21039e50bc0fc54478e922df4a238c150aba1d62a23c6570e4e511aa28c5510a26513e27c8c1aa88f02dc3a487550eb2034c387855118362bd45a180dd09f20ca40868513112e1fda876c41b21da09849d643398cce07ca15fc41b0cce42bc85286b106721d9420182bf0c994d6e06993eca69f05149ad48ef8f264d3a38cc7190e1e1d6a38cc4390e921d6c363870701a631a439a88ef0e3250e618d9439063d0afe27f8501057d482621c87930f1e1c768579209080502b638e82bf015a14c2a1fc70f0ea947a603791e8a87301bc8f6543383e241a4021917c91df10e447783990f1e0c6c15c82bb18ce03aa84dc74901a531466288733182a195c84d53f997622d0c1938e0b16862ec45f993bb229708fc1938ef2a1371ccc60a8c1b0aaa13e439193f901a62bd484d80dd282e2ec4895881b112e144c8a587530e1e38bc1938b42a29713e457a80dd0cde1554895881f0fc215342498e0b064e2d0c1128e072296385a9fcc733182a306c2aa84f90e6e1d245d880df27f22bd4895866f26ad4fe63a287490e4600bc398872d0832504a9f3c23f1c1131466288bb10832306c06f943927ce2bd4077912b0cde207c3f0943f07861c3c1e8822517e61d5c51582e92866056c70583f91bee0bec0c38e090cee4fe2a1fcbb101be2d0c1938e0aa87331445d88c1b01be1cdc9f38af501de44ac337881f0fc250cc7058327168650d6387875ca86715442ae854d09f230529f3cc5127cd50c611282a8a85f16fc4385423a26e364478480f91c1544e689c917f215150760818d90a82f10e486a509b81de10e4159909b26ee459aa0ac0a32151504e33d843b21024eb4857801d01521ac4a04c3390805501e34c86950f2d500e20190af056e1ac29f6c0ef27d94fe603988c4a7db382c9e8d3d1177e037456b53e7883219ec21d9081275a02a405182eca7a708c417553d181b6037c58553b9856a03b29d6c209210201b40764c51883210e43a482b3216e4ddc174835718a2517c84b53a589f2037c2aa866b0a9945d60329174a73700640c453998eca1ac29c3c06518a946d668b82591de513ae27a91b509d509660348258a1370acc20c802f21360b9a182c3eb060914ae233852aa6cf)) (q (ReplayFast.packedGroup 6 0x425218ac0652271094e95a8c7f13422694129936704aa0c529b3c2530e92094c95a936705660c7c03787cd22ce1bf48549438a6cf4e7c06952b584a61d2485b52a7a6ca306a85ac4991aad0bbe19a83a084a7094c1d6834318fe2ec41778af5084e42d41e883c314562fcc0ad92cd103a1c644058c0d00fa18240d351f1903a01f430491579016069a85ac2ef18fe094c5d88b43064e2bd406d841927f232347058335078a100c5159157216946d63138d3ea2eb019c9c343218f0e0c828a5c327047e34c2791c8ff0f893c4616d84028e73351c3e18d428b4708240369080828f10640a380c103d510f6048926d007a07aa1f2cef31c160c04788437b85f63d72178d2a700ce060a129c419087a26944d08bb11e460f94112837b066a0944129916106d2452c15686c90b462bd489c80db19de3194705810105e2100c6b686b100861d848b281190749168e19a9161044a10641b4843d134a0d0c9f887391842168c51586011a4201f4a4b514b87ca10641bd8f2304a210f45d8829b22962bd489c80db1c2e1eec706514b844a106419a836922c210f44d293f118421ce451585a30c023d243dd8f1c8e73075c19a81330e710dee1f282251e46106421e8bb1219e0dec15686f321be01bc039820515ea036c6778e0b1c2204040838d6d1c264bb43878e0f093630321bdc419087a2fcc1f282251e462ec44d089a500d20dec515914b15ea44e406d815b1bee4a9c0c1514ba29608148c093b92151452e8ba822508324a9ca478679229642028bac225083200f401d9404a2974fdc8b2941486f73c8c034946307ca0a6c8678419087a2fcc5d8808f181a4b6457a913901b6384470f8e171c1a0dec2518df7036638521f2cf23083210f45d889a516860c9c7818c8d22960cd42019175074a1bf412e806f07ca382c06d8af4a2eb3c0c8a5833500e609743798f0d05020a2c7708d17045e4ad49b3514b847a096c8da86f305163c32791c419087a2ec44d089a52296089415282a71e462fcc19a83a3074245841b486ef254e019c3b086c9007a008c35881db05e13c8e20c843d1762452c11282a7054a45d451583b71e063bd417c82fb1c1a3c8c3a6870f00ca47c4a2ac03b012545d620c843d1762452c11282a7054a26940448083011e30348ba8af52272036c7058e091c1a0bec1bc8e1b1bee1d349539454a2eb2ec49f48c210586306c06f855708fa384479b875322e9452e20c843d134a2d0c193914b1e0632347798bf304e60cd41d08d1700ce4d9c0b48738a9431bf4037825ca93f019404a800901d152768dc80670121526e2ba864c9a0b31ec83581089a0334143e18d00a7772d0c5f9825927760ed467a949980fe525e0508c0ca6cf10640338091045e4d9aa4ac06f00e637daa49c7370fa1524603e8c0ca91f019c0c4548d876e28aaa45c03b05cd31fe20c8442862b0c5407281db005e51040118723018a514a39cc41908061ce40a09164846308c463f5489a6f64f043e6548584ae0c6aa41c06923d951be6e38d3f01ea38c2a36c0110195518e034917aa12f10dc84b509d8bf64272a2ec159041951660ad8386a8ab45941745405a1520ff41b453df80fa18240d453c380f601f45a4538b8aae043a9b3c03d06d14ba603d807f14654b6633d843b28b14a9e19b811906d149661fe8370a11f19ec06993130412420439b878702b20354847520982e2070a395c72b25b147c611282eaa3571ccc17542d98ab20b628c8d15518e144768aa9364a1bb1d049b350b9811e158a764c63b0bd5368621d867b29053216032806d038131460da8208933f4f8c18d82b901d5231610c8c50901f18e49c542f1856e100a0b6c16d05e11f8e03280948673031c19c47398832100c1b4822f22c91c962ab880f103d1a4e08687e3108d14de2ab847d0a910e160e481c300ce0252198c6110ad646aa17fc07f0e060a3a15fc3eb05fe0e120e2c42703f905be9418c1481cb076419b9096815b039c07240a18e322f440b78a2b038a2df405080ad15ea306c19a80dd0cde0afc40d87fd112e22a494b931f152e3054333929f24b6307c09286530ede4f7c196d13118410afe21a81f9234e05646108795074908ae2b39124815b426c5be8bb1112630542ae81d7086a0cd460d80df04561cdc3a08745065a106c3338403015a1cbc15f432d96fa2ec4192867b086a2a5c05994131b2108ae5be8bb11126305433d81d7086a4d448768bb11836037c1928a970cb602cc47282092826368429c84911b2d02865e8871902de07145be80a1065a1d245f98af5084a28ac0ad8c1b01ba08ac0fb881b0ffa225c94b931f152e305420d86670aba07c48b3807100da3afc76085391d910cb657a8bb101b603bc11540a18cf64f5c5be8bb11126305421d867b03ae267c4d18bf3183602848768a96838b0714a2e8bb1065a2bd406d80ef066a10645158e0d077e2d0c387822522c2385c1b487bf0f52385470f87950b450cb619a84350832075c201867b28ba51e20e2ca2b17e6071421c82b326ee0edc84d8af502b6323c75d90dd212d07165158bb1038a2bd406d822b065a1c3c1129139054e01a4156432d97622fcc5a193bb076651b2115ca2b17e60edc70641c5838a10ec33d870f118907165f98a2b076e2ec421d867b28aa2d0a0b7c9a50e322f4485c81c5066a47c4610816f0e92) (q (ReplayFast.packedGroup 6 0x4fee00d801527f5544e77f82f50fe1544611482eaaa1f08a4153550d881253ac0f1550b8036005407455098032004c0765507875e0e1a99ec423267942fe85f9186aa0b1e548e6550380860532a80cbd107622fcaa7fc33d07450d461978350a9fb092c21890b6a9f7133c04954f99b263c6c0828f02a9ef15f491454f58ee2341219fc33f080553ce00c800b019553c605482ec955f04ac55754ef8426085415354ed89f215542a654eb825a41e2a74c7490635539e40d87fd03bd53961f982d8a9c71574a1a54e181ba469aa6fc0ef1ad953762149390a9b704b43b98352a9b31c3c233861d09e951b6219946c87db21741f654d7868e0b3aa69c73729731c8c3aa5159884a218c40c838303ee08f406a8318a27344e440850dd80864562657c33b195d0c4618890dca9670f1c04d434587d60d1416754a38086462aa4cc2e9008a0fa6366823886170ca49dd430786160fa418354918d9a0baaa2fc55d28bd44ce869864722654f3e364925283c7102432a812d03c54f0e01e814ca533109494c53818d2a1df2953d3c126f61f4a8c2c1630cda0e1c9c081faa27f1b243be5079a17e0d4a791c00b00260242682c65b08223c8c63d4c6d808a4af24cfc4cf0bd51f6e22b84510b511c9607e8d168e331ee46cd44218f76367216cc31f18da0c6a129c011000e0332120c01d001e032211bd4a322cd0286392909b014105ce33185330c8e16c2050c42105b20d0c05083c507861c649e180992262189ca598d208143108439282d908620cd41a181730e92028411b824b195e0e8c18d94c90fb61e541f982bb030a46140108da111dd08de04c92a729a905ce210872505b210c419a8af50e9208dc6578173133d08de1a187250e9226941298b7d29962d0c11b9499152e02cc1208d0488431c9416c843120f10b66a5c8bf308424a7ca5c93cf06860b6438c913f15e930aea4886090c0e30aaa48ca3d0c0628ca89fc629145652440ad8c1f0c0e348489f8ec285b34a7ca5c93cf04a60d0c1e8928327662df45a18c1f182a02c43b790ef11f61fec16c87191819108621094b988264d1c392548da972345a9e7d3cf29a60d0c0508bf308424a7c314948d1e3a28ac3048c0c88432bd42108a96a9ab4ba468c513fa37244fa9e7d4d315ea1c943a48421152e424c31c93ce88432fcc129842116f9534e392841322c510862109296a9a30ae405e923ca997532c5be507d86360c7415c907ca99f057c0ad8b0ea99b1a9c34f8796a1a7119c86954cb86522d0aa64c217042a0c6a4cfc24b133d1f6e12a87db00da0c729fdc0eb27f5531e0be8179004553167b980730631530e2129364a96f010c022836e9ee70c7c18c86f923d91c961298725296e3dcc1e083c3078a0d0c9e18d170e3202627b9c25329763dcc39294b706861c649f6867b0876168c9d680090126524468b54c18cc6441aa5fc43b282552f600380eca7871c64974d2e9278627c2a5dc42f243952e6936803b002203227b9c72507a23dcaa5bd39f079a52baa5ac6071869517606a945ca96728ac3008c20a32b207489cc80b034943b61b68da122761dea6d0c3690dae0db2472c5550ab230a2392d4b304a62df45d888e503aa0d0c05091391126303460a87251b4219ec21d90ec8e4b199c12994af083607c457a8bb10162306c392912a85ab103c16a91950f894a9619a92a4a95f52bc5d8416fa92a05baa59c8e508364e72169c0b70e4e0b4aa58c2b1292952be1928b7ca95b01b40c154ab80ca0242a54c66b113a228ca53c54d0c6a1722472d415152e50544725491a92228aaa52d17f2947001c8c548e584a60d0c5d88b7d0cb60c940508c0d227223942ab8c1aa9431e5c9a8549f9022202c0d15497877e069aa4ac40f21de465493b546d8cf20604106541588264e72a02c7890ace17e40b185c8a7f310b48584f9985023e62791c8171e454eee0598d0485df0cd417794a107491cae3a0872aa23b109488e539fa73e4ee61928327162d4e7e590832916c104362aa80df0219111e3c485670cda111a210c4250841202640481a8a6cf19549b35387a4da00eca3653739e1a1ee47854f73976244e49fc4d2b9a563dcc9b98d409a5734ac13b82831ec120f641e8b42a6cf04a40f152cd80ca01a418c52b582e61f6a953cb43077e28aa8f8c0db290d455e5a1832717613c461e6809a86af10641ab8f109a5734ac1358d30a12b1064117948a907b0ed41df8a1e851b19e40bf820c83c302d40f0425384a610e41464421901a206495340af8c8602ec05742f1882231c2146c25308420d0c217843b086a2ec457a8bf305e20eb438c8c0d051a0f4451592cd02b647c218ad15710390a36129842f1686094c2178bb1086a2fcc11f834329320c9c1788719181a0eb421d8af501b61084381828d107a2064424886303fa0c2c18186690e6e0afc3c387ca85e3094c2178bb108762bd406d843517e60fdc20c834305e24eec112916106d21dac84a8a2b02b6525486d80ef1bed0bc6129842f176210ec57a80db086a2fcc1fb8419256a08948b083690ed64254515815b044a1064152831505e237da84ac253085e0fe420c8145027a425460f8a97102e194c20888ff0f8a1c8c17452b584a610bc5d8843517e62d0c11f8343293210ec57a80db01423454a4f8e08a273037c60d5095824a04f454b8c7f8822) (ReplayFast.packedGroup 6 0x1d7e034803f0526025227dc4fb0082365227dc0690126186c2398d9486670104049861b08e509de0349179062e03bc9aa92ce83c3157c06787510e9e15846bd92391b9236cc6e581e1094e12cc25d8dc31b82371c37b887509121834003847283c3316439b81e11b861bdc43a848900224484adc87b91b8d078613b86e100aa495c46780f1048e450c46886b5039608442a8844b2032457c33584230d6a037c0f082b106122144426863509f6232c3e183330f161d7a91ccd7b0abe033c3a8874f0ac2154439b923900ae56ecadf82890dbe03ec6cf8d8f0d6a495c0e588cf064a450c5c081e122bd570640b82f0ab7f157c3a895bd819e3672addc4a71b3956e633f85d4ab6f1b5483f52398abe033c2b080fb1b2e4c3c6b64d7b8abe033c2b090e11b2e157c0678d910ac2157c3a78751019e35ec6ce84a70dbe015c2a8873701f648e46cf86b50e0a233c8a19233284a07841928d6d0ac20c5c04d8ba6a473367c07d84a70dbe015c39b86b50e0a233c8a19233284a0784adb82911f0235b20f0c66b16fe298427c865929da073444f87fd112e1ffc0f085110ace48e2adbc2c9064a35bc8bc83171f020f1c5d34d7b84c63e04adb8d7b01f63722adbc2891b2156d62af80cf19bd56ce9cd93acab63105c0f54481892a142c35e848100021182ad7c6f10e21072e37081caab5b04a489c9366ab571ccc3ac55a98cea10b410455a7805a1af4231552d859209eca964c6d86c231b22d9c067007a16ca413c82725b517962f29352ab4b018c17d91cf106320c419555a380ca024a2e7d2210b9d4c562119314a2bf1bac8af4ca58a1e00cc6529212ab4300e496d4f799dce401c74ac34f1d293dde7bb84971ef1567e69c84971a75567601e8f66a0ff1974306907e83f731fc8aa81faab3710e43e655998de212229abc0e326ad565eacb84b3094e3eea11ac233046a001c34a91eca80b19b4a0241e18cb2078297cc66525f14d2e1e5934a8717015c1c5515184e24542130c1d504c1550e2129542995f0f2c657474b85761d2a65ec65d19791006200802f0e460fd4176559380563b9a0b0c06302c1498e0369262a5df00e49774c81a9923202660c40719812cd60ac8b3490071124401433f83b20cfa118c6c9046135466a884ab1ac93f8e7d58e271cc60bec7184fab9f563f8c7cb44798daa11e20e2c0db0389559e0088007019154dea9b956719de04046b6546fa8de5126ac98cfd020235e2392c725289233bc0838e12857b0af439055979f82126c7e75583ab023544ac18d64ab2b350469c84991a7555feabf85b0ab2703dc07d8ce8ab23191c31e85acab1f02dc992558d8032002c066558b823a053aac2c2132b09520620c82e929020bb2a5bd4b722d5562605484029de7345c78682771de5561e2599024a54b075c9524137826e41a2ac0d581205a126c81f5585842e0ba2ac1c4991ab1560625384b32039352e365847699c7338c69b81051a955076ab0941ca8531a64a14436b883623141b6836b042604daabfd10106dd55f605a8a40aaf725a41928962aaf30cd421a83a0aaef1a74355873486ff1b4c1bf54498e4a03ec07f8d1ea68b0024a2445998b324d12abacb39064e2e9aab9d3510876486410454038832500aab8c6d108e155be1fb83ef06e155ae01e8370a9ff10d43c794feaacf03ec07b8cde81f3559c07c956b1b3155b60b18b9eaad703d468f40f981f203f466f556980d600fc04a55679c2635b40818cee8e4b382c3928f08948b02dc0598a44aacb00fc3f15271866a49c2ab1d40710c10d7e0e0835f038d5586aaf8d990202347aaafc105020e337aaaec3fd07e60dc2a0ecf09283a345aaadc48f2ab31a842ba55578d9a494aaaac76f1a09554e1928bae9dfb0bf417c8efc96b32b141928ace96232d64193832516212d665ac832916313eae17e82f91f553f8e1808fe2aaa31a8434a877aaa9f2b3c1938ab6aa9b371c1668f70aa972adc1948ac4aa9309c489e547786da1d846d09476a73700449cd53258e4e103c992554783c64a668aa9298aa8b004c0038154aa8719b40b181feaa1b335447e91a30a5d46563b9950c994705748ca8ca2aa8302c4299553f9c2e1e8470f5391882e4e42a23d14d2a4950bea23942ea8b31094a2c553d876e069aa9dc7610efa1a5487e551f8ee2547a8d4c665235154b604088272281319ea858c670d61533e0368184a0131b4c11d4ed3a0123b4c2e18ff6873b0e7420154adaa5a52b2a23d4cf288d54e6197931585624c5209dc0c1027607aaa93c39b07b10e761ce9526aa6f364468b80f51c1554d601d916aa97b0024a5e553383620822a98c009000e03aa1a0c23900261a641a0552f807e0242a96c019002603a29ccd0a527321932633cc67003a03a2a95d14d068154a611a8eeaaa4f047ca92c767068146162129184a677102499d535f843a2d0a99dc65526750c1611f83b5060a4d7aa91c1cd039e2932a8ec66702765472657c169195d0ce620e8338a2b3056c8ac552181b61fca557c127155d439687294ec82e74ca447e91a3199a4c840b9551f8ede2fa2a8ec0c303d9546e69f8d41094634ea17ac2f5070554662b3845b0b05516e321945aa8b320744339458aa2f0ac420387f0a2df105c8b75459865e0ebca2c551589ca48121a4c40b0f890b4642187f106920b428c8d19126c9))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1415180f32a5a098c356874d209a473c41990ff25b6088c3c1904e8657565c07493092b021144812829b092a3e94375806305423dfca968263002e0074ae195bf104a49f472c40f39fde125480140e9ab2e5604131930908a256ecada82a105360a8c07980e91fde3e7c8068f7b2b86018c41280f1239e1d4480740e981e6560498495b5054256ecacb82630656018c37580e91f0e1d447c482fb0e7a473a074c0f32b2e0cac03186c32b6a56ecac082630d5a11443a880e9205e417c3628039239e20cc87f82230f070d0c89f40e9ab6a124c3a8959706561bac03180f32b024c2415095bb04c6005c0078451003a0b24ad28fb520622094adf80f11cc609148f288bd05e60dd476d809325f603a2195c0f326125604ada829b054256ec131801708a200747d18f651f520b24ae1882910ae0cac17987511f5603b471346c3ab024c24ada82a305361b0c7cf87b11f591b0e0799581261256d4add86c3106631d2361c2a30542098c22890ff0d863dec3d88f8a8d871e0c83086c30592570c10f834d1fdd418681795a120193ed68188f892b86417a63ad5970dd6018c07995b52b02098c00b801d239e09140e882f30ea2398c06980e88f0740ccae1906081e7560498495b50536565c1318f9700c61bac3c1882501e209141798017003a1d447d580d301e638c23c1c4512b024c24ada8fbf05423dc401c95bb1fc21af41518fb504c6124c34d8017001e1ab463a859b04424b6c11182c11d1a371c7f283430126090409f8782ab870b2463a55bf859209da470c6e311c156f631c9068ab771d4cadacf492b2e114424c8f2cab2f114c79c559584da3e92ac0c00f002e124c04a9308aa5b3f6424a8fbe9eff114c2288f7f1dcd52861638de8a04b528481284992091528624f84952059413682684952061519e7df849b1f9950b6ac084a5097612c480f53f38cee193299fc4970946354a997c47d132512162eb8484a6134c2499784a5092e114468d5335895e356a997d309265e114c22884b11e514cbe2298d1ca613114c2288f2d1e72126c69052fb8d461ab40b894a0a5cf197c9f948e180c60bec47091cea16b12cc85a52598832089492c90a8a5c30cd420c938ca5834b0417852cf886e0822960c0b5265d1f6e33187daa54302844c0525f8ce6429291cc58108c922d625986b91169463635f952c871b0e441c6514780d248326f6c0531bd943b6078914324be091a73ac6bb0e0937b6015819704fe02026f0c6bf21fe087c1a1877c9bbf3ba4785827b1a41374e20b93469b7b19d43424719ab2e565227ec50d09f916e635e87188aff15fc75f85bd1e8115fe2dd85b91d9515ee2bf8e750af63a022bfc57f0afa3cca6dbc5ab26fa16b26d6c6bf1b5936d635d827d233936be01c84629b5b0b2413c914099af013466b93089b5316d49314da7837a025a6bcc06728cd14ee02e853b24651c66019871891930dd42da88c8916b234446788d32196450c3f686df005a479c6bc9425240e11842b3866b09f2194445a4d8b80ae00a40cd80809b0301249704d7b8372026255acab501ba2cca6bcc053032e150a62fc36718a5317635c84b323cd2e063cd8f5a91ab451c51048cba31a457a428c6e100aa233c46980f122861fb48f2848302be150a38cc50f08c1150e25992fa8a7f176c920433389a64b0213bc6eb04ca07448438c7483c301a414b8094804b1d44012855f2b79009601281e12b6900962af80cf1b221d443a78561213209dc29f88d500ca0ccc01285431bca36f46ef806304e21ae40e582f301de19d438c867f10a1150e2a18719819e1c622a1c6b5019e009446a85510cfa19fc2a182711b2e214603292050dbe018c38281cb119e0bcc8a1927f01de457c0048019015616d43f1809316364b2c14e861b04120fdc1f790ed0c9a08ec34c85748a87033c2a18da72aca0a743dd8db4804b01941998851004a36e424c8db6804b232c0128d9690ab2154195402584e21ad40328499170220cc87f87ad0f7637846e981bd088a024c6d4802518b30b248a04b818dc209c4032954905e603b40048093259606f46c592c31ba5232e46584990946376a465cdd9095e378a199d101008211d4239928f0666024c36a865d054e06dc99f85ac90a3379424c84a31bbe0ccc6f4453f84ee158484c855f019e36443a7853f11962e0402084750daa21443d68df090a342645c0804108ea1b5488088510f5a36c25c0cd9709323652428d09904fa0b245c08db9212220cc87f8c751bb21ee44284b818932128c4288d9496ff00442824851808211d436a8851008211cc32e84750daa19f4199858d002244843d68c5f0c99232e6bb8499094635d46bc942d0f5a360229fc55f019e15842a8853f04fa1aec2a186e109f61c146be88d1059243fc5bf45438d7609f46de8db905921b7c9508b7e8a7f157c2b0853f1b7a35f46d784fb22021ae46ef453f8d6a14fc6dc8d7709f7016c27d453f9ada1ad402e8d8f09f709c417c81ca84ef158484c855f019e36443a782770ebe232c6cb8d8d0dbe033c2a8827d0d761c1446888cf219643fc8a18b7f059231746be805d2466120c29f854309f600e423192e7229113ee27d87b91bd12dfe5bf8a611702087c8a08c7509f219642048035266a1442465c7b91b2e126427d8ddb008211d436a88518f5a37b23c5c2c91b59) (ReplayFast.packedGroup 6 0x48863a487d29a9b4cfc6a6521b863e532405651ed8022001c06551b7a27231fa846c16307621e24212908c888f17e4223518f866a0f141b651858ca61ffa8b6cf271e3a1e9c78f51698a2218d42c24c7598ea31c22a7c66b0aae11f42a7504fa09e20328b2c4f90aaa1fec44c87e1021614442a4807908b211ec278510d8c06116c328858aa1d71b24430509d882e198493d909d20d143963c8878d0d614296a47800b25954276ad48fff20250b461688348a10719cc21787cea0c302c4839505f8cee1f2a827c819225541369ab912aa06319849b8425d8caa04b412e5025805609a402a9457048d403e04580850045403613791ce9fff028c021800e9ffb0f7c7814daf856642dc1f782e898ef00d486590ff18ee36ba77ec1911df93ede038848a8213042483581e49f6b49c43cb47178e2e3eb60538504801f003c8414137801e04da1b5c00f06d53eae0079402918b003c4624fa3801e531a0b6c00f02d902b600780ac8e3b003c38e48ef801e23ba7d0c00f272d32d60078cb49903003c6404ca7801e329a7cfc00f27291d0e00787429f3b003c9464f99801e4fda0a1c00f02853e3e00793fe8293003c0a44f8b801e4592358c00f0d61008e00780229f130a7caab4f7fa1e61a7c2824f7b80d6486a7bbc0492529267601f899c90fb21f49854f638b3e44327b0c04108e53bf60158053010130ee08c81ab007a30ea77dc0690536483a779c6f30536520a76dc093007a07ca747c2971b4d3a2e36f8e749d131af401c82c928153a1601e80670356024a736c56b0c1a16a26f0c00f05da0ba405190ea83cf104405c81e6994b0b246f0436987fa0fcc1b44c579d7634640c88e72938f27b41de8b24936f17ec5ab4645801e1914a1e4999801646da4c9cef31326348c1378efa93270a241388d14931f04f49c649878b863ce2495c6730f95249e21a87d08d37035434d4857885642da354cf011eba0c0470f469b9dfa0f92296c42d26d11156214936888a33d8c228827904fa09947d04451930e099c7cc4241885e1f32068c6bd1949007639a8754802f127c25c8d4c801f005c42b8017001e157c973873308a2115432f82410a59003e0078017125619fc33e89992149003e4939173124e1aa434d800f003a034439a80171256026c3ae91b12839259e0759422924f003c00e898f124e032c05a8017132615544b349a5a44242724c3cf8f04d63eda4c0c0e312e719bc872912a92cf24ac6cc867f0cfa315c852495b894e353a49bd3670252202248bc439138d217e33d843b27ae4eb2410d313231e31523edc6770bd51ab606f94ec8d470e6c04d4457824e0692229c42f08050fb62139520864719543b990a084bb078c9b78586802f005c4d2423b8562038c41040e986523b8200bc017275624da010c57b1cf5005e11d84150136245c0ee869b08a600840078451002e05540a681b703760f4c07486ad047226dc3ed84f109da1d4c8b64017813639b448b8981002e261c1978322802f260422b86a30d36005c00783c712b608e412e87710d5a3a3c74582651d110c8e04d83ad122e2604204845706461dc41a9432390be41c422b8c7e8477026c1d68e6d12e6245c4c0840903ba073422b8967056208ec1e38987065e108c3b883ed06a508ee34d800f0476259c4b9898108ae1a8c010801712b6097410e83231ec23a1411f814d0792261a736c42b122e1a6c00793630136110c4b3823b07e639b421586a307a60f243a494389cdb245c4c081dd08ae0084007814d1cda39c416382c929e9271e3a4831e922f0d0c95044579db6245c092845108ae3ddc49b92a1068604ac4e386650b621ab634d86ad0ef93dde76d8917024e4a827b7c43b27d13dae79485c31e693b6e76d89a49ecb0cbc1d8878923093b6e76d809b0d461a6c00b800f0d5a06f41e783c907a626043be895b23da08e43b88d2f043a45cc4b34d2f9eea3dac1378d2e9db73b6c9d589a49db724dc092869b0d5a114495080a1025a271c3be85ae98eb53b444e880c936703b4933492b925626a62b0868892571a24495855f1332497a495c69b01d219744d9876f0d5a1dec32f89a90cc224ac007801d019602d46d1499d854208e24ccc017001e45a4a1e485783aa198492f432b8afe3b0a079c6710bd503a600b800f09264c2404980f301d231d404d40e981d2003c00b84932612025407983d30f7a0caa079c9a501d203cc32e8603133103ce07986850ce24cbc4ce48559fa23dbc1668dc281e73b6c079885718ea1a6c98486a301d2124c22984510e221d4c3a8826305420a6c3de8f771f3a3ec47fe8fff0592570c17d88549db7215c63a80e908a611443de8fea90af03a4228845310ae1ee480f4857a612124c00b800f0126114c07484af10ae3b6c7fd485781d212bc984849308a6005c00781b71d4e15f404a9309036e0f4c4cc885713493b6e3de80e898eb4c24151958098b719d462cc6610d09215e228845724d11e0e35f8c5886571144195849709463fc2195c45308a23fec2578fea81e703a40798453092e12a479b40f388a611440748f2b093a3ca2074c4512b2e03a4812958106564c2415180f308a6316c3c187b120661a6c356877b134a197492f4783ab024c24228959701d24094361c2a301350caeacb849501d20cac82593092b021144812829b1f4a018c1508f7f0072)) (q (ReplayFast.packedGroup 6 0x507c9768f5b1b4a088441280f1239e1d447ae424782c214d4694821f1e8e139c23d826506fa091c79382a30362026229ac1071e8e14d4464c1011b4914d6015816104ca14d441288c18f061db63a98f5a8a6b1bac03180f1048a07441798e1f014603bc93f806d23b505867ab876d0a6a34a408081608a6b3d5c3b686eb043e3d1c80685348edb3d5c3758265043608f424984a7093e12642518d291e8e3cd47a7853500822c6c9808065104a387c07881d08a6b3d5c10d823d1b4a058424984a70932128c6948f351e9e00ec2908b1b23da094c9818665083a167c83441619b4a1aec375806304ca32743b68d290056221407888c10a6a387c17980a301da01b476590ed02c20202442c6bb23b91db635d86eb04ca477439dc0f12592424470f421f8dd609948978e1f043e3d5c35d919d201a233c9648da4843f09948978e1f00ca04146d2803b2592209443d92ef1e6a138429292851eb60a8c35f878305923c9c01a821f1d060d349228f5e848f091c741859b255220944168f4f228621fc8af896f0b6a15dc0d98624848f1bac0318c3b1066221412388c922bd1706132921506fa019c965809501263d3c15181ab0e763c9a1becf4104ca0df415191b11e9e16fe2f7857f168d0df676586c504ca327479388bd249e0de441988cb219643fc2df85c112de4524ae1837d0aaa251239dd2a91d051206035821b047a30dc2648f57012a024c35d88e3054e06c402f8eca88bf1ed479340038a161c4c36e84ab0d72112429c873b090249cc8a4845f110a000c01b8ef10eda3a0c9838f5e8e7714e4389887b11b61cea910c7bf1e9d486e3dc8f4ea4131efc79351bd89d2451e0838d288c6f195c27c8636a267001c2455121814e145c89050b58ce6197438890af8c32158434050a788ea11dc84cc51d0a2a425e2c6864c86c30d8495e508f8016001c0c4507b807e4b42806c27d28753c3e33b8f0e8307198c0c14447884a111a0f3c65903cd0c8e09683229f37075c84b4f75806e48e27acc4a5267d3d4e25590b49e1f05dca824efb80aa40326bcc03d1af13bb621c92209cdb19747364e1b89d23bea6d8c297228d14ee24f853a8e3b1b248c4471787f21c7228dc51b0e2d2676366899c9b07133c84c416184ca058269ac423211d2cd62d190a6860b108c18243e3847a2cd209bc41b026d0d161f183448a6f19ac29b4d2f881e49da15fc423057d342e33d957284631b1c1184d0988524e42631c67721ca1f3a34dc9950d3a0854357821309d21dec3b7891a8433085c10c845287cb1a6c1f28e1b05f6382261fc05f239e3d748de8f5292fb187c34449678872100a4aac215042e25524b0c0b31b21257e2048c7092bb16348ad49598c2a48224abc74f0639255621c94e892a31a74006801f0d5e084c0a79472929f08540068015042615840498751055124e62b3825c923b486c9d649078ce632a2482c6130d111c661639228888f058c22346c38c0e56b2295c30105fa3e52064c42f0191060e2ae852a81931a7435786c303061c6420984170efa0034109801b0f8603244a84719842e086448e41838136085c00a801f04321c641e793230826241c4b0840303ae24e40c18c3e8e33026c482821704321c6448ed38d08051c6634e86af082e1df497d89550e32253c1e9891d1d012556006801f036e05324a8c951059a0b2c7ba49519b620b246e749058d86110c04d8417082625443e1869d042a1abc109877d1236253c3938957274e24124a8c69d001a007c357895520f61df410987c31d02247478982c91ddd246e6978d351f3609a46a34905842a084c4be935712b208746974719842a084c77f8f1304ca3bba361c02f215e105c209800d003e006c06487190d8625740a6895f12ce506c48d89511b0624124b3c6c3082e003400d80c9042a084c15282a912ce258e3a9941c92bf007c006814d042a084c1948907123a01ec68482651a152576006801b0192085410b821312aa257c194832712ba0c6ca0e87511dd5255610a821318c51b0e38c86c312a9257ea0d891b29ea25424aac00d002a024420b84130d5e25541948cc712c52556006801b0192506c96d46c38e32105c006801b0192104c34e86af12aa1b0c3be895f1b461eb46ce495f820a3d0c3d68f4492ab105c006801b0192104c4aa896729de1abc1098d9f1e423bb4946913f12be0d347ac4967882e104c006801f04260f4c83d8d9f1cfe4a3448e4955801a0054abb87530aba255238cc6a5001a0054787957712ce1d4c28f855d21e61c6404a895581260f4ca774719842a084c1548d2b0e3225524b3cf0f082e003400d80c9283a55dc20b800d00360324209869d0d5e026c4b3913305463c343be87ad1e2544ce20b800d00360324209869d002a1abc0488095036e06f43be9133272b547c7894967802a006cabb865f0abe47fc4b3538d801a005400d81d5019250f29abc77112f934d613d82651a694cbe2139190a0f341e463f530b88724fea4b6c07d0c0a24da4a2c65109f24b9249dc945127603744b65309886a42ba97dc77112bd24764af8907024e24726c1c1271b054b9e33993d6a5b7254434e86af0efa1dc46d1494581b6037c4a252a1886a19ec104839b0f9d4a369468eed058e3c3a946c2cd05963b824b1c32712c6257421593faa4fb0cbca83527191de445292fc79120bd) (ReplayFast.packedGroup 6 0xa413182751e4e0a04778828304d634a46d88f0085031b646c0427584c600a4025828b050209d46948ef11e0241ec36c92f7028a08e21b0c7bb1ead00a60148f1483c31eb47ab405d8f723d5a026d0e11e0100a60f08ef106c2131426f805d1c3e0194026809500523d5c1b084c5238a3d7c0f08ef1053a117a100c0ed04025622261cf4f09864822262c0291eae0d847a781e11de21314261c445098513162f88f5689871ecc7af436183c23bc402e8e1f00523d5c64f8d2906c213547a084c3092612e425d92f722023d1c7a785970a2a17547db44c39e0234a47ab85270986131437b8f5c8a4f074469444d59a5207440148f57094e0d84780805505123a0c0f08ef109aa3d6c92b88d3020214e226ac04d00523d5ca10921a898b015402688e302021ad46d28f5b0a4e0b8c8be436180523d5c1448e8303c23bc41b08f5b0d6a13147ae86dd09aa3d0425380570e0a041c08088d31e8e14e66d287ed261a48947a744d580ba387c37f84c303a113161b08f5b00523d5c0f08ef100ba387c7418f8105223c9c26a8f41261e131491044d58512129c36f88cd1b15130e261837287231eec793436180523d5c0f08ef103a20134a108f4f0f661efc7af8f2705220d820f0c05d1c3e00a47ab8e83006a09f40f087d51eb61b441c888d121fe4c0444d8da50582011c293917c872334a47ab827d072213547a044d981464c5a1c8c1611e023d5c13e821b0dfe14e426c86ff00de08547c091790e2a0ab41c88c6321a11f5669481611e023d5c13e803504361e0c41690ff0fda234426a8f410dfe14e473a8efd0dba3b2c7ae8f81285645e229cc49306e513562538e8a83c305847808f5704fa01040f090ff11a214e47a086df09aa39d47938493052e1f8a29cc06f2559078613e930111361e0c6d282c11eb6149c8e0405d80523d5c02e8ef10d7609f40f080fb1a52132426d8f411e8e14ec8e8919c89b33d7436e8e7489ab1b7c73a84a309a9078602e8ef100523d5c741803509b2058478080f71b4a0784240d0e11e81078602081611e0209f42928f5b0f0620948a1853b1e8e230c0f086d50901017636c804d00523d5c64f80fb1a5214e4149806919ae4a4c7a086f900ba3d742a2875f092648cc07b88871b4a2374a328f7d1eb514e607d8d290db203540148f571e020be4848883911121f547a0853b1e8e136c46185388fab00a47ab8f7b09921bdc18e87d51e4e20ec91084c90a7d20ee7938f0100523d5c7418ecb074e064c1bc87b514023d7c8e281c28fab0a74ab445f1a4123d3a26cc0fb1a5100a678a80291c3e13647a392ed0a7303dc6d244d98052387c123c0ff1e2900a601480651a52080e78a8107048e3d1a014c4d91de200a47a784dd25ee16747af8203053e0fa63d88f2684071364778804d00523d3c26e91011e2a327c97591051e824abc1f4853904063d1c97687e31076369229cc6ed25ad080e78a8f011eba080c85b84370e66459c95b420385f614e45d98b1d094209b46948da71e4d00a68828f411e2a136477885f11a52327c9758f0104de3a0c0ce802900aa17d4a2187d5094a3b2c2da80810fd203c477d8f5d04de015404087e901e247941ba913d05e6063410182010e9a0134465829f0392498a465c0f1227a0bcc95783e9083249fca0994f08be3013415084e10fc513662918f011e2a17c47a392ed09b236940808d29053601043f1483b820234a22f8c5231e023c542f881071a520a6c47345f19e2a13848a345c18e9a3d6a291c1611e2912062408f2689ab3d3c8e284818f6a3d7a10fc1ab1d05058626a8f35043e34a40b08f410b82387ca1b8f5d0a463d1c61b8f5700821324035821b047a2c6c24084b51e9d170629180ff1e8d148e10f8d2902c23d0426a8f35186e3d5c1328d83283e3d747ad82fb0592148c70f88312121148e10f8d2902c23d046c184d51e6a507c7ad8c37008213240358265043608f43f18373054e2c6c04992430d421a540db81b10be211d4765856b187e485c652883289ab13542918f4689ab20ec70f821f1a5205847a082650b823d74987849309aa13f47ab929b1b49170641d8e1f043e34a40b08f4104ca1b9446584fd1b4a00ec9408f5709aa1702465c1611e82087c694806b092612ac87c8f568a4720ec70f8039043e34a40b08f4104ca4a746c18f571eba148c44d882521fe03c44688c3f243e3b2c25783331e9d148e16082c9058e3d6c6d28523238120ee0b08f41043e34a4035821b047a016c07b8da5007603fc7a384cf1b063d7487d8f57163620ec7a748c99b063d72442cf47253a0df210fc885043e3d5a442c8851e6a1b1402a86e109663a2447181071eb63d74460c74f1e8d221602a81611e82099410f8f570dc222148e790911eba387c98784c303a12216015883301e243fc44293010f06124c29acda50a4a3d6a1bec0fb1c3d087e0b08f4101f6387c94e81d1820e3d1a0b0c161043e074469484a109363d1c79a8247a5da23220e8c21f09260584375806304ca091c79a8039092a125c7a38f4f23623c9c0e8883321fe23020e8c24503a24b0c1798e1f1d96019491592ca848f0584365821f0926010423b857704ca091c7a3849d1e9e4b2c8d891c523c63b2c7938f5f1d0600d408a8193025d091e0b0806304ca0df210fc16100c6099429a8d29043e3d1c1238f3506fb))) (q (q (ReplayFast.packedGroup 6 0x3bc4030800f106620e486587ed111248bc0408f4f031e066c0cb8e831d9604648dd92111e823d7c8af90190d8219ac23091e709f219442bc89a480c300a479a849b095a01847a0400f80b23c04139805500523cd4016800f10f622048a187ef245e02047a7818f032e045c76591bb1e8236a48af400f80e63bc402c8f0104e601540148f35005a003c7a081051d9646ec03a8f4f21f644247a38f5f031a1a3435e824501c23d6a0d0cefb1e2906360148f3508c2074c285850d1d063d6c62f8da4820b003c7a080591e0209cc0148f35005a4b0c34786e508c23d743a68f5b0a1601867a3929d022d003e0398ef100b23c04139805500523cd40168c9f117a44f48f28ecb05e60dd4007888b0fde48bc03080811e9e3a0c0c78049023248447af86c123ce15dc0a9835906ca041408bc5351c3d041603682012959003e02c8f0104e647941bb8375227a0bcc45e8ecb00e63bc48af90190b6a003c7ad874d0d524d440c6400f8cd601540148f35005a084464e86bd2b4e11842b3865109f2003c43987eb219248bc2e440e180b23c043a6837b1e29003e27c866b1d96084c0148f35089232742b3845d0ca221cc86485c903a63a0c08280490fae0274070800f1c3d04162b48117190d01ce26a805980523cd402c829b1a523c54039849b095a22147a0407380e63a0c02c82951de20a6c69482991e4e3c5410a81011b4a080c3f590ff03420412101c0fb1bda12020d0c0291e6a016414a8ef11e2a0a6c694802d05323c9c6d6876c80e700a479a8059053634a414c8f271e2a0a547788263040620b43f680fb1c3e01847a0929d0209018624d8d8a80b33c541238ef10342018402c8d2900523cd40398e83006e03ec70f929d1e82126c02b918d0ed9091e02c8d29193e3c5408080fb1b4a387c022806f2529080e13f859a83430164082cf470a3a34a2030c0591a5201cc741819b03223c9c88c8eca80b301646d280611c3e03dc78a406180b236940148f35193e4ac477886c50de601cc7418f811e2a3d740828f4709ce1d4c7ad850f2426236443f91bf1eea3d7a02cc0291e6a327c9588ef10d8a01a4a0886f3290610c41ba80731d0600ec0d080591f020c3464092871ece02447a0849309d205a47a78ecb00c2091a0d0c4e710a5016670f803b00d23d1c0d0805924023d0202ccecb00b200a479a8c9f25623bc436286f329060dd403480731d0611ec24a82471e9e13a47478203012d091e2bf88028407327c9588ef100e63a0c3798f270386080c27491bf1ebd068601d80291e6a327c9588ef10de6520c03480731d06446479382c51e82125493681b31e9e0684954420380523cd424a89ab034309e478a4073840616d40398d291c360b0c7a78d790afd01ce28f820300523cd464f82471a5200b4130849309c613347a78f410afe015c88c80731e4e3ddc14281a11de202043f590ff04e909861238d29040616d437980291e6a327c6678f41093646fc7af827b1d9609847788f7706fa3c52130c0291e6a00b41f182611e4d0f8e6f6827f104d09ee37991bf1ebe44641f44247840616d470d84e705863d3c2d9857e8407080c9718ef1048e098469484e71b61098613088810fba09d60148f350ea63c547ad827b2b85098688c8ecb00a600a479a86c500721bcc3a98f5b1e2a09ec3e18f5f237e124c27184cd0ac2479c8c68f4f0bde26da123c2030a3e34a4034803d036e0242101c2471c3e080c29a8d28848f080c6948f2700523cd464f806f1f023ddc78a8f5d050a3bc40838f47253a1d4c7a08f5b0936015c37195c3228a120a101cd7900d2504437994830862327c9588ef1007a3c9c10a80291e6a0e9419d80232b3a124c2738f47048e387c0518f151b4a09e427e4029840634a41308f57005247e478040299e2a09d401482611eae478c7a782031a52138426485b30afe17bc76581611de24b8c793826d07c513261308f57040634a41b3c2a10a4d09861b38ef1040634a413084db1e8e137c7a7849304ea3d0436f80290992233c8a192230a763b2c70f85231e0208547ff8f15201a3692264c3671de2080c694826109b63d1c13a8f411b6a3c521b3c261040634a401484c91ebe169c61c93db06ce4c1c83a808f02a1132613082031a52137c2624275840634a461b84c904c23d5a101c27504063d5a29ac0fb1e290a161428f1484eb00a4130827518723d7c28f84d7098909d613a851f9e8e14760838f1484eb0984249802909ae148428f8f4f1b4a3d6c13a8ef105063ae40c781990a3a3b2a293c5231de1147608c804b08ce148428e88ed226909d678a81011b4a09d429081d084eb00a461c92ff04ea3d7a1bec06f06f912067658fff1c3d0a061488d8084c300a49228f5f0f6a00a49228f5f04c23bc497b82758b3e1312130cf2704ea00a49228f5f0d6e012c14084810a463c0414b8f151a5200ac130859f22464e242838f5b0f060b2441490ff11ae234439486910e09098614082971a5200ac78a848100523d3c1308ecb00a60664080918d0a69098610a804b023243dc0d68073072e0624011867904c2165487085e884c3012c891826122691206140848109ab148c7804481852e12046944281850234a42918f0109aa1206253848089ab09d401492451ebe13542cf876f1689135601492451ebe13163d98f4e850300a40db809884eb) (ReplayFast.packedGroup 6 0x43fc10a8c9f009a16e4ae18da51de2028c8b3804501da10dc056916b019a0c3420e8403023e046c028d5bd041101362a880031e02000469480291e6a00b401980fb1c3e01bc0078f5711a2432ca388c5d119e450c10a804d0d7232747ad874f1eba1b740288f4109963d3c0e98e83020236948b38fff00ed01463289207284a150429e856702024b92019c0331e9e01cc0078f5700523cd40008d29009a1ae438286df1e82132c0e8403380e6003c7ab80291e6a487c7ae80031e02000469480331eb61efc793805d00a2014c70f8ecb072e45e202ec00f1eae1ecc7af87bf1e4e000c78080011a5201cc0148f35238e3a0c02e8ef10dae0a0202ec02d0592463430392288067003c0148001009a17d43a784f480070004694804d001e3d5c0838f4700063d04265921a80070004694800f1eae1b840148f3500e6013464e847b071613c400188cf10a222d407891431d963c9c8489425036a36a470f4003801e3d5c0398060800301340078f571e2a000c78081611de200047a384e5098500060008f5b1e2a000c78081611de200fc109800f1eae1b8403980291e6a42ec07091511b4a3d0470f80a318a60b8c03591c1231614a409b4001801e3d5c0018f010dc23c54039804d00523cd435c870509f623444678e1f219601942dc8da52592028c7a084cf1e8e49cc00091ef0395000e0078f57009a000c36f8f4109a63d3c007805c8007000c039804d00523cd40078f570d721c1495188cf0a0e450c0198f470a1642ec7ad8da50102134c7a0853b1c3e4a048e082e31de102060148f3500e6003c7ab80030d721c140198f472176369446890cb1e2a3d3c3d98f5f031a3bc494080ff1c3d00ce0148f35001e3d5c35c88d12196118c2bb88cf228601cc02684e5099e3d3c7a087b303a6488c7af8e831d9606ac61d8119105e3bc2001c00f1eae00a479a8033006e00e46d28e831de20a4c98394651ebe3d6c001845e80e702040398d288103003c7ab82891e2901ce0078f57034201cc7ad80811e02098c0078f57193e5194369803f06fe3c546d2823905c20b6c1438f2706ae0e3407b82590626387a040c00f012e3d5a039c263001e3d5c0148f351e2a0a24138827d050e34a47808ef11e4e000c6d280f701a2387c7c08f5c800711147af804d001e3d5c64f835b04be3d740018f4109a61312001c00f1eae01340018f4709ca1312001c00f1eae00a40018f34809b013478a405784a64602026c0571e8200a479a800f1eae01cc86580811ebe01346948c5d0aee03ec70f955106e5020600781e080af3c540078f570dbe00a479a804d1a5201cc8658c5d0aee0a241c58f4f23c21b7c02b88cf11a6450c3f694250a8616d40c7862480e73c5446880291e6a0134694800f1eae0a2490f80fb1eba387c9878f410dbe4782026c0291e6a003c7ab804d1e821b7c08b92f300523cd408280811e0201a4100920f1d06045c0078f570d72432c8818f5f00e63c9c0de844513de31dc778420181023c040078f57052e0e42082c00f1eae02047808f4f020a0a5c90441059e2a3d3c0828117001e3d5c02685bf2566482208bc00f1eae045c0d0cef104fa3c5208bc0810ebe3c02082c00f1eae00a479a803b007a00fc6d28e831de215f438c404d809a02060078f570102025e1388f14810302047ad800f1eae00a479a86b91e2a025c7a094271eba2304070c00f1eae1b840148f350d72467446790bb0e76369204bcf1501c2025c70f40e180523cd40078f570d72454402d8f4711c6232204bc06b0a463bc478a803f001e3d5c0148f350d724c3c7ae88e3243e017c4688ecb21960ccc7a781d3043e024a040c5231de200fc109800f1eae1b840148f350d721c1446888cf219603c42dc8da501023d04ab4829d1e2a3c9c84891df1c3e3b2c7ff92cb1d0621e47a7408180523cd40078f570dc21ae438288d1219616e46d288cf228603c4031913d24664b2406f8e1e80e7003c1b040618dc200a48f08f3480b306cc852400f80b23c04293806100e6003c69480291e6a1b3401f882b1e8202047a784e9020a3a0c07081bd088a025c3888f5f00ca1bb48818e1f23aa3d72070c00f1a5202047a791c31d9613a4030807300b23c0479383a706f203845974105801e34a40408f4f09d201cc6bd4081801e34a4039882b1e8200fc03080591e0200a479a808125c611147418f5f220621ec8a1915f251615fa040c7bd1e4d0186039800f1a5200a479a849300c23d3c24b92151e8101ce0078d2900b20d9c7804061892601cc77886cd00c256bc7a0406180b23c040308f27001e34a40398ef1007e124c0148f35092a3d1c3a887e31eba387c2a2808101c309b478a408180b2003c6948f011e4e470c7658379074e2cca030c00f236234a2007c0591e0200a479a800f1e4e018424d84b11e823d3c78a81611de21b34268406180b23c0407080291e6a01647808061020a3a0c040805510fa1af42e04105801e3c9c02c8f0125c6149a040c0591e020204070c26f1e2902067ae8061001e3c9c02c8f0100aa01cc77892e31d0648943f480f1034101860078f271e9e0164780806100e63bc4366829f1e2a3bec7ae86ed0e221d448de8f4680c3016478085271066432c0078f2700523cd4971829f1d06440c7af8c6d1b4a040478a400f80b23c0402a80291e6a00b464e827300e6)) (q (ReplayFast.packedGroup 6 0xc4c49044c5889211349604377898a40c4344912922e6009405a8376898b19c414084490d0a4ccc32f89bb134e44a484187910ede180c7a68f2d0e820122261c38111bd12f627f8022862710941894481913202c4288446b839a24ba231c67119510d5e227844b06ad1186933930f1a15117e33589ac88bb27144df85570cd6113c225844d0bfe0df4446889d11461524a2e85c6888b12242458695000e11d21f4c4751cd90e2e244935307150f8e2f583978df60dca1c8c47308e2001c95c431381ba0c4a1c6c7870b8909a6134930487171d14495437f8876476c9cd803286fb1124225807d09790dee33081d50ce60a04905837b06fa1d143a8848906fe167c2c693dd23f90dfe224844b20461eb480f437d8cc20754339892b0fa20fbc21a906903e253347d6859086f707542d0859923fa41a497e919886ef02dc48f436b8d2e14121b3d13308e50d96071831286c311ac9fa435d8ee609721acc7fd28a10d5e13488b30b8d0a062b082810d110a4e32d8449089e0a4a140c56106ae0a044928449089e17d430c861f132e242432a829285030a042b08357023224fa1abc67305021124227844b21061e1c1ab920b0f0a1a243278661126217d43098919126656a40ac85cb11461dbc453858286af420c3c386730502482c3c286890cbe17d4309835902b2476c4a4894306ae57044574359889e112c1ac8357137627142e588b306b71ff41784359889e112c45388af1146205c2e582f113790d5e32d8449089e1dbc2c1433391521612149c76f052632c2189c44b089a19bc8739364861b40c4497427d8cda073c227844d0bf6461413e42e3817a030c035801e85c3073c227844d0cda18043ff827d916609f216dc65f21b10b163ca85ee8193140406442a5a63a21c2140c28113510a4e9a488108503073c2fa86130c32187c1408913122209fe336865304fd0a063098619050222a4149866d054a193c16d8657058a26ea16dc1cf089e11348c242c58ab6482a152c66d039e09a2149c5f50892113c4e282858ede194c2c142818c32184c2fa88b3050218ac13e865313890a0630c8613050219bc33689c0850322cc2fa81cf04fa271413fc449089e11343b7934910e509f6227844b02ba171a13dc07b077206a213ac5890c5a162a139c2290e1a0ab2138c3191621011615983f106760ba48568045003d09ae211823f064e0c0a134c44d089e1ffa0e8c4670c3a198c09f92f9002a49242b7856d00e602f40e8870709e9098627c81fd1036207c44b87fb0fc21444085849b0a91097e1db83b11421091e0388900848719d40b08208843f0d0c3b8877f1e49086605b82b1064a1a4c6974217864a0ac498f92611a5d08560508bda842710740f842118422084c4ea812d145d084e093812b1539084653d8a1302522f5a101c03b00ca45ac026945484030be402d8242801b003463141e1801a3ffa0e9c00d24e10746006900e8397003487241a1801a42720c6c00d1bc105b6006939882c300347d14149801a05b2056c00d0159050e00688ee826f00347d0411f801a32d208dc00d1f3d045e0068742820b00347ce40d1801a3e62064c00d028501ce0068f8e80c300340a4404d801a329a024c00d117d008e00686b0803f0034011401b80be1ba200ac1830c8e434a006c01b001a032420a95850e4632b410c400d801a255400d832712d100364d0800d0092006c131801f07be0d741ee801b04c6085400a82130ce64c2431f8ca12336483200fc0490036098c352869d042a084c0dd81b71a5601844d0400d8092085400d821308a2098c352869d13421c4485a856112fa003400f804d02a5018634485610e210126024801b0426085477540498092006c13186a50d3a268438890b50d35012600d8215042601847468f711f2e09a469f804900e613847f285af1f7e16044ca40738036098c352869d0d5e01ca030c01b04c61a9434e82150d5e084c03087af123601ce4d090b50ef5018602484e700e5012600d826300c100a62c88624803700a40688049022e198433a8105023607c43438215001a085c00a8213003615842af8093019a0aa43a982e8823703440248029020a19d40068217003e006c1f7811b129e247208dc0490052046633a93d4820b198421d8675042a084c1048dbd18a206cc152402981a201240828029042a085c00a8213022e198408d8119083a41cc174920b0ac21d4ca2a82a882374c2ca85893b1c1504664aa957a822f00a44d04105809200a4006801b020a4f6486b80cd274e2682082c029134207540068015003e1abc00d86610ce64e9c81892370c2a526a04bc6610d05012604b89a112461aac352869d001a1abc00d8955274e25a44c5804918ce032c05a893d01b635b2070c65d0c4903464a98097a2e60322040cf6901023ebc1348d6881030a0c1358d3280ef08741aa40738d122682030c6a50d3a1c4202ec65d215d013634e800d002a1abc00d877b06d62542024c0150036426c4d940338cea4b9c9d6402d8abe1a1a014c1d5082e0862007ccd5009216ba001c22f118900060078f570722003c7ab80291e6a00042598d2909323d0403584af1e9e124c0de94551e2a36949968ef102c23c0437f80f706e6387a000cf15000234a40e880031e0201cc0008d2900523cd4016803301f6387c037800f1eae234486594710a0e) (q (ReplayFast.packedGroup 6 0x1c3c154446b8efe3d3208fc0e7023d118623386272b21117ea048fb488bb308451f8b0f01422fac22e842b0e92449cacd9171013619a43c383f308820c6c1cc8c0288bb11748b98b9688bb2f0c19291f1161d113e06d842700f60c9c3f9444d889a2d7c1948b1e889b0c941938b14850b4d0c963866103aa19cc8949083241640c4890828527621932121c66124f641a402184330486028c8854147828e4ecc05181488897046c02242f5903620743f8886705e91106a2c912c8713197c2af91fe86fb0acc21c874918d242dc16c87670dfa046c856400f84664ca400743338df60cca1bdc67707de0fd400693fd0fa10d5e36a847086674344248807118a90c369a8856b0cf6315418685ec85c31e54776402d805a268c1bd865b005a0ccc4e4837d122a0b844a689c30cd609f41ab437d805a0ccc4e4837d071226121bec02d06662724a3e894d089a113c1bd81cd0cb619b43ff881b10de20341e4802d27ca4b744b290b312e10d5e1bd865b039a0df43d1835687131e241c4894d0cda058c1be4389805a476c4e181590cd60df61bd865b039a113c225844d0b9d0cce33b837b0cb60734016844f089a0ccc48a8cc5129a4f5c4e1838912e10cce016837d0ee20cca1bec37b082200b41be885d088244c44bf89850893049c1de90a2888300b40504389a25619bc923437d86f6196c0168811230e0cca1bdc02d126a4eac4d14365811232bc041801e81a319e4068820c818702f4061801e86c319940bf80d100c20d820e8c55d03a10a96332856b05490cce050897e861b17cc307930e854b183c2d64293886e02b4102428180c247f213fc74929f909f60ac91da84d308fc1c4402d84fa0a4c2bb802d050209fc134893306f60a92134c33304d209f41498577005a0a0489490830e6e1e1c1be830d06ca0dee220862486cb09f4894873704d20ccc841878706fa09fc497430d84fe0c32199c27f05260a042fa82a50bee40c449442a584fe00b4818893284ff0a4c016828104fe26d4301827f06ca0a4c32a8449089e0ccc152436584fa0a4c0168129025a244c9c7897a854b0a9413f802d04fa44a439b8269113e2704225844d0a9619bc06a926712950a9613f802d04fa44a439b81cd04d20a4c227844b089a461444f8547138109fe13f82a50cda0a4c32a81cd06f609f2152c5f9052509fe149828104fe25042fc82a484ff0a4c134827d0bee09fc152c27d20260354149844b04d21134ad4815918921954224844f21061e1c2e588b311521614094812d121e4e3c4bb427fa252420c39b878706fa251a134c55104d2193c9054269805a0a0413f89b50aa21a242fa827d2106482c3c386611252073422f826884ff154490586610cbe09fc2a886890bea09f415283650cd60dee841878704d10d9632f855913710a9601689bd0aa6270213fc1cd125a154c235427d84fa242414982810aee112c13f81cd039e249449f93cd08c225d43ba877f19a509fe1498653005a266c14089890bee09fc49f91db02b20d941ab427f852600b44cd8281131217dc13f427d805a266c13e8925039a0a4c32a812908920a044c485f7089e1614453844d06ca21ba13ec2a5052600b44cd8281131217dc224844f089609f449f91db02b2194c2c288a71146171c1b2c66b13210a963308293024a04ac92d897484fb0a4c016827d13350a4e149802d054a24944cb8365274e0dea1b2c293054a40c449243138c3640c2152c2931322073414982811312155c189893f0cb60a92189c281052626242ab802d133619ac227844b089a476c933815901aa152445090c90bfa171a149c29306261974016844f08961134339912921061cdc3c386870d0a15442fa861b06ca073c240845d0cde0df42a38933113e196c3ff4481839e244c481866d0cb609a222ec65d0ce61a1c34285f50c360d9401689c1125e196c17043658aa200b41b289330cb64e9c26289bc86cb1544841878722521cdc1be8365121d0df6227844b089a19ac2a393eb0b890d968418787128e0a04227844b2b5205642e588b7112226b42a8837c84d3113c22582688627420c3c382931262196c21781cd06264e3c4bc8281136200b44e2844f08961dfc2fe877106ca2524336826886cb00b44e28281136217f4339844b08c24d54821898318a20ec48004313852624c432d842f0ce60a044d8802d138a2444170845d12910a4e0168281052611043129030852740c4330920b050b19f43309251258e075489491210b2100b618986150c1a17d401684c905260d944dd890d06fa223c454828486cb0a4c26483650626185430685f508921134240891106fa223c44b84cb12624b1c05886570a21132e224844d016a19642884481862617d43288481115a0a12240c29309920d9418986150bea1124226889111320df428880b1016a4b1c4814293899200b41b283130c2a18342fa8281089211344d3890b136219441498285125222b424092c689930a0401684cb0992269a265c02d0ab2155c4dc402d8cbe19c401642858892113c1424365850226241b2855713210d964c88365127e0c4c1bbd1db0bba4c4a1b2c36525ce25aa1b2c42706c90a96227844b089a037433782a486270a041bb8989099624fc9d3898d206244c432b85590625132e14083771312112c7b784611212182479c44c98aaa26b2189c4c5125e) (ReplayFast.packedGroup 6 0x1c6c2c4c0ab0a09097e12f85888b17089483b458994360ef45e245878ee21dbc5e74585876e2cb22b4c569235115e631d92ba854b4fd41ca82a48ad34df419845458a8a007a2adc76f0b0d151e81c8f5312b6406a2a2cf8b2479150e00c8573264d15063538505227514a60ba8528824302ec090453b82ea17ac03581c08a7301aca7d453585660b9a0bdc679086e4204104817b015914a60b5801e8a4f05ac09881c28a473e2c201451f80e2007a28ec41d131d143699591ca89db050c63441538026001c0a9406185720182268d4b5147d119e233861909d9113694a831c8307037c63a40c9a8be060c00a9567019106b6a6b95168243030400f410d8eca04842ba40c7a33e39ca054c10d018e134405481ad25ce4ef422641ada5ce06b2274c431274506b6aa98b7a815345cc05492e709a102a608684e9015206b454a841109a24e9c5d78af318264cbc60c450b865e0ec48ca41ad89a2043406393cd21ae0134285877f0106349c07d80ef1c3902a608681ad152a134406393550cea13a4989843b24ce4e9c65e9407275a504c43080a92152142c6d180b5182506b6063810d035a13a65a08327175d134608680c7184213445cb8329277a2d5a268cc21021a031c9b193bd17860c9c5ab41eb912e4c7a057c4370566107409d8051052602b40a480af210101460b3813100a106b620e843b0cf6499c8ed94bf21164eb42d1816703d64b64054818d035a06ac4b182aa850b10240f2410d89d24b9c086423b808207220d0d1ed22cd043627493a7050a043411d81dd22e603bc0d080cf09a235b2142c4e9021a08ec0ee80c7085a14b465e90b1019e1344285877f1b4508ee27492e709d24e9c274810d085e0a1453a8aa726d208ea086c4e925ce13a49d3850d152a2ebc60982f1016a204c3fd810c8a1b031c27493cd2062186c3bf8f130a171dc43b78be686cb1c341b294008277107409d44fd87a64e82274c4e9184202845f59363172e374c55892970166204c3fd87711a0a1c8c84d8749161e30cc3ac80dd18f913ee9d7864c89d3031c61084e917862c3c06d842f01de026c1e983c916ae300ca4493e689d302845e18beb0ee2026c1e983c916ae300c11f8cc726264b643b08efe8343068456a80df1611134626880b7016a29a2268cb8d01662a9a086c10d1831132e05a8274889f01f42ab810a800b0014412430780fa4e2a016c143262500160168004848700b43eb423b94d2085c5554109883a090a063c0c725ce0c1a063c0c714520c1c5068109071227a406d8427050a276c2af9083120e28e4077878726ca206c40e87fd0fbe4a5c26889fc8213283414289db146a04244f4842d26d227f410b8a388213104421391911471031e06384cb02124e9c183410984760c1c97381091772113c58184e918f6203440c912b185d13a632d80b3171a02c4200841501b610bc8949083273a1d14617912b1036207c3fe884d230e2f7c1e0845f079a2fec157826b1699113e2169369019e2e3405983251b21042627e82f11026226442287fb101a227440c80b50822196c8948737089e068427484fb177a042426a94dd082a2e4227dc66f18e904265de8b5100f60c9c084444f95aa2c2427d80df0aaa13e4193810b0a961444560807900fa11ec22c844f15f913f605a842d26d2033c21693692b5244a48418033004a0ccc1cf939b1b32365c6c78375073615542ac91b3077e364a274c1a109d219bc5de8bff084e4b1227dcad5021a2c22274c1c5225a2e8a271c66f01ba31d211dc30725ce08ea266c6530eea0d2211dc4cd0712292c5558a75225620743ef80ef01ba157c8949083120e1cdc3c384d114d20c9411d44d18bea1054399939d0eba0eb48d887010f821dac3e18d011cba041c71a44cd954e2aac26884cd14951346216936914d2085c84d8a74899b44a4973873714ea06844b98aaa8997031c18384cd152a0bc4406881909962bcc97384d1175d132e26592e7175d135619282b11a5d132e989833309963062268d12b183113369d38c128997037c32d82f1016a155427c881304ea1fec44c8327021614445a0807900fa1164605844f8ac2503213ad06d18f5031e1838285018d068606d80dd1779031e18392e7060e113c2af81a115e603bc60c84cb175e44ac40d88f51152157c339890700ba17d460e86530ede031c5bd840f064a1f14637823a818f1ccc0638339232e049422c8274899719bc5d7842701b6302c03e855719f61fcc04c955316f61ccc22e82a10eb9113e18392e71826195c0d08af3039e0c1c33081d5175e036c26580ef183244ac33782170aaa13e440d881f089e2dec3ff87e10aca53b42a48e2f0e6e569449587590ce6389439681370c9a2dfc8bd44cb975e109c06d86570cc215442b08219181630645bd866f04c202c4109437fa606448c87141a1860e4b9c18381a1175e04642af8c191826085c5bd841d04860dfa264cf450b321dfa262c65b230d0c1e1838c208923108c93e4481815a534222ec0c723550f9e05884590a210c1e22e8a3f0cf6449c8b7909b18661cdc5588bc301be196c20880a117d6461c093880d1022212442e8307172e10549ce83ad0ee20d4c1f583e7065e0c246018327078e2d5a183c65b01422fac8c38813108a2034424841101660c9415893bb060e0b3c03c807d00f608f410d8c2d16ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12d425b8d52833339ec73581991a0d205e6a88d5e8fcb012c23a4501959a1404570450387f2140a3eec0011cf61e9c73e4531831e14c2316c6f721e504d619d813526e9069609381a50c5a1f9a3e9cb2b065e2cda2e6c5fd0b991c1e2b593f28d874a841ec462d8c5a201a347c15b076e1b0a298c60109a1140610e8ac286470c8c3f2868e88df14bc298846f0a02007a1f1c66d0cde30ca0abd40502ae550a134c3e3040d058e3c483b502c6501486382688d1f1024a6d45f788124cec3b994ea8ab74cec9b78322828310d488788010e0e1f4a099c1330282007a2a5c5670bf20d72295d129210600942ee86888a371a3c50480dd13bd0b5e2b3855a845f08bc00f4029a5ce00a20f6c4290e921f7463440b983da45cc05c42958cde2242130d155038902e60f6888525ce02e44fb8a072756033c19293ab12c2275a05cc261275620e48948025013645c405c923a84c34eac41c80cf225219cc84191310e8200940a186890d0e366432e86250e16367444d8c7b102e23fc130855513f109863d690ee8173026c1e691712416101432e86e902a2098414a89f3142e02e43939554852b07343b88e81025a27ec5058a1d0562108c16b4261939627344e789d10ee20ac4211832f193623ac87741ed910a4b9c0f6423f8cba16b20f6ca23110a07b411f89e1144a155450180df09f2195c01480d313a61cdc05a82f1082209d44068813102e0c9c44e87fb113223fc4f6854b02161444445849b144108fe50180db084e073c0fa86570ce6289407784f90aaa19bc9b2904d0bee206c39b87fd0ffe503c3e882f10aca0fbc1fc843513a61984326823f0ac228848308260847f1cdc501823f0eb21d6c295851b052a0b9a11fca1b140627b49e0823e911719cc445805d0e46289c3b787c4915b10d465587d1026e1e3c3c987410d161d7211fc23f1c49228639b8926913715544ec48918e6e4132446c143195507b644292e703d9222e2b09434911354c4ad1487190e21222443d57122361d720f6ca23140627d410b8a248053034c989843b03ae19cc330811918b61584a0991db24ce07b42ee85950051221651591731109067e8bb82d92a62067a442c885146e27fc3b890ef11f6226498f8a3a910b028450c488187b20ab243ec33506e121eea1883d890e7409c82484b11ac121c67db86f690df39c42be8f0a90a3560ca168d4c8def1bdc870831c9077271c1dd91a0907302dc05a89ca9063075420e85a6905f19ac0544827887619ec84d95b323b51fae0ae87e78fd6461a316c62d0fcd1fbe34a87ee90071fcc53e812b15491fce093812917b91fbe3a281d28fdb02cc5b747eb824e44e23f4c15f02ba2b8a3eed34701360fcc1cc831a808b10cc20e81d7056601123ebc41925491f5633d843b28f112460af84908f0b01eca4b437d86fa169a3c1c3e118e10e3e3a4939d2b36503c1c7445f8dea117a3b3c2b90ecd0f9e33281f307ce16c23b6c3fd07e60db21a2c3452a2d011602291130e62046c08b9484808b0acc219841d03aa42b417480bb04aa100c18c80e700890ece03d83b3034d1d0e2ca87430a0901de1de840700ed1d9e218915c8e8f02dc52e474385760c6a39dc2990eb51ca63b8932485af103c3938cbf017220344098d0510da211416b430f839a0c3c9f2471ba2e62e2238cc0b72af9172e06f85ca8e2b1cc49e9452b8a5638bc17d8e248e0f1be4a3f4705875a069a1cfc39f0bd1115e1de84568dff02d405b8a588dfb02d405b8a648407080c8e04033887600ca360c41d0d81112620484488d9b0efc366451d87a2147237dc06524d91ba61e6877e825f10ec69a4035806a04ba15bc2b5056e1412281c2b700190af628182bc8897040468c422d845a1b6c02082a886830a9c155803f012509561598254861b0d047b9418183021e541864401805e112c200420184da08021b4c03f06d1148e732905a86d300f41b49094867f54942914291a20232e4174424d849e0acc148824d0a6a1d1c090833f02351b8e3a086448dc31ccca7146a9a2ca204a345c70d00451916217800c869b4b64354429d853a1a2c173433d869a3a5212ac255067a191420146dd805e5104225c72328a50cf619e825708951b6606f8abc858b05dc16246c78d8e524236bcfd92b2a400a366c3b7077a2c8a360c1390241080617c83791062080235ec22506d242a235cc56b0d6e1ad404946b7808200f42d546b580ce01ac9b0439f873e17aa358c5251e5506367c5818c8d5f387478980fb1a4d1aae0958e808d5308a415440198032002ca8480d08d4f526417646a5a956507223cc04108f11a7696f85e8832f065c683469b80de0194155419f856610549b690c08317062c6838d19033e34822c0c2b3259a025401f948a804300847a685811e591a4e8f694548d23037c583468f81b6037c4f2468d85da1b4c17346838e1a543a279c3d91c19121e24384f28cd323e41a44655897612bc6a745f789f2038c63045f381de15122f8c0ef1c26171e2f885c715dd17c606e80df159d173e33b93d6889b0acc20c92b705d252043aa91ed045e113203ac56b0bd201d48e543a78f2a0e9a2e5c73729d90b8633b82e08b8f036c5d545c187f24eb22dfc46f018a14ba2dcd2f705d50f8e0b8867907c646b22a2c545017e007a2d9cfa506f2400a2d3c2b312cd165e20e90688b2b) (ReplayFast.packedGroup 6 0x7020f4d173015d06b67a28d27020e3c4a057c147015202bc0a4c6150ce23162057c149015e10740a380a903aa169c33b91310e923bb4a2394168293051c05490751ede44c4a80867717622f4460a8af517e6036c20581cf084e0cbc60d84f90aaa4d9463087ef103620743c387f110ce0afa0a3c037279a0282091c7ad20b9046e30f89a8809b03740a44037809a4b9c01b804d1ba62f4201bc04d1ba600da02bc6571036207c47a87e10692534ca764037809a00dca808bf3065e046c5be8147182a048c02b41478ee243bc47d8899263e306a08dc41d015e051a01bc771009a16d408d8b7d02c62d0c1dd8329043a06b40f48c15045e074460d8c0d08fa17f4381803700fe155c25f8877108108be3bf8eee83d3102c32b8727292a0fac33441ad96fa333411988fd25124c6c99491a3000e06b460a950d02e61574310848b10a230320d6c727016e37c20b1c74908720ae208dc04d0e92075420e82b3015e20c413f811b11a20cec9bb822f00124dac29a414797e62bd4846886b03de22e4a028c1e80af2fcc57a93cb183501465f98f6515e901369d5805100ae01349e68b98809b4eac02b81af009a015c02893cd15b22f1406d815706262f3a026c057279a014402693a7179501369e6804d16c6085c5e6404da79a19842da841d009a41cc86b9069002607a202bc05100ae02845ce405782c645bc0b1926723b606b494193b3028e015a0d6c05117a1058e028816302de336421790b117d105be0508bd082c7014412a816300a24e145be8bd1064a0ac43b7816e82c7014416a81ad085e13f40508bc915c2058c59542d58aee10d416a938517a10b5620e813d066a0f148c7851d28ee0e8caa8947f100109560508bc9088e2b820d6caf504aa2fca028c1ad035e0142167c3ef286501460288bb122de06b2028c1ad068651f48ed926722de19ec21d8bf302b20354a808423065e1e241c38869109a4c4c06980510e6e22d45be41afa3b6499c8188033035e028c87141ada75606b418982ce85a30c945ba42cf8686161c3bf80ef0b8e38720f4c673241610d43e88cab22424ebc0f441ada75606b212bc0dd01b62efa0d6c77117622bd421380db039e0d145be83250562525460a82cf183e04fc0e88c0d03de4f641f780b101de306c168884310b6545c12b81ad09020cbc6fa8b4307962fca168c5fd17622df419282b1292a305421380db0cda206c425889f11d2550c0ff9193060614dc5f981590e6e08f431782d0835b0ac4205884303590b3e3b88bb116fa0c941589495182a199c21380db0cda073c2b386530bf2055c5f98435059e206c42588b311d207fc8c9830302b21cdc11e82d1024a1dd43e68c1b0f0e14f42e242d18cce493483480b107e20e7416a83a10f0e1c8c1d693930f810b3e2fc86530ace0ac43b8840b108622a41689517230a42842c18723068e13dc22c9541059d0d161a290d7183d0d1620e8af50cda073c2b386530bf20d1444f9075182a1334092944f0ee913365d88af501b6055c5f984350cda41a431c8c1b292653b21a2c5f90ca6159c3b888a911ea46148508583099a0494284833918290b9e2fc82d684af210c1a2425581b6055a001c2b308323e6c00182e682370acc2189113216e095c12a811b05d11d9e87c8756845f107409090ac83b710641e281db0ece0cd493c92b5045d234e1f9923c91a30acc21c874905b1067e159819e919f0f6c04d431582b60c5241cd1a3264207ca3f6c32f061d01460eb841d0b4604ec028833e8e8f2044405827a8d231a445694285a0da0a12187c2b1061d061603381848db70ba417586db056a011c29080ca86cb1fb43a342b98992092c1e5831b10720ae41b248cd8b2a1932457c3bd03490d762b3835c911721a443587e11172529a199c33326251dd63ba92be909f05c40e0435f86be41da01bc21d006d1d9e1e2876688df198c23745cd8cd6173216bc65305ad1fbe337904c8cab1cbc44545438bea1952264c69f0fdd02fe05f884e87fb3254264430d87fa0c3217ac42305e90a9633282a4849b107412641d983b2150a26bc4d7214d0e3631a838c8e8f1d1c543478b915e5534165878a915f3e1ca508fe08efb22bc0e44481877608741948cc085ff1b3c3be42938ee654620b4c897115245a201bc32907760bfa002c037041e00142cd416787de539209ac1690269052619783b12705032630e80c882475474091816709020522091c4370526082409880510c82048a465d3f101510c8e19783b106451c5e38b87208e331c645228ac89193011c9be4767866a4ad409981db83b61d9a462c1b323b51fb605a87ec9183501c92948bfa29a533a428d58310a250b47ac9334917b10dca628204832f00fcab541938326065a45ac325232522be0f081c6873f433c1cf46a18d424e0244dc0b501662d9a448c76f1501191ea5e95a288c3191c33184610b61222e2ae934e910b45e43ab426b90c6212419383b5060a0afc13545b38b663b5220fc54f14c10c4620f8310909f0ad491e42f7839e056c17a81f705f20bdc427431183ae10ec069931324ce0c448ed44bd8f261e3c03984bc907310c43a494ff0e2e0c6a40bc61128d114be38e91890d9e1d52168c40b11ea0b4225ec52f222211b425e43ab8caa205a1cec3f10755048e1f8812286230c441ce46559072195443948398952)) (q (ReplayFast.packedGroup 6 0x1d1e57a8f6502dd1cee60a841124ce034c06a8c1b0e6e19ac63a46f78dee123237fd0f121e51a2e0ae815f15cd19a639d831a8b2305442c893368ca71a848df463182a21dfc5578e808c5f2b8484d8b9c84ab030c54b865904aa18bc42342558582532c12a82d28c5f41c49f2462b816e02cc55445ef8582160c0598a9887d317bc1f4460b8dca47da2fcc4190d4117be736804b20fd143e6f190410a1e40722eace71020e39e22e6c7090d15172691886848b8b1dc45ed45b98c5230ac80845a782522fa22c1c0b5016e07fa1d5c57d075515fe60880b5152515a65e88a9717e6142c60f43c387864b82269c4d32485151e31d92aa833b106443e40178ad2151c7a9801683233b1c69281911cfd06662ea955a832b06640ca8191033a3b0a0cacd21032a343a2b4c5470ad212b424a8d5a8ad3354c250901e883741bc91f892a83f718f447841d1824e07ea0d2c1a50c561f9a068c41b24f6074493381e123b502fe1b990f3091202fc00380d08aa7154cacf8d3e8aa7519c25884a51f7514eea8d853b1f9a12ec7e7453b894a129c7ef441fa43a233a1d1d5710b710a4e093874718fd07fe5358293148219d41d1805d03fe158448241ff83fe297a1d1ca6b14be0a4c520843b0746272c9f48cbd03fd0e8e0c78a6b14be420c1498a412b524864530901301aa1e1c894873702b24b9c1c481bf14ca191c1d18a690bba4ccc34484730ea22142149ca5f03ea107c29d8293139514ee535841f276e07fa20fca6b266614ea149ca5f148229a453294e1103e1f8406e8a6b03fe19cc894805d0e6e107a0ffca6b14ce154c1498a4125ce07fa149ca6b0236298453485f92b520e24216935502b2298c8588a5d0ca2296c3c483b1065e0a4c453886311460e1c2e692e708462d722a9ca6914ce15a44e5453b8afe07fe52c85831396299c3b7865314d6046c5308603084e073c339938f22524e9c52d873714ca298c071866f0aa613e42a6889f114a22a48c28823052644342b281ff14d204940ac86150a7621d42f5458394b2299c53591290ad24e9c39b8a6514d2298c27c87ef0aa2154c4828a608aff4b9c535456994d615a49d38a628ad32994335856714d6194c841878722521cdc9738a5909f215a43ff889f0d5915a633585670c0e29ac0e78a412b5205642e488b70fc21ab22a1c65b0cd114f67398d190a533c8c9e145278dfe02cc53845239a4a367c07a8e188337315c687819b1cd514762af875c8a1331e461e81911905055e5988b4b02ae2aea266c03d007656c2235c5f914790b567908d25033639fa12ec6230a6208bea8f846a83e7300451d83af17c9007e25f8a2b099a51f426680a1017a2a5c5e8822f075a2bd400f8f0f05aa1e540f98c1f049600040f18bb10f56203421380db04ba206431881fc803f133405080bd15ea2a5c1178c210cda007c0b18bb1038a206c3fe8c7b016213f60779536803f13340508bd1017a2a5c2a58c1f026a2bd4336822f0106022400f8af501422f4420481631762071432d881b0ffa31c49f28c1516fa03bc05f44cd8142540225fc3bd02dd121e36586d10eb911a65d8912b1835112e5d88c1b209e31fa223c4e1008211da1f5c67126710eae25788791176182a1d3cf490b763cea1d1c5cd27d6153a1d0c0db084e4f94a3a88b4873b17ec49b437b86f62a642ab8aa286f715642aa8a9a868f1cc4a8840e18ce61a240708686868b47b4429433b8cc2424c0614337a5320bc2198c331149e02dc529433181662c4a181c43926210b8e781844b1b250b3e1f7929083df499c0dfd09b297904f6035848e827703bca11412183d2051c1e8851d027a02a419b93b3027602ec0908529010606fa0e8c66124b505de2bf8987000105d60a380a9040e0b3c9f4413f8ee21dbc56f4131826204fa0a4c661028e4d74054413f8a46399480a87ab20cd04c63b5879f1cca41743db90168187051c0548149017b030c05e81e9028e02a4898813f0b9e540409894af02ea1dfca8f8fb882630a8c1eb40bd83d2051c054813f017a547c3bf8130827f030c0a380a922621c3c1eb81d08187051c0548177018604fc0d881bd036e0c0c33283310ad607bc9ec91a90d6e0fc436a839508ea4efc17185ee8607547c3bf8177027e06f40f48147015219dc9eb94af1fca1ee47f4413f8186051c0548303017b04fc19893d90c2246a405e88c88607547c3bf81e9028e02a4098c67727ae52bc78940bdaa3a070492680bd0a51030e0bb814701520c0c0a380a90c2e04c40f48f6f0cee4f5c07783132a3a157424386670186007c46981f086272df460a889317610c0e047913107ad05de0a380a902ee0c4c18181758cca04fc2b593d90c221adc2b48527038605d40614303aa3e1dfc0a3830301510c4e0bb808f03a105de0a380a902ee1844a8f877f060744c4a808f2482ef051c05481c7039205dc09f95010efe547c80a87b920210b560bb83a6857f1dfca8f8f2485773c343d38000857319dc21c8eed06360aec0e542a58a424c0a119c3ab0a8608cc43984ad205908ce25c958683e72f443b98c1e83a307a40a380a90b9e0744198951f0465074633b81d50efe199409f856b23520a9423481d10b260dec82f92fd03e5040e69b8fb3020636fa12acb7d26be2f42119c22f16223ee2117cbd107762d0a0b5c76f0ee22ca2098c13102d6) (ReplayFast.packedGroup 6 0x2a41aa80b90712278c224d2dd25ce28121aac29501c6049c32d8449081220443ef885d101612043b883bd0c021fac1aa84570352420c10d815900f21e1cad487c10e020a0c55c83c7055908462408343042a0a540a882110efe1dc4740444986b21204408885d101a218c10a829501c6142c3b88449017228bc2af8389235e278c84680a889030854519829501c602845ed8127081230a42408359226230b42e28aff22e653843cf8b868b8b30a42408359226230b4335821514660a5407180a117b6049c989909b0c4e1b9c3c383bd115e056462a9509037e0a4c0a68b49078e3a5a240c21514660a5407180a117b6049c1d7832f0b8a22ca206d4f32a05085610a840d22e64e3c5b24215842a0d0c24093330c2a1dc43bf86891e9a1ee47aa875122511206206848122e62b1c5c28f65278a0d62240c215052a038c662852d26aa32f45c2835906462e0a206c29501c61034160821501360f4c1e483cf06b2120459386ad042a0a5407186710c2a33146548adb17a62f542a1c4252321120610a809b07920d641e783d3075a0a54071840d05820cbc240821d0a161ab433893330c2a32a49ac8c250e4e150a356c673210610bc97392a7280e494ca94448187920d641e98215052a038c240850b1689120665e933315723d945a34215852a038c3c980a1042a02cc94b88131022211442e85c509024ef45a44295a75630349d386ad275630143cc8ba7180e155427c867318e600a43e8829515d51e6697386ad981a309c3568793a2e62e1a356c0a10e4e02dc32b85c521de23ec44c93191851190e33988ac8c6f0f5468c451d8e661472091c6370f5e1e6409146378c6e419c3d1905a8c6f1e843dc90628bef036c21392dd03ee02a40ad913106b100a60d78028842304949a182108bdf17ec094949f26cd0cde602833715d517762c18a7c8b4f3efc7f1878b288a3f820cdc583154a02cc5c54195832a02e20c9cc570326066a29bcb2b14ae24e45aa44d582a2110426a44ff8c861a1226ac0b91ce60ee65a183b917a1110622089dd143204b451e4441955e169c54143f18bde50621f1d131015107f63a780d281c72a342178aa12252038c0fe80e126d24e9c01285ef03fd038e0718aa083fb07f454c93a7154107f655081fd14862a34894873725ce29bc4c08a9a83fb2a843388a8d2b52420c2ee8ca9153245cc2c1852a81c74b9c53780e314864e9c54d8a99042e29842968a8c81c72a6c0fe835925ce038c53741fda5ce29bc3399131124e2a7c39b8a9b0cda44ac40f87e103fa186c54e856707c64e9c54c43e3a256208c0e7863683fb4b9c53789070d5a2a62071c4270cde038c0fe881d2192207c3f083e3120e2a64a76873722522a321f1c6150c362a7ca028a9c815f4f34057435997da0d649d58a84874313e43f7435988222fe41ac8bf518e220344098819108a0fc45f684d516da14b4572912b17ed0d665f68bf907c62b94894873707422db42208ba1120e157c04d873317ee03bc3ae912b2362206c1ac80f888832fb41f18ae517f244a439b83a126c62db21d0c65b17f20e841f8d2e717410f8e1c48bf8874b0f4c1e880bc871b11d4adb8472864307741088c7e83f3422436a80490b2613fc23a40c99762003e3b88343085e03245d28869065e07e4507917316c243345df8a770cb602cc2fb8bc1064219ec96c9313198e026c9de8c512a661d84590800f12350c8653b8ad7223a4f920fcc343019221a45d2842f0ee22efc0fc916f15ae4f4433793c908820c845e141f994ee196c40040c98f262b5c217877122622efc12b8bc307c622e45079173270a0f244418b6114ee0fc405992970a9634144068bc10e461c9c40c889d11462eec0fc80c902b22ed41d285fd08fa0e3429b48b9a2622f0c5df879315ae53840ae8601103620743fe880b098a1e1453b8d0916411e4e3b8916f28fa29dc507865b077a049c45c81e7230e2eec408931301a6202c3c9878f0e824f7c0118655176922e68b981ed16c122de5418a8b1eca293245ac857164122ce2049078860b10ec33d874927590a26208876f1962181c4068811126e212443187df060a0a243e048a98dde443a453c50101ba2d4c5f2821d1725060e3358182914b18540e04893a3b601b4933487d97a2102454b48798f42385a43bd423217254da439cacd064a2b5a436cbc3064a2e5a435c869064a2dc41d88b6890d32e941d88b9c90a72bd45e88a972a8e307a426c55d011e536218cc2cf0631211e60d80df176121060678d910c57160c3158b8e906304942304801a17e11223f8cacd22de07fa3f3cae122de2a0a3dbc62b016e45bc58240c7831e077409380c68f3f02cca73473b90362074433838326621fc231cc425039e21b415791588a53345c2948e70865b049c0598e7121ba364212ec0a112be2f4210fc32d0cca02845e880c3145609745f983af07b2087a12ec0a1065a19940618a2b014244c412e432d8c722a5c208873b17e602845e8832d27ae44c44938c1f18362ec461087370cc6037c3358c7518290cb62a5832c8eeb52f43f1473b86ea2a5c208863927ae2ec4211873b18421d1c3318c150eea2bd48c88c1a8eeb2a5c60a80b50c724f5c98980d324ce306c18987910f1a1d0406a94bd0aaa008c8b58275068e455a3a3c0a10ad11cee54b87470e76198c60f832302dd))) (q (q (ReplayFast.packedGroup 6 0xde1e78b2b22e606c40de81b703aa105cad884cd006e494405486670af256340669525014a114a241c4930905038e26080e2896312c407144b38966038a257c4af01c501fe03f80e289bb156407144bd8aae038a25dc60301c512b625680e2895712ac07144b7896e038a25cc5ff01c512d62fe80e2894f129c07144a5894a038a251c4a301c5128625080e2893f127c071449d893a038a24dc49b01c5126624c80e2892f125c0714495892a038a23fc47f01c512a625d80e2890b12e40714481896a038a23ec70301c50ae63a482b884931bac12443e389ba0f8a0f1d25d03c50e8e98183a280b7016c3054037868600da086c5e30219111e365844685ef108c17b430d87ee0c32234c0ab0e850df684d837c8493018c242824888c3038c2a9911b0a75116e80482a8889f12a407141d195ea2f4460d8bf314562a5c33781d0889303245ce443fa39615ac34e43f18c0a038a195c7b11c3905de0bb832a87c702e430d911a87c30acc20a842b08050f0e1e186d915650f0e06d80dd16390f0633885c880fb01f407141698ca205a21dac54f01c50e3e28b94c08713149c2c18b5a852b4554234410382060a546714359913617721aac32916e9062e0e4818b017106560e08194869b4fbc879432190de3c12119c23309ea038a13dd10125ee1454a6041e788fa038a0e8c42502b6074203bc1e702de102409381dd0c56077c408885d101601dc13d860122622e5a0f3c1e702de077431580cf077a364a0f3c16f024e0f1c58b81e7169d0c263b8816e860f547c31842af8c02115a0b7c0a102de0c1c18482af173a0acc20a838e855f02840b78309060e105415783e1031e0bcc2138ae10cf644c4893809b17d62f94a6e93130e6e1d04335860101be2cac1cd8c7500f60c9c62a8be1245a0f0c8da4309855e02841844307855e0284183830997921094211862e860f0d64a59816e855f02841aa8ae10cf60e245ce841102de449c5f287370e82037c1768b69055e2f8417880b50aaa31d44098275064219ac3fd832701c62fac0858b2b2262191403c870f06990abe0b780a106aa2b841c48b9d0cf6449c39b8be501be0bb45b4809b075a1d04208818f055e0f0c5f4896d01c50bb61928894855f198c0508389173a05bc1aa8ae117ca037c33d91270e821d1439b931303ae063c20a809b0e660f0c071832101620bac17683c1055e1ff463f812506121fd41838327165608a4281918908c205b2184c0df109222741da830886430c8463d43c38e661574989875d0e1e1c2c0a183da8783227c3fb873301422f9406f82eb28be038c18383b58a9e0c9c5f58b2b045219121c4c0a106aa426c570435981422da405981dd031e2cac194807b291a36421aac0a117ca05bc9b2881b0ffa02841aa929716d10d56050835505e22f821aac73318f602c41679368851b10dc87886ff10e20dcc14642cb90ea1d9a163c855058e36ac1648de4858f0b1c1658f84866f461c0938808864341ac22742d7985618a43bf81512a3e11047584295820e04046eb428985120efc1da8a1a851316144f6401789de005c071426b90a2038a10ac45b01c50846055851e83c7431406141db8c12038e0f18c7303b6302c14a80e3181a19cc97387cf0fa244c45d387870f221e3439b874106b2084460289070abe01cc30686151812288446a8289167217343ae421183c6076c6058c73181a19cc3e88741001a301c9738ba701be1cdc3e7878d22620a54071841118e202d42aa821709c6204c2658b7315d61fecaba92d927d2042c34185cd00f221ea0edc1e3181a19cc0ed88a104220a5407181e3082231c4406889d181a4b9c60393a5174d076e1ac8211052a038c0f18411181a076c5758c71101a22749738c0701a62e9c33585ca83b7078c14a80e30422141c0fa833681cb03940ed421183c630149d38c0c83c712040f1838903c6084414a80e318f614b41f841e383c6084414a80e3098a52ec14a80e30422120410a832105ae17d43068bd917aa078c135815d0cda52ec14a80e3042231ec0598b65082a120406e94e1103e20743f0880b210610bc89487870e6e449431a843f0a9a0eb4a3d42d7a9760a54071821105e22f4c483848083c70854240826b2976284c14a80e30422078c5178c7b0162420c10a80b925ce157c04d851b235e12f41d680a927920d62135c481042a278c108829501c6131456d8c7f024a32c457d908322521bd4217841318f6104463880b315ee2b1c135833507820f0c3c78da11f562ae404c83bf00f63112135d0830ce608544f1865d04d61ddc3c6876501c2061c2d885ad1e220264284909884d7474c2af91ae8423142c2248211101a120410a90830f0e0b5c56d92e71e222be456880ef1572026406f83bf00f609ac67a83c106b10b5e406881908920b5c1aa84810bee0f8c9738bb287c7203440c80a929c2112216bc42f0a1608442e282d7243a2f5a16bc29501c610442248811115604a4303868f05ae0f8c1ac45c5a43a2b6a285c449101a142c240452baaa2048a285d5a9052a0e24285852d07e214aa285d0830f0e44a410a80e12026154439b80d52b52056414a80a90c0252a42968c230dfa0092224c481042a02e41c4821513c608544068819089228c48988359298628b2224c481042a11221aad333090108462408211266612044068819042a) (ReplayFast.packedGroup 6 0x294433a8ca9167602d40aa80a90066426c59e80df038215841a2924303ce1dd46bb41c18d1203e20aac0f90066426c10394bd00ca055408d809482ab03e40198171011e03ca086cb79064a2eb2019c0f90cea06bc84d81d7021a08ec10883d1006605c410381c1297a54240fc8154806708ec07c80a9023600cc93380a3044108ee08680f90cea10ec628421181f219d4654810d26aa06bc84d811b1b7a18ec13480a9042214b40678220842319d40eb8b1107ae1064989843b0faa117a086c0f9042202a433a909b03ae046c9d3843b197a0434a09941d0cfe088625a820e8423185485e420f9a4204046cd41f98cba15ac9b082110c99048612e880d0fa2227439b93a5183503e684d80f922e6455c0508bd1024221f400f80c9152e07e47b780a883f307348b985b528fa476c96c8bf302b21dc419784230f120e1c0008865280e4624a8940f9a13652bc9fc80f9064a003e0078b9c81f3426ca578b61277a4ee206cc509009608ea031c0631e5e126c79d4063894e12cc794405b9b2e129c6ce40558a2e1412015c05501b2098c15182990056083c07c402b83f23b843a9802b1a6234ec6a180630dd6125c35f8d390d964bb43a88ce11a8a0b341108825105203c446b805b048a47d467982f30a0e034c9a2847480571d4c37781db1dc200ac25284b11f263f447dd86bf25da1d4416382eb1b863f4c8a086e5105240943d788d706ea3f548fa90fd0a0e160c33b912701720cec5be41f983f234f42528fca83f3127425b8d3a81b303640bb809881b303648df86ef03f2083e25287a31fad07e606c91bf0dde03e63d18d4881b30364365925301f212946a3879d1a9103e67ea879d1fad01563788055098e46fc24680d983f212c43d78fc680ab3b8413182a30532015469880d91a72113c69e929d01f233ca0fcc7af1a8d03e615182991a62098c3a987511a863514372805b06021cf206ccc430de207e407c87af0f46351c06c8d4881f307e437880f883f34bb494e87510ea633846798d451a860884843805a80ab0a641518263096212dc770802b0de21ebc3d1854f00aa3ef47e38fc9196e4a7436487610ea617947158fc30ea21afc7e280f500b6370441990ff044645041a182c10f024d4c879838f04a5015637880551fba3f6c65d80d901f30dcc07c40d98a4a011c3ac87c703f1015602a8ee10056083c976929d0ea21d4c2a98dcb1b9e37446b98dcd0e26491490c805b0dca0c046c28d89106620d408a88dd0486036439f4553a53a1bc407a8e3918d638dc2f289af03f1153e7c88f9525da4a746d980f51c41153633886b482f7028c8b3817b01d914ee33894c08a4f1a54246451b811e05da285c00708ed0bf633e859885f3142c28d82fd05f23b3a28dcdf905f6380a285cecd1da20c046fd44e18c021e121ddc0ef19dd0e9e0b787e686431dc45f242e782520b9a185c77f1a4d0b4e3dd87a50f62367400093cf1b450a3e0c7809900fa337a11fcf732ace54da0dbc1b7159645cc57841b7836e0c94578816901360f34374813f1e2506de56992e7161905a6578917315962afc0b489e700f62c349d592e714921a441854169a2e62afc586811b08fa01fc565938f06522c3456f821d07760a3c41f884310b604fc1698cc1160202c4059865f03c62922072c43101c90126934823f0dea0122071c21501c605a4447410da3b6034c9899267021a23320bbc0150236027e00a81bd26e206f40d88085079200540799243036e1a242af863b099a02a428488c102ed02162708085008200540de8526810b06dc0de8015064202141d3809e864319749a0409fa5ce0c82042c0150362027c042811b0fc500862bd8020864303bcaa78e0b06421a4222fc45f0fa114262858f3b1e92125c79743a789c207d485583a709c214249218015036206f428d81770a7647ac281453b83ea4b9c2e343a789c214249218015036206f428d83a70a160104293c9070a3f4de4239451b8a1202a2285c50b094612bc794450b9e721264796450989c200540d881bd01e74d7431d8579265603ca281ce151c22125c70744ff81ba13d60f38e1089df02d406e855502161fd43fb88190ffa1e0c9b244e38ce21a248cd84cf1d91138608d8014899b010423984c18cba36da25dc49f093240aa249c57926b9114e31e84fe886f3f047e784971fbd0d3e7df84a31f750b165d68327167d02160d880150cea082421b94bd013d00560d891db006e0f141e48bd1006e0f141e4834f018606f40d88b43010a06dc54b8af5058a02a42a58c1f0cda306c06e8c1b00f2114c3c7801509c244fc2d740158cb60c2c5be8137002a305405a86a904b90e9e1d38ec488a705dc9359114858b0f141e480c3152e06f40db8f0f058a1e5460f882b025a1f721a7c037226200dc1e480a9078a06f40db8b4308fa2f4425a8e7b1e922674774834f0ca63d32066cb2b16aa1dcc29b40a5897612d461a4037814a00dc8b980cd06524ee45b0842b088631a43a483f3246a0c6a066c3cf22e64a2477083cf019a101e66c830f8efe4e52066c3cf22e600dc03c80cd043a2a0c18788a727750c3e0d891da819b0f3c8b98037037a2da43b892891e163c4c35094830f463bac38e8000806f00dc052c0a107ad00de0d883cf16561f4c01b8a5722e62c5c2038b370cb6476c5618425061e3d9400785cf16ad)) (q (ReplayFast.packedGroup 6 0xd402f80a901422f4454b854b183d017e0028617006a187430f9173019a21b40508147064a017a0a3c0a1001d03360a380050c2e00d430f80a122e61874066805f972a017c0ff4147800a185c05440cd8652001430b8035010a187c050861d0bea051c9a580cc828f0ca445b80b32a3e1d2429b8d050e1e52e202fc54b16d1016e8b983d3079e4ee4007400580b60284002917300be0f4c9dc842f001e45c4634874907e60c7c0a0d1e90635017e04d800480b7001404d8615006a001430d8085079206f41e99129210645c433981990dea501ca6683f50cfe494c0b691212a6e54c47db847700c500d60a380a8800b084401a833b0c2a017c002808500b61c3438481410cfe19f43a987510abe1b74973892b0fa20454a66816d059e0156053805482830214973815680b7084401a86150152186c02f8005028206d41c5805a840f3d0c2598f2a80b7018c97b82a90442040407d805b040e0a9429288848443018c6918d1d1a1e127c2e18d1f0002157ca038470842300d430a861b00be00141e5821102830aac1568ccf25ee018e0318140842300d4002805f010a4b9c38681570cfa04ca0abc0ef0e4904ce4468741124d045608a855f019e13f208ad41d294a1c9201ac133010a017c0508005003e055c1e58035022a1844100c0a9037701445e84115aa3e0c2a01ac05f000a021405080c30266007c0ab81bb036a098c0c78101020e03ec100821105320a7c01a87530ea236bc5e880ef07ca032201ad41d1d8239e479b8ef91dce045424d88c71e560004023871d1a963d142bb80348423016c10380630a4a1d74023852122d5081e70884a71c2d080607d81070266021402f80a1018600141008207042254dc70b84b31c1e4bd415285210d2a18448f6848e84230dcc03880ef0ac654c48a6824f0e660fbc0c642078e4a50747a1930f09661ac43ab420180be00140428133003e055c386829904021c940388247283a0ae48bf420181424a743a883e5063a03245e8415784e63464171810701f63c6c70688c31e2e126c2598f19253a3c7a0a0cd1b1a46126468e413380be52bc05080c30266058c05486110e8d04ce04280a117a252bc0b1805081cb028406140d794a20c9c536405f800a017c06b80e51a4e186c973876f0589039609980e501ae1854054833b0c36001404280fb02820f14078819925ce0b142af83a302ae03bc10a8e0e833319cca0e87250d0e197c0d0414181ca035c02f800501f6041c19d814105c6383478d855f296d050607d810106760cac16993a7296d04ce00280d70c2a02a4072807f02660c9c0428d19078a06d468792e72ada553a099c28704da09e46918d1525aa344a072c0d70676185430d805f000a17d42c380e500fe349a072cb250b0e02a459f893914a1035e02f80050142035c3b88bd081af349c03f8b4280bf017c8ab8749013b02848ab852f2b35017e02f80f0810754c4a9b405f8c361dfc19d86150c360014042805f2aa246fc04183c5066a10649d38673086a1b740a080ef080651dca9b82b523da04ca041d55104b6558c4c98001078603bc43c405f8c2a186c0728206800b06e40de800500be186c30a833b0106035c0788369012a1f8c008809d2882508c33f867d0e2a157c2a0877a81e34b9c58840d786de1db4ab2875f01ae5104a11867d01e20fbc20c827081e31db41b683f708be4c4206bc36f007e025404ed3a723d9020e02f833b0c360014042877f0b0e020c8558e1c810703fc07b8f451b46157c1a2405f800a06f404280830c2202a4a659157003e02845e88b4300a21dc423e84311e4a3c7c2c085f9237d0016002809d003e017a04ec6110107007c05081bd057d017e0de81b91ce606cc75d8115000a02840c780a900be18842bb826307523c640f380831e3e0a8477180350e3a3c92041c4991e2e47141908f2480bf00042e19243000a06f400f8f18800b022404181bd036606e430d8615067602a40e082110cfe19f40cc82210dba035c00280f71c222054161953e800b098c0788f6705860a8477b8e771d7e3c646cb8ee500be0454065809d000903c607884211b2503c606594f3014e13ec00080f12ab61932078c7a51e31035e36e8499047603dc06b8d9d1d8a032ca7985c3014e13ec00040d781ee098c7b382a101ae361c75b8eb5019e0b0413b40d788fe1d4c06b8f211dea56fc77140d781ee03c406b8e7f2b7e39ba06bc11501ad03c66c68edf019e0b0410040d7800a166c04e80d7104a5134078913d1b1d08ee24c82631bee37cc7068e171ece0a847048e0724ea421c2cd42218abe08420ccc0830382084433e867f0c2a02a419d861b011206cc2af86dd1ec2383c75e80f71b2a032ca7980a70c9a06649d78f6a842306cc0e0822128461854054833b0c3602240418263037a06e424593a71ec2032c04e821108fe08ec78d8e791e56045424c80051e860a84773423b81fe125470742219d8203fc6fb42119e6e03fc7084207aac60c0a0e0c08502ab4b9c07740f9a29e3d12042c033118a00cc07c909b010a404c08d93bd0ee902160198085011e02240aa80f90cea32a40e092430a3e14220e0c67508761f443a88688835f11cc28440858066021484d80f926aa096433a8155015232a40d7820714da2ea458c80b5038215845d583452486079c6ea826d1b71081e07c81af064e) (q (ReplayFast.packedGroup 6 0x18041498b990fae3e2c038846703ce12f46ab404f96221ccc8ab855f010a055c001815902fa05e42f782c50b7e11bc0b080a30a89000e04180030ac2010e0e0804f028220f48ab804329563464062806f00da039c77a8ebb04de27c459b815b158503160278141107a028402194ab05c6028c68c94cb0006020c2ae80b9019601ec3608b2b16aa04ac73981e123b603aa021c0a1009e532c1608141107a000c041800701f6010c6c982e30202139c26d84e52a5e14f478f8f171e3a53dc7714043907a1bec0628043031602e426a8c570c1e423a07dc007083a030421e82e2809f07048ab94cb0566050441e800301060bcc45e8e0d01f603dc68c8d931882139c272949d007649b478c8f1f1e3a3aec969804f0dbe16ec77a84830bae5522001c14102aa20f400181c11c1a03fc78d400382aa07040a080030df6041a001c14102aa20f4a659157000652ac0e08102800720f400480072a62000c1ea94f882ab4b9c0a081b5245a499c2e3814107ba0a240aa8e3c836b05040da41078512041c78d41b585120f740da415582820a241ee8155020d07261a58eac838300dc05083d4820f557c08385510e4a00143be415793da0c9c5014107820e0a2468c415581fe05040aa855129f1055637d8e0c828f01f468f408381060f740aa808302ae02e403e81471a31055e0aa81470106055c97480a10c6d06d678d81071a31055e0788155028e157c041815707aa1ccc39281b500e20b2a0dacf191e36128468c41578abe020c28e95ab0dda1c441ee823082ab020c1444147810602620a0c141010705540418147010a42ac89b4155828e5584041c1b5010a001401b805b0676051c04181c10abe07243a8822103ee03dc0ab81550421055e458929d063a340c67b8cf105f6055a0fbc22103ee22c494e831d0b8e3372110c10101f60884258823f253a35d2110c1012892376c94e823a8393020c0e48101048608d41104243896212a46ee41c98106083c97380ef0b8e072211fc101096212946ec423b8936378a11ac1010966376a110cde702023592100c4af1a35072667b84af19fd06d604290ab000a00dc02d833b028e020c0e48b11036a1bdc11f41c9806e157c04290ab02ee001402d833b028e020c100874f0ea6088411d825908a20722110c753215655a43af89570b8e0662100c0852156001417595690ebe08d42e385028107020c8558220810703c4100855f05d6020c8a9423b8a6a0fbc86a4221a83e4a3c03481b505d608062af9100836b2c44aa5831d0abe06d41988024838307040a3800504020884108c21101f608ea110c2210402001411fcef30a1108eea378211094a04046bb4221840207040a3803700b60cec042822101ee171c18e8025046b255c1598318844300142814211a8de07dc07b8cf9092e33da100c03707d60e2a0e0c1c1006d07de6728ce7092e33a20e4cb3d14a22adc5968b3b0822150a0dac32906aa01fc5bb84ef03fd051e01b805b067602140a381a1028e0214a988147000a06d43be8147010a001401b81b522ce03bc02d833b23160acc03683d70e660d7a0dac03b0fc5051e01b805b06760014042814702ee00ec04a91ed00d2019c2af81b501fe072423184b5015107262d986d7156906d60338069036a39647138e3f1c0212f40e441b580d606d4033806903ee37fc72884970b76391c054854d088d07de24e84bd1bfa388c71d81c984da0de459941b5836a072472d849d1ca9072624084a31ca106d672c8e53093e397a0ccc1991c92394c24c8e5e8333066472284af1ca9066624b84a31c95055e16282151751051e0ab803700b60cec0028085028e47b42af8724828f171c07d862d0e4a157c06781471a42058e68e84971a35055e01b805b06760014677810702ae157c8f6816302d705ac25884a50952391487c8e4a82d73924259849b1cbe43e47294163a5da230c34a90f302c6397c2538e5282c712942548e5482af396425884a50952391c72884c71cb5051e1598521052247b41f78f728283046c01b41359cae39a424c8e4e82635544098405ba77a016c01b8085013605dc0a491730229016e02d809a819b00048b687ab0f523d2202dd173006e00149bc80cd07a605dc21590b10efe04d402d816b046a4c6c4c94135800a021469386af020232148b38da2819b0f4c0bb8dd3085642c499080cd026a1dfc69386af0202528c6d14135806e00149bc40cd806e10ac002937900b70f4c0bb90b1000a05ac3d78dde806f014402d8dd300b6014421580cd22e604d41e9803708860fcc11f8c690e92050209ac09b00a104b6050800f10d60c940ff8b6916e21dc419788b280b7014402d809a819b4f14028409d814222dc2e78ab080bf07fc1948a5680a3001404280a100be030c43e94af17a2455ca91809d024a2bd454b8bb1084e036c0968c1f019a2fcc197821f026a0eb402880a90cee15ac2d685ab072a47340ac82f503ed04d6050805f17a2021400294af22ae027409280c3152e04b460f80cd17e60cbc5d88af501b6109ca91887d038605640fb801f05e903365d880a101862a5c57a9085079604d440b81c90152022496e881b0ffa09742f98c14813b017c04280a101862bd42258a9680bf0284042805f0b9e080202fc1630862532c3a490b7003e02845e8877118d202741cc8f24800b001430f861d0c2e) (ReplayFast.packedGroup 6 0x354021870f0aba154496c943105560f641d28056818b2fcc1d78bd08183158400c80c124ce4fb2060c0710aba10041be407180861c3c00c85610aba01c406080c510ee10741f982df05ca47b415487550df2245c86f40c5883254dc16f8880818313949b9407181aa10742b080190aba154402bca9709963052021c70f003215742b08043083a09fc9f680d300ae0d1c114807109b254d415440578ac2006413f93ed005a034a021c70f0086015c069802d00e308a44104057808609fc38780d3297a54243a7818d196608a4016c7410059010e00c856104fe4fb200cc0190086015c387875500e21cb439881d280e3006402b870f008615840698755296652bc050843104964f8c83e953108b5015e021855d0ac200dc05c805729964c8c06280710c56017c093840903be204c44c806d0ac2157402b807100be006401b80b9065201ec5c98b8f09de034c566407180ae1584a658dd3273d01b60388b1680af010c00c855d0ac2015c22a915680af0284159843121aa42dc01b80b926c6000c1dc82d92a624b4c1ef82e280871584050806d003215742a8804301be03046008bfd09f2015c5d280cb2b1e2dc202bc56101823004036804322de2ba433780dd01422f242ae8bfd01be0c9c0e28b370e1e015a060c0430ac2028400c80c117ca4ed406b953b0481032e8b7842b01e2067a060c0df00da010c8b781dd0ac200642ae803701721544205832f075e030406580fb0856040458287f109f21edc9924101839e056ca6184250e7503ee01b80b910e6530c17b881b177607ac5b040cb8ac2157400c806d03ba010c8b780df0182032c20b80a1006e03c407793d1085e4ed407d800f285e061c17c40fba73a4ed43e6942f030e489c70240f1882e10ac42b824d22c5032e01b80b9075e0cbc20580a10196056ca61842505ee206c40e885b112e219c1a88085070608f413288b5162d03062ae8561006e02e41d7832f0816037c036804322de028400c86dd18622c2c0738bbf0cae10ac31c885911e60d441a490ef04361c8c5c982eb287e030206fc561014203c406f832081e315843b88bc881bf1dac021877101af1584050855d17c200dc05c806d22de2b84337912d1036225c40e880b039e13e432b87ff0aa2056c06e8c4b082e006406b93b50151035e2b2855d0ac202845f08019006e02e42a885670b6e2fa41d983e716560494a1f81a30e46040428940cb8196035c215819e81af2b0c19487f0808715840508bd10ee200dc205855d01722fcc60a865700861c3c60d80190eaa1c8c3e280d311e62bd440c946a80db15842ae803701724d6c03680a117e62a5c06f8bd080db158400c855d006e449c33d867722e650bc0c380cf0c56361a00cc56100da1d2400c9173273d006603680f10ac23c443a487370aba003c192801929ba44c422a8405015202ec5c98183171d006603680f122de15842ae803701723c442a887370e92035c1d3935b020603ec00c8bfc8207300455680df8ee2200200cc55d0ac200dc05c806d1e22154439b874901ae0e9c205800f064a03c48b787410ea2037c07d8a8b16e231d400c882e81f715843a4806d1e22003c06f855d01e245bc9ad93130f0e00dc05c85510e6e035c1d387410ea21dc407d80a90032200405d4019882a006207dc15f0cd61244300888a80334b64989916f1e2210bc2ae86dd0c8a00641a3822923da0aa4046833e81e31584036855d0aa21cdc3a480d722e621ca06bcf11006e52cc05c800f01ce0e845fe8be1076e035a073cc0117ca07cc06bc32f08160bda065cad7064e2b0a060c417056603041f082e904720c3434c952a818b2cac1948b68817745bc0fa8a77064a1fc2042c32900e32d4c98f8b4e80df45bc02f803701720c2403b406d8e9215842ae806d0aa252bc8ab8c150e6e306c5d884f90fde2bd421987410cf600b4a09834680db15845f985610aba00dc05c806d17a2010c3a883af00e21d24a57806f07b24c4c3a092d908760aac341800d09b613948c485af2a3e14c4808406f806e01ba038c5610aba01b43a7874900e1020ea8a899e80e300dc02194af00e210340e882eb059e089c0a6919f2a120812038c03701722f441d794af00e2087c1094071a95e00dc05d830500df03bc9e884f280db1584050404f809e54c40d086a4809f508c9c38724808b03c4a654003809e0214001806d00de532c0508a2b008a0ee45e8807b152e049c1ef853c80df4b9c027406d809e4b9c5a1404f8006232c8ab8b110006042406b808502ae19d4027810100fa31ec40888ab05ce0174162404fa2ae000c33a84332102455c588806d0006042406b80d5009e2cec05a82f110261fec08585551679013e8ab80031622042406b84110cea10cc027820880db455c0018b110212035c04281570cea10cc193807b00da2ea405a82f1102620443fd880b00e202a403782c50106042c06a820d02b21382041d15700ba1372037c411086617bc0ac806f041901c6a3680d5021615545d5406da2ae000c588810901ae1044042815700f6157c03680a9077e46bc1628607126d01b6588873322ae157c001810901ae0c9c208808502ae01ec33a8433009e083403782c50b7e01b2037c4110bf60e741ae83ad05de2e62036d1570cea000c2198b110212035c042815700f60c9c208804f041a52ac2af95091756))))) (q (q (q (ReplayFast.packedGroup 6 0x14c423584d0818b028406293ab0cee4f5c89386e3019245cc00e40c98efe547c05e865527560b5c077803727a238da062d131018a28ac0618568818b547c3bf84bf031e3c9489883d8817b03149f880a1017a1dfca8f801f01a2188c07d85310d864042062c0a12a3e034405e83d90efe031408485b90196401c0018cc317e62f4402b832f2136102c37080d30192211c5be94af0e6e4c52068c0a1017a030c0908746817b10ec90e916f2a3e1dfc08380371e25010e32e86190b3e16342ce957e8007010c0508002815f0264a6a4003a2de010c00180af003e3ff2057d16f0179010e021855f0231010e8b7804301a202bc330817481a3081c021c04301420344021c02922de02e41dc8042834306840e04207a2de039206fc0df0139081625284a3092e345c7868cd11e090806198838906ca4dec8a541fda61e1d5a0fbc0db027d07ce01a862683d706d479541e187de4d320efd02f1f0e410473082771f51058e0b184b1094a3ca2051c0ab014614ca01cc03908c907767188e2b092e38b20e0c1c1205101de03b8fcc83a7177c9a941cd8056169c6e341c1a076126c6b141b59a3e126c79b41a39a36128479441a1834212542508d54834340842568d5c833f1f942d281618d2a058400890f2831b15ac33883e91cda1a540b0801121e617ac2f4879521b5062e68d84ab1a45060e2568f2e82fb3494798849b1e7905e60bc8d671aaa12bc6b4417982f240bc254903482f312cc258905882c31a5c236850482bf117c3e74157840e347a0aacd2304023482080c10102aa3cbc24a8f3a82ab12ac24f8f28828743e429590f2824304bc028801f013a050c5d88847290e44c461084351836014433d80d3066604840168c150caa12d40f38fb118a23f320a1c0a117a204bc028874918d21dc42978f12825f0284097809d2262426c0548a2b15ea2f44300815d08ae201c40c94e1183504be097809d014228ac57a8bd1052a1312097c0fb013a02845e884c51022202c8988c2104fa0aba06fc12702dd02ee25c80b780fa069a04eca9701be02ec05b809c81bf426c05d40c1a00a3fb424c8ff681770304526852d0182293453b80a1150607fc05d80b71516108c1978c8b2a2e212c43283b1025d030605b8a8b14ee108c0508a83065e073c8b981ff2a2e206ca618aac816f037c02fc4552966017c0ff8a5728fa277403d9323016e030454140dfa2e607b45268aad01ba07fc0508a830ee229dc0778325042e2aa406f83c729ba38a41f987bb0f4a1cac7198e390e1a050a06fc1ff01422a0c52b805f043a037c77083c902e60c1c4ee412ba99602843a485cf0eaa1d6402780a90e1a1d2c27681ba818b0314515411182de2a0a084c77f08820544a8f8e9a820f1dfc22081512a3e3a02081c77f0882054475841019e6e3cac24c8f4281f719ec21d81d7017203ec08094c12136516a080c0a101f602e4515867b22de449c16b86550dc503ee51580f181724e9c074c0f1141e10bc074921d143103a68b989ff056203a450f840f147628fc05c8343065e1dc41d893a913d6075c8b7867b2626034c4ee940723121d140e683230f2e4cf451e876510b2198c326883106a503c621580e9143e28ec51f909b13d648740268a1881d345cc51f80e903da283a074d323143227fc19280f113ba02cc04d83c713e2156c0748a3c81e34c8c50c89ff0172199c20b8d09107203044f840e9943227fc05c8263043a05cc07440df9dc24c6c94493291eda351c1458fe881af3f543e18fd0810b09849f240779a7e126c7df4071894a125c69c406f886e0d3c24c84af1f9901b61f791fa809f00642b1401d9082028400e80b9019e18ac02781f5074e02ec093812d014207d41d3877100ed013e9e894de803b00dc8b980cf0c5600742b18dc511ca12f4618401d80320074047941c803b0074027803700323c2402bcc1b0aaa3052027c01d017202841dc8019009e010e0018ffc803b006400e803722e60284067862b0086015c6e7877f0c3a371c3d1875d0e3a374202bc03722e618ac02187c31b95010e050803728520bfc6e7951f0f5e18746e3401d8172007402184550c56017c63d88130ff62264042806d171e2e4c03d855509de01bc02b40438142233a00ec0a101ad00662b0855d0032007402180a100e2032c06bc84108aa233a065c0431ba6010c8b7856100324fb2060c21d1dc102de47e932925121ce2038c0430ac245cc05080190aba101c4204043803a1584050855d0086030c05c83b900323ff202bcb0502222b32021c5610aba010c60a80b5152d010e0218561014200742ae805716fa095460a40578ac200642ae855100ae2a5c0508c1517a2211c32c828480af158400c855100ae09d454b40578566035448b40438ac2028400e80190aba02e41dc8f03003a158405083de803b007402185610aba02842a88b7d182a306c5e880b709f21ca200ed4b300861c3c00c85610aba3c4400e80cf0c5637243dd87b90f5a1e846df8dc71b9e015c6e8401d9e221584021870f003215748b78417273a01c42e7874918d2501ca66801c80e303bc9e8800f1c6601c43d68be129622da2038c0711c65010e8b9804280e31dc43d087b91c6e38e471880578dd21a8430790fc80871574200807106fa0304038856100324fb4a8494bd008601940fe818c8087158400c93ed0182) (ReplayFast.packedGroup 6 0x7c05e80c3013a032c5e8800d1e060f2c5f981bb0ee20cbc054821f1e2622cc2b58611024a16ac785839505760a7c387802a801b030c00e8bf3019621f404e8051017a426c22488471836108c068800d182a015c265400d81a61d0498986f5087619ec4268733017e035ca039189001903962548fce81af18440b89360801b003419980d703ce02a2065c0c300a2007c0658f0281ab06140ae8eba81a3196c5e88bf317621fb45be40c9819203ec4f540c9945603248b989fe8193073c2078a3b01ba28ac07491310b9e02849da8a1f141e286439b8425064a54e2041c1ab010502ee33b936081673fcc80a901107563a6a052d0332086126482d40858d4656a2039c583171202cc551404d884a4b12024d20328aa39cc8fe80de801f003c97384390aa201240398085219a48749a385cf22e602741f9804d0151021600792e700e600dc0248019014a013c33181f50aa2306c06e808501ca2df484f809c810b4b9c01b874908720acc86a80a1191a4ddc87a81bb0e0e02a2039c00f25ce01240fa806f1456003c97381f5009200642e780c880df4b9c3a48439003248746e985cf0482026c074809d285e02a43c383ad022212e40d2404da5ce00dc48b80d5213e2e4c5b4804d16e1012600792e7009e006497380a503da048494f82e103e6198c63493d7099217943c7864100e61d2c276846d0b521c74284400f8092003c818855f029202e403793ab03ea03bc00c807d0b8e33bc0428bf102b637dc8dc92ca810b00640078049029207d4077855f017201f49d585c719de02648188673026644c4655870d0152189470b815d253e1eec6fb95271c1901be0fa800f01de006406e80e701ba006403e866f001e01249d586730abe154489880852256034440f881d064a1fec405810b016202ec5f7806f16d502ee0ad80ba80df0e8403794928177076ca9e408580fa2e7c0ed83b7062a530a024c1f500920214007855f017203bc00c807d0176171c6078a9119de02d43498d6c8177006404281f5001e03bc024855f017201f406e8cef0132319433786730aa202ec5478ba901a244ac168881b103e1ff43fd810b098a32c463f80b10afe2f2c092865d2152496434282b705f902ee03e80dd19de13e42778c6114da0e8439b83e5124e518a042c1f5001e03bc00c8085071602a427f8049010a02a4007855f1756303c54892dd06b6206a042c04903ea003c077855f0032154430a80851756171c6078a91016a1964178880d102620643fd8899038a042c31980790a221164258816b23da51ba042c00f0c2a0374337800f226201240fa80ef0ce6157c0e780190aa202145368a8f225613e432b82190742206c40f87ff03fe1cdc44b87e10aca1f442a4839f00de3f8c05884970a21021600791310092157c208865b010a2ea42a18b9e810b0374337800f226201240fa80ef0ce6157c213912b010a464440d8b750ffa0794058806f26221f443c8878d0ea21d040119117068e1c541eb406f8ce60fbc1fc82cf0d1a1cb43a781cb0f9501260fa800f01de157c024809b22e64ef406781772a6d0126007855f0172012489487410e9e1d440fa80ef003202ec89886450206041c3bf81191b063d8404c806f023e009407b81db0c9504662af80b922521d3c3a88019119e047c0678118823f105411486da820f00642af80b900fa44a43a887451e22026408383a30e2a09ac8f690f2820f157c1008024820744c42af80b922521d0421786730cfe076404d9173243a107c374802506b204540cd93c30ee61aaa05dc04900321894007855f017202a40ae8019097207d405d89991d8502ee007855f00320e2c02491290ea206ba024c00f22521d042af81f500321b749db80b9009202a408180ba8093197484191290ce615ac322860d03b21c1c0248505031a00243bc814c817700640ae8107234e02ec40e410782ba041c00c80db14e60bc440880bb9016026c1d680ba820f003c89487370abe041c5518bb7084e036c176871a8233076ca374107801e4ccc081c0dd001e07d4077801901cf0e2c27a80a8801f047c081800f021252ba007c04f020e1ccc08f8103082e4e7419c845d25c61d5439b8125075a028400c80a50aa2003c33281d5006e028421380e709ee1c1c05480e90972328a083c103020e047a081c11f006e04648b981028233027401b8118823f028408f80db0891047e0fa94868233112c06f8a2a81cf0c9c3f78b53147634240734109a0ea013a083d3ab295d040e00c8551013a028408194af273e52cc096800f01be0c944ff410384ae427c5b090e913fe034603e83ec8193061ca1786270dce3b0a051c37324be3eda02fc415053a026a016d3cd03d100a69d38028803b02f433d818128fa028c8b7805f01e2037c84d912708aa00b400e865500fa1b9c0b784c51022202c06440a38146048405e80030e924f8c27483f3023d028e93381210cf602f4332800328fa060421987cf01a60ccc264878f0e8200b42e680d100e611b405180ed22ea005c00c862704d50346189804f026e1d72064c3bd03510316a2a8eda817b02f406280a901a2032401a81210142214c5f940c9818a0324311810281a310bc90e80a5003203148b8809b082e034428d951f0efe06b2052c0c50c420294081c0a1045d029606280a481a3547c31180c90205032e09083d68193)) (q (ReplayFast.packedGroup 6 0x11cc29381ce8107383c70a84af1c2d00ee01d8039011e020c99580bd011606c40e8408b817a022c04781308117023c05e80cb0ad607040d5850c810700ec01c808f017a142201dc003007202f43868753105601440c288611e7a1f0c79f4039817a00ec01c806c8047008c08b871680cf0cf40e4403b817a032c033806b0fb618ec0434039823e020c0bb80bd031e0534045803d0232070c01c803b1d263a4474b882b095e3a6201dc5b500761c040ec85e7016a3fbc3d38ff4816b0eac78e403b816a179c7f5803b1ff102d678f882b030900e605e8177029a00f40e180390bce20ac066403982ee00f408c803f023e020c05e8f2900723e0c743803b8afa003c0b44039807a39dc05e811f010600ec01e913101b23bcc79486c501b63bdc79c8d9704ce15f42cd8a55105a02d443f803881b305dc04580bd01b1053604a84cf09ce053479d818f0b6a02f40bb811f03561eec0eccfeb1ff23fec1d58e92829b025405e81d88107032c05e80a301ae15ac35a86b70382020c04a411f819602f408f80d70d6a4a3a08fc11f03f605dc78c411f888e07ec79d87bf088e02f40fd8041207e047c75281ab0fb6053426d908903f9047e06580bd03f6111c81f804102ee04941c2811f08f207f63da904283f70104035946083f3397c4158e5283eb0024008809481673fbc2518fea814b02cc3de80a483e71b3c43041f18ad607020f6c0cb0b2504c6246932b0261073e05d856b0356073a001d37f00050216042800283d34edc001402d805a000a014c0290005079645280028087010c00141d989c6000a0a4c149000503ce079800283a3124c00141338266000a0e7c4c1000507162668002838349a400141bf8a76000a0ddc1f9000506be9b88002822b045400141ad87c6000a0c6c453000506161e080028303190c001417b871a000a04bc097000505d61f4800282e71644001416f8836000a0b1c1fb000505362a3800282734d74001411b8236000a09bc37f000504be1018002825b24ac001412b8716000a090c9050005047e16d800280bb0174001411992b2000a088d08300050096012800282174d0c0014109ab52000a083d5b90005040e809800281f732a400140f7997a000a074ccab0005039e8ff800281c3512c00140dfa416000a06ed3a70005036e871800281af46bc00140d58416000a068d1290005032e3388002819319f400140c78c1a000a061c61b000502fe30c8002817b185400140af8c26000a051c65d0005028630f8002813b19cc00140938cea000a048c55f000502363438002810f1a14001407b8d02000a03bc67f000501c6330800280df197c001406d8d12000a032c6f121c20dcc18e406183ce289202bc69508ed01469998002809f4b9c001404981c2000a01bc4f104d500ae9888002802b01dc00a80711f75007e2098370803b058c6908f3909363cb200ac07700e212c469d400d885e107a001c003002a14b40068015003a000c00f80370192037c84d812c803f000c00a842d003a075c050800d108200ac00f8cc5061e426c33d87d50cc6516c89387cf0e561d14a03816c805700340018841002a10b400e81d701420c3c331909b0cf6476ca2d93ad277a1c1c9cd4015801a000c8b9809b002a032406f802b078e012407793d1025a382a024c09b078e45c41f9842f0e9201bc334402b800645c404d801f273e07b491d401f801a032406f80a102220274196852900f62c5a00ac003013600348b980bd014200dc1e98841002a05cc7708501114e003c7058237283900369d58003801a0284001804900a2007c1ec8297005610c43a4907c8057012402b806500d60144043801f054600ac00193d11c2e382c70894af093e41d40278e1280af0144024801f052e003405083d90056000c05e80570d82459c03093d1295e382a030c66500da3224030906880af003402480bd000600ac02b80930032014400f82970cca07c4a1183ef07e653a407740578012001c01d8280803f015c02880490122021c0468019003e028c706817b29f1028e00f80910032028c78d40578092015c05e802b001a000c064801f0152057475d818502720fcc45f8e0d122e4f42048c01f01223c6c024800d0006007c4448e0d014703fc7814091801e015e0018af480a3012405e802b0cca003400180a10192007c1ef80af15ea3c8c02880d5015101462da856b0c1e1adc04894ab25a601ac0338e0d1dea3c6475d80db01ba056c1244049801a0284064801f00920f7c68c807b168501260018049001e2bd2024c00d0142032402b807d0092507468f8051017e14943a68d1b092a028c68e40bf801a000c064805700fa347c26e8d170056305483a812b295d014668f8d2300a2127c62981fd1a39015e024800d01420064387941d00a2314c3ae4051855a0aa41ec824b04a24602024c049001a032403e80190e49012600680a1003e000c68c83d90e4a345c02494af02561d3c9f140498e4a0424015c003001a028409781d08007003405080c9003e00741ec804923b6423c001809d018e0442001c02b003a003402491db2736499c00680a1003a0f640018051213603b2028c70f0d350126015800d014200741ec80c9003e02f493391db0092027408881bf018d012633c856b24960d82015c00d019201f400e80a107b2007c05e8d1911260122006c0a100a2) (q (ReplayFast.packedGroup 6 0x1c64012407b817a012c26980c30122070403b80c9037a026c0d9803501420d1409780cf29e651340538c55080219342ba87630ed2458403d8751001e013c080c13f0b8e04d203dc04b019201dc04880bd006a033c200944d014e1934a7980c3275e1f2a025c04b037a02f405080c301ba07040b7810100f61e943d8800121d63cfc24a8f32809702f40de80a9037206cc05080c301ba23140e08131022605bc027810b1e6e26740f380ef1dce012c7a28e1303ee2e6a089c36f0ebe0474abc810b0226501c15092528263554409e8f1b02021e948758000823b01ac8e482c30eb5044e76987b10f4a415a085c0310f62036200fc0a1017a07ecacc801e812f025c01a401f82ae007c0c540db882224da060cc97192212642598c9309a630f2039c1532409019e09480728097019c7bc4047808e012c06d40b38166030466d84b11995030625484b3199102ce6278c4d095e311a039c1770165002e04e80c3017e0264051807300fa002c06f93d7001e1d4406991272a9e345a005c0c3017e026400580c702de018a039c0c30087037405c401f82ae12140c1400b817e031c06180490122030c063800b01e2167c05f8099003e010c214842d07b6061c0c94043803e02fc880859f0016042c06180c701e2167404c9369019e01f414791a506b1007e05f9101018e002c2cf859d0826007cab7955d0225002e2cf859d018602fc04c80c70152010c05c910100160f7c1ee929f033a033c03e84451a3a337c0f3807280870244060400b818203242c6859d018602fc04c80a3008620ec7928c8f0c9a045c3e1800a82270ffc07ec09d02bd030606380c3017e0122018c031018102060d18495095a3472018c031092a12ac7fd407b9e2e125478c40319fe2127c7f5401b82ba04fa005c07b0036002c0d08031223601bc6a58047010100c60058d2501fa1284252904b018601f4063803081fb006c79e4081901e023203dc00b003601ec6ae8d63093e35a203dc07b090a1284822407ba0a2129c81d400b80363494005807a804f01dc06492f10096167c290851509ae193434c8027023a02f42ba407b9e7a129c7a84061812202f406182a50261002e00d817d1a4a006c0058f3d094a3d2a005c00b031e0182005d1e301921b2c64c84d70016001c04881ad2236064416a8169018e062488c89990726499423494bc80c302440d6405380ee0324326816912ba1a642384031815203c4030402780960474476958a8037006c22c802702f200c46b4906f0f423d6a018c4b31ea1009eacc80cb0de20dcc87c8c990a4601440138087027217440468027000e004432680910a0a1c7c88f91ed0d2e165c388858b02a5009e038806f23d9006e040803100f6438408980531f5e006c1378fe6803743847d78c9902c207ec29f906f1dba3d6c1c0801b106620dc87f880501fa16d406585d1018e47cc28c92f71d6637bc7c690c3004e1acc34a822321e60d0c0a940fd82c232640e490511f6e03f47334161a1c23ebc0378c9920b212dc828851502ca3d6c0b09241015216f476e4161993216d4065864d0bc23b741c0801b106e20148f9879d1d66491483240538226014c04041138102024401890350de20dcc726807b01fa40a2040cc991e62015e22280cb00ae05ec004800721e63dfc34a84710b2605d203dc0311aaa35a436586f100a60fec23a405380de1b2c64c959921f2032c0038477018e06fc28a807a8063326438080531aaa00c46b384811ac6044c6b592451a1a067c037851502ca43847ad8d3302c216d4065827b0c9a02042f084c31a21067e36a835708ea002400384451efe07b20b2c06f0a2a074a0b0c0a9248216f4688411380621ecc6b340318226176c01892f10322073a018c113018e4bdc69686bb0bb634442ec8f5b0ba2032c3808c990a3233b487080311a66020400d883321fe088c1a1879b1ad6475c1a6411383b216740fe8d6a80a73cc403e805280af067c8914053890a12a4029904b00ae11147db85211cc203d46f4405789521214029904b1932032c13d8f870506015c051856b0c9a14540b084750012001c7bf4057872243847d482a51bd2032c2da8c9900de145432685df0bc23d6c76c8381003620dc40291f301ea3abc730804b00ae0dca029c4851932073c0e481fb03fe16d406385d90bb64bdc7ad8ed71dce564c87080530d760a0c7d38381003620cc41b90ff100a088c8f9816506863aac0898f6283ff32640e781c903b2167482a81fda0de2e020ecc48b03b212220fdc0bd0186038424581d98d2a142a0e7c0b9018602f41b341c980ee032428a81690c9a17440e1c48b0912004caac41c189be3d820bbc177093e12ac74e41779d4e12547504117822e5082072c3b717e1033607280cc82d3028c064909682ab384424c8e1681cb055425280e482ab34ec2518d40826311c423986990d2e002c2ba8130829b032c05191068263032403b8009000e1414a1e864c816b055405a84b309523cb208fc6490b1e23da08cc56f0c49045e00493e081b3036408b84ab092a411a08bd023093e40da059c0b31d51036682984bb207903367ef8d3f094e3f3205ac1551e9212c479740b39d46126474f408f8f160bac5ba408b8196028c35c408987a6027a01dc03b2016125c7f8403b88f612640594039819602f407d803b0072023c04480bd08ea) (ReplayFast.packedGroup 6 0x84c09280270162007c5788073042a038c3b782250e02393c1b182a6803f052c02885a115b202a43b881e71cad0046006801080374eac004400d80124eac2e3400580124eac00c8003012202e40ed800f0b8e00e403e800900e2154408787f50ff22274405800d15c60edc0d481250b2e0012006c09d003244c449380a90e6e0ed2004c009001e024400c8003001a0264349805f004a0342006c00922e60452004c5c701de000c04880b90032003403e8c6519de015c29c924300d620ac00480831efe041a00bcf61018e022a006c01b0162005c00180910032004404c804108ea0d1c006401b81de000c04880b9003201f46b6869319dd005e07780190022005c0aa8e0e802f000c00c809904c6024434980ef0ea21d4c14d82a105d6005c00d8d7f1afa35c46b782c92b4a35da00dc0910019005e1758091001a35ca008c0190006024405c807d0775003600787188003000c000801500320044090801707b20f7c38784c9001a027409986d109d617d402780e90e5e02e41cd87870d9e0604054805d01de171c00d8b590456043200dcdfb003638da00bc0170e1e00440008015013a0174027802d0022013c00b870f01de000400a800d013a017409986cf003e171c2c387bb1cd1007e077802a802f00dc008c00d0052000400a80110e620c42008c09d2626476c00180d30e8204cc0e580108003003404e805d0032007c057800101a64c4c21d83330e9a07cc01781330da21b4c00b803306de0e6c8ec4033887600a4001803d226a4762017c02f001a000498980d30e82007c0579407006500be04e8001003e02bc21d81d70832057c15a885e8003037400f80af009e03bc01b870f002a00343918019006a00bc3ad9423083203bc16e80fd0f9200042e38878806b013c0778019004200d201bc0190042013c0778015001a027400c800301ba00dc398813305120f742e38e0c806f03bc01ac0cf284500ce06e8734802b003408893ab085e03440278019024203749b49183019e501c042813a801b00cc04e870b0266003406993130e82072c00a400d813a00cc38581330e1e000c01b800d075a0a2407894150d99003604e80330e1604cc0018037030e1c3c01a800d07ba3aea006c09d00661c2c09980030e1e003201bc019024100d600c8121013a00cc38581330e1e000c01a809b015200cc04e870b0266000c3f48042806b00341ee403380321d72016c00301de1dfc12f802b8b8e39043d68e42804301c406f40158006209a008d39b10bd00165778aed158a085c56740038236001400180a9002200ac048801524aa002488d80f7000e03ac9768cd1096a51ba00ac003002200acacc8091007600b400a8047002200ac3a98003006a02440228033068a027c01086c705d60b3c38888a9133900ce016947d002a011c25a801100561d443a98003006a02440198037041d00b60238141007d0056001802b2b324f14016805b0029011e9de8263096a000c008802b2b321d443a980350122013c01982a10536012c067808f0b06143c6e38de91bd6011c6dd404b80564ef4027803305360a8413184b500060044acc87510ea61c0404882c105d6078409792650096171c0ee404b83be171c73181f91c4e011e38981e711c100ce25a8003002200acacc80350122005401980ef0422171c8f6816b19f900fe001801100565664048803b9e0e08147854037a8a6033c159844d02ce1a9a015c003025600aa016c089013500ae2848011005602440f48f60805700ac01980cc8057000c0548037002212d401581e71ab240fc02780ef0f5a394c82180f50daa230c6f1402b896a00ac008802d277a00e60078aee805b003c55e402b80fe11f46b240218de61b1c3884011800a01b2001c0cb017a03ec008811b00060754038809703c600b409b8047223e0532001c011017a046c06580511ec2448c010804f074600e40158003001e009489340398022046c0288357017a446c7b08473009e001c898812322f64404154402b88e6001cab8911b1ec22c4401c8460804302f44274011802200acaa88021023602f405a848d0a1100ae01080bd023600ac05a403990ea1d52015c021017a046c01c847b0b6a063c07981ab036200ec3d880a48043000c008811b017a00ac41580f3030a05c40d590eb001e00840db402b817a046c00e80bd0236000c0a487510ea6024400890e1253a43ec96f806523da07440f281c71f1255141e783d105d62c440e64011817a07c40a280a30ad616a408d80cb00221c7421f4011817a046c00881f101763a1401b4011817a07c40a280a30ad616a4350811b0196123487980b30466004403a809123120dac2ef401f803201b2002c02b0142030c05e800501c207ec24595990386007c34f80110182032403b8091264d001600280a10186018406e8886800b00fc0028f04807f028401580bd00c6012c3a880d3007d012e04081ea807f013c077809d0102018c0da80770ea204b4a0789270dde5334a03816d00aa54da015c0bd0142030c0de81b90136012c0648091038200ac00788c5025a1f4449381b707ee0fbcab19477027e2bb410a8f328057012c3a7809101421d4403d80bd09a6030c0e08077019206f404d81b9006a003c02788c50e82009417582cf080200fc0158095068e1af40778861020102560fa80950a0a004c27d40258122)))) (q (q (ReplayFast.packedGroup 5 0x362006c0050012001c001800b002a189406886e3090e044483793ab1e221c340a88be3142a019c53f400b8012001c2fa80050006028c06b800b017e039c078809d27ae3c44054800d15ba2e6c0ae807d25ba207404d880b0e09003600481110f0e001405180e70006035c07893ab000e02fc09580a9001617d41de800f001a06945238f651511003e04e800502660f1c386848700610036345926e801303740028021000a002405180de8013000c05c80070bea0004312807d2262039454880db182d001e03680058032000c04880b900fa00140148007012200640068009001e490c22280b48013001c00281d701220064007801302fe486400490f301aa1a7c0084013800a024c0eb80910032000c62a92cf0fb20e5c32394bd037617b4ac581948013003c00c800503ae0244003817f243243cc34f8009002316240a681428013003c002817f27e20144002926507ee006487981d70122015c870800d000e00240019551016a026429c8341032e0f62007c005001a001c0488019001e00440f784728023028c0d7400f80321422006c0050ea2034a003c00524ce001c3a780d30009001e0048077000a024c00c81d7001a193400980110006003c0038755002e4b3c08280ad062e174c08f822c802f0064004800d00221d54987800300ee001404981d70c9a024432394bd002e1634031401788e6018a009c0030032003c00380050126024405c8099002d0046001801900ee001404981d70c9a003c003809101721d443a980130022005e005862522b64fc496783dd297a053c0c940118006003c04987090e1a00442e68721057a1702007c571001d004604981d700060042009c09303ae000c04c86470e121c34008d2cf0046174c007c56d0c49003600680ab10be0012006d26700090026002842d08860fcc04985a30122040c084809b00060064004875125be44649e380ed0c8e52f40559255003a001421681090126075c00c800300ee174c3128b352966002a004c005085a110c1f9921d012214b408181090136075c00c8003001201dc29f800d00c6026432394b3052e016423485d2801b0014081810903ae024400c8053022e16543aa4009819e024c0eb80b9010e063431d80a302e60034004819b07e2083c69f400d8c8e07141468508801333ac67484a3095e339c02b8ce4800f15cc08c4005809e006400180910172076c008800900e20014007801b16b21074062806900d600340778aef159e001c7298fe303ce1d4405480170331001e00d8005001e2d64577809115da006400180b903b600440048071083a0314034806b000e004caa7800d00fa075407785510b2e) (ReplayFast.packedGroup 3 0x5e04e8003000a023403780b900da17d4038809b075a04242968159019e069c03c941c802b46dc740815902b6042409f4013824e175419b4011813a000c002800f011a01bc05c80070136028c374863f00e20f340b1817300123a044018011000a3f6c00084dc80230274002800f011a028c003809b079a01bc03886e9001203e48b980ce801f0014001804f000201b40248377001e17c2003c007000a000c00080dd013202e425e81468017000c002800a801f12f4003400d83b602da005c001009100263b88890800f002c0048007000a000c00a80d1022210bc31286e320de44c4243841f1e221c34006877f0ee2)) (q (ReplayFast.packedGroup 2 0x23403780b9000e026c05186e90c7e01c41e6816302e601b42fa864f075a004400980150fe604a4178880d10222064405801700022b7c1fe8f1301fe0132000c09d001e000c002808d00de02e400880a3000e026c1e683ad00da17d431f807102c605cc37480150fe60bc4408880b002e04fc0ad80010019) (q (ReplayFast.packedGroup 1 0x2a4090807d000e026c05186e900da17d4038864f079a0eb4a598001001a0cdc004837b1e89003653c80db178d002e2da800a800302740018005001e) (ReplayFast.packedGroup 0 0x3c04e8003000a023403780b90016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31261 : (runProg 6 (evenMask 217) (s31261,get4 s31261 0) p31261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h62 h64 h72 h80 h88 h103 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u32 := (R u64 (R u62 (R u60 Z3277 60) 62) 64)
  have good : Claims4 f s31261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,Z7702,(R u1 Z3 1)⟩,⟨Z767,Z4967,Z767,Z767⟩,⟨(R u93 Z1496 93),(R (R Z5682 u48 48) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2252 60),Z7061,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z165,Z3641,Z165,Z165⟩,⟨Z1004,Z5120,Z1004,Z1004⟩,⟨Z1788,Z6202,Z1788,Z1788⟩,⟨(R Z2482 u128 128),(R (R Z7199 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u8 Z365 8),Z3881,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1167,Z5278,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z6743,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R (R Z7421 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z557,(R Z4452 u48 48),Z557,Z557⟩,⟨Z1380,(R Z5465 u103 103),Z1380,Z1380⟩,⟨Z2156,Z6898,Z2156,Z2156⟩,⟨(R Z2996 u124 124),Z7524,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7736,(R u65 Z32 65)⟩,⟨Z906,(R Z5002 u32 32),Z906,Z906⟩,⟨Z1553,(R (R Z5738 u32 32) u48 48),Z1553,Z1553⟩,⟨(R Z2289 u124 124),(R Z7095 u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z218,Z3683,Z218,Z218⟩,⟨Z1031,(R Z5152 u48 48),Z1031,Z1031⟩,⟨Z1825,Z6350,Z1825,Z1825⟩,⟨(R u113 Z2512 113),Z7251,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1199 u88 88),(R Z5335 u48 48),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1963,(R (R Z6786 u16 16) u80 80),Z1963,Z1963⟩,⟨(R Z2731 u125 125),(R (R Z7439 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z585,(R (R Z4534 u32 32) u48 48),Z585,Z585⟩,⟨Z1407,Z5522,Z1407,Z1407⟩,⟨Z2178,(R (R Z6942 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7582,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3514,Z7777,(R u65 Z65 65)⟩,⟨Z953,Z5058,Z953,Z953⟩,⟨(R (R Z1655 u80 80) u128 128),Z5978,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2318 109),Z7122,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z290,Z3737,Z290,Z290⟩,⟨Z1095,Z5202,Z1095,Z1095⟩,⟨Z1844,(R Z6478 u88 88),Z1844,Z1844⟩,⟨(R u49 Z2530 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z499,Z4215,Z499,Z499⟩,⟨Z1304,(R Z5367 u32 32),Z1304,Z1304⟩,⟨Z1994,(R Z6823 u88 88),Z1994,Z1994⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7459 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4627 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1440,(R Z5567 u48 48),Z1440,Z1440⟩,⟨Z2207,(R Z6972 u88 88),Z2207,Z2207⟩,⟨(R u60 Z3076 60),(R Z7646 u88 88),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,Z7824,(R u1 Z103 1)⟩,⟨Z988,Z5092,Z988,Z988⟩,⟨Z1735,Z6102,Z1735,Z1735⟩,⟨(R u109 Z2359 109),Z7153,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z316,Z3825,Z316,Z316⟩,⟨Z1139,(R Z5242 u48 48),Z1139,Z1139⟩,⟨Z1860,(R Z6719 u88 88),Z1860,Z1860⟩,⟨(R u49 Z2579 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z528,Z4322,Z528,Z528⟩,⟨Z1348,(R Z5426 u48 48),Z1348,Z1348⟩,⟨(R u120 Z2073 120),Z6857,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2921 113),(R Z7489 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4926 u32 32),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5620 u48 48),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2230,Z6998,Z2230,Z2230⟩,⟨Z3335,(R Z7668 u88 88),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,Z7710,(R u65 Z20 65)⟩,⟨(R Z773 u80 80),(R Z4971 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5710 u32 32),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2262 60),(R (R Z7069 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z181,Z3649,Z181,Z181⟩,⟨Z1008,(R Z5130 u103 103),Z1008,Z1008⟩,⟨(R Z1812 u103 103),(R (R Z6294 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2486 u80 80) u128 128),Z7212,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4079 u32 32),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1172,(R Z5286 u103 103),Z1172,Z1172⟩,⟨Z1930,Z6750,Z1930,Z1930⟩,⟨(R u120 Z2661 120),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z562,(R Z4515 u32 32),Z562,Z562⟩,⟨Z1384,(R Z5473 u103 103),Z1384,Z1384⟩,⟨Z2160,(R Z6920 u88 88),Z2160,Z2160⟩,⟨(R u60 Z3009 60),Z7548,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,Z7743,(R u1 Z37 1)⟩,⟨Z922,(R Z5006 u32 32),Z922,Z922⟩,⟨(R u93 Z1580 93),(R (R Z5763 u48 48) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2294 u124 124),(R Z7107 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1038 u88 88),(R Z5160 u48 48),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1829,Z6366,Z1829,Z1829⟩,⟨(R u113 Z2516 113),Z7266,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z472,Z4151,Z472,Z472⟩,⟨(R u8 Z1213 8),Z5345,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1970,(R (R Z6791 u16 16) u80 80),Z1970,Z1970⟩,⟨(R Z2757 u56 56),(R (R Z7444 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z591 u16 16),Z4556,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1411,(R Z5533 u32 32),Z1411,Z1411⟩,⟨Z2183,Z6949,Z2183,Z2183⟩,⟨(R u60 Z3061 60),Z7613,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,Z7797,(R u65 Z69 65)⟩,⟨Z962,Z5066,Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5994,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2324 109),Z7130,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3763,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1108,Z5213,Z1108,Z1108⟩,⟨Z1848,Z6542,Z1848,Z1848⟩,⟨(R u113 Z2550 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z503,Z4227,Z503,Z503⟩,⟨Z1316,(R Z5377 u48 48),Z1316,Z1316⟩,⟨Z1999,(R Z6827 u88 88),Z1999,Z1999⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7468 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4675 u48 48),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1445,(R Z5593 u48 48),Z1445,Z1445⟩,⟨Z2212,(R Z6976 u88 88),Z2212,Z2212⟩,⟨(R u127 Z3255 127),(R Z7650 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z5096,Z992,Z992⟩,⟨Z1752,Z6118,Z1752,Z1752⟩,⟨Z2382,Z7160,Z2382,Z2382⟩⟩,⟨⟨(R Z347 u72 72),Z3859,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1143 u88 88),(R Z5253 u48 48),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1864,Z6724,Z1864,Z1864⟩,⟨(R u49 Z2590 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z541,(R Z4378 u32 32),Z541,Z541⟩,⟨Z1354,(R Z5438 u48 48),Z1354,Z1354⟩,⟨(R u45 Z2090 45),Z6869,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2939 113),Z7496,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z715,Z4931,Z715,Z715⟩,⟨(R u29 Z1474 29),(R Z5633 u48 48),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2236,Z7017,Z2236,Z2236⟩,⟨Z3351,(R Z7675 u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,Z7715,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4980 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5718 u32 32),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2272,(R (R Z7073 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨(R Z188 u72 72),Z3656,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1017,(R (R Z5140 u32 32) u103 103),Z1017,Z1017⟩,⟨(R Z1817 u103 103),(R (R Z6310 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2495 49),Z7238,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4095,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1190,(R Z5316 u32 32),Z1190,Z1190⟩,⟨Z1946,Z6774,Z1946,Z1946⟩,⟨(R Z2678 u124 124),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z567,(R (R Z4523 u32 32) u103 103),Z567,Z567⟩,⟨Z1391,(R Z5482 u103 103),Z1391,Z1391⟩,⟨Z2166,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2166,Z2166⟩,⟨(R u127 Z3042 127),(R Z7568 u88 88),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7750,(R u1 Z41 1)⟩,⟨Z927,Z5015,Z927,Z927⟩,⟨(R u93 Z1590 93),(R (R Z5791 u48 48) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2302 45),(R Z7111 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨(R u29 Z1044 29),(R Z5178 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R Z6402 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z7275,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z486,Z4163,Z486,Z486⟩,⟨(R u29 Z1266 29),Z5354,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1974,(R Z6806 u88 88),Z1974,Z1974⟩,⟨(R u120 Z2773 120),(R (R Z7448 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z599,Z4563,Z599,Z599⟩,⟨(R u60 Z1417 60),(R (R Z5537 u32 32) u48 48),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2187,Z6956,Z2187,Z2187⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7634 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,Z7803,(R u1 Z89 1)⟩,⟨Z970,(R Z5077 u32 32),Z970,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6014,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2334 45),Z7137,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z298,Z3794,Z298,Z298⟩,⟨Z1117,Z5225,Z1117,Z1117⟩,⟨Z1852,Z6586,Z1852,Z1852⟩,⟨(R u113 Z2554 113),(R Z7339 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z508,Z4262,Z508,Z508⟩,⟨Z1329,(R Z5391 u103 103),Z1329,Z1329⟩,⟨Z2030,Z6841,Z2030,Z2030⟩,⟨(R u120 Z2872 120),(R (R Z7474 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4909,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1453,(R (R Z5603 u32 32) u48 48),Z1453,Z1453⟩,⟨Z2217,(R Z6980 u88 88),Z2217,Z2217⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7655 u88 88),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z996,Z5106,Z996,Z996⟩,⟨Z1759,Z6138,Z1759,Z1759⟩,⟨(R u109 Z2409 109),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3868,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1147 u88 88),(R Z5261 u32 32),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1868,Z6735,Z1868,Z1868⟩,⟨(R u113 Z2604 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z545,(R Z4403 u48 48),Z545,Z545⟩,⟨Z1358,(R Z5449 u48 48),Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6888,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7505 u88 88),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4947 u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5655 u32 32) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2240,Z7028,Z2240,Z2240⟩,⟨Z3361,Z7691,Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,Z7730,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4986 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5726 u32 32) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2279,(R (R Z7077 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨(R Z192 u72 72),Z3675,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1024,Z5148,Z1024,Z1024⟩,⟨Z1821,(R (R Z6330 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2508 113),Z7242,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4123,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1195 u88 88),(R Z5329 u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1957,(R (R Z6782 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u113 Z2714 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z574,(R Z4528 u32 32),Z574,Z574⟩,⟨Z1395,(R Z5510 u32 32),Z1395,Z1395⟩,⟨Z2174,(R (R Z6938 u16 16) u80 80),Z2174,Z2174⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7572 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,Z7770,(R u1 Z45 1)⟩,⟨Z933,(R Z5030 u103 103),Z933,Z933⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5962,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2313 109),(R Z7116 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z267,Z3722,Z267,Z267⟩,⟨(R u93 Z1082 93),Z5198,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R Z6458 u88 88),Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z492,Z4194,Z492,Z492⟩,⟨(R u93 Z1287 93),(R Z5363 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1983,(R Z6819 u88 88),Z1983,Z1983⟩,⟨Z2803,(R (R Z7454 u16 16) u80 80),Z2803,Z2803⟩⟩,⟨⟨Z606,(R Z4591 u103 103),Z606,Z606⟩,⟨Z1427,Z5553,Z1427,Z1427⟩,⟨Z2197,Z6962,Z2197,Z2197⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7640 u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,Z7818,(R u1 Z99 1)⟩,⟨Z983,Z5088,Z983,Z983⟩,⟨Z1712,(R Z6054 u88 88),Z1712,Z1712⟩,⟨(R u45 Z2338 45),Z7145,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z304 8),Z3816,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1121,(R Z5236 u32 32),Z1121,Z1121⟩,⟨Z1856,Z6614,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z7378,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z512,(R Z4294 u48 48),Z512,Z512⟩,⟨Z1341,(R Z5420 u32 32),Z1341,Z1341⟩,⟨(R u8 Z2043 8),Z6849,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z7480 u16 16) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4913 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1462 u124 124),Z5611,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2223,Z6992,Z2223,Z2223⟩,⟨Z3320,(R Z7660 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z1000,Z5115,Z1000,Z1000⟩,⟨Z1763,(R (R Z6174 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u109 Z2421 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z357 8),Z3876,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1154,(R Z5269 u103 103),Z1154,Z1154⟩,⟨(R u45 Z1873 45),Z6739,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z550,Z4443,Z550,Z550⟩,⟨Z1368,(R Z5457 u32 32),Z1368,Z1368⟩,⟨Z2144,Z6894,Z2144,Z2144⟩,⟨Z2992,Z7513,Z2992,Z2992⟩⟩,⟨⟨(R Z746 u16 16),(R Z4958 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5667 u48 48),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2245 60),Z7055,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3394,Z7698,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,Z7705,(R u1 Z6 1)⟩,⟨Z768,(R Z4968 u32 32),Z768,Z768⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5693 u48 48),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2256 60),Z7064,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z175,Z3642,Z175,Z175⟩,⟨Z1005,(R Z5122 u48 48),Z1005,Z1005⟩,⟨Z1789,(R (R Z6234 u16 16) u80 80),Z1789,Z1789⟩,⟨(R Z2483 u80 80),(R (R Z7200 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u8 Z366 8),Z4051,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1169,Z5279,Z1169,Z1169⟩,⟨(R u109 Z1917 109),Z6744,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2648 60),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z559,Z4487,Z559,Z559⟩,⟨Z1381,Z5466,Z1381,Z1381⟩,⟨Z2157,(R (R Z6902 u16 16) u80 80),Z2157,Z2157⟩,⟨(R Z2997 u126 126),Z7532,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7738,(R u65 Z34 65)⟩,⟨Z907,(R Z5003 u32 32),Z907,Z907⟩,⟨(R u29 Z1564 29),(R Z5753 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2291 u124 124),Z7098,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1035,(R Z5157 u103 103),Z1035,Z1035⟩,⟨Z1826,(R Z6354 u88 88),Z1826,Z1826⟩,⟨(R u113 Z2513 113),Z7257,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z455,(R Z4146 u32 32),Z455,Z455⟩,⟨Z1202,Z5340,Z1202,Z1202⟩,⟨Z1966,(R (R Z6787 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2734,(R (R Z7440 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4535 u32 32) u48 48),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1408,Z5526,Z1408,Z1408⟩,⟨Z2179,(R (R Z6943 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7590,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,Z7779,(R u65 Z66 65)⟩,⟨Z957,Z5063,Z957,Z957⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5982 u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2319 109),Z7125,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z291,Z3738,Z291,Z291⟩,⟨Z1096,(R Z5203 u48 48),Z1096,Z1096⟩,⟨Z1845,Z6521,Z1845,Z1845⟩,⟨(R u49 Z2531 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z500,Z4219,Z500,Z500⟩,⟨Z1307,(R (R Z5368 u32 32) u48 48),Z1307,Z1307⟩,⟨Z1995,(R Z6824 u88 88),Z1995,Z1995⟩,⟨(R u120 Z2817 120),(R (R Z7462 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4631 u48 48) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1441,(R Z5572 u48 48),Z1441,Z1441⟩,⟨Z2209,(R Z6973 u88 88),Z2209,Z2209⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z7647 u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7830,(R u1 Z104 1)⟩,⟨Z989,Z5093,Z989,Z989⟩,⟨Z1736,Z6106,Z1736,Z1736⟩,⟨(R u109 Z2360 109),Z7154,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z320,Z3830,Z320,Z320⟩,⟨Z1140,(R Z5247 u32 32),Z1140,Z1140⟩,⟨Z1861,Z6720,Z1861,Z1861⟩,⟨(R u49 Z2587 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z531,(R Z4326 u32 32),Z531,Z531⟩,⟨Z1349,(R Z5432 u32 32),Z1349,Z1349⟩,⟨(R (R Z2078 u72 72) u103 103),Z6858,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),Z7490,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4927,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5625 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2231,Z7002,Z2231,Z2231⟩,⟨Z3337,(R Z7669 u88 88),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,Z7712,(R u65 Z21 65)⟩,⟨(R Z774 u80 80),Z4972,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5711 u32 32),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2264 u48 48),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨Z182,Z3651,Z182,Z182⟩,⟨Z1009,(R Z5133 u48 48),Z1009,Z1009⟩,⟨(R Z1813 u103 103),(R (R (R Z6301 u16 16) u80 80) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2487 u80 80) u128 128),Z7224,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4083,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1173,(R (R Z5287 u48 48) u103 103),Z1173,Z1173⟩,⟨Z1936,Z6751,Z1936,Z1936⟩,⟨(R u120 Z2666 120),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z563,(R Z4518 u32 32),Z563,Z563⟩,⟨Z1385,Z5474,Z1385,Z1385⟩,⟨Z2162,Z6922,Z2162,Z2162⟩,⟨Z3015,Z7549,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,Z7745,(R u1 Z38 1)⟩,⟨Z923,(R (R Z5007 u32 32) u48 48),Z923,Z923⟩,⟨(R u93 Z1581 93),(R Z5769 u48 48),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2297 45),(R Z7108 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1040 u88 88),(R Z5166 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1830,Z6374,Z1830,Z1830⟩,⟨(R u113 Z2517 113),Z7267,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z475,Z4152,Z475,Z475⟩,⟨(R (R Z1223 u32 32) u56 56),(R Z5347 u48 48),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z1971,(R Z6794 u88 88),Z1971,Z1971⟩,⟨(R u120 Z2763 120),(R (R Z7445 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z593,(R Z4558 u103 103),Z593,Z593⟩,⟨Z1412,(R (R Z5534 u32 32) u103 103),Z1412,Z1412⟩,⟨Z2184,Z6950,Z2184,Z2184⟩,⟨(R u60 Z3062 60),Z7614,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3538,Z7798,(R u65 Z70 65)⟩,⟨Z967,Z5067,Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5998,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),Z7131,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3767,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1111,Z5215,Z1111,Z1111⟩,⟨Z1849,Z6546,Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z504,Z4231,Z504,Z504⟩,⟨Z1321,Z5383,Z1321,Z1321⟩,⟨Z2000,Z6831,Z2000,Z2000⟩,⟨(R u127 Z2828 127),(R (R Z7469 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z618,Z4906,Z618,Z618⟩,⟨Z1447,(R Z5599 u32 32),Z1447,Z1447⟩,⟨Z2213,(R Z6977 u88 88),Z2213,Z2213⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7652 u88 88),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R Z5097 u48 48),Z993,Z993⟩,⟨Z1753,(R Z6122 u88 88),Z1753,Z1753⟩,⟨(R u45 Z2393 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3860,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1144 u88 88),(R Z5258 u32 32),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1865,Z6725,Z1865,Z1865⟩,⟨(R u49 Z2591 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z542,(R Z4379 u32 32),Z542,Z542⟩,⟨Z1355,(R Z5443 u32 32),Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z6875,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z7498,Z2946,Z2946⟩⟩,⟨⟨(R Z718 u80 80),(R Z4932 u48 48),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5638 u48 48),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2237,Z7018,Z2237,Z2237⟩,⟨Z3352,Z7688,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z7716,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4981,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5719 u32 32),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2273,(R (R Z7074 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨(R Z189 u72 72),Z3658,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1018,(R Z5141 u32 32),Z1018,Z1018⟩,⟨Z1818,(R (R Z6314 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2505 49),Z7239,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,⟨Z1191,Z5318,Z1191,Z1191⟩,⟨Z1948,(R (R Z6779 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z568,(R (R Z4524 u32 32) u103 103),Z568,Z568⟩,⟨Z1392,(R (R Z5483 u48 48) u103 103),Z1392,Z1392⟩,⟨Z2170,(R (R Z6935 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u127 Z3043 127),(R Z7569 u88 88),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,Z7751,(R u1 Z42 1)⟩,⟨Z930,(R Z5016 u48 48),Z930,Z930⟩,⟨(R u93 Z1591 93),(R (R Z5823 u48 48) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2303 45),(R Z7112 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3718,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1070 93),Z5194,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z6414,Z1834,Z1834⟩,⟨Z2522,Z7278,Z2522,Z2522⟩⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,⟨(R u29 Z1267 29),(R Z5355 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1975,Z6813,Z1975,Z1975⟩,⟨(R u120 Z2776 120),(R (R Z7450 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z600,Z4564,Z600,Z600⟩,⟨Z1421,(R Z5543 u103 103),Z1421,Z1421⟩,⟨Z2188,(R Z6959 u88 88),Z2188,Z2188⟩,⟨(R u60 Z3066 60),(R Z7635 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3545,Z7805,(R u1 Z90 1)⟩,⟨Z971,Z5079,Z971,Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6018,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7138,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R Z299 u72 72),Z3799,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1118,Z5228,Z1118,Z1118⟩,⟨Z1853,Z6589,Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z7345,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z509,(R Z4270 u32 32),Z509,Z509⟩,⟨Z1330,(R (R Z5392 u48 48) u103 103),Z1330,Z1330⟩,⟨Z2031,Z6842,Z2031,Z2031⟩,⟨(R u120 Z2878 120),(R (R Z7475 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4910 u32 32),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1456,Z5608,Z1456,Z1456⟩,⟨Z2219,Z6982,Z2219,Z2219⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7656 u88 88),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z997,(R Z5107 u103 103),Z997,Z997⟩,⟨Z1760,Z6142,Z1760,Z1760⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7191 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z352 u103 103),Z3873,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1148,(R Z5262 u32 32),Z1148,Z1148⟩,⟨Z1869,(R Z6736 u88 88),Z1869,Z1869⟩,⟨(R u113 Z2605 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z546,(R Z4404 u48 48),Z546,Z546⟩,⟨Z1359,(R Z5454 u32 32),Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R Z6889 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),(R Z7506 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z722,Z4953,Z722,Z722⟩,⟨(R u93 Z1486 93),(R (R Z5658 u32 32) u48 48),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,(R (R Z7038 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3366,Z7694,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3462,Z7733,(R u65 Z29 65)⟩,⟨Z883,(R Z4991 u32 32),Z883,Z883⟩,⟨(R u93 Z1532 93),(R (R (R Z5727 u32 32) u48 48) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2281,(R (R Z7078 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨(R Z193 u72 72),Z3677,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1025,(R Z5149 u103 103),Z1025,Z1025⟩,⟨Z1822,(R (R Z6337 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2509 113),Z7245,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4126,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1196 u88 88),Z5330,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1960,(R (R Z6783 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u113 Z2719 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z579,(R Z4531 u32 32),Z579,Z579⟩,⟨Z1396,(R Z5513 u103 103),Z1396,Z1396⟩,⟨Z2175,(R (R Z6939 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u60 Z3054 60),(R Z7575 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,Z7771,(R u65 Z62 65)⟩,⟨Z934,(R (R Z5031 u48 48) u103 103),Z934,Z934⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5966,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2314 109),Z7119,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z281,Z3726,Z281,Z281⟩,⟨(R u93 Z1083 93),Z5199,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R Z6462 u88 88),Z1838,Z1838⟩,⟨(R u49 Z2526 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z496,Z4198,Z496,Z496⟩,⟨(R u93 Z1292 93),(R Z5364 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1984,(R Z6820 u88 88),Z1984,Z1984⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z7455 u16 16) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z607,Z4595,Z607,Z607⟩,⟨(R u60 Z1428 60),(R Z5554 u48 48),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2198,Z6964,Z2198,Z2198⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7643 u88 88),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,Z7820,(R u1 Z100 1)⟩,⟨Z984,Z5089,Z984,Z984⟩,⟨Z1723,Z6070,Z1723,Z1723⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7146,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u8 Z308 8),Z3818,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1128,Z5237,Z1128,Z1128⟩,⟨Z1857,Z6630,Z1857,Z1857⟩,⟨Z2574,Z7379,Z2574,Z2574⟩⟩,⟨⟨Z518,(R Z4296 u48 48),Z518,Z518⟩,⟨Z1344,Z5422,Z1344,Z1344⟩,⟨Z2067,Z6850,Z2067,Z2067⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7481 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4915,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1463 u124 124),(R Z5612 u48 48),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2224,Z6994,Z2224,Z2224⟩,⟨Z3325,(R Z7664 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3632,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1001,Z5117,Z1001,Z1001⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7195 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u8 Z359 8),Z3877,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1155,Z5270,Z1155,Z1155⟩,⟨(R u45 Z1885 45),Z6740,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2615 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z551,Z4447,Z551,Z551⟩,⟨Z1370,(R Z5458 u32 32),Z1370,Z1370⟩,⟨Z2150,Z6895,Z2150,Z2150⟩,⟨(R (R Z2993 u124 124) u126 126),Z7515,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4959,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1491 93),Z5674,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2246,(R Z7056 u88 88),Z2246,Z2246⟩,⟨Z3395,Z7699,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3427,Z7706,(R u1 Z18 1)⟩,⟨(R Z771 u80 80),Z4969,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1500,(R Z5708 u32 32),Z1500,Z1500⟩,⟨Z2257,Z7065,Z2257,Z2257⟩⟩,⟨⟨Z176,Z3644,Z176,Z176⟩,⟨Z1006,Z5128,Z1006,Z1006⟩,⟨Z1791,Z6238,Z1791,Z1791⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7203 u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z369 8),Z4058,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1170,(R Z5280 u48 48),Z1170,Z1170⟩,⟨(R Z1920 u103 103),Z6745,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2651 u56 56),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z560,(R Z4495 u48 48),Z560,Z560⟩,⟨Z1382,Z5467,Z1382,Z1382⟩,⟨Z2158,(R Z6905 u88 88),Z2158,Z2158⟩,⟨(R (R Z2998 u124 124) u126 126),Z7534,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7741,Z35⟩,⟨Z920,(R (R Z5004 u32 32) u103 103),Z920,Z920⟩,⟨(R u29 Z1565 29),Z5754,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2292 u124 124),Z7099,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1036 u88 88),Z5158,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1827,Z6358,Z1827,Z1827⟩,⟨(R u113 Z2514 113),Z7258,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z459,(R Z4147 u32 32),Z459,Z459⟩,⟨(R u8 Z1204 8),(R Z5341 u32 32),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1968,(R (R Z6788 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u62 Z2752 62),(R (R Z7441 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4536 u32 32) u48 48),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1409,(R Z5527 u48 48),Z1409,Z1409⟩,⟨Z2180,(R (R Z6944 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7605,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,Z7782,(R u65 Z67 65)⟩,⟨Z959,Z5064,Z959,Z959⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5986,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2321 109),Z7128,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z292,Z3741,Z292,Z292⟩,⟨Z1106,(R Z5211 u32 32),Z1106,Z1106⟩,⟨Z1846,Z6534,Z1846,Z1846⟩,⟨(R u49 Z2532 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z501,(R Z4222 u103 103),Z501,Z501⟩,⟨Z1309,Z5375,Z1309,Z1309⟩,⟨Z1996,(R Z6825 u88 88),Z1996,Z1996⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7465 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z615,Z4651,Z615,Z615⟩,⟨Z1442,(R Z5587 u32 32),Z1442,Z1442⟩,⟨Z2210,(R Z6974 u88 88),Z2210,Z2210⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7648 u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,Z7834,(R u65 Z115 65)⟩,⟨Z990,(R Z5094 u103 103),Z990,Z990⟩,⟨Z1737,(R (R Z6110 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u109 Z2362 109),Z7155,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z340,Z3839,Z340,Z340⟩,⟨Z1141,Z5248,Z1141,Z1141⟩,⟨Z1862,Z6721,Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z536,(R Z4351 u48 48),Z536,Z536⟩,⟨Z1350,Z5433,Z1350,Z1350⟩,⟨Z2083,Z6863,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z7494,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4929 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5627 u48 48) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2232,Z7004,Z2232,Z2232⟩,⟨Z3339,(R Z7670 u88 88),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z7713,(R u65 Z22 65)⟩,⟨Z776,Z4973,Z776,Z776⟩,⟨(R u29 Z1508 29),(R (R Z5712 u32 32) u48 48),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2269,(R (R Z7071 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨Z183,Z3652,Z183,Z183⟩,⟨Z1014,(R Z5138 u32 32),Z1014,Z1014⟩,⟨(R Z1814 u103 103),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2490 49),(R Z7231 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4087,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1186,(R Z5293 u48 48),Z1186,Z1186⟩,⟨Z1937,Z6759,Z1937,Z1937⟩,⟨(R u120 Z2667 120),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z564,(R Z4519 u32 32),Z564,Z564⟩,⟨Z1388,Z5475,Z1388,Z1388⟩,⟨Z2164,(R (R Z6932 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u127 Z3037 127),Z7552,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,Z7748,(R u1 Z39 1)⟩,⟨Z925,(R Z5013 u103 103),Z925,Z925⟩,⟨(R u93 Z1582 93),(R Z5774 u48 48),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2298 45),(R Z7109 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3712,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1041 u88 88),(R (R Z5167 u48 48) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1831,Z6378,Z1831,Z1831⟩,⟨(R u113 Z2518 113),Z7269,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z478,Z4155,Z478,Z478⟩,⟨Z1254,(R Z5352 u32 32),Z1254,Z1254⟩,⟨Z1972,Z6801,Z1972,Z1972⟩,⟨(R u120 Z2764 120),(R (R Z7446 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z594,(R Z4559 u103 103),Z594,Z594⟩,⟨Z1413,(R Z5535 u32 32),Z1413,Z1413⟩,⟨Z2185,Z6952,Z2185,Z2185⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7615,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,Z7799,(R u65 Z71 65)⟩,⟨Z968,(R Z5068 u48 48),Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6002,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7132,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z296 u72 72),Z3773,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1114,(R Z5217 u48 48),Z1114,Z1114⟩,⟨Z1850,Z6570,Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z7320 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z506,(R Z4235 u48 48),Z506,Z506⟩,⟨Z1322,Z5384,Z1322,Z1322⟩,⟨Z2001,Z6839,Z2001,Z2001⟩,⟨(R u120 Z2867 120),(R (R Z7471 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4907,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,(R (R Z5600 u32 32) u103 103),Z1450,Z1450⟩,⟨Z2214,(R Z6978 u88 88),Z2214,Z2214⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7653 u88 88),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z994,(R Z5104 u32 32),Z994,Z994⟩,⟨Z1755,Z6130,Z1755,Z1755⟩,⟨(R u45 Z2395 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3861,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1145 u88 88),(R Z5259 u32 32),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1866,Z6726,Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z543,(R Z4390 u103 103),Z543,Z543⟩,⟨Z1356,Z5444,Z1356,Z1356⟩,⟨(R u109 Z2115 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2952 62),(R Z7501 u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4941 u32 32),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5653 u32 32),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2238,Z7019,Z2238,Z2238⟩,⟨Z3357,Z7689,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z7720,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4983 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5720 u32 32) u48 48),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2275,(R (R Z7075 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨(R Z190 u72 72),Z3671,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1019,(R Z5142 u32 32),Z1019,Z1019⟩,⟨Z1819,(R (R Z6318 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2506 113),Z7240,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4103 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1192,Z5321,Z1192,Z1192⟩,⟨Z1951,(R (R Z6780 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u113 Z2708 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z569,(R Z4526 u32 32),Z569,Z569⟩,⟨Z1393,(R Z5489 u48 48),Z1393,Z1393⟩,⟨Z2171,(R (R Z6936 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u127 Z3044 127),(R Z7570 u88 88),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,Z7754,(R u1 Z43 1)⟩,⟨Z931,Z5023,Z931,Z931⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5838 u48 48),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2306 45),(R Z7113 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3719,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1076 93),Z5196,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z6418,Z1835,Z1835⟩,⟨(R u49 Z2523 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z489,(R Z4171 u48 48),Z489,Z489⟩,⟨(R u93 Z1281 93),Z5357,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z6815,Z1976,Z1976⟩,⟨(R Z2785 u126 126),(R (R Z7451 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z601,Z4567,Z601,Z601⟩,⟨(R u60 Z1422 60),(R Z5546 u48 48),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,Z6960,Z2189,Z2189⟩,⟨(R u60 Z3067 60),(R Z7636 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,Z7809,(R u1 Z91 1)⟩,⟨Z979,Z5081,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6022,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2336 45),Z7139,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z300,Z3800,Z300,Z300⟩,⟨Z1119,Z5229,Z1119,Z1119⟩,⟨Z1854,Z6602,Z1854,Z1854⟩,⟨(R u113 Z2556 113),Z7370,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z510,Z4274,Z510,Z510⟩,⟨Z1333,(R Z5398 u48 48),Z1333,Z1333⟩,⟨(R u8 Z2034 8),Z6843,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7476 u16 16) u80 80),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4911,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1460,(R Z5609 u103 103),Z1460,Z1460⟩,⟨Z2220,Z6983,Z2220,Z2220⟩,⟨Z3317,(R Z7657 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z998,Z5109,Z998,Z998⟩,⟨Z1761,Z6146,Z1761,Z1761⟩,⟨(R u109 Z2412 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z354 8),Z3874,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1149,(R (R Z5263 u32 32) u48 48),Z1149,Z1149⟩,⟨Z1870,Z6737,Z1870,Z1870⟩,⟨(R u113 Z2612 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z547,(R Z4427 u32 32),Z547,Z547⟩,⟨Z1360,(R Z5455 u32 32),Z1360,Z1360⟩,⟨Z2133,Z6891,Z2133,Z2133⟩,⟨(R u62 Z2965 62),(R Z7509 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z724,(R Z4955 u32 32),Z724,Z724⟩,⟨(R u93 Z1487 93),Z5663,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2242,Z7042,Z2242,Z2242⟩,⟨Z3392,Z7695,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3463,Z7734,(R u65 Z30 65)⟩,⟨Z894,Z4995,Z894,Z894⟩,⟨(R u93 Z1534 93),(R Z5732 u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2283,(R (R Z7079 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨Z194,Z3680,Z194,Z194⟩,⟨Z1029,Z5150,Z1029,Z1029⟩,⟨Z1823,(R (R Z6341 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u113 Z2510 113),Z7248,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1197 u88 88),(R Z5332 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1961,(R (R Z6784 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u113 Z2720 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z580,(R Z4532 u32 32),Z580,Z580⟩,⟨Z1402,(R Z5516 u48 48),Z1402,Z1402⟩,⟨Z2176,(R (R Z6940 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u60 Z3055 60),Z7579,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,Z7773,(R u65 Z63 65)⟩,⟨Z936,(R Z5037 u48 48),Z936,Z936⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5970 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2315 109),Z7120,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z282,Z3733,Z282,Z282⟩,⟨(R u93 Z1088 93),(R Z5200 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1840,(R Z6466 u88 88),Z1840,Z1840⟩,⟨(R u49 Z2528 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z497,(R Z4210 u32 32),Z497,Z497⟩,⟨(R u93 Z1293 93),(R (R Z5365 u32 32) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1989,(R Z6821 u88 88),Z1989,Z1989⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7456 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z611,Z4599,Z611,Z611⟩,⟨(R u60 Z1429 60),(R Z5560 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2199,Z6966,Z2199,Z2199⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7644 u88 88),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,Z7821,(R u1 Z101 1)⟩,⟨Z985,Z5090,Z985,Z985⟩,⟨Z1729,Z6081,Z1729,Z1729⟩,⟨(R u109 Z2356 109),Z7147,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z309 8),Z3821,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1131,(R Z5239 u103 103),Z1131,Z1131⟩,⟨Z1858,Z6713,Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z7383,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z519,Z4314,Z519,Z519⟩,⟨Z1345,(R Z5423 u103 103),Z1345,Z1345⟩,⟨(R u120 Z2068 120),Z6851,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7484 u16 16) u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z671,(R Z4916 u48 48),Z671,Z671⟩,⟨(R Z1464 u124 124),Z5618,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2225,Z6995,Z2225,Z2225⟩,⟨Z3328,(R Z7665 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3633,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1002,Z5118,Z1002,Z1002⟩,⟨Z1770,(R Z6186 u88 88),Z1770,Z1770⟩,⟨Z2466,(R (R Z7196 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u8 Z360 8),Z3878,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1158,Z5271,Z1158,Z1158⟩,⟨(R u45 Z1886 45),Z6741,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2616 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z555,(R Z4450 u48 48),Z555,Z555⟩,⟨Z1374,(R (R Z5459 u32 32) u48 48),Z1374,Z1374⟩,⟨Z2151,Z6896,Z2151,Z2151⟩,⟨(R (R Z2994 u124 124) u126 126),Z7516,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4960,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5675 u48 48),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2250 60),Z7059,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3397,Z7700,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3432,Z7709,(R u65 Z19 65)⟩,⟨(R Z772 u80 80),Z4970,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5709 u32 32) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2258 60),(R (R Z7068 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z177,Z3645,Z177,Z177⟩,⟨Z1007,Z5129,Z1007,Z1007⟩,⟨Z1800,Z6262,Z1800,Z1800⟩,⟨(R (R Z2485 u80 80) u128 128),Z7206,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z372 8),Z4062,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1171,(R Z5285 u103 103),Z1171,Z1171⟩,⟨Z1924,(R (R Z6749 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u120 Z2660 120),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z561,(R Z4496 u48 48),Z561,Z561⟩,⟨Z1383,(R Z5468 u48 48),Z1383,Z1383⟩,⟨Z2159,(R (R Z6917 u16 16) u80 80),Z2159,Z2159⟩,⟨Z2999,Z7547,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z7742,(R u1 Z36 1)⟩,⟨Z921,(R Z5005 u32 32),Z921,Z921⟩,⟨(R u29 Z1567 29),(R Z5756 u48 48),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2293 u124 124),Z7100,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3707,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1037 u88 88),Z5159,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1828,Z6362,Z1828,Z1828⟩,⟨(R u113 Z2515 113),Z7259,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z471,(R Z4148 u32 32),Z471,Z471⟩,⟨(R u8 Z1207 8),Z5342,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1969,(R (R Z6790 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u62 Z2754 62),(R (R Z7442 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z590 u16 16),Z4555,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1410,(R Z5532 u32 32),Z1410,Z1410⟩,⟨Z2182,Z6946,Z2182,Z2182⟩,⟨(R u60 Z3060 60),Z7607,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,Z7784,(R u65 Z68 65)⟩,⟨Z960,(R Z5065 u103 103),Z960,Z960⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5990,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2322 109),Z7129,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨Z1107,Z5212,Z1107,Z1107⟩,⟨Z1847,Z6538,Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z502,(R Z4223 u103 103),Z502,Z502⟩,⟨Z1315,Z5376,Z1315,Z1315⟩,⟨Z1998,(R Z6826 u88 88),Z1998,Z1998⟩,⟨(R u120 Z2820 120),(R (R Z7466 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4656 u48 48),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1444,Z5591,Z1444,Z1444⟩,⟨Z2211,(R Z6975 u88 88),Z2211,Z2211⟩,⟨(R u127 Z3254 127),(R Z7649 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,Z7840,(R u65 Z116 65)⟩,⟨Z991,Z5095,Z991,Z991⟩,⟨Z1749,Z6114,Z1749,Z1749⟩,⟨(R u109 Z2364 109),Z7158,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z343,Z3854,Z343,Z343⟩,⟨(R Z1142 u88 88),(R Z5250 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1863,Z6722,Z1863,Z1863⟩,⟨(R u49 Z2589 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z539,(R Z4352 u48 48),Z539,Z539⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z6864,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),Z7495,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,Z4930,Z696,Z696⟩,⟨(R u29 Z1473 29),Z5632,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,Z7016,Z2235,Z2235⟩,⟨Z3341,(R Z7673 u88 88),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z7714,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4974 u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5717 u32 32) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2270,(R (R Z7072 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨Z187,Z3653,Z187,Z187⟩,⟨Z1015,(R Z5139 u32 32),Z1015,Z1015⟩,⟨Z1815,(R (R Z6306 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2494 49),(R Z7235 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4091 u103 103),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1187,(R Z5298 u48 48),Z1187,Z1187⟩,⟨Z1943,(R (R Z6764 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u120 Z2673 120),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z565,(R Z4520 u32 32),Z565,Z565⟩,⟨Z1390,(R Z5476 u48 48),Z1390,Z1390⟩,⟨Z2165,(R (R Z6933 u16 16) u80 80),Z2165,Z2165⟩,⟨(R u127 Z3038 127),(R Z7567 u88 88),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,Z7749,(R u1 Z40 1)⟩,⟨Z926,Z5014,Z926,Z926⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5790 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2299 45),(R Z7110 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z244,Z3715,Z244,Z244⟩,⟨Z1042,(R Z5173 u48 48),Z1042,Z1042⟩,⟨Z1832,Z6390,Z1832,Z1832⟩,⟨(R u113 Z2519 113),Z7273,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z483,(R Z4159 u103 103),Z483,Z483⟩,⟨(R u29 Z1255 29),Z5353,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z6803,Z1973,Z1973⟩,⟨(R u120 Z2772 120),(R (R Z7447 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z595,(R Z4560 u103 103),Z595,Z595⟩,⟨Z1416,(R Z5536 u32 32),Z1416,Z1416⟩,⟨Z2186,Z6954,Z2186,Z2186⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7618,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3542,Z7800,Z88⟩,⟨Z969,Z5073,Z969,Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6006,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2329,Z7134,Z2329,Z2329⟩⟩,⟨⟨(R Z297 u72 72),Z3793,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1116,(R Z5224 u32 32),Z1116,Z1116⟩,⟨Z1851,Z6574,Z1851,Z1851⟩,⟨(R u113 Z2553 113),Z7328,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z507,Z4254,Z507,Z507⟩,⟨Z1327,(R Z5385 u48 48),Z1327,Z1327⟩,⟨Z2002,Z6840,Z2002,Z2002⟩,⟨(R u120 Z2869 120),(R (R Z7472 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4908,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1451,(R Z5601 u32 32),Z1451,Z1451⟩,⟨Z2215,(R Z6979 u88 88),Z2215,Z2215⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7654 u88 88),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,Z5105,Z995,Z995⟩,⟨Z1756,Z6134,Z1756,Z1756⟩,⟨(R u45 Z2397 45),(R (R Z7189 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3866,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1146,(R (R Z5260 u32 32) u103 103),Z1146,Z1146⟩,⟨Z1867,(R (R Z6733 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z544,(R Z4392 u103 103),Z544,Z544⟩,⟨Z1357,Z5445,Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6887,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7503 u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R Z720 u80 80),Z4942,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5654 u32 32),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2239,Z7022,Z2239,Z2239⟩,⟨Z3359,Z7690,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,Z7721,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4984,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5725 u32 32) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2277,(R (R Z7076 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z191,Z3672,Z191,Z191⟩,⟨Z1023,(R (R Z5143 u32 32) u48 48),Z1023,Z1023⟩,⟨Z1820,(R (R Z6326 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2507 113),Z7241,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z429,(R Z4104 u48 48),Z429,Z429⟩,⟨Z1193,(R Z5322 u48 48),Z1193,Z1193⟩,⟨Z1954,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1954,Z1954⟩,⟨(R u113 Z2713 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z573,(R Z4527 u32 32),Z573,Z573⟩,⟨Z1394,(R Z5494 u48 48),Z1394,Z1394⟩,⟨Z2173,(R (R Z6937 u16 16) u80 80),Z2173,Z2173⟩,⟨(R Z3049 u124 124),(R Z7571 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,Z7756,(R u1 Z44 1)⟩,⟨Z932,(R Z5024 u48 48),Z932,Z932⟩,⟨(R u93 Z1593 93),Z5958,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7115 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u8 Z263 8),Z3721,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1077 93),(R Z5197 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R Z6454 u88 88),Z1836,Z1836⟩,⟨(R u49 Z2524 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z491,(R Z4172 u48 48),Z491,Z491⟩,⟨(R u93 Z1286 93),(R Z5358 u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1980,(R Z6818 u88 88),Z1980,Z1980⟩,⟨Z2787,(R (R Z7453 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z605,(R Z4572 u48 48),Z605,Z605⟩,⟨(R u60 Z1423 60),(R Z5551 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2191,Z6961,Z2191,Z2191⟩,⟨(R u60 Z3068 60),(R Z7637 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,Z7815,(R u1 Z92 1)⟩,⟨Z980,(R Z5083 u48 48),Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6042 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7142,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u8 Z303 8),Z3813,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1120,(R Z5230 u48 48),Z1120,Z1120⟩,⟨Z1855,Z6606,Z1855,Z1855⟩,⟨(R u113 Z2557 113),Z7372,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z511,Z4278,Z511,Z511⟩,⟨Z1335,(R Z5403 u48 48),Z1335,Z1335⟩,⟨(R u8 Z2037 8),Z6848,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7477 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4912,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1461 u124 124),Z5610,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2222,Z6984,Z2222,Z2222⟩,⟨Z3319,(R Z7658 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,(R Z5110 u48 48),Z999,Z999⟩,⟨Z1762,Z6154,Z1762,Z1762⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7193 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u8 Z356 8),Z3875,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1151,Z5268,Z1151,Z1151⟩,⟨Z1871,Z6738,Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z548,(R Z4439 u103 103),Z548,Z548⟩,⟨Z1362,(R (R Z5456 u32 32) u103 103),Z1362,Z1362⟩,⟨Z2136,Z6892,Z2136,Z2136⟩,⟨Z2982,Z7512,Z2982,Z2982⟩⟩,⟨⟨(R Z745 u16 16),Z4957,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5664 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2244,(R (R Z7053 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3393,Z7697,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3464,Z7735,(R u65 Z31 65)⟩,⟨Z905,(R Z4997 u48 48),Z905,Z905⟩,⟨(R Z1552 u126 126),(R (R Z5733 u32 32) u48 48),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2286,(R (R Z7080 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨(R u1 Z195 1),Z3682,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1030,Z5151,Z1030,Z1030⟩,⟨Z1824,(R (R Z6342 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2511 113),Z7249,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4131,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1198 u88 88),Z5334,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1962,(R (R Z6785 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z581,(R (R Z4533 u32 32) u48 48),Z581,Z581⟩,⟨Z1406,(R Z5521 u32 32),Z1406,Z1406⟩,⟨Z2177,(R (R Z6941 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u60 Z3056 60),Z7581,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3509,Z7776,(R u65 Z64 65)⟩,⟨Z941,(R Z5042 u48 48),Z941,Z941⟩,⟨(R (R Z1654 u88 88) u128 128),Z5974,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2317 109),Z7121,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z283,Z3735,Z283,Z283⟩,⟨Z1091,Z5201,Z1091,Z1091⟩,⟨Z1843,(R Z6470 u88 88),Z1843,Z1843⟩,⟨(R u49 Z2529 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z498,(R Z4211 u32 32),Z498,Z498⟩,⟨(R u93 Z1299 93),(R Z5366 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1990,(R Z6822 u88 88),Z1990,Z1990⟩,⟨(R Z2810 u56 56),(R (R Z7458 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4623 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1433 60),(R (R Z5561 u48 48) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2204,(R Z6971 u88 88),Z2204,Z2204⟩,⟨(R u60 Z3072 60),(R Z7645 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3569,Z7823,(R u1 Z102 1)⟩,⟨Z986,(R Z5091 u32 32),Z986,Z986⟩,⟨Z1733,Z6090,Z1733,Z1733⟩,⟨(R u109 Z2357 109),Z7152,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z310 8),Z3823,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1138,Z5240,Z1138,Z1138⟩,⟨Z1859,(R (R Z6716 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u49 Z2578 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z522,Z4318,Z522,Z522⟩,⟨Z1347,Z5425,Z1347,Z1347⟩,⟨(R u120 Z2070 120),Z6856,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2916 u61 61),(R (R Z7486 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z692 u16 16),Z4923,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1465 u124 124),Z5619,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2229,Z6996,Z2229,Z2229⟩,⟨Z3333,(R Z7667 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3639,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1003,(R Z5119 u103 103),Z1003,Z1003⟩,⟨Z1774,Z6194,Z1774,Z1774⟩,⟨Z2472,(R (R Z7197 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u8 Z363 8),Z3879,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1161,(R Z5272 u48 48),Z1161,Z1161⟩,⟨(R u109 Z1905 109),Z6742,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z556,(R Z4451 u48 48),Z556,Z556⟩,⟨Z1377,Z5464,Z1377,Z1377⟩,⟨Z2152,Z6897,Z2152,Z2152⟩,⟨(R (R Z2995 u124 124) u126 126),Z7522,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z750,(R Z4961 u48 48),Z750,Z750⟩,⟨(R u93 Z1494 93),(R Z5681 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2251,Z7060,Z2251,Z2251⟩,⟨Z3410,Z7701,Z3410,Z3410⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31261 ok31261)
