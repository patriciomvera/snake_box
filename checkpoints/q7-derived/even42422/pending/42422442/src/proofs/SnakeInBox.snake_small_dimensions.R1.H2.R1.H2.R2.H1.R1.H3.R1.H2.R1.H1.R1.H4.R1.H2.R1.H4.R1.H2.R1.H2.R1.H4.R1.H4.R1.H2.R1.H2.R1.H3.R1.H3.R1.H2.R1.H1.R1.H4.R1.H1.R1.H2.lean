import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s32350 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506497) (lf 90117) (lf 90117)) (node (lf 26941189316623) (lf 8855247897879028072492) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 1130493675953225742) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 9002803823975835500566) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217707533) (lf 3309941) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936883) (lf 9298122879135705120814) (lf 16308936883) (lf 16308936883)) (node (lf 101553901283135817486237712) (lf 1130511270958104632) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111225344864161882050265136) (lf 9076734923155465437220) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5838921751) (lf 15033172035) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 9150666024534118629430) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 7305649320498383061004) (lf 6510288969) (lf 6510288969)) (node (lf 1117028513516142806) (lf 1107986671322464312) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 8412526040113556504708) (lf 16643981328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 136353133035596) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 8781442890692871716878) (lf 1876163) (lf 1876163)) (lf 3449251))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 105015240155279) (lf 1080958476085739564) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551710789) (lf 1130494775867523092) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 9076861016248450646038) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43432789811215) (lf 86865915133968) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916265447589) (lf 9150404814656219037748) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1130534361507938372) (lf 14430134419) (lf 14430134419)) (node (lf 1085497268139327664) (lf 7674674288259443916838) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972877333) (lf 1008900880973791248) (lf 5972877333) (lf 5972877333)) (node (lf 136901614297269) (lf 8855392024062220468288) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056415) (lf 7674674273965792755724) (lf 2056415) (lf 2056415)) (node (lf 8121131065) (lf 9076861042636729712710) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825606695) (lf 9297969747952281223198) (lf 3825606695) (lf 3825606695)) (node (lf 12953526449) (lf 1135043453861691470) (lf 12953526449) (lf 12953526449)) (node (lf 16443580645) (lf 9076861011850404134926) (lf 16443580645) (lf 16443580645)) (lf 3277079))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 136350985551916) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117504253868195217548) (lf 1130517865746268182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 792723700276658212) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 1008911876090257472) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772698647) (lf 116560312827956) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 138004279394392) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434528969722038816768052) (lf 9076861025044543668262) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10551816850382935736334) (lf 1080963973643681808) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 136352327729216) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 6051207674188580175886) (lf 14832804045) (lf 14832804045)) (lf 136905574121656)) (node (node (lf 15772016811) (lf 112160789856286) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 123159664394326) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 9002749779680795328532) (lf 7449927719) (lf 7449927719)) (lf 3309863))) (node (node (node (lf 1097860) (lf 3514795) (lf 1097860) (lf 1097860)) (node (lf 7583834161) (lf 900815588220796974) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412361) (lf 137999850078246) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 882795692824231972) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 116553870327875) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 7896125297933001785398) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 6789041407241773760524) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513108) (lf 9076861030542101807152) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368227) (lf 131948912164880) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 1008918473160114252) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 8560027918612425900046) (lf 1843297) (lf 1843297)) (lf 8389599297)) (node (node (lf 97318390243469) (lf 8855446048566051340318) (lf 97318390243469) (lf 97318390243469)) (node (lf 127007083520135) (lf 1130481581190922252) (lf 127007083520135) (lf 127007083520135)) (node (lf 8121098345) (lf 7674584207470803320854) (lf 8121098345) (lf 8121098345)) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 100067101294636) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027399365) (lf 1130504671069667342) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234301610) (lf 828744800714293270) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797121270128132100) (lf 3309943) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 9298167915131978907694) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 138001058037816) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 1098968476817227812) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118208171532435) (lf 16107724912) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543159) (lf 138550679928886) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 8707601870102859120652) (lf 778333) (lf 778333)) (node (lf 1117028512710705334) (lf 9076843020541638803512) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 100617059360903) (lf 8264916051025648255006) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 14227767374) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 8560117990604973473806) (lf 1990891) (lf 1990891)) (lf 3178765))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 8855392013067104190508) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 1130512368053829652) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 7305658340891777351716) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81605370651179753903570950) (lf 116553870237712) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 134702591025317) (lf 8265006135112823734324) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 138001997561926) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 8781478932684030279718) (lf 16443662547) (lf 16443662547))) (node (node (lf 153937533648916) (lf 900815587817930768) (lf 153937533648916) (lf 153937533648916)) (node (lf 1116998273120780468) (lf 8855401031261475225664) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1126021967398977738) (lf 7674737324360576057356) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 8121032761) (lf 1107999865461997648) (lf 8121032761) (lf 8121032761))) (node (node (lf 7046832165) (lf 7822239229252087496734) (lf 7046832165) (lf 7046832165)) (node (lf 614467) (lf 9150548947436481200212) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 7674521155976508391444) (lf 15906676933) (lf 15906676933)) (lf 3473689))) (node (node (node (lf 4764917767) (lf 3277145) (lf 4764917767) (lf 4764917767)) (node (lf 3288719377) (lf 9297969756748374245422) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 1130534358420930582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 9002803831672416895012) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1225005488064806924) (lf 12885450816) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93696104730989123407855654) (lf 117659824472116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 138005219033176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320629) (lf 8560118009296671146032) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86441664369572064459407374) (lf 105558351282192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 1135017065582280776) (lf 1564843) (lf 1564843)) (node (lf 1810637) (lf 7674521152677973508110) (lf 1810637) (lf 1810637)) (lf 2056427)) (node (node (lf 59926672416805) (lf 1080950779504345118) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377247941) (lf 136353804124246) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 747678907909849108) (lf 16040927463) (lf 16040927463)) (lf 3457321))) (node (node (node (lf 1638532) (lf 3309923) (lf 1638532) (lf 1638532)) (node (lf 132503030849709) (lf 8265060175009817395246) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412305) (lf 1130537658029604902) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211025) (lf 9076680879959936892964) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147925125) (lf 639043) (lf 12147925125) (lf 12147925125)) (node (lf 105015642742935) (lf 1008906378532208694) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 6051207673089068548108) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 8707746009480191049784) (lf 2023543) (lf 2023543))) (node (node (lf 3557138469) (lf 963886874261880848) (lf 3557138469) (lf 3557138469)) (node (lf 12685058221) (lf 8265096220299510841420) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 9076536752677232869390) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8121098337)) (node (node (lf 130304007577741) (lf 9150666011339979096094) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575395639430) (lf 1130500272888872972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915977) (lf 8781388851895389683734) (lf 136904835915977) (lf 136904835915977)) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 8855301941074556616748) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 137998239465486) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 7674737329858134196246) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11610988677) (lf 3375485) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 131953073193006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131955422757064) (lf 1130537659237564472) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856689) (lf 9076861023945032040484) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782210711) (lf 819741997224149008) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 8265060184905422045248) (lf 4362543157) (lf 4362543157)) (node (lf 1007711) (lf 6494001588452941152268) (lf 1007711) (lf 1007711)) (node (lf 66528440393833) (lf 9076861041537218084932) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 819750800901554310) (lf 7379481342685233922078) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362592313) (lf 1135024762163740750) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 891790797451083790) (lf 7852597349) (lf 7852597349)) (lf 3211535))) (node (node (node (lf 1613957) (lf 3244369) (lf 1613957) (lf 1613957)) (node (lf 7010555477762724118670) (lf 9150548925446248644652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323595) (lf 1130533258775068692) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 8707610890496253411364) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81605370723245044522893318) (lf 918821190502998046) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 6936804533563976614036) (lf 105565196386356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 1130537660177088582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 8560181054193896308774) (lf 16309182643) (lf 16309182643))) (node (node (lf 253979) (lf 11677319184) (lf 253979) (lf 253979)) (node (lf 499755) (lf 8855446067257749012544) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 936825694213242892) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554745) (lf 1108015258624950360) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1333122668064800806) (lf 100066161770526) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 6789140490831622602772) (lf 15369543845) (lf 15369543845)) (lf 3440927))) (node (node (node (lf 1368199) (lf 3473755) (lf 1368199) (lf 1368199)) (node (lf 62125695688721) (lf 9297978763947629002798) (lf 62125695688721) (lf 62125695688721)) (node (lf 43435743043599) (lf 1130512369127571492) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080995317913796782) (lf 7674674287159932289060) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1225023082331250700) (lf 112155421147203) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 101717107957927) (lf 131953475846196) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254355) (lf 1130538761970434152) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028053) (lf 891809489148756016) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1581215) (lf 12885426192) (lf 1581215) (lf 1581215)) (node (lf 2056363) (lf 123158724870216) (lf 2056363) (lf 2056363)) (node (lf 6510338127) (lf 9076473702282449567758) (lf 6510338127) (lf 6510338127)) (lf 139104664527037)) (node (node (lf 90673421184014633310388236) (lf 8855392005370522796062) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670172895966150788) (lf 131956428636256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 8707691946493453205524) (lf 16577847527) (lf 16577847527)) (lf 3457325))) (node (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 131953275027628) (lf 1080959575597367342) (lf 131953275027628) (lf 131953275027628)) (node (lf 62128917192781) (lf 1130512369932877872) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 8707755005684329529380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 1135023662652096579) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8265096208204882935862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 7674521151578461880332) (lf 5973401685) (lf 5973401685)) (node (lf 113038991888536552793096246) (lf 8781541992974418231352) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99517413499013) (lf 1080981565829988368) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091053) (lf 8855401037858544992332) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 7674593210272011567118) (lf 876645) (lf 876645)) (lf 1729450434685042752)) (node (node (lf 8707709976289488486564) (lf 136350046027806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 1130517865075179532) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 6789149499130388987926) (lf 136905372803273) (lf 136905372803273)) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 131403519221931) (lf 7822338316140471222316) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772246155) (lf 1130537656418992142) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091627) (lf 8560226081394077073430) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828891447050372) (lf 3473789) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 7084369478396991160372) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430150867) (lf 107760394633284) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 792724799788285990) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963870386419851410) (lf 1008893184392282128) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 532537) (lf 1008911876090347584) (lf 532537) (lf 532537)) (node (lf 1810635) (lf 7305703363693911605260) (lf 1810635) (lf 1810635)) (node (lf 66528440295513) (lf 1044943972181147718) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8486322024707295297670) (lf 95668115193886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 15033172046) (lf 12953575609) (lf 12953575609)) (node (lf 7315693637) (lf 8781587005880947834894) (lf 7315693637) (lf 7315693637)) (lf 3440913))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715618958) (lf 9150666019036560490540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 1130500273559961622) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167116) (lf 6789194542823244169252) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86871016292486) (lf 11543273516) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857884217955877012) (lf 1008905279020580916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 1130533262801600592) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 8781587019075087368230) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1548429) (lf 12080021520) (lf 1548429) (lf 1548429)) (node (lf 417835) (lf 9150666030031676768320) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 9076861010750892507148) (lf 15101305045) (lf 15101305045)) (lf 1121531563521933496)) (node (node (lf 11745468587) (lf 109961766567966) (lf 11745468587) (lf 11745468587)) (node (lf 97926090784102505085681668) (lf 9298276022413756923988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 738671708655091732) (lf 7986815079) (lf 7986815079)) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605713) (lf 8855301942174068244526) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 1130504672680280102) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 8781478931584518651940) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1008918473160097859) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 8265006136212335362102) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 1130537662861443182) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641074869) (lf 8781587024572645507120) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15033958558) (lf 1080976068271767568) (lf 15033958558) (lf 15033958558)) (node (lf 8389140541) (lf 9298276015816687157320) (lf 8389140541) (lf 8389140541)) (node (lf 6375989279) (lf 7231862345302922264590) (lf 6375989279) (lf 6375989279)) (lf 1139548160517701820)) (node (node (lf 97318390292621) (lf 8265105202209998159902) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217785703672605851654) (lf 9298276037806919712880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 6493992586751244533782) (lf 16577781927) (lf 16577781927)) (lf 3408175))) (node (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 8855392014166615818286) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 1130533260654116912) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584161873) (lf 8560226089090658467876) (lf 7584161873) (lf 7584161873))) (node (node (lf 2080563207) (lf 14362001475) (lf 2080563207) (lf 2080563207)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 6125057699778824273932) (lf 8120901719) (lf 8120901719)) (node (lf 136905775440055) (lf 8707800052675719594040) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 810742502000967812) (lf 1117024657037197328) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592303) (lf 9298167931624653324364) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 7305703364793423233038) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847)) (node (node (lf 8707709976289488437388) (lf 8855220876281263800364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933703852101) (lf 1130534357749841932) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117024664621465800) (lf 7305703369191469744150) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375425))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 61026184060967) (lf 9297969755648862617644) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512069) (lf 1130494775464869902) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 9076590800270807924758) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652990688889487364) (lf 3162487) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 117659421818926) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298454544) (lf 1130512370469748792) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192107241) (lf 1044925280483475492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 30238650327059) (lf 15033983072) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655861) (lf 9298239977124063477814) (lf 3825655861) (lf 3825655861)) (node (lf 8120967257) (lf 7674584201973245181964) (lf 8120967257) (lf 8120967257)) (node (lf 1117028513516142774) (lf 8707908139066776682552) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1368103) (lf 16912449552) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 138552156323916) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 7305739393590442262542) (lf 1925351) (lf 1925351)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 3490125) (lf 1409392645) (lf 1409392645)) (node (lf 131404458762415) (lf 1135001672419491884) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 1130500273425743892) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 6494001601647080685604) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863553039) (lf 109955995164688) (lf 43433863553039) (lf 43433863553039)) (node (lf 103916265447573) (lf 100067638165556) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 1130537660042870852) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 828753596807315494) (lf 1990771) (lf 1990771))) (node (node (lf 5973155863) (lf 1080958476085461008) (lf 5973155863) (lf 5973155863)) (node (lf 136902151184567) (lf 9150539929242110165056) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728715) (lf 8707691942095406694412) (lf 1728715) (lf 1728715)) (node (lf 66528306077785) (lf 1044949469739286608) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7046832167) (lf 98966650126366) (lf 7046832167) (lf 7046832167)) (node (lf 869299194305118384) (lf 16643981390) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 6051207677487115059220) (lf 15638241477) (lf 15638241477)) (lf 3375385))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 26941189365777) (lf 138550008840236) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707800064226900869260) (lf 137998776336406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856700463) (lf 8560081973902582349860) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898509) (lf 1080969471201927232) (lf 44531361898509) (lf 44531361898509)) (node (lf 30239992635415) (lf 8265105214304626065460) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 138004547862616) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434676557187076642734132) (lf 7305739412282139934768) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10551960965571011592206) (lf 1135007169977434128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 138551351017536) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 6493929531958414721038) (lf 16980353237) (lf 16980353237)) (lf 1024123)) (node (node (lf 8633859947400709554314) (lf 954849988058923038) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713432342661) (lf 9150666042126304673878) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 9076536755975767752724) (lf 7986798663) (lf 7986798663)) (lf 3326247))) (node (node (node (lf 13422870660) (lf 3539297) (lf 13422870660) (lf 13422870660)) (node (lf 7583703057) (lf 8855337970971087274030) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434569) (lf 1130531060959739942) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211049) (lf 8560172045895129923620) (lf 7584211049) (lf 7584211049))) (node (node (lf 5704687637) (lf 116561319460942) (lf 5704687637) (lf 5704687637)) (node (lf 100617327796375) (lf 8265060179407863906358) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 7305550241306580729868) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513076) (lf 7674728341350577111096) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1400995) (lf 136347495546896) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 1080976068271784012) (lf 12953559213) (lf 12953559213)) (node (lf 6510338137) (lf 8707601871202370748430) (lf 6510338137) (lf 6510338137)) (lf 8389533793)) (node (node (lf 130304007577765) (lf 9150593953745941037086) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023044231) (lf 1130484879725854732) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751488355205487820872) (lf 738672808166719510) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 864785691690139692) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012101) (lf 1130511268139532302) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 8560117995003019984918) (lf 1941613) (lf 1941613))) (node (node (lf 11610988683) (lf 3449251) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 123156980039726) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 1130531062167699512) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 1107975676206186532) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782145171) (lf 16643981379) (lf 118209782145171) (lf 118209782145171)) (node (lf 466999) (lf 109964048269376) (lf 466999) (lf 466999)) (node (lf 761939) (lf 8781388846397831544844) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 9076861034940148318264) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 127005875364007) (lf 8855211861385427648542) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 1008923970718318670) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 8781478919489890746382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195149))) (node (node (node (lf 1155205) (lf 3539279) (lf 1155205) (lf 1155205)) (node (lf 131404458746023) (lf 116559775957036) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 1130517865612050452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 7674593222366639472676) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81605370723237347941498886) (lf 117653516083216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025301) (lf 8855301945472603127860) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1130531063107223622) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 9076626837863919976486) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056277933637652) (lf 95662746484752) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 136351858475188) (lf 9150548936441364922432) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810525) (lf 891789697939456012) (lf 1810525) (lf 1810525)) (node (lf 8120901689) (lf 9003056057440805912656) (lf 8120901689) (lf 8120901689))) (node (node (lf 7046897701) (lf 8264961087021922041886) (lf 7046897701) (lf 7046897701)) (node (lf 680003) (lf 117661971955796) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 8559964871516177481748) (lf 15906676901) (lf 15906676901)) (lf 3490073))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 7583703087) (lf 98967723868206) (lf 7583703087) (lf 7583703087)) (node (lf 61028331806791) (lf 1130537656955863062) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192058031) (lf 9076590807967389319204) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1225023080250851340) (lf 13087801408) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855638) (lf 9150593965840568942644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 1130533264412213352) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664576213) (lf 8707691961886615994416) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546511) (lf 954868679756480528) (lf 10671546511) (lf 10671546511)) (node (lf 2056383) (lf 13422411848) (lf 2056383) (lf 2056383)) (node (lf 2072797) (lf 675618015336906766) (lf 2072797) (lf 2072797)) (lf 2072701)) (node (node (lf 59926672416781) (lf 1134993975838097438) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 138552827412566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 6789194534027151147028) (lf 16577798375) (lf 16577798375)) (lf 3375405))) (node (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 132504104607919) (lf 112161863598126) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434513) (lf 1130538757541249062) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210993) (lf 7674737337554715590692) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295408773) (lf 1597518) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322663) (lf 1116992771199713334) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 6124994649384040972300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440148023) (lf 7674737348549831868472) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3557072901) (lf 1008922871206674448) (lf 3557072901) (lf 3557072901)) (node (lf 1548469) (lf 9298113888429124780108) (lf 1548469) (lf 1548469)) (node (lf 15101321425) (lf 6494001589552452780046) (lf 15101321425) (lf 15101321425)) (lf 8121098305)) (node (node (lf 130304812884133) (lf 9298239963929923944478) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 1130504670935449612) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 9002749780780306956310) (lf 136905372803301) (lf 136905372803301)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122137102) (lf 9150449846254446313516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302231115) (lf 1130531059349127182) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 891795195497594902) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758472325) (lf 3391869) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025198314593222676) (lf 9298276001523035996206) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131956429430988) (lf 1130538758749208632) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057660081) (lf 6789194543922755797030) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782145159) (lf 864777994168942608) (lf 118209782145159) (lf 118209782145159)) (node (lf 466997) (lf 9298077853035035983936) (lf 466997) (lf 466997)) (node (lf 104576584825608356753915930) (lf 7305658327697637818380) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440393817) (lf 936857580050448454) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1035927981531652258) (lf 7895990176750040891422) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362592305) (lf 14362001486) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 8560181040999756775438) (lf 7047258181) (lf 7047258181)) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3293521) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 117659287601196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 1130534358286712852) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 8781397866791225835556) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911371) (lf 86866653634590) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 109963242962996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 1130538759688732742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 8781541983078813581350) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220749) (lf 864790088797028368) (lf 1220749) (lf 1220749)) (node (lf 516147) (lf 9150593972437638709312) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1044912086343942156) (lf 6241820749) (lf 6241820749)) (node (lf 136905775456441) (lf 9076861061328427384936) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1333122668064800804) (lf 864777995108745246) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 1728707) (lf 9150666041026793046100) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 7231862348601457147924) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473695))) (node (node (node (lf 1630343) (lf 3539291) (lf 1630343) (lf 1630343)) (node (lf 4362477613) (lf 100067235512366) (lf 4362477613) (lf 4362477613)) (node (lf 61028197523471) (lf 1130517866685792292) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436268718) (lf 828752497295687716) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1204243) (lf 112163272900684) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 9298276004821570879540) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 1130534364192292972) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028021) (lf 9076689893756261417008) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1843359) (lf 13422362640) (lf 1843359) (lf 1843359)) (node (lf 1126004373065187498) (lf 9150666034429723279432) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510338079) (lf 6125057700878335901710) (lf 6510338079) (lf 6510338079)) (lf 1139548161054703836)) (node (node (lf 90673421238059478307651596) (lf 9150539910550412492830) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 9298276029010826690656) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1044916484390453268) (lf 16040911047) (lf 16040911047)) (lf 3506477))) (node (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564880044) (lf 1116988373153202222) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750395921) (lf 1130517867491098672) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695729) (lf 8781541981979301953572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080563219) (lf 1135023667417153620) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651925158) (lf 9298113876334496874550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 675616915825278988) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775538391) (lf 9076689898154307928120) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 125906229502117) (lf 14362001424) (lf 125906229502117) (lf 125906229502117)) (node (lf 2072765) (lf 9150548943038434689100) (lf 2072765) (lf 2072765)) (node (lf 942181) (lf 8781397854696597929998) (lf 942181) (lf 942181)) (lf 3162371)) (node (node (lf 8707655931444491223180) (lf 138549069316126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852103) (lf 137998105247756) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117024664621465828) (lf 747680007421476886) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391803)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 105015240155303) (lf 8265060173910305767468) (lf 105015240155303) (lf 105015240155303)) (node (lf 1053954476615417994) (lf 1130538755930636302) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873101) (lf 9076734915458884042774) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 819754093462863924) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 138001863344196) (lf 16309199059) (lf 16309199059)) (node (lf 8892402629997261095088) (lf 8560081975002093977638) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963870385950048390) (lf 10603446288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120705081) (lf 1080969471202017344) (lf 8120705081) (lf 8120705081)) (node (lf 2056413) (lf 792710506137124876) (lf 2056413) (lf 2056413)) (node (lf 66528440295481) (lf 1071965570348023878) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3288653861) (lf 7527082316872943042590) (lf 3288653861) (lf 3288653861)) (node (lf 12953575601) (lf 1117024657037197390) (lf 12953575601) (lf 12953575601)) (node (lf 7852564549) (lf 1044913185855569934) (lf 7852564549) (lf 7852564549)) (lf 3457297))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 9298239971626505338924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 1130504671606538262) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 7231916400593078714404) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95667109314694) (lf 11677491246) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424645268) (lf 12080234548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 1130534362313244752) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867061) (lf 9002947947960004640806) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1810573) (lf 864791188308672528) (lf 1810573) (lf 1810573)) (node (lf 1007667) (lf 9298239982621621616704) (lf 1007667) (lf 1007667)) (node (lf 15101305037) (lf 5534689832924518449166) (lf 15101305037) (lf 15101305037)) (lf 136905708437688)) (node (node (lf 11611234443) (lf 918821190637289502) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 136353669906516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 8560027921910960783380) (lf 7047274567) (lf 7047274567)) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446957) (lf 9150449847353957941294) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412365) (lf 1130511269750145062) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 9076626836764408348708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 1080976073842098252) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 9150449851752004452406) (lf 135802505339063) (lf 135802505339063)) (node (lf 103366625961301253300994070) (lf 1130538762373087342) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461525) (lf 1044931877553242160) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 13690830864) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 136352864600136) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 7305649321597894688782) (lf 15101321431) (lf 15101321431)) (lf 9335178535360133824700)) (node (node (lf 130304007577771) (lf 8855401012569777553438) (lf 130304007577771) (lf 130304007577771)) (node (lf 98531217821732469624815622) (lf 136355548954736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 6789140491931134230550) (lf 15503777959) (lf 15503777959)) (lf 3457327))) (node (node (node (lf 24740152582155) (lf 3482023) (lf 24740152582155) (lf 24740152582155)) (node (lf 3691421747) (lf 9298113871936450363438) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 1130534360165761072) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161841) (lf 8707800041680603316260) (lf 7584161841) (lf 7584161841))) (node (node (lf 3691241495) (lf 1135030259721961539) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 9150593966940080570422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 6493992581253686394892) (lf 6510288981) (lf 6510288981)) (node (lf 136905775308983) (lf 8781587028970692018232) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1026919682631049378) (lf 1135039055815114768) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592287) (lf 123158993305676) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 7674638246268285353998) (lf 1892581) (lf 1892581)) (lf 3293443)) (node (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 1130537656284774412) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117024664621449416) (lf 7674638250666331865110) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3408193))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 61026184060943) (lf 98967589650476) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399367) (lf 792711602964226062) (lf 14027399367) (lf 14027399367)) (node (lf 16040943819) (lf 7305739397988488773654) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308953267) (lf 8855446057362144362542) (lf 16308953267) (lf 16308953267)) (node (lf 101553901350691461164236816) (lf 936849882931986459) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107217) (lf 1062939679261392932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447049751) (lf 1117024657037197347) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524279136309) (lf 131953610063926) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 738667310608580620) (lf 8120901705) (lf 8120901705)) (node (lf 1117028513516011702) (lf 8781695115361749106744) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 3691372583) (lf 7084324430306089467934) (lf 3691372583) (lf 3691372583)) (node (lf 12953575599) (lf 963886874261880910) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 7674674275065304383502) (lf 1990887) (lf 1990887)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3539277) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221903) (lf 11543363628) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 1130504671472320532) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 6789149506826970382372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43433863667727) (lf 112155286593552) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859493557) (lf 864790089736650804) (lf 134702859493557) (lf 134702859493557)) (node (lf 8929188018558074372242) (lf 1130538759554515012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 8560118003799113007142) (lf 7986913395) (lf 7986913395))) (node (node (lf 5973155861) (lf 11543085072) (lf 5973155861) (lf 5973155861)) (node (lf 136902151184565) (lf 9298113881832055013440) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056403) (lf 9076626823570268815372) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 1062963868517204048) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7046897703) (lf 7527091324072197799966) (lf 7046897703) (lf 7046897703)) (node (lf 565315) (lf 16912449614) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 6493929535256949604372) (lf 15638241445) (lf 15638241445)) (lf 3408153))) (node (node (node (lf 4764852231) (lf 3539287) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688749) (lf 8264952088618760306734) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132620) (lf 1130531059885998102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076637231) (lf 8707655926492527198244) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 44533509398543) (lf 1080971125838446656) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424633159703) (lf 8855401024664405458996) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 138004682096728) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028083) (lf 7674674293757002055728) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551960982613777399830) (lf 12214255632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056381) (lf 918844280381472840) (lf 2056381) (lf 2056381)) (node (lf 1810645) (lf 6789077437138304417806) (lf 1810645) (lf 1810645)) (lf 2072827)) (node (node (lf 1417261) (lf 963857187447881758) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 131955757547606) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 6494001592850987663380) (lf 7986798631) (lf 7986798631)) (lf 3375401))) (node (node (node (lf 13422870660) (lf 3162467) (lf 13422870660) (lf 13422870660)) (node (lf 62126769446929) (lf 109962840309806) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523123217) (lf 1130533259983028262) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856913489) (lf 8707745998485074772004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147925139) (lf 117653516173379) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 112162400469046) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 639588118806249484) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150688575524852891828) (lf 882806687940509752) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1466531) (lf 138546787237904) (lf 1466531) (lf 1466531)) (node (lf 1581245) (lf 1135019264605536332) (lf 1581245) (lf 1581245)) (node (lf 6510321745) (lf 8781388847497343172622) (lf 6510321745) (lf 6510321745)) (lf 8389533761)) (node (node (lf 103915728511117) (lf 9298167906335885885470) (lf 103915728511117) (lf 103915728511117)) (node (lf 963880284776317062) (lf 1130493675819008012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803303) (lf 8560027923010472411158) (lf 136905372803303) (lf 136905372803303)) (lf 3473717)))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 91276186993368266130636814) (lf 7822284272944942678060) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638077641) (lf 1130512367651176462) (lf 15638077641) (lf 15638077641)) (node (lf 68726792478765) (lf 8781478923887937257494) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13758472331) (lf 3187075) (lf 13758472331) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 9150666020136072118318) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353737) (lf 1130533261190987832) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 8707908128071660404772) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488007) (lf 16912449603) (lf 100615985488007) (lf 100615985488007)) (node (lf 8120639543) (lf 918839882334961728) (lf 8120639543) (lf 8120639543)) (node (lf 778323) (lf 9002749775282748817420) (lf 778323) (lf 778323)) (node (lf 2039929) (lf 936856480538820676) (lf 2039929) (lf 2039929))) (node (node (lf 127005338427527) (lf 94568603549726) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819226783) (lf 1080981565829988430) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 9076626824669780443150) (lf 1876069) (lf 1876069)) (lf 3244301))) (node (node (node (lf 1220741) (lf 3178833) (lf 1220741) (lf 1220741)) (node (lf 131403384938639) (lf 8265105209906579554348) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 137998642118676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 747687704002871332) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 81605370723245044590043146) (lf 123151745310736) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 103915996881045) (lf 9150449850652492824628) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 1130533262130511942) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 7674737338654227218470) (lf 16577880275) (lf 16577880275))) (node (node (lf 153937533927446) (lf 1008901980485435408) (lf 153937533927446) (lf 153937533927446)) (node (lf 136352328261814) (lf 9298122889031309770816) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 8560181039900245147660) (lf 6510321749) (lf 6510321749)) (node (lf 66527500640313) (lf 9076861048134287851600) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7046897713) (lf 8855256897381701435422) (lf 7046897713) (lf 7046897713)) (node (lf 1614019) (lf 9150593983432754987092) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 6125057704176870785044) (lf 16443547845) (lf 16443547845)) (lf 3359007))) (node (node (node (lf 1171591) (lf 3391835) (lf 1171591) (lf 1171591)) (node (lf 35737416622097) (lf 819750794927980590) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523106831) (lf 1130538756467507222) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436268774) (lf 7231952429390097743908) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10035389090457605750796) (lf 109956397858883) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93696104703966975552176150) (lf 9298167918430513791028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 1130534363923857512) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 882802289893998640) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12819095703) (lf 1008911876090232848) (lf 12819095703) (lf 12819095703)) (node (lf 1466539) (lf 116561655005256) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 8559964868217642598414) (lf 1826911) (lf 1826911)) (lf 8389566573)) (node (node (lf 59926403915789) (lf 10603839518) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 9150666047623862812768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 792714904183635988) (lf 15638257863) (lf 15638257863)) (lf 3391789))) (node (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607917) (lf 954858784151945262) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 1130504673351368752) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 891802892078989348) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295670933) (lf 1008922871206674499) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322647) (lf 1135007169977630774) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 6493929530858903093260) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798705064518622167126) (lf 891813887195267128) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 6778429477) (lf 1135023662652096528) (lf 6778429477) (lf 6778429477)) (node (lf 16980091061) (lf 116561923440716) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 6789149494732342476814) (lf 123709958095056) (lf 123709958095056)) (lf 8120967233)) (node (node (lf 130303739076749) (lf 131951999451166) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 1130511268005314572) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 9076536757075279380502) (lf 132506789388489) (lf 132506789388489)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 97318524510375) (lf 105564659515436) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 1130533258372415502) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 8560181045397803286550) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 136351119769646) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1130512371275055172) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 7231916401692590342182) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 819742003734659206) (lf 918821190502694928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120639541) (lf 112163071557696) (lf 8120639541) (lf 8120639541)) (node (lf 1827037) (lf 747674509863337996) (lf 1827037) (lf 1827037)) (node (lf 8121147497) (lf 8560226107782356140102) (lf 8121147497) (lf 8121147497))) (node (node (lf 1035923583015338118) (lf 8264925058224903012382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362543153) (lf 1080987063388209230) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 9076689875064563744782) (lf 7047258149) (lf 7047258149)) (lf 3375377))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 8781442908838841073806) (lf 8855446056262632734764) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871693) (lf 1130537656821645332) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 9002758795676143108132) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 963857187447791646) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 8265060178308352278580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 138002668650576) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 936839987864404006) (lf 2007157) (lf 2007157))) (node (node (lf 1548437) (lf 98961281417232) (lf 1548437) (lf 1548437)) (node (lf 516139) (lf 9298167925027583557696) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 1062926485121859596) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238713) (lf 9076870070726705397868) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1400875) (lf 8855301933377975222302) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 9298239993616737894484) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7305649324896429572116) (lf 1892455) (lf 1892455)) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 3288702993) (lf 864786791201767470) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 137999715860516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957436235950) (lf 8560118002699601379364) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1543675923) (lf 954875276826345507) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 136351522422836) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 1130537662727225452) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205973) (lf 936845485422542896) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15101075615) (lf 112155421147152) (lf 15101075615) (lf 15101075615)) (node (lf 4362575925) (lf 9298239987019668127816) (lf 4362575925) (lf 4362575925)) (node (lf 6376054863) (lf 6493992582353198022670) (lf 6376054863) (lf 6376054863)) (lf 1139548161054703804)) (node (node (lf 90673421238059478307602444) (lf 9298113863140357341214) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98531217821735768226848834) (lf 136354475212896) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911015) (lf 9076861015148939018260) (lf 16040911015) (lf 16040911015)) (lf 3522861))) (node (node (node (lf 13624500363) (lf 3244399) (lf 13624500363) (lf 13624500363)) (node (lf 131954281685166) (lf 11677581358) (lf 131954281685166) (lf 131954281685166)) (node (lf 62127843418129) (lf 138000521166896) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194641) (lf 9076689887159191650340) (lf 7584194641) (lf 7584194641))) (node (node (lf 3691175955) (lf 14227767363) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 8265105215404137693238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 8559964867118130970636) (lf 6510288983) (lf 6510288983)) (node (lf 136905775538359) (lf 936849883469054008) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125905692565637) (lf 1117015860944044048) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 6789194530728616263694) (lf 942183) (lf 942183)) (lf 3187075)) (node (node (lf 8707709976289488486540) (lf 7084333445201925619756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874311) (lf 1130531059214909452) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 8560036930209727168534) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506491)))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 112161729380396) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 1130485979774369812) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 1044917583902081046) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25839664226315) (lf 3383707) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322573477) (lf 8264961099116549947444) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 1130531062973005892) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919390896) (lf 7231952430489609371686) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963870386419851398) (lf 783720896249823248) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 991289) (lf 12885540928) (lf 991289) (lf 991289)) (node (lf 1827027) (lf 8560081960708442816524) (lf 1827027) (lf 1827027)) (node (lf 66528440164409) (lf 1098987168514900038) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 3825524773) (lf 8264952079822667284510) (lf 3825524773) (lf 3825524773)) (node (lf 12953559225) (lf 1135039055815114830) (lf 12953559225) (lf 12953559225)) (node (lf 6778560549) (lf 1071934784022446094) (lf 6778560549) (lf 6778560549)) (lf 3490065))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 131952938975276) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1130511268676403222) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 7305703376888051138596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95668115988618) (lf 12214362166) (lf 95668115988618) (lf 95668115988618)) (node (lf 1499191) (lf 8265096207105371308084) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1130537660848177232) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528305913909) (lf 1044926379995103270) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120958896734348) (lf 100060793061392) (lf 120958896734348) (lf 120958896734348)) (node (lf 94905178124558540946620442) (lf 131954281152576) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 6051198666989325418510) (lf 16980386013) (lf 16980386013)) (lf 1121531563521933496)) (node (node (lf 15772000427) (lf 7896125284738862252062) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 138552693194836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 8707601874500905631764) (lf 7047274535) (lf 7047274535)) (lf 3162407))) (node (node (node (lf 13355901063) (lf 3473761) (lf 13355901063) (lf 13355901063)) (node (lf 62125695672337) (lf 9298023799943902789678) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 1130512369261789222) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211053) (lf 7305793448880598712356) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013723795) (lf 13690830915) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 5534662810227242549260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 1107982273275953200) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 117653516173328) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 138551887888456) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 7674584203072756809742) (lf 15101321375) (lf 15101321375)) (lf 8389599345)) (node (node (lf 130303739125925) (lf 9298122870339612098590) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023060679) (lf 138554572243056) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 7231862349700968775702) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506479))) (node (node (node (lf 42332338626571) (lf 3539313) (lf 42332338626571) (lf 42332338626571)) (node (lf 12282405043) (lf 116559910174766) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298487368) (lf 1130537658700693552) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129454063665) (lf 8781587017975575740452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838725143) (lf 15033172003) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 9298167919530025418806) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 6789140486433576091660) (lf 5973385289) (lf 5973385289)) (node (lf 135805995245751) (lf 9076734934150581715000) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026915284114751620) (lf 16107044880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309039) (lf 9298239989218691383372) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 792711605648752654) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 26941189349415) (lf 7084360466799689891884) (lf 26941189349415) (lf 26941189349415)) (node (lf 57730333745221) (lf 1130538755796418572) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 792716003695263766) (lf 7449976939) (lf 7449976939)) (lf 3440961))))) (node (node (node (node (node (lf 155659) (lf 3178821) (lf 155659) (lf 155659)) (node (lf 25841409253391) (lf 8264961094718503436332) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012103) (lf 1130500273023090702) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 7674674279463350894614) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017446539126980612) (lf 3277175) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8929043885775664726162) (lf 9150593962542034059310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 1130517868027969592) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 1071946878650351652) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517546408279781031942) (lf 16107044931) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543159) (lf 136351656640566) (lf 4362543159) (lf 4362543159)) (node (lf 103972048137830297584173128) (lf 8560027917512914272268) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 9150697582724241866934) (lf 9003056044246666379320) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88859811120685952352403462) (lf 774706002561171486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 1080980466318344270) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 828740402667782158) (lf 1892547) (lf 1892547)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3359055) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 8265096202707324796972) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 1130511268542185492) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 7231871364596804927524) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81604190059559036492267526) (lf 112155286855696) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973625493) (lf 7822284277342989189172) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1130517868967493702) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 8707691956389057855526) (lf 16577896691) (lf 16577896691))) (node (node (lf 153935386165268) (lf 864786790262095888) (lf 153935386165268) (lf 153935386165268)) (node (lf 105565532897460) (lf 116561118134336) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 882782498684698636) (lf 2056395) (lf 2056395)) (node (lf 8121032793) (lf 1071971067906162768) (lf 8121032793) (lf 8121032793))) (node (node (lf 3825606693) (lf 819741998834958366) (lf 3825606693) (lf 3825606693)) (node (lf 581699) (lf 8855401042256591503444) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 7305586274501646270484) (lf 16443613413) (lf 16443613413)) (lf 3424537))) (node (node (node (lf 2617434119) (lf 3211609) (lf 2617434119) (lf 2617434119)) (node (lf 4362477615) (lf 9150395804158429397038) (lf 4362477615) (lf 4362477615)) (node (lf 8707854107422429315212) (lf 1130533258909286422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 8781442902787499622436) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44533509398541) (lf 1116999922857476160) (lf 44533509398541) (lf 44533509398541)) (node (lf 93694038668630720082395158) (lf 9150548929844295155764) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 138005084799064) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641320661) (lf 828759094365454384) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960982613777399822) (lf 918839882200645648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 112163608428616) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 7305586271203111387150) (lf 16980353229) (lf 16980353229)) (lf 2056435)) (node (node (lf 26941055082509) (lf 1008893184392675358) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111478853765) (lf 9298276023513268551766) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 6789149498030877360148) (lf 6912794663) (lf 6912794663)) (lf 3424553))) (node (node (node (lf 1638534) (lf 3195235) (lf 1638534) (lf 1638534)) (node (lf 106114751783085) (lf 918829986730311726) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192783) (lf 1130534359494672422) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 8781532974780047196196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408787) (lf 123151745400867) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418967) (lf 963870381587415094) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 6051198665889813790732) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298262528114529304756) (lf 8560172056890246201400) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351717) (lf 638992) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 13690847308) (lf 16980123837) (lf 16980123837)) (node (lf 6510288977) (lf 9002749776382260445198) (lf 6510288977) (lf 6510288977)) (lf 8389402689)) (node (node (lf 130304812916909) (lf 123155906297886) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035937878814244998) (lf 1130494775330652172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404873) (lf 8707601875600417259542) (lf 132506789404873) (lf 132506789404873)) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 91277957880799342247591950) (lf 8265006130714777223212) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249747652) (lf 1130517865209397262) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930637) (lf 9076626829067826954262) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 9298239972726016966702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 1130534360702631992) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057856721) (lf 8781695104366632828964) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171532423) (lf 774706000279355408) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543157) (lf 7822338327135587500096) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 9076536751577721241612) (lf 778315) (lf 778315)) (node (lf 8121147509) (lf 1062957271447437380) (lf 8121147509) (lf 8121147509))) (node (node (lf 127005875298439) (lf 7084333437505344225310) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581121) (lf 1117010363385823310) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 7674737325460087685134) (lf 7315726437) (lf 7315726437)) (lf 3162383))) (node (node (node (lf 1351813) (lf 3211601) (lf 1351813) (lf 1351813)) (node (lf 131404458745999) (lf 8855401020266358947884) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 1130531059751780372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 8560036937906308562980) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 81605370723245044590043142) (lf 548880) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 134702322458773) (lf 9298023803242437673012) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1130534361642156102) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 891803991590617126) (lf 16577880243) (lf 16577880243))) (node (node (lf 153937533927444) (lf 1080959575597105168) (lf 153937533927444) (lf 153937533927444)) (node (lf 136352328261812) (lf 117660629778496) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510321741) (lf 9076689873965052117004) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554793) (lf 1108013059601662040) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1333096279248781348) (lf 9150404802561591132190) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1630403) (lf 9298167936022699835476) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 6493992585651732906004) (lf 16443547813) (lf 16443547813)) (lf 3408159))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (node (lf 62126769446959) (lf 8264961095818015064110) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028331806735) (lf 1130500274499485732) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 7305739405685070168100) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1225023082331250702) (lf 13422362691) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 93696104730989123407757334) (lf 123157382692916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 1130537662458789992) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028069) (lf 7674737344151785357360) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 999903581552427150) (lf 1080969471201902608) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 2056371) (lf 117661166649416) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 8781325797102559870990) (lf 6510338135) (lf 6510338135)) (lf 114852565098911132447113276)) (node (node (lf 90673421238059478307651620) (lf 8265096195010743402526) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670170696942895236) (lf 9298240000213807661152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 8560117993903508357140) (lf 15638257831) (lf 15638257831)) (lf 3440941))) (node (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 105564995961004) (lf 1008901980485697582) (lf 105564995961004) (lf 105564995961004)) (node (lf 44535388905489) (lf 1130511270421233712) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584194665) (lf 8560181053094384680996) (lf 7584194665) (lf 7584194665))) (node (node (lf 954862087049461892) (lf 1080980466318344259) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 12214452278) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 7305586270103599759372) (lf 66526426882133) (lf 66526426882133)) (node (lf 13798705064518622167094) (lf 8560181064089500958776) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 88255274414894044026257412) (lf 14227767312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548461) (lf 8265105227498765598796) (lf 1548461) (lf 1548461)) (node (lf 843877) (lf 7305658328797149446158) (lf 843877) (lf 843877)) (lf 7584096321)) (node (node (lf 6936768500368374268044) (lf 9298275992726942973982) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964805) (lf 1130512367516958732) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835899593) (lf 6494001593950499291158) (lf 136904835899593) (lf 136904835899593)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 97318524510351) (lf 109962706092076) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 1130534357884059662) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 936831191771381782) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758734477) (lf 3441021) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740181) (lf 138550143057966) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 1130517868833275972) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 7674638259462424887334) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963857191810515078) (lf 963857187447488528) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120639541) (lf 954868679756595264) (lf 8120639541) (lf 8120639541)) (node (lf 1810643) (lf 6789194529629104635916) (lf 1810643) (lf 1810643)) (node (lf 8121147481) (lf 9076734941847163109446) (lf 8121147481) (lf 8121147481))) (node (node (lf 1035927981061849222) (lf 8855220868584682405918) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 1135030259721961550) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 936826793724870670) (lf 7852630117) (lf 7852630117)) (lf 3408145))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651726) (lf 123156845821996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 1130494776001740822) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127393965) (lf 9076545771971115532324) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 10603749406) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 112162266251316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1130531063778312272) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867123) (lf 8560226090190170095654) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1810581) (lf 1008905279020367888) (lf 1810581) (lf 1810581)) (node (lf 1007679) (lf 123158187999296) (lf 1007679) (lf 1007679)) (node (lf 8389369933) (lf 1107962482066653196) (lf 8389369933) (lf 8389369933)) (node (lf 136905708437736) (lf 9076897092324469669996) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3154485291) (lf 105563719991326) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 131955623329876) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 7674584206371291693076) (lf 7449944167) (lf 7449944167)) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 7583703085) (lf 8265006131814288850990) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 1130500274633703462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407344877742) (lf 8707691955289546227748) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 954875276826345539) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 138550545711156) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 1130538762238869612) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641205941) (lf 8560226095687728234544) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1843393) (lf 963882476215304208) (lf 1843393) (lf 1843393)) (node (lf 4362575917) (lf 131954818023496) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 6789140487533087719438) (lf 6376054815) (lf 6376054815)) (lf 1139548161054572732)) (node (node (lf 97318390292645) (lf 116558836432926) (lf 97318390292645) (lf 97318390292645)) (node (lf 98530627489893313900199942) (lf 138553498501216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 6125057705276382412822) (lf 16577781959) (lf 16577781959)) (lf 3359023))) (node (node (node (lf 909820592747806859) (lf 3285391) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131954281685164) (lf 8265096203806836424750) (lf 131954281685164) (lf 131954281685164)) (node (lf 53331750363153) (lf 1130531061630828592) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722499121) (lf 936838888352776228) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838659603) (lf 1117010368419266646) (lf 5838659603) (lf 5838659603)) (node (lf 9076626847213796245654) (lf 8855401025763917086774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 9076473701182937939980) (lf 5973401673) (lf 5973401673)) (node (lf 136905775440087) (lf 8560226100085774745656) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125906229436549) (lf 15033171984) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592311) (lf 8855446073854818779212) (lf 4362592311) (lf 4362592311)) (node (lf 843811) (lf 7231916388498450808846) (lf 843811) (lf 843811)) (lf 3195139)) (node (node (lf 8707709974640019669132) (lf 8264925065921484406828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745223) (lf 1130533258238197772) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020816129425608) (lf 6789194535126662774806) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3350935)))) (node (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221927) (lf 1008900880974069804) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921869) (lf 1130493676355878932) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639757) (lf 9076843001849941131286) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603766799) (lf 3178881) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 8855256909476329340980) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 1130533261996294212) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367650955440) (lf 7305739406784581795878) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825393685) (lf 864785690750451728) (lf 3825393685) (lf 3825393685)) (node (lf 106115288719541) (lf 8265096213702441074752) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 7231952416195958210572) (lf 1827019) (lf 1827019)) (node (lf 8121131113) (lf 9076843028238220197958) (lf 8121131113) (lf 8121131113))) (node (node (lf 7046750245) (lf 9150395795362336374814) (lf 7046750245) (lf 7046750245)) (node (lf 12953559217) (lf 16107044942) (lf 12953559217) (lf 12953559217)) (node (lf 15906709733) (lf 1107963581578280974) (lf 15906709733) (lf 15906709733)) (lf 3522833))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 3288719405) (lf 9298276000423524368428) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 1130512368188047382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298226494919463764140) (lf 7674638258362913259556) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95668115988614) (lf 900827140743299136) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339772796967) (lf 8855392017465150701620) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 1130538760359821392) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 8707908129171172032550) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 1008906378532012048) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 9298276011418640646208) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 666610816082149390) (lf 1843421) (lf 1843421)) (lf 136905708339384)) (node (node (lf 11745452171) (lf 8265060166213724373022) (lf 11745452171) (lf 11745452171)) (node (lf 117111747322053) (lf 8855446079352376918102) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927751) (lf 8781388850795878055956) (lf 7449927751) (lf 7449927751)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 4362477585) (lf 105564793733166) (lf 4362477585) (lf 4362477585)) (node (lf 44535523155985) (lf 1130517866820010022) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946257) (lf 7674728330355460833316) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 945853788350218387) (lf 13691805772) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802102669479) (lf 109963377180726) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 6051171644292049518604) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 8781695110963702595632) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1351843) (lf 123151745400848) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 963882476215320652) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 738668410120208398) (lf 14967038111) (lf 14967038111)) (lf 8389599329)) (node (node (lf 130303739125901) (lf 117658348077086) (lf 130303739125901) (lf 130303739125901)) (node (lf 118210990497927) (lf 138555109113976) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 7305649325995941199894) (lf 1908841) (lf 1908841)) (lf 3375413))) (node (node (node (lf 24740152582149) (lf 3195253) (lf 24740152582149) (lf 24740152582149)) (node (lf 12148170899) (lf 8855401021365870575662) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 1130538758212337712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7583965233) (lf 9002947946860493013028) (lf 7583965233) (lf 7583965233))) (node (node (lf 3691175943) (lf 15033720928) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 7231862344203410636812) (lf 8120901717) (lf 8120901717)) (node (lf 135805189939383) (lf 1044936275599753272) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026919682161262724) (lf 1135043453861691408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228309023) (lf 131955086458956) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 8560081961807954444302) (lf 1990885) (lf 1990885)) (lf 3326211)) (node (node (lf 26941189349391) (lf 8264952087519248678956) (lf 26941189349391) (lf 26941189349391)) (node (lf 57730333810761) (lf 1130485979371716622) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 8560081966206000955414) (lf 16040960235) (lf 16040960235)) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p32350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39ac1d38e7920fe40ac6f090511c56012c2e38069081639dc72f8061001e0084016802b0efe36dc68183db0956204c40c8815111e2154442880911121e4c1de857305d64074196813f02960e846ae8e3f00d6080405342eb857a0b841758e80a05739dc810c12120e51dee3bd88148eff1334269902b02351dee4428793014d1dde2e3804b02ba0e9c035820120421dfc3bd87770fee2154447881b0f821e441ed8187020a029a1e7c3ad079d41fe7288e77024a41ca83ec3d920f702ac83cd01f102940fe81f8186a0ef172c2f950758a46147c27050739b6e41c60168060a0df00ac030506d868608c22fbc40b0bed418e40c90630de141ae155832ea0d30b8419642a385460a5c1a950678bfa185a79dc5fd1e7541963458e7c83cb0b5416d81e49fab052c05c4fab874e0f6c2668faa887710ec219852883b7085c0ed807303850bae38b86f085cb1aac1a942d985ca0bac1a942d385a60b641a94867911e219c2bc47518c7218f43a88fd4a0c72154444477d8efa203a441c88d110517de2d185f6a0c312fc15586e4a0bf04cc681505d8406191a82dc2df032d416634185c90ca1415e3418f80a0ab1a9c381505383820d4a828c5cf097541368268e2aa09f225442c8568a09b173c825c161032d41261d385c309a60f6a823c21f1f5d411635286f083cb07940ec8352a0873d944095041855603ba81fc8550f8140be40c902f0bc540f628f843ea07721543e0886f030e40e62f1903783f6196413a503583d210f404c50338ba21c2c818c5890cad40be42a886ea05b2044435502b85c23a02814c3a50b3612a41de4fe182960462274c3af08063f82273c4e70a3a13a27bfc05f1efd409e24c84e4a04b1a9c2d6858aa04712ac1de4655875a195217cc5c309b20f6a17bc2f7068e0be2810c04100d6002280fc8850f254076007800b0229406e00581168f431a9c3988706857721dc3d042b785760d0415b484380be210a501c35906aa0d5c501411d8056018400a80988233047400b81188ddf16e42c886a50bc621ac44688830ddd40660af803502f1405e18e8319155940560e988990fa321ec3e84b258d761af459247d5900a1f52809c1b7042112de25b8528a02317fc327500f8d4e1b8a806c2db20170b541a9500987120bc2803c0d7022d40163948d9aa007035c077500181da0ad2384c06d01311c1638285850e113f161c28fc49fff0eb429c853b07a11fbe44587ee9ffb1c0c38082ef09c53fee17084e28937126c3594ff9902621fe447887e9fef01b405c41bb82c606ec00f4ff58032162a7f9c5c707b30e9c1ec4ff1874e012c1ed4fef84fa0d4a7f6c1610baa162a7f5c5d500a206527e8c04d1fa120ce42a88329fd320444164fa9802e3ea27f3c711197d3f960dc82309fc7225c41bc88b106d3f8601883ce8d5b162c3a386ad0a513f7e0ad80250b2a05ba7eec5c90be53f6e5df897108d22e321ddc3a507750f561d383d4902322344084fd9809e018a7e9c7471fa53f5e1d2859307f60eea7eac1db06a53f4e35485289fa306e403980b69f9f1b7c3ab4fcd88e603327e5c541077e11027e4c13106fe03ec0a24fc782620e0405281468db717c424486a08d971b6c365858a9f8b06e413382369f87155c09880fd0286137626e8fc18f021ec27dfcbd10eba2f527decb3717a21d945eb47598a8e1d627ddc7450eae1d6435385a70b15001e00380031f7310940424fb782be00bc2d782a902fd01a6034800b00cd1de600487790eed3ed6302841a87d301741f44fb3825e3ec642d87a791161e9a1f4c3af09be175c1f444bb82c20b740cb44b5896a12ec2944faf82c2173c0ca4fad82963eae08b8fa9803a02e27d3c53f02b13e9614283529f471b6439e4fa184fa0bca7cfc03b01dd3e7606b811a8efb1df44404f9b982e14a23dcc7b910d93e662d8803d07993e5e42a880e9f2b052c08a801d016d1ee644787b89f27052c05e4f9181b20d4a7c1c14b1f05086e10d821506a5212643b884887cb0ebc1f24f8f875e0f9a7c6c5d30bb608ca7bfc3af1efd3e2e520875f14853dde1c283a28f5b3ddc3d64f89827a146c1a94f8788aa3e163c187b29f0702e400e81149f0317fc3264f7f8bb60f9a7bec5d9032d3dee06e81149ef3035c08a4f77913a215a7bac0eb01ce007a7b9c54109853dc62eb8f6f875e0fa27b6c3af0bb60fa20ccc1610bb606627b5c53b090e11027b4c80b0f1b22143c64827913a209a438c88510e11fa629d84408f0f1e1c3f44f678e8a1d627b2c88f1011210e2ed8196907f21c4442880a9053227441f47838f0620a23e6c8950f991e063c088429ec70d8c7a848479012223c4234f3b8af23cec4034f619012223c4364f5f8ba219322fdc1b9046517e62fc857b0bf53d762c285890c993d6e2bd857d0c993d662e887029eaf0bec7aac34d04753d4e0b1816506a53d460dc81f49e9f1d141b886370eb53d3600680b89e97015405c47bd86ee1ef23cec7830f3603323c2c7850f393d2614887fb0fc322543f04f47852a21927a2c27d10cb06e41b483528f7b09ec16546558b5a0f3a329c88d0f7902fe32985830ca902f605e8015017d200e3c388028eeb1dd443285788fb721ec3ed47d7913a1f5a7a1c0d7003d3d0624c84c4912722544494f3f8ff23cf644e87ac8f6b21843da4f3b911a219279cc415087d) (ReplayFast.packedGroup 6 0x4c40a041478262051a0b7c7430e9d056e0ad816e876f0e941db43b9874a0ee23dec2ff0f7905260988148828b04c40a241438262050a0c3c15d030d0f6e1d383da87af0e9c1eb480587fa3e3a3dbc8050f6d1e7e402879e90a3218442f483b90c220ea411c86110451eae43087aa9033215440c482190f620823e4c87b0f911e6e43d879a8fc7222c3f147c791161f1a3f9c8950fe51dce44a8772903f225440f47f5913a1fd23f5c89d0fd5213e43b888690632214418478b911e1e2a004c88d001115e643485788a27214c289484d909e144a425c8510a251fd642585128fe72134289433d8fea0cf23b9c7f3067900263b980089cbf171c025844d07b102de02280b69ca3013c8374e3f82c23faa24dc747093538ae0258ff287630ec47da47598e8a1d623abc5591f8d12ee02d84ba8d671d1c35941c382c6070a0cac1610329064e0b0819288370ec420d418182be06020bfc15f02fd05ee0af817a82fb057c0be419182c206421e8c3ad07a118263a486088eab1d143ab47538e8a1d52252c7450ea50a1e0b2828687670ecc252417982be05e23adc7450eb50f361d683cc87970eb41e54d5d80b63df2629c05b20a1076e0b181da8333017c0cc4881875a3e62404c5471e9d191e022804b1aa502c61a6834905e5019e19583610659011e0338e6b0162011c02780450c8d137e24c84e080cf137c023804f00ce210c83f4067808e013c03386479aba20240304067808e0fa47408e2b00ce068c71f81a51ca201a42018e5f1cee0fac02780430c8e41ca407c78f100d191e03385930b7a011c0278c531f1e12ac323880f057a01841d08855203a0c9c4378881029a0a242f18659212a0a6473f86a50d81191e03385930b7a05747c7880f074240ea26fc4df1ced15c62b8864689bf011c033872d0e321c8c7288e811cfe137c2eb82e10f413786253904083f301440b0821d032907ce0f9834303f136de37d873c808f39dc023805120423782023cde11c5639dc0908db7008e02c401690ab80a60182854c65b0bc5408e1fe9022a14f014c03150a380d602aa7c7c029204539f602985d31f1d02c605890a300cd39ee2ff86389a07410c1ec47c1827e0562058c0670bbe02c46f0804f00d21e4e03083f78062103a115c02d1e8902c60338e6b1cee0fdc2dd83a70bbe1354090812307b636dc7288819005a2154034806110de103c00b80b10bc6164473f84bf208102c673b81211b6e00b48538061009a35740338e6b0b760e9c1fb84d507b620544428793103221543e081231ca20e84115815d18a61964337827504ee39ec0fd81e9030e340c15e80fb00d60c9c0588297212a114c1118e7ca14f08ac03381a31c7d4296197909584ea219413b4f45809e01823f8c27504ee15ce1c48f448457019c7358e2b00a208ac1f583f10fe108ae71585732129065e02881611fd61754113822b032d42566db8889805a1bb602880608ae738ac028816100ce39ac2dd90a50fee3a0484a881910aa21bc4448e7709a61bb42b950958fee3a0402880671cd616ec1d383db05f213346f082dd2129429672881251ced428e3938e768fef014482d47c38fee1f0a850c38d02b1427e20b8444832f065c168c2d106a542760188060a13701340315099809a425e030800d01753eae02790948ddb0b747d54573832e175473e86630bc615cc37650958236003c03050938d4e1c2a848c6e90e713df60b082ef1ef93eb60278fac9e9b3d34030508f81e602a282dc16120b520d644a8834a0c31cc48305023874a164c811508b874e422a25ec1e904ed12de25e84b6877b0e941de41db8c06076a846c36d06a5210e0b08842a11713541ed484385ba210a844c0591edd413e8278834a0c31a9c2d69060a0b7176482d50878c0214a2842c1df06a5420602f8f6ca0cb157c275406780ce418e1f58068a0bf166c25786c0a09b04fc08b478f911a1e3a43ac88510e93f560e585990852419a73cc14b022d20260068fd48fe3397c018806285d722743f8833c80cf019c02982ea8bef0e8413b42eb80ce00fc73c8e6b074e0bac0278051009a37847158d5d0b8e20242fb8e7709aa0f6c40c88550f8205741d0832d057a061c0fd820b20ca09d2404c5c70e1a1ccc39a8e771d0239fc26a90490d4a0b1483145f780a238ac0268d5d1c7e080401f804f1bc2171c0ae83a71cee13541ed88131032223c42a88090f82061c15e82c506563a042e585f71cbe04846db82ab1cfe40a4013905e83cb057415e81e5063e061c0fd826ea07f0dac1a9477f8d4e1c02175ce51009e42046f040b78b7e114c1ec40679cf20f9c1758e791cd60e9c83f806700c239dc205800f004200b40158e5f1b6e340c255903f20a21dfc715804b0b8e02dc1ed8e3f1026206444788551012222482683b9077a39fc21485730b1a1cd473d86910be6172c74087170dd940fe030802d1b6e39dc7d5c1211bc102de2e3804b02ba0034007802b1a0603046ae814b016e04547d581fb057a40fc40c42eb9cf20bac1f3c3af0b9a101c1f3508382c2210a265c6fb05ed0bae73c8e6b05d61c3483f87330e6a39dc7408e7f0b86134c35284cb1bc24144715804b2092206442a88890dd9413601080312052397a265c5c3074e012417c881910aa222437882bd058a4132263c4c70a2e132a840c1231ced40ae37d84e685d7)) (q (ReplayFast.packedGroup 6 0x34f45c785670a0e2e2c2538f9f02a60c844b8c9c501f62b9a14bc1a51aae0e846ad84d51802011c4ae8e6b0cf20a5a4a0cf5d0e1502a60348007081e00c41f58047015238bc714844d008a16ec1ec881110d642c47188f451bae25040618cf903d210f408e4941a11e38a2054c069000e103c0188047218a433c0548e6f089a018402788339bca13544ae80c31a0e04840998dba815300c4034804700c2005400b804f015211347398ddf1066030c09090f8906731441d083eb024243e42b38679052e39c4858842710650a5e343897104ea09dc0808e750372088c0f3900b128102a61d083eb008e02a406190ef206e048487c8e5f09aa205c408884910d6141c25390b121da3e7c099829705562f9468685910bc619643328275212a088c68550f99a0243de0998db4a06f377c81b8e5f21eb163c338902ea1df159c02350ed9b7a40d467340a98742010c1f580470152397c40a881b203e20c43e1856709061964338827503f602ac057818700d603ec81bcce9206a379a054c3a107d6011c6ef8567024236d405487bf82663402054c04700d62574021810101fa02a43c7901f105a1efc2419037030d20ce4198484a1d7129c1e850e98b22178a867c00700d2103c01890cf1caa018402790eaa19f001c02390cf089a069472750cf80d2001c207803100c2013c00a90c507d6011c0d28e4f1bb6397c26a881110d625740618cfd206a395c858c58f0ce2178a847c4d512b9001e03483eb008e014c20180071aa638bc7198e2d207341bc67c80c30ace389c67c8fd52161001e034840300a60fac02380071ac235642de859320de337c7c78f6510da178c3328d651c9b174c7b7400782ba01a42018053008e010c72680071d0639841d28e6520de3414061806b1f1e009c86c88071bc61e3c84780089ccb113c7b785d31d0d001e034805307d6011c732800720e2014c837804302ba433c81c8de51b7643dc6835039808616f481c80c319d2439e0908ce6a073439c2c983a12071439e40290e8a073201c7b2878f10da178c32c827504ee07ec057813f1f4e0dbc09e400780a641c4029906f074a010c0ae9039089e3a3c7b785d31b7e342c0148805018601ac0035039a0de010c0ae80850b7a164c87380c300c2339c1d0800f100a046c4038f65057a194c4369039030d439e2c9906f21b20e840308ce7001e201408b88071eca04fc3c7886d207202ba042c0851a0d43661d2806b1f1e009c8768806a19f113c7b785d31b7e04846f44e6580d2100c02983eb008e398c877805321b2014c8378cff0186014c8378cff00d616f40218061001e045c08d813f057a02a43c7901f10d61efc0c381fb0416399c1d082750cb21a1c2f1858f1cc93936021815d00d2100c02983eb008e439c83f8e4d219e41bc683808521ea3792042c425004e01ac06183a521da1e2404250f1874a030c035842521da43c2867c061005a164c2de81a51b6220147b2886d219d43de014806b084a43ca726ce63034a393287ac06b004e109487990711b7543ce1d280d509560024878c807077143be83890d51bb943b63c7800901524136069904ca1d7048c6f250e99f1e339a873c44f1d1e3dbc2e981a51cb143963958e38a1c7049469e50e18a7610fa719c44f1ede174c71950df883a108c04c90dd83d23a1286dc13f01513a3e2278f6f0ba63a3a86cc44f1ede174c733502180d6009c810480f8156203c1dc50c9a19236c40908e52a1af377c6ee8ce9089a01140358425207740ec05550d59b6604847304f8f804e3e3a822c70d0e6635a41629044a1a7166c1de50d181e6029a867c6790bc5433672081211b5d432e72084d71c95432608f81231b711b0e01885a30799165e2cb874d0d85431e35782b8a18b16f42e38e6ea18700c485350c18b4616846ee8deb005240a285fcddb1bae06846ec4ded9bc6134c6f650bd9bae37940d18dd8a17709fc06f50b980a2019285bc51d0ad942d62e5872f0efd225644a8e551c4a068c71c5021a0423e3a821d04307b542ce028888c9ceb135426b8e74a163009c7c7847f215f20c440550ad99d21354682507f9ca63a0c0d28e2c9ce7113c2268e728cab12fc32a43e580a60f92839c41700ed3d5e1c48f56a0a311340228ff3208235742e7819503f602bc3c8901f1eca20541ec856f0b8639a4687842507754106022844d19f2389c7ea806b015240ee3c8901f1eca20547ebc3bb0ade0f622e2ce3d1ab6340403582bd1c5240ec021820105c2029c73a901f0b8a3f5a81dce291c9e068471e5025818a030c67d4007900e202c004878d000d408600488069ffb203c0544ff3808a397c40a901f015202bc035820119f53fae7378e29034638f27ebc7bf030d3f5667c84251c4d3f3e726842519f93e667cc8e2a9f8f16ec1ec4833906621ba7dac5bb0cfa0f647cccfe909053e5633e866d1d1d3e3e2128fd69f071d04353873e9efb39b40928db49e9f008c255842507713a0601187789cff35746b4489d913a390273bcf5d0e0139ae226844b1ac922762698e4a912b223c72181a11c5d223e0d281ad1c45223610f888b8baa0652443c2bd02311d462d387508eef03043bb48858bb23ff243dc5d121251bbe38886ee90ef01547ca486980aa3e0a430c7490a51217e026806090ab19847ea4853875a409217cc3a705f11d3e3a28fce8283) (ReplayFast.packedGroup 6 0x3dc0d1820100863a3c7318d0700d6009c21280ab0f221e3c3c5882d010e095c24040f780a6390c71d8cfb0b7a1c9c7218f8f1eca21b42c985e30cca393472340a9827e221c0c340858b92167c34185f2800f01a400380851aa602a46ad864701ee357a14bcfa7027903de03480a91ab6171c1f580470e56355c07b840b1ab219446a084d507b6204c7b281211a7a00b4099806119be005c6f040f78e4e3582054c40700a6357c6b087191ee235a2042c06907d6011c0428407081602a45b840d589aa375a054c069010a102c203800707d6011c0548e6d1cc20e9c2e38e5f1026206c3c587c31ffa3414015906f1ca200546f190df01ee03540998db881ab3d94021815d01aa00a43bc83bb013a16640c38e8505821a440f485f71ca503de72f8815089a20c47a78769090102a6034840b0e1a0fac02380f7089a171c72f8813102a206c7b288310f8602a4061829709e61e243f886590d22140c23e8423026634223f8c70d02662f9467481230fe233f23c4c70d0b8e397c4098f6510361f0c06184f3102a20c422687890cb21a442b3847d084636f40908de68f13171c72f88131eca206c3e180c309e61e247e78123024236c460f87f187420cb43f8832e8f13030c72f88131eca39d2279c043009e39447a2800f0042046c81482bd1a1a061c2d0820b1fba342a14bccff1ca2377409981211b6502a602180f7008e113403483eb1cbe204c7b288151062407c3c5840b0f12271414b900b026601a41f580a8852f010c0278e511e8a003c010802d022e04fc057820b1f7107962b0847b1fb502a638680470152120c32c895d09aa37b46d185cb218217ca07bc069080e1c340238c510e56393c1d0832d065e09f407b81e51ce61a2c13a8223214903de06180f71a01079627c895c815313cc4ae4085800e01a404281e51c5a38bc1e9870d0e321c8c054840f1c6e38d41d0906120d236b40908dd683cb01a414b8e8307d6011c72f881b0f86171c02283d30e1a20cc1d0832d065e0af40c381fb041609d413781e5081d31560f4869683cb0da41d6803100c2315474380190d0e1c7c38a8e891d161a9c2d681e50ba207dc303858a90670694729429780d2011c22683d3081e00c47a2872710650216023806907d602147178e291c5a014c2018e33207102160238069000e02146dd8e83052e39b40298e64852f40846f18e6d00a641bc68280c3052d36ee728903501863412042c04302ba01a41f580470e4e39bc02984031d1e41bc0308e631a0e0214010802d00d610946f290f31b7502a671780a91c5940de8578480a06b38b4810804f008605747418d051cda399486c50219cda100c73040a98e5a3892003c06907d6011c0038407081602a46a98d5f1ab6356432385c70ca2350426a83db10263d940908d3d005a018400b81231aae37840998cdea023411439a8d669bc3009c2129029077237846b346518b8e013c7288f4519be003c010802d084a046c69e82bd09560ee440386531022061c71581fb1cd617243458651202209d41388607073e07da7a7ce2b1fd211fa054c069000e102c20383eb008e02a45b8ce291c5a389c226804516e2375c26a83d710261e2c7fe8cf9024204cc6d64b71809e39447a28cf9001e00840618117027e4102054c069000e0fac02380a91cbe204c7b2878b16e23d3c7fe8d05005641bc72880151bc6437c0998db9204200a434883bb0b323a12810cdb9219200a41d083bb04ee166486e4ffd818627127a7c04700d20fac5b88e5f102e2124409878b1eca171c2058f4f1ffa030c810802d00c2005c0998ce9215a048c67e85670a0e129c25480ef05563432810c04700d20fac72f88131eca1e2c40b884916e2102c22685c71e9e3ff40618e751f9e135409090c90ace141c2548dc10e6a2e3a7eec68b1fb93ff6023844d138a3ff4099900ba15a25727fec06907d6011c73a908f1f9f368c01484ab07721074211811d03d2379a73ad0e71ce93d3e40d87c310261e2c7b28043009e39447a2800f004200b408d9029057a061c1058fb901863d3a7dcd029138a3d3e6738d0d1a1612ac2d0868b1fba0ee439a81251f9d39d66748f4f1b452dc603483eb008e397c40a901f0086102c3c480c319fe39446ee813321a91e26034840b1cc2011c2268789211e37723c4c04f1ca23d1467f800f00d6436c08b40a980d2001c2038e6d015203de7288ddf024243da054c069000e101c2058e5d074a39b4021815d07d6011c68080c300d6009c21280a91bbe2dc41d080f71ce61a2c13b8275038a07ec04387890f1e434400440f79bbe011c4ae856708fe20bc07b877896e3377c0918e4e81531094013806b0186010c0ae804f1e8a003c01681171b6a04fc25583b921e2201c4058e730f1e1e3434580a7010e07ec0e28270800f02a46af80a9000e01a40238b71081d271603580271f710a5e021829701e627125b8c3eb006238b47418e6d218a010c2268e5f20fe205440883a100c2407c435801521623a1481a8d05018601ac05581fb041609d43438e86938b0e94021815d20410a5e0358ffd1f1d02a6003806907d6011c20780310152354c6b08d5b218a191c7a28d4109aa0f6c408886b034a42c46ab8d6300c2005c14b89c51cd611ac22f86870bc62dc42c883bf0242359c69e82ab1f3d27166ad84d507b6205c42480470242))) (q (q (ReplayFast.packedGroup 6 0x18bc34d4007845a222a000c00700a200040338f6d1ab5019e0338001000e014403483eb008e01840108031005600b46ac8cdf1a7a10940638d55111a359473585bf1abe12ac1dc880710220f5405484d31cfe3502054c0492115029e362858a80cf000400380a91ab6029c6a08d5f09aa02b40338c01032e048409a8d3c815b00040538d411abe048c6ab40a78002001c0288d5f0b8a314c6ab907121c5019e0238e6b12b90006003805100d20fac02385c5080e173c205819503f641bc00080c3204a41c40308d0119fe341407b8ce7004211342df80b70956204c40a8f6510ea0ee41de84750ae1000600385c500a241bc2e7819503f601a4205840707d6011c033844d008a02b4053839f000234140358425004e40ea000c0510b9e06540fd906f089a0e7c02284f3215a33a45f283d7102620547b2901f015604840008ce7205234340918cfd0e6a0aac0cb839d065d13ce022844d00d6009c05590d7203e135440a83d6873f011449a878920f20f5a053c0ad00ce0114023844d000e1714028906f0b9e06540fd806907d6029c226804509e6205480f80ab00d6402a056c067008a011c22680070b8a014483785cf032a07ec034840b07d6314c6ae839f208e02b46828e8b00d6170c83e40ad808a1134328880f200e04fc0569051203e009c40a90491a1d203e4e28045089a01ac01380ab101e407c25588152092370a328c04519fe39a4035907b20910e7e00385c500a2173c6ae8c5300ce0114023844d20de06540fd806908160fac3288889073e029e74380a71a090e7e1cf889d138b33f40928ce6913b0114226806b004e203c3f884ab1b7d0e7e226895d09a622741cf8e5a8ca301147338cff014f02dc035907a80cf001c2e2805120de173c034840b080e0fac0238e5d1a0210940338651208e38f405390571ce1019e20584071cba177c03383eb00a241bc6808027008e173c0ca81fb138a377c020880f095622246da49c580a2314c72790711ef924f626a8dda926b398426a8ddc910f180c037480f80d61094407483387060e8a416c027084a1204417882d1eca20447eb47f1808a02dc102907a8f7f19f43328e46873f0c2c18c8313127a252449a839f0f2709f41584791881e1e3e01886ec8f13377467f804121451c1e0e0858a815f169c3a040ad815e001405646519eda39ca323c86d0bc51716003805100d202a43c945778db21b5c1e844f3808a02dc1eb84d51bd1120e81783d8876f12fc1e842578b0618e207bc051111a41bc68540a9a102001a037c06f0385019e73684071d05010e7b085e2800f010c6af8043000e35540238067018e337c7288d411aa601a40548d5b0b8e191c1f584d507b6205c40d884f0f8603dc6b081a11aae40441248187057a0b143828d6881ef010c6a9800703463552033c0431abe010c6a9804700d2001c0548d5b0b8e191c6aa83eb0cfe068c6b0840b1ab203dc735856700ce1c340428d6308461664242882f105a3d9440883b709de0f6a033c3eb0cfe068c6b0840b1ab203dc73585670b92171c0d08d5700ce0f6c40a8817106221242428507084612a46b18d670e6a0212033c4d509a635046b4804f0e660b84033832b0e0e1e847ce90c681ef159c7cc40d38ba239da054cd55080e068c6b04043815238b402380070152388c0628043089a01a4069908f1bad034e06283eb009e394407b840b01a638ba07bccf9008a11347138fd5004e410409f90071b5a12ac87883b90aee340a069c0c5008a11342dd867d07b220544188567090502a60218045008e113403483eb0b8e397c40a881b203e1f0c06980c5040202bc0c380a901ee03ec6f140f7808601a41f580471cbe034c40a883101ee031422685030cfe120a07bc043008a01a41f580471cbe206c3e185c701a608040c3844d018a205480f80af01f6010c022806907d6011c72f881b0f86171c0698201089a031440a901f0156000405480f70816204c7b28007217e37748148deb0e6a258a069c06907d6010c023800701a6376412b84f28adf04cc6d744f38086001c023806907d6034c6ec8e4109aa11344ae40f780d20fac02180471cbe206c3e18815203e171c022844d000e03dc0628201015e061c05480fb217903de03483eb0086011c00380d3217a03dc12bd025020704cc86640f7800e3904003806907d6010c0238e4307a6034c85e81a51c72103c07b87190e46392c7249061219903de01884d507d6397c408886b102e21242e3844d216239142d485671e9e141c20e90ea81a7397c409815d008a11341d3804f1ca240947f98cfb027e01ac80381171b5e034c74040a9815202ba021c00700d20fac02380431c4638a4062840700a6100c7198e2f20de389c33e8fd519f212048578f8e814f166403580270396021c7b483ba8087011c034800701ee3fac2058e5d1cda38f410080c5008605741f580a7009e377c33f81210ace36d43df83a500d6009c21284f2814f03dc7f5840b1cba0e947368e3d04020314021815d07d641bc680806b004e109412b8ddf0cfe159c242882f105a3d943bc878f0ca60eec053856f0206061a279c485105e20b43bc878f21a1095e6808425004e01ac1d28e3d018a095c6da84ab0772201c3c78009209a029a12bd00701ae04fc2e2811a81ef0fac2038053080641bc07b8e830346390207bd02500a6) (ReplayFast.packedGroup 6 0x756049813c83a3075419881d09cd7154c4db4e698a8a1b447314e678a6a1afc0b78fe31cc13996300841a9cc70dcc3aa4e61892e13c42594d538a6e354c6f04ddf8a96377a11cc357048239820c0c5af030108d611c8349046939860db81d29cbb20843d941938bb2064a71bc4a101bd38d61b38f669c67145c2724e2f80ae0642713c52706a50c561ad8169062a0a4a710c5ab02f91f763ee82109bdb16ac0bd4dd181c637426f5c74316b91fb63b987ed058d1f763da87dc9bd306141064de782f616bc2d5875a9bc3185429b816e9bbf0dcc7b34ddd86660a426ebc413085d375636987548a1b14342594dc3831240226dfc6290c3a162a6d8c3711b6136f613e82b49b77147c2224db58b520f3a0a4c37f0aae04143758149059636ce3f787b09b6314f46b24dad83de368e2d5817e9b4312642714d698826115a6b3c057003d35963168f66928317444a04d638ba21c026b0c5c90be9356e2d7817a9ab3106c2944d53913220842174d41807205e269ec081013e090c0a38fcd1a731e6c3d94d0f8b4a245a686c0551e85342e37286e104fa4232684c0d9050d341e25790d2800f015c0034d05806a05f260fc5b1183d2f9601c8be49a071aac1434d01832a15cc8254cff8b6200f41e843b180e20ec267cc2870afe05fa674c1c306a5036e06d83b299cf035c15380ee99af00e415788a498a30aa40bf4c1f807a0f3a600cf610775195601d8654909710bc410884a97cb16945b8c2a702fd271620a860892bb09f417a4957829601547fb49358bb6065248bc02f02f924562598837109922962d7817e9117014407b487584fa0e2417a478f8a2a13923bdc3691ea10fce2d2817c804b11347da400380060092020c4ab0779000e0018ee100823a441cfc02f1e8901060d4819b034e3ccc7608c531e1500960208f2100a600941cf404187e63cc41e984e700d2000c770878f1e6601040d18ec080830fac71084d51b4201043c78f330b760f6c4098f6500a21dec79684091e2220148388dd48ef7388426a8da100061dec770478f9c4213546d080031dc21034796877b889a03144ae43f3804a34e4083c02b10bd02ae26a83f307b500967108f31004a368405581068eef00bc0314107809a041a2c6c02f03e502ae0128da1009a01e47108f3100063b84055858d1e42100c20384051e223ccc79680ad0cfa10944ac869b0346001c760458d9e6238840128da1009a02ac1f583d30092135427387771e6616ec2c6902d07b51dde03c840b081a3c4479680ad084a255a2c6c04d00063b840d681a303523c2c7608e91000e3edc79a8f370cce1c8c87440ab87d6000c77080c71e5a1014445840d20e23c847888f331baa012426a80270b76410c81140259c423cc40018ee100d6030403483eb004a04fc05590710082000c770805300a23c8476084d50b8e08043bd83da815702ac7104197a09606540bf857302f9009603483eb00063b84060806b1c42010479881971e42139c26a8123122e3c2c09080f31baa00943bb88891d8100960168025004e3a4478882a70ae316c40bf419780f2100c20384051e223ccc79680ad074a009c2128f8f114a245440380f30011041e031802d015704846ea4023869207d2001d063020e3b048598f3500a215c46d081971e42011405b8453102620547b2901f10ea34e403580031e5a030c05581fb1f5e3ccc7c7878f1e21000e79881071d8201444458f110006375443a8d39004615c46d090b31e6a065c79080b710263d942559023077a3ccc2c685cf113b103434a85f4911700c4204806490eb041c760880f80a241ba2e2c5b102f9065e0838ec100a20e7c0cb840500d1065e0838ec121663cd40018dd50ae23684796844f01863dfc20184071e223cc47998805084a199481b41079e62418c0018dd50ae236840838f33032e013c2e28f11005212ac034840d080e3cb47908e5f10263d941de83b90b1a16742128e911a720f9e01781e102f9065e0cb8e208577014c1f34197800637540908f30820f3cc40018dd5033e3a440178f4502423882041c02f02f1000e798802d00063d147104003805a1bb476080031e42014c0318407032e3cca001c02d0dda3b042e3887500d20fac054881b0f86205c42483a101e20f4c27384d50ae2368402080030106061c0fd820b04ea3cd4246868b1e5a3ccc226819f0e4e2e3c7488fb70e6d020e2b0806907d60af419683270e1a0aac2838f3701f612a4788813302a6102469c888b122d000e01686ed1d82171c43a806907d602a440c886f10361f0c40b82bb10261e2c1d084d50ae236840ac813f101e04cc32c8d3900060af419683270e1a17c41558f3321d23cda001c06b0082041c0c3800303f6082c1378f35038a1a34041888b81863cb243ac1231e15203e01686ed1d82171c2b88da10082335c8388069002e0fac054881b0f86048c78583a104ea09dc0fd838d03720dbc0998187047607dc1a982bd1eba0a9c143478980a6101c0324571809a15c402680610f123b0403483eb009a0034010802f005a3a446ea859d033e3ccc203840d1e623c8479684ab077a201c4088e2b089602ec1128f348f13013410e90968ca3013407b45c58062102c0324571a13a3c42279c04d20e1112600e80ee88871014031439fa0de34e20cbc19f1d2203de0178060815b110c28c844880cf)) (q (ReplayFast.packedGroup 6 0x17c41ac890311fe1d0439f90a311321f4441b833506f20e4c1c8837715163b1c57f8269207628dc5bd88978102074a41bc3590c1617c43a090a31136200c44c879b112e20dc4488f3d0db22ec429a86c90dae1ad439f9051146e41a618c9036a0a317c448188ff06d218742c585d70dee2f0424b909d096612c454580e1076a093409e840f00f211640684605859a40542f886050e81208e41187d2a07f1d2413e84970c0e2e640518fc313ce0e2c81f4605966e40543ec85f106b2240c47f86b50db21b5c3648bb120d2425429a8a8b06f241e451b81b720f61a5c32085d10b16181424b8b991782028c82882110fae1fe283ccb3715160de437490970df61bdc57f85f120d2414418487f90ffe1f5c3f5879b20f1425e59b83790be241a45e08369166e0c641cb8ec70ff61ff441a87a71cc204b40708101027a2bfc0f087928fb317c439f4605836e14d432086051732028c10887d9106a224c2588de1076a2dec244843ea12b240c47f9057212d40562f88b3706b2240c47f82fd06422bfc12f8377209a1fec3ff87fd11261e6c3d3812d02022f0480a860b21461cdc37986f72129428e35a86d902de14d45d8505f8c16240c47f861d0c5218bc5bd853702de1ad439b86f30dee162a80acb3706b20c8457f8377209a1ffc3cd87f90fd61f5c12f82fd0be2405439b86e90de61bdc83c5015966e0d641908aff06ee41343ff879b20bd0b362f88b3706b2240c47f82cd066a0de41c9837715162bfc19087410e7e1ad436c86d70d921be45d890570b1614d484b861d0c36182c51b8b7b02de020480a507b88b2122483d509d91fe240c82b82690c3a06e42c585d9173208d4119855501360e340a389e6a12f1a6434b826908b2122451b907b96f62e6404086150826354a166c5f1166e0d6448188ff20f61d0439b82fd064241343748aff0ff21ffc3fe825f1e7a1f5c3f5879b0f4e0b345e086f30dee41e484acf2d16f64254314908ea12b240c47f8f2d16f6162c30e908f946e0204068908b88be2e6283cd07915160614164833920ff416410650798be2240c47f90790b1641fc51b907d86d241f283fc5f120fe422c34b8459091239cc846c08116f5422e5cc868d21162dec22f9076a1170f0420780ad07be41ba83fc5f10db61a845bd845920ed41f61348173078f06e40f842cda042040427889e705960b340938bb104f2061407084c51516131c292838d078e0f14432817d06d60ae283dc5f1166e0d6448188ff0d6a1b6436b86c9176213c429a8bc120a21fe43fd87ff0fae224c3cd816f0c16417c39f86f70df6162c57f906920f22a2c83d869708b22e6405180cea0f719045cc80a3030a084a83cc64903821a6434b89c504d211645bd8a3720ef02047395069920623fc11e824d0d32415c545505f86d61b2436b85f1120623fc59b82ab027a097c03c80c901a2116434b9057151641660518b98a0af1924325858aa0a3240c47f904d0e7e1bdc37d858b15fe0c241cb9037047a093451b8a8b0c3a192434c504d85fa39c612f83969a7b1524738482d870234f21f6c3ed1059410e2a29042a08f103485c4025818a00927b8c6d91ee10f2e2d683caa06b151481a4feb8b6e3faa417c35d105d3a1e22d8e869e63155c79840ab809202aa73cc0551cf101060148040911f06ac447501f86da407a683c0291a0d37861af8de0a08b16940bf42f980920be27f9c29f1fe50ede2d683b68b8b00f42e24e638a96398a361c40b0d85410e0f685ab02fe4106075813c9ee309f40768f70a0771bd437c8f2ca07314ec245856ca06f0d5c12c839687970f2c198c549066140d607686d9098940be0268234a053146c09e4bf397e614a226ec4dd0289408e0a38d39019d40862ab80fd0289407e36987529acf08cc11b806d1acd40466a8900b89a6352a7fec6370eb10b3e2b08158857f0afc10642cd859e0ccc1664ff58ab23e1c0a14ff381b2340a1dbc03b076d3fae2c790a89f3b013c7ce49af81fa04044d74f698bfe3da2462c39511893f8e02b8ff69fbb006c7fa4fdb8b260eea0f6c03503d93f5e2258b8e9f7300f47dc4fd58cd22e7a3bec77d20bd07b62d581ed02f929b62578a6c9f9f1ccc83b4fcd805e3ee60f18e2098a316bc6284f618bc63d847c74fb5833e011a7bfc9771efb25443b68980926b017c49a4d61872e1f443ff402587ea00922fac59f0be91a263448d609ccf10240344005884a0012417c0e31ccd1e2e2ff9058800b0fb40138481105a20bc002878b010d24be2ff85c90d061932491c6c50ea9093e497824f123e09144a7424f8482093c491492f923a24bc12d892694c719ac5314f7186420ad20c0c03903013db62e4864c9ed3174c3264f4f8b1218fa3f8c06b0182114c3f84f438bfe3fb247bc4d911ed3cde36887549e6b160c31f4f3380d60304043487390e63e5c1dd4f3181fa050a3a7c54306da1d3a796c61b0c4e162a790c5a90b4e1302788c55f0df604442724f0b86e6152c7318f670d8a3a12770c7ef0ff93b063a486050a513a460b1816104613a3e084810f003d3a2e244862b0a8e12641df8e6d09823ce43654181855e0602744c1bf046d3a1e2978dd69d0b189430c858a9d031b3436e858a9cff153c5974e778b0a15ec3724e758f3e218a739c25501a139c609e8655015939b62f383dd081d0cc62d68655079e) (q (ReplayFast.packedGroup 6 0x9240c2804f009a37bc0a78d6b0202157c0518b8a804340a418f8aff055e056c0e282890041056e0b8806080432a2c12481851c4641c403480611b8a0fac01080311d2a16740ad87bb1f2e010474c5029a2ce2cdc157901186d20e8a7c4d0111a8d21de07d830d1aea21dc6fb4dc7869a07ba157d167055e0e8459b42ef854e40a2157cbd722ba09b46e3816120b209f415782f50bb2065400d827d06d244c47df827d22ed0abe8ae8bd704da3efc82c827d22f6371c02d82ef1f5e06548ba858702c20da439c80bd055e455c8b481bb22fd0abe1b481e103ae0abc7c45181819e1ea63cd87a8a2ff007c8bec3530a4e01da8bdc15122b945e62ec8057032941668608dc6a03b40747a24dc7a2ba09b45eb8dc71f7e09f41798369226244bc47f8903106d3a762bf85f29b8f371c545429b85360d4a6e3d15d17ae2bfc0c2917920b2013c7a2907102e200c415b86d90616371c74e8ea309562ec282cc18520b20c2c6f88d6d009a41c46e381211d4545e61368fbea2ef44bc41b517586d205c407482b0a2d302448b45173809e046a8b8c8350f4945be0c58232a2db08dc11885d522d7014482550f7a0fa192432590570e8e43da8b4c3690266022c87d82b0a2cf0e3c8ae44fd89fa04ba432c38d10c941f6314907ca2cb02440f751638f66027c3ed820ca2c31bec08882f4a2bf03ec16550b98a8a42e28aec289059a01a20ccc00b0321064e0c981990322016c273515b9732028c8acc465019d454613e912f0ae61d1c8a84bcf841a0ce41634bcd814215648114afd979a2f3a544ca8913ca405457e515784fe035c158513fa27e2bf28aac36d2281454e316901ea2a309f42b983890e9218128a7c5d10e1545363698e62a29718bc0f9514988d6451e85f80a10f392bc63168dde8a231d5c5cc42c39e7a027c1618511028d29de53b818515e145163b58bd0979f2f4c3b58bcea2870d240fb51418c561d6289fc185151144f61bd90bea2771fe479e90bf173144e621c8698a26f059487d513588523b8a6ddc5151b7544ce22c80cea2631d240de8352a25f0da40b986d705650b0e0988f3d0fae0b0c175512d872e44ae87580cea1e3025c8785129830a35b23cec79d0f65449e3c287d2a24b0e040a3512384fe2192881c0b522052cc6598875d1665075607481d4a2430c2c0c28d751c5e3a4a88fce51029d41a604f838120d14476244862f0d2d446e2448066a2331a94388877ca22f016c0ca483f907e185a88ac0e501d2007a889c515027944462ac8fc8a21f0efc056500186d64002852c5370c2a42922d9c6350b6544360c283071d25442e1e090c4a2130d341a18706a20f11ac0675105869a0d0c15951038166007a57acaf501fa26aa880c2810d651df63be8d06a1ff0acc15a803902f943f686290ed07a143ee13f801ea1f31b5c39c50f786d221947a982810b151f763ab83810fb90b0e10682c3028140be028902ea1e7207c3cb50f18a9204f2877c1ed057143b601890c4a1d71e1440050db8466436c11b50e9882a105c0e147079ea61c1c1a950e7849a09644fb50e3806a0fca86bc37921ad437e3cd80cea1bb015c82d50db80ae412a86cc5f10d3d435e1bb8a4ea1ab0a041a950d3820a0502868c3531ea606f42c550bd86d242f2867d0cf14de02844ca50cf813e028c4e350cd9e8a0bea864c40f1f6b00c47a24f3f90d6204405b4f2b9e7e0e5a75dcebb1f6a3caa863c03707a1431620780531edd430602881909e8f06e41b48f4703dd42fe0508559028d41ee2a0907aa17b07c414ac29506a52f363b08765179942e6076813ca15b04cc15c50a98146117c06750a58102375e22f8dd6912f185444b50a38102033284ec1bd138941a62ab8146a07f0dbc04b81f4a02b027c07d814091371fe41cb42cd959e0b345eb8b370ec23ef45ea85f1202a40fc44d8740a09b0ad415980e91c41226e5eb851b209a28dc12c860b06b2428c44c889b0fa2200c2a48b7b0102074c19a9068a09b17c482687410c160d64851889b1006425612f908f86320e5a81fcbd7059a3ef459b876117aa40545ea854906d62dec81f8a370c2a0204847909506122bfc13e81370569425609d8d22a11f17c41ac86b50dae1b24851909511322a2c3e88238a07f097c5ea85f10a360d648268319072e1ffc3e4907f0d6a1b5c3649095151640fc09b8aff06d606140d78167213a0ac283fc5f10e8140fe28d8573151615145d8851917aa1cfc36b890311fe1ba437d8837178206f4278903f0c11417e0de8608a09b0de41bb8a8b0ae62bfa80acb3706b20bf41908aff04be0ddc82687fb0ffe1ff4449879b0f4e40541ac85450a922ec45bd908f0be241fc096810120bd41fe278905fa0be2f0280acb3706b20c8457f8377209a1ffc3e4879b0ff6224c3fc87d704be0bf483f8b3704be15245bd908f06d640545458185035e059c84e8137057142761a6813b03ed41fe1908aff0be21ad436b86c905520a948519095151606142a48b7b0c2a28dc09d81f7036a41fa166cbd7166e0b3484bc76117a9422e0828557028941ee1b480ed012e04f283cc0ed20f116ce1e085b2a0f30efc263501584d21dec03c809701a2422c5bd46058b1620dc0c582f2872307cc0fb81b904e90b365eb8b371f7a0b3480a83910c0941463d3812c906f1bd437c858a87270c2473843918c16) (ReplayFast.packedGroup 6 0x425c850815a82c7058c0b08232839b3b2c71c81cd1a2d36ce6d982c69fc708dc7f18232a2430ac411c817ca1d301e4040813d0a922dea873c04d1fed18ee2d5863aa1ab09f436b86c90c09414e3a49052a19f12642a083bf0981428e57e805b0461425e0ad908d86c23dda59ac37f217d2cc63a390d4946b09541318a3495fb08dc11885d52095221e1b68dd48eeb2bf45988b34832b273c5eb415b8eea05640ad802106da1d140ca908d04fa0e2c1a9854b06da377c731888722ad42360ca877502b64534196477582b60db43a2819500420e642a58ddf1cc60aac14c919f0279167635b877483ab15241b581d4853f41c4837813c82b745ec010819502b20a7c1d0831f06d628dc545815b15fe06142ce907120de04f46888549211942460408d1aa00312842944d3d81c204a2095c7b10f4e04aa682c38b22c12a2636c900085871b642a282c294ef08e468282b0859b39746eb4239856216bc15a4195804206541b582cd1bbe398c30586d3166e2a2c51b8bd506f20c6c81b87fb0f9a08e40408b7b22824512166c021032a22641448a8b17ae2cdc1668b5106f20d6418c83970ffe1e6c8ad49cfa12e2cda4d5c6b521212266873919914ad21de0db918a8f97117c851419582a2279c0108a8b0f9646240ca8e630da60dac8c7809f07062f5457f839b10ed1f2e1b581511516461c0ca8e630d9a1b4c2a58ddf0e9e1d1401091410c3228dc12181b711321f2c4e789e3137e13fc040831d219e03243ca87990fae1e9c106812d030606140788dc513551f2e0a88a37230e169c3e58d0b110e070c09e801520e11f2e04f8243202a1ecc3d8879b0fb61fbc3e5913e9133279c1c19187202a1ecc3cd839b013e090c8d087cb81020322177c55709e20bba161c0ed1e81084629b860f02dd06560a889e700420dac0ca829f04e20e8c1c18a8b013e448457f419582a2279c1b581510586464c0ca919b02620084826827904fa2a2c0db9187202a2a243d7874306be1dca0cac15113ce2a2c04f836b02a2461c8c981b70586008414f87cb032a1ebc3d987b10f361f6c3f782110c82226413e82b321fe16948b148998f9a027c0db813106d60084544874306be225c3b9913f04f20acc15a85c5026644cc0564195813e050480a80f104fa371417a85d900a206523e5ca8b013e0dac0a89187232606dc1618021053e0d1c1c182b321fe40542d287b30fb60844320839b0d31186e040861503a114463d887a7024d0b0e0a889e706d6054435a8a8b0586182c8c987cb00f242e4040809f036e090c8c385a7113209f41c185110f661f6c106818305e6371435386e10df61be45bd85490c3604f47ee90069133027c0db8243230e405454487af0f660d7c44987db02de083429a8a768f97027c0db8243230e2f5c1af81d30f961f4479e8899028e14240b7433189120cc25e7d0e906a50b0e0a889e70586464c0408a8b036e466c1b58151230e01e485c809f1a7a2f3c13e83830a221ecc3cd87db041a08440c1864105e61a9c370913323092f3e04f9187202a1ecc3d887db0fde2f3c57f4d3d813e0dac0a891871a7a09f41c185110f661e6c3ed820d0422060c32082f30e5e458e89986969a7b027c80a87b30f621e6c3ed87ef0422190489f8d3d0be2122434b513f979e2b8a80ad01515fd34f68998d3c979f03ec0c2830b179d0b0e161823d151605444f3809f233a1442544c9e5151244fc8b142c395160dac0a883a307062f5c0108a3706be279c0109187146e06dc121809f05861e5406451a195c626fc04f9120a33f221c1a9519d9a7203228cdc021053d46661268243141d465e2af814ea32b0c2c0935193804228da8c8d145166d181e3038352a31f09c41d1518d8abe04440a7518b8c861f72161c2c315fd4626128824314690afe3d787b30ee61f6c15f4e9b83563a6a8c3c38113cd46162d385a10d2d460e39f86e0a0b3149428d84c2980310a4600429f849209544fb40218042398c010829f0da641648a2d14517a90a7e14f8b36a2ff117c05180cca2ef176439c51758dd645a624b84dd8aae13728b3c37f204545960c6823a831f3a0400f818f021a3712883c04d00a208c287bc319063a2cca842c25f0492295a814c74506d2377c2a58e6305560a64842813c853f0a7c8148369004243dc88381df0a96398c8abc2ab0279441e010874506d20d4c14c8e62a1ef377c010505995e20082814c399053d40461e88cff006e07ba14fc369053e3a761c2826707451eee1b4817122c90a7e3dd826d00421d141b48ffd0736152c7318ddf0c4207a43a8829f0279193e2ea864e8f770da41d183830042377c3168aff15161eec0c2830b21823a4a0c8c01503212a162e58e9d0e051eee12482631509008601087bb070a42827a3d0510f611eee8b38b3700420e0c86087ba9bdf127c37986c922011eee0108383070e2bfc3dd8def13ce2a2c0c2809f049235aa6f7c021070e02f23ddc39b00410bbe24b84dc804300848ae42af8142441a010c02103720da413382af0f7605446f785d5031a3f147fb81ef05de3d1a6f7c31f22d50abe01082670bf62f5c3dd8325055e3efa6e2c27d05e11eee010826720210abe48188ff21ed00868b3902900422cdc0adc31f218100868b38b3720520abc18f802102b62bfc545859d8492061402690cf1ad5056e18f8aff1516))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfc07d802d1a2f3d146ec429180d200b47a280610dda0fac6ed803f009a014c71280f31aae393c3bc80a1102638aa088cbd104c604440a88b3706de477c3a28ffd1cc62dec35a847505222ec479b9144852314cc0108acf166e0c3c1aa80e3232a2a2c0dc838d06a609e414887e50fce1e6c41d87ab019e3984093809b1a2e2f028cac021159e2cdc1aa9195072e1ffc3cd90a91731477e0a88fbc82232f441318021159e28dc0b48151166e09dc1878fbd06e6398c3e98e3923220c9c79b87351762390c720867909e201a40238bc1080a0444815467582d2098c1898674a08315141b780912081371609e8cd703dd2af635c8abc8fa7356c6f687528f9f41c43c2c02d002e03ba288c511028919d633a81d10f9e1f4c3e38785036619e473946758cde19d40d98dc51ce51a0632086808c630d9c1918631014e062c17b51dd86ce476e1c191a4a3b30d9c79b51d786aa0a428eac03903dd474e1aa835713fd47460f48272a3971bcc8e551cf8d6a1cda8e6c6f30dee36fa8e5c6f71e5907f60fe82c68d5b175c35651c988de03428e3c0e31cc147163d887ef22bd470e1bf8afea38306dc1ad8772a07f18bc81f515f84f60c0c8af51bf86ba05ba8dec585206146ee89381d28893003422451b9812204f28dbc6fb0e75248e1b88922a36b0dc41a947bd85fe1ef28d9c5ad0dc946c60f785ff175f16ac31c40bb803a005c05d42cb86060b2a35ec6bd175d1ac635884a1050d46be316818f0ea546b614282f2a35709ec14750938e7e424c3a04ffd86e23ff28d4c8272341469e7d7873ea34b0c8c1d14f378a863cda8d1c79501a14686209845f08ad467e1bb8afea3273cf48c944a58a8e1292318c6f9014d129631886cf0949029e2a387590eaa187c31880a6a33717342c551998da212928c6c38b231946561bc8b36a3271fe481b518f86fe1fac79e82c70282060c8c5c09b046146260508f30a2ef0ddc81b510f8f561f9a87bc1ef214316ac109509785c608c2845c1b91ea23dde0f88ee1806a4112744c2850d8e126a058c215016137163e38798842700bc0bf420f84260cd41074b958912443a58fc5810a463f2a3decb1f0f792dde3f0828e963f3b841cb4a358daa1d024f0c37f211515c601e85708fc709ac7bb46dd8fc61ec2366c00f002e018210dc6d50b15063e0fa81f102c300d4452415b95fe2f543758bc081d30d5c0e7402182c2398c369821b232205843a28e630dba1d3c0ad821b02b20e3436686d3146a342c0da80212142377c305836d0a96450407482ab027a01e44f08a3717322dec1ab845f03a6449c73940e982b605843a28e630dba1d3c10d8159071a1b343698a351a1606fc1b6827d20a600847a9854b14ee04f407480e51206063a51ac21b02c2398c3699191120600840ad81610436056473186d3065a0db48a090f70dba1b343a2838d1ea6377c2a58e8520ae28d409e8e890d2628dc5cc8b7b0102117c6904a3582c20db40109141023927860b0836d2282086c0108ddf0c161d3c5078b1f162202042998b1908be45dc6eb421b972a086c18f815102c20db40108a3513c1086e5bb827d02c200840ad854b070a0db43a28a77027a03a484b821b1e8a371253bc13314ed2dde0ad838502c20db41d1823d172a05444f0caff16ee27828c2c015001602625bbcb7713cd44ce1b686df0a861d6a5cac15b070a05841b6826b074605841b691410042152c73182ab023a04f24e7c31906162b620b0cbd702c246145ca89cf11fe240c1b5815b04fa0c8408683890042414c86a90ff02ee0ad40728133226546160b081589f7f3cf4078814282c3056c0b0826b172a00847df827d07120d84829831f230a43fc15985a50e8146161c488ff120643528bdc1bf011a41ca8bbc8250f3e39ca8b0c377072d457604c813c972b2e548ae443780f210da5cac151172938063cd8e72972b058457f89e7047a0d840ad826b13c22dde8b08b9893c327845ca837f01f62cd42ac80a10f62459c8ad87a708be01e48ca8e0116ed0e767df8bd682c305841ce831f064206521cec39d22b9458e3a681d2a2c31564050846b22cd2bd657a90e9820203ec4ec4e018a9210de070813c873b2f5c0b0839d064a054421b9163004228dc5ea8aff13ce03ec8b0807921d242e40748bb10d723d14700516382c20e740a88437004228dc15590e922c32bfc4f3837f01f6456c0508b98a2b703248abcd3902813dce3d387b09d2312642c0c3bf1ee510de12a919282c3425c21b815b00420564748816104fa04341c4836b056a03a407281332266160487f5133803e440c0df917c9d230584481827d06d60e2482990d5032905861c481611d22052c6e2410d821a370a850c25f04aa283a21bc437212e3ef268bc0f1232d10de8509097086e345c0ca815b0502455c0ad828102ca44fc82b417781d205dc15b4d17886e425c850834d1a2e06540ad823322b6436a21bd097032a056c85082810dae44cc850834d212e056468b890302b6008421b858321b5456e2f29176a143425c8508194a2af160489950a1804242841b590ff227f17ac3a050a182b61b5c36490a1226723fc4819056a143425c0ac815b06d6345c829802121413a260b180e91d114286481843782c61b2436b836b0b16179434c869f0c7e10e421b81d5027a3a2607291031d1208d40c6801e9a2f) (ReplayFast.packedGroup 6 0x316c2c985e30cde19ec632863b18ad48ce38a85c320c6068c91085e30cde48c663a863b198548862c9858f244148be831890990220be40178f4518851cf6915873d0af624244824b7180722dc286fd0df10b9242637489090cc62f6c39b8fb70e7d24263868711245a331a482d22b1981219e38a870f199d1cf62e186e924560e9c8318cc11936164c48485ab0b5e330c663865b0bfa1a9438885e310da21ac433881102ba241417c8c610e7a12ec62149098e921d1c0af858b245e330c31d8c750cce2422917c65b121148b63a3874519ae41643704bf388522fca915c40d00d148a6293851b088207b421f4881a44a2202913c351068a05e40bf85ab03e94896293851b1f723fc4222471b8e1a1c6c3888c810e56328a911ccdb0e22336230bc5fd0cb6185a910cc9f0c7631ba90fc7c3030d466e0af85a52335462e3a48747075e462a90ec67d0cca31ea90dc03919cd48661f88d068e571d1c3a2872aa42f32c43888cb28e570aa439552159f5239e28cdc7490e8e0ebc8cd4709806a0784384463b8d2618ea909c429077518ee3a4874503c618ea908c7290e2a324a907c7190e5a324a906cc5f0096329a905c71b0e323222904c7490e8e057c1d685b10b15481e2dd85bd18b948162c9859119451dde0288776a4070c943f1520189a6170c37851ff8e5e403a84bc34d212d21de05288769bab0db429e8dd4a3fb03ec7e483030255058615481609fe307842e248738b8e3fc242ac429004e21cc42a51fb84ee39028fccadf0df62d3a8fbc169062638e28fac5230a3213028f9c381013e154c81151f18a7242dc26051ef8bde01a28f6c541098147ae29d903d0ad9413e296854f209e3982843c53f02793c8679086390e92421a8f4c3672281479e2f4840ea0f31b6483c4025808a0092093c371024d434e1bf90d29ee30dac7b84d6782c6359a8f2c36b222a44dc15c51e38352066c75b51e186fe294a8efc6fb09c1471619f82f4a383175c38551b78aa6153c4ef51a58b5a0f428d1c5531235466602d85dca32b0dec810518f80b6401a892c09f2249462e2ed858a9ea710f47a94f3f9e7e3faa8c3c25304be24926a9c0811aa5457600e800f0131431e1a6827d21b542e61b590b8961f14bc2968b0e930b261412f90c6a2b716ac31f514592b611b44a9513b8b421694159513589f62c9a87dc38114a53d3e2bf8f4ea1e30dac89b82b50566057c88a50d18b56245a79ac57b1e69431e4878253130940561b490d0a00b44d477c4f538b52431a7a6c0530eed0a863d68144852b0a8414a49f58296037a48ec91d13e92c4e298852f16253d1e1b58abd9ea643ec1a949f5957a27d412a8926923b097c48e4ded8b0a15ec3704dd1830a3a824c2c98504aa244a6dbc5310a5e14b45b5491d848e094c48e4b2b89ea140c5954d538c2a0d7c6a94abd849208fc48f421b8d8e086a481c543233123fe1c090208bef17dc0a748fd8f9a073a44fc5c51bda4064056487d8a861b2c3aa47c784f647023e2c3c509811ef60b48aa88f3303f47a3477186fe4712395c5af0dc51af639586bd15991cae35d8abc8e4f1cac6c487271b0d1cae39590048d0313546bc4631803a003c8ae45f781ba0d4a160c2c11a91037617380dc8bc30ddc3de43bd809a3d321cec8a502fe16ac3a940b9801a002c05c429182fe005c2bf8286842335b46ab819f1b11083e7d4828683670a1c1a941278c661b3c3a941119c821c9c72140f98142355a06ec0dd01e71abc143407f8b4e1b9a004c021159e2f44131811113ce002459b835506f60c3c89d839680f70dbc878400982222f4403d807f1ffa2dec23a8ddf0c16398c2a587450e960d944f3826311fe240c0108acf062600240dc8267070a0d4c6e2827900f2024406887950f3e21f403e8aff234a0a0c5ea8d670bc21a0203ec0fb231d00260108acf062611d41b2838f13ce098c47e89011516461c04f9023019e143c28487950f2e1e6479e881f0f4e1f1c0a0842b085e03e4079802700f201f4004813d100e227c070812f0ee20c4c2f084ff0a0a06cc0b683bc80ff0084567831317ae01ec1b2811113ce2f44131839d041e059c03f8a8b0372099c1c291db15fe09ec07d918f0f2a1f140d981af0cf2060c8c580ce80ff0084567831306ca279c8c3809f00fe084403c91db0646078c09390f1027a2dec2a2860f1ba22ec2093cacf0626038466b8039024e05fc07e85a51b6e2f02107c021159e0c4c1b289e704c6083c0dc8267070a476c0f78aff00f2025c13d80fb16f6463c23a91a2841f279c545918704220c8c107421180422b3c1898aff202a09ec07d81851b65083e545809f00422b3c5eb835d06ca098c1078b7b08ea033c81187970aae224c5e082110d6a46da107cacf062643c4070812701e203f45e084cb126a40aa093c1271ee6050203fc09f00422b3c18982630192456c3ca879901e203f407d87d70f8e2f0457f83230996060c0d88663041d01ee08889e717a201ec51b8021159e0c4c6ef860b1cc61ad42a5816906b60d9413188ff120619d403c8081027a2dec07082930fca1f9c3e487d10f5606cc0e78127025e1c9c0db80f101f62f54545863115fd01ee0108acf146e2f4433a8021159e0c4c5e88a3717ae1d745ea816906ca04444f3826311fa240403c808100fe01ec5bd8549027a350414883230bee)) (q (ReplayFast.packedGroup 6 0x12042258005175200a42128bf70c8a203c43c40298e921d145d74005808248a4240859b08961d243a3851b0e8a14940af86590dc207b42d5863f1802071400280291b7e234c2128be9035a2fac5b88fb709920b145fd84af11c500a6240844b03da01049148c010e921d142d5863f038a00148318587005210945f481ad03462fac5f38b711f6e00bc2ec82c517f605fc5fe83bb85124462014c481089607b4020922918021d243a285ab0c7e0714002859320c62d1401483bb1eca16fa002cbf518ee031c0024029980216ac0f68029004e2f8c3818be916e206b45f545bf889616fc831881317d91b86020922909021a5c2cdc44b0e921d1c0af85a5102a169422590630e921d1c3a285cf106218e45d48c651c56204c43c8f6507ce2fdc013842507722d141dd85e9094e166c3708cd490f30d441a5823310f12ea6211865f16c521e66328c790cda080c5384831a0c621e2240c0412452418c3a487470e8a057c64b8481193a16944188c9f0c721a0c650844b11d6162c43cc5e7169520c62408c9d0082325c3a488310cb2197c7b68ca09063010464b8ba91942112c5d48ca10b7e418c418887910322fb61ec803f01ed2ea62408c9d0b4a1d1c3a485c91fba03da418c481193a16940208c972452418c3a4874702be1c6c2138bed07ce31bc41885b50b92173c6508c5b0bfa4172418c7490e8e2056475858a8e372d8c5a288d30bce162a240c041192e48a483185bb175219446058905102a2064418886f0e3631bc6008c9f0ce242c42408bed07ce16bc651872517e63202240c42701861202600c7490e8a16ac0f1863e97e7418c7e68fb7193e328c38f90b08e37418c0d681a30cfa320462d8fb700a2416c9028ca50e36178a5d4c041192e11343288c0a920b01142268fc6910b1d1c3a286e10e6a32d40928c868e071d243a3874502be07b42d58bf50b16179c31c464583c204721cfc02724250b162118425186207b45f141f98b5e335c069c2a920b21b9a020c0d32456418c01780410b5e335c9168fb702fa1c340fc839f0b260b1461281a5035a3084611863b216607846188c3317c63fac0138c00873f48ac069802f00823edc0fc8c81034a1bb462d42c5a0c648ac069802f0082335c2d7922d1f6e07e42dd870d20b2164c40284ab100e3d94408886d0152178c162839f0c8a31640d1866f110a31b21cfc3d30a4214942708c9309a62eaa162c12501a507e66458f4502463112020c0d32456146c29284c1008207e4162839f18890b160918c8a83f32424617839f02423112020c0d30a4a146c260802f20c616ec90281f9194601040548f4518950106831881310323d944378041186a242464881a5035a1cb46348c7d0c7642cc66a8feb19b107e690285bb01a6149428d84c107a6418c290872311160b140fc80f109aa02a4271881910de178c38189050cf631bc2548baa920b418c90285bb01a602a440c886f0bc6149428d84c10c762424337812118611c0e06990630b7602a440c886f0a4a0f4c29080f109c61c8c3a3834b069e0bc438585d10e0606940d18c8f18da3fac442c63b19191c0e0918c5883f30b1444580d30e464814292851b098200bc0fc8f45186e069461d41f98b7600bc06990630e921c0c1cf8c37034607e44848c1d100a3d9443685e31fd619647af8c488e073d1461e42c59116034c292851b09820b1438184a9095a30f4613921b245d1c0e44582c50a420f4c069852509c21c8c28d84c1005e48ac44284d30e0522167a28c4c8e2b134c63542c58a420f4c069852509c21c8c2dd851b098248ac83184d50152205c42782c509521c0a162cca518b61a9416292008e071cdc5d446459aba1fdc61d81ad03f230e432d90b3189107e661c863b188d034e831871501a619144828c8919921c940d281ad18c231d42ec863b216607e46618cc51e7e3042329c68d0c9d19169158cc101a619142c99221035a3202322c0d30c8a21b47b290631936322466385af19ae30b401483bb0ca606b463a46538a4e148428d85250c762fca322c5bb01a6418c6448cc70b5e48b438685e30cb2198c6738cc48b3b32742cd870318c6012c2e3815d074e146c3a2852501c212bc68384c9100e194c408888510e638ac2e884cd199a1c1415e81870c8a2eec2ce8bbc8e071d1c2ec82df0e053fee90285bb103221bc62148858e8e1c0438184cd05be21cc63140d38e2a48ac1e990630e8e148428d85251982326c66485bb24661304663920b2462034c6168b710af61c047fd870281a70f4c3a385250a422214630804b1a0e12bc4038653102238ac43984cd01a61c1466282bd030e190c5db5231a466331c292851b0982326c660859320c61c344848c2d1a0e3d9443685e30cde19ec91852338e621caa905c659193633042c990630a3614947db84c1198e24246168d071eca21b4621c71f0bc5242601782a70d9a03ba38ac7150cb248ac6608c4312112fce66183e717e5242638a86590b8648ac8318c9b1982482c2c985e3121221aa917cc5b034a3202673c1ad034a31d43278c60988700bc64d85930b86418c28d85251f6e130466387110bc621b44358f651022486417c8c2d19ce310a38ad22b0e2a330239ec74d199d1c5639e87151989120e60a8c9f008a164c241464f8e92087c32747158e2a170c83187490c9a1754917886b2466) (ReplayFast.packedGroup 6 0x1ae914806b17e2022465c8087044a32f2043cc9708521d3404340b7835a069463990b318bd02263a4874522b5021e35a8c970a361d142928cb5098212a45b5406b800a329c8cd8cb7192e418c0f68035203232e40be82890b5e32f4020806b054e30ac337805680d70014653919b196e48a416240578b26341c3be8f650aea191a020c723196900168318041245212040028057196e16ec2c98087197a022465c806b02c22fc401a901902fa0b141538c2b2432201c7b2881110da02dc63981a30ce6317c2f187f71fcd02de2dd90630e12303c05b8cbb1eb6196462142c5990e06b43228c7282c301049148481000a015c65b8087197a02240358cb90b2616ec1d390630e920e7c7b2886d02c235041538c87034a06b43928c5f18e63fac2df8cba82c3164c1cf8f6510da3e5c2148cbd0a361d142928c2b099212bc50c88d516d618342bc86110d6e178a044d06303da16ac6008c73035a068c6438c5f005e1fdc5b89227197e0eec615406b838a1204020800500ae32dc2c99063197201ac65d85fd0cb602245f88429107e0e7a044c0050082015c65b803503c231cc0d186ed18bd01ae0028041197248a42408057196e021c65e85930b76418c0358bf103c231cc0d681a30ce6321c62f87f70baa32fc25d87111882178c81682f880d700140208cb9038a120402b8cb70b26418c0138429073e202c3c68651181e01ac04440878b26418c3a485af02c231cc60083e719722fc4214839f101621c411281c50c2e32ec2df8c5f034a021a112c5af122d05860d680879f6e321a02bc0050082169402b8cd71856416444240578082001483192290b4a021c1128cbb180231cc0f68bf10fe2303c3a487450c720f4c3a385210a4a057c65e81610b9e015c825858b002605fc16290dd18a60c8465f8c4109d61c3c47b42c598e60d141a58c8707460e5439082c5117d05860028041197a48a42d28087044a32ec6008c7309020d441a5851b0a4a317c11982030342321c5f28c2b099212bc53e40878b4a0014240804107a6418c3a483510e8e0d2c28d852502be32e40438cbb02c2162c2e585cf197e317c906848317e2438c0f08c730466080c0d08c870ca23edc5f28c0f197a30ac264845314d9120e2cc839f100e20448248cb482c300140208cb909021694914816107ce2fc421488de82c300140208cb9010e32ec639866100260fcc1a8834503ea0d2c0b0869d190e0e8c4624087800a010465c85a50e920d443a383450696057c2e4858b00260fcc043868b18e607d40b08c8707460e5446542c58be2231a0b0c0050902010428d87450a4a2f940b08c2b099232f4257874d11e5021e3a48f6c800b010491487490e8e057c00280870b4a17247ee858b00260fcc112864d06a20d14345906f03e908963a487450d0618e2043c481010e108c2128225199607b45fa42258b3600142408087084a1d243a38651044a07b42d586e117c23fb422688ea844b00142cd8481010e109432885bb0846089432c906318f20b140d681a3089a323463284830fee3edc001871119a9166e0028481010e108c21282250cb2010491490631802332c5fb83e70e1216bc60a8cd51ff62412112c041245200a45fb86651eb60f9a043c005090201049148745010e00a42cd8ccb044a167463b80070cee318c5be81a119163edc39e42258052332c3278225017d193e3278c630b32418c6098f5b1cbe0f9c4098bf51eca0e7a2cdc02f10be010404392290cf200143818f5b16c60f9c226859b17c11c0e04380050ccb19442cec74906a20d2c32680bf0baa08c2043c0412452021c33281ed0b3a19445f042c58b76418c60a82c5180e17540d68c090fee3edc25d8c1b18322ffc38890f505f11b865f481a317cd1996043804124521a842ce86510c8a2f822cec44d16cd021e32c800509020104831874907da021c35085bf0b36332c6098c630b320e7c112804b100e204432b85d119a24124660459b8e9200142df848107da418c7c7859b100e20442ce45bf843e175432b459d8e1a418c3a385bf10e613342ce8d6324211676386872b0ca21c7c60c4087890219641f68005008248a483185ab1802021c2cd8c770b3a304c0038c628b3b120402092290a3614940d08c8b1f6e2dc466784c9185e12bc5b6459b8b76164c7b04087808248a460085ab000a021c2df859d0b3516fe3868c630e3e1ca4634872b18b116763869063034606846458fb716e2333c4338c2f0b3a33422cdcc7718ae069438f8c6d1f6e31f21f6c045089a030c1f642c59826301c0d18c02810f1d1c46f8f42800b1204020922920c61d243a2815f000a021c32c82c519a607b42d5863f18022fe463d84250b3633342dd85931f1e06b40d18f65191e319c4368fb70fee488c2f1459b8e8e237c6df85878bce2d1a162c481084616643058087000a010491490630a4e148428d8525058a333434d86511f3624144098f65073e19145fc42c58cb2418c3a4874702be1694162871a810f00140208481245200a466984230b0e33340438c7b0cee2dfa043c5a50052334c211859920c60f9c5fc8027073e202c3c685a507ce2fe429385210a36149468781c50ca23e6c061806b010d161e2408005008248a40148cd3084619c45b182c5889a194460b400580821204914844b0b3600145d48029199619945b180412452))) (q (q (ReplayFast.packedGroup 6 0x34c659871909ae30fc7d6864106a20d2c11b8c0d2182081416e8fa314e5034e26684d509a631345fe87f11f5a306a044ccad09a6000a02bc4cd0896113c6598c0d09ae3eb461f403d8a4200142d884e90a4a482402b85d909c2171460f80410bbe116467f92250e920eb43a38fed2236487401e808903f22e9c0698c7b198a06b46478fb716e233642568c3281a7022422580d283f305742258ca91966135c7a28c3e82bb32bc66d84d31989022602080050b62116467f922500ae1d241d687471fda48742e28c1f0bbe446c5cf406b98e231fc2698c7480af11640028cff244a16c460f84e90082177c2e28057243a446c0358c7118ae31ec63a81a5089631b45c38fb716e231f42568c2280d700142e28c1f0082177c22c8cff244a015c88d921d0b6213a40d1816118ba31846338fb716e2112c634815d1841015e22c800519fe4894020805718ea068c6304057800a16c490485d108b233fc912804100ae01ac0448b71034305840ba40578a4200142d884e90a4a48242e884e108b233fc91280410bbe001c2da85710512171483187470e8a068402b406b800a16c422c8cff244a01042ef87470e8a12b403581a19f6e460a0bacc6d034a315a0b0c1a3035a3162044cc2303463082035cc7d034631a202bc06b19aa31f4317805680d71644391806b0cfa015c2f1862f10d632b463280031022012c824406b98e2315c63f804b00cb1a948248ff90d81015e33e8ba703461c5462e4041800e001490485b10b8a0eb4290851b0a4a015c034840b199632ac66081ed1f722fd463b80c700823edc5b88ccf098a30bc67f84ad0c5e019403585d119a21384269896880d7318c63b8351069608cc666866d040629e2032ccc119561d243a385210a4a3fb42ec8ccd19a2138422584d31709010600280690816001c6658fb918ee330402b8cab08b248242b885b10b8a0eb43a487470a42149464581a118c63fb42ec8ccd19a21384336844b0e3a134c5c68b8f00ce3e8c67f4007800e182c02080b708b219440444007800a17143058351068a01040fa80b708b214841a580070d360194328823700d629c44b08249180e027c88f89c880cb015c6578041016e1164305869b000e00142d8851b0a4a01942018cab18e232a406981ad19063edc5b88cb1185213140aec4ad170d034e0028065080600f4227815c80cb3d3403240b7800a021e205806880d711342258c16808300142b88ff108b2489485c8cfe80532dc426240078ce2197c666400580821164914800520c61d243a3815f000e16948cd8c9500d600a46568423010e32bc38d865101a5021e3a487470b92237c2c54029800a466c64a85a50082116491490630e921d1c0af81ed00522fbc21288df0b0e162a035c005000e466c0358c710082116491486590cee00a4656406b800e00148cd8d0f038a32542d2804108b248a4831874902be30041f38cad17de1664211839f101621c403586590cbe021a035c7490e8e419c65785c90d16236c2c54007800a015c655802f00d62fbc0308005000e32b40288c5d240e0582035c06b016d05860208005192a418c7c78f65034a21b464190b102ea1c7c65840b7800a32ac638888b016d034e2278c0c81131a842ce4007800a32542c9804108b248a483181ed180200a40448bef18e219640e28027084a3e3c4058f650f1a21b47998c0d016e001c65785b70bc606b464181750fee485a035c04108b248a4322405f98ea06b46444057805e42aa020c0050082015c035805f195501ae2d2919b081a1a240328cae80af01ac02080570cde0014069805f195e320c0d681a502c1034e02f817500ae163c00290631962034c7b2886d19521c8c2f185b9240e1fdc659416198e2194c62e406b808201ac0b041758e8e1d140fc416180ae163c002906300be32546388ca902c2320c3968feb10da3d9443f839f100a2fbc61481e119ae406465882890952165a0b0c057000a418c7db80d319623d94391886d1fd50196017864120c60d44290834b0eee426c0328c5d181a08ec027820b14c224a40a780a1132101ae020805f00d5034e0028c9520c6146c2928fb71962341c61484c1121101ae002805720c6163c64a885517de068c4078c5c80af0014831805f192a32b42d5863b18e201ac655802f02fe0a240698caf0cce06b40d18c8318ba1fdc7db82a7196632c4614871100ad057642f8c0c81a743440e281ed17de009c0358cab0c7631c48318685005210747ed880b0f1a3ccc6068007016f068c62e406b8c7616ac347806a810f3db4657406b98e2418c1a8834b005e1034823868918ba32bc119820314c5017e2028f4c808300140af9229194e466c65b8041197216ac600918b18e6068c62f404180d6325c0028ca7233632dc2c99063010e32f4020805f190e02dc65d8feb10da3d941cf8bf103c206b463940b780be321c0028ca7233602dc65b405f800a329c8cd8cb7010e32f40208c970b26418c0698c5f2106017c42182bd05be310465f86a50b72057465d888d18e619cc2f1886b11061bc426b8cb482bb196c37740d3800a329c0438cbd00d6325c06981752155034e8cd8cb70b7a05742c983a5075e418c3a485270e8e148428d815f0d5a2dc42c58cbf1856174c3528d071e7632ea043c005194e466c65b87470e8a057c2d78cd72316034c62f81a5190d) (ReplayFast.packedGroup 6 0x225a38ec3210e390a5600182948e430dfc8af435186a21c82359c2850d65245e1b988090c6e025c03d8cd7072124260dc903e8f3b090c3ce49058e8a46d247bc2ff04f6475a168c37105a120b62a9882c91e707a46ef48eb87120bea3cec47d013e1e72471d05110b5237e719856c91b7195c34b48d58aa63f22469c241072d13be08284ee9197156c2b648c789f20eea462c36b210d16c623485b0858b152c16248bf8d6a398a44ac1691b81068e71681a31d05071e72b8ecb038e348a446c48d21b100662c081331f950046008801900c1222e29c856c910b121c2b64883a32642fa168c26905a122062a9855917310b2e13d82ca87eb0e240dc823706de0d4c141828507ea022c048801e90ff11746b4487d88f611a45104879846e1c4c1184163846e058c39244ef89de45d2438c7430a6a1fca332c4a1021213922c9c01d002e202a23ec55322490fd60dc82311ea219940f7412b82560512177cfa91a0507ae07e82ee83bb07740f5835287e3172c357858a80db16ec2c983f10bc500ce1fa847d1fd23f1a009c06d0066004a433c583064209f42c2857b0c0921561b88923024e3d9c310858a8d1317447b385ff0d1120fe2ff85d30b1520de2f8873690670f0c0498440906315444e64815892e153c26d475b8142104c22f8ff489bf156c26f42a18aa60a842b44037806e3d4c1e885ad0eb5203e30080710835004e0098d0c9017004c8784807802647923f8c01320291f7600991368f1b004c55e477d80263d1a3bbc01310f91d3600991148437004c10d473d8026472a395c0132399029e00980a68e53004c86a47258026440a383c0130e0d1c8600991088e3b004c8a8471b8026359a38ac01320751c4e0098f428e23004c6df460580261812387c01320ad1c2600988368e07004c74746f180263c2a377c0131d091b860098e8a8d97004c79646c180263a0235bc0131ee906ee00981ba8d5b004c7f6469b80261b2a344c0131f75162e009858a803f004c00f44bd8d2212f233bc6771b3a113478d46778896113c6c8467386423e82337c5cf22d519b62bd8700886704f426184c5006e16b421983cc83a305a40e846679ea646cc3ad4665802616ac7a14661801e406a32fcb150eda2e0232dc6a7235910a632d84291a62108c6934429884e10a4786465b9e4a34d42128f0e8ca713ec51546518c16193e040852f1bad191e79e91948053164c014464584c6033a306c3830c1918ee18f8fa08c2f0e1413385fa8c2339d42b4460d863e25722fec2552045177e44a85df034e06a40cd8ea48bbf177c0ce8e9a8b370d442cd45f9800607ba2efce93033e3b222edcf2b2329175668e819f1a210aa61b082a88b7f09540b48cfa8b6315442b4459d8aa615a22cdc00303e1166690f881a8b2f000c1a8834504ce07c2035c26700d512be1b084ae8b1f09f489045878ad2208442e457989ea13248ca4575903e3a1a28dc3711ecd13a607191fc89931eb42b444af864a0e8a0cbc003032d12b63158dde89070dc4316875289030dc46b243c786f20e5a1ddd19501fa04aa1d7c311206d0eb6223869308810e7e05287dc85f3150c16bc62d1c690b4631683c6858b0dcc09e42a9863e20ca153c547110d08962a184c2840b09f418f838305e1080e2f886a083f3026c0a141ad8f36032a0d0c1a108a6112c6b841a19d7211346b9417584ce3d8a0b0c55b09c1057e373874082bb06a40cd8ebc816f010476840898ab6138a035c3851fc9019e26c8cf280cb1514260405f8ad614a202bc2690ef5006e1b092028027006c00980608087208421540419dba13646fe403d881a1a542fc40299f1e0fec021400785ae0b42002c57b0b0618f2001c005000600a40208c87000e129c67f922518e602dc0d68cb6800f00a40018041190e32d400292090a420d2c1a78525000e32dc8cd85cb0b9e13841798123024a31047ce8c2a800f00a40018041190e32d40038cd7024a30aa003c02900060104643803d196a001490485710512418c65e859100ae32ec02f8feb035a001c65c405f800600a400292090ae20a2401e8cbd0b220104643886d10fe1b043528cbf0bb2069462f4041807a000c0148cb5000a15c414492090b621714831851b0a4a0aa45b88cbd098a30ac67f84ad244a31cc0208cb70b22015c65d866700ce2eda02bc5d30baa1744653920d00ca32fa020c003005232d40028571055232f42d88b71185612b428d8525098a307c01e92090bd22eea01ec003005232d400292090ae2010464382a9197a1c8c389803c80831c74396803d997e172c65b40299cce0012003cfb918e5000e0208007000a482401480030bb201aa001c057007a00142b880410bbe00a47d1800708b2482429085250112017c4408fb9080632b40018cd31986138438c8fd680bf177c22c85210a4a017c90e920f0342176c270869f178502260148041000e001490485d500d705840358fb902e901ae63281a51919015e0148041000e0014904820300ae174c0358fb90111015e02b80290082001c00285b102be334c7dc815c80af080c26681f900ad05760ae8c7b23160582035c5d30baa05840354203800a0104014800719863ee402f4029807a00142d8851b0a4a3edc01441f9800a034e20183e480af1904266803d0082177c0038005241215c483185dd00ae02240f68fb900d6)) (q (ReplayFast.packedGroup 6 0xd94236890a875715147a043a9807619546da8814874b10d46ef41459ea62052021c1471202010c4858043028a1db43b484db0a8a243446489071bbe398c0a891e905ae182c45b88dd117204c42a988af0a5e0e941d583a908e60204216884b076e326226dc7690eda010c0a283a507560ea448688c911ea241c6ef8e630a5a47a430586b511ba12c441c88210f0210aa237c54b09321b7c07684c4828b183c3af890a80870514021890d115e051c480846f0ece2322237c36509b6051c48085310e860eac1d481310aa6144c3db876308fa11b67e48907117622f419187e2874f128408480e52175010e0218373028e0e941d58ddf1cc63cdc35a890111ba23d4296862b0962241c41a8859074e2324457847b02a2167445b43a7828e1dbc480404386e611b46ef8e631e6e182c35a841d074e051c1d283ab0752240447a8907096211c4021883888db10740a383a507560ea46ef8e691cc61bc43058037074e1ad447a84b110722084215890108b211b422d88e51cda233a216c52f074a0ea421682c4874f051c1d388ed0a6623621d3c52d0a5e235a0a2c4f70c1e051423788c9108221143b6858706e60e9a422c8d70ede1d9c47784ad11e12106297854f074a0ea445784730ad2216440f842b0c16377c46485878ece2432237c0fd09b5051630784f7028a11bc26dc151116d11be27b860f11921d9c3b6890d06e623d41d3cf37121505161d383ab0a9e136c42287b70262051419b846f0a5e14c40a185871152028447045879186237448691e923b2241c3b4890a806f0dcc2a58037058a00ec1db83d10b522052216c0790b0e10b227bc4f7028e21044868901103b22dc3b3881c90830e941d5860f0a9e14b445b88bf106a21642b4878111ba12b4483876f103b0544464478188e622ba307c147120113de0a383ab075204c4604855701fa300440e88450f021edc0a28337109a14b429988c111f623641b29141001222b20a3c157028e2322237c3ab074e21020a3c153119a11bc30781471146229c45090390ab6303c45541478c1e233c237860f116611940a388b1091640e4474855b09ee22d2459c46f11a222cc81c855b181e2392474c3a5074e3042466c8af120e054c30788e908f211ac4664c119e26430c7864c0f89ee3022237c8af02a6183c467846f11d322dc474814786f602840a34c0d88920b12604c55718023f048ca45e182021782603c53d0ad9300e40187871bba0e5a47cc27d1a09183e3078153116d21065f5884109b5183e3078c02828f0e9c1d485591f0e051a307c8e906f622bc2ac860f074e0ea405090bf0f661e0c47c845511ba11ac256890691f30e9c1d4845f08a9183e48688f908b2121c2468c0711ba241c3b2860e91f324345d78c090a7215b428e851f11f214dc00c88dc91f32ebc4868c090a7215b447c88e90a9a1d0c09883ab0752144c3db8f31014222ba40ec55702620eac1d484f110e22072604c7430a7e055c2b6854d11ea23e4464853501fa0dec6044c0b80a641ba5d7c55b175d302609883ab0752144c3db8144918705141bd88c8903b2104600460f8e8604c41d283ab075214dc3fa881d0856183c0ab88c2910b14ec4424c078ab223a2601c157119122fe45f84b098030eac1d380fd09b52ffe2af8da097fb0c4c0974bfb86c23fba4cbc9970146027c4e4499794e202844cb41a3826647540774195832a068c5fac7670eda2f7a0d1c19517ea2d0a0aec15d03452fe609687a98f5203425fbd1330dbe43ba5fac75f16812fce0dc8341050607c44658035003d2fc60dc8269031d2fbe12490a897db0df40c2824904192fae1d483ab0fe52f4e0a381ad835a1eca5d6c30306122ab235ec6bd15962eb435f8bd2912f090c0db90a51046225a5f4c4d709a638125f3cb510ec62d725f1c039208922761a38f548b33012c2cc8e2a8b97381470784d31c1100f62e5889d23de00f2539c5a70c02162a008c01114e5126e008849a80270044009483f802220fa344c0110d112156008885487eb00441fa48678022219a403c011100d1dde00887768e9b00443a6421b8022086a39ec0110e791cae008872a814f0044053472980221ca2392c0110e491c76008871c8e2b004438a471180221c42302c0110c091c3e008870e8e130044384470380221c0a378c0110de11bbe00886ee8dc3004437046cb80221b2a360c0110d811ade00886b690a70044429469b80221a6a2c5c0110b15007e008801e85cb0b943aa4be19cd203ba5d7c53f0ad92ea609081251bed2e9e3488dde970b156c81c4b7d9e7a11f25b5d14d064d2af637d82c3064d29de2e28039098d29ce1b380a685d31a7c2ff86a082e305c43ee42e385d20b8c1a94a6d850638da531c6f5050a0bd224dc5430da2240c31286190eaa1cdc1a085e50936162a51ad1ef1469298629b84130a25232e1348f50902b0dcc3a9411b801e002c08d472986421ca2276c4ed1029077600181dc9067152441944ef86fe13ba43bc347212d0916122887687e314e4465416582ca0fc2332c55f0cc9203e1b18e9c8b27003c2c9463b870618ea2d2c5a123fd0d461a48350886b10d440742138b4a084a2cdc3450b352886311909c9433101473e49918006313a15fc37d057d18161c4860492d30dbc6e2492986d629da394c3890e51248e1a390c68bc30d542f0489786be) (q (ReplayFast.packedGroup 6 0x1da44bd49798ec61d7c4bc49df93be27bc3b489ea93bf1d8c3af89e893bb27b43b189f2921b26043af898291b327c43af89f291a3102426048b593061d8c4be42d792a2077e3b38982830306041ca81df0f76152c16b897304aa28ca003c00707de1c3c11941e59cc61bc439a864b0d3d06061ca81df0f76152c16b91e9023a07941ca87bb03be398c2a582d723d2055c4b982c50302243446888b511b124360c091e90742234445a8ac3145a2dbc1898169010233f2468c8b5004107963dd839503be47a42a582d7023a0e540ef87bb0a96398c16b91e902ae0d9c4b982c50302079413587e30556234448689dd11b32b0c51688d916dd27761358a3316ea140c848490d958e28c45b988d982d2020467d48d1872a1eec0ef8e63058a0d9c0f287e3055647643e741e58f76055c46c8973178246dc4ef88a11505077e3dd815712e607940ef42ef88fa027c8ce41df872a1eec2a58e351cc6169c4b98157001227d44ee82c506ce1d1448688d711a2077c407838505ca0d4c814887911e223641ca87bb23ba0bba486c7bb12e6055c00488f1072a1eec4b9815700122774162807911b247648db890d10ba1e6c06849f58f76055c4b9800911e223644b987bb02ae00248db83950a9638d44ee82c503d201e48ec89f514662434700885c93eb07944b949dd8f76055c4b989dd11e200224eec7bb072a47648a687ce9327099c0dc8968921b2eac29684fb0ad123c64788bc881b3007406c8ce891e31da45e248e59f622ff246cc1510f7507960f288f1177d2336387869c8f770e543dd84ad072a23943dd8db112e62cbc0a988cd04b228ca466c8cd11b123ae0c588ea91b32dd45c989df1466020422f9146913709bc34f47bb978a1eec597876b17911eee597839511ca25cc3dd8b8d1baa2b141aa815313b60dec85f8f3d0ff20c4446c83968f772cbc1ca88e502a625cc6ea8265119a1eec5648f3d06aa0c4444d490b86e23cda484c79b20ed241e0c48f5691cb23945e0490386e218b45f8848291cb23941ca84ad11ca0e542a58ddf0902182c597876d072a25cc5ba8a3317920964040914d15922e4c74388250faa0742480c091003d23ee14388f5a2ba0b12478c46b171523be1b9914d1e6e03ba24ec49d0b0123b6189812c91d318cc310858a91cb2f04470cb2f0ede2f1246ecf5d050d236612f82631651235e1318255145d2346124826314fd131e13381b906c605d40f785ab16e215c426341b39eba06ca464c57b02fd1de62b8844688571d8c0044395979623241ac827f12e61de41ca842b0ec2054c45488cd1466277c5e4825917261eec050842d0f663cf4564879b0ff245641cb8b4f05fa0c242f8907f15f240e439f87290a3e1c5432481c10c1110ae1ca88c912e609fc5ba8a3302a623345c988d10f750e563bc88c908560e523ddc9df217e2e4a215c33d11510fbe3a38fa4872b1de4464827f0f761d843b28b7517922f1429b826913be2dd4466897306de2e4c05085590826117c85f87af0f661ec440f879b0f061e9c22a84570c82223446b8b4f00f245647a89087072a182c070842b07de04ba46bcb930142156422f8bd2919b0dec4ef4779919209fc5418153119a25cc1ac824d1726277c3ab8f3d0ff2423a021c0430ef1234672e90a4919f156445048cd86f60de44c948a98eca2f123c0c26d1151058e1b18780812b12341014057871a18bc1b481b904d241f402b8b310b360254387912302c5232613f8157165d230e07181690525230631780971b7522fe2ac845f114122f620788bb8bae43123ddc15304ff09fc5e045938c5e025c5ca433d84d2242213fcbcb067a22aa072c26903720dbc1c6907d16621eec387823702c60394891827f0a4a27d2086c1d506d609f41908dbd021a164c3a6872522f522e604b914a916f01e485c482184ce208245ac46908e62d7a459c25523ed22c632590c4915f0c2c6e8433d82a20cf2456c26d095d0cf619e815891571d9c597433d97820cf42fec5fd1795229e3b1875f178517f63b18bc4867b17f45e5833d13bd1ed607d82a0867b154c0988743070a09ac4538af906fe03ec7e4830b0f621ed43d387ef025a140c27d850117922eac5a7801b0be22b241ae827b0e420cf416386e9036a060c39b82330daa1b1c38748a784d60d948ed88a38ebe2f222fec8a713be2a0c451826d12e60e0404f8553146617f45c948a98c5e1b6a451ca830ebe154c4b988a911462e3a454c36523b604648ed8973013e02f445480fb0492350a454c55311462b9a2fec4690bf9229e4b989dd1502154c5c888a388d2228604f83810492408a441c6931bbd21fe306918f0c7521363888bf29097152c16b41fd8f5e1ec43b987ef03f921162ac8643014a1d5c7c2887e8ee31dc47e44841865e0bda410c325211920763ec85f10d423e0c34f85d10e2120560bc8d5b14ed160607385808f0309b48ed46558db2433a315c3670eed183e2f686a08937240c24d86250c32167637b86f30b15010e021860e8b0f224c6f044f780f20384162442d86220dec44143a98abe1c0c0a741478be21cfc39e86da8087051c2168042828b0dcc1d483cb028a0b12236c08d0126007a0a3c14708da39a448644dba3ea1102236c0430a06242a216c4fb11e9051e40e85530e8614c40988beb0f5e1d8c3af88af0aa604fc0a3847d02b2) (ReplayFast.packedGroup 6 0x3bd475a8f271b2e0c2c10589970ec62942047c4fb011e1ecc3cd82c1019d0f266e68ec7023e37f2047c56309f607745828fc913a101de06e807702a2025c03d8115017e02f451080690f9e126482090cf0b020f24363821b07c6023a160c99703bb1d8c5de41a38b5e167208ac363150101de06e836302a201a403b91db058206e41c2880f03ba1ac420c8fa90346151408a84e509ce14841ef83531fee340c26341a3870a05441b181a31eba3d6c14388610dce414c573873688330e141b18fc500d623747ae8f5b20a61ab2160c0dd06c601dc8ed8b5f0ac2124c0a88069017e02f4561819314aa1b342a290411e8a0184160805309ce04547628d850226265a08ac49906c60e6439887c510c1044e3b18251152d01de06e8b5f0ac2124c0a8806906c6099c1cd83a1017a01dc0c98115009e28b41608a3502250456366856109262d7c030811520820b04089ca551de901de37d85a10e761cfc82086c715ce44c4141807702260f7c8154077837a007c20c807691bb0e140dc8afd1f8a005c46e42c185821d8c584830315ad0b064cb8b05058235c2561ced51b2e3c9c335899694ab158c27d8a551142275a1f1c3e315ce4664273417382e62b0a59fc59d0e7d2b0e2ce8ae70e7d2af637d860d1f421cfc0898fae950306e4133880f14c707bc2d58b708b431bec2d0465ba20e41ba2d5c1f50b5607ba2d0c73b0e7e168437385850cb6445c53144cb8312044c26541dd870a0d8c4348fc500d63d747ad805b0d5a3dec89841a3870a099c0dc83631f8a3f8c4348fa903ba068c88946b18a4a1ac41a94077803e240403b4a7b814229d252ed1310b15295653c876314f528b600b804f00a6139c430c59d01e644c206ecb0f01ba2bc416b44c390060e5a06ecb0f15e20374200c561032904ee52e875f14b503765878af101ba130c83d813b01ba2c3c5938b1d0aa211a45a18531067a2d8c20044c381ba1584261815915861bdc54044c382762c742348b430a62303a06ec2cf02762c3c06e82c301ca36dc4cf8b27163a2d8c2a8840189f615a4183c85d0f3604265b980ce81bb0dbc2af8b0f145a12642a29041060e2b0c39580dd0b3a2ffc0de8ec110c204240998433098617c42008696945b04ec4cf8db70276303a183c5eb0daa1cdc55e874082772c3c5788767174a1544234813b0ac201ec0708a2d15ae056447c82c316122ef4183852d167d28b63b3813b161e0cf454b8ba508d20d540518379049a0c44896413b82760b3a2fbc37b14a904ee3b38b83161e2e9409d85510a5e11cc3b382c301ca2ef454b824d09f615a4609885c82771d9c56b8355174a2e0c09d837507160e345848a9705fe305209dc36f0ece2b5c5d2855f17062c3c60886fb0e56305c0dc82691ea207c42cd813b012217dc5168c1b8afa05fa60cc4fb01c615a4146878710c5305e58482ff06ee0d5454b8c15849a0e5c3ff8c138f3642a2608c767174a1544561876715ae14bc23988e5177929561268a54961f2c3c4a88bd98ede25f2587cb0f1ffa300259dcb3b0eda1dbc3b38bd898033004604c76f0ece2f72587cc0917e23024587890b180130263b6876f17b61d9c3b78b0f12162f72587cc0917e23024600914d18122c3c5af8c0f963a2c9c558855111cb038c27d88e50ad130263b6876f17b61d9c3b78bdd229a1dbc5688b9f176e25fc5af85510622038c59fc4fb1f6615a259dcb3b0ed21d8c59f4b3b96721d7c59d4c01967a1d8c5a14bf1967a1da45a04a559e5611f24d9c5031681263e4c78a551365263e05080a3131d2fae34f869d0bca1c425e9c24712612f1636b913e9787256c5c7c45b12cd2c9624c84e100ba409a556c503170116ce1bb89b082e705cc36b85ef0b652a862a8841308b6115252ac09f14a90f2637b83c886e30dc428b849f0eaa18cc7b34a7f8b0a15ec37b86e70e6d256627d89d0811f29fc047801e92ab2554233845b12b125564b0847112a9274e5508b8f155a2b6a4bdc97b13a52a865c78aa0955f044c085801e95430c6c1888aa0955b0c5c54c4aa7954e2ab459f86bf16452a9e5928aaf0d722a9a5e0c54b0dee21525dfca331e8923e619088f8975b13ec4b74b9386de0d4c89881b90cad2e462a889668f1f145c3c74b8f861a2eb25c6c27d05f518d631a86230b1529fe53f801e971744c4573496d8a6214b44b64a818abe152424c8ac315020f223bccda30ef1105e20b86b696e7097c1248a5e96df0ae439882b096c72c740518a5e96bf11ec234847316c52d1639b82ab0e7d2cc689886388537000c14d4b298832167257cc47708d22d2a573c5e90bde162a564c50109f62d32563c46908e62d9a562c49f09c90426820836f03ee2af451a817e81bb0dbc084810f029a052c38180dd0376022c8be4ac389323c44820855f06de409c332810f029a052c38181bb1586022c03b8d031c4d23a637988e895870c9c39d4a819d8228821e4c499043616741e491ec94ff06ec8394a7788ee11a42398b4483bb06e41b781a31ea207bc09e81dd0a2e139437d80f2945b157c0598a2d0e4928ce0488a31805a0b12517c0ef003e022c162401d803a28b62508d589203022c48046338c661b924fac50309f62eea4bfc52d12fd27ae14189048887014c22149e9837209a40f7499f88d211cc586497f8a5e2db24bdc6bf0d72267a4bcc97912fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c486803503220374136836323b6078e8d18bad03af246c4b7893909d225120ccc1991261064e27d87b4832303741b181e3126a1d4c7fe81910932150c7b387550c421a6c2ec81930d7202f47c990648327064c0f14191806a1d4c7fe81e3126a03740c881930d72131c7c991790abe18340eb4191806a1d4c7fe81e3126a037426383870322052c8158e2e80b724d40c9902b0df60c8c02d91a683c700d40f186fc8d7300d48c684c68b5f1ae4023439b80620f420f1c03501ba078c3a981511011078e06e803506c615841cd83a1017e1d4c7fe81e3098e124c4aa866500d2084c2d7872f0f1d078e0f18dde8333259c3ab891a832346340c881989013131c03d80971011084e1ee85e9042514363d287a7106a216c28685688ea700d445a46fd92fa1da44c044c7898e24c22eec901026638da263c97d12ce246c422895a84271bdc2ee407780f6025c531403581ba00d41c2826706c606e488381b90cb6131a01ac0350ea6037201ac213006a01a403b862f09121a842058097015901de01a806904263ff403b80dd06c61bf40d688610492157c1c3814f074603c411582fd1d2205944fa8ba3025a028c8c048618dfa277c0d6878b849247ca109c077006a3ff406e826d035a13ac51a41ad88d211ec5ce875f1735069e581875f160105963b4875f17b900d60b280dd006a01dc27581a7055226a4563884b11b2299c2a9878b0a06228454a41a789d6059406e803500ee0d8c03489a91096236456381a7080a103434c86292142084c1c183a305fa06b447184e684270cac86085de834f01dc01a80dd02ca13ac4d4869d00d21a7c2f38711093e084c36184070bda212c46c88e9017a35ec6cb804713ea069c2a284c111c621824d4c0bd0ac2124c5af88e91b3235ec3358249152123762818ba28f17154c547478982be478415047518e22166a37eca5d14a106b637e86ff1441059606e826d16be1584249807706c60e6c1d084eb146a1d145198ddf1cc606b437680611e8a169c31087510cca014c0b284e689d7054406e439d93da1da44f841d786e213aa0d6c74503c6075c0d6839c806b037401a875382a202f2371c5511ad11ae68f18a7e853b2e0c3af8b8083eb2d4c3b18b58835b0a743a9403594aa03741b181ad0f16172401a82a90cae06f446e4035835a17243c58a5500ee03741b18abd0cae06f40f881f5006a3b842c68387203a1e24273458d8b360d8c85e83a2835b295406e836317660e0c05f83a3143206b4342859b0b1a139c37f82d5172506b652a8bb3017e03741b18383074638fc17e884b237a463415480770d420f8c31485d10dc642845df807902660eac0d6846908e626a20d6cdb711b2154c0d68a7d11ca3aec52386b914912efe46c81ef069a0bec56388e38aa6299c0788f45208227d447185689767295403b80bf157a286406e8151171740742734a1994322b0e2e983e2957b3d642e89030951f057c2b488571e7a3f2452945d59502409406185d4950335546bf819f1ad529fe74b819f1dad29ee280850316b529b61c183ee94cf14c42978b82946b28d44ef41ad88fa027c0d64a5d8ebe1da45474a5581ba09b405f4a2d945a1d7c3b48bb4946b154c51a88a114a32a4c3b18a8c946b154c3b4875f11422a3a516cbb90ec62eca426c189109a0d4a1fac26700d606241fa484d850a062c4264a2185aa2972112c4990449270e28a903c9353299c4d489ba901318dc4048cd703e51636728858d1e8926a612482ee833346340cc83a89327013c0298da090c3403c27345a1920204cc0858a6c801f0d8c0dc8821070a1ac42af82670b4221a427284e30dee436c7ad8f6910c207c4007817e82bb05747208e99033e3b6a474c8e9013e29ea474c9cd0146266246ecf7703e9068e0d185de91a31e043a048738ac22f9c5ab40f386a61ac407984e48f8b11a423d8b9e8f1f1d4c474873a8f031ab420741a38e7e068c3a046ad80624692332c0470cca06ac0ce8eb68ccb3bdc0cf8ea0853b0a741a945af8bd2215428b8f110e76199436986c51a062e2a0eec1dd176d1686133918d0831160613381b906c636b40ba44c781ee07ba12bc57b04ad01de03b854b1782215403483dd177e139a160c7cf058901de06e807702a209b40b180690be20b0426388690b021cac39b84e70f1e264c1ef8ff68b030e140dc85638cb605d2263c385037209b48b642c181ba01dc03487810be20fac136816302a219643868363099a02f426382c3064a22b45e28db7103a0d241ba90110326116420282c114fa266427d85530ad20a8442b80fb1e7a42fc52644c781ba01dc03485f104da0d8c26383a30fb21d041a4872b031d131e06e807702a201a43c0826d02c6131c2a29041099312642f88f4500c2014c273872b0e62234435044c7832602f42f883eb0cb21c342668db714fe0f8c22c840508120b0453e89990aa6239452542c184920b047688ecd1d323b6c439902d00d90b0612484fb0ac60b044508d6b030a26a21f1c69f05d2195a160c4fb0ac629f445080a3138505ce39986a082bf154c264847c811f3e0c0af407781ba01dc4108def064a023c05f8a2102e601a2089c7631611023e06e8077064a054416188210ac22d7c24980bf017a0b041548ac3011e13ec089824914f10b0606e8821017a0c9411e839b157a023e0c9808f017e) (ReplayFast.packedGroup 6 0x374104884b0dc621340a889f2909b037444b815113991b8e37180dc9097003c3e3c15113190826007884b070e03742a98381109a21847e480fb0f5e1ecc3d882a10f061fbc27d8209058625bc4168652841303ec1c085530262003c3e38925013e08223e3c381026220b44c189390e861f1a104c92514862814512874306ba0c0c13d8209234121864a2882d1411213636a8068909724344168f8a906303ec186812a903b2c143b48b0690132b443b48ad48f6b2dfc3b18b828f1f1e3c51d8769147d1e3e3b1875f147105960b28bdb0ec62f7a3bac45b17491d4e584875f160d1cbe56a875f15ad13a627d84e88c77060c31d471b87ba2e2a308c5010c224722327c6d31bde407c192864f0dde1a4437b87388dab1bec36a46e382a2246a36ac3230fb11b0628189f08d73140c54a46518ebe2e92327c3670da6407c8a984af064a0d1c826463989f62eda30ec5e70d3d183623989548bef23a4306407786de01da2d9ca7722890dc624c83708b330db45fb45978e862982219c523086515e622d86e2855b2d7c4aa429b855a0a6a2bac5c70b31150e1c18bfa8a332cec3ba451598023ef2287c37b0b6513268a989028857196421544c3801e060225dc403218512ce133908c89270e2443344338a3210ca217c4f5209d10062ab8578875f0de41bd899881bb03741c3cac717850be63b38ba483c7267c0f142dd86da1b043aa42d188b62c6a06ec0dd05a21d9c54b82d10ede1db406e83ae85a3297c06ec0dd05a21d9c16e8b8313e62e942a9852f0ac206543b387571e7a215c2b484fb177a0b0c56b831106aa17dc16b42dd8ede1db417c840105ba1dbc200842f093613ec5b68b891bbe4534578860b070d0b7617c842f093625fc2a9856910ae218c79e88030eae0de48a68af115760b74512442f96fe39a4297855306f22edc27d854b0ad2221c4318ad110060c441aa8247072d10061bc876f0eda197c5ed842f0a861d3c2408ad514820c441aa8241072e10043fc442f8a5e1db42a989f50ad2215c200cf3d0eae2e8a17cc9c113e227b4297849b13ae13ec17c88310ad10be61bc88631006453457889a3131a0b76188835511a50b4606e82f9080239ac4db8b1d16262c5416884fb0a0230043ab80a5164e104c3d787b30f622d0c58588930f061fbc2f88457154219041e9842f15ba1bec81587370e7e41d416e86b50d8e1b541098de10b1628540de861d0c1110be5a18743070204c407d82c315620d74181827b04130b1c10487728803100417cc2f9162a10bc58e852f0aa61d5c4228f3d167a215c24d91350ad110be297855313660b46168856885f303744db42d190ae3cf43ab8b1c84a31db43b78a8c849f0b4452d40dd849e0be43b38a97049e1d9c17c837917062e9406e8a4306ae09042178ad706220e5c3ff879b04a20b5a217c76706f215840ca828908320b5c184825121d640da20ccad711f22c2217cc24f0eda1dbc17c83af94d629d454a8a910a5e154424d8a7d09f615a442c881f01ba377c4fd865112610be6127876f06f20be432f8b6716fe154424d8b6d12fe13ec2b48863100603748a68a1d12b60ebc55b42f9849e0de43b6854b06e603746ef860b05f2221c79b8387144a259c55d8357036e090404083111ac2074a1c3c52f06f2154420c8357036e09041c38081237609421c3c939175a0c441c3856888330de44928653140a09342b4831106aa0e1e261886285f32e8c143898104a202042ba879684e715a473a8250849f2c7458a80dd049e0b5c5a18a5f112e2852128c081048645fa127cb150a961d142af824f04a2126c378914d1bbe398c2c1860b0d6a007458e91350aa214bc2a587450ad2216440f88351d0e01e416280e101de003420d8529092a12cc5934251963a15442978251136615a2128c859103e03744a88ddf0c16193c50a424f81ba158405f8493163a297c13982f91db2094412742f98c862cf2168c76914b10a5629787970f36207c42e842f0a1e15a2143c76d1481094612882431421078e4a3845b129106466f786d70b15016e8538043805628c201ac04310d9003e06e805b001e099c1b18385074606e403b400f81ba016c1338363037200d4007819102c60aa48d7890c8323016c00780dd04ce0d8c1c283a3037200d40c88287052a078a143c0dd00b6099c1b183850746064419541e385a224320c8c05b001e037400d819110d205447d480b90b023fdc02c81e30e56139a0f1c38504ce06e41b1859703e233e41a9419180b6003c06e801b006a0d8c1338385074606e47e2806b15fa192c00a801700160be42c083a90a2a148409983531a063d040f1400f81ba016c1338363006a003c8ed86fc801f037402d80350dfa099c1b18385074606e41928419001e3ea405c81910b021c6c7ad8f5d0bfe0a1c482863885f30e1419286b10976420c2714291837221320d9c29115f906461c2826703720d8c0ba859703663f8a02dc0dd03220e1c17c803500b6068e161890c80b703740c8838705f200d448680dd070e016c0c880690be209b42a290410992068c60d85de8c1b24c448d80a512cd13ae2808952898f140c4c0438781ba064401a84c7070e212c486438781ba064413682a9006a22b48a9832506920dd41c3896d207e2eb406e826d006a246c4a280fb0542116440e9144898f03740c8803509d6)) (q (ReplayFast.packedGroup 6 0xa6a003c151000d073e185812c800f073c00380b112b627045bf847b0aa61d8c5c191d9229a25fc5b688e5156d073e00380b117021da45bf4007870e037413580b1000e054400788e912b6270450e8ae50aa609548b380a116cd001e0a880dd01622e043af8b8306ce1f8c3a2826b12b62ab40078a1d070a27047318ddf0aa6182c30c8625039e15a44bf8287000e0d340df84ea839f1f8c135838510ae216479e87cd1f922b941548007156e06d40e7428788de0caa0e7c35b04aa05a40e741d197b2253a058c3870ac202c418a8515001e14bc14382791cc6377c36886d30c1607443b78c0e83a32b440e8897c850f02c418a882c83cb2e7c3b48ba281630c5405881e50ca60a1c24d914d1bbe182c14a42878ca602046ef860b050e1f1a329c52f12ce3df44a8855109360d5c4b78bad0ad221648a68e630fc224e435a83111185184e0408652850f3a1c412879f20ed07960588315001e14bc0fc849b144a28ac2a8914d0e0d02c618a800f016214bc2b0819505ae184414381e50ad213ec83b87970f36207c3ff861316862ef418c8499206a45dc788865a83cb154417c81e48c271d9c8528b1c8c2328543b38a42862b054405842ad8ad20a1e484885c83cb154458e40b18ac20564058800f03ca0e744ee914d131a246c04089a30cea27b20f2c0dd0162003c2b0826b050e006c474898d03ca246c23989f3055a268a143c8d91bbe182c4c6891b08e60204360865281631584058815884f328543b78a3c83f30a1c50a40b184f211cc2a9800f0a5e07e418a861123b202c48a6871b0d72184c14a46b988e6154c29786b90ad2377c27d860b03a22afa058c31501ba18448ec874504f211cc2a9800f0a5e1bec19191dd0162150c6ef860b0e360a56040847320ee074414a84fb15811c6e515870791ca2812308c31503f209e42398553001e10ac30890770aa61e5479e8fc90227044c5824611801e10ac04084730a5e037437d832311d2132c058823d0c2221cc39d873f0bde17a41b28a6d0b161d242a186e70a8a0a7a215c56108550c560fc80dd04f2003c165800f098e11cc2a9831510390b2e26381650e8a11cc6ef8e630c16169c31e81c10a86074440441f981ba158413581f911d20b2c0f2c3670fc61bc40f286f70e36123a165c0dd04d607e44748385095e09e42398553001e14bc1b287e305960c5432dcb09055a2a8a165c2fd0aa604c45218a0514121d0c472835d04f63f2407d837f14561ebc28885450ee603840da865b027907e613c80dd05960d9c3f18ddf0c1607e443a808108e60cac3a7870690eb02046ef86190c4a182c73183670fc61d14135838508e6001c1a681bf09d61c1e4fa865289d709ac1c284ea83f3377c30c862506ce1f8c3a2826b070a11cc2a9800f0a5e2904281856910ae3cf47e48a09063e001c502834d11ca07e451544eb8d3621d432586ff05f63d2c11a42cb81ba09e42398553001e14bc7c583650fc60b2c3a98fc901f60dfc3d782a1103e140c5ef90a511b90c567e489090f650b2e23985530a5e0c7c83b879b10ba15a42818bdf15aa0ab630a81d084f315840ac855305960ab400786fd01ba22d41b38745070a14bc13c8ddf1cc6453400286cf0d8a1c1c68488fa84f3003c49286fd01ba22d41b391d90e8a0e1437d832323ba02c42a1835304f224e44b7835b02d20c4c60c42cb81ba2e3c135852f062a23a41c284af11c6154c4a28fc901f60dfc3d787b105421f843f784eb0be20d943f182fd12720a3e1ad82cb04f605a437491cf051d23a61b291da91c7003c492431584d60e142a9800f121a1d141b387e31bbe398c31286190d6a24944c085030ad2215c42c8f3d0fc23f244a282a9000e24e41a6831503f2038c4b7462b87123fba0fcc26b070a18ac43a864b0dfe0bec11a80f103f121d63a7862b03160caa30ec64b0c3921b60c6823490cf000c1484861936e1d9c4f9484d864221d2416cbf10eda1dbc5ed47c797461db458e46e38626405a274c55309d115e604d85788d73215c79e8fc91609193e3b48b54841306e44f485ab0006001a06ec20914d61ae410480dd0dc647643278a9114fa11c427d800f126227ec040861304ba0a54066815111d1193e06e86b90dc608243278a4b001e1f1c49889fb1bbe182c0e847c788b611cc49546e384121b8c3c5ca970ec62a42371c20901ba1b8c06e8209152e0d94498800f13f6020435c83870aa61e2c5298fc90f5e207c8528a748f1714bc8ed823d0c221b5453246e382a2266235cc20914d60824139800f12621ae44fd84730102377c3058653852a41da0e8c08104aa41dc89381d08a132a543b48a9084e72a543af8a968413082429780dd04e605442b2850911422702139c52f12b50826139895b0412037437191d9070e2db427d86528dc709cc4ad80dd155a2b1c329c15f0f15131e51e8769148109ce10480dd0ca6131c41686e323b205444eb84fb04e51b8e06e82090ca6131c41681510d8209ce4e684730aa209ca263c38701ba08240a891a3098e47645d686e2898f03740a891a3098e1b8e2b488571e7a0662329c00f124a11cc3e38a4123b2194c37147c7801e249423985030dc7057c3e3420981ba08241c386e30f1705444e046e38f16256a104c00f01ba082445a86e3109705444ee442b948610ac51e46e3905a290c3b18a3c8413) (ReplayFast.packedGroup 6 0x7e4734914d1cc61ad46ef860b0a96120429780070302153c27a865b0a5e207c41a81d71d0e01e416280e11cc228ac040896e83f303946ef860b0a9612040df876d071e001c2b08bc903f213d411c828708e63dfa143c54f071e14bc2b48859103e3a1c3e3423981023dfa0ebcabb238e2e220e9c30906ae0de446940e5837e0e3c072847305ad03960df8767000e2f2c0e989f309ea153c1c7852f0ad221743cd80e50c220e3c83b82d681cb14bc3b38bcb09ea153c2b4831910ae1fac4138ba503ae2a5c072838d052209a40dc8ad7161209ec1bb8101058e060c11982310c8215e20ebc767174a2f2c27a852f0a9e15a442e879b071e2fbc16b41d38ece14bc3ba8400837f001c0e981d70472152c1b98e6311c220b44438f370d6a06fc5558b2101c60b44217423983a630040ebc15103a6001c11c854b06e6398c35a82ad0302075c4168b3d1e6e221c0dfc471037d075e30680070472060473186b5053646dc297856910ae216442e8f3d106a1e6c165914d23b214bc0eb871b238e0a1a165c007236e0e748108fc90702207428482cb0df90ab60e98239000e0a6c8db852f0302183415642f5906a471a156ce630d6a152c156882d1216221c0dfcb27037e2ac2156ce630d6a15a442b88591e7a20d4156839d229a242c4d191c713ad0ab66ef8e630b4e1ad43a290211e623f241ba838101360ab48a6890b0d8a0bd413381b910f10bd653e91c714950ab640e83f50a110a6e27a84fb11c223c48ec8baa8473001c8db85fd09ea08e414d852f0ad221743cd88b520ee10aa11cc239053711cc45a42398ac214544ee80070bfa03f427a8165236e14bc2b482a110b60e043d3878b04ce20844748238852b2e7c3b18ba483c72bb43af8aea83a7001c22d829b03a6054473f81e3229a1c1c8a682d70c2211cc29784f50559078e003845b0536074c0a88e7f0a5e060427a82951bbe398c734860b0d6a0bd40f18569083e2164499881f0991107e35a84f50a5e15a442c881f106a471c24d894a85eb247c4fe8a0d08e606fa14ac00708b6074c0a8818109ea39fc297861110c20b5a143d0771271075e56082f512dd074e22d829b059e001c0c084f506ca46dc0eb914d00360c940e986530d720a1c23985b31236251443285f10c4a03f41bf87af12de224c8b489ab1bc1074e00d914d06ca3dc48ed823d0da611cc48d8983124a25bc432893102620d7c30a84970f5e06dc43887cd083e074a0ebc007030213d48db887523b2377c30588a30ca60a540eb48a38de2179419186f90e7d0a0e1798283022d21d6003818106ca46dc43a8653050e11cc2d9891b128a24e42f880fd06fe0c0c4f087af0f621f843f7828e850f13d429785690da60a1c17e87e28ca713d4297898d124a194c504487586ca0c8c8ed87e3047a1b4c23989391262260c492886506b605a40db861511fa1eba369c4f50a5e15a442b885d1e7a1e6c369907710cb246c47f89308da72634492906913f5184e1b686d3203e0c8413e904c8537116c00388650536054473f81f91656377c305852f0ac23dfc23980810ad2216440f8e8716390a6e22d856102b2001c8db88651bbe182c297818109ea184c43a88a308e60a6a451c74f030213d46ef86190e8a246c4b780fd09de2514154831f0a8609ac0e1806f002a0b1418e90071c1121d6003818109ea21d4239852f236e0a6e2b4885d0f36216c3d3829a90eb001c4328ddf0c16060430984f5236e398c35a852f1236249449c80fd06670d6c18b8169070e15a4150885906662dda309c4f51482260423986128cb7216432d48658ac206540a88f8b0ee646dc27a852f121a218623982ac8ee7228c5e5445b95e2116c00381511cfe1c1c27a852f05ae11cc2b4885b0f4e1dcc1098adc909b1afc8e3477385221dcc16b429184d20a423b9cb1d09ea14bc239856910ba1e6c5f78a5e85230e2c1b781b905211c1e4558b2c8d8305440ca445b95e2116a35cc4f50a5e27cc58489830ca703f41bf8473054117e642d87a70425116e00391b70ac209fc2fc8861163a13d4297845b0ad2215c79e918905ad17e627a836f000e17e48db852f02c6194c3f182fd050e196e1c38568850f13d442d87a7050e084c4d8428790b61e9c1434653800e17e40b18119236e0e1c2fb80bd09ea14bc2b488571e7a194c4d881011a95194e7e490fb2041189636c87408bf346dc46c8625179617e45d2462591b246dc451875f174617e627a852f08b615a442b8f3d231224322ccc25d142513ae13e80ed0b3242e2265c10101fa244219cc369037217e443240e986aa094c0b480e906720a32264c0811bae2a9224dca0d0102375c58b429185220fbc31487110e1e45ba18acf9101dd0a4613481b907160dbc465859b01160a441a98231016a2fca17ac4730a5e41dc4728a2a853741dc520898d063a0a1e07e812c8473054410989b1154603f447642138202073a0dfc0e3085d05de3438dde81bb040407e89b081631cfc17a82f30bca445a003c0070162037432f81bf0ece1dbc5c18b7f0a960dcc2648e631e6e221c50e86b512fe2db455b831101c6084c0bb8ae511ee1f843fd903712b5084e27d86f10c96062c10985b3168e143427e41bf8162001c58a417786ee2b92085c6fb07120dac190849304fa37bc42684cb20a6162c0858729047205dc00f82b3037e))) (q (q (ReplayFast.packedGroup 6 0xa9c0a387630c71051e28181ff17bd003e28480b1048a02c4084800723d202f40a381a3000e47a4007833502be159416182be866b001c8f4800f0586159c15fcf8b116e1e720a3c0bd000e47a4007833512da24341928bad23d2243405e800f0aa604c44c187430bee259c0cc89251e7a06dc1af88570ad211844a986d5028e25146c3823d057d0cd600391e9066a057c237c5310a5a2ef219ac9f5064a159c00389f50aa62b2404f8381028e08f4811415f8aa6449479e88570f661f6c04f91e9070204c423385b102be11643288ba3064a0cd43a18b4b144a1b540db824306be2bbc15f8d86866b47a45118b49066a17c43ec86410e7a1a5a19ac24320250916007846f02ca22d4161842b052a091423483350c72057a237c007054e11bc30686fd013e090c1c08553224a1ecc3ed901313ea1ae42b288a08d73154c8928f3d10ae057c2d88fd48cbf27142c54643939a190c4f646558162042432a800f131a246c1218007054e197c16189d709f615e44e6465f85860a8232ac509021219541ce465b8d963ce232ac109000e47a446c4581848615e229cc90f130e09242bc423f836e08fc6f441938a5a064a233c47702bd11460528948866f17ac39b43358a6214b45da4307932e02944b042a18a6214b44ea424f89ea093a09dc49701fa13ec29685530262119c2b482a110ae216419b8f3d10521fcc2288f308163292c09d8509021214e44cc858101622a0c07e84f50a6203942a9832506c224c4183827d23b6058c11e89fb06be07547b8912114fa038409487a30f4a1e9c79e87cd106a216c8108f311cc215a419a80c322c50c1e49880fd09ea1e242348a74816316044cc8325060e0e0c13e86fb01610c1e498853114a6235479e8857058629f427d8306849f093c8c445398a7204ea2c6cd3d224116062a1878a8a13042416742518b1a297a09dc13b0a1203948f48272849f1eb42d8413b82760944127413b81ca455409d876d0b0104260a88108860f16c453a4109860e042452f46539ffa0392315c0830bbd18968f480e4860f042418381511561183e2f6910a89db1224307445188a213b22d9cc010a8e16ca2fec6eb12890c1e0a883068af311a405190df0b610c1e072830706da151c8a085b30af10c1e08482d70bfa0e5427a8b430a622c745b18469060e16c22fecb430a620b5c2b08195001e23e4161861115ba2c9c0db8b1d16c613ec2fe85b08c27190c58e45798af20392293c527179d18361b68ffd054e450426345fd90ae1f5c5f645db8ede2b422d9c887180116363b38a968b031d9c5494515974a190c5ee41ff8a0213d427d8b5d03fe2f2a268c4d10fe9042628a8109071e14bc4164579a28220b228ac10917e910662348aec84ff1bd474441df8ece2b5a084c76f0211074e070807a821304241c780e505ae0a9c49c410983a61d9c1c78561021214542a18ad08213039425682bd071e158454b841915ae09fc0ef885d0f362e9423480a30211077e27a8ba50b6214b47b88bbc83a7074c5ec852f03bd074e3b381d315a230242a1c8870a8e03920e9c1d30a7214bc524453981ca0a9c54b41d383a62b5c297c4ad01c9074e07282a70a5e216c43187a71006074c27a82131611074e1c784c30c22074c584452f81ca14bc27a82a7049a2c2418481010a7215942968bbd217204b403c87a88a7313d415385b1174914be153838f0f760b0c5de84fb0a5a16c417c41ff8caa2ef20fec13101f607f40a0820103fe1fb2295c37b0bb513be0418e38820b04146d990d289d713ac27781ab033a3afa277ce8d034a38c2275cf031cae067c753403b80760f32264c1691311126e87691a4890726240b4899c88e717442c5447185560b1217ac35305ea03ba22dc18514dd10be545818515fd107e33c8046838307047af44018636231a1c3c3111e92075a199c3730fa50bd600681c285a314e426242cb8bd618a435042ad9f8a3f8c156418f83720e1413683630c5a120c2c6818e855b02e42c0429d865e18ac196429b9f5228ba11cc1b9071227aa0edcf73042503a608080fd1349039607280e916fe076c3b78b1483b703a40728b7f000e2dd43da8769170247645b68e63229a1ad455b895b01c611ec21740e981ca03a42988b8312fe39a411c80e501d214c45c1897f1cd22e041b9800716ea13d4285852b138203f40ed8ae509d62adc2b28f670902256c50e904302d2095402386931c81076e1bf86eb09b903a6072829d0a96120450e83731ece182c3aa86b5000e2dd40ed823902a2221c7348b15156e2db418880e3238e20e441e87d10f0e03a20edc29d0a960dcc3aa86b5000e03945ba89c103b62c5432f9195110e39a43d78ab705ea2db20edc0e5000e2dd414d80e513820a741b9854b1ece1d140038b751702256c1568ab70e9e2db42778ae50552150c18f826b0d22076c535809f0e4d0ab6072829d1702001c5ba89c101fa152c2408a1d06e61d5435a84f50a9e0cca14ec0e517061d9c58a829d000e2dd40a8829b92b60d9427a854f138203f414d8ab7003629ac1c3815e8537256c14d8ae523b609ac4768a6b16fa1e8a14dcfc9050f1ec43d381ce8473054432f41f98f621e9c47641bfa2a6184a072c007037e03943b7838f0ac2238441685150a960dcc73188871e6e1ad45688bb701c6183421741d786220d541cb40e581ca) (ReplayFast.packedGroup 6 0xc3c7384325924e1144489431f86aa0c3c1e3430586aa4582180caa311aa268a17cc35b02d20c4c14942e595a21d8c56b42dd86824712167c3c521890b0e5a086eb15b9077e0ef8ab0856f1d0c35f8914820b0dfc082423f86fa08fa154c53510990a9e4169190850f0d9c3f14281816229120d9c34d0365085e29688e4842b00b407741ff8a5a14320fac74705c90796321899883c70d9c00884a50eb2187c2f48b3e83bb05a412a91fa83ab0d6c0b483012355052613d8305029106b62308966834f175c84441939bf63b5426a8ece831b386c79484d51e2d051e2bd860e81db0d4430440579dd6136477e401b9e6a1a5a007c05700360a2400780e50966099c03b401b80360392059d18505890216387827d0642124c30286cb06a2271202bc057059d006e04280570512003c2b080b3003603b209dcb270ece2ef2076c9f509ea45542b08773032a29ec1b080ed0fc502ce04280570512003c2b080b30037006c0ac40b380ae15840ac80b3010a4554144800f04d60aa40d38752816702148aa805711b1021607280b30a6202140c681470302015c4ee88b5049e0a52059c18d17ba02140598085031a051c0c0805713ba2ef409d8294828f0a24007805713ba0b0c08588b503ba051c0d38b050ec6064a0d3c0fb050e23520c9c47b00c62c220c6c543010b0394042816481bf13d40ed88d4810b015c2b0815906da1d64144800f00ae02140ea8e210742063430f854705ba037c0c0819303163d14102419382320adc7048de30dda06746f940df810a0e84144800f070a0db43ac861f0a8e0b7406f818b0dfe3e8206fc057073a021437e81e501421f142a9823d20460dfc40e40858512003c0428561031a14641b08385074613d428184fb0a0228b406f80ed114e2f1a0c6c74f028d037e0fa875f0c9d021603480570512003c2b0815906c20e141d182a905fa02143a780ed217225e43c7839500f206b415b8255042902162b0805702b20754144800f10be015c154901d06c20e141d1818d010a277c4bc81ad01be37ec6bd80fb0142078a042c289001e0754376885f046a0d841c283a3055206343ac90d1010a1bf43e285ae831b015c22c818d13be25e4516855301be14b42b4885710ba3cf43cd88d5034e0abc0f1418d8eb2398c21c8470821b3ce432640eda19e0aac74840df84c609545828a29131621f4031c37f0325015e144800f00c6037c02b80e481bf018c0ff8289001e039441085b2816b2c2c3b38b5c80c7039403181ff016741e4034406381ca0a2400780ed016a02cc0ff838d03aa05443a687250fba052c06f852509461df410b85b3060e018a076c0e5066a08f40ff8289001e0a9c1b58549021a03b40c0854f02a209dc30882d7041a11a40c682fd09ea0a0403c813d01c204bc3d3885b08de15a2140c4f50a9e39cc10a879b020221742b485310a5a2bca10ac4f517f106368bd81d501da04341b5838d031a0e9c18f85eb0bca1a4434583250502197a0c6d17b03aa03b4086854906d60e3436b86c902fa1c3c7d5814f0a3e14840c6823b069a0d4449485e5075a0cc4332420d85f22c720c6c70f071a08543c6818d04190cd60728289001e0e340ff84af054e0cd4190836b01da07548bd8c010c220b5c12a844707e6201c12284ed215a0a04491870f0e160cda276c2a7071a12bc16b806900a217c424485d50b5d0fce1f983cb02f9111e2a4836b0dae1b2415584470e6a1c3c89c813c866b07fc1538289001e0e341b5810d01da13b428483350e751426364830700d113b61c684af1801137624986d70d921ca41a886cb0e1e271218fd0ff063e029487c44679f1a4222223c6d70d921cd4387869e883310644a143cb814a1cda1d3c36b0e72202c052817d21fe4414140870f22ca1c2a086c27d071a0dac08690530e5101de0dc8076866b029487f834d0502453c11b4325869a0d0c18fd13b21fd07fe07281ff0ac2455436043078912187436584ed11990afe70b84d91e250916325886c841b1b2c32f41ff82a220b20dbc3f710bd04262348b9e81db0e341d381d50e4a45ec1d440a58afe15ec385400f8a12003c0588109014a03b4154823d06c209f41c1854301ca1334122852703fe277445a83812042027c21583070f6606dc37487db0c7608320ffc24503aa15247b882a906c209f41928929224221fc38a8445088e122434a83cb0e8103b628480a5021202c400780bd01da03f42668119064a13d40ff8945013e352a0ffc0bd01fa0c2c2fb8d4481db0afc26684f501ca07fc076854301ca07fc1508539123616044e642bf8a86133408c82be860f03f41c084f503d613740ee850b20f2119c43942bf93ba22d404f80fd052a02fc05e824f1a9e14c428a40a5801e13d428483610162042415f838101fa40843d887a7014a09f418f82a9060e03940b2826d03aa1632183c62501ca3ff413882a8814b003c05881090a120afc1c090210f621e9c07e84f5014a073c3a940a58212003c26681190a120afc312800f01fa13d40588109017a352c052809f060e1da44b142bf81ca23648f4839c856f04044d787691609091613e8325225e0e0c1b0807b22621c2443f40ed8db20c941b090b901da2a2415b834705020e8c1f390e30af61c2c39c41ff84da22b41a4903e801f06040078654834719445d1415f977a1d7c5dd414793ea)) (q (ReplayFast.packedGroup 6 0x220a1c76115a904ee0038ace8043001c010412f800e25340108aa882571d845dd41299fa61bba08ac76513d9039600380e48213001c0ad40f9849a0de4795906881e3001c00440e582d2281a06fc007173102c60dc8369067205c40f740638662018c7f18189031600344f485ab032d018e13481b907120fbc198818b10ce1c440f84011931e0c92007c1b904ce0ab2003c561000e00440078c01054e45342ed8ab0801f14bc0088007001e077a008c00f01f2045432981150256476406f8553000e02c47318ddf0d9e042423d8ac1140a018c29680e509f62a8c008861f0ad20c8c384818b10ba216c17b879b0f4e03c473984f702510426084800715a102c606f8007016211f43d987db013e04ac08a810904e247740978a01047e2a7a097c55308f62282095c109000e202208ac109000e0b92084c625001e042407cc15101f1042600380e50e5e04fc0848a0502c6130c18084f501fa1ec43d381d30251042609f80df000e1cbc08480b104d623a418087b30f36095455d84690142033a084c55301ca037c121847d013e1ecc3ed83650a92228411f8109072a037c23480070e5e2be436a8a9a821303f427a847d0f621e9c08440f9800e268a06fc939000f037c00380f9161e09e207cc0070ac2037c1538c0101f21dbc4a8847b06e6398c79b86b5022a2c9a089c311180503e607c800701be30040728561054e12940e2828902f60dcc79b811309f607140ee4113800e2eda07cc0df000e074206fc0f9022603947fe8151131a044c07c80df01ca3ff449291d91456001c2a9887d042d045618980e309f607fc09741138226045414480f901be476433a80790581045606f80f902a20d6c73186b523b2001c08a895913a205a418980e3025e443c149411581f2398c35a80df000e04541918b0511aa1b740ea4115862605a4089828901f207141998007116609c40fd813a8227039406f80f923b225bc071852d1cc61ad417c83130fce20ec3d591c712e6054448d84e909fa25144a9832303c504261778437025103e6003884b000e0c4c45a80e50aa603e421584c300f6025c27a80fd01c2045409583810f1503e600388b50f8a0d9400388b504aa154c06f80f90646044c8b380a1052903e6144800701ca15240e2836d02d20c4c45a829f009a03e414a40df800e042406f413b9ca6010c0308051009a3d1402985011c4a355c6ed8e4f014204ea084c00702ca03947fe84c70dfa09541b385470eaa1ad408487690cea01e416280e105f21f943cd82af17450426003816501ca3ff426381690dfa0954189828906662f6c2818e5300d2050c0848046828710341d08110827703ec2ba40df82a20e72003c52f000d02d659a913d15b900e604085be800f001c1068143000e04ec16b84690aa2085a003c0b5007209ac1c2828906ca037c1ca84c3000e15241b680690be21224183869f0e8e1bcc39b86ab06a6089c0ae85670b5d037e072803904d6054405a836523b601a40a1815f0db6182c0cc852d0a620a8406f8af2833313d406e88ed0f4e216c2a781f90ad22e24417841901be272a0afc96f123613a44a240b58286057c296890d13ea038c5fe87a710b602d20a1c1430ac2065412780e4828700e40a1833d01c9050e01c826b03320e540038143007206641ca825104d615140a888d9034602847c5836505120db40b48255077a3552128c00704d624340a1c14300d106660728199049f0e9c03441f988d213d42a7824f0ad217e44d841998332054446c81a301fa13d40fc9188833300e4135815106ca243448d91db01fa25140cc8f7311a9050e18386c7219d02d62d881a2807300e413980b515e2094205ac2730ca6050c182824d06f209cc26180390ac2065407281d709ea1ffc400879b10a202d4106813b0a5a16c2182c2730ca609cc01c84c309ea050c1068b430a622dcc2bc42ff85fe0c12139c03904e614bc1284273807209cc297861084e709cc1a6852f06f2050c121803901ca075c3ff88010f36214405a813b0a5a13ec2d8820c816b0e9c05a8477019e028c106434d8a5e00e40a1824304e62d0c298834d02762c7427d857902850d365a1853101ca0e9c05a834d16390e9e2f88489077e1274207805308da3f2c20b8b1e869b14042bc42738072158429781948073039401c83ad13f6054401c83ad23d226642a9828906ca15241b68273028605a41a683a700d20a7c027848907be011c27384690dd21dc4526434d80d202f424486d5000100e61b2828904da18bc03d903f1172166c01c834d06920e8c5f2869911922e4a1d6c15105120d942a4836d02860eb44c68553114211a451243ad82d201a405e8489008e17dc2b38d5e874f05a403480bd091200021b6d0191a8204f20a1c14301c906b62fe8980828712b40a14199833223b20a1c2d702a2050a0ccc0e509f60db42a0896e828724c448d81990f623cf43d3885701ca0e0448682d70a920db40d6845902860e9c1ca86d5128a0c0c07d812c874f24342f8854906da0b5c1b28b91099a03f41d380e101c604f44b78093011a12741df801f218a0f848f343a7862604aa0d6cb91035a15a21b6c90d0a0213ec27a895312de0e5424490cf077e39b4363865b043506b62988982828706b44a940cd819a34e40a143618146361219bc04f022d0cd60519128866309a42fd430f86aa) (q (ReplayFast.packedGroup 6 0x1d4162855f055a220c7318ba706e6152c0a2802b00e2089409440718e8a01c48d28667093e10ea038c7450dc201c20a2c3730e8a077c0a284330969077e1fc81dc80eb00844418e6300d23fcc2af83730a961d1402180ef03be39b482a8075200613920efc0ef097e12ec80184e280eb157c24c8b250a52139435b814d00ea0d4a087c35b01460c12020c159055a043c02041cf81c60e1a020c1d30a1a0dcc2a587bb00420c9c14f8fab00a602cc6fb8ec30e0a1354020410f8136152c1b981cf071a465c087829e83a7097c0ef41cf8a1a074c0108333064e13bc14781ff0146073c886836681670dcc79b84ad0f0a02ca1f9c15107e50bae040815108f506160c28151058106163e082a1093a0a4c0108185027506d604f80a1064901f61bf813105d606d403e44a181fa04044d340e9894203a457045b38afe19b22d8c7bf1c85070611881c1046916be18985ae839b0c4c23b41c7838e07322d7c31d086916ae07184f117f916662a7814e890b10947c790af0909163624685f1081e1cfc7c191c08b0317fc79a86568af325f44a887651305142e285898087930f245d48da50246372a2bac24b16150936132824d1521142e4be876b12a114062db85bb0b7a3aca0fac7551ece07d4319437985ae0de413943ff86de46e21fec50b09da091c28043f987f23b8c77283ff1dcd0fe61fc8ef507f63bfa1fcc3fd07f23bda2b4c55b180d159e880818b064d1596782819f1d5111f623e8b3c8ac32e3442042b9857209f4196455397d23bca2a8c4d309aa387a2a7c33f2285151e07e8b2e8a870c6418e830b15b513f67748ef9084a348a250c0e901f626f223ec61314bd11a60f38b3087270ddc1c940ef8932128407743ad8ed62d6a166c2cd22790c066ea8be0856313c415842f58ab21dc2158c31101c60eea143c27304d601ba122c021052504367c0810c838703f408089ac82bb122c35040d9869e000c158406f81e20a4a00ac3650a963d9c30c875523d21d1400a82c507324574037835302ba0c8c681401586ca152c7b386190eaa1d141cc80d9002a0c8c8ec8ff305e900561b2854b1ece18643a2839901b20e840ae81c3001a0054077415d87420e641b2854b0eaa3d9c2d381f50dca00561b2854b1ece18640a891d90eee055c14980bd06560ccc0ab91e90a961d140a8836500860a7c03481cf1e8a00e400a80530bce09240e18a81201a027c0ae84e708fa13e4238403980860084366811d058a03bc19983650a960a7c42f828701e23d9c3aa86190d36091427e828100720ce2147c4fd11660a02143c54b06ca03c40048f670eaa47a45d38693023a0a7c03482c500a60edc207418f8042152c0a882c10276063c189804310be0024199815f02d20a1c05080de850f355c1d08d54831f098c1248255055a09cc0c7815e839f010c3764185910203ec1498fc90f621e9c0e784691f921ec43f787af0fc20c0c07d837f0a9606148ec80f100121bc41d685e5051d061613d80fb06fe0c0c7e487b10fde0b1c3b8832b030a1c5c180828701e111a607d837f0606038c288434d86ce0c0c177412f869a0c6c18b812e869b11a4188843500420d3418d84ec8a83168c2d486a08a73095c2fa45318682371a22dcf3d0eae0f821e7c40b00620f3a003c00708b510be003842e8993001c264452f800e1af2019c007006514b600390e88a4f001c57a4519800e470a28ac007233d143600389ce8a17001c8424509800e435a012c0070049141e0038f988a07001c49f4501800e24b227ec00713ed13ee003899488ff001c23f44f5800e2de2276c007129913a60038b60890b001c24244c7800e141a261c007149d12ce0038a9c895f001c57144a5800e2b62251c00715f512760038afe8927001c4b54483800e2da2240c007176111f600389d888f7001c4df4477800e2672238c00713c511be003891888db001c5884469800e2cca230c00713fd11460038ab4888f001c49b4437800e2aa221ac007159510ae0038acc8833001c4904417800e281a1f9c00713110f860038a1e87bf001c50d43c7800e283a1d6c007144d0e760038b968703001c4734367800e2ba21adc00716310d46003895e869b001c4ba4339800e29a2192c00714dd0c160038a568603001c54342f9800e271a177c00715710b9600389e485af001c59b42c1800e279a156c00717a10a9e0038b7a8543001c5eb4295800e2f52149c00712ed09ce0038a8a84a3374c6e4819f1b71093e127825104e6067c70584d51ddd09e686283df081d09ce74f84d51be1094677f819f1d45093e729893d1c9d05c627c871f1e3905960b8816382ca058a125cb5b0ec22d72121c1b923623d4211bc351046d090627f8830847f167c73d42178e8e1d242c5420d86320c2c49d41cb8496091c4a741c98a7a2152011c33f0045071e11e81c70392072c67e415f800e28da04cc15f0b322ce2038c4b500e202620ffc0070f7a283a0e9c1d3000e22620fcc0070905078e00391d283bf001c5078255129907760038b5083a7001c4a68921048224b20ddc36f037624040f741d1a0be162a0d1c97b13dd06662a58009800e00220cbc16902b5062e37a86b282e32f7c5a0876517b50526050814882cb1d843ae8b3c82c72d0c3b58bdc82bf099412c8a3882b74294411861a8253152c7318ddf1cee10d409440098902) (ReplayFast.packedGroup 6 0x1a41d082eb051207341d385af09120a1c04f80650d2204cc5ca42eb848a04ea0e6c157039a0914189813a839b055c122826d02a207340fc826b08aa0d9414383a108c60bac05e809f023a3382175c26d01020f820e6c26b04da11540a8836502ae0a1c1d0846307c2055c1368245010611540408157050e09b40a882450742073404f826b023a02f466f41cd87e60bac0e68083023a33f2231c245014602f445f83f3039a07e444b8d570fa60b9222ac157054d111e3a0873f08661a7a21fc88d20fe02542ff84330fb110ee0308f4510be241a1abc3570a5510d6256818688671a9c239442d8ba2214a011c34921ee008a213c9410469108e6948d3109aa33c2210ccf51a5a1354699441989ae33ba208cd1b19da135468c41cb84b2072c493418586920cfc0c243eb87d6178a200c3eb08fd0ee61f583b887f70fac26343db87d60f6a1ecc3eb07b10f561f583d487af0fac1eb414588ca05121fcc46302890f3e2828144866711e40a2411386aa044a182c3330609062e7c6818a868b3e542d8404184d201020a3c489028d08261348208863f0fec24241cb8492072a123c247063d08fe341823e81b30d1406c437d8b460f3a0fec37d03f90e1e1aa838683670d1c0d94209871208221ddc2170fe10eb65c08761170500ee2d1803a873f1eec8ec839486bf35f43408d4286a31bcc56240b7816e13542698e028667154470e84d91e5d0c3e6fc80b709ae3b4a185c1b906c60e141a943059c2a3c6426b8f1e84b3097c12c42b5856a0b3612a825f14290ad68c389508563126483a8528855b159472c425984c6092452c424b8ed6151c4db420b884e40120c5d081211208c2042c4dd06420a3c5e2818b0109081e27c84f1164508061c688692145077625183030869076e69280c71df9061e4c189810ec2254202ec05d1c9905e627e8d1f08463482097c245066612b4059812f05260a9c0af8081065e33f4054c169027501960328051009a002c6c28679055a09b40bc821080cb014c0278051009a002c7778d891d4a019411e80a902b20a1c10582071e0a076c32c826d0d1a3bdc0348187089a0fac04f850683b703c41a8839f08dd061e0bc81f91ca901960268d89009e3b2402880a900ca3bdc062844d06a102a6705802102b211bc10280fb0a0501960268d8900a23a9476482010b8e013c705803f001601a41f584091dfe3b9c054881310363d943e181870bbe14b44528f071a0e373c3c280ef00c905161af8b0b04962d1c158837b028a076c22c895316960964040914683b70ad45ae81db03ba092c5a383f1169a14cc158814512a602046ef860b059a2d2a125c2b516ba092c2568b568497051415a8b5d03ba0eb46ea824b15650ad615a876516ad0ad60ed81dd0ab60ac40a2903916962d1c29b861512a6020416642b1861e07720a2c2b51372254c50b82b116ae1d940a28ffd16b90ac65a581dd03b6156c1c78a171b6215d481c8b4716ba0d64266813112a6028489e85590826117c3d98f3d0f6e0ac43c187f908aa0f4c270839323f10ad60a981dc8497054c4dc8953085a2d2a0edc1dd061e092c0ed8e6916ba0d7c1828b0a8563077424a851d0b2e40e45a341db969e07745a6835f1616076c55982b1061d076e5a7824b169a0c2c5ae835f16160d6429a8deb092e13c40ee853f06d6076c13e832102a626e43b281310aae46545ab87af106a224c3f98411077603843c982b5183e1ad40b784b10c1610845a3848b087d0eee27883190775076e27881dd061e2b7c0ed919486bf055c0ee430b83ba054c6ea89b915660ac4185424b83ba092c185c1571615092e185824a861f054c4dc430b96b62d3c0ee815313720dec18d8401232a038479e87f912a640dc50b8db100f605145ab430586f60d643a5839520423cf43fc909512a50a3e28b90b684a7156c46f40b384a61d2c32c80b3006e37540ab832684a71d2c32c80b3006e36c46ea82531bbe1bc4441868f0e7e1764315425381661d2c32c80370ad212b4129858d00d1094e36184bb00d21d0436888d0837f0c2c54c40b39bbe06fc1b9862d0166152c14f422599c6337426a8ce483c70c64189843683bf126c86240259b4a36a46d58da7004a34ea0a2c1450eca2d720a2c14504ca19641c783ad1baa2acc1aa83110a561eec2488568839f1d9456841b580d2210c6298790834701840348053081d06660d2888f0b8a3a520c2cdad0045051632c80f0828707e405082ef02d20f8202cc0591c9904a60a181290345050e0a28aa70256050c35f8aa706f6061479e87f9061d061685f8ba0825704ac5dc414382860514553414382862b4a0a2c1570a5d04a60aa852e82130d641af83c681cb11b41aa845080eb03942594071836a13ec05182f880830b2c3878bea806f0ab40c282a1006e3dfc03884ed229a398c57881e30d6a0102038c4ed15e2094c20c404189da140c1bb8f7f229a39a42238075092500de1508185006e010416b80710a2a12740eb87ff0f361fec3f08e630d6a23dc07082c500f20322038c0210275010615081850332074a01bc2a1055a2bc4150818500820ab45d38e6302b2008444180710de212b473483270a1a00da03ac27b039d00de01b873f0bae0fe43c081dc80e30ab40108333174e04bc194807102121c1472d8f0900861bb40cf8eaa80e30ab40108329025e))))) (q (q (q (ReplayFast.packedGroup 6 0x7a006c00d07fa074c0dc80770242056203bc107001a074c1fe823d10be06e400580f706de07ba006c069047a1b345d787bb22e601dc030906f001a00c40ed807f213202e41c68111004e06e40588467064e06641fb82870cde25042fd41118be222c4446407f975e01dc83781db20e203dc03086cd22e604447d383ff118a0c9c03f4111847a15740a7833f06920e340f7891c80ef1b345d791730f7601a411e800b009a014c0918327065a06fc0528733051e22f47ff856d0aba40d41e880770156031c1128f53012e05cc01340ab8222365a03bc23d015601dc09b41bf837603140c6c18d057e135c2698e10837706fc0dd84d709b236420ddd00b1a8d048e0288053009a1b345d791730f7601a411e81bb00fe048c12c82350372250409080d7020603f47c441bb975e1eec2a18705037636340628efc83b7150c19687bb0e0a06ec0ed41bf9b2a367c26a8d508377097c16141238be2223483f873f05960ba4219411f8246047c0998d3e80ff01a411e891d00fe009a0dac38d2146053a0ccc25f012b0c4c0df407f816622342f8907f0c3a025432490931f06064410d807e8207097c0814137930a028412f82551415048611e838d22d904466c784d51a91035e12f80d70142040e13189b481af098c58d40ab84be263a017c29502761aec150402b805600bc29840738d5e1c02022c263049209544fc402784be098c12a8a10803f097c16b40139c8201a42458013004e102c2018e431c7a16ec00f8073057a011406b80ab1bb206d41708e231c96012c1ed88171092213c1fd9201094e1a943568e488157035c0228069004e100c71e840b1c8616ec009848b008e39040558121102e20646d7884910de0edc1fd8e49094e16441cd83eb0b5219c47224045808a01a4013841d080638f42058e430062122c0238dd90092040c019844d0925040e03480270816390c245841e80e7009c0188e4100e636bc0908d1681af01a4013840b022101ce00f8069004e102c7218e4100e61c8c38c8e4920c2392a039c01f004e00c40348403132201cc06b804f1f3a3de4801855f0e0605442a283c5096e0ac4594832881af01cc0348027080638f42058e430b76004c24580471c823764055881710920fec25387ce80e7007c0348027080638f42058e430b76122c0238e41055639242c880451bb202ac40c886f0cf20faa022cfb5004d007e0348027080638f42058e430b7600c40098e411c72048c39681251bb236bc18f804f102e21241fd84a72006007c7bc802982a6091200fce39005239040928daf0246376406b802700d2102c721872d0026100c71e85bb063e205c42483fb094e04dc09a804f006206ec8018133109e007c1da848b008e0af413e82b30b5a0edc20e909f08c617fc2168e4b24021a8c3898198805339040928daf0246376406b802700d2100c71e81350062013c00f8991009601147118d55029601cc1718f78804f01a40148027080e0442013c0291c7a009c72085c30b8e392c71187f721c9009e034848b1c7a00a471d80471c82040c67d8027084a0ee46ec834501550ee671d848b008e33ec2128027005201a4720831f068b204c7b284ff07710c7e009848b008e01a41ea83db089a112c0258d551c8e388c1168f92820700ac0818d16805338ec00980691c8200a467d8c0b1c7a0c7c1a2881710920fec255856e868b004c245804700d2390405583d51bb211344ab8d54863f00a467d8c0b1c7a00ac2e386ed1c4500a671d80130916011c0348e41004e109418f8d55009a00a425590711b5d00a601483fa863f122c023842500f2004c0349025063e0d1471e840708c90d16022844d08020f5a18fc48b008e01a41f6831f1c7a101c7214029908e0ee2009c45b0916004c71c80291bb206d471184cd000211ec1a28e3d0b820164723445b8052376403480131c72122c2668001080638f42378fe0868b11fc24584cd0002011c0348e3b068a33ec23d8e3d080e01642428e42868b122c266845a805301a472084d51c7a101c20190cb0916133445d401389161334000804700d2390423d8e3d080e100c02c8e431c76391c1a2872d024a16dc0148daf19f6004c6ec88bd219511ee24584cd000211ec720448b9c8201a42068e43091638e40d28e23024a22246d7449390be3552245c069080a38f42068493022201a42028e3d093636bc01686ed1c46012c2068e430b760f6c40b8849081238ec2458e40893701a42068e43080a38f42048e3b1c8212ac402880d1092044424983fa89170fec25384a90915124e72084cd09aa124c237ce4109a613542378e4a89273eac6ec448b9c920aac3e74485868a00a223fc4f91c8111ee26a8fad1bb111e681683da88e70a3c044446f85c23762232c6791c85118e3df8e47089600ca22dc1070001115622f845d12f910067f4840086db1dac58a42878b960a1c77684d91e010a1e26a855284db05144be426b979622a459741ed877a45b204fc09f02ae0a4a0e6c1190cc2401c2c740c98b8a43840f687e8813f055c032c2eb050e0734136823d02a215241b28065027a01e413584c9013e05a4064845b0f2909ae13682eb02a207342a4836507420a241b6826b062602f422a406585d60a243e7806907420bac14481cd074e16bc13683650a920db40a8826b017a01940fc845580e2355a032c15120e2) (ReplayFast.packedGroup 6 0x1dc0f1802f05220de400a90eb01ad00be40a80a9008d00ae0368292804f0a840138480802b02e406f400782a6066432c8151064e0a4c03b81e3005e01a40158039002a024417f87f90ffe1fac3e4803705264264860800709d20cd419c400786ee09ec22f8761000e0e0419282c9058e06bc0d88d6d0b7203fc07a816b02da0fac04e80348073078c1938039005e43044578272805705440a9804b08da078c1498077064e0664015802f08a20bfc3fd87e104f6039432c803700ea0f7c0b481d5051a1ad435f80e10756120a03ac38d02a600ac2af829303320544193807703c60dbc13481b918da080436680f28097054c0a881e3052601dc1938199005e196401b804b00720a4c03b81e31d8a09a4084815b0726032c3ff402f8072196401b8293095e0d9c22f8ec500fa00bc1348825082e01d43ea861a80fb0d9c14984c321320d82015c1530526066432c80370e960544193807703c6060401c802b00fa142406b87ff0f36040425783672152130a080c039052604040368fab1c0d01f6252810f012204046c2814b1c0d00ae01c8659006e0544149807703c601f4015826902b501f632c80370e961d0c28a80d70ff21fec3fe881f0f4e00bc10982a70276037c03685370bc2104c2aa8c8509a100be32c8037095e0d9c03e845f005d06660a9806e812b0c6404a415b878e07fc1ad815b08d9065e00980a98152057a0c2cbd312a1060e0e5826112f905e615c832e82eb0c6c1ab417386aa14aa0b3c3e921020bca0a1c3590a560c440e74115822a27ca0a0c57b0bde0b3a09bc74f177504be4f8876b136d04a627e820b02f1048e00790d882430c5c0ee411183720e242b9831482070cfc83640a39cf208ea04dc44b089a362a048c46d08be0d6a036c2a70097117c06f4039801e123a017c2691d890056177845f08a1003e24682450136027c0078015070a06e404886850ac5005604d8151091a0a4c22c82c101be233c139400f813605442468245009616bc244809f001e0a4c22c803900e202f46ba801504e600bc1ce82e5117e13d201cc459091a1224149800f013609140a8804b013e00e40418013028600be3a580cf0f2e00bc153858702bd00e614981fb00720a82025c48d048a0a4c04d809f001e116432c870d0be20544474804b0146020c009814303f201d4067837f01f6455a025c29300e202f46bf8409080a40748608d771afa35e46a18d6b00da13542dd804b08f1028e0a880910d0a040a04dc48d001e0b5c1498459048a078c0518111024206e45788159071a0a4428a80d70ffe1e6c067809b22d904862468489024204740974121891a1224149800f048a0412088c48d048a122400780a304d2220c149810582be0a84153813b032e037a065c2930f3603440af8081054d028e2468159091a091424481e3001e0b5c051888306f2037c06b80cb054d035e0eb839706b210aa065c2930ffe1e6c05cd0a904e5028e24680df091212341498245001e0b5c22c80cb067202e4051912a81971234149800f08b2101484c80cb014609ca065c24503c60a4c0678c051aea35f46bc879f064e0cbc8c680b30f7615542678597054100ae1c68293086e0c4c63680cb06de0a440dc916d06a600ac42f40cb886e0f1c04188b281731144123833880fb0d9c25790a5082d018e38881d0801f003c24680d6801f003c05c848d0526032c11e8291003f0e241b781b900c5003e24682450cb200dc05c82930912116400f800f00fa0d9c2578413020a130c0488d53082d04162468249052501f600f8151091a091432c803701720a4c244807d05de114423b8b350f5e207c852846101220924140409182a204da03ec48d0172196401b801f02a2003c03e8293060609ec1ae8245022203ec59a837f0f5e1ec43f087ef2356066c163407d89121234181827b0cb200dc1ae800f003e05441228743047a13a417c8121064a14dc1c2807d0fbe22448d591bf1bc2059c30583e1012207ca007c01f02a212341228659006e02e41498123020a0be40908325070a003c12a83e08247054424680b90526092412a84c3026e105a082c105091a0baa082c01f02a2123432c80370e9602e4091839505260c0c13d824502220284082818304aa057c30b842e82230a4c0888129026f0e140074123891a0a4c1818659006e1aec35a801f0e9602e411e81230be21a6439b86e90e560bd4094c25507e5048e35a8151091a091414984710252156407d837f0756038428841218e860d9c177834d04f60d740fe40b9891a0a4c05c80ca8223092427d40cb849209ca05cc0b9003e1a14320848d0526122411e8459048a032c474825502be040e0ba809186ca166c0dc8091061607c40bf81b30afe083a065c23d01ae05d42cd8079058209141c2823d06ca0e8c149832b07ea026c44080cb01be0a9c8d4879481af0a4c12a815e8173054400fc48d003e0a4a058c3890372441a03fc55b23bd009e2d5917105510036034800d003e123412c8027037208f403f80b10aba06d2058c0b100f201fc034800d003e123412c80270372116411e810301ae45b406583750f2a3cf40a080b501f62bba058c07f00d2003400f848d04b2009c0dc823d01620dbc843916d005a0612058c069001a007c2468259004e06e4243823d06d21dec29f89691cc6090c12b916b046901fe1de807782a6)) (q (ReplayFast.packedGroup 6 0x11cc22c806d012a13ac32e82ac80db25f45828ad101a21e543cd87eb0ffe1c8417f89b480bf001c1b7908702a614fc873807b0ab6000c02a8013004206e411a823107620d1c1a585dd0a52014c4c9849f09ce3d641938069000e11cc206848d1eb6023a02ac00702a64072009c0070006054c0098055000e010c80e806100a60dc40444055800e010c010832913a6054c030805300771eec08c8705050d00ae0d684cb1c1d004e00381c90b06377c7348db1000600841b7815300560c9c03487cf0bd2004c843873f03d2109a015c0431cd2013414d40038006010c003802b000639a46ef823906de0c04517908703d202c2015c007000608e41c481b9120a0dbc015803b210e240402a88f310ed00ee115802b800e000c1c4836f037214fc01583ff01d607d2015c0070006008419782f703720e241b7853f10be1a2411d4003800e0e241b781b90006421c0158269020e08c2015c02102ca001c001836f210e022c29f83ff0056168455786fb00a6139a015c00706de000c03d908700f206e41c4802102a61eec02f806f211608f4134857900da00ac01d845f06260c64552406f897a08fc119405f800e00843dd836f0a7e000c03d908700f20ffc0a98f4500c2217c0588053047a09a40f0805f00da1164000806f00e20c4c01d407195a211d44cd406f81fa00ec17e802680db03443ca8f3d00ca46248ca8b1c80cb04544db405f800e000c29f83ff00c202c413480210af100ee015845f08ea2b4458d8173139100ae5bf846b16ca26ec0a18b0c800700b41c4836f000601bc032800303720e241b783ef01ce017c015813303ee00ec31a823f10be08ea015c0650006017c39f87410df212fc25c821b034604cc00381b907120dbc1f7853f005607dc2b586231e41017e5f18cd70e8100ee00383890df20bdc39d873f097217242e6807f0145009e12781ab033a37d2001c00703720dbc00180650222403401d805f0a7e04cc104806d004e14742b584c10e6a068a036cc5117c61cda013c00711160dbc29f81f71e4212e439b840d0a71000e003803b00be0e241b781b90a7e14941a780030f9e13040998209004e01b201dc0650ae2017c1c4836f037201c43a4803b0e1216a403b403b86de0fbc3a4803b076e1cda01dcae7007501c6032857100be06e41c4836f07de0084806807100fa1c442d48e7b09e608ea03ec1b906de15c403bc13303ed01c61db836f0af60f3441b825702660e4202fc06503720e241b783ef012e01c40fb86350df201dc02f83bf00d101de0889003069e23aa02fc1b907120dbc1f7809703ee18d437c805f069e08ac475405f800e0dbc04b81f70a7e01dc39a84b90346001c29f843100bd01de00384db090e01a2038c007012e0dbc29f800318a215c43bc91f5022101be0889003069e0bc2036c1b91b5a3d42032c02103720e241b783ef02660594015c3310e1e18a4465402182ae001a00fc6bf1129004e0578b3e800f0a4c003815f00560084037806501520954009400780de0084003806900f6164c3e74007804a01bc0158065000e005403b801f00e209cc124806d1af5007e1c18363003e06e41fa864b07de1d42012c0150779001e0158021004a0cac003807d101e01bc015806504e602f403882491ae90096037802b00ca0544012808d0c521cac034800f0be21cfc34f87370732024441f8b8a812316143a386ab17250236015806f00ca0232012c02b00de0194012808d80d200de0078202804b00ac0a882c100de00ac0a88527023201a4007802100ca42841b18091000217c4317860b03020234837813300a6009428c90210f5e224c09d806f0cb200dc1ae828b02de14dc153408d8302155c037802b00ca0544293860b0cb200dc1b1802100460e8c17e85190a22038409e8545011902467e8810703dd023609d882f0901020e45e873e80fb04840ee830d096501de017806e80eb055c0c7404b9bf619e46ff4047875a2c5201cc2e9088d00d63b5897c805f003c03440138106004a015c01502b100a625c80da804f07dc2d38468802b054c003c245002a041c0a88153000e00a40158027002a024c046826f005e0e3408383a8802b0054015c153000e05441498077004e00a444f8196802b05440a9802b058a06540a88153000e00ac162802904ee01a41d380150a92009c09e833f006a1a443138039231a00be44f80a9000100560a880070a92054c0138069005200ac162813d06820cfc01a814b10be20cc84c8415002a09dc348821d0c4e06541d3802f00730c9c047401582a600ac0a882c5032a05440a98007004e0a4c03b806910be20cc2918549078600ac84c814b027a0d0c19f8039002a103a01cc18b07923c441934035815a0f0c6dd80351e8a053a01ac0ad0786217a017c70905f500ae3e78151000e054c0cc84ad00d20e9c0ca4029804e054c0038097005202b4317806e8053001c013806900f6025c2b883c3077e400c7cf8199067a18bc46080bb0b31009e0348153001e01ba004c0b7061d001e0148007001246340a98151052601dc84c885f008603c41488104802b17c40374009802a0024034401582a60a9a004c151002a0cbc0a9829303c601bc00781950276152c1b9800902be379c0b480810002041c67e401582a604ec0a982a70302001c0a9819900d200ac0a882930166009c00782d702a2) (q (ReplayFast.packedGroup 6 0x1c404890ed07ee161437c9081106e19cc37340918122068a047c08b21f900e600985f10166003c06f8093028e147c01c4085802617c4059800f00aa03d403883950a3e023c0a38039918220cc01c8085106e1b9c2c28285014a0e2437690cc81770e2402a84450d2e04e410c83ee814b09bc1f140858dea1be438480ad019100e602a807111820c84042826f0071023e007805501ea004c2f880b31686023c58a800f00aa01c42a680150a6e26dc5938b1d156204c424b84f10826038c15b408f8642057203ec3590a56246a02ccfa700e1012601089508027004c00780cb0166015400a802101ea01c41ca851f0a9a2544287898306b2251448d83091f9214ac3d7823d112600dc30580490dd220dc35a816f0a6e14d44ad801912dd01263b881eb127240d44b74013801e004c020c05501e9004e00980490be202cc386800f0cb20e5402080a5117a016420e8093077e0f0c03e82690b8a217c20180610dda000401f808f017636ec34380c100661404062403382a6030c6c980331a9903162ca83eb033e21ac40880c51ade030c75640c583420f62060c421033e345468984d519d502ee1b581331ea62dbc34b86af0e1d023e05980ed011d01f6049807f0be2003c02088bd01660e5401b8123087a019c114822f03d9019e033840300fa108c062822480fb030406380aa80cf100c0c9841101860d7a02cc5f1001e01240098041117a0294065805900ce1874876903507a1019e02c85f1001e01240098041117a029406580b304d2006c84987a1042e1c2c8768f4f01220f4434b84c504460864151401b8c96006a02cc5f1001e01240098041014a02cc02c826901da41fc849887b003501662f8800f016600dc17480030c7d01062f8800f106e1cfc03e85ad008243b404880710a3e01648d28577043603b41744059808220dc2d685f10e7e02cc1ca800f015a1b2405d843d01da048c07b8059031a0024063811b027a019c695413d89a6106208dccf71a6e135469740f7880606fc00440ed813e0c9a05dc5f1027a0c9a056c6cb01d901062f8873f106e02cc00785850c96010409486971e6a0c9c049843d054a2d1403f829680fb17c4059800f081e4314029806f0b0a1a5c020906f1e6a024c28f808c802701242f8800f0026046c08c807f012602e403e8837234a068a03ec0a502d222f2009c5f1001e004c1f490c88027003c06585f10e7e20dc00983dd203a01f41c6832703220a9414c90528093012407b80bb015905a608d8119012201fc03841618be2003c5618122817720dc2d6800f019602cc2018031002602441ca807100fe046405e81bf0012027c0b040ad809217c4007840f00a602ec2e9812920de41c40568326829b16547ef87b907d502ee2f8800f081e014c07b883700920f8c7b7809f01ea02ec7d3826f064e05346f786d705320eea07bc5f1001e05a407a86f707c6027c7d3816b081e09e483783e901ee426413791970e56153a0b5c1690dee17c4007816b0afa16a446d416b82d2037c007802d073505a62f8800f014a22f40b4807f012602e41cd4169a066048c00785f1025222f405280491f4e01c40b0c0cb04de0c9c4609035073501262f8800f20fe1cfc02a80f500e2029481988bd007204a409d826e8067012426a86770066366a09dc6970252230409d81e7076e02520afc5ad012222947dc83e7088a15da0aed07f0e7e1be40ef415b88be061a0acc7050ba21c0435782f082af03c45cf815701e31154078895a82af259c23a8b6682ab1bec05d40e782aa11545cf815508aa11d44b287650042039a0aacb7f12b611ac5b341539e463c5426a8e1882a3070c57b80fb13b5052e13580fd00c9050e034840b0bd218d4051413d813e02da09dcc5504e904a604f869e824304a450e411587120702088c7450a51043e0268f66821b08142b841098eca2e92082c03d0203110428f807081ff265c4be40ed8b161c3c07640f396fe03cc5c140f5811601c2079c765162903c62358b7e81d70fe413640e781ce256c5bf846b1619039e073897d08ba2522073c47508be2c6a064c26f05d1001e064800681cb10fc00340898112001a042c085000d037e5c2800681b71fa400340d785a2001a068c885000d032e14780068177094c00340b99116001a05bc15d000d02c66038006815f072400340ad918a001a054c4df000d028e8f58006813b47c40034095a10e001a049d039000d02467ff8006811b3dac003408b8ab6001a03fc55d000d01f60aa800680ef121c00340718ada001a02fc56b000d015629f8006809b14f4003403d8a76001a016c3f1000d008e003853b0b920432009c161000d000e003853f06de0a7c02880070026000c010836f02a614fc02a802d004609a414f800b009a014c04a832700d21eec1438941014a05fc06e8e05000e0a1c7068e091a8a13c4229824f007a102c2d2828f1c0e13043348b868047001c010802d0f76000c02a836f0372054c29f832700d20a7c0f6804d00a6008c11a805f02660f24006820d050e25042e885f1212501be0298e4c80db06fc0c6867d12f9017e4e9803a805b001c00180550a7e156c02f802d01de138c221856c80bf001c001805500420dbc0dc8153210e01e402f823d04d2078483781e900d2014c04484e70a461ac424f822320be01b45738a8480db001c27386e9064e) (ReplayFast.packedGroup 6 0x26c5788187019e1e543cd8f3d0ffe3cc404a89b6813724741378d7a811f2dcc0c2404b811600bc02c40418082055400a804106461eec034800f06420bf41de808f0296019404d80e71a9217dc04f800304ee012a04fc11b12f9023e3668e690086377c47781a31ea60b12020c02116d6032c034800f05fa01041ca808f0042026c04f9035064d027e034800f012213c40738e16813715e406580d10a3e01fc00c8065012213c470b8e1d00f619e408d408f872a005406e408d8dce0ecc0884087805e005402c402d86322d0200fc0b3005a3bac00f8efa805b026c0168ef080fb13c427c812b040d01ee3cc8f3080ef2e7c3b58b1c80e30ccc0758b9a808b04bc4f6400984ee0b34004403b8a860cb401d403d80ee04ea011c0150045009e077911d1135008e03d8027008a1b3419b8023213201a4007808d007a358c04740458f7647a41ca403d80d2041c0138045004600f403880ef1182226a022c107010e01f2013c023020e027c013802104ea03b4056402780f601a40468107013e103c1df83f700461b3484c86ed12fa03fc19b80a3017e009c02280c31ffa09241ca8a7914e202ac2788676804f0fdc207827504e20e8407b8ffd0e820e540af8026814701ec3668337004603fc04f8069011a041c1fb86ed2132103c05180c304ea09c41d08ffd072a06ec013810d0e09030e6be8d431af22a040a884d50ae208143dd40458b8a011454040ad817e035a051c02101d9027e0438107007a040404f802300f6394404b8271014600840998fcf01da0f22051ce51004602340c082710042035204fc087020e048203ec00f0bce17b4091407b811604a2011c107007a03d4011406d820e021c03680da80470054011405789b2015c2268d8c806303747024023804601a40838031010e008403680f701b501b625e80a28063008c3668337006201a4083808d081e0fdc376806d04ce1714013818080db023401180310d9a0cdc0838069081e0fdc37683c10f76009c7e683e701e501ae134809f0b8a009c3dd4063806603140cf84f903423aba018c10700460e8417e86cd00d208f4046803d01a203d428f852100fe1eec19b88330dda217c01881c504d206e448b800306d201ec04b82890ae60a7407080c905460e440a1800106ea088c31a80c10b6a018c4a8807d1305018e38680d100fe153401e80f5083a018c03580c30a222732035c0c700c9018e0a680328063008c03480d10a3e041c1d0807f1066018401f885f0dda032c00c803d01ea1b3419b87bb011a107413b80070cb202cc0078147095a0004056870f1bda16d42f3811f0182018c019819f018a06840b8402380d604d4018808d0046041c03486ed00c2217c1e08235009e1c3c09d87bb00da0454004413b807a03d2036c2350f7601b408ac115229d01b6036830480d704d4018808d0046041c1c2813b00d21bb4030885f07820c1c035804f02fa0704273800103520c1446b897282770e1409a8031011a01a4376806110be0c1c02781c109ce00240c0413580d20234083840f0047041c0438022820f01dc03440238242008c08382350cde173c1c48236820f041c082412981a201a2011c70f004503560768008804f093c01381ab034a38b406a8e28804f04a4013819d1d7a135475841299d0639bc26a8de4811b12ec0348c0b01ee0232091c03d0b16196c2f941218b3e028a08fc133027205e208dc0a1173d03de28f80d081e736ec06840ef805e04a2076c259030503a61e7812c81cb00840238069001e03ca025c04b0cfe19ec70c408981de022206fc31102e5035e06b86690cf23b7a06bced70cc63b62064cbe519ae0f2c5b840c788d62f32061c4a112e102ce01780550042005407a87bb01862c744e6896701660c6c3b09195174a3cf457887f9206e2892061cba30173003c03440b386f62732052c02f092102561d789f106361d8481b89f315e22632049c71d000502465de8bb70eca2c9a042c1f3038e0482031c00f086a256a01ccf351e9e1c0201bcfa701e900b62278d82803f112c2298d84803735146c280e908be1282009c6cd066d003e009800f013e0c8c01b907f0b4e0392007c013001e032c00f802d0172050413f851f0a42006c83f883701ae0b6c16a8709007204d4303401b801e02e403f83a700263dc4290802d073e09fc0a085f100361c3c05e806306de41040d183b7012a02140bf842d0e6206f416c8091080600042fb8211023e009a048c52105da0b9c1a9408580fe0dbc2f8800f03460edc04a852100261cfc628808503b20b4c03f80bd0806023e2fb81ba810b17c405e800f02c23d14000800903520c12031c0b304de160401b401b801e02e41d38f710a3e09fc01681410be2048c01c801b04de410409d81a2803717c4059800f0006006c876843a8073003c2f8869702461be438490ed00c6180c42f826f07121bb411d401f810a004c2f880b3001e00e4047857b0afa024483f883705fa0c8437d82df05c20b6c16a839501263e9c86280710a8216a467f8521047a1a5c5c9865714060864295835313ae04d4278801f1342038c128401f93462634071801e812717c4007807f029e069c0db4091811e15ec01c80150be2003c7d380f503bd023e01c80130be202cc00780911f4e01c404785850df220dc39f83210dcd024600780cb0be202cc03f838b1e22)))) (q (q (ReplayFast.packedGroup 6 0x17e010800f00d2005402f406980ba01c202fc075004201941bd800700d21ecc3cd805900bd01a6034800e80eb00840294071802a0192021c021163900f6010800b00ea1eec00a8049007a001c0068ba300860174034805b8f661e6c042403d9ffa00f40388099001a010c0588ba280870dec5a04017a29a010c02d82c51fb20222009c01700250026004808c8003000404840b1979a004a038c00100e2004a056c00101e102ae00480b080eb01d4009406580020192053c1490025028e000824d002502863e58012813f000423e409d81f2004a04cc0130002026204dc00102c5025e05a8012812b0334009408f80020792045c0010c85021e8c48012810b1914009408380124002040d13d00250076004801c80ff2284009407d800203fa03dc00123a101de3ad8012800b00040024073a342004a037d149002501b6157801280d7459c0094069a17e004a033cdd70025018e852801280c340dc009405f819e004a02ec0a10025016612f801280af0204009405380022cf2028c0011521012e0008bb6809300045ed4047800218f2022c001160901060008ad0807f0024294403b84ba004a01cc263002500de1328012806711ac0094031800202fa017c00116fd00b600089ec804700241a8802280270124016802f1cd2004c4b7402d800200b2009c967006626040008009002a00ac018891b0ab204c4017837312b6104c1c780130a661d14026897d229a398c08786b50d8a00145398529092a249449c825b01c60e1c089833b0a2500c6000802b005e00cc4ad897d12362604422914d006100be000802e806b15cc0014033800200d2018c003126100be1c78578805b0e3c285402b801204a2014c00901a1009e0598076804b000451e401f809a146a00dc6a9005100661bf8240802f05145e6401392360dec4a8400f81662e7a004c0210002003c0048013063600b2009c00f00120c745a0400f8026003c004808b0f7613e4278898116822f6c3b2826517be037c09b8ad480270024285808b0f76003c07e807b025a02843d186471639003e004807f001b0004022400b80020592004c009001a003c034840500160102007c00d0012022c1f280d3080a020a006c2bb0013017c034800d00121a9c009808b216a008c3c040098016022c3dd800f002602e40c681570a3e0df403480db0bd204e404b80a7001215e2007c0410e7d0036005800d1cc601a4007800b01161eec28e80170e7606340ab85670045005e37487330026002c04587bb00fe0244032814b092e13c470b8e131c120c647e1844d1639004e034807f01161eec005805f1cd2147c28e800f0032055c0c6814b1c2e004c85a8731081e381c25f81251b51004e04e840b001b01043a0400b811601fc009400782ae000601080690002003c005832f06d60154003400b8002003c00a802f001600dc01383892102003490a805d113a059a006d081004e0e242b090090bae01ca005c0012106002c00a8055004e00bc1de8053053e0d0c11d80f500dd002e0008055067e001e029829e8003003c02a8007001a002c000802b065d0006013802f003e18740078007002e00340058015004a000401d82dc8003009c0068017002a00cc01880030f76000402a801b0dc60a1a018c01506d6257480381cd01b23402012c027005e007c30e800f000e005c2d9877f00e6085c012836b0ae643fa012c00f004e001c017801f0c3a1dfc73180730e0216cc00b800d00161eec00080030dc605ec01c869d004a4024116822707de04e404281c700ce2492012c01500aa009c90a8117200e35740818630803f003c0038017001a002c00a8027005e0094018832f0dc6007c10f803302b200ee330806080670a0c2b0403180aa00ae1b5829e8037045c8038630802f1eec0008015016600bc196854302321c140158031077a015c00d844d1c0d0036013802f067e0d241a58389053a150c00682210446007a005c00b000e003c0008015004e00bc0198269230a005c01f90b900760cbc37181890ac2056442f801e807f005c013803304d2001c0078015007e00ec0288001230a002c3dd802f0ac216cc01c83d101ca01f4214403f80a200541de8001004e09a48c28e63058a05dc835889d1b86018a00bc017000e005419b4033802e001c0078015004e00bc30e8033066e005401780590a42009c00681890c921eec00080b30ac201cc2d984331726398c15a8047032500363dd8015065a150c08c87050056003406e8df6806740bc01340018002001e00a804a800300042568015000e02dc013802f0d3e192c3dd80b900d243141e1843d005e0ef47a28067030d001e0008015005e0164034840b004e00bc4e18105125e40bc83740018172021c28f806900da021c0118585005e022c86284bb010e022c25680270046161401790c50a3e20cc04781870f760cf40038025083a005405986590d9a0cdc000806100d600fc19680bb0d0e10f401980c0811f147c017806910661bb2031c02f065a150c00f4033806614040314027802a17dc04a8021011e01a405e80b3005e008c8de8027013624741378d8108960aec6bc409b805e2304068408f812a01a401080b3011e003c01780370f76011c578809b08be246c4c0895102ea249204dc9c1162a2e040ba8a1c808f056c023409580d2003c01080bd005e00dc3dd85f7011e) (ReplayFast.packedGroup 4 0x2732003c007006e00048a680550056008400984cd002a398c7348ddf0d9e1b14002800300620ebc05e85f700120b1403c807b00de023c6c040098002377c00984cd005601548a68e631cd21b3c36280050c421d1400d8449083600fa002c745000a29cc01f8009003623d2003c001229a004c02080151cd2001c001918701be00b2003c001229a01041888355002600c405e807d00a2027404589d709e23672000c05900422d0c01080170026155400a806500ba00ac0728413000e021c3d9878308ae027c3d7881f0f6e04c42cb8063092a125c00090350006285200bcb1d0212003a009c03d003a00a400980210f7602ac6ef8439002d00760098745007a00843dd804d0046020c00e8e69229a085408e82c4803b00f400980ab014a00843dd8e69229a1d14026801f0c4202bc093801d0b3a0f742738215058a013c4804023807a004c734914d1bbe0e946068e64802700f401087bb0026016402180150042019402e8559007600e403687951f7e008a01dc02100ca156402e803301ca211452f805f007619ac50a8073012620ac3db809680bf00845a1806500ba017c0018a15014243cc031405f804201942ac805d021601ac56e40598026008401b8765174a00cc00a806506f602c2009c02100ea003c02f8029002a01941bd80590025)) (q (ReplayFast.packedGroup 3 0xf4c0c086e901510026000800722221ec43d380fb0ed60c7459384ff0259000e029800500020c74003855906f6020479e87f900c2000c022800b004a1d147fe8035015a01fc0284003800a000418e837b000e020479e87f900c2002c0128ddf1cc618dc305802f0012012c36f80410006028c17f40098002001c04087af103e1564299801909ee019a003c0010042009a002c70d000300540108001001a000402480050066004c02e805b010d00165d18001802a001c000914d00aa00ac0108013099a398c7348ddf0d9e1b140028b27000613c4018809f017a00446ce4007802a001c00780370002453455d801301be) (q (ReplayFast.packedGroup 2 0x402a876b000e00cc02e8559027e1d146ef8e630b4e0024015836d108a297c01a8389008e285415a85890c02180c02b803f1a16025424c824a801300043b5800915ba000400391110f621e9c18e80fb005203a2004c0010ed62b740008e630ed6001c88880fb0f621fbc00486df06da2ac403b80a70e42) (ReplayFast.packedGroup 0 0x1080050002005400640018042000c000809b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32350 : (runProg 6 (evenMask 217) (s32350,get4 s32350 0) p32350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h63 h64 h68 h72 h76 h78 h80 h84 h103 h108 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32350 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1154,Z5439,Z1154,Z1154⟩,⟨Z1845,Z6116,Z1845,Z1845⟩,⟨(R u113 Z2713 113),Z7340,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z263,Z3848,Z263,Z263⟩,⟨(R u93 Z1287 93),Z5575,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2053,Z6496,Z2053,Z2053⟩,⟨Z2863,Z7544,Z2863,Z2863⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4707 u63 63) u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u20 Z1415 20),Z5702,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u12 Z2260 12),Z6950,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3046 u127 127),(R Z7716 u108 108),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z934,(R (R (R Z4902 u63 63) u72 72) u127 127),Z934,Z934⟩,⟨(R u29 Z1567 29),(R (R Z5815 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),Z7114,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3333⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨Z1182,(R Z5484 u103 103),Z1182,Z1182⟩,⟨Z1930,Z6184,Z1930,Z1930⟩,⟨Z2769,Z7390,Z2769,Z2769⟩⟩,⟨⟨Z309,(R Z3983 u72 72),Z309,Z309⟩,⟨Z1344,Z5595,Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z6556,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2892 u128 128),Z7580,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4808 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1443,Z5734,Z1443,Z1443⟩,⟨(R u109 Z2320 109),Z6984,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3065 64),Z7789,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u20 Z994 20),Z5245,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u80 Z1649 80),(R Z5835 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2550 113),Z7165,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,(R (R Z5507 u63 63) u127 127),Z1203,Z1203⟩,⟨Z1972,Z6264,Z1972,Z1972⟩,⟨Z2787,(R Z7505 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z356,Z4535,Z356,Z356⟩,⟨Z1368,(R (R Z5637 u63 63) u127 127),Z1368,Z1368⟩,⟨(R Z2183 u108 108),(R Z6632 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2970,Z7625,Z2970,Z2970⟩⟩,⟨⟨(R Z745 u16 16),(R Z4845 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5751 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z7054,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,(R (R Z5856 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u49 Z2588 49),Z7212,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3505⟩⟩,⟨⟨⟨(R (R (R (R u68 Z188 68) u72 72) u76 76) u84 84),Z3763,(R (R (R (R u68 Z188 68) u72 72) u76 76) u84 84),(R (R (R (R u68 Z188 68) u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1219 20),(R Z5543 u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2035,(R Z6424 u108 108),Z2035,Z2035⟩,⟨Z2844,(R Z7524 u108 108),Z2844,Z2844⟩⟩,⟨⟨Z459,(R Z4623 u103 103),Z459,Z459⟩,⟨Z1396,Z5674,Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z6890,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2993,Z7680,Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4879 u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5791 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z7089,Z2435,Z2435⟩,(R u64 Z3277 64)⟩,⟨⟨Z1133,Z5303,Z1133,Z1133⟩,⟨Z1801,Z6032,Z1801,Z1801⟩,⟨(R u20 Z2646 20),Z7312,(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,(R (R Z5453 u63 63) u127 127),Z1161,Z1161⟩,⟨(R u68 Z1857 68),Z6128,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2731,(R Z7346 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z272 u14 14),Z3856,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1307,Z5579,Z1307,Z1307⟩,⟨Z2068,(R Z6508 u108 108),Z2068,Z2068⟩,⟨Z2872,(R Z7549 u108 108),Z2872,Z2872⟩⟩,⟨⟨Z551,(R (R Z4720 u63 63) u127 127),Z551,Z551⟩,⟨(R u12 Z1419 12),(R (R Z5707 u63 63) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2297 45),Z6954,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3050 u127 127),Z7721,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z979,Z5217,Z979,Z979⟩,⟨(R u93 Z1590 93),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z7122,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,Z5490,Z1190,Z1190⟩,⟨Z1943,Z6200,Z1943,Z1943⟩,⟨Z2773,Z7492,Z2773,Z2773⟩⟩,⟨⟨Z322,(R Z4023 u72 72),Z322,Z322⟩,⟨Z1348,Z5603,Z1348,Z1348⟩,⟨Z2150,(R Z6576 u108 108),Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z7584,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4816 u72 72),(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R Z1462 u76 76),Z5739,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7001,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u64 Z3070 64),(R Z7801 u108 108),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u20 Z1002 20),Z5251,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5840,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z7180,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1207 20),Z5519,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1976,Z6280,Z1976,Z1976⟩,⟨Z2817,Z7509,Z2817,Z2817⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R (R Z4551 u63 63) u127 127),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1382,(R (R Z5642 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2187,(R Z6648 u108 108),Z2187,Z2187⟩,⟨Z2976,Z7637,Z2976,Z2976⟩⟩,⟨⟨Z750,(R (R Z4851 u72 72) u103 103),Z750,Z750⟩,⟨(R u93 Z1490 93),(R Z5766 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7060,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1108,(R Z5288 u103 103),Z1108,Z1108⟩,⟨Z1755,(R (R Z5861 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R Z7220 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3512⟩⟩,⟨⟨⟨(R (R (R (R u68 Z193 68) u72 72) u76 76) u84 84),Z3773,(R (R (R (R u68 Z193 68) u72 72) u76 76) u84 84),(R (R (R (R u68 Z193 68) u72 72) u76 76) u84 84)⟩,⟨Z1231,Z5554,Z1231,Z1231⟩,⟨Z2039,Z6440,Z2039,Z2039⟩,⟨(R u64 Z2848 64),Z7529,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 Z502 78),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1403,(R Z5682 u103 103),Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6918,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2999,Z7692,Z2999,Z2999⟩⟩,⟨⟨(R u20 Z894 20),(R Z4883 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1531 93),Z5797,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2457 u16 16),Z7093,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u64 Z3281 64)⟩,⟨⟨Z1137,Z5307,Z1137,Z1137⟩,⟨(R Z1817 u103 103),Z6056,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2662,Z7316,Z2662,Z2662⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1172,Z5460,Z1172,Z1172⟩,⟨Z1871,(R Z6144 u108 108),Z1871,Z1871⟩,⟨Z2749,Z7362,Z2749,Z2749⟩⟩,⟨⟨(R u78 Z290 78),Z3873,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1330,(R (R Z5583 u63 63) u127 127),Z1330,Z1330⟩,⟨(R (R Z2079 u72 72) u103 103),Z6524,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2879,Z7559,Z2879,Z2879⟩⟩,⟨⟨Z557,(R Z4772 u72 72),Z557,Z557⟩,⟨(R u12 Z1425 12),Z5720,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2304 45),Z6959,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3054,Z7761,Z3054,Z3054⟩⟩,⟨⟨(R Z983 u84 84),Z5225,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u64 Z1613 64),(R Z5826 u103 103),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2524 49),(R Z7138 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1195,Z5496,Z1195,Z1195⟩,⟨Z1953,Z6216,Z1953,Z1953⟩,⟨Z2777,Z7496,Z2777,Z2777⟩⟩,⟨⟨Z326,Z4219,Z326,Z326⟩,⟨Z1354,(R (R Z5607 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2157,Z6592,Z2157,Z2157⟩,⟨(R u113 Z2939 113),Z7599,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),Z5743,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),(R Z7009 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3082,(R Z7825 u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R (R Z5257 u63 63) u127 127),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5846 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z7204,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1211,Z5530,Z1211,Z1211⟩,⟨Z1990,Z6368,Z1990,Z1990⟩,⟨(R Z2836 u103 103),Z7514,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4591 u103 103),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1388,(R (R Z5649 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2192,Z6668,Z2192,Z2192⟩,⟨Z2984,(R Z7653 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5782 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2384 45),Z7066,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3202⟩,⟨⟨Z1118,Z5294,Z1118,Z1118⟩,⟨Z1763,(R (R Z5865 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z7243,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5562 u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2044,Z6460,Z2044,Z2044⟩,⟨Z2852,Z7534,Z2852,Z2852⟩⟩,⟨⟨Z512,Z4667,Z512,Z512⟩,⟨Z1407,Z5688,Z1407,Z1407⟩,⟨(R u12 Z2246 12),Z6924,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3023,Z7701,Z3023,Z3023⟩⟩,⟨⟨Z926,(R Z4890 u72 72),Z926,Z926⟩,⟨(R u93 Z1535 93),Z5803,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),Z7099,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u64 (R Z3287 u63 63) 64)⟩,⟨⟨Z1143,(R (R Z5311 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1821,Z6072,Z1821,Z1821⟩,⟨Z2671,Z7321,Z2671,Z2671⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1178,Z5474,Z1178,Z1178⟩,⟨(R u109 Z1917 109),Z6160,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2762,Z7371,Z2762,Z2762⟩⟩,⟨⟨(R Z296 u72 72),Z3877,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1337,Z5587,Z1337,Z1337⟩,⟨(R u109 Z2110 109),(R Z6543 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2888 u128 128),(R Z7571 u108 108),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4779 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z5727 u103 103),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2315 109),Z6973,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3060,(R Z7776 u108 108),Z3060,Z3060⟩⟩,⟨⟨Z988,(R (R Z5234 u63 63) u127 127),Z988,Z988⟩,⟨(R u80 Z1638 80),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2528 49),Z7148,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1199,Z5503,Z1199,Z1199⟩,⟨Z1966,Z6248,Z1966,Z1966⟩,⟨Z2781,Z7501,Z2781,Z2781⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4367 u63 63) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1358,(R Z5627 u103 103),Z1358,Z1358⟩,⟨Z2172,Z6612,Z2172,Z2172⟩,⟨Z2958,Z7608,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1477 29),Z5747,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z7029,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1734,Z5850,Z1734,Z1734⟩,⟨(R u49 Z2577 49),(R Z7208 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1215,Z5538,Z1215,Z1215⟩,⟨Z2030,Z6408,Z2030,Z2030⟩,⟨Z2840,Z7518,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),Z4603,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z5658,Z1392,Z1392⟩,⟨Z2209,Z6692,Z2209,Z2209⟩,⟨Z2988,Z7663,Z2988,Z2988⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4872 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),Z5786,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2397 45),Z7085,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1124,Z5298,Z1124,Z1124⟩,⟨Z1788,Z5869,Z1788,Z1788⟩,⟨(R u113 Z2616 113),Z7308,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3538⟩⟩,⟨⟨⟨Z247,Z3824,Z247,Z247⟩,⟨Z1254,Z5568,Z1254,Z1254⟩,⟨Z2049,Z6476,Z2049,Z2049⟩,⟨(R u64 Z2857 64),Z7540,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4691 u63 63) u127 127),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1411,(R (R Z5697 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u12 Z2252 12),Z6946,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3034,Z7707,Z3034,Z3034⟩⟩,⟨⟨(R Z930 u84 84),(R Z4898 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1555 29),Z5809,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z7109,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3320⟩,⟨⟨Z1147,Z5427,Z1147,Z1147⟩,⟨Z1829,Z6088,Z1829,Z1829⟩,⟨(R Z2679 u84 84),Z7334,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1155,Z5441,Z1155,Z1155⟩,⟨(R u68 Z1848 68),Z6120,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2714 113),Z7341,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3850,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1292 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2055,Z6500,Z2055,Z2055⟩,⟨Z2867,(R Z7546 u108 108),Z2867,Z2867⟩⟩,⟨⟨Z524,(R (R Z4708 u63 63) u127 127),Z524,Z524⟩,⟨(R u12 Z1416 12),Z5703,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2261 12),Z6951,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3047 u127 127),Z7718,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z936,(R (R (R Z4903 u63 63) u72 72) u127 127),Z936,Z936⟩,⟨(R u93 Z1580 93),(R (R Z5816 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z7119,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1183,(R Z5486 u103 103),Z1183,Z1183⟩,⟨Z1936,Z6188,Z1936,Z1936⟩,⟨Z2770,Z7489,Z2770,Z2770⟩⟩,⟨⟨Z310,(R Z4011 u72 72),Z310,Z310⟩,⟨Z1345,(R (R Z5597 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u109 Z2128 109),Z6560,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R Z7581 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z575 12),(R Z4809 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1446,Z5735,Z1446,Z1446⟩,⟨(R u109 Z2322 109),Z6987,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3066,(R Z7797 u108 108),Z3066,Z3066⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z5246 u63 63) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1654 u128 128),(R (R (R Z5836 u63 63) u103 103) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2551 113),Z7174,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1204,(R (R Z5508 u63 63) u127 127),Z1204,Z1204⟩,⟨Z1973,(R Z6268 u108 108),Z1973,Z1973⟩,⟨Z2797,Z7506,Z2797,Z2797⟩⟩,⟨⟨Z357,Z4539,Z357,Z357⟩,⟨Z1374,Z5638,Z1374,Z1374⟩,⟨(R Z2184 u108 108),(R Z6636 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2972,Z7634,Z2972,Z2972⟩⟩,⟨⟨(R Z746 u16 16),(R Z4847 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),Z7056,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1091,(R Z5285 u103 103),Z1091,Z1091⟩,⟨Z1751,Z5857,Z1751,Z1751⟩,⟨(R u49 Z2589 49),Z7213,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3506⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),Z3764,(R (R (R u68 Z189 68) u72 72) u76 76),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨(R u20 Z1220 20),Z5547,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2036,Z6428,Z2036,Z2036⟩,⟨(R u64 Z2845 64),Z7525,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4624 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1400,Z5675,Z1400,Z1400⟩,⟨(R Z2237 u108 108),Z6892,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2994,Z7689,Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4880 u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5792 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u64 Z2441 64),Z7090,(R u64 Z2441 64),(R u64 Z2441 64)⟩,(R u64 Z3278 64)⟩,⟨⟨Z1134,Z5304,Z1134,Z1134⟩,⟨Z1811,Z6036,Z1811,Z1811⟩,⟨Z2649,(R Z7313 u108 108),Z2649,Z2649⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R Z5456 u103 103),Z1167,Z1167⟩,⟨(R u68 Z1860 68),Z6132,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2734,Z7347,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z281 78),Z3861,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1327,(R (R Z5580 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2070,Z6512,Z2070,Z2070⟩,⟨Z2873,(R Z7550 u108 108),Z2873,Z2873⟩⟩,⟨⟨Z554,(R (R Z4727 u63 63) u127 127),Z554,Z554⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5716 u63 63) u127 127),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u45 Z2298 45),Z6955,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3051 u127 127),Z7725,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z980,Z5218,Z980,Z980⟩,⟨(R u93 Z1591 93),(R Z5823 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z7124,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3688,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1192,(R (R Z5493 u63 63) u127 127),Z1192,Z1192⟩,⟨Z1945,Z6204,Z1945,Z1945⟩,⟨Z2774,Z7493,Z2774,Z2774⟩⟩,⟨⟨Z323,(R Z4027 u72 72),Z323,Z323⟩,⟨Z1349,Z5604,Z1349,Z1349⟩,⟨Z2151,Z6580,Z2151,Z2151⟩,⟨(R u113 Z2928 113),Z7586,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4818 u72 72) u103 103),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5740,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2329,(R Z7002 u108 108),Z2329,Z2329⟩,⟨(R u64 Z3071 64),Z7805,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u20 Z1004 20),Z5253,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5842 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z7182,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1208 20),(R (R Z5520 u63 63) u127 127),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1983,Z6284,Z1983,Z1983⟩,⟨Z2820,Z7510,Z2820,Z2820⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R (R Z4552 u63 63) u127 127),(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1383,Z5644,Z1383,Z1383⟩,⟨(R Z2188 u108 108),Z6656,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2978,Z7638,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z755 80),(R Z4852 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1492 93),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7061 u108 108),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3158⟩,⟨⟨Z1111,(R Z5290 u103 103),Z1111,Z1111⟩,⟨Z1759,(R (R Z5862 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u113 Z2603 113),Z7227,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1236,(R (R Z5558 u63 63) u127 127),Z1236,Z1236⟩,⟨Z2040,Z6444,Z2040,Z2040⟩,⟨(R u64 Z2849 64),Z7531,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1404,(R Z5684 u103 103),Z1404,Z1404⟩,⟨Z2241,Z6919,Z2241,Z2241⟩,⟨Z3009,Z7697,Z3009,Z3009⟩⟩,⟨⟨(R u20 Z897 20),(R Z4884 u72 72),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5800,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u80 Z2470 80),Z7095,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u64 Z3282 64)⟩,⟨⟨Z1139,Z5308,Z1139,Z1139⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨Z2665,Z7317,Z2665,Z2665⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1173,Z5461,Z1173,Z1173⟩,⟨(R u45 Z1873 45),Z6148,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2750,(R Z7363 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z291 78),Z3874,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1333,Z5584,Z1333,Z1333⟩,⟨(R (R Z2080 u72 72) u103 103),Z6528,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2882,Z7567,Z2882,Z2882⟩⟩,⟨⟨Z558,(R Z4773 u72 72),Z558,Z558⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5723,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u45 Z2312 45),Z6962,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3055,(R Z7769 u108 108),Z3055,Z3055⟩⟩,⟨⟨(R Z984 u84 84),Z5229,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u64 Z1615 64),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u49 Z2525 49),Z7139,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1196,(R (R Z5498 u63 63) u127 127),Z1196,Z1196⟩,⟨Z1957,Z6220,Z1957,Z1957⟩,⟨Z2778,Z7497,Z2778,Z2778⟩⟩,⟨⟨Z340,(R Z4223 u103 103),Z340,Z340⟩,⟨Z1355,(R (R Z5616 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2159,Z6596,Z2159,Z2159⟩,⟨Z2942,Z7601,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4827 u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1473 29),Z5744,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R Z7016 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3087,Z7835,Z3087,Z3087⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R Z5260 u103 103),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5847,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,Z7205,Z2574,Z2574⟩,Z3464⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3741,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u20 Z1212 20),(R (R Z5531 u63 63) u127 127),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1996,Z6372,Z1996,Z1996⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7515 u108 108),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z406,(R Z4592 u103 103),Z406,Z406⟩,⟨Z1389,Z5650,Z1389,Z1389⟩,⟨Z2197,Z6676,Z2197,Z2197⟩,⟨Z2985,Z7658,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5783,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2386 45),Z7082,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1119,Z5295,Z1119,Z1119⟩,⟨Z1765,Z5866,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R Z7272 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1251 u72 72),(R Z5563 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2045,Z6464,Z2045,Z2045⟩,⟨Z2853,Z7535,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z513 12),Z4668,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1408,Z5691,Z1408,Z1408⟩,⟨Z2248,(R Z6925 u108 108),Z2248,Z2248⟩,⟨Z3028,Z7703,Z3028,Z3028⟩⟩,⟨⟨Z927,(R (R (R Z4893 u63 63) u72 72) u127 127),Z927,Z927⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5804,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2492 49),Z7103,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3317⟩,⟨⟨Z1144,(R (R Z5312 u63 63) u127 127),Z1144,Z1144⟩,⟨Z1823,(R Z6076 u108 108),Z1823,Z1823⟩,⟨(R Z2676 u84 84),(R Z7325 u108 108),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1179,Z5476,Z1179,Z1179⟩,⟨(R Z1920 u103 103),Z6164,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2763,Z7375,Z2763,Z2763⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1341,(R Z5590 u103 103),Z1341,Z1341⟩,⟨(R u109 Z2115 109),(R Z6544 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2889,Z7572,Z2889,Z2889⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4783 u63 63) u72 72) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1432 12),(R Z5728 u103 103),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2316 109),(R Z6975 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3061,(R Z7778 u108 108),Z3061,Z3061⟩⟩,⟨⟨(R u20 Z990 20),Z5238,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u80 Z1640 80),(R Z5832 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2530 49),(R Z7152 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,Z5504,Z1200,Z1200⟩,⟨Z1968,Z6252,Z1968,Z1968⟩,⟨Z2782,Z7502,Z2782,Z2782⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4419 u63 63) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1359,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1359,Z1359⟩,⟨Z2179,Z6616,Z2179,Z2179⟩,⟨Z2959,Z7609,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4838 u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1479 29),Z5748,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2357 109),Z7037,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u93 Z1076 93),(R Z5277 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,(R (R Z5851 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2578 49),Z7209,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1216,Z5539,Z1216,Z1216⟩,⟨Z2032,Z6412,Z2032,Z2032⟩,⟨Z2841,Z7520,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),Z4608,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z5660,Z1393,Z1393⟩,⟨Z2211,Z6696,Z2211,Z2211⟩,⟨Z2989,(R Z7667 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5787 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z7086,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3209⟩,⟨⟨Z1125,Z5299,Z1125,Z1125⟩,⟨Z1789,(R (R Z5870 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2617 113),Z7309,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3540⟩⟩,⟨⟨⟨Z250,Z3830,Z250,Z250⟩,⟨(R u29 Z1255 29),Z5570,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2050,Z6480,Z2050,Z2050⟩,⟨(R u64 Z2858 64),Z7541,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z518 12),Z4703,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1412,Z5699,Z1412,Z1412⟩,⟨(R u12 Z2255 12),Z6947,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3035,Z7708,Z3035,Z3035⟩⟩,⟨⟨(R Z931 u84 84),(R Z4899 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1556 29),(R (R Z5810 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z7110,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3325⟩,⟨⟨Z1148,(R (R Z5430 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1830,Z6092,Z1830,Z1830⟩,⟨(R Z2680 u84 84),Z7335,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1158,(R (R Z5442 u63 63) u127 127),Z1158,Z1158⟩,⟨(R u68 Z1851 68),Z6121,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2719 113),Z7344,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3854,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1293 93),Z5577,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2056,Z6501,Z2056,Z2056⟩,⟨Z2869,(R Z7547 u108 108),Z2869,Z2869⟩⟩,⟨⟨Z531,Z4709,Z531,Z531⟩,⟨Z1417,(R (R Z5704 u63 63) u127 127),Z1417,Z1417⟩,⟨(R u12 Z2262 12),(R Z6952 u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3048 u127 127),Z7719,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u20 Z941 20),Z5211,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1581 93),(R Z5817 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z7120,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3679,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1184,Z1184⟩,⟨Z1937,Z6192,Z1937,Z1937⟩,⟨Z2771,Z7490,Z2771,Z2771⟩⟩,⟨⟨Z320,(R Z4013 u72 72),Z320,Z320⟩,⟨Z1346,(R Z5600 u103 103),Z1346,Z1346⟩,⟨Z2133,Z6564,Z2133,Z2133⟩,⟨(R u49 Z2895 49),Z7582,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z581 12),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1452,Z5736,Z1452,Z1452⟩,⟨(R u109 Z2323 109),Z6990,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,(R Z7798 u108 108),Z3067,Z3067⟩⟩,⟨⟨(R u20 Z998 20),Z5249,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z7176,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1205,Z5516,Z1205,Z1205⟩,⟨Z1974,Z6272,Z1974,Z1974⟩,⟨Z2803,Z7507,Z2803,Z2803⟩⟩,⟨⟨Z363,Z4540,Z363,Z363⟩,⟨Z1380,Z5639,Z1380,Z1380⟩,⟨(R Z2185 u108 108),(R Z6640 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2973,Z7635,Z2973,Z2973⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4848 u63 63) u72 72) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5753 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7057,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1095,(R Z5286 u103 103),Z1095,Z1095⟩,⟨Z1752,(R (R Z5859 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u49 Z2590 49),Z7215,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3508⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),Z3765,(R (R (R u68 Z190 68) u72 72) u84 84),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1221,(R (R Z5550 u63 63) u127 127),Z1221,Z1221⟩,⟨Z2037,Z6432,Z2037,Z2037⟩,⟨Z2846,Z7526,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z491 78),(R Z4627 u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1401,(R (R Z5679 u63 63) u127 127),Z1401,Z1401⟩,⟨(R Z2238 u108 108),(R Z6894 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2996,(R Z7690 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4881 u72 72) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5794 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u64 Z2449 64),Z7091,(R u64 Z2449 64),(R u64 Z2449 64)⟩,(R u64 Z3279 64)⟩,⟨⟨Z1135,Z5305,Z1135,Z1135⟩,⟨(R Z1813 u103 103),Z6048,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2659,Z7314,Z2659,Z2659⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1169,Z5457,Z1169,Z1169⟩,⟨(R u68 Z1863 68),Z6136,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2743,Z7349,Z2743,Z2743⟩⟩,⟨⟨(R u78 Z282 78),Z3866,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1328,Z5581,Z1328,Z1328⟩,⟨Z2073,Z6516,Z2073,Z2073⟩,⟨Z2876,Z7552,Z2876,Z2876⟩⟩,⟨⟨Z555,(R (R Z4731 u63 63) u127 127),Z555,Z555⟩,⟨(R u12 Z1423 12),(R Z5717 u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2302 45),Z6956,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3052,(R Z7741 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z981,(R (R Z5221 u63 63) u127 127),Z981,Z981⟩,⟨(R u93 Z1593 93),(R Z5824 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z7126,Z2522,Z2522⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1193,Z5494,Z1193,Z1193⟩,⟨Z1946,(R Z6208 u108 108),Z1946,Z1946⟩,⟨Z2775,(R Z7494 u108 108),Z2775,Z2775⟩⟩,⟨⟨Z324,(R Z4031 u72 72),Z324,Z324⟩,⟨Z1350,Z5605,Z1350,Z1350⟩,⟨Z2152,Z6584,Z2152,Z2152⟩,⟨(R u113 Z2933 113),Z7597,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z4821 u72 72),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5741,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2330 45),Z7003,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3072,Z7810,Z3072,Z3072⟩⟩,⟨⟨(R u20 Z1007 20),Z5254,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5844,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z7202,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1209,(R Z5524 u103 103),Z1209,Z1209⟩,⟨Z1984,Z6288,Z1984,Z1984⟩,⟨(R (R Z2834 u103 103) u127 127),Z7512,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4559 u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1384,Z5645,Z1384,Z1384⟩,⟨Z2189,Z6660,Z2189,Z2189⟩,⟨Z2979,(R Z7645 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z756 80),(R Z4854 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1493 93),(R (R Z5773 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z7062,Z2382,Z2382⟩,(R u64 Z3169 64)⟩,⟨⟨Z1114,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1114,Z1114⟩,⟨Z1761,Z5863,Z1761,Z1761⟩,⟨(R u113 Z2604 113),(R Z7231 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1242,(R Z5559 u103 103),Z1242,Z1242⟩,⟨Z2041,Z6452,Z2041,Z2041⟩,⟨Z2850,(R Z7532 u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z504 78),Z4655,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1405,(R Z5685 u103 103),Z1405,Z1405⟩,⟨Z2243,Z6920,Z2243,Z2243⟩,⟨(R Z3020 u63 63),(R Z7698 u108 108),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R u20 Z898 20),(R Z4887 u72 72),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1533 93),(R (R Z5801 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7096,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R u64 Z3283 64)⟩,⟨⟨Z1140,(R (R Z5309 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1819,Z6064,Z1819,Z1819⟩,⟨Z2666,Z7318,Z2666,Z2666⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1175,(R (R Z5463 u63 63) u127 127),Z1175,Z1175⟩,⟨(R u109 Z1905 109),Z6152,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z7364,Z2754,Z2754⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z1335,(R (R Z5585 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨Z2885,Z7568,Z2885,Z2885⟩⟩,⟨⟨(R Z559 u76 76),(R Z4775 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u20 Z1428 20),(R (R Z5724 u63 63) u127 127),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2313 109),(R Z6964 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3057 64),Z7770,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z985 u84 84),Z5230,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u64 Z1624 64),(R Z5828 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2526 49),Z7143,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1197,Z5499,Z1197,Z1197⟩,⟨Z1960,Z6224,Z1960,Z1960⟩,⟨Z2779,Z7498,Z2779,Z2779⟩⟩,⟨⟨Z343,Z4231,Z343,Z343⟩,⟨Z1356,Z5620,Z1356,Z1356⟩,⟨Z2170,(R Z6604 u108 108),Z2170,Z2170⟩,⟨Z2946,(R Z7605 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4830 u72 72) u103 103),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1474 29),Z5745,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),(R Z7017 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3093,Z7844,Z3093,Z3093⟩⟩,⟨⟨Z1042,Z5264,Z1042,Z1042⟩,⟨Z1712,Z5848,Z1712,Z1712⟩,⟨Z2575,Z7206,Z2575,Z2575⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1213 20),(R Z5534 u103 103),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1999,(R Z6376 u108 108),Z1999,Z1999⟩,⟨(R (R Z2838 u103 103) u127 127),Z7516,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4593,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,(R (R Z5651 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2198,Z6680,Z2198,Z2198⟩,⟨Z2986,(R Z7660 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4868 u72 72) u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1501 29),Z5784,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2393 45),Z7083,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1121,Z5296,Z1121,Z1121⟩,⟨Z1786,(R (R Z5867 u63 63) u127 127),Z1786,Z1786⟩,⟨(R u113 Z2614 113),Z7285,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3821,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z5565 u63 63) u103 103) u127 127),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2046,(R Z6468 u108 108),Z2046,Z2046⟩,⟨(R u64 Z2854 64),Z7537,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4671 u63 63) u127 127),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1409,Z5693,Z1409,Z1409⟩,⟨(R u12 Z2249 12),Z6926,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3029,(R Z7705 u108 108),Z3029,Z3029⟩⟩,⟨⟨Z928,(R Z4895 u72 72),Z928,Z928⟩,⟨Z1553,(R (R Z5806 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z7107,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3318⟩,⟨⟨Z1145,Z5420,Z1145,Z1145⟩,⟨Z1824,Z6080,Z1824,Z1824⟩,⟨(R Z2677 u84 84),Z7326,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,(R (R Z5480 u63 63) u127 127),Z1180,Z1180⟩,⟨Z1924,Z6172,Z1924,Z1924⟩,⟨Z2764,(R Z7377 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z303,Z3881,Z303,Z303⟩,⟨Z1342,Z5593,Z1342,Z1342⟩,⟨(R u109 Z2116 109),Z6548,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2890 u128 128),Z7578,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4799 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u109 Z2318 109),Z6976,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3062,(R Z7779 u108 108),Z3062,Z3062⟩⟩,⟨⟨(R u20 Z991 20),Z5242,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u80 Z1644 80),(R Z5833 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2532 49),(R Z7154 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,(R (R Z5505 u63 63) u127 127),Z1201,Z1201⟩,⟨Z1969,Z6256,Z1969,Z1969⟩,⟨Z2783,Z7503,Z2783,Z2783⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4511 u63 63) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1360,Z5633,Z1360,Z1360⟩,⟨Z2180,Z6620,Z2180,Z2180⟩,⟨Z2962,(R Z7612 u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4841 u72 72) u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1483 29),(R (R Z5749 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),Z7039,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u93 Z1077 93),Z5279,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,(R (R Z5852 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z7210,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1217,Z5540,Z1217,Z1217⟩,⟨Z2033,Z6416,Z2033,Z2033⟩,⟨(R u64 Z2842 64),Z7522,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4619 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R (R Z5662 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2212,Z6885,Z2212,Z2212⟩,⟨Z2990,(R Z7671 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4877 u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R (R Z5788 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z7087,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u64 Z3275 64)⟩,⟨⟨Z1128,Z5301,Z1128,Z1128⟩,⟨Z1799,(R (R Z5871 u63 63) u127 127),Z1799,Z1799⟩,⟨Z2626,Z7310,Z2626,Z2626⟩,Z3542⟩⟩,⟨⟨⟨Z251,Z3832,Z251,Z251⟩,⟨(R u93 Z1281 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2051,Z6484,Z2051,Z2051⟩,⟨Z2859,Z7542,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4705 u63 63) u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1413,Z5700,Z1413,Z1413⟩,⟨(R u12 Z2257 12),Z6948,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3041,Z7710,Z3041,Z3041⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4900 u63 63) u72 72) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1564 29),Z5812,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R Z7111 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3326⟩,⟨⟨Z1149,Z5432,Z1149,Z1149⟩,⟨Z1832,Z6096,Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R Z7336 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1160,Z5449,Z1160,Z1160⟩,⟨(R u68 Z1854 68),Z6124,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2720 113),Z7345,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z270,Z3855,Z270,Z270⟩,⟨Z1304,Z5578,Z1304,Z1304⟩,⟨Z2067,Z6504,Z2067,Z2067⟩,⟨Z2870,(R Z7548 u108 108),Z2870,Z2870⟩⟩,⟨⟨Z538,(R (R Z4719 u63 63) u127 127),Z538,Z538⟩,⟨(R u20 Z1418 20),(R (R Z5706 u63 63) u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2263,Z6953,Z2263,Z2263⟩,⟨Z3049,Z7720,Z3049,Z3049⟩⟩,⟨⟨Z962,(R Z5214 u103 103),Z962,Z962⟩,⟨(R u93 Z1582 93),(R Z5819 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R Z7121 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1187,Z5489,Z1187,Z1187⟩,⟨Z1940,Z6196,Z1940,Z1940⟩,⟨Z2772,Z7491,Z2772,Z2772⟩⟩,⟨⟨Z321,(R Z4015 u72 72),Z321,Z321⟩,⟨Z1347,Z5601,Z1347,Z1347⟩,⟨Z2136,Z6572,Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z7583,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4815 u72 72),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5737 u63 63) u127 127),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2325 109),(R Z6994 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3069 64),(R Z7799 u108 108),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u20 Z1000 20),(R Z5250 u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5839,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z7179,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1206 20),Z5518,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1975,Z6276,Z1975,Z1975⟩,⟨Z2810,Z7508,Z2810,Z2810⟩⟩,⟨⟨Z369,Z4544,Z369,Z369⟩,⟨Z1381,Z5640,Z1381,Z1381⟩,⟨(R Z2186 u108 108),(R Z6644 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2975,(R Z7636 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R Z748 u16 16),(R Z4850 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5760 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z7059,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1107,(R Z5287 u103 103),Z1107,Z1107⟩,⟨Z1753,Z5860,Z1753,Z1753⟩,⟨(R u49 Z2591 49),Z7216,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3510⟩⟩,⟨⟨⟨(R (R (R (R u68 Z192 68) u72 72) u76 76) u84 84),Z3767,(R (R (R (R u68 Z192 68) u72 72) u76 76) u84 84),(R (R (R (R u68 Z192 68) u72 72) u76 76) u84 84)⟩,⟨Z1229,(R Z5551 u103 103),Z1229,Z1229⟩,⟨Z2038,Z6436,Z2038,Z2038⟩,⟨Z2847,Z7527,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z492 78),(R Z4629 u103 103),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1402,(R Z5681 u103 103),Z1402,Z1402⟩,⟨(R Z2239 u108 108),Z6903,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2997,Z7691,Z2997,Z2997⟩⟩,⟨⟨Z883,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z883,Z883⟩,⟨(R u93 Z1530 93),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 Z2452 64),Z7092,(R u64 Z2452 64),(R u64 Z2452 64)⟩,(R u64 Z3280 64)⟩,⟨⟨Z1136,(R (R Z5306 u63 63) u127 127),Z1136,Z1136⟩,⟨(R Z1814 u103 103),Z6052,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2660,Z7315,Z2660,Z2660⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1171,Z5459,Z1171,Z1171⟩,⟨(R Z1865 u108 108),Z6140,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2748,Z7351,Z2748,Z2748⟩⟩,⟨⟨Z283,Z3868,Z283,Z283⟩,⟨Z1329,Z5582,Z1329,Z1329⟩,⟨(R (R Z2078 u72 72) u103 103),Z6520,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2878,Z7553,Z2878,Z2878⟩⟩,⟨⟨Z556,(R Z4769 u72 72),Z556,Z556⟩,⟨(R u20 Z1424 20),Z5718,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2303 45),Z6957,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3053 64),(R Z7749 u108 108),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z982,Z5224,Z982,Z982⟩,⟨Z1606,(R Z5825 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z7137,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1194,Z5495,Z1194,Z1194⟩,⟨Z1948,Z6212,Z1948,Z1948⟩,⟨Z2776,Z7495,Z2776,Z2776⟩⟩,⟨⟨Z325,(R (R (R Z4047 u63 63) u72 72) u127 127),Z325,Z325⟩,⟨Z1353,Z5606,Z1353,Z1353⟩,⟨Z2156,Z6588,Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R Z7598 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z4822 u72 72),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5742 u63 63) u127 127),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2331 45),Z7007,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3080,(R Z7821 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),Z5255,(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5845,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z7203,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1210,Z5527,Z1210,Z1210⟩,⟨Z1987,Z6356,Z1987,Z1987⟩,⟨(R Z2835 u127 127),Z7513,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R (R Z4587 u63 63) u127 127),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1385,(R (R Z5646 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2191,Z6664,Z2191,Z2191⟩,⟨Z2983,Z7652,Z2983,Z2983⟩⟩,⟨⟨(R Z776 u77 77),(R Z4855 u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1495 93),(R (R Z5778 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z7064,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3183⟩,⟨⟨Z1117,Z5293,Z1117,Z1117⟩,⟨Z1762,Z5864,Z1762,Z1762⟩,⟨(R u113 Z2605 113),Z7242,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5561 u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2043,Z6456,Z2043,Z2043⟩,⟨(R u64 Z2851 64),Z7533,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z509 u76 76),Z4659,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1406,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1406,Z1406⟩,⟨Z2245,Z6923,Z2245,Z2245⟩,⟨(R Z3021 u63 63),Z7699,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨Z908,(R (R (R Z4888 u63 63) u72 72) u127 127),Z908,Z908⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5802,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2490 49),Z7098,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 Z3284 64)⟩,⟨⟨Z1142,Z5310,Z1142,Z1142⟩,⟨Z1820,Z6068,Z1820,Z1820⟩,⟨Z2668,Z7320,Z2668,Z2668⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1177,(R (R Z5472 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u109 Z1906 109),Z6156,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,(R Z7370 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z293 78),Z3876,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1336,(R (R Z5586 u63 63) u127 127),Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z6540,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2887 u128 128),Z7570,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4778 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1429 12),(R Z5725 u103 103),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2314 109),Z6971,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3058 64),Z7774,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R Z986 u84 84),Z5231,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1627 u16 16),(R Z5830 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2527 49),(R Z7145 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1198,(R (R Z5502 u63 63) u127 127),Z1198,Z1198⟩,⟨Z1964,Z6244,Z1964,Z1964⟩,⟨Z2780,Z7499,Z2780,Z2780⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4251 u63 63) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1357,(R (R Z5624 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2171,Z6608,Z2171,Z2171⟩,⟨Z2947,Z7606,Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4833 u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1476 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2337 45),(R Z7020 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7846,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1733,(R (R Z5849 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u49 Z2576 49),Z7207,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1214 20),Z5537,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2001,Z6404,Z2001,Z2001⟩,⟨(R (R Z2839 u103 103) u127 127),Z7517,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4595,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,(R (R Z5652 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2199,Z6684,Z2199,Z2199⟩,⟨Z2987,Z7661,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4870 u72 72),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5785 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z7084,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1122,(R (R Z5297 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1787,(R (R Z5868 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u113 Z2615 113),Z7307,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3536⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3823,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5567,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2048,Z6472,Z2048,Z2048⟩,⟨Z2856,(R Z7539 u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u12 Z516 12),Z4684,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1410,Z5694,Z1410,Z1410⟩,⟨(R u12 Z2251 12),Z6930,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3033,Z7706,Z3033,Z3033⟩⟩,⟨⟨Z929,(R (R (R Z4897 u63 63) u72 72) u127 127),Z929,Z929⟩,⟨(R u29 Z1554 29),Z5807,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2498 49),Z7108,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3319⟩,⟨⟨Z1146,Z5426,Z1146,Z1146⟩,⟨Z1826,Z6084,Z1826,Z1826⟩,⟨(R Z2678 u84 84),Z7332,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,(R Z5483 u103 103),Z1181,Z1181⟩,⟨Z1928,Z6180,Z1928,Z1928⟩,⟨Z2768,Z7386,Z2768,Z2768⟩⟩,⟨⟨Z308,Z3887,Z308,Z308⟩,⟨Z1343,Z5594,Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z6552,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2891 u128 128),Z7579,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4802 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1440,Z5733,Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6982,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3063 64),Z7785,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u20 Z993 20),Z5244,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u80 Z1646 80),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2549 113),(R Z7156 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3399⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨(R u20 Z1202 20),Z5506,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1971,Z6260,Z1971,Z1971⟩,⟨Z2785,Z7504,Z2785,Z2785⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4516,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1362,Z5634,Z1362,Z1362⟩,⟨Z2182,Z6624,Z2182,Z2182⟩,⟨Z2965,Z7618,Z2965,Z2965⟩⟩,⟨⟨Z724,(R Z4844 u72 72),Z724,Z724⟩,⟨(R u93 Z1484 93),Z5750,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7046 u108 108),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u93 Z1082 93),Z5280,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1749,Z5853,Z1749,Z1749⟩,⟨(R u49 Z2587 49),Z7211,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1218 20),(R (R Z5541 u63 63) u127 127),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2034,Z6420,Z2034,Z2034⟩,⟨Z2843,Z7523,Z2843,Z2843⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4620 u63 63) u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1395,(R (R Z5671 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2235,Z6887,Z2235,Z2235⟩,⟨Z2991,Z7674,Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4878 u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5790 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),(R Z7088 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u64 Z3276 64)⟩,⟨⟨Z1131,(R (R Z5302 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1800,(R (R Z5872 u63 63) u127 127),Z1800,Z1800⟩,⟨Z2628,Z7311,Z2628,Z2628⟩,Z3563⟩⟩,⟨⟨⟨Z259,Z3843,Z259,Z259⟩,⟨(R u93 Z1286 93),Z5573,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2052,Z6488,Z2052,Z2052⟩,⟨(R u64 Z2860 64),Z7543,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4706 u63 63) u127 127),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1414,(R (R Z5701 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u12 Z2258 12),Z6949,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3045,(R Z7712 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R Z933 u84 84),(R Z4901 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1565 29),(R (R Z5813 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z7112,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3327⟩,⟨⟨Z1151,Z5438,Z1151,Z1151⟩,⟨Z1835,Z6108,Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z7337,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32350 ok32350)
