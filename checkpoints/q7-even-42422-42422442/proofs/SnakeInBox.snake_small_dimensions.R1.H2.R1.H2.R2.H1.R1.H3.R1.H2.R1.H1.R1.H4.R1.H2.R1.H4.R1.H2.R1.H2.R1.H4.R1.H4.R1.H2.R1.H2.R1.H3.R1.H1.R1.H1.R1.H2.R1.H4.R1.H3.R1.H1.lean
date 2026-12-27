import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s38283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 3154468903) (lf 900827140743299136) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 7822320301741961707564) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 1098992668690514000) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7305658333200028598407) (lf 3391851) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93694038668630720082395158) (lf 11678318638) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 936833943771676680) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144045712696983726) (lf 8560181039900245147660) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 13690830883) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 123158724870216) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 10403037198) (lf 2056415) (lf 2056415)) (node (lf 17114783987) (lf 130853024677926) (lf 17114783987) (lf 17114783987))) (node (node (lf 125906229469349) (lf 94569275613228) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311429) (lf 819747501761806366) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 1071947981182058534) (lf 1990887) (lf 1990887)) (lf 3187075))) (node (node (node (lf 1335435) (lf 3178821) (lf 1335435) (lf 1335435)) (node (lf 4362461229) (lf 1144026466477916236) (lf 4362461229) (lf 4362461229)) (node (lf 7449747531) (lf 9150485876150976970798) (lf 7449747531) (lf 7449747531)) (node (lf 1958123) (lf 14496784472) (lf 1958123) (lf 1958123))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 698139315498287116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 8560181040999756775438) (lf 16443662547) (lf 16443662547))) (node (node (lf 116560313360516) (lf 16643981347) (lf 116560313360516) (lf 116560313360516)) (node (lf 4362592287) (lf 131956428636256) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 1130534358286712852) (lf 8389369933) (lf 8389369933)) (node (lf 66528306077753) (lf 114362363281476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 96218610196615) (lf 783720896249823267) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852103) (lf 9298077834343338311710) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908965) (lf 1044936279022436408) (lf 1908965) (lf 1908965)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 1144052852273938499) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7584096337) (lf 9150485879449511854132) (lf 7584096337) (lf 7584096337)) (node (lf 16980418765) (lf 16846274670) (lf 16980418765) (lf 16980418765))) (node (node (lf 13758734477) (lf 1335324) (lf 13758734477) (lf 13758734477)) (node (lf 136902151184565) (lf 136351119769646) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108004269683425430) (lf 1130531059214909452) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 136905641320629) (lf 9076626827968315326484) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269899) (lf 107213926793244) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 1134993975837704220) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 1044920335768289302) (lf 17114603743) (lf 17114603743)) (node (lf 136904835801273) (lf 8781695128555888640080) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 101716168335497) (lf 1144008874291871788) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485861384) (lf 954858789789138990) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 1130531062973005892) (lf 7449927751) (lf 7449927751)) (lf 3440925))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1543626759) (lf 1543626759)) (node (lf 134702591025317) (lf 17046683676) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 9372081028500401651824) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 7674737322161552801800) (lf 7584210991) (lf 7584210991))) (node (node (lf 783713206178758790) (lf 12080021539) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056381) (lf 116560447045686) (lf 2056381) (lf 2056381)) (node (lf 123709622493385) (lf 1130504671069667342) (lf 123709622493385) (lf 123709622493385)) (node (lf 9150688575524852891828) (lf 134150485868566) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 303139) (lf 878297595452440606) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 1135002771930857500) (lf 1728707) (lf 1728707)) (node (lf 15101272273) (lf 1098968479434702884) (lf 15101272273) (lf 15101272273)) (lf 1711436586065756252)) (node (node (lf 11745468587) (lf 1116999921649516590) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 900825489865244736) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1130531063107223622) (lf 1908841) (lf 1908841)) (lf 3162407)))) (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 7449468967) (lf 918844280247222307) (lf 7449468967) (lf 7449468967)) (node (lf 12249052440094493458444) (lf 8265096202707324796972) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835899561) (lf 13959299099) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1188989884648439812) (lf 3482023) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101717107957927) (lf 13423149128) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400518164) (lf 1044920334828765192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211025) (lf 134149814779916) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190509587) (lf 14227767331) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009373) (lf 139651399532616) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 747682760227078164) (lf 1728667) (lf 1728667)) (node (lf 140204310323383) (lf 8560226100085774745656) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526040113757855906) (lf 98967321215011) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 1144006674933071902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1107976778201088038) (lf 1925315) (lf 1925315)) (lf 3293443))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 167130062766124) (lf 1135023665269669972) (lf 167130062766124) (lf 167130062766124)) (node (lf 7449698319) (lf 9371864819434403758126) (lf 7449698319) (lf 7449698319)) (node (lf 16980517099) (lf 1130534363923857512) (lf 16980517099) (lf 16980517099))) (node (node (lf 24740957888523) (lf 3441021) (lf 24740957888523) (lf 24740957888523)) (node (lf 66524816023607) (lf 131952938975276) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564352151) (lf 747682759690207244) (lf 14564352151) (lf 14564352151)) (node (lf 2007157) (lf 118756785979406) (lf 2007157) (lf 2007157))) (node (node (lf 1252030384766599174) (lf 16912449571) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8523341879) (lf 136355548954736) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 16845537300) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164280) (lf 134153572876356) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 100617059360903) (lf 878301994438541356) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 9372026940224896368670) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007269) (lf 1098979474550980664) (lf 2007269) (lf 2007269)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3375445) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 11543085084) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078755400) (lf 9298059833138968330294) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1135039063198040268) (lf 16510050422) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 2080497675) (lf 10603749406) (lf 2080497675) (lf 2080497675)) (node (lf 1116998273120780468) (lf 105565196386356) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332287332425) (lf 1130537656284774412) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028053) (lf 118757188632596) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 112155286855708) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 109962437656604) (lf 4362575929) (lf 4362575929)) (node (lf 17114587295) (lf 1130537656955863062) (lf 17114587295) (lf 17114587295)) (node (lf 9187586568371679461560) (lf 134154378182736) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 128105521160357) (lf 878307492130979886) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 1144009974139043886) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1130537660042870852) (lf 6912794663) (lf 6912794663)) (lf 3359007))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424759972) (lf 98966650126366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1745107) (lf 1130481580922486792) (lf 1745107) (lf 1745107)) (node (lf 140203907735787) (lf 114358336749576) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171593) (lf 12214255651) (lf 1171593) (lf 1171593)) (node (lf 2056383) (lf 138550679928886) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 1130512367651176462) (lf 778333) (lf 778333)) (node (lf 69827109511283) (lf 107763145932836) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1351843) (lf 900827138461597726) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 1135012667535654940) (lf 46734412128261) (lf 46734412128261)) (node (lf 827427) (lf 828753601303609382) (lf 827427) (lf 827427)) (lf 1139548161054572732)) (node (node (lf 15772016811) (lf 819754099167117364) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 1117002670025932872) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 1130537660177088582) (lf 66528037642313) (lf 66528037642313)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 96218744414351) (lf 1144024269602144328) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980293) (lf 7379517380278345973806) (lf 13758980293) (lf 13758980293)) (node (lf 136904835670185) (lf 1044953871208480856) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11342520455) (lf 3162487) (lf 11342520455) (lf 11342520455)) (node (lf 135802102669463) (lf 16107503728) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 1098963530357309448) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194321) (lf 7674593210272011567118) (lf 16175194321) (lf 16175194321))) (node (node (lf 10182981059645083369476) (lf 15033172003) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559213) (lf 136353133035596) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 1130511268542185492) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 127555697705016) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 109962438402120) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 8264925058224903012382) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 882806692436803640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 1117024657037197347) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879407054862) (lf 9150593962542034059310) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16980467885) (lf 1130538761970434152) (lf 16980467885) (lf 16980467885))) (node (node (lf 42334217674757) (lf 3359103) (lf 42334217674757) (lf 42334217674757)) (node (lf 1405189058732695604) (lf 98967723868206) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 14564253847) (lf 882790748511567884) (lf 14564253847) (lf 14564253847)) (node (lf 68727597867093) (lf 6124994653782087483412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546503) (lf 17046683683) (lf 10671546503) (lf 10671546503)) (node (lf 12953575607) (lf 139654620758136) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 1130504671606538262) (lf 16980353229) (lf 16980353229)) (node (lf 136905775554777) (lf 118760544075846) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6715398561535624495238) (lf 918828892922937388) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 900814494748966956) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 16845832248) (lf 16443547813) (lf 16443547813)) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3178841) (lf 13221666949) (lf 13221666949)) (node (lf 93089501971846011145191444) (lf 12885426204) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353741) (lf 9372026953419035902006) (lf 132506252353741) (lf 132506252353741)) (node (lf 1135035764260307116) (lf 78074452492296) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 9961448981879698046982) (lf 11543085091) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516157) (lf 123157382692916) (lf 516157) (lf 516157)) (node (lf 1549304248956297300) (lf 16845471756) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 136905641074869) (lf 9076536757075279380502) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613777399822) (lf 131954482479132) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304824) (lf 136350717116444) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457348696) (lf 747687708499165220) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1024123) (lf 134154915053656) (lf 1024123) (lf 1024123))) (node (node (lf 1044936279962468516) (lf 900827139535339566) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906183) (lf 918833291304992820) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 13154607172) (lf 15638257831) (lf 15638257831)) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424645268) (lf 112160789856286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728659) (lf 738675560167014408) (lf 1728659) (lf 1728659)) (node (lf 140203907735727) (lf 134149546344456) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14026907785) (lf 12885426211) (lf 14026907785) (lf 14026907785)) (node (lf 1400987) (lf 116561118134336) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 1130522263255973902) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130803) (lf 8781695104366632828964) (lf 16712130803) (lf 16712130803))) (node (node (lf 1351717) (lf 954849988058832926) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 1135019264605519900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 891803996086911014) (lf 942187) (lf 942187)) (lf 14093884496544365527102)) (node (node (lf 24741897609229) (lf 954862087988478004) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 1008918477992099916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757368004680) (lf 13288562758) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178801)))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260774) (lf 1080976073842098252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027432077) (lf 9371765740242601426990) (lf 14027432077) (lf 14027432077)) (node (lf 9150634525732254580904) (lf 1098997066737025112) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13490266249) (lf 3375481) (lf 13490266249) (lf 13490266249)) (node (lf 9076653869361651925158) (lf 95669054717996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 10402988040) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 7674728318260832927758) (lf 1990771) (lf 1990771))) (node (node (lf 116558232961156) (lf 16107044899) (lf 116558232961156) (lf 116558232961156)) (node (lf 16980091053) (lf 131955623329876) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 1130522263658627092) (lf 6510321693) (lf 6510321693)) (node (lf 66528440295513) (lf 7674737355146901635140) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10847144907794593103878) (lf 136350717468792) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 8264961087021922041886) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 936849887965347896) (lf 7047258149) (lf 7047258149)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 1135043456478969976) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 9371765743541136310324) (lf 6510223437) (lf 6510223437)) (node (lf 16175112365) (lf 1130537662861443182) (lf 16175112365) (lf 16175112365))) (node (node (lf 11610988683) (lf 3473791) (lf 11610988683) (lf 11610988683)) (node (lf 106115288719529) (lf 112161863598126) (lf 106115288719529) (lf 106115288719529)) (node (lf 16577519767) (lf 1130517865075179532) (lf 16577519767) (lf 16577519767)) (node (lf 68727329169461) (lf 6125057704176870785044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 86865915133980) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 783713199668314140) (lf 12819292335) (lf 12819292335)) (node (lf 1040479) (lf 936833944711200790) (lf 1040479) (lf 1040479)) (node (lf 136905775325369) (lf 135253218738246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8486322024707295297670) (lf 1080958479508570156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 819750800967778350) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986815079) (lf 1130517868833275972) (lf 7986815079) (lf 7986815079)) (lf 3211543))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025331) (lf 15033171996) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206729) (lf 9150666034429723279432) (lf 15101206729) (lf 15101206729)) (node (lf 7584211051) (lf 91268592222216) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 11677319203) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 139650057355316) (lf 1564861) (lf 1564861)) (node (lf 16711885013) (lf 738675560569667598) (lf 16711885013) (lf 16711885013)) (node (lf 134705544077493) (lf 114359276273686) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1581215) (lf 138546787147804) (lf 1581215) (lf 1581215)) (node (lf 680003) (lf 1135001672419213340) (lf 680003) (lf 680003)) (node (lf 15101321433) (lf 1130512369127571492) (lf 15101321433) (lf 15101321433)) (lf 2089211)) (node (node (lf 1044936279962452104) (lf 918841538044854318) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107132035269) (lf 1135006073419169844) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 1130517868967493702) (lf 16577781959) (lf 16577781959)) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 136350046027806) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 882790748243132424) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372026984762366017710) (lf 7674584201973245181964) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 13422362659) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 138551351017536) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 1130534357884059662) (lf 2056413) (lf 2056413)) (node (lf 140204444672183) (lf 108862791794726) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99517413531813) (lf 1134993975838007326) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 1144030862041055260) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 972868789379727398) (lf 1990885) (lf 1990885)) (lf 1148555360443547838)) (node (node (lf 12684992677) (lf 878307492667850806) (lf 12684992677) (lf 12684992677)) (node (lf 7181279307) (lf 6641611587432091074604) (lf 7181279307) (lf 7181279307)) (node (lf 132506789404873) (lf 1044949473161969744) (lf 132506789404873) (lf 132506789404873)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3178809) (lf 155653) (lf 155653)) (node (lf 3154468879) (lf 918841539252813888) (lf 3154468879) (lf 3154468879)) (node (lf 44535388872717) (lf 8855337969871575646252) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 1130537660848177232) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 12080971828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 1130517864806744072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 108861046964236) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 13691543628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 131954818023496) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 16845488142) (lf 1826971) (lf 1826971)) (node (lf 140204310421687) (lf 107764488110136) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517413499013) (lf 107213927809068) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 900812295054622750) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 1130534359494672422) (lf 1892547) (lf 1892547)) (lf 3195139))) (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 7583686701) (lf 1008922877850550356) (lf 7583686701) (lf 7583686701)) (node (lf 7449747527) (lf 9298059828740921819182) (lf 7449747527) (lf 7449747527)) (node (lf 1925323) (lf 14496522328) (lf 1925323) (lf 1925323))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 112161729380396) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 1130484879725854732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 108861181181966) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 16644333688) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 136354475212896) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 1098963531162615828) (lf 6241755165) (lf 6241755165)) (node (lf 66528305946681) (lf 118760409858116) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 127005338443943) (lf 783720904101576748) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874311) (lf 9371864810638310735902) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 1130531062167699512) (lf 16443580645) (lf 16443580645)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3457359) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 1144052856904466556) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 9372080995515052818484) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980418733) (lf 1130538762775740532) (lf 16980418733) (lf 16980418733))) (node (node (lf 112711552835717) (lf 548892) (lf 112711552835717) (lf 112711552835717)) (node (lf 136901614280873) (lf 138550143057966) (lf 136901614280873) (lf 136901614280873)) (node (lf 1108007568620961942) (lf 1071941932861472780) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 139104664576213) (lf 101165002326036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020038606868) (lf 95668450738204) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325151) (lf 1144001175226662940) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 1130531059885998102) (lf 15101321375) (lf 15101321375)) (node (lf 1121531563521933528) (lf 9076843033735778336848) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 128105521160359) (lf 878300895061114926) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 1008901985317683246) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1071964473856475204) (lf 7449927719) (lf 7449927719)) (lf 3473693))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025301) (lf 11275583518) (lf 134702591025301) (lf 134702591025301)) (node (lf 7718215763) (lf 2056219) (lf 7718215763) (lf 7718215763)) (node (lf 8523735147) (lf 108860778528776) (lf 8523735147) (lf 8523735147))) (node (node (lf 9597722761) (lf 12080930868) (lf 9597722761) (lf 9597722761)) (node (lf 1564851) (lf 123157516910646) (lf 1564851) (lf 1564851)) (node (lf 136904298930389) (lf 882790748645785614) (lf 136904298930389) (lf 136904298930389)) (node (lf 9298262528114529304756) (lf 135249997512726) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 319523) (lf 819744752982736926) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1144009971319816220) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 1107975678689460260) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1711436586065756220)) (node (node (lf 11611234443) (lf 1135002771931029550) (lf 11611234443) (lf 11611234443)) (node (lf 128107668971721) (lf 918844286421270600) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642343) (lf 1071965573368102982) (lf 66528037642343) (lf 66528037642343)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 7449468943) (lf 918844288233209928) (lf 7449468943) (lf 7449468943)) (node (lf 12249052438445024641036) (lf 9298239971626505338924) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136905372803273) (lf 13959913552) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1188989884648439812) (lf 3178869) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105015777091751) (lf 13691584588) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 1130531058946473992) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584161873) (lf 6789068429939049660430) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801122323) (lf 14228414548) (lf 46732801122323) (lf 46732801122323)) (node (lf 8389107757) (lf 116561923440716) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 1130494775867523092) (lf 2056395) (lf 2056395)) (node (lf 17114783927) (lf 9076734934150581715000) (lf 17114783927) (lf 17114783927))) (node (node (lf 8412490009117514285188) (lf 98967322124340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 7527046288075924013086) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1130538757541249062) (lf 1925283) (lf 1925283)) (lf 3326211))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 167133283991596) (lf 1135023662652096579) (lf 167133283991596) (lf 167133283991596)) (node (lf 7449665551) (lf 8265096203806836424750) (lf 7449665551) (lf 7449665551)) (node (lf 16175161549) (lf 1099005862830047336) (lf 16175161549) (lf 16175161549))) (node (node (lf 42333143932939) (lf 3473789) (lf 42333143932939) (lf 42333143932939)) (node (lf 66524816023605) (lf 136350985551916) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967054535) (lf 1130494775330652172) (lf 14967054535) (lf 14967054535)) (node (lf 68727597867123) (lf 127552879132686) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 100615985488019) (lf 16912769148) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 138554572243056) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 738675561106538518) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466033208) (lf 8560226107782356140102) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 127005875364007) (lf 864785697394393132) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 9372062969021915398174) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876165) (lf 1130537659237564472) (lf 1876165) (lf 1876165)) (lf 3293453))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 11677319196) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 9371846809433940754486) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135039063198040236) (lf 16846340214) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 25840603750407) (lf 13087522846) (lf 25840603750407) (lf 25840603750407)) (node (lf 1116994424628740264) (lf 109963242962996) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 66526963769429) (lf 1107970729880502284) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028021) (lf 134150351650836) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551816850382935736334) (lf 112163272884252) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 112161460944924) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1130538756467507222) (lf 1843297) (lf 1843297)) (node (lf 1121531562716496056) (lf 135253889826896) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 128104447385737) (lf 900815587817930787) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013063) (lf 819754099502661684) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040927463) (lf 1107993270875504708) (lf 16040927463) (lf 16040927463)) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759956) (lf 100066161770526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 698139315229851656) (lf 16309199059) (lf 16309199059)) (node (lf 132507192090799) (lf 118756383326216) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026924169) (lf 12215148598) (lf 14026924169) (lf 14026924169)) (node (lf 1466539) (lf 139650191573046) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 936833944174329870) (lf 761939) (lf 761939)) (node (lf 69827109511223) (lf 108862657576996) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1368227) (lf 918823944785068062) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 918844280247222300) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942183) (lf 1130504672680280102) (lf 942183) (lf 942183)) (lf 2089087)) (node (node (lf 1417261) (lf 900818892459933748) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 1135017068535447624) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820872) (lf 1107994370387132486) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 131404458746023) (lf 954875282128011340) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301381) (lf 8264961095818015064110) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063176) (lf 1130531064315183192) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13490004103) (lf 3252619) (lf 13490004103) (lf 13490004103)) (node (lf 100617327796375) (lf 16644374648) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771093) (lf 1130537656016338952) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 8781397854696597929998) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136283283) (lf 15033720928) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980123837) (lf 138552156323916) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 891797948303196180) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393833) (lf 130854232637496) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30239724199943) (lf 109964250382408) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503777927) (lf 8855220868584682405918) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 1130511270958104632) (lf 1876069) (lf 1876069)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 3691405331) (lf 1135039055815114819) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879004368910) (lf 9372080992216517935150) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15772262573) (lf 15570526312) (lf 15772262573) (lf 15772262573))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115288719541) (lf 100067235512366) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577667223) (lf 891797947766325260) (lf 16577667223) (lf 16577667223)) (node (lf 68727597867061) (lf 6789077440436839301140) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282224791) (lf 17046986878) (lf 12282224791) (lf 12282224791)) (node (lf 12953575599) (lf 139654889193596) (lf 12953575599) (lf 12953575599)) (node (lf 794719) (lf 882790749182656534) (lf 794719) (lf 794719)) (node (lf 136905775554745) (lf 127556637229126) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8486322024707362447522) (lf 918841537910636588) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 918828893258481708) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 891820488761327684) (lf 15369543845) (lf 15369543845)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337380) (lf 13422362652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 8855337980866691924032) (lf 15101206733) (lf 15101206733)) (node (lf 1135039062795190444) (lf 81372987424776) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 10671480971) (lf 11544059948) (lf 10671480971) (lf 10671480971)) (node (lf 516147) (lf 131953475846196) (lf 516147) (lf 516147)) (node (lf 1549304248486494280) (lf 698139315632504846) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 139104664461525) (lf 101165136543766) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12819095703) (lf 136350381572124) (lf 12819095703) (lf 12819095703)) (node (lf 565315) (lf 138549740404764) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 828752501791981604) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1040507) (lf 135254426697816) (lf 1040507) (lf 1040507))) (node (node (lf 1044928033423917192) (lf 918829986595848227) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502125705) (lf 954862088324022324) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 13154345028) (lf 16577847527) (lf 16577847527)) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 116558836432926) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 747682759421771784) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 135249057988616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1712269) (lf 12886237248) (lf 1712269) (lf 1712269)) (node (lf 2056363) (lf 123158187999296) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 1044920335231418382) (lf 1827037) (lf 1827037)) (node (lf 136905775538359) (lf 101166210285606) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10773132750418740527108) (lf 1008895937332641822) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115943859833552900) (lf 1144026463994478620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1130512369261789222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 115457101795695841518534718)) (node (node (lf 3020201997) (lf 1116991674574110772) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443769480) (lf 1117024660258488432) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196226605860044872) (lf 16845946950) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 1071952929991475342) (lf 1117004870861127756) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832738501) (lf 7527172397661583638574) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579047833768) (lf 1130537661385048152) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 900812293645844612) (lf 3424633) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653869361651925142) (lf 98967589650476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 9127813128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913395) (lf 8781532962685419290638) (lf 7986913395) (lf 7986913395))) (node (node (lf 116560313360530) (lf 16107462768) (lf 116560313360530) (lf 116560313360530)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1044920335634071572) (lf 6241820749) (lf 6241820749)) (node (lf 66528440295481) (lf 108864805060676) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10847144912192639614982) (lf 138549740724348) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 8855256897381701435422) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 1130517868027969592) (lf 7852564549) (lf 7852564549)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 1135043453861691459) (lf 12282388627) (lf 12282388627)) (node (lf 7583965261) (lf 9371810779537410097204) (lf 7583965261) (lf 7583965261)) (node (lf 16980517069) (lf 1108016360619688046) (lf 16980517069) (lf 16980517069))) (node (node (lf 13758472331) (lf 3506559) (lf 13758472331) (lf 13758472331)) (node (lf 136902151184567) (lf 116559910174766) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568621060294) (lf 972862741059141644) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 112434528969722038816768052) (lf 6789149498030877360148) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 253979) (lf 107212987154460) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 918821190502694940) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 1130517865746268182) (lf 778271) (lf 778271)) (node (lf 136905641238745) (lf 8560262142076933308496) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 101716168335525) (lf 1080971124496269356) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852041) (lf 864786797241565230) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 972885282054144068) (lf 7047274567) (lf 7047274567)) (lf 3277079))) (node (node (node (lf 1543577607) (lf 3490139) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447589) (lf 16107044892) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948553) (lf 9298239989218691383372) (lf 16174948553) (lf 16174948553)) (node (lf 7584211047) (lf 101164197019656) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745353871) (lf 11678277678) (lf 11745353871) (lf 11745353871)) (node (lf 1548467) (lf 105565330604086) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 747682759824424974) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040563618513108) (lf 118757322850326) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1843359) (lf 138551552344092) (lf 1843359) (lf 1843359)) (node (lf 1614019) (lf 810743593928343580) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 972867689868099620) (lf 15101321425) (lf 15101321425)) (lf 2056435)) (node (node (lf 1400875) (lf 1008913530592428078) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 900819992307105846) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 972886381565771846) (lf 16577781927) (lf 16577781927)) (lf 3260709))) (node (node (node (lf 11208417415) (lf 3260777) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 138549069316126) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972254741) (lf 1130511267736879112) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 90169349013516) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 13423108168) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 139650862661696) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 1098963530759962638) (lf 1810587) (lf 1810587)) (node (lf 16712130791) (lf 8781587019075087368230) (lf 16712130791) (lf 16712130791))) (node (node (lf 95119098552453) (lf 1135014319085289502) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377215173) (lf 1135039055815114780) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1130522264866586662) (lf 1876163) (lf 1876163)) (lf 1148555359906676926)) (node (node (lf 11611185293) (lf 900819991971561526) (lf 11611185293) (lf 11611185293)) (node (lf 15772262603) (lf 7379481350381815316524) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404841) (lf 1130531063778312272) (lf 132506789404841) (lf 132506789404841)) (lf 3424565))))) (node (node (node (node (node (lf 548869) (lf 3211577) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 1080969474624847936) (lf 7449468971) (lf 7449468971)) (node (lf 12249052440094493458500) (lf 9150485875051465343020) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132506789388489) (lf 1107999867945271376) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 145136138895364) (lf 3375473) (lf 145136138895364) (lf 145136138895364)) (node (lf 93696104730989123407855638) (lf 12215189558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974708232082422267924) (lf 972862740790706184) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913489) (lf 114358605185036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 13690830915) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 136352864600136) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 698140415546802196) (lf 1728715) (lf 1728715)) (node (lf 16577880247) (lf 108863999754296) (lf 16577880247) (lf 16577880247))) (node (node (lf 125906229502117) (lf 95668787241006) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1080956280149770270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1098969578946330662) (lf 1892515) (lf 1892515)) (lf 3219847))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 7583834159) (lf 1117009266760155220) (lf 7583834159) (lf 7583834159)) (node (lf 5436399631) (lf 9371846805035894243374) (lf 5436399631) (lf 5436399631)) (node (lf 1925291) (lf 16846094424) (lf 1925291) (lf 1925291))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558581) (lf 116559775957036) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834291348) (lf 698140415009931276) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880275) (lf 8781587005880947834894) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 16643981379) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228309039) (lf 138553498501216) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 1130537656821645332) (lf 8389369885) (lf 8389369885)) (node (lf 66527500640313) (lf 127556503011396) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 100616656707719) (lf 783720897659125804) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453641) (lf 9150593953745941037086) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 1071957876786708536) (lf 15638241477) (lf 15638241477)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3244369) (lf 11074084997) (lf 11074084997)) (node (lf 31339638579221) (lf 10603446300) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192781) (lf 8855337975369133785142) (lf 62128917192781) (lf 62128917192781)) (node (lf 15369609389) (lf 16375832692) (lf 15369609389) (lf 15369609389))) (node (node (lf 918828891447050372) (lf 1597468) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136902151184553) (lf 139649654702126) (lf 136902151184553) (lf 136902151184553)) (node (lf 1108007568218308758) (lf 1130534357749841932) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 139104664576181) (lf 108861583835156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606860) (lf 107214061027356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9371810785588483047582) (lf 95668786282524) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2089183) (lf 1071941933532561430) (lf 2089183) (lf 2089183)) (node (lf 1121531563521933496) (lf 127557308317776) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 128104447402121) (lf 878301994572759086) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125765) (lf 1080959579355742254) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 1130534361507938372) (lf 7986798663) (lf 7986798663)) (lf 3490077))) (node (node (node (lf 4764852231) (lf 3440993) (lf 4764852231) (lf 4764852231)) (node (lf 134702322458773) (lf 94568603549726) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933395) (lf 698134917183275016) (lf 5704933395) (lf 5704933395)) (node (lf 8523735143) (lf 8560226073697495678984) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171597) (lf 12080144436) (lf 1171597) (lf 1171597)) (node (lf 1564843) (lf 131953610063926) (lf 1564843) (lf 1564843)) (node (lf 136904298930377) (lf 1130511268139532302) (lf 136904298930377) (lf 136904298930377)) (node (lf 9298276040562678857908) (lf 91270471270436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 352291) (lf 878307491057238046) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 864791188308672540) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 11007123492) (lf 843877) (lf 843877)) (lf 14020088513050675216444)) (node (node (lf 15772000427) (lf 1135014320159031342) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 954873083440300104) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454227529) (lf 1130534361642156102) (lf 62129454227529) (lf 62129454227529)) (lf 3227943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 954873085252239432) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 7379508373079091216430) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803241) (lf 13959651408) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 145140366778374) (lf 3195253) (lf 145140366778374) (lf 145140366778374)) (node (lf 101717107859607) (lf 14228455508) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 1071941932593037320) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792662138960) (lf 82472901722126) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 29139004465157) (lf 14227767363) (lf 29139004465157) (lf 29139004465157)) (node (lf 8389107741) (lf 123158993305676) (lf 8389107741) (lf 8389107741)) (node (lf 1663131) (lf 828747553519894548) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 114361557975096) (lf 16577781943) (lf 16577781943))) (node (node (lf 8412526037914533249156) (lf 98967321337908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736542807803314182) (lf 9371720695450234617886) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 11141341222) (lf 1990851) (lf 1990851)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 167133284139054) (lf 1135023667417153620) (lf 167133284139054) (lf 167133284139054)) (node (lf 12322920488879407054918) (lf 8855392014166615818286) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16175161517) (lf 1130537662458789992) (lf 16175161517) (lf 16175161517))) (node (node (lf 24740957888517) (lf 3506557) (lf 24740957888517) (lf 24740957888517)) (node (lf 11511308769138242404404) (lf 138550008840236) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14967054487) (lf 828747552983023628) (lf 14967054487) (lf 14967054487)) (node (lf 66528306159701) (lf 130851414065166) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671546515) (lf 16912449603) (lf 10671546515) (lf 10671546515)) (node (lf 8523341871) (lf 139654083887216) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 747682760361295894) (lf 14832804045) (lf 14832804045)) (node (lf 13872496542763149099064) (lf 8781587036667273412678) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 127005338427527) (lf 900814494413422636) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852101) (lf 9372080983420424912926) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876133) (lf 1130538758749208632) (lf 1876133) (lf 1876133)) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 12080021532) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 9371954895824997842998) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080992568731861164) (lf 76974940848136) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 2080497671) (lf 1376419) (lf 2080497671) (lf 2080497671)) (node (lf 1116998273120780456) (lf 112162266251316) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526426865737) (lf 1130538755796418572) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641205973) (lf 6125057705276382412822) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960965571011592206) (lf 116553870237724) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575609) (lf 116559507521564) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 10403102742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1121530463204868280) (lf 127557845188696) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 128105521160329) (lf 900815593925050414) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035271) (lf 864790095776448564) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1130538759554515012) (lf 16577798375) (lf 16577798375)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 9002839869819446395028) (lf 105563719991326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1130484879457419272) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735783) (lf 127552476479496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1712271) (lf 12214362166) (lf 1712271) (lf 1712271)) (node (lf 1466523) (lf 109964048269376) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 1130517865209397262) (lf 761931) (lf 761931)) (node (lf 13798705064518622167094) (lf 114360215797796) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 1400995) (lf 918821190502998046) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 1144024264971190300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843843) (lf 882796796832153638) (lf 843843) (lf 843843)) (lf 14093884496544902529086)) (node (node (lf 3020251173) (lf 900827139937992756) (lf 3020251173) (lf 3020251173)) (node (lf 7969930299079227113608) (lf 1144024267790205000) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196226605860044900) (lf 1130538759688732742) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 954875284275494988) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432133) (lf 8855256906177794457646) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052579048063144) (lf 1071975468972752984) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11342520453) (lf 3277175) (lf 11342520453) (lf 11342520453)) (node (lf 135801968320663) (lf 16912810108) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 1130538755527983112) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175145169) (lf 91268994875406) (lf 16175145169) (lf 16175145169))) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 139651667968076) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 1130512368053829652) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393817) (lf 134152767569976) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10846928735012479320070) (lf 112163273637964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035937878814244998) (lf 9297942726354516951070) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 891813891691561016) (lf 7852597349) (lf 7852597349)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 12282405043) (lf 1135039060579942512) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 7379517383576880857140) (lf 1712209) (lf 1712209)) (node (lf 16980517093) (lf 16846225512) (lf 16980517093) (lf 16980517093))) (node (node (lf 9887652997285959254020) (lf 3408255) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107974313) (lf 105564793733166) (lf 101717107974313) (lf 101717107974313)) (node (lf 16577716423) (lf 1130512367516958732) (lf 16577716423) (lf 16577716423)) (node (lf 66528306044981) (lf 9002686729286012026900) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12282159239) (lf 17046683715) (lf 12282159239) (lf 12282159239)) (node (lf 12953575583) (lf 92369580179484) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 891797948437413910) (lf 8523620447) (lf 8523620447)) (node (lf 136905775456473) (lf 130855172161606) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8486285992611741450374) (lf 954857689941966892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 1144008874627416108) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 1130512371275055172) (lf 1892455) (lf 1892455)) (lf 3326229))) (node (node (node (lf 7231862348606289805445) (lf 3342681) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93091568025198314593337364) (lf 13690830876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948557) (lf 9150485886046581620800) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 82472499068936) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 11543273516) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 136351522422836) (lf 417835) (lf 417835)) (node (lf 15101272277) (lf 698140415144149006) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461493) (lf 107762206408726) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14966579343) (lf 136347495456796) (lf 14966579343) (lf 14966579343)) (node (lf 581699) (lf 900814488306286620) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 882795697320525860) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1007723)) (node (node (lf 8560118005452542083208) (lf 918829992434565166) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 1008905283852566580) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 16845930564) (lf 16040911047) (lf 16040911047)) (lf 3178789))) (node (node (node (lf 10134610055) (lf 3178857) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508531) (lf 123155906297886) (lf 65424767508531) (lf 65424767508531)) (node (lf 48933972369429) (lf 1130494775062216712) (lf 48933972369429) (lf 48933972369429)) (node (lf 140203773452463) (lf 78074720927756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1712265) (lf 12885450816) (lf 1712265) (lf 1712265)) (node (lf 2056347) (lf 131954281152576) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 1130531059349127182) (lf 1810643) (lf 1810643)) (node (lf 140204444672231) (lf 107763280150566) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10773348923200854310916) (lf 1080953531370700830) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 1080980466318344220) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 936839992360697894) (lf 1892581) (lf 1892581)) (lf 1148555360443678942)) (node (node (lf 11068316684945203691532) (lf 1116991671687995444) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262142083443753096) (lf 1144046258022760560) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282196226605860028488) (lf 972891879123910736) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3244337)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 1071961176664260750) (lf 1135019264605519939) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758931085) (lf 8265042160611307880494) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052578913616040) (lf 1108004265991782488) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 9076626847213796245654) (lf 100067101294636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 16845438984) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986896979) (lf 107761669537806) (lf 7986896979) (lf 7986896979))) (node (node (lf 954862087049461892) (lf 16107044931) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592311) (lf 138552693194836) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 1130531059751780372) (lf 8389369941) (lf 8389369941)) (node (lf 66528440164409) (lf 8560226106682844512324) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 88859811120685952352403462) (lf 138551552704636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 9371765731446508404766) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 972878684984377400) (lf 7852564517) (lf 7852564517)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3457357) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 1135043458626453624) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 7527172400960118521908) (lf 6510223433) (lf 6510223433)) (node (lf 16980517037) (lf 1130538762373087342) (lf 16980517037) (lf 16980517037))) (node (node (lf 11610988677) (lf 3539327) (lf 11610988677) (lf 11610988677)) (node (lf 136901614297257) (lf 123156980039726) (lf 136901614297257) (lf 136901614297257)) (node (lf 999917878626533526) (lf 1130522263121756172) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 139104933028083) (lf 9002758786880050085908) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1302683) (lf 13087604764) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 954849988058529820) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 972862741730230294) (lf 8523603999) (lf 8523603999)) (node (lf 136905641238713) (lf 9076770976141740277840) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 92919941079177) (lf 1116987273641484332) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 900815594260594734) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1130522266879852612) (lf 7047274535) (lf 7047274535)) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3539291) (lf 2617319431) (lf 2617319431)) (node (lf 134702859493557) (lf 16643981340) (lf 134702859493557) (lf 134702859493557)) (node (lf 16175079633) (lf 9372026965513663807564) (lf 16175079633) (lf 16175079633)) (node (lf 8523751535) (lf 7674728314962298044424) (lf 8523751535) (lf 8523751535))) (node (node (lf 96217938911371) (lf 11677491246) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548459) (lf 109963377180726) (lf 1548459) (lf 1548459)) (node (lf 16711950553) (lf 1130494775464869902) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513076) (lf 127553416003606) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1843393) (lf 139651063988252) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 900815587817930780) (lf 1630403) (lf 1630403)) (node (lf 15101305049) (lf 1044925283906158628) (lf 15101305049) (lf 15101305049)) (lf 2056427)) (node (node (lf 3154485291) (lf 1080959579020197934) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 1080963977402253366) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 1130522267014070342) (lf 15503777959) (lf 15503777959)) (lf 3309861))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258007) (lf 139648580960286) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610133) (lf 891797947497889800) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144046262788374702) (lf 91268860657676) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5570207763) (lf 13422362691) (lf 5570207763) (lf 5570207763)) (node (lf 4362575917) (lf 112163608428616) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 1107970730014720014) (lf 1827027) (lf 1827027)) (node (lf 136905775440055) (lf 114360350015526) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125905692598437) (lf 1144003926154002462) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 1144046255204073500) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1044926383417786406) (lf 1876131) (lf 1876131)) (lf 9408965512754617893054)) (node (node (lf 846771849111306380) (lf 1116992771199623222) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 9298023798844391161900) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 1071971070926241872) (lf 136904835915977) (lf 136904835915977)) (lf 3359031))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 90119) (lf 90119)) (node (lf 3154436111) (lf 1135012667535679552) (lf 3154436111) (lf 3154436111)) (node (lf 100344237589254090412032012) (lf 9298077842039919706156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899593) (lf 1130538760359821392) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1188989884648439812) (lf 3457393) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93696104730988573316399126) (lf 12886278208) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 1130522262853320712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211049) (lf 118756651761676) (lf 7584211049) (lf 7584211049))) (node (node (lf 29139004465171) (lf 13691805772) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389107765) (lf 138551887888456) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 738675560972320788) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 7969930289725995352120) (lf 17114783975) (lf 17114783975))) (node (node (lf 125906229436549) (lf 107214062026798) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 1134999475678314526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1130537658029604902) (lf 1990891) (lf 1990891)) (lf 3260675))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 7583834157) (lf 1117009263874179139) (lf 7583834157) (lf 7583834157)) (node (lf 7449747471) (lf 8855355985369596788782) (lf 7449747471) (lf 7449747471)) (node (lf 16040943819) (lf 1071984265065775208) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 66524279136309) (lf 123156845821996) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564352199) (lf 738675560435449868) (lf 14564352199) (lf 14564352199)) (node (lf 9224480056519836713138) (lf 114358739402766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327047) (lf 16644595832) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228309023) (lf 139653010145376) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 1107970730417373204) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466164312) (lf 130855037943876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127005875314855) (lf 810742501865848876) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745223) (lf 9150666011339979096094) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 1130534360702631992) (lf 15638241445) (lf 15638241445)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3342675) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 1376284) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192777) (lf 9150485880549023481910) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980222125) (lf 16846323828) (lf 16980222125) (lf 16980222125))) (node (node (lf 1171471) (lf 10940039198) (lf 1171471) (lf 1171471)) (node (lf 864792845495992488) (lf 100067638165556) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1777753) (lf 1098963530625744908) (lf 1777753) (lf 1777753)) (node (lf 134706483601589) (lf 114359142055956) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 85837127663780156267462668) (lf 109964249595932) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 98967321215004) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 1130534358420930582) (lf 1826975) (lf 1826975)) (node (lf 1121531563521802424) (lf 130855843250256) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 101716168319113) (lf 864786796906020910) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 1135002774884286510) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 1098986071620747332) (lf 7986798631) (lf 7986798631)) (lf 3522845))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (node (lf 6936804533563976614036) (lf 95668115193886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12470512450370236071954) (lf 1130480481410842632) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 8523735087) (lf 8781587002582412951560) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026924173) (lf 13087703092) (lf 14026924173) (lf 14026924173)) (node (lf 1564827) (lf 136351656640566) (lf 1564827) (lf 1564827)) (node (lf 1117015867454554312) (lf 891797947900542990) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2023543) (lf 101166076067876) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 900806791725080606) (lf 417827) (lf 417827)) (node (lf 55531042086981) (lf 1135007169977434140) (lf 55531042086981) (lf 55531042086981)) (node (lf 942181) (lf 16845668388) (lf 942181) (lf 942181)) (lf 1711436586065559612)) (node (node (lf 11745452171) (lf 1144021519413788718) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 1080973873006903368) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738633) (lf 1098987171132375110) (lf 66527500738633) (lf 66527500738633)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 1135017070347386952) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432139) (lf 7527082325669036064814) (lf 14027432139) (lf 14027432139)) (node (lf 132506789159081) (lf 16846028880) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 145140366778372) (lf 3277173) (lf 145140366778372) (lf 145140366778372)) (node (lf 135802102669479) (lf 15033761888) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 1130534357481406472) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194345) (lf 8781388847497343172622) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559221) (lf 131955086458956) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 882790749048438804) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968363702) (lf 118759604551736) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8412526040113556504708) (lf 100066833752118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 7379481342685233922078) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 16845684774) (lf 1990819) (lf 1990819)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 1135030259721961539) (lf 1466419) (lf 1466419)) (node (lf 12322848423588385046542) (lf 9371900848231422787630) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16980467917) (lf 1108013062084804712) (lf 16980467917) (lf 16980467917))) (node (node (lf 42333143932933) (lf 3539325) (lf 42333143932933) (lf 42333143932933)) (node (lf 1405189058262908980) (lf 139649520484396) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 16577667271) (lf 1130504670935449612) (lf 16577667271) (lf 16577667271)) (node (lf 66528306159669) (lf 6051207677487115059220) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 100615985488007) (lf 16913031292) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341855) (lf 138555109113976) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1130494776001740822) (lf 16980353237) (lf 16980353237)) (node (lf 136905775554793) (lf 114362497499206) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875298439) (lf 900827139401121836) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874309) (lf 783720904437121068) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 12349300792) (lf 16443547845) (lf 16443547845)) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 64324987297813) (lf 12214255644) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 9150666024534118629430) (lf 14027432137) (lf 14027432137)) (node (lf 1135039063197843628) (lf 7674485120582419595272) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 3154370575) (lf 1597608) (lf 3154370575) (lf 3154370575)) (node (lf 1116998273120764072) (lf 116560312827956) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 66526963769417) (lf 10403020812) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641205941) (lf 9002749780780306956310) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777399830) (lf 116561319460892) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559225) (lf 123156577386524) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517712) (lf 16845553686) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056315) (lf 130856380121176) (lf 2056315) (lf 2056315))) (node (node (lf 828755251310133384) (lf 900815587818102830) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455614601) (lf 900818892795478068) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 13153894427) (lf 15638257863) (lf 15638257863)) (lf 3473695))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 9002857884217955877012) (lf 109961766567966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990867) (lf 1130485978969063432) (lf 1990867) (lf 1990867)) (node (lf 132507192058031) (lf 130851011411976) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155209) (lf 13087719478) (lf 1155209) (lf 1155209)) (node (lf 2056371) (lf 112163071557696) (lf 2056371) (lf 2056371)) (node (lf 778323) (lf 972862741193359374) (lf 778323) (lf 778323)) (node (lf 140204444672243) (lf 118758262374436) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1466531) (lf 918841536971112478) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 954875276826345500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843811) (lf 1130511269750145062) (lf 843811) (lf 843811)) (lf 14093884496544902398014)) (node (node (lf 3020251149) (lf 918841538447507508) (lf 3020251149) (lf 3020251149)) (node (lf 8560226109437932765320) (lf 954875282463555660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 13288824902) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457325)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 855780147877691534) (lf 1008918479804039244) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 9150404811357684154414) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 1130534362850115672) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13490004101) (lf 3342711) (lf 13490004101) (lf 13490004101)) (node (lf 7010591510958326464662) (lf 17047027838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 9127026696) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124957392) (lf 101164599672846) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 98966046916740) (lf 15033983072) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091061) (lf 123159530176596) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 936833944576983060) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393785) (lf 135252279214136) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10847144912193109418018) (lf 123156577935456) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1646665) (lf 9371756724247253647390) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1130512370469748792) (lf 7047258181) (lf 7047258181)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3375433) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 1144046255204073539) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 9150404814656219037748) (lf 5436448841) (lf 5436448841)) (node (lf 16175112397) (lf 1099009161364930670) (lf 16175112397) (lf 16175112397))) (node (node (lf 9887797121270128132100) (lf 3441023) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136901614297269) (lf 109962840309806) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577716375) (lf 936833944040112140) (lf 16577716375) (lf 16577716375)) (node (lf 66528305913909) (lf 9076473705580984451092) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 819742003734659206) (lf 17047249022) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114341567) (lf 774706000279355420) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 1130512368188047382) (lf 6510338079) (lf 6510338079)) (node (lf 136905775456441) (lf 134153707094086) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8486322021408760414342) (lf 954857684640227372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 810743601713020974) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 936856485035114564) (lf 7449944167) (lf 7449944167)) (lf 3162391))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 101716973740197) (lf 14227767324) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353737) (lf 9372081002112122585152) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574827) (lf 90169080578056) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671480967) (lf 13087637548) (lf 10671480967) (lf 10671480967)) (node (lf 94905178124558540946620442) (lf 138550545711156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564368585) (lf 1130485979371716622) (lf 14564368585) (lf 14564368585)) (node (lf 139104664330421) (lf 108861718052886) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140077751713934) (lf 136352529055772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 918828887084204060) (lf 614467) (lf 614467)) (node (lf 1585320401323098192) (lf 891802896575283236) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 2072827)) (node (node (lf 1044936279962468488) (lf 918829986596020270) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119311039013061) (lf 1116991674909655092) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 936857584546742342) (lf 16040911015) (lf 16040911015)) (lf 3195173))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 131951999451166) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 1130504670667014152) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144046262788374758) (lf 82472767504396) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 114358739894408) (lf 13087801408) (lf 114358739894408) (lf 114358739894408)) (node (lf 9224227824150015983770) (lf 136352327729216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 1071941932995690510) (lf 1810635) (lf 1810635)) (node (lf 17114800375) (lf 7674737338654227218470) (lf 17114800375) (lf 17114800375))) (node (node (lf 10773348927598900822020) (lf 1134996726899245086) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840344261) (lf 1135023662652096540) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 1130517866820010022) (lf 1925349) (lf 1925349)) (lf 1148555360443678910)) (node (node (lf 11611234469) (lf 1135006073083625524) (lf 11611234469) (lf 11611234469)) (node (lf 630859) (lf 1144052855092527228) (lf 630859) (lf 630859)) (node (lf 136905372803303) (lf 1130522267685158992) (lf 136905372803303) (lf 136905372803303)) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 1071961176664227982) (lf 1135019269370642508) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 8855337970971087274030) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13355992209000575352874) (lf 1130538760896692312) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 105564659515436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 698136016963354636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 7674737325460087685134) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087049461892) (lf 16107724912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592303) (lf 139652204838996) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 1071941933398343700) (lf 6241820701) (lf 6241820701)) (node (lf 66528306077785) (lf 8781587035567761784900) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 100617059377319) (lf 139649252352126) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 8855337962174994251806) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 1130522266074546232) (lf 6778560549) (lf 6778560549)) (lf 3260681))) (node (node (node (lf 4630814725) (lf 3490125) (lf 4630814725) (lf 4630814725)) (node (lf 16308920467) (lf 1144052854756982908) (lf 16308920467) (lf 16308920467)) (node (lf 7583965257) (lf 8855337974269622157364) (lf 7583965257) (lf 7583965257)) (node (lf 16174915757) (lf 15973179502) (lf 16174915757) (lf 16174915757))) (node (node (lf 13758472325) (lf 286748) (lf 13758472325) (lf 13758472325)) (node (lf 106115288703145) (lf 131953073193006) (lf 106115288703145) (lf 106115288703145)) (node (lf 1108007568621060246) (lf 1044920335097200652) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 136905641320661) (lf 9076545763175022510100) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269907) (lf 94568939094044) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 1008893184392282140) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 1130522263792844822) (lf 1843423) (lf 1843423)) (node (lf 136905641107641) (lf 118761215164496) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 128104447402149) (lf 1135014320024813612) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745161) (lf 918829992770109486) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986864231) (lf 1044942876092203076) (lf 7986864231) (lf 7986864231)) (lf 3391773))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 101716973625493) (lf 16912449564) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080987069898653896) (lf 9372063014101892137072) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 69826572574767) (lf 107761266884616) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938911367) (lf 13087653934) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548443) (lf 112162400469046) (lf 1548443) (lf 1548443)) (node (lf 16711885001) (lf 828747553117241358) (lf 16711885001) (lf 16711885001)) (node (lf 9298276040563618382004) (lf 130851950936086) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15033958558) (lf 783713201077731358) (lf 15033958558) (lf 15033958558)) (node (lf 1663171) (lf 1116988373152940060) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 1071946881670430756) (lf 15101305041) (lf 15101305041)) (lf 2072701)) (node (node (lf 90068884478223274941366282) (lf 1080971124630487086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 1116992774421282870) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 1044943975603830854) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326245))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 11544100908) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1130512367248523272) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788341934) (lf 101164465455116) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 116561655005256) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 1130538755930636302) (lf 1827019) (lf 1827019)) (node (lf 16712130743) (lf 118758396592166) (lf 16712130743) (lf 16712130743))) (node (node (lf 99517145063557) (lf 1144021518340046878) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 783718704742776862) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 1130531060959739942) (lf 1925351) (lf 1925351)) (lf 3162371)) (node (node (lf 1433647) (lf 1144014371850010678) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 7527172396562072010796) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835915945) (lf 1130534362313244752) (lf 136904835915945) (lf 136904835915945)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p38283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ea868c68f0b9619ea85fc35b217d433e347867aa15f42bc32450cd8f021f2a865c1e905ed41468288822a19300cc81c50c782c6171c13f819aa18b173c861c35d07a20e5285fc051217d43060b185c903353fee2e88ffaa17f0f741c350b982c609dc0cd90b90fc142f61038198a17707fc07050b9913e1e64046509f86aa427a850d0a10fd5422613b8721049a408c84450b7801e007c2d7848f070d42d642f87e8895b161c34044a9895a12a428750b3a06221d2858c209033142be2c386daa0730d4c2cd847906e1130e1ae83c92071130626084fd098542b603f8fd2a15711a425f50a98d3e16bc2c850a788f60dc2852c5af091e40ea7b6c35b1ed9428e13f9088a143204443f85ec9cf300c40168e78a13f17141c6509da0fe426e02f909990fa022c84bc85f0f410a7e037809a853b0a74171829ea12b168c39d8618a04f0584813508982c64222849c1ff0cf942460b18279033641242f9508f8ef21a02846c0d10fca224c3d8508b8026003c09b50898b7a019c0cd508782c603ec13b819b210b04a43f387bb91061eea138c079072909b613882db04d9420e09d87530a6a0cbc3b78f5f029d3ede03f8fb68dcb0f642d28612892b1be424a46df81fe045a329c6e50af21b7a327c6530aee193a840c2e105b21dea3f7c8890fdd41fe2dd85f0a0fb16cc0c7507b891a143a83cc69f0db941de2d786dca0eb29b453482a514d541ce19c8296a0e3204443f506f81fe0472836c69f0dc141ae0b581b98bb606e2834c3331f91203e45e82d7103e203a400c89d1001419e3878295097911ae23586a6911b2284446506584f2066a831c1ff0cf5418600e8590a0bf0d54035838ca0bb1f6c447c883111d416e16f82f103f941660b585d70b21415e33f8798a0ab0e94822505381121f5e3eb905191421e6a827c8790feb224c3fa504d8bde412e0cc90498cfe21d23f8c89f0fe1411681b90450111411e044882b9056411644f8798a0870ef41d18c7ea083078410b503f8d622f4a81ec4811152213644e884ca0770d6c1ef9039808e0e1a352c5910eb61a94287503786aa20ac1c6503587ba184a452c52520661e3e452878f10c61542819c5250ec1226e17f834a8f231e4444d436f86a60dba818c89f105540be27d850d083d2f6e13c8bda82eb05840ba47638ea21d8a816c2170cf51a863ad86a0a0570d4c2cb83af06dd40a63d487d88d431a8428750278492166401d8176a04b165c1d985f0a0470abc3f0889f1005408636b8768a03f03fc08c501d87ee1454203501b8a920d0c3bd50198a5a0dd420f50178eb215143858778a02b04ec19580cf02a1404e3ac86ef0ef1404636986c30b21403e1858766a01b21a4435881aa0171d6419b877aa01304e42a8847d0285401e22090058cba3d1a090c7570ed21a7c2d485908237046c00981208f0b05a402285b104c2071c0c64783801a1e143c150038aa61dc4800cf5d10c13ffe1a0877c9ffb169c0df86169ff705ac14681c3036d3fe634385b70be53cf62cc8174892b0cf43bb448b891612542874f3b847a0bda785c6d10e913c2611a82989e0f3cec7838f090e323c2a79dcf3d1e761c747a14f3d8e4a1c6c79e4ff79fca20127fac89f10e91df63ac877c900f220c4034ff386b605a402980289fe311a42874fef878e3ec27f6c1e103f93fae67c8cf70a1d3fa67f288769fcf16cc0298384904f217c4134fe591421f5a7f1c24305913f861528a829fbf0f347d8c5cf1fb91f7e23d8afe8f1b1e343ef47b58f1a1ed2052c1410149214e44188528f933ec43e44fdd86ba0e527edc5dd04313f4e1ae8fd29f973f2c3e44fd98caa0872217c42f1ed71e4c3e747618ea21d82421cf6b10853f5e31086769fab1d640dc85d70bb61df27e9c5dd07293f462ed81b69f9f05ac0dc4fcd81fe04da420c8411f9722cc4304fc983c208727e3c52d09393f167d985529f8705ac2ee81b89f8314a4225841e9f7f11a425147a991261ea27dec8b310811ece44187b29f771a7c36d4fb99142208a7dbc5dd036d3ed63c088628f271e4c4214fb39ece218a7d8c8b311453ebe18983509f5b209c42f87dc9f5718441fa4fa98ff622743e04fa783c23e0a3bbc7590eed3e9641188a110ed3e8e35983070ec93e867c986210c953e7e3fd889d11513e762e98f950e1d3e6e2e986769f33078410c4f978b9a184a30ec5750e1d186e30d85750c393e562c085870ced3e4e2ba85770ced3e463ca88ac9f1f174c38748b1916222cc44248878f26221a7bdc3091ef53e367ae88a29f173d9c7c2c3051f093e263598aca9f0f05b40b782f69edf1d447b74f858ea214943598764850b0c7414247ed9ee60d2a3dfc8150f03229c3df41df8f021fb40ef4f8382f20c540fe47f9914e1fe27c0c35f06c2143a7bfc1050d52127a7bec35d0baa01f41ca4f7b8a4a1d9a7bcc2351eef078418a82f69eeb04e429281429ee73d9c40a4f7185562b2a142c23105093dbe29287649edb16bc1c3481d8faa19fe44f87e08cfb19f42bf867e8f2f1e5c40e4f6b911222e27b4c469093d3d9e45388a49ec31d4c7b04f6590263d8e45987c89ec314ec09d865d065e1dc40a88f5f91761f4643587d09ebb22cc4584f5b916222cc40947958f2a1f127acc4411eaf14cc2a94f558272146417f81428aaf04ec29b8321029d15562ab84e90aa9) (ReplayFast.packedGroup 6 0x11404d519580e2026a8c9c1cb008a01c48c351919fca21dc2f7518f839a026a8c6c06b0b9242c28c5c47b06e146262cf81751f5a0dc28c3c5d10b4e46160db81b5031a3de40c551838b6606328c0c5b3031543be03990eea2ff01cc7d8517d80ba44428b3c03d22cd45ee10a91798bae3f3a811c2152045440e8819090a2ef01a41c6517586620d428b9c5511016218a8b8c1e90b2145be2d4874ca2db152c0af516b893604728b4c5cb0b421a3c30a516788f60db28b2c5ab0c91458e3c08f54a1e3019c8785161908e1ef22fad0f30d1619fc2fa515f8c42220a8aec5970e4a066a8adc113020545662ca87210be1424601c9090a2af166c1b8515589220e1a8a9c5971ef54546403800ca29f011c2d28384a29b15941b7514b893a4526282841ea28f211441245f590ea17ce2fa85650be545163458be6a28703ec01a9141813e1e0a7b6c4991ed93f5638d8fd4a27f15240ab513d87fa02926accd571ab2143a89dc2eb05413b4613b82791da144763c487e8a227100c1b7510f8e76128a881cfa5214d43d68538597007a21dc7dc8370a1e7018c88750a98b7a0662853c5970bdd3bc634586891de1427685a90c083df07bc1228786a123100c81550678e9a1a7c3a5505582b62b42826c5ab0709412e30487350e761a9c2c8503586720a62747c42508463a3a811c5d7036940863d9800ca03b171c82a50098a324022807c5db20cd3f562de90909f470eac84e4f7b8b7a413279ec5bd209522ce2de911c914f0f7488148a180ba408a44fc16b1fa9105e1ad8416913b0e9c889489580b2443a417c279105d224e02e90bc9113019c879488386b642a2440c06b21e921ce0b08f3c90e31d44807486b8eae4082434c4392039217e2d29034828704e40a1414b8276052a0a8c13b02a105ce0b0817282ef05840bb4145827205120a3c139028d0dae1a9836a86db0d4c1b6437386a60dca142c2a50509053e09d814e829b04ec0a6419d82c606720cac163032906660b18198832f058c0cb476d8ea61db23b9c7530ee51dbe3a9876e90bb1d447bd485b8ea23e8a3b2c7510ec91d9e3a887668ee31d4c3b8481f8766429a3e9c81f0fa51f1e40f87c6901b21ac406483f90d621a2408c86b107d1e2e408878a8f4720443d1478990be1e22419c85f10651eae42f87aa907b222441e47fb913a1fea30fc8a70c3d202e453880a8f0f229c3c3483b914e20ea423c8b3108d1ff645987fc90b3220c44a4845912621123d3c8a10f4d1dfe44f877e8c3f220430f457390e615ca42bc8710ae513c642e84f0908f215c278480d90b613c2405c85909e1119e423846685af203416b478790160b5a006c78700191dfe3bf800c8f131e24006478b8f160032860c06b218144e61d490e284e30d74138507d82d241f2235c75b08d542062a09080a02b14ec80a4ffd8ba23ff2081c13f02051a9e3ad86a68eeb1d643ba47798eb21de23bdc7590ef506d60b581b4836705ac0d943ff86be0ffa0c7c169031d06360b4818c831305a40c4418b82d2062a0d8c16b03610e261ad83888ed31d5c3b4424182de09020abc13d02ad0e161ad838487070d6c1c14fd180f63f427fdc07b1ff544de19e9016a0371d6480d4fc380fe3f0a7f3c35b1fcd105e20b8384a26b0bac1728298a2671a0c33b513181a21eb4410511f8766447a88dc1c11f6d066e2de81632236066a897c3c91fb944b62ec8fdca25701cc7ee50a7807a429a894c073206f17547ee4ff58b7640dc7fa907ea1d316ac8744f7986723de23e2c7c505ae21ac406512780e2070486b47eb90221faa892c28905ed412e0b18ff90412412a826c16304121a1c8265123808e0f7c14f51218a8a3ffa88fc03d204a3e94853511d8e36419488dd0490be13f460b582951fa144663c1882ca22f05ac14785db0365435e0b590d69097229c42550a786a6165c853507b8066022a1c6c3550719125e24b907a86e30d4c1b8511582c6066a878c1630b7a43c20dcc07b02d60a540dc51138b2a1c7c83f4fb782d63eda888c02f011542c60b190b09f6f0a347db510f8b7a42f2886c5970b6e1a1c2f750d78bb6435a838d0710f45442e82b80848f431e84115885f0fed0e562e7835d0729421e0339086a21314b424f4395872e0e52417c05d0b8e1c5c41750038a6a400a883c4c9163544160e2809aa04709e48119064a207011c04d47ad913e1eb287fc05f01f643fa3f0c7e10455440607081ff045543fe13f9085218143f6021809aa17f169424890be901322cc40482d6a1f70c5413750bd82c642f287cc5a10c421a3c32650f788fe2f4a87ac27721810f561ae83d4a1df0d742e783d587aa0e5244bc16b1f6d20be832869b094b1bb444b87ea8943128427a84a48fe301ac87747b1905e224c3d880d0870f0d6c1c345778aee19ea27fc50509fe12ea3f0c7f10fc11ede44f87b6a1e715a42b290f184ee066a874c35b009a43a2877d09f216a41960b19064a1db160c2c28028a16b42d441948239046228486f50eb86ba168402683c721d310741c250e78cee43963778590a1c7017c84f46a38d460bda870c68f21a5225e408889690df22844378572836f05ac0db4891913e224286fc79b010d43762d28618a1b7000c09450d982c60174832c5c720c9023e310864c811b0234000808ea1af0a3c0db50d586a600cc1b850d38c42)) (q (ReplayFast.packedGroup 6 0x3264722d0c91c8a39249a9c5a90d3e38fc6c693518c4241629a7c35d1bdd4d362d59344a69716e438c85f0a693060c0fe53478b560f5c9a2c41507094d0e02f808aa6834cb43b4533f8d921da299ec27913d143b609f814121d94cee17882e7028204f42e585d1043203825f7c47b17dd4ce62d0869507c6184a1eec3dd05be13ec34a8415265a1da432753378d92127a99ac5d10c314cce1e59036a663016c042532f813e02da996c5a30e76184a995c82926531e8c046532780be050409e80e1042a32a4992c5c925f14c8e6df8d6d00ba16f497c5321872e0ef48fe8dde800f02dc0038084a63f4c7c6eb83bb1bb54c7e1d283a91be94c7635c810f1a454c6e0a0813d26330854070531781d2087298acfe50fe546fe11591bf0fed4c4e6998d9126230a34845530f8a6e4b1a986c141027a0384680530b841608aa984c50d0a0613ec2848141027a485c983c0e11fd54c162e881b4a60703b410e5301a602082c1038d80a603143428184fb0a12336c1048feaa5ff050409e80e0a5fb35b41038ce2a5eb04fc0a092f4a5f7026430783eea5f3050409e80e103fe46ca97bd05701114bd60c581690af600a24d9c321069526c609f8141136226cc01452f38cf603b410b52f186b63742435c52f062e21aa977c0b302894bb631586370b2148be21c85150166051491792d4a5d7145c3f68766a5d3151c37f8133097d4b9e18e828106964b964008816a5c705b40b58216a5c311341bc83f4a5bf04b40988028a5bb14d43a981390a32202a96dc4c1098a11a427352d988d2135c24e52d784ca4aea96ac51508114b4e31a86290b214b4636286d50b214b3e29a923320021542966c5810aea1b82919c32924654b2e7da8552a59317e41c783eaa58f054478ecfcb0aa1399678e8e65073e3caa047c691011d4b161d883af1cd94b0e7908e5f077a3c92960c19f04354afe3a89270a57b188c1ff52bb8b62063a95cc341043f1bdc2a287788437087c172821aa56f067c14e52b58ce24ab2938d2710ecd30d695a8c41055230d295ac2ab054a311a959c19f256344d410c52af8a824ab61a0877aa5573d9c91e52a98bb606ca953c51710b54a962388102a54701dc0d852a18cbe4a7e197853d0ee14a762a2900aa53716b40c55251820a494294cc5210ecd203e3a986eb0462203c3b7529783da094294ac0c71fb14a4e37c8778a523197c3b6528f833e0862946c51309961532919c535246521c629088709f3f1ae47cf44958ce21252204c3f708114a2e3658768a51318e43168590a50f0c8c3b752598a724962942c8af24794a0e18386b90ec9497629583190a820cf43bc877b0c62497293cc0bd24f14a060f08341043949fe29d832f24b149f60bc8266a4f7197c3b85279817200a293bc179039d49d611a826aa4e716ac1c35271901a22b2937c6e702460a72936c53d246949ae18c92698a561da2408c8110809499e1fb8404916322c4346526584623e7a931c19105053e7e1838f9f0ec949862eb81b2a4bf01dc10e525d8ba6048292dcf5d0ee1213e3e3884ea4b319743b85257861a14943b3525582f209a2929c46909791cae26586b70e554946354826aa49f0fdc218524d915a20fc2a6524b9ed610c2924c32f0ede3d7c0a84843908610b2923c6670ee13e7e7cf8254a48b22d47b3885aa4871dc44218430a483147491fc6b10ec948f63589032a4773e343b25239901a22ea91bc333043948d619492338dd61dba123c231101107d612381f4828f0c0c28d80b3021e051a918c0db043948be41e87c2a45b17648954811902222b2915c051209948a62498652a44f048c373829aa44b067c10b522385720aec30d41898b4e0622910c05d0752487e2e49044905720ac1c6521d8b3e468290dc5a7243301140c54ff7a36e092c7fb521780b2021290ad19f24271f5c046521181fe3fca907c5c90331483682991a0a41747542f9520980ee45ea903c03120a6479a902c5bd0b32480e34585eea4030d0c2a48778a3ff15043bc51fd80f240da8fdc6930c2d455e23f9156a04701dc81151f9813e065406881250f0547de3cc867f112947d601783b5231547ce1248172a3b716cc8ed51ed8b3a093c8f651c7809e471a8f8c1bf031947be03d828d036d47b60bb91bf0fb947ae02785b104ca06328f4c439164145561e29154a3cf16648d051e58b66014c1c451e38fea08aa8f0c5bb075600c48e7c599239d477e2cc85b70d0e46448d051dd805a0164044411d81fe097c08e51db80a60e1a255c4ab094e143a8ecc40106dd475e1e18416a3ab21f48e9d0970119474612f8116a39f42642f751cd8b3e462a8e5c5a507b2105a8c3c053230d3db60288f6c882f013420b5187837e461a8d4c5a5235142c62e190b0a3931e6404251c78392169c8e2c25f0319470e03f8feea383170c44951b7849646da8dfd097010946f603e8fb0a37710048dcc59f06dd46b62e791aca36f16740bb51138b3e444a8dac23505353fde7fb82aea36702248d8d057033146be3a083e30c3546b61e68270a357173c3a083d10c3146a61e38384a34f17740da51a58d160e8c2f747a58efe1e9405b51a38802117a8d0c03703e605d28cfc03d049205da8cec3e9008a072c14f42b1900e0ac28cdc06704ee44527f4c03f073a05dc7f4907ea33308d419c829aa09f08ac82785f2a32f) (q (ReplayFast.packedGroup 6 0x3f4c5a249a18166041c4e989d70f0502d6343802d194a1e9c7f291e719b2027c02c820b016a26844d28bf9020e1e0a652c02d0f361fcc998930b26c13246016850d0a0613ec2848d591b66378c6ed81f30b32479c2d5841507061a1c2db87d90fba3f9424787f5212e21dc6f3822b266217b438981ff041234d46f581b91ae1309643f8c99028204fc7f983b71ba1307e17882e7028204f40708fdb04e130763cd808490ff324464c8d2d194a4514016932b10fe4c649ae4b5d8856338a43fd32b193232446968ca5228a050409f8ff31c0a2d749b5887f0f4603b49b44b5d886a0bc428182e7028204f41e584af1fba1df42ee821901c24c042b08c25183a307c5c78b5d0ea61974197851920054db667b8d1f1a8a225407d8d81025209cc7e7536b9c2a44346dd536780b24d9a9b4c02d23ba02249b3ccef00b64d862588cd4a6bb050409f8ff31bc636cc9acd1d522194cae6488d2d194a4cac70286210b5a05a428182e726b2376c1ae85d50b2219dc3808778a6b34ccc6f753539b764ccc6d9532b993232446968ca5228a00b498c5145828204fc7f98cbb196200cc8a2932b19854516343935c994b34b464c8c91194a1a1c8a28cbb194e330c018932ba66632cc98cc5bb208b017c82252138b56484a8a2cca50d0e34b464c8c91228a4cac02f92071ac94516286850309f614249a993331abe481c02c80ed1fd532966968e05193232442f08ca5005a4514995931926a74d9c6ad531987962f9c7e9cfd303a545162dd805f23c202246ad909710fa17bc85385930b2a35546b083d7082a426e2478382994b32ec653859900624d649998cc30b6e17bc8388ca49a5b32646488d2d197632dc34593529a5b326484d8d2d26d64c62696c50d09f6050409f909b1fe6107c2d6816919323814648835d00524d84310864d03d605ec8a28d2d0f3a1fd49b4936b8d16382a9b4c22b01ee4d8e0ff92fea28b17846fa83f522894d866488c9921364d843458141027e05a41ae80290a1a13ec7f9841f1c0a2a445878a5b02f602cc5545361828204fc7f98df51bfa36dc3439362a1373264648909b26564da48f391df26ce1f749b090970d1634b46fe53699932426c9958e051922356c776868b26d2357c2db91031aaa0f1458153699dda32446ad8c9921364cac696879b1f7242446aa83c526b747f407b509b805a050409e85bb00be481c9b44e05993232440a0813d0d06426c9ad802d1c0a4c6499585bb00be47849b4ceed084610946af8cd925f2038410a8d50a6571784286850309f614246ac920723be017402c805b1bc635c46738d35204645ec14681d8a64736cc8f08d54a63300b42f0813f028204f47f9932b1b6636dc21184251b86338c98c9322a65700b49958dd70b76017c9ab4e059932324484d935b027e05047028df526ce356c7f98dbb26574cac8485367a40e477c02e80591c2a35e498d8cee9c0b324464c909b26b617847028696a6c700b49b1887710fa3ee484b909126cb4cc42588d38a6c7443485385b9095e38ea702c68326c20d74016813f028218842ea8d2d0f36425c7dc887d1aca05a42d68ff326c616446e89091214e455c2dc8e010d3e38129b1c13f028205a47f98029009e345c8488d0e9a5b00b48ee808900ba016c2588d2d263633529b0c1f323ce481c3ec805900b61fd411581ff09624bfc66a535b8d0632ec9a9d35b26ba329c2cc8031194a425c43e85ef0b7212bc9a9535f8242194a652c08900b632929aed35b06ba04fc0a081690b5a3fcc0148cb10056013c650935d266232962588ca4a6bb1e6c84b8fb910fa455c88690a7198e330c2dc85bd0c42332c654869f20b14d6e09f814119664d642dd805f1fe632c40199357a132429a84dcc9926ae1a44341850d0a0613ec284909b26b24d6c6ac91df1bc54d6e34191e11ac94d666538cb323c3017c8f0509b8d2204fc0a08ff326b232c46618cb30066426c8865359828204fc7f9868326b6370c6f185bb26b14d6e0a0813f1fe61a0c2db93591b6610ac0768ce2a6b300b4853887d212e4774044805f01da339a9abc6910d06326464885e1027e05049ab8cbb1c2a16dc8ef8d5b1fe636ec853887d212e47740768ceea6af1a449aac3cb027a0bc4173814108ba11547ee90ed0bba0864070930116ba2ef460e8c1b03a605fc0bd8c0d17f60c14917530d80d63dea6d4c7790ced33ee1bc80289923324464c8cfb1ba20bc409f82df02823fcc0fe8da923aa4c3236fc0510dbd4c360a0813f1fe6329c2cc85f31ff241fc3458cc3196632dc1e190369b5336a40a0813f1fe616ac046909710fa17cc7fc868b1abe3bb4909c415011d36a690991e699f704fc0a087250e3e1c646e88ff326a64c346638da91ac2481c8ef805d00b238dc6c28cfb051e45ea9a9cccb1ac6481c8ef805d00b238ec6c4931b19f94c360a0813f1fe60d6c6678d65240e477c02e93529923324464c4e459c8a175c2e98d889c8b38ec2ed8d809923324404687190f36425c7dc887d221a4c342dd85bd1bde0d74722530d8f3240c49a78def06ba425c43e910d0f3219fc3cd8fb91c8a225402e819903fe4c329a7c05f071932462cb813f269e17c488f887710fa3ee47f29097011a31946358039243a0dc481c8c7108e632440278265023d4d3e9a7879b011a32629a7cfb90b7a16ec2dc85b7269e) (ReplayFast.packedGroup 6 0x277e35e8768938b00b41ae813f028227140b48029009e277c02e80890f361e647dc867f216237f46e18d1f0806459c8628e1493bf27140a0813f06ba05a4014804f0b9e35d46b68d09080602343cd8fb922ce430c6bc49c5805a27146ba8d6d1aa2276e90e8fad22252716016805d01121e6c3cc8fe50cfe42c46af921d1b85270e7f7887e930f0f1c9ad487f87160f7405a813f028232fc6448df91afa00b402e887f1c4e261c6df8ff31aba03dc990920d0aca4be24c3c05d005a100c1d880890f361e647dc867f06de1594449819926c633ca43fc05d005a04fc0a08689041242c43f287e90fea425c115808903e60ec46ae8ff31b7d0f7605a83dd1c651b969888d4087af0f5c84d43dd99320b7c17883dd03fa1a5443f82e701da08745dd86e507c627147fe930117791b9607682f110fe0b9c10e8141027e0b7c1ee81fd1fe63f4c34a850d0a0613ec28489870b6a17442e785cd2602276c4e1877d0dca2f245e2865d1fd5261e5dd80ed05e221fc173821d028204fc16f83dd03fa3fcc7e981690d2a168427d850921ce270c0da9301130e00a40c1804f093a276c02e8b45176e02245e08799021e19fc68f91c119a5261e980898693b736046b889d18856336a4e1c87f01da2eec17882e7043a050409f82df07ba07f40b481eb0d2a04f40bd8179037e023401493010f3a25144b089df138627443fa844f08b20c14308822913b2276c4f083210a460aac1a5900d1eb1439e0b4813f02820d741e690e69777050409f82df05e20f740fe8ff302d21a542d08397177639e41ae85cf21cf00a40bd8616977721fc07682df05e20f740fe8695072e3ff498082e7043a050409f8ff30b420bb487389c50c2e173c2e690ed0532060c1a8914517762edc1528bb8a28b36541cf8d90938b1a5416f82f107ba07f4873887f01da3ff498082e7043a05a42d0813f0a060bb40a0813d02f605e487680290c2625144b089c31c0a1cd418289e50ef60d4414c856113ce27244e289db065e0a94975504784324bfa7edc5a105be13ec30b861b0afe1cec3b486489fa700b40198cb087bb21fc17882e72606411c97f887f1fa64c041ee4fd385be0b9c2e881b503860d421eec3dd19323f4c22784531fbe451434a8fdb24561d04911933900aa43b2915c2df05ce0d42911c6950a0604f43a0922326723f342e692da9fb7168473c8bbd039e0b147cb8fdaa28b451473c8ab6a28b1a5416f82e706a2439e0e491aea08f3f4c09e845302bd3f4e34a82df09f6193c3b480ed1fa540a639e81c30c293f4e178887f05ce087434a85a10c9a15fc16f8fd3036a1854980873d175e2f141a8822717753f4e7e983cd07c621fc17385030d2a1dec0a0813f0b4219342c4858b005215fc2c383dd09f6142430890290e1e403c25e8291039e013c0bf92d90dc140a67e983cd07c63f6e284850309753f4e34a864f028204fc2d0864d0b12162c014802b0afe0f74309932d0e5e1b2c3648fd30312046c02a4fd387ba326443f80ed1fa638ec6c08cf70b8e1b927e9cd8d0b863404372c05911261fa484b8fdf1cf202221eec6950b4213ec284841507b248ac1c1864d0c9e15fc1ee93370dc9329681480b683130b7c17685d1037e18540c492f5036e1b2c02782b704d527b639e876890ff188434889ed194a21fa73cce7907520e7c6dd4e799b660ed46ed4e0585be13ec9a04da9806200b46534d2da52619da652c5a1011e192c2e582df0a060b9c27d8677089e184c3b4872f0ef121fe4f69213016a32fc6448dbf005a21fc6ae921d0b3e1f7484b8ca5241a477402e8cf3263635f2652c397073e40dc6ef487f991221fc2d6808f194a34b402c931b19e534b62d6808f0802484c6df80890f361e647dc903106de15942cd8e2b19de346c8b38e1126664d3c6ef4cef809e4b5a652cd7d089e017481b80891bbe1e6407685c9192319fc4498cf2984b4b443b449ed816a27b47194c0f80be411c89c49ed8b96303c4f68735267130762e58676981f140c2e586910c420b9c6d449ed8b961a4416f82f103fa16b44f68615037e1a4431085cb05e20b9c97949ed8b96188434882df05e207f42d6887f028204fc7f9816909f61424397849b0ed21924607802913da3e0c227861693db04fc0c6811f0c22283450789ed263a251a607c5cb02d2005c87349d38dde19da43fc141027e3fcc1cb9037193237441cf8dee816b0bc409f82df028221fc05a89d317f23fcc0fe921297f30e5c81b8bf9077e0edc1d5935297f331f41ce8c7893a702d443f839713a632041d1935b18f9274e0a0813f10fe275c7f980b5072e0ef41d58cb71cf23bb46eb91e723fa1f746759097242d02d643f813f028202d44e98ff313af275c1db83bd1b6d275e64083af18f1274e05a887f19320efc1de83ab1bea32dc73c8eed1bae479c3ee909726c926869988d38816b21fc1cb82f105be30940fe8c99077e0edc1d580b51976329c6588cb3006216ac20a922b0706307c650848f193e331c02c91ec816b0bc4173802d1922307c10e80b51abe479c3ee9097261102d660f868713a602d46ad89a119dd274e3438d551342338a05ac687183e0b7c17685ab268e10540288383091e09bc05a8d0719a626860f991e7262a4c2a05ac2f105ce307c10e802d0bc202d40f98cd9013e016410589a50166303c4d08c1c934b)))) (q (q (ReplayFast.packedGroup 6 0x339c10389d8816b04fc0a08981130600a2003c3dd1c1632644e28007016a0f741e88a09086e15a43d0840319661e7449f47a19b66017c21184251b86338c310868f0b9619ec10a93251ad915a60038c99138a10ec21b83dd080202d41e88a090a1a0bc409f82df0a0613ec28481411fe607f487c893f0f4235646f181f30ad2474c3fb47a18a1a140c27d8509028204f402f8423084a357c7f581f301c202240ff87a0927f24fc65949c5827e05046d48ff31fa5001e0038c98932b0b7c27d86130c2e27b40e7417b8b422652003c0b507ba0f4450485a10a1a0bc409f82df0a0613ec284814102f60e5c1d283b1263e32cc6d98ff303fa35640f980070ad2378c4cac6210d1e172c702864a8ad3050409e8689261608ac85d8ce6800f00b43f987f70f4e425c003417b87ba02d41e88a0902f615a4659493f8846330a2b4c13f028215a46538ff31fa6108c661879d884a4c9c64f456980be168417882df02e200c40fe80890f363ee48dc8cb10846330c310868f21f2192c5e48ca9084a172497c8c9e82f702d41ee83d11412143417882df09f600b40bd8171138a07f42b4841f1b6643e45e8456987ba15a40bd82df05e205c40fe879d15460d6c16f82f102e207f41ee83d10a1a04fc0a089ef005224fc4d680f7203226d46f78119132927be16f82f102e207f401683dd07a201441bc837f16aa300407b89951a26043c04687d702e526560168141027a017c211920d011215943cd8fe502e6038497c810f1a12347c0cf917a8f3b04fc0a089811766260c5d88cfb205d05ee1ee80b507a2282428682f105be140c27d850902f607f46ac802d0b42108c6af86210d1e43e4325902f17922f020bdc569005a0f7405a83d11412143409f84fb02823fcc20f8995151606fc0e48d711b2a0174044879b0f321e743d3867f0fea4cbc858817a93b7370c4ed8ce2932b017c28683dd09f6050409f8ff3083e15a401680b507a228244ca808908461e6c3ce87a70fea4cbc5f1817b837e05a409f814116d6188434785cb21f219ec0bd817903fe00a44f7822914160aac3088a1a97c714341ee84fb083e02d41e88a090b42050409e8be307da03dc99d80e103fe08ac34184410c2a13945f849dba04635b24cac02d17de26544ed850305ce108c2128b6b0c42172c8b487370ef21a3c33b4b6b8a1a0bc428182e709f614240a0813d04324c1a4edc141027e3fcc01685a10ba206dc7fd8b4b04e61a3c2118b6b13b635125e8c4231b852d2e2e88ffd0c2a1d041f6499580be00b40a0813f1fe636440b4808917662d2c4ca879b00523ee4027818306da34340878bd097df017c0df81c91ad210942e492f919bd2f0602f8bfa8ad302343cc867f0f3607cc0f5802d07ba02d41e88a090b422f045f784230ad2357c310868f21f2192c8178bc917f7354421285c925f233625e4c35b0b9604fc16f84fb028205ac82c802906f2277c309456988460d547dc81eb005a143409f850309f614240a08ff3083e43e46e1836f0aca15a42cd8e37084a33bc7f58d1f25f236040df8bc897df3ee40f981eb0a1a04fc27d81411aae3fcc20f8db321f20d4c1b78de30ad2166c8588de71ae233bc0df8d1317932d2c0548bc897830f7405a83d11412143409f84fb0282017c02e8d711aae3fcc0df841f15152eee016808696d7357c6d291c71a3d2826286813f09f6050465f8c891bf2377c01683a506aa017c5dd8bc103e635740b48ff3083e0fbc6df8b6b1412282c0548029009e346c86f8bc99f721e0c084836c978332fc6448df91bbe2eec02f83a5005a143409f84fb02822f046ae81691fe6107c1f78dbf16d62ffc5058029009e060c68d8c3d021e021c828836c97832eec02f83a5005a050409e842301124834713879b0aca1e9c9978cf325f2038410a8d7c9777017c1d2802d027e050409e84031b7e3fcc6ae81f301121e743fa84250876440467949db80b603ec04387990f6e04a24e2c3b113b50f4605a83d11c6521fe0b581c317750f462d0887f0a0614241e881c31f6e46ac86b84be9387270c6dd83b11be9270e1da83bb1b6d0f461ee8fb107a20b7c173835109f6140c2b18987827a057a43fc87f072a0f744e18c8118ca21fc2e785a106ba143409f84fb0a1205045e086210d1e261c0b48ff30052107c63c804f138a19342018c6b07a205ec642849d17dd261e43f8bc10d1e18841ee85a10a1a0bc416f84fb03fa261c20f864c9783270c63983dd1902319443f82f1027e0b7c173814104323234104868917823fcc1e381fd18e207cc5fd4bc19902319428684fb083e31e42018bbf1836183c6134bbb8b420bb4284862122d2164439e87370d4d270e1ee887f0b9e16841ae850d05e204fc16f84fb0282270c654805d17822eec20f8fd3196202243cd87991f7219fc8588cc30c421a3c4e2864d0c920f440fe8cbb02d240e40148591198e05ec35e916897772f044e18ca900ba21fc09f81411fe60f1c5dd8da91986022482b90b09783270c65483dd196e04fc0a08397076232c47f98bbb1b522edc66149c390fe0e544e14bbb87ba4d6a5dbc05d221642c24f0cdfd0762370a4e2c5a105e204fc16f81410c421a3c326861703fa05ec0b4802893870f7443f85cf0b420d7428682f1027e0b7c27d81411386107c4e286210d1e193432481fd02d200a42c8817b22d2) (ReplayFast.packedGroup 6 0x34b45f78e329c6f3f143b3493f803a007c16f84fb127d37d63238453178e2f0c2928d69861a3d647d987669a5b10547f34d0d85ce001c03c82f100fe085c31085d50cf61a4407b41b385e20b9c03b821d036533be0258cee99f70bc4173911724be435a418c5ab06b6356c1df816b0a1a04fc28184fb0a1205040288c710052356403d85bb1a5645dc418885319f649cc1c4841507e533ee239849909a61c7c6b04cef8b5a07ec0c54ccb812602d2663c0e3000d32c60078041000d32b616f84fb0c9e19342d48768994f04fc0a085890b1600a205ac0f501de02d264fc695235d3216103856d8ada472263cc56d0f3131ce1038277242e415c0ca43d78b5e0f5a638c13f028205ac03f802898d7167c01f8c65a0a605d22b6c1630f5a19fc0cc819501a215b4092877e987b14f40a84c2780f24bfa612c07701c1306e4eb93571b6d30066fe90b11ae92ffe173877a97f740545f8cf6506952fbe1db83bf1b752f8e5de80cf17052f465d98427179310946f14bc180fe469a5d9c50d0a0613ec2848ceb1fd6108c67349c5800e01fc03c868300ae1a444e29301005a46fa4edc56102bd271600380571952330c3f0c2090fc242c24d8c2771771269e81081109307168430b493f984a19222b4c13f005e36a48e88ca087b700fc2cf89832439047e2d5804707b64d12003c0b501ea001a05ace0b000e02d40b589b1027e050408f8569038a06f449f835d134d24fe49f8dbf1aba377c201803903e6167c0ba839913073eb41b7493f8a1a140c27d85090d1626b449f9091220620a42dd878d23ce356249fcdb31aaa16ec8f38599232115a600380b502d626c449f89830ad226b61d183af1b6515a64c180b50ad21954003816b136206444d68db3084a276a4d6c0b5130624fc34585690bae047c16f850305ce142409e84032122209442284490a96057c1a890d723de13124c1c0b5000e05ac2b485d7027e05041ae8bb3005124fe05a850d09f6001c0b589b1083e15a42eb81b7127e408c08f82f1027e0b7c0a08dbf0806260c1ae8029008a07f46ae81f31545260e67984251bbd24fe2eb86210a060b9c4c1411f816a15a42eb86210a060b9c08f81b7127e32fc4c1c68f1a5a45a249fc0b50ad2047c8118c9f0bae06d40ff800702d604fc0a0893f008a260a49fc16b136232c41d7868b193e04fc0a0893f130700a41ae8425196524fe653816b136232c401f85970086328449f90d7199616e485390f510ee21e423f847b1fca1fd46638cbb02ee08b439f8243068e0b3a49fc0431942329c16f82ed195a099c1248097179d047e00380b502d626c465881c5038206f465f8cad194e025401f8597075e04fc0a0802906ba32cc2dd91a510ee3ee47f2837102ee409c2398243023e32822b4c50d000e02d427d816b1362107c4d6856905be0bc40de81fd012a27122b4c9ad000e02d40b5813f028215a449f8cb71bfa37e4343898306ba469c01481ff008a3bb43ecd1e723c61f624c1c93f1bfa001c6eb842b01d233aa49fc007016a0bc4173893f008a43b44c1493f800e02d44d685690a1a13ec0b589b1083e0bc416f81fd138a24fc2ee8bb3812e3f7249fc50d09f6107c49f8b550806025c5ff8399075e377a5aacbd11b65271609f8141005215ec2c486970c9915a60f58b55138a15a25aac04525e927160b589b107ba27141d78a09997e07cc6ae49c582d626c41ee813f028227141e8835d005200ac0218a0903e635747788d5f0b6e440a504cca7197e330c650859f0d1616dc87a910d08f621dc65d8fe507a605dc0878b48938b0e2c49f81f30846357a4d6c007016a0bc417381c50ba2260e98b81b48ad332dc0f98eec87bb260c65840b587ba02d21e8c50d0a0613ec2848cb303e6356205ac56905be0bc44e281fd1c16001c1738217135a0f44980894313aa00dc0f989ed23ce1f643ee87a9104e02d484892fc816b16ac02380b501320e14200932f19ce011c876912e93db33cc1038d7c93ab35441038cd89287188486843d1935a0b9c17882170ad20b7c4e281fd000e0f442c289a3128607cc0598d5713aa44bc81747f79aa243cc6ae43d19c160b9c17882170ad2001c286813f09f605044d8841f07a21fdc01449b1827e05041ad8047005126b617382f1042e15a47058007196632a464f820706ba04fc0a087f721da00a44f68fdc8fef143427d8047083e025c04a8bbd086e2efa2b4ce0b07ba1fdc2b449a7812a00a23fbc2e705e20f7410b850d0fee0b7c4e281fd1c16001c27d89a7135a107c3ce8403136227bc0f9809717fd26c650489b0935b0b9c1788217134e04fc0a0804700522d5404c8a0913592d564c08a0983e627be2128cd893db02644c249a7827e05041cc879d008e43b4014858b134e433c98089a303e63a3a4d3c2df05da0e5c1d183a124e63574708848f092207cc7158d1b04de093c4d349d985e20b9c82347f787ba1fda4c1c1f31aa91fde2c482df05e227140fe857b0a1a13ec1ad841f0c9a1a0c70582e7042e15a43fb930121f2260a4e2ce0b000e1434178813f05ce13ec0a081691fe6011420f90ed00520f441ee82170ad21fdc98090d30d061a3c4c1c983084a336a4c1c5c9040e338c1cc910319e51fde4ec84030f3b10946714569884a327a1eec0e9000d0f461ae8007196636cc20180e906ba35c417882e7042e)) (q (ReplayFast.packedGroup 6 0x12403f85f523aa15bc6838d17221a106468f862126361a44669805918d607ac656456f8fee0d7463883dd0096475403f816b06c617d4046879b0f323ee47f2867f0f6e3a3c8ab881f112a188498d8cd91dda380443985a903d61934341856e99b34ccc6ad8e19197f21cc2d481eb011d22561ae8c710096012404182f105ce225410e8bc11f86076414685dd26ce01fc886936c912b031c88688318a1a140c27d85091fd6039c6fe45f58fee0f742fa8831001e0134024804b112a1a2c65f931b19aa165c8ea910d214e17cc6af8d1f0b721c4490a8e3b1b4a0a3c83581ff19b2209441487f50f1a08b40bb83471fc5336640f84af26d5335609e8d551a1e16646e185b70bde21dc43e8fe5212e409c9989312997f1a2c026804b00920d7465f8d551a1e338c2cc805901121e6c84b8fe510fa05dc2f7824f0b7216dc6e38dcb1b0a370a65fc68b009a012c0248015197e04f44148fb90f4621dc04490a700b2016c2dc8cd519fa0a548454cbf8d1632fc3cd808c997f47547f2859706e211cc85385f30b721c442b78d071a4e05dc12186b71a4616a4836456f8be61c4485385b90ade44347f2859706e211cc2ee835d22ae207c6b08177048632fc16f84fb1c324dac66c8e1c9ac3357c6b18d611b0b188434f85a920b132fe7f2859706a605dc087810b197d3366310935e997f2f1c2578cfc978f04f4522805901921e0a44ac08d07ba20c40258049009a00542fa87f7212e21f444a8bc7212e21f43cd8fb906ba35b46428d090d1618842ea9157214e36142dc85a91b121a7c2c84bc7a12e21f490248959aaa35442cb868b0b7a17ba418c5f50fee0d741ee813f028231c44188401083a2f1c66c80890f361e647dc867f205635546b68169112a00a403c8cbe99b304fc0a0805700ba00a40b48d50978f0f742fa88310fee0d746388bc7083a10043cd90971f7221f481592051ad920c63fb835d18e217d41ee8141018a07ac41888730fba425c5e3c08900ba01640728cda9063050406281fb06ba31c46a8868b00ba16f40448799212e19fc43e88952152429c41845f58fee0d741ee8083028200ac0198031005e31c4345882b0b5610748748389018a0f140f581fb1ab6341c6a884991ac21c7c2fa904f106332fc0ff8c269057355468785ad19de07ec0c7825f03ad1fde1ee8083105633640158033006200bc5e387f7086a20c420e879d81ca1e72418c141018a07ec6aa8d070b5643a41c4849107e51fde04181411a1a36a406281fb1dda355468385ab07124d1c24c8d5b106235843fb9049113933666f38cd9263237d2747c401175e34326fac1411bae106407380c519ce07ac0fd80591aae02243eb88729bcf33646f3879b0112017c02c80e519cd379e345850d0a0613ec28481411f723f946fa8de72056100406281eb03f621cc98c8d589beb10d4041850d0a0613ec28481410b5610748748389018a0fcc24781eb03f621cc6ac8d6100be16ec2ca808920e246926f3d3231b6605c46edc0e5084a32fa66cc621017a02fc0258049009a04f466c879b0112017c02e805b1b66344c6ab8d711a6a165c90a93111b2933667f28cd91a1e4c8c6aa86830b3205dc326824f0b52371a66ccfe51f72165c1b884732632344c6ab921522ae207c0bb8d951bce376c121873f0b520234370864d212e1a7c341887d1bd616e4853482b87ba20ac0b58cd92632378c2db868726b204fc0a08db306b601340148bc700ae473a6d4cd0d028232fc06280e71a8307ec7764d0d883210746db4cd982d604fc0a0802b006600c466c8687178e10ac65f807700520d6c99181fb018a10642118db6978f143428184fb0a1205046ac8bc71b6533660a08dc3178e357a65fc14119c633645e3c41d16d707ec0624b5580ba003c01592f8905720ac02e83dd16aa2f1c007802b011247dc5b54bc796aa01740a08bc70832031407381fb19ee357c0188ca9a3ee02225e3cb551bc6143428184fb0a1237f421280e51fd52d5602e81410d0e42c47bd87e10fd2165c0f59097011200ac0628419083a2d546db482b87ba05046b88d810d0e47846a881fb0096031420c84231ae90f761ee882b1bdd2f0e090850305ce1de2415c00700ae38cc2dd83ab105602325d7c59706dd28260d0867a93df02243cc90310b760e3249fc9ef1dd915b68af8e2a8ad333642158d5e87bb001c041807901ee020c003807f0ad2074c173807905e2085c02b800f13da0f0c1ee8d7d1aa232a42b68d6c87870f0c9a643dd800e015c1ee8e271abe330c6e1856d876e481a1eecda920b6001c02b90b10fd2425c0448bc7041e2ebc1ee83b7141115a6173800700f20bc403f821700fa015c0078083127e075c5e189ed18f215b42b48cf719e6336c8a98ce28ad315a43cc90970cfe21f464288952382389a642cd7d1b0244346b64c79878634b24f6c6210baa1a4433d456d872e34b47e98bc70ada0edc6b68d33112a1fa484b93308adb2f1c7e98cbf1a8235f44f6856c978f33cc1db8ce29787020c0038b7f80f203da5a2c09f190915b604f856c938b33ac69c8cb71aea15a4016809f040e31e22b4c08923ba15a249fc007001e16b40c581eb031a0b9c03c82f100fe085c041813d1a1a4c045bf8b4501ee14ec4e28bc51bea2efc2918bc3178e18c41c9893e978710d45a2830d1c6e2f0c2b08459177a) (q (ReplayFast.packedGroup 6 0x1684310868f0b96164430986770a060b9c80941b58d2a158422f40c387b24d32046c74103f6073a024c00f000e012c024804d0056023c17882e7011a030c2e883e30ada1b9410e81b503861fdc02f8893112a265443f8568932b2d746e14895801e001c0248d1f0856334a449cda50856337a43fd05310551fde6d98d131aae21fc6ca46e5801e193e07280068adb17440078007009a0e5c73c810b0d2a106470280bd0c9d0f8e04780c30ba2003c00385a10c421a3c37240c3818602340078007011e1684449800f1ae236044ec89d0818702340078007009a023c0c8805d0ada39e406183e313b24c043fb87990cfe42c40cc85c91bc51fde015808a87c71a5400780070b4218843fb40c3801e001c026808d0ada39e40c8804b011e168404183e307da188434785cb132a030a2b6c191011a003c003808f0b42020c2b683dd07c6224e310868f0fef172c372c0c30c42005400b856f85be13ec5e1867687c70644015800f13b22ecc02e819101121e6433f90b1179230021eec00f000e012c2d0869508320f8c1ee456d801e001c025804d0b42020c1cb810b0d2a10641eecfdb039e1d0499c857f017a1932085c10b073e0ec46eb410b9b660e946db408d801e001c0478083011a06441ee90c500ba173c0258049009a00ac00a800f002e16844e1810b0ada341c0448c6b0f361e640f58fb90cfe46e4858840121f2347a2b6c04d13860174025802b22221e6c3cc8fb90cfe42c42b691f506de356c70a840118d607ac87c456d809615942cf81991abe07fc00a80170b420b7c27d86210d1e19e45e180c38c92030c325410b938601746878d5522222edc8f687991b86371c33f86210b221a7c6e585c711264be4671408d811e003c7ef808f001e001c025810b0ada15bc026802b0dca1fdc44a808d0f363ee47f289a51b2247346a949a5801e001c026804b1aca20ac6e848959b76356c6ce887f8b3e4852415c59f233d1fde28485cf002e140c3fb46e582161b923fbc1c31ff621fc67d84be8dcb003c003804b0092341c0268d0f0b3e345c015808f011a1e6c7dc8fe5237205d420081eb21f2003c00380491a3e03942138cd28adf003c862456d8216023c007800700960124026802b1ada34246a8859f011a1e6c7dc918b218a35e21eec5cf001e001c02585a1027e140c284813d0d2a0f344c18613039e1cdc15e8741026e12fa1cac1c32355042e0078395011f020c17882e707ba023c1cb90e902160eac1de83b713ae2fbc6868db30ada003c015804900962fe46878d551b86307c10e859919c6016410589a5010a2edc3cd87991ada3f943db8fc302ee12c41398107025234ca2b6c35d028231c40628d6d01ce07ac0fd85bd19c635544498031103a21ca085c08f07ba0e5c8748dbf076203cc6fc408f87ba15bc2b68dbf0066023c6be810b1bbe1b942e4805d01122d5464887988dcb15bc0478d7d00ba0f742b68dbf0066020c3fb80891aba1e6c2d68cef03f6063c7dc81d704be098468d91571c55042e2b7808f1afa01741ee856d1b7e00cc0a0810b001e01e43fb8cf3011235743cd879903f63ee433f80c5217a0586200914c82170d742b783dd027e05040858d5d02d2012c014410b87ba023c2b78d7d00ba15b46df803301121e6c7f28fb9010605c42cf87f703a60dc40bb80491a36043c523408f8ade0f742b68dbf027a20ac1ae8c710092012c68d8d5d0b3e48540478da100b61b92047c56f07ba15b46df882b06ba31c40258d5d0b3e05840248d1b00fe00cc1a98083011231ac90a879b03d636847dc8fe506de0dc48ab918b02ee10042398e2b1c22090c087810b0b521cfc37085870c9a22540479354912b01fc34b931b178e33ca415c1411bbe20ac6ae81fb0096031420c8df901ca20c62128cf29057017c2b68dbf0fee012468d859f00be00cc04492150f361e646d08fb91fca40c41b89157231605dc2398e2b1c22090c2d4873f0dc21a7c84f8e2e8fef15b46df85f58b3e00cc0a0808918d61e6c0f58fb923b203122b6c13f02820d6c2d5804d083a43a41c480c503d607ec6ae80310bea35f40b58c710052377c02b8077011233cc3cd87991fca40c40ba842b213e16747138e2f1c8a15b22fac03101060174044879b0f323f9433f81750aca167444981991c5633cc0ff848f01ce309c1f9456f87ba020c0a087f706ba17d42b7802b006600c40178c711a1a20ac0628c851a8115be2fa87f707ba15bc4188895195a20c4686835d18e24c6c02680490096338c6db8d0f1aaa0164044879b23da3f9465f8dc6912b0f743fb856f06ba2254638804d0092012c6e1868719a922561ee87f70bea15bc418813f028222547f98c851dda37f46ba8599183522566b6889500ba27540444c858b56475a4ead301190920c6007805700fe01e465483c3011235b48fb8ce28adf17d43fb83dd05e20b9c0a083630ade20c4007805700f2085c654841913da03140f581fb011231ac4ea8c84995332a46ba48318ade17d43fb83dd106232b666c8d7500ba32b266cc2f105ce27b40738216995b16f465692f9195332a46754cad85e20b9c4f692f9042d20c62b7859706c617d41ee8895260220c402c8089190b1e6484b867f10fa42a4642483199b620c460dc05d1ef5225604180c71062039c2db86871aea017460d456f87ba1fdc1ae8c710096) (ReplayFast.packedGroup 6 0x3f720a0c71f0be1042e13b819a816b105432440838b2e0ecc7bd40498092020c64c409180da331a041c0b500de01cc2818509097a042c04180730169020e08580b501ea32c4041814105e20b7c17382ed027a01c4036821702c235c46eb8ce721e6081c34587e501221fd44d6822b0b56429481d90e903d60f44248818b031e071c135416180da34040a0808301ea0b9c03882f100da085c0378057027a02441aa839d074636dc6ba8d390b5640ec874816321e6124465b87e32286345a048c09117c5020e0418049191203d40418ddf009232246fc80b500da20c20a0c04919963262046c5c900d619fc83181988107012404183e91931020e2d08049010602342e88617038a3262046c0830b4202342e583e302f6185c309800703f61d0407781ce811b020c2818509011a042c037809113061734262410b80923262047c03f0b3e05d2046c049000e023c02083dd0119023e00380830b42012465390ed1c0a192420c810a810701242818509010617340478007193201bc262408f8d1e1a54024808e81071a3c34a80490106042e003808f81de023663e8c8108463232041c5a10092326404886190e820b9c16f835109ba261a024c13f0282020c047804902c20e5c0c4808d02d606cc34a810b06b643a4014807701ed06ce02481610312023c2b4808d0ba20e5c2d0808305be0b9c30b8e0503860d440d98077036a0f3407b41b5872e43a40858419036906ce1cb8007194e1924874841902150236047804902c206242b483970b42020c0d9868f0b960f8c0bd86170c26023400341b3809205840c4808f0ad215b40d98209045915b66b8839f074a35b49a38d748ad339e4061931e845b01240b0818903660e5c0478083045a042c87490bf000e015c07b80750ada1fa484b8569005a00bc650456da16230041d28d708ad326841d293311a6914362158dd6845b05840c482f105ce08640478049018606cc2b486951ba20e7c6b8805d21621f943fa87e30f4e0e5c2d080830a0606d407683cd01e61004673850d068e001c659932f0c36184c116808107a2173409a81c90cba37ac3be914504f230620d9cde3073e0e941d48dc31bfa4d1c70a418981060624003807901ee0d740248c711b1a023c0b0835d009231c40c4800700fa01e417382f1042e1e8406185690b42173c1cb86950c2606cc02b85030a1214342b68737097d15b62b683b5176e370a2b6cd3d18e63672286c2df05ce1d041a883cd827a276a0d9ccdb176e33da0c4c0e506ba0124638808f05e20b9c10b87a102c20e5c87480f313c2382c1d8842719c50586024808f05e204fc17381410ada15a40b0835d18e20f348d6821713da4c044e6802900ae01f407982e705e2085c98089cb139e02243cd87990cfe1eb40c490b11b190626286850309f614246618d811fd647e46a24161811e01242b6856901861a540c485a11b6617d4003801f003a015c044879b0f323ee433f81b300ee35c48588de30c42172c33b867b0fee07fc3248161033106ce281818909f61434284808f009215b40618db30bea32cc2b4800700ae02243cd8fe5243a35643cf88070f3219fc34a85a10dca378c8588d710ba206fc8f881b30c2a090c13982b70e220abc6ca45f58282106407380c519ce07ec02c85f51aad15b60c48def0ada03941ae804918e21e7402e805919b51e76173835d009231c41788217028204fc449802902d2329c2b6808f21d6173c867879c912715b404790eb06ba012463882f105ce050402b807d00f2085c3d093010f3a33bc0fd81c9018a1004449803301121e6c3cc8fb90cfe0dbc2b281991b19224e6998d6d1b8636442e190b88f43173c870479d8f421e746db8c0100664bda3d0c1411abe370c0188c6b011207ac3cd80c51f7246ea3cec1410d121e740f580c508021e8485887e9212e0224213803319c51e866a88d6d0062208c8dc479d8fc235446358d6c8adb020c0038b7f0092062400387a10ada015c00e801f011e16840418cb3005a02243cc867f01ee01dc6b890b11bc6188434785cb0f391e8602b801f1bae32dc638807d00f200b46ba8d39138a33ac6398d988adb001c04187a116fe001c02b8189011e32cc1f1802d01121e6433f856c8f4340bc0c4808f078e37ba2b6c0571bc642c46b8807717a106262b68189005a333a2b6c08f009206242b48031006615b46ed8eec8f3b19dc3fb86488adb01240c48033028207ec062841d0f3a34322b4c031006605040618fd31aaa10645b5418980be012404781410ada06243d080c30832039c06281eb03f615a463589948f4306242b6838b01ca2ecc5e8842b1bf915be0df8cee831315b404785a10c421a3c0c486490182192a0c4c08f0b961a3c310856d00be01242d082f105ce05042b7887f01121e6c7dc867b01ca085c82c87a1018a0624200841925e246e449f47a18ada07ac0fd80f306b6023c6b2805f071631ac3d08db690ff007c830456f8b961a3c310858d0b1e15ba3fbc62105be13ec5e1456d800e023c024856d0dca01dc2e586210d1e017c04487990cfe19ec0ff920f1b191b962e586210d1e0bc4173902d000e00742d085cb003e18842c8868f05da142437291690fee1a9c36086bd23e2416c32547f7803a16842e5801f0c42164434789d28dcb172c34786211412001a2b6d0450b8238fa1f1c01d003e))))) (q (q (q (ReplayFast.packedGroup 6 0x438609787bc938b0ca44e287bca1bf14f4197814e987b0cbc61e4fc786fe04547e35051a0a2011413350d796462c5c2668b00a1a335145794fd983b63f62867c4251d2d432e191853906963d6c91a50c98caa031c10d50c589ae11a4861c3751f8d42f62d4864a9b2b36543b850bb82da05ac10c505184ce41440c550b98b5a192a85ac1a3043542be3ae90ca9fdf0ccc7f750a988d2135c2968375093539162d086150afe192a097cf5d1c8a1d4c193813b1ec63d7461e906d018e20240ed821c825704bc0958028a13741ac03d8216a0fb14b4810506d865214f44eb827d029d341e3ad8d06a0d7087410b85d7036d418e18b928aa0c314b47f8469f8a6218bc6ce461d8d3e187436d505b82d205bc1344dcb8676372a829c8a30ecd35f629e832f1ec63d746be505184ce16c41354cd3846a334a823cd5d0f95411613485ad1a6540be45d8772a05b07440ec80711f9d40a67ae89d6841b0c947ae87fd041a2022810c4d91ed1404e2a38156a0073dcc8194ff3861e3a3a6b6c2351ad93fbe18783509fd7151c09981569fd317643874fe382461c2c8da4fdb8f2a22ea70ec7c71c393f4e28384f909393f162a48f809c33172c70c4fb78f7e0d2a7d6c53924853e8e0368071042d36763ab9201203615242e98d9c9b530c946d44f658712479402681fc9e2f0ccc1a84ef18b06162433b4e8f866e0d4273cc017004e04626c2c6e702463612722c655253d38fe3758f169c770c347ba4e2f88de1bc43608d349b030cbc29e8d81253d38ae1ce8e609bbf0cbc6ef4e27857e0d426e1c30d1b8538060538e009aeb0c342928d749c3b22bc3b24e198b9a1df270ac10504cd38462e6870e9c0b0c347ba87c7250938063ca88929bf308d437c82989bbf078410b8f99018e19546ef8c3c9beb087410b85d71bd701c40db4de783b20744038906a9bc701c48bc4ddf9ebe4a7a691c3411a45376e37c92009baf11e47814dcb8dfe35b6099829a83634aa47e181b100f61302665c2351ada3de43ad8cca9b8f0ce40bc82b5033e3e6434781d09b873dd48198d1f820a347a69ec549068634f26dfc3010ec936ee385877c9b6f048c0a74db38dce275a6d4c6eb25210836106876c999708d47bc83390eba332a6d2c8970435348e33a86731a451e8680d86690f4136862f4872c9b3b3e040904d41814e051269ecd411a7a339a6ccc539248d365666c88bc9b2342b42604d89912e13026c2c9d71b033d7c0a74d7d93ae489c0a74d638646358a6bcd29f252a30f26bac7671f22224a6b8c75d03ca0bda6b6c315030a1b3c1344d63914622bc6b0c9c519b1357e3548c8085ab18340bc81d0841b0b5410682829abb3d9c3b34d5b827e08dc7bb4d578a4a0c346ab81429ab33bf476c82771e19355e7c890329aab1aa43b24d538db609b26a2cb2305522b8a5c8c31f06422e426a0c1b9113e01dc3ce45778aea15da69ed209113e01ec0ab42f185d60b741788d1a9a730bac16e82689a6b08e43534d3384d209ac027818a9a4f1bdc8904d23862a3ddc7c382390b21347e354826e99bf1c2466f4d138432344c10e4d1b9f0e45c417b4d1786420c745cc4d1380ee06da687c17903a5343630586969a0f08e417b4cfd86b60d741f54cfb85ee3e1c0f2859099ef01341c44cf380e206c2675c53b02a1095e12b82f699cf15241a1877c99c719d42c84cdf8e06164266dc31d0fd933663cb834a99ab0c840a84cd386760bda665c5910dfa06ac14c46fd8de61bf42c84cc782f20762661c66b0cde164265fc03b23d932f63a990028beb0e742fa4569807615a21e6c5c907991f7e1da87de98e701746394cbb86024baa65bc309245d32ce1d49342981f0ea46074cb18b3e3fa2656c5bb234932a61d79102994f0ecc8ae4ca1865a49ea0d9c595036506262ce818897a310d45e84c918ba240a2646c43925a932260179330990b14f49244c81862a495263ec3bf22f931c601d91f2984f00fc8c4475580c642f2233c35908cd187e3aa861e83bf05940ef49ef861227ba4ebc53d13ad224e1868892983f00fc8dc4c0180d6483a5fcc51d25052fbe1da90c897c700f48ab4bd380a245525e4c069213d012e2d6804a978f014c8c04bc38396486a5bfc3e1229d2dae029907c96ab0cbc7b18f5d16a92d7693f90011eb12d5629e89d7029e1b9c09184be94131454222855293df148c97749ed8a460d2c3df92ee93c33f9c87481fc93b714f44518f631eba05444ecc20b253d275e197876e93ab0c3429287811ece050c928903293a7067c83949d18de61bf497649cf8a820cf43bc49cd8a5211442b149c58a7a3d8c7ae814f04f61dba4e1c5350aa126b6338901a934f32f465d850e934b027c01a89a6934314dc3a985532006218432a8f6320d2031c0a849958aa2261e800876e93070ce4912493f87ee146c278489586024902449c525028920c61a086710eed201e29d87790eea0c6c32a924b02a11fde37a90e48f430d0c2a4901b0ef219b4872479d868644fa025c04b03f6063a20dc4110836143a372c5a926a117d601989ee8adb00c42cc8fa28ad311f412781108a130174854441987c245fa1f1c071038a229a1eec4550c2d0f462e687350c310f368bb90b523350bb6310822d8baa19da0dac5a9215d06ce2dc87130be10626127817682f7003c7ee417588fe093c5e94161a16e) (ReplayFast.packedGroup 6 0xf9e2d085cd07ce4e1c9c4c6950c2d4e1e9bc872f0e6e1cd47878dd71e06072c7738c2703e603c473f53798e6e3c0c39a8f0f0b9a0e5c9bc53859e420e6c79753839e063ca47748ed51dea09dc12582aea7031aec2b5919aa0bb41740bb4fdf80e63f7a9bfd14511694df679884b9112e3b6c13b8efe9baf375c78a537b80e6026a99dc53526764a1a9bcc39b076a396c8958f048a0b149c24d44f78a0a13dc24d537789fa158a9bac30f26660d424c3c535130d4dce296849aa6e33bb47a4824b1e19439e37f88968037006c873536f9dd60e6c7744f698a4e13547b450cd9c7643340a7536d8602270c4ca886310da3d9c3cb936b9b7e1c5c1a55369910e219a8c8c2fb23214d9e067924aa6cb0c140a1530580ee4c126fcc2b71bf10b5616182d48beb017c2fa4cb3806232ca236c2ff08d936661968d98831300ec0c44c918b4632429b1c0311dd93fd60358ff493430cbc4d04b4b83862d2a95fc301257d412e2ff904aa03b01ac80e4e378a2e38da7dbc2ff1f6d08fe09f823ea6c30cb44b049db863e276a92dc53524b6154260cc323063e0c7460c535f951a13245445107899e441a9aec30b0ec94d6e1848144a6b30c6c17b53578a6a14dc5c453559ac621c2236c30908d935761808d5c9f6f3edc0a2404d8b4a01329a9c5af07113e467c8887091370c8444d534d90c6154a7e5cfcb0aa54d162ee8590a6872cc42678b0899ef107467b533f9fa212ea99dd2ef1175261e4c38552a4b7496c43053378a6a4a1a999c2e305b209a2998c05d1fa92ff61918cbc88db0c345fe423788da08da669c13d19a527b618489ec809b01341c3532d85fe0512995c5170a2628b2993c5ad0ca14c9609184c0a647168c2d38268a64316941c34b6f8a3214542898b6ea63f14542898a14932b14d44ca531382d24c4a98ec385002a164298dc0bf0051456e11a833d052d08de11b915a96a7145c28c8b52a43316b490c4f1d8a6e3c740a6505185d60b748284b718a2e146428a8b70a6332f1c24e826509354c5e18a826a99f70c5467d4b778a2e14642898b76a62705ac0e753118f0227ba984c5ab070533de2d58cf6a60f010c1375303867a1c0c8ee530185fe0bf41808b589f973f2c0a752ff8a6e3c740a752fd84ee3fda12dc4cb14ad095e12d8256a5f32a1454982a9150d4bde54484cf15254bd62db85eea5e70bac16e826ea5e3145c28a8ba0a5df20fc2a952eb8b0215d436d52e794f2132c53952db912a0c043f652d789962a3296ac53706424b1e2a98fcb02a14aee18e8282a5632fc40a8529795e2132c57b529584422a02949c53706424b1a6bcc83f0aa91b367ae8f6303c20ce46bc46bf8d7e1b3234fc3430d3d45ee09c810f22f6453a948c07b09794a1629790110ed14a0e35b8fa8a4f73e343b342558d520952931c2312409497e17b8289042d49562d886dca4a30ae415f8240a49316b40c752478686087a922c5450ef51a7e09e87591f0e1a7a921c54525592cfe09c813b167d48be2d486e2a4570c448dc52278a8e42aa912c33922ad488e18991b8a43708c47d45215862646ba8fac23b23e9483e1808766a40f1bc490352098de21bec94452078df64bb2140c20105011a962ec86a4989b0c9c1978c4ca40b07741818786a3f30c1c3b251f78aea16b481644ad8b0212b28fac2bd13a509560828254a3730cc48dc4d858672067c197853d13a6361414c51f384620c748a692e50505277e18c89dea3e30c6417b51efa2261f2a8f6c5ad0c913ea61828fa9229d469e05183fe864b0d0c3ac813d1f0e0c926cec6f7234d0c963188d9c848f0c9412351e3866e36ea8aac33322a947863759028a3bb08f414c51d9833e0ce46ef51d38462094a8e8c19f06723e626cac3231b29473611891cca39f22f43b850bb867e16142c586772175473615292e6a39339a47638efd1e963cbc87f8ed8847f1d6c11f82f6a33f3d8c7ae8d78a2ff0bec8cf4f759eea40cc082917ea38f1e048a751c1860e4a628dfd14f1f222fe245ec30d116a22f466cd11319b146ee0b4816b03a146e615d8350a35f14bc99f4fa9821e3ea28d5c5bd2229469e26c90aa841b083445151a58cfe30028cfc32323230aac1a5518984fe275a407c6eb101d45e61aa9188916f07448bc81d6901f0ca41538231027614f44eb8c85101e22dc06381db1002498c10b518b866636ee16283508d6b0cf46dd46af86620ae41a845738d5e1ad42b94feb8b9e164219dc33b1fd54626035911d1801460e30881d6a3030ce40cf82b923021f4445d89d7253e1b9c32a92b0a3030ae4197853d187a053c063812322fb45f44c1517f8d5240828bec2eb13a5444e1869112a2f71ef43e088090ff64a5a8bcc045257545c6083810d0f1545a6354874485270a4c10b516784760bda8afc23d22bb1afc23551579ec63d746be82eb1af145560f09145116a1f2c6bc5153a186141480c4f8b9f161f2a8a7c3050a3e043c0a14f9f8a4a043c7cf514d863a0d2a8a2c30d0a4a35726bcc32f1af1450e451885aa27f1494922926ca25f0ca492c51218f02050a88bc053230509463e087fb04a1444e3c08f671eea440e1269032a203168c36e50f983b620227d4cfa904a91b3636685909c3b14941868e1d112540a68148812a1eb0c8c92c4ce38ce6338a876c6210bae19da873c00f02314396135804f04d1)) (q (ReplayFast.packedGroup 6 0x3a0a119c3971786011c1c3848d0836077e7058def074238820dcc009031a1cbc39a82b10372077c7058e211aca0eec0e58c9883bf1cd4397800902f60ac40dc8397097208cc04385a10b9a1c442068eef02d2476c7f38473069209340ef8ec8881b1cd4397800902f60ac40dc8397097208cc04385a10b9a1c4420683bb1dda05a48ed8fe708e60d241268ec703bf0d6c0ef440d82f6106439a872f00120ac40dc8397097208cc1ad80870b4217343888e5702d2476c7f384730692093472981df8de212d40ef859086d71a243f0434984ee0abc40182870cfe2222158cf511e920eec20c8e708373021c39a8009072e12e411982770b421c44125859d03720e1c23982af050f2014401888d0cfe4e02119ced91db60eec20c8e5483bf0fec24b41b980563fda0bdc00906b6021c2d087370e5e173439a82e10eb61d747128e471c1e16441d0816902d6416c6f98d671b1e12e412586ff1a9e09dc4f4400986b60e5c2d085cd00121d6c3ae8415263900260ef8009235a12e48e5808702f6353468091c31b1a06e464c8073000d06e60168c7282f70e5c00481b900120e5c2e6817a83bf00248e581df238639f20efd1cb010e0e5c00484b91cee333c3978e8919a21c4413b81b90056014c7fb8e7a837312d42d0872f070e0e14209840d092e4082005c03703e64cbc00587ab0aca1f748d0400981ea1cd43978711010e063430680090e6e0e5c69681ce80171d5499787a90fc900268e58397038a3ff43cf861700120144061400986d606e40048e531c9a00d40c48ff70fb6002c1584009806200248db41b99cd63cc4764805f197d002e18e87db111e1ecc3ea859d03221b9c0048c971936394c726834908fa15a40f986bb001603ec11985711caa0a1c0dc87ff03fe077c3c340098fba425c3ed87b319663b142b48009197d185e7a88e7107523cda0c6c735010e063434c8051008e1cbc39b80530b4217341cb86170d2a09b45e1838b0dfe2a0c542937126fa0eec738824b1cad2f0e5e18d591e620e9479f4d5987520eec7974bc39cd639a41d08e628f3f395c77783a91dd51a660c6800f0b9a0e5c39a86991fba0f9e1f38f2f1e360eb479846998b4217341cb938886d709241258eca831b16842e683970c2e1cd40c6836b083a1a4c04386990f3e26c48d6885521ce12e410d8b451e4e3bd476a820b04ee1bfc5dc4b45876a00cc77f8c731db526c678d83b51e61215675483b51d391e7e2d085cd0c2e1a4c0438e63235a39bc728820b0972395485686ff1cb2086c4d8441d883a397c73583ad1cd1107620e83bb076a3c8220ecf2307623cfa1b5c7350b9a16840c68699072e185c1c2879f1cd63cc48e18eff083a1a3c743836b1e9d1e7e1cb85a1070a1cd42e6818d0d32185c3cf83bb082a10743478f2f1d0a3d1c8e1802d176e3bf23cfce632386396425c8e5500ce16841c285cd0c2e1a0c875868f0c7e3934737929b0fc207cc72b4699872e185c1ec83850d320e841d480c31cd11a6673583a508aa3cfa1ecc3d91cd60e7c79143d987360ea472f418d8e6a06341ec80f507cf0f9c79183991e7d0f9e1c583a127090f769b78eee87b306342d085cd072e185c39a83d91e363cc41d6869527090f662e68397225506362d085cd072e185c1c2818d01de18fc9bd872f1e6e16842e68617070a0e1c1ad808717860f64125859d1d0600dc2398711236e1f6c44786bb0d32026c00e92ec87b31064775418d81de1cd42e685a1072e185c1c2818d1d0e0d6c34183d91dfe01ac347863f1e9e2f0c3f081f31ddd0f660b589d11bd506361cb83a1053e1cdc2e683d9031a09cc6f58d58831b1cbc39b85a1031a3b647a480870e2201a47058e0f055e20144018fe50cfe1edc44081291dfa000c8c991b71dd90636121818d26e10f662d083850b9a0f721b5c02d176d021e043836b0e6e1cd478785a107b2396c1dd83a91e1a3c148eb91ad0972470c73f8e971da63bcc016805916890f6620c8f050742047c78640878e6e0dac0438e5b08323c142d0872f1e2a0f845bf80470b9a0f6430b809b00da3a5c22a84251e190f660e581c51dce3bcc2ce85c920be20b441a8fe50fd646843aa8e7f01c63a5a043c73707ce3b4c02d88551cfe00b404387350e6e3c3c1f38ed323523c141b5872f1e2a168438887990f3e40c4429905f22ee134c77985c1241a3c4c1ec861127163c3242ac73723523c141b591cb1e1a433c39b836b0e6a3c3c3978f150b421c449c7920d09a64ca442a538f8e6e46a478285cd0c224e3477980770dfe06da9c6d05f270f4ca441a51a986d616841e3872f0e6e4e1c1c391a9271a12346d78db1096a106a9c6d38720fa0e1a9c3cf1500a2014c1368ec31dce093c565520d88e611f41c380511d850f9e39b83e709723c121f3c73700be48341f38ef2a41b0dac39b872f1e2a3f4430881bf1dce1674018920d21d239fa1f3c36b0e6e0f9c9bcc7991baf40c482f43e780be375c78691cb07cd375e02f84251d2e03941f3cbbb1cfd0dae39b8f030e6a3c3c3978f1506d6396c5f788290f4600cc9bc808700be016c78284b91da50f5602e808886d74de439b872f1e2a3c0c2cd87351e1e375c2e683e71e1a03bc73f840306d6208441490310f1a4e1c9c68f0500e60f529c6c4231e26417c779938ba046433a82fc5c920bd4e1e0e591a11dcd) (q (ReplayFast.packedGroup 6 0x21ec42988771f721eb402282e905de05a444482991b161c6c45c8575013a342c4d88d6f098611cc25884d31af526c688f84b11af502762ea8d8306ba01bc7e692df029202740698cdd0416034245cc1bd06ba01143ae875b09f2141c0b487ab0b2235bc2d881811b0e2f8c68580ff096245aa444c35d0eba142c17a850109f205a42d686a48327064c25c87b70cfe22e40748888917306f46b98065111f03a466e4193837a1edc33f819301d222246b9806519b92226879806b19d120166cb806b1ad5064e07481928ec302648fe41938ec206f417982e9042e064c04c8ab68327064c444476185de0ba40de81c705321edc33f875d05e61d643b08217100a22248798209100633e2444c75d0eb2337410588031b051d861ae82ef05d206f40e382990eba0bcc3ad81690ec2201410c88558baa16b42c84805813230423b0c1bd0eba1d640ff87611b16082471e88038baa1a023b0c2ef05d206f40e3829909621d643f28761013247f462586671b051f9638d87191b3d1d8604c81cb037a071c10482ef05d20a6425880c707161d5c3ac8c491896311c3a486a90a72366445a88b91ece1e4c21984ed0ec11f6e07482168f6f072c0de81c710ea15c471a47b38ba61a023d5c75d0eb605a41ad85b30b211a660ff86808ae301143ae850b0eb60bd428084f902d215c41ae859b0b661a942c885b50baa1a648ac879f0e4a1c6c70f90a51c851e7e2f98ff90d160f0c6ff46999b5a1e7c0d98d9f214a36aa2cdc75d0eb2166c6b58d930b7a44348538da70d0608b22cdc35d0eba142c3ad82f50a0213e40b485ad0d4a16442da85d50b3637146e6871b1ff1166e2cb910d0be21c6c71e45718eba1d642b8859b0fae1ecc0ff8db10d3235bc3d590a70ba644ca34ccdf30d3230023d9c7d70eb21edc6c987b3214d1f5e2dd85bd1ae51ede3ae87590f6e174c33c8683214e37523dbce4b0eb21c6c2f987b38d0619f23d5cd731ade362c38d84b48b3701143ae875b02d20d6c2d985910b6a174c2cd8d6b1b161c6c2f9811f0d1635da2cdc59b0f3e1c942f9868b0f561fc408f8dd88f57047c703479f9b5a1c642f9868b0c2d166e3cf806b0b36367c6d690a5036636aa2cdd1590f56166c70f868b1fa91eae1ef90a5070a390c20a8fd50d16380a3cfcd971bba45648528de88ae315c46cb8d731bca170c7fc910d22b21c946da8de9214a37722b8ce410b763fe4343910d0bde16546ea857100d642c434cc7e90cbf20cc82f4617823e366a2cdc11f1bed15c66b58d870e4a42946bd456b9bc237041cf8c8a8ad3165c2ca8dc8811f17243aa881d011d15961608f1689a3111471b44b58b2e0e7483f44978b96175c0e9448d88f2166c35d441d8b7a17c220cc72f20f1104e29691490945103629e832d202a199c3e8902e85270bac14943dd8646145c9b643d98cbe32f21b9c30b1c6d0d263ac8d22855b14dc28b92c6850f14dc71b4233862e14ac94541df902a206c0c6c7811ece20fc0bdd009206503ae154914c80130c547bb8d710cf5000e04387370e5e1cd4388818d001205ec00180eb038a03d477e40eb8e6a002407581b987b226c473140eb831a1cbc04383970c1a0024001873507b2107407591ad037242b472c41b9872e00cc1da88551ea23bfc90b8ffd0f363bbc7f291b681d73ca477a8e5f1e363ff48d68ee91d3a00c490b87d7236d000e38887350e5e1cdc043818d001203ac0bd8f2103723a74031820701ea0f6472f8f1b09723b5413b8c73032a000c84241b9a35a3c6c07a83d881d71c4439a872f010e0634004873702f606e41da839b03be12e41f38e631e6e072c2cd847907ba00fc12591b70faa1f6c33f888f0d7615ac3aa80eb1d45077e38887350e5e021c0c6860d00121cdc0bd81b907360ed41cb82330b3611e40ef81cb083a395473191ad04ee019c7288207032a1f8c3f38fb90f76214c09484d10006152c8d1837284671c4439a872f010e0634004873702f606e41cd83b51e6e3d247ef8e7083bf1c4439a872f010e0634004873702f606e41cd847903be0f7476b824b0691077e38887350e5e021c0c680090e6e05ec0dc84790b360ed40ef803f049646dc1a487d50fb63b6433f888f235a1aec746856b0ea9077e1cb85cd2256395a0dcc1911e463d4479f81b907b239ac79884b9235a2d1442a41b983963bbc01f91b70faa19fc0dc84b91e6217243aa80eb1d5106e697e8eda82f70e5c21a841d07ce072c0e284b902f606e47918f511dde3b6c01f827700ce46dc3ea867f216206547a7820723fa3aa20dcc3ad1e523ba49c18ed5100609dc03387b721b63fda0bdcef5075a3bfa004c18d0e6a00240bd81df03723bfa0efc1df074208cc5e181c51df108ce20c83bb238639620efcefd037307148e18bc282f705ec004818d072e021c2d087370e5e1cd438881b91786011c0e58b7f070e11cc29681df04663d249b89021091a0d2476c84b7083508ce39a80090372077c5e18b7f0b420e5c02383870a5a06340bd872f0466408439a872f1ea2072c777859d010e092c2398711081a12dc2a3853f1db609dc14382ad068e057a206c48d0563106c5bf42338e6a00240dc8bc316fe16841cb8047070e14b4239818d039605ec043872f0e220e8479b8eeb0496167415887d50fb619fc44786bb0ad6466c76b84b704664082158d1a121d2) (ReplayFast.packedGroup 6 0x187c01983530a120894100805d216216f488a816307aa1e6c84b8fb9175e072486a461f8eb61d646e68f8f1b890fe63ac867d1c7107263ab87590d6e1ac4356885707f2187c45a8da918ae0afc62140e78b2e1d6c3ab82610b621b8c92a84730e220dc47d2841c8097017462585bd018642c407381c91bfe1a2c025826104be38e46908595005e326e2f7907107a9012e02e90b10b660d6c3ae850b05ea140427c8169009638f4352938d1bc9012e02e90b10eb61d5c0258cc51776425c43e81b30be638e438892548393312c06180e7271a1eac2e985d521e61d6c3ab8ce91bda3764851868b1a6e072484b887d036617cc6f48711192f098492a41c980ea01745dd8089196a00bc05092111a29039e62590f300ba42c40e4887d212e2eec073850903fe1d6464b40e799f2039c66241c980ba42c43d585b300a60d6c62580c3039202743ae850b0eb60bd428084f90eae05a464d85d30d4a37949a384151c2e194444e8d0f1c721ccc92a4c9b8f5632e42ea8c9a99731eac63c85de99371eac28481ff0eb2177c64bc6910cf9313e3ae82f305d21d642ea91fd042e1a02625c0c3039238d2624c7ab0baa38a40f5805d0fc231e43448dfa8187027406181d6941b1d6c3ac870f04e6312a061cc491b62027417082e905de28342ff85cd0c020a64061835117872c14417cadd05522bb2061c1690b4e311c2808507032a476c0618d731bda12ec4178bc281870e9402980c31c1d28360b485a7188e31246d8875d0eb61eac2c88df31baa0e7c5068e4b0fe2363a506cdd5073e13e42838c4f0e5e1cd4308849b141a389423c8e46989f37541cf875b0eb21c3c1398d8f1897427482f4c49813a3272623c75d0eb60d747f54c178eba142c17a850109f237346da835d0d493056016802f19452f0e2478de896ff173c0eb4b458eae1c4438987e51b56123c97549e980ba21ee43e90970d3120166bb8d6f18f235ca116c75d0eb208b2401cddd1b7a385c2ea87aa8d330edc83d41c79c260eac64341959be6040e6ea839f193903e607c8c871bba0e7c6de40f981f231ec1d48db481f30e6c1da8c7e813b06f40e3809d072e065443d80f9245a040c30bc5010a0e12f2081c397095e27a43d591db214a124430b8d971ae6040c69b4617895e27a424890a50fae0e8c34c88030c2e1c846c38d25210e3522401c5d30df61f5c402867f10ea200a402c2e105de09ac4028b451a16361c1268ad4900b35ac6d3880521612d1603588812162351a4f4cdf3073a37524d8c4930db5200e2b885ec81f321ec280850701f21312081cde92112345207cc87b0a02141c25f887b032a02740e381bd01ea01cc1ae80450eba0bcc28582e90eb20bbc283816901de03a410b80a5005203e408188b913d2200c4d849e986a60ebc69d8d771b3632e4676806721e2058c01c809f223926c66dc8ce5084e371245cc5b317a522266d8871b1c9521ee43d84b1013a0e5c43d84b900de06540e381bd111227a45a28683136235ec6cf8e1f0b7a1c6c81b88b8968b0e5c5bf83b3206e2d125bfc2ef05d20a641cb8d7b1b3e387c13c871b189e1a1c8948e1693d3222404e887b09720d740ca81c7037a072c3ae875b02d21c443a485b10b2216d42ea89e9168a0ecc70b868711712d1617982e904320bbc14c8dcd1ade364c6e282790d0e082460a49e98e221a0c45c89b187660ee407a8db8917335ec6cf8e1f1c2e36f413c82090b2e42840cb488985de0ba40de81c710f612e414c819503960bcc3d585d5043222246bd8d9f1c3e385c13c871b04121d2c60b4889837a21ec3d585d5013a0e5c02285b3070a130c0e384b9032a072c1dc80f51111223e38c87251b59222617982e904320bbc14c8e071aee366c6ff8f0704f21a1c1048c15182e18fc785818e90f706543ed809c90a7214c1d183af1b69214e6ec839d1b711f6e6f987b787461d8607a8e0e8d3316542b4811f1c0515c63438e40832b072c71a41938eba1d64401409d839602740ca81931bc1065604e81cb0f6e06f46eb8d7e832702740e587b70cfe071c6d181bd1afe064c6a1819519ea018c83284b91c6106560e581bd038e02741ae87b70cfe368c6bf875d0a160bd428084f902d21d8471485c30412065c2d682790d4a38c20c9c75d0eb2019c8cd8277216216d40ca86991c5102763db90310cfe071c3ae8759013a064c2de87db0ae2140428388531a96222425e48538a02141c37384be8fb743cc2de87db1a62335c4298d4b04f243040cb8d3704120f4c8fe8d4690a712bc82f8d368fb716f43ae87590ae3019c8cd90a3033242c46d38dad03fe1eca0c9c1bd013a1edc8188d2f03261f5c8bb8d72832702740de8d2f038e35ac17782e9052e1edc2b8887b10a6224417985010a0e064c2ec85d51b1608646c1827b097e0f4c608820b111d064e3ed835d0eba1d6c0b487ab0b2235bc2d88d870e42064c6c5827b0d361bb20c9c4af03251f6e1ae875d0eb61d640b485b50b721eac2c88d8b1ade16c438784af1b0e1c440c9cd7b08f2134a04ec1bd038e15c443b8fb9013a16d42de88b90fad02763db867f0326027487987db097240c433f90f3071a03a467447db838e1f6c0748ce08fb71edc33f906501d233fa04ec193037a1edc818809d071a35ca3d6c75d05e60ba43ac85d30fb61a0204ec1bd038e35ac0c987b70ae2)))) (q (q (ReplayFast.packedGroup 6 0x169c0a08e408ad708245de43ad81ea327204ec397075a02747f38570832b1d743ab86950c9105062e591fa813b0eb40a08397013a476c0ca40f98096142c27c8cef083d02761d68141032a03e404e83ad02820e5c85f8d2d0b2631fc6ec83bb1bb903e604e8397009603e430d8cef0ad5164e2c98c830742321a2c9c3a5075237da2b8c141032915ae025850b09f218fc5e38695083d03e604e83ad0282012c27c8507038e445c88780f8838f0b8427c82ef0a0e1b4424f874104d5027604e83ad028215ac6458de107520e940e385711bf502760a083ad0b26027463f83a7073a321c2b88c7a813b05041d68593076e0eac1df809c8b27410c64183ab1bb10eb62c9806d028203d400f875d0eb605a43568853075a37646748de10b4e16442e58804875b164c0a080f50d5a214c1d6806f003e0e5c025875d0eb6140428381690bca169c2c8857507a21312356c0f50b2605041cb804b178e3f9c17482f300da01c410b87590c7e19f4356888b9bb233a4402c4271bc91ab617482f3042e1d6433e86ad19da1aee2118cf88d5b1d6433e842b084a37fa2f2cdc1073237ea2c9c39719710f2e0b19178875b0f2c1d68ddd073237da1d6c3ad073637621e5cdb51b720e846de4141872e05042f283938096325a0a0c393189e05046e081c9989e05a42d988031afe012c6248bc682830e4c1cb83bd077e164c1e587110d5a1eac35d871b0e262d140e481408d7714041ae816909f21d7428582f50b661a9470f85711c0d1ab66de861f095e373230fc7110e361c4c6c981c91b91179e1ae875d0a160bd428084f902d237142d991db0d4a123c71e87131c710f2e1ae838b00961d7428582f50a0213e40b48dd50b66445c3d591db10061a9412185d508e620141e58e171c7a123c71c869b0d76222c33f90a30962351a1e5c7ab0b6a0f2c02e88750cfe0e2c63c86ac8b270e4c1ae838b072e1d7428582f50a0213e40b485930bce200c35288051baa012c17482ef222e476c30f82610da2123c14c8d9f1c3e223613c8bde8bcb0e4c62783970096322c63d8bc7222e3f9c8ed888d0b2a17942f38c930c7e1b445f9488d82d20e4c63d85b30f561754647850106ba13e43ae850b05ea1a9464a8c4f1916223463c8c82911b0e5c8ed84730f5616d4025911704860ee43428c87091e324c389869b0d76223443b85ec87270d743ae875b02d216b42c8839317760edc0b485ad10060e5c1d98cb918ea1d6c3ae835d0b22175428084f90a160bd43528c95190e012c17482ef096231bc150827f1897323c63a82f305d2312a65cc04b232d32b634380630fc12eee0258c4f1776322c1cb8c9780e6465a627c1690b4e311a5ddc3b5072e012c17982e91c2612bc71884b11a862eec44b8d7f04fe313c7148c4b843208245dc4bbb895e0ba417790ad054102766ee85711b69012e04e804b1be52ebe02d8698809705a402585ad100522e66f28d971bc237b4343871b2415200e3ae875b06ba4d120dfc75d0eae42e432481fb0802319c01c8bae813b027464e8803009606fc71a4803875616ec9c3934e8097012c6c746e3809e0472248c50106b605a42d984f90eba142c17a86a51b160ef42488d7b07f222e46c38d0b036621f484b8c89096234ba248c3bd0f5617546c1850106b605a42d984f90eba142c17a86a51b161c648ea8ff884bf097c2b88d7684bf0fe46c385950756017c3d58053084632b46c1887510fa174c81890971b162f240448d2f005e342c12f849120dd197e3ad87591fd112661ce8be283931d6c3ab8c96816b1d743ab86830d1602d4641404b813a012c64e40c38e3e4092025cc4b00961fa406183ab0cbd050670d85711c05030e025867f10ea1fa484b87e31f72312c2de80c30eb61d5c0e4814117760d8c2d98c4304c21b8c92a84990e2232e46fb8803077a3fe265ccc7d1a51310e3d585b306b61d7428582f50a0213e40b489e90b2a187c6f48e1b077a1a2c35285f30e32390a0a0c14117772eec2b4805d18861a6462bcdc90e3e36f2621c5bd083a17b41df83b70d0e200a5ddc75b0eae09842d886e308e63754116c597076e43520a0c4350eb61d5c0a0861f04c24954388822d0be60e5c69641418b7a1d6c3ab814104c24954388822d0bd905062de8c791a5a37a46ee839702810726025867f10ea1fa484b8c4b0b7a030c0b483f903920d6c2d987ab177615c44f44bbb80ba165430f8de9077a2eec1e290e9199127a64f483bd240527a63ae850b05ea140427c8dd91c061a942ea8e071bfe1c4c1e5c6870bd9072606183f9009619fc43a87e9212e312c2b481c907960ef41db8db8879716f42f783cb0d1636e21e5c05d20f5072606183f9009619fc43a87e9212e1f8c7dc805d189616f43ae875703920e5c1e58db5177600cc5d78cb5080216b40fd8650839315a46ea83b721aa17c423987110ac2139a025c05d1896012c1cb83bd077e0edc1d589e903911ab687990b10d5927a687990b10d5a15c46da8c4f1b891ab66ff8dd923fa33b22b8c053268d08b63418571045a37ca30fc5951c0631e46f443f98eb61d5c130873f24a9072685888028097312c061804b0392375401980e68393030c625804b039227a402e8c4b009621d481890b10a1207fc6e2819320be36d20e4c56900ba42c42de911504e614240ff85ef0be21a0c38883f90366) (q (ReplayFast.packedGroup 6 0xf46f0803d1b6a039c21a80f9013a012c67784990b6232d434181eb0072100c84888251f721ea443b932f19d20f94811910d1bc90f963eb8ca88003039c21a80f900961a640008c7b19de126408e8c670d0616dc65440018002020c08ec35d01ce10d407c804b0eba1d6c0b48cef0b5a12642c886830b6a17546548cc481070d743ae875b02d221546e2400181ce10d407c803d013a05a434280010b5a16c44018c1703d635bc30f8209209d00062db80e70d0a027402585970b3604742f588771f724244041881f00020f948f586948107012c285850109f2141c1fc4001813a16dc07386850b2e166c08e85eb10ee3ee4848804b02d240e40008cef0b5a200c0418caa823b0d74073843501f21d6c0b48711023a1ab438f87191c8612642fa85b08d5b0d743ae850b05ea140427c81691c3616b438986a51c3d166e03980450096166a34cc35d01ce10d407c804b0eba0bcc3ad82e902d2370467785ad1982200c2c884031afe1754714821904122ae22cdc3d30135064e0ff81928ad71c4c38f8c95095e321a073c0e71c1d14260ff8209178231d21e7c03d1be5039e01e8df3013a012c3ae875b02d20d7462780e71b8233bc2d68cc11006164401c8d7f0b6a17547148209037e03d464541bf80ba46ca073c35d0eba1d6c0b4885501cd030e81c8fa50185039e0df80e70eba1d5c85c84550b6106fe01e809d00960bcc17481691b8a16b44018c171ade086430f82091e7a2ef402e83cf18f5039e1ae809d00961d7428582f50a0213e40b481bf221a33bc2d68cc510061a9401c8d830b3638f407381b31c7106fe43a867f10ee3ee41ae809d00961d7428582f50a0213e40b481bf19de16b466288030d4a00e46c18e3d2146351c2588e17103e40e42b541bf90ee3ee42cb809d00961a1c2848be7079e16b424c81bf080200cc1b745f58bb24a22284c8750cfe14241ae875b02d21774944450985e60ba410c809d0096363c1048509177a0f3c64e45b18eba1d5c99345938eba1d5c34786488ae31d7417982e90eb219dc33e85d7042d15a62118e4089331d743ab91ec807b00f46ea43f999de269a1f2c04b19de332201ec3e5007a383a1f2c04b07ca100c6778cd087cb012c01e80f9151505063058cfc807b012c01e84c7100a16ec1f291eb023a1c440a0911f1a5105061f285b1007a012c8f58169013a050468880f5098e0e2c1f88c7b00be44443cc90310b2644e46e643e5900a16ec01e84c7013a15a41f28c570be221d481880f5269e31ea1f2c805007a17d41f2847901ea324a1f2c03d098e141c27c849b02820e2c04e804b17ca0eb607a83f0823b16c42b8403d900a00f41fc8db10e4216542dd809d0be221d4818811d075900f6402803d0b2e375201ec3f9013a012c24c887710ea21f47dc867f2062425c712803d1b56047464986ad1a9222044298d86823b16ec9a7403d823a027402581690b6247ac01e8dcd1a22164c1f28c7b00be44422c9c67f0eba1d6c3ac899317da16442ed85d31ade37143338c00807b012c8f585b1013a1d6c3ab85930db611cc1b8803d00721a566778ca28b271cc472544999c4a16ec1fc809d00961d6c3ab8e470b6247ac2f887110db611cc6ea8db11a5200f41b88821105219fc3d18499193a1ab46a7888110a6363a24cc05f0d310fe671283f91c8e04747258e250282027402587390932164c43d8d1c8b2737041478d7f17c6375c41044998e720a3c24c8d8e851f1d6c3ac85db051e1c3a24cc3f9013a126482f882d1f722eea24cc04b10f504760a0838b0d2a1a0c45985930932384c08e83f08933164c45986950d0617140a0809d00960fe41f28dd50dc6322c64985970e2617ac43b8fb9093231b443dc5ad009d1b8e34a8dd5028238d402f85c50b2e21ec634459391661a542c98dd507f2171404e804b168a1ab4402859717be11cc3718c49192631a443a903121c531a6341809d0bdd31262cb86830b8a1c4c23f85eb10ea40c49a78c6c97bf012c1fc809d09f2141c2d6804f09462bfa5a2c5010dce141c1c584c491671a540a0809d009622cc22d8e130fca1b9c3a58be8916720146ea86951b6202742e28683214e21d48188bc90b2e22cc43e9097168a10ac0768d02968b02740258e411a9e363c3569023193a2d1483d48b380d622ca08ec0451b7a165c2e2809d09f2141c3c2849b1c361c4c2f5887710ea3ee481884991792346408e8d3e968b012c02f806900ca33c46348cd70d5b01141f2829e8d2b1a540a08e351c8237542cb809d00961d743ab875919de16b432490b919a210040f5803906de2084412867f0f524cbc68190230cfa363c0ff8c008d2b201434388051c4a012c34a8b4507f21ab45f94b458282012c2f28bf28d2b050434a8575100a1714373809d00961c445a285690e8a17ac43b8fb9009e2eee7238dd5093234a2027c04f23892d1638886950aea20142e2809d00961d743ab91eb1baa34a42cb803d0bd621dc7dc836f08021922429c04507ca4652402c1411c691a562d686948d5b1b9c444469582d21d6c3ae8591009602743ae87570c92113c4c945e59c6a1c4c72345938dce0e2c0cac5010a0e12ea0a0c5a70282113c0ca457180961d6c3ab91eb1fa61b6a2b5ce3923d634820a0c5710096169c0a0809d0eba0bcc3ad82e902d2264c2c885d1043215ac6c745718096) (ReplayFast.packedGroup 6 0x124621c91450b650f9647f8393093210d4248857f07ca14942b584c70b6d15fe1c9843509c215fc50a43e59446285c29683e48923126447f84910b67218c2d98393098e149448b85b78a6615422d9c4350afe241a1c9c435072615fc2d98499120d16ce21a835d06b60fb42d8cf1b0b3b03a42128e9c8b370c8c1a543938726245a2bfc52907c915c648f843b120d0e4e29983930ad7451443144c3921e132c4934393886a130c48783930ad310e448345098872110450c45058872286a261c5250aa210d41ad835d07d6132c49384410c16247a24cc4031ae912463c08f671c7611fc819447b86b60d84293847b093a123635481051aad11ee1ad83610a0911e62ae83f98eb215047c043e586be0d6c20f83cf814e35d21e4c47908f6355a1ddc35b1ba237542ad8f8087270d7c1ad83610a5a126c20f86a9014e38721b8c35d06b60eec1d48f1886d71cf436e428b8516449212fc6210c4a08720e4c5750afe19320e3c2790412065a05ac59d007e4174246405d80b6017204ec05f00623192041c5990bdd0176018808a80a7100c1ed404b8e423fda01ec03f06e1000601e8e0f0096000420a845b0931013e6d887251c69012e6968000807b00040258bc700a600f402783df1fce026c03680730c7e15c4041404f80021eac02e85db0ba61764027803d00962f1c0f580e9023a33a46b98cad1bc9017605a805d009e178400087ab0096445c04e85010a0e3c2c0e38be9071e12ea0e3c7e5111e387a07cc30d01cf1fb492b40b580ba00f400085b3009613e4283878501cd017601e80010f5616cc2808507098640ec02e85db0975017600091e50b6600f481d84c3009e17843d5804b178e0bcc174805d0d1608642ef863f0eae1d645fa8bc50cce1bec70b8fbb17e61c7c71c405d800216cc01e903b09861eac28085070ba612ea027c03d0002012c2d98bc706b613e4283805d016a0f841ef8e1301f21e140278e2d093e34748f2847d0c7e071c0e480e90ae107266bf82f305d208647148689041230b20e3cde10eba1d6c0e340f9807a000405a83e100ba37843d585b306b602743ae875b1b4603e46bf81c7a0b2097a05ac03d00ba00043d5804b178e014c04e82e905de3f9c05a81c71bc2365c31f85cb0b9a17446f28ded053235cc34482791889071e04d806d0c7e15c408e40f98fe2108c71885d31c5102d600091db1fce00f402e804b222e16cc5e38053009e026c036863f0ae202d46f08cf5085638a205ac1c70c35017600083c9072500f600085b3009602d407c804f06d600f40e480010f5616d404e8de11a2a172c2e8802f1bca0f946b9403d86d6012c00085b301f2013c88b8261016a10d43d585b5178e07ac1ad809d0eba1d6c0b4805d1bd234542ca802f0d1600f44f48d7310f221f482c87f5212e3794115930b191207fc6748d37051a4a8a02ec169000216cc401836b01f2124400087ab0baa1a2c025911706d605a42d988030a020d6c27c875d0a160bd435280f904c202d421a85b5178e07ac1b1809d00ba166c044909710fa310c2f983c50fc2179a1b5c04b0002445c07c8261016a2f1c0f587ab013a31fc6498c4f0baa322c3458c8f0ad6142482740f9816a00043d585b306b6012c3ae850b05ea140417484f905de05a407c8c7f18ee200c35285d518ea0a6464a8279189503e605a80010f5616cc1ad809d0eba1d6c07c85d10bba41642ed88b881f302d40258001178e07ac3d580f9039237846b985cb00ba0dac6f240f9816a00043d585b5013a012c67780f9196a365c6b9802d0d1606fc02e8fd5041237b42e98de481f3178400087ab0b6a012c5e381eb0b66014c1ad809d0eba142c17a850109f205a435285d50d1603e41e78da707ca35aa1e7c3cf1b161c6c8ea879e879f01747ea87e11c79097e2118e28816b1d74000835b0eb616cc05a90590ad102d600087ab0b66097c1e780b50d12322c2e58c8e879f097c34180010f56012c3458689079e38a41fc8d82879f00043d585b5013a012c3ac85cb1afe33bc660802d212606fa12fc09d00021eac12f85b100be012c1e785cb0ba635fc67780f9243d0f3e1e780010f56012c2118e2907f333bc2e683f91c7a00b480e45b19916172c2db425f84be16c42dbc423191d16c6025809d00be0f3c9bc8089005a33bc1fcc42319890f3e2118d8284bf178400087ab009602742e983cf00be0fe46c58cef01f2022460790971af621f412f85f30e3635aa1fcc0010f56174c2cd809d07f20f522cdc5e1009633bc07c43f9813a4de207cc0010b660274025802d182a013c07c43cf80021eac2e9804b222e027463a8c9500d63f5463b8261192606cc6eb8874823b109435d40f9998232ac6669331195d039e027849e810739042118df2807b16f43458c9a800304741e78c4f06ba0004073843501f20274025875b02d233bc2d684990b624a2440185d5007a100c6608cc51956165c60d403d82d20f3c2d68803189e000401e809d1b82020c60b8d6f0c3e017479e411d879e039c21a80f900960bcc1748169023a020c2d68655100608646b78209177d04761e78c4f06ba0004073843501f202743ad8169006604742d684990b624a2440185b50baa35fc71483e5841206fa08ec00100660f3c073843501f202742cb902b1f7221dc24c811d0d064bd2000c03d0002313c6f940018002))) (q (ReplayFast.packedGroup 6 0x28667788c17122e254428284c70caa16242c1867b188a14cc0f083410a321d64005854f146a2184431864706323ef441d8a1907ee10c40638217181e06f62c1857b003e005c00380f703fa06f48c24c4583c20d044a887590b0615ec013801f002e16343cf800b01da03cc51a821706320bdc0fe918513063e0c120479f803e1e7a60bc47b0a09290e96292c28fdb16242bd864c8a0b1fb42af8a430a0a113c4a3450594861fb42af800b0a0a113c50745058726245c2828ef0948716242bd86491de20e4c48b85051189249e521800b12b923be29a853712fd1fb62c1857b06ba0d6c77883610e4a0fb43f683ea919f14c432545058a321414465853711de23dc19b8313124e154c4318781182e14bc487914f11ce0d4415f88ce982f1d645e0c0491781249e1d68c1691df14144658361124e0eb448f844105fe14dc28c855325aa21b41128227018e1e5c46f88d7119e03ac0f0898311dd14161b08927075a247c28c87590b12160c09e85050a6214bc483890f088a19ec299928d02b2218c43688f70f021e5c17f914f01d6051444088e71ef223ba621c3012531306e47b92d51195305e220891e982b0c3c38d49e5928a002c4f2494f8a32144c4a746ad86ba0d6c3568e65073a0eac72e46ad86ba0d6c78c86ad1e550eb61b083ac981f029c6464be583e6235a50bc397142d27a61a089e897c714cc21c8553147b35744314a2da01a0d2a50dd31110c526a628b895a92af10e42a94505827a286a1d6c3ad10a912464ab800b14790eb651683470a96057c09e8a1b0a5e39e431d8be308b614441ad850512ae252c4a7853307ee124421c85511d8e383470483ad1e411416297851113521e044318505092216da282c5051ead26a651682ff0a22051448380b3124e28b417f852f092210e42aa886d0f2e44dc31e80eb13512f8e47f854b0abe223c2734bbf82b2232a516c8f7253a1a4447b8bbf02b218ec2a2900b256a195451688ca977f23dc0ac88f71776007c011929d0ce203845df4bdf861e0b047474bc5866e087a5e0c5451f012efe5df8853128a033c7534bbb977624ea5dfc8c50ad218ec21e85e7125d2eee005897a968b0acc7f94a2d8a6e241c46f901507ee033c21c924a9447146428a894a94371d647e2484f8bc21cb2241d14f109e120a50bc4e70abd0d8610f834306ba009c00f8361226e151437b81370989102621d8408942b3e3494f49e98ce208724d7cf731365269e1599174933b14c4831493d8d960c5c13548b986b60d8436b852f094522ce297849c8f7f1efc0a1488f918a14bc4294881920e02cc46b487b928e282c05989ae829b031c0a64879865a496a42ac8c510a7002c4974821945a002c4a7481f86462652408cdd507321d840814805888225423fac33d1bf11fc607783ec8fcb0c4c38dc2c106a10f26800854c875b0f2443043938e4a0e4c22b871b07260eb4392860f127a0e4c1d687250c1e002c4ce4393803e0d7c1b083930eae14ac281853f0a1d140e281879f0ac51f5e3eb842b08463a423ebcefb084a3a4a3d5c52b077715042b1439387261d6400f83bb072615042b185290cef16242bd86488727157c38f87e50fae157c1d687ab06ba0d6c1f687ab0b12160c33b8393143e290c21d900487270e4c3f8861112791fc62bd85830fdb026430a47e58abe28d41c989508faf1eac2bd85890c960d6c294835f0182107a3d5c5890af6114c32443bb8f3e0eea1d6c35b06ba1c941d683ea8f3f03cc00347258abe23fa38fca0f0016251a114c1f3045248722f5c3332081157e2af85ea8e3714ac371c53f0ac517ae1ad835d07cd157e07a855e84534c54114459d81e63e0a2bfcd79115915ae2a2850e8abf0d6c1ae81b887770d7c1b083ba893314dc1938fca801715fc005837186e20d741af8361093211ec2ac855d073237bc6f9850e89330dc41ae855f093238841cd8dee8abf0dc41ae8e25073637ca24cc35d06be0d6c1b083e70777157c2ad850e86e30d741ad83bb086a0f9c0e5c35b0ab215746ea8dd11f01002e2bf835d06b617ac00584c707cd002e1b8857f06ba16742b583b109320e6473183af07320d7400581cb1e65002e1cc83af01d203bc1ae871b007e167c00581c50dc5002e1cc871b00160d7477c471b86ba3baa005c39900151b8e7508e81013e07cc35dcca52341002e07480ef06ba3a8c0058e828ad715ac48b46ad876e38aa2cec5eb06b63c841ae835b1e3615fc1ad83a50b3a397a1b8c57f072e007c00b809b0bd615fc1b88e6906ba1ab41cc8e628d5b0d6c72f43718bd615fc1ae835b122e451443183710aaa0ec41d28f1a86e30ed41b84699898e154234ac235062a49f22f5c5eb122d18967c889ee8c3f0c448f145eb886a17aa2fac16502ce1e1a2b2c30f0ac915ae2b585548be7149440892568aff179c1c98916879311dc423439387260f2423dc5610ab215747058e0f1f010f261c988ff08b23cfc23d857f0792243a23dc8ff0be6138423d45f38bce245a2f5c5250ad63d5a2f3c56b072614947ab457f87260d6c2bf8f208b7b0d741ad92fa8b6715ac2a9457f91fe1d7c2c4857b08b6113c32444918996243a1ddc4910abe0eea248c35b1e410f960828e3a872723fc1f28393092215fc27289168aff15fc48783930922138448b457f8ebe15ec2c684730db6249c1ad86b11e51) (q (ReplayFast.packedGroup 6 0x5c0ae89170a12191c220859c8b1b197492745838a320f62248c331092115be29a8ca08abf008c48f43d9865a0f621e4c3371f5d0eb61998f988483116c686418f879248ca011c8550c7a005e462815d122e008c00b853308aa288c21a818f0a9e218c3c0879f11ad063e011801708b6141200bc8d702ba245c46285190482008c42983ad10c61e042bd835d002e0d6c184935b0286041445c818f0f3e113c47f80f503e6395c775839f1dd10eb6011843502ba3d5c48b424182ba245c01187ed089e14cc0ae8917129e008c21a85050a9e218c3c088c511fe09041d68a170a62418c4734505898e1c92248c2b323690eb68a7890e86e31ac49ae424191ae0dcc497411d8c161d2a062c3131b7501960de929c804f0cdc3bb402391ae009c011815d122e0d7c1ad8065083e406412085110a6214cc4108491023a1542032c0a700ca009c0ae891706ba0d6c06289510a3214cc9ad878110c603bc34c83ec818b009c1ae835b0fe2057448b83ad004618ec0138927002e15ec2de818b072e100426380e5018a155477688611ec63d740778159177630f494f842b06e103160ae8917075a008c31d8027124e16f4053815917760cbc062842716a64c3a062c92717760cbc92d8505135101960ae891708821a0c011835b0482009c1cb8401037a0d7407780e507de03147968f1f1d4a399c1118065006602243cd87991f7219fc60f8c011dda15bc77d40c586b603142b78eed06e2157c776805f26c60224215879b1d323ee460f437186ba0d6c78c8e611d3e307c01f8059104503161ae835b018a3c647308ef71d3e00cc2e1806307aa08248d840c5837a0d6c1b880c50abf10ac72740c5806603121b8c42b1d31031602f80890cc21f5c8d28798804f23fc011802702ba245c0de85830af60dc4062861306c2157c298859d200e249a2afc02706e203142af85890af6192c189858c818b0314356458d8b064d021b8c023004e03bc120c35f06b6179c20f40c582ba10f448b4027804e057448b843d004e031407780270abe131c0ae8917004618ec1af835b083e1444299854d023b218c7b3892f0ece495c1858940818b0d741ad8a0e804f008c31d871e8047057448b8241146a21ec0ae89170b1215ec32683ad0b061634328831306e20314357860d0e1e0904011855f009204741ae8027002e0d7c0e681c3057e285c08b852f0952472243dc15d122e16242bd865106260904011855f098e288c0de835d06a20c6c5df8f2f1e8e10ac98740c582ba245c12083710b1215ec32880230abe131c51180170b06062c30c9095242a1d049ba853312c9008e00b8023018a21ec74243718b1215ec1b8864c848316242bd864d0482005c2bd85bd03163bb401180c517ca3a121b8c1bd0d2d09060ae8569122d04763ab85890af6194408e87570b1215ec22a864a823b06f41ae811d1bfe37641b8824111150476445811d04830d6c1af84f901ca107a08ec1bd023a09023c7c78f0ecd222e2c487570af61942286c241023a37fc1b8c42b19d909060de835d1115072e0de835d17a22ecc2868dfc837b06f446781cb120e09020e5c1cb128e252c2928371143d251e0e585210a460dc44ad41cb8396280c4dd8907122e0e4c21b84db1401072e48389170726072c23d4479872615740728946839711e40e54947803e001c7c082e105e600040fe4371920e245c1c985590aba06f400f801700461d5c31e8f81018a001a0e5c907122e056c1c9865506e2072c26d8a111416251c4b4840305fe4a7c7ed814488f3241c48b8393009211e24ddc907122e11ec1c94141898e157c0a088fe92cb153c4318781121e23148a788e6920f28644fc89070caa288c4dd8bfd12c926ee4838a23143227e432a89ba92cb241c5118a1913f2195465e832f065a26fc4b289c9181f036c19d4bc1a53e4d843b84a35887210f45054a19920e15a24d8c9b104cd283e7908f2f073e39a24fcc1bd075a24da4dfc323065227e24d3c30f134d26ee65e832f177d264e1948cbc920f06f4467c63b10a919de72f86771cc5124626384cb02821242402d27b253d15c606d906a8a0b14645dd8927253e002c45a89bf0f024d6a0dec35f06b6141426381bd086a233c48b8571132614c420f8647014e14cc48388049327233c48b81bd1326002c2208a349327233c48b88050379241e28c855110c61e040a28309088226ea467cef10ae214a402483f88ae315c40de479f93de241a33bc39d1cd906f67788759178206f42f3c5890af6233c326459d92a2002c51a424182ba245a0decef10a0a16242c1859d182e057c33b8ef10682090460b891714321d6428284c70caa0d741ad85e7037a0fbc2f0855526d21a320dec0e9062207840de45e7862207841a0891706c21d642c1857b0c26179c35680e9037b03bc0de82168bcf1d64013858d0bce3ebc70582f724a2264a33bc5890b0619ea120cef10a0a16242c182410b3b19ec06d879d09664802120c5890b06283c33d81e11de20d04227879f0eb2009c00f858d0cee0c6417b82411f5e4944076925f20d5090660b879f141e245c2278a230cee09040638c1a84833bc43ac85890b0619ec1a0831903c20bdc2bd801f002e085c120918501e607f2120c1e1004e16344c1859d0481283e60b879f1de20d843ac850509ce15147c0852d08bd179e4a385e7141d) (ReplayFast.packedGroup 6 0x392c6c78db10eba1d642e481b50fd230048cd81ff1a9e01d4681820f0f6639020dacd8f0b92064c7258db10002359c0368c9d0062425c4138cb31c4a06d472391b70faa19fc8cd8568836b1d5c3ac87310c3a42dc2b384731baa08b471a41939b6200046b3806d193a00c46c7805722164192036cdb105e6140417482ef0a0e064c036807100e601bc68182171b1e353c14b820704ee170c2624193800236c417082e905de064c0da83cd07420f8c39a873b053209a40e28a8287c736c40c981b5079a0e8400082e109f21d5c17785070b3a391c13485e707c6071487e8bd917ae128c81f45e785d20bbc14c84b3052d1676000875b05c21d5c177859c879b00046b3875b0eae090c1258e470e7644021d0c1b50326000417082e906a21d6c3ab82ef07420f342cec5a3136244021e6c5671c9636c400082e105de391c13483cd038a363c38b8279186d159e3ad87591c210f365e58bcd05522f5a1d0c1b5032600046d882e109f20bbc283873b1c8e09a41d090fd114e34a46ea84a321ed0e8600587351c961d741778507038a412c99e8d8e836b002c0c980011ace36c417082ef1c6a0e842578df3096a06d43888731079a32c41348e0f1baa1a2c1d18047187e27ac903904c836b36c40c983a1096a06d4000875b05c21d5c3ac82ef0e1e159c2ba92eb092741e42498266896b00046b387570486092c1248e471a521cc491441b59c6a064c1d084af1be616ec0008d670b321d5c25a8567214a375401f839d02ee1f747f2882710ee00f41b785ef08e6100434181b48acf38d40c983a1095e37cc6d8800105c20bbc72382690e420f3462083a31c1d12d60058e3503260e842578df30002359c17082ef0e221cc41e68cb104d2383c6ea868b0746011c61f89eb13a241321d0ce35032636c444483a10e8a12d48528dd50eb61d5c2ce8d290926159c121922e8acf00042b38d668b3b00046b382490acf32c48568df2896b392c0008d671b620b8417482ef1b1e074414c827921fa34a4133824917950e8671a88891c9600046d882e905de0e846c781d1053222321d0c00b1c6a222417082e906a21d6c8568df3079a383c1d0868b0746308462c8c5504421a5c602863926a10f361e68fe510ee12d42f343cd8002359c8f380f119a10e860058e35000236c417082e906a21d6c1778e0f0d160e8c62c8be918aa1a5c0cf8c350dca09a20c9c1931b1e42b4005816b0eba1d6c28087590a0e185c25d85db1fa2403c2c881c522dd064e7128db10326353c2b38df307420f322b3c00b1a9e019c6d8827705d20bbc0c882970eba1d6c215865f0bb2159c00185a113f616422b3c1911c4a00046d8875d1c6a07443a68ca7131e220c6ea442b8a02141c25f41939c4a36c40c987e30fce3f9442c842b0972392c38e85c704f200046b386ed0ace46842bdc0ef19a110ae6f981950b3a3904215857a87430e841cd8e0f0bcf047c6ea45c380021d6c3ac8bb91822379c0018e108b3b06443d645898eb61d647c7838d074e000c71a4193832637cc2e487550af703a468141938972392c2e38279038e065c0c98e408ad312cc6a7455f85d20bbc373829917b5156623484d50935153e0f083390a1b012417b450580923de2261c2eb05ba099a23dc1f30fb111e600580bb2635107e54383f995260aac5414393801616b49a8435f80164c0c671435d9b323d7c80a435b854648920dec79702ab0bfc07541418a32270c80680648047458c4314017887a35e2005c017001604f442a87570b39005e4478016803f036c19f8fc88017005c005801f09aa057a00fc00b0726057a00bc1410046005c22d801f08aa245c299931f086a14142a7835f06b50506497801f122e005c299802308aa4c7c21a845b0a0a153c4318d5d06b5008e00b801f122e0504011835b0a664cac2a888631ece24bc00f89172656483a011c0170c76008c00f89170016057c0aa85691d4e06f41ae8f2f06c310ac7a341418282130a011c35b002e008c42a863b0a220d841afc35f11890d8600f89170a66157a1afc2ff002e18ec4318781028a18f4440435b801623da0e5c42724b5008e00f800b02be04f47c0875710a9007e2c4857b06be0d6c1c9855d0ac2156400f8f810eae008c0728479083e1942011c1bd0a19007e1c98561003e193c0e54017837a008c00b83930aba15645ff83f8802f245c01183610986002c4878513037a23dc48f801711964a4c06380cf11be089c94088d6802f005c011c02302b624dc1c981bd06ba247c465865d08f63d842128f348b7b0cfc91840238016057c48b894f027a21543ab89370a6a008c298859d8a8e3e022c6c797067226cc15191568a1315043ba40238a12154c4308f5d0045157e51185690aa5019617f859a8047002c47b891f21ea24da00bc1bd2035002e011859d02ba245c0ac806511de154c4308f5d0abe005c2de858d0016249c4bd8ca1134227922c6c0230b3a057448b815900ca23bc2a988611f7a3d742af8017037a191c2e1897f12de32844b09069018e16322e1c0230b3a057448b815900ca23bc2a988611ec6157c2f390150b85179e011859d02ba245c0328017134224da2e1cf5d13ce19745e045bd804616740ae891702b20194477855310c23d742af801712ba24ec65089a11289167600b815d122e145c28c85151296191c4ad40238046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8401f8f7b1c82012c6ea80531c1e03c466881fd07b6487434884010faa0724046404b8002359c2cc85e1214a17947fa403f80761f6a01ec03b0a02141c262403b8016012c72580030eba1d6c17482ef009e389401e803b1c6a173c25885a51a9e0e542c88d8f054209fc475403b807a013c712804b1c96000c0008d670bc216642dc803f00ae34a401d8fe510ee017470783bd193a42942f2868b0bd90176001804f1c4a00f40008d670b32015c694803b1fca21dc0258e4b082a16e40008d670b3217843ae875707ae17942f6868322c9015e01e804f00ba389201fc0011ace166401e804f1c4a012c7258003007e353c02b803b1a5201762d58bd280af1f547f2867f10ee428c0d98d8f1c8e05ac2d78802807700046b3803b0eb61d5c0bb81890486391c39f9076807f013c2588e24807b013c712804b1c96000c6ea805d00ae327403680731c6a00f42588d4e807b2ebc2dc80011ace167c01f87570f36425c7dc8fe510fa00f40bb81b30be211cc1218e470e22194a039c5cf0e824ce2036c057193a01740008d671baa167c01f804f1c4a01b471a84b11a9e016c044879b1f720dbc200804f1c4a000c3a085cf0eba1d5c2d08613072a164c32886831b1e39040f587e080db015c64e8e0f00ba00046b38dd5007e013c712804b1c9616e434590a710fa425c258808900b6353a02bc05d1baa015c71a806d1c1e014e0008d6700a615ea036c0011ace44a40788e4123be334202ecdd50002359c02e8e35076e0ebc64e8e0f225239040788cd1225617746c78687041211ea02ecdd5009e389400185cf0e82015c64e83b12672383a02bc5cf1baa013c71280030002359c17084f905de141c03981cd21fa4254694826f1c8e128c0ba404f8096140428384c7097e013c0258e4b00ae46f471a40578002359c6ea859f007e000c3ad87570b721c641d980c3223e40947238d2910ee098c7dc803d08e648ba027c04f0b9e38d402b83bf07721d8464e40578096013c2ee85cf00ae00046b38e350b32363c725934b00da21dc43a8c9d1fca19fc02e4057898e10aa027c4c70096140428384bf0096392c0278e350002359c2cc8057269621d433f88771fca017464e806d1b1e05ac2d5880280db00046b38e4b1c6a16649a588771fca00c40bb824310fa425c63e86df1a51017600180011ace446c6c790f323ce340c0718cd080af013c71a83bf0772327408f8e0e809f1d743ad85a510fe3f72025c0030546012c71a80870ace013c001875b0eae2a2415a91011c8e2c1c7c48b04809f012c71a84af1c4a1764896875d0eb601cc43f8c9d0b4a0ed46ea404b8bb2012c8958c9c809712e46a78003095e38940008d670062016c1df808b0f3219fc0258711051e197c6c782732355012e2578e250972353c0008d6700620efc02d808b212e21f42cc841d215a363a001c0011ace36c40368c9d0096013c0018e350b32015c02e8df30cbe12bc25c8e251a9e0efc02d810b1b1e0764873405d800215b46b340578002359c0018e350096013c0368c9d00ae42b42b68df280af000c72580570e8a38d46d880011ace01b464e8d8f03aa43642af87e3076e3f946ea90271eda34a202bc0031c6a012c027806d193a00046b3856d1be6015c0ec889680af013c6d880011b1e075444640038096013c6d880011ace01b464e82e105de015c71280031c96017472382690e8e092c34d8c4113e6228405a83a91b1e37546f985a510050176005806d193a015c71280011ace00c43ae875b0b4601742c88c470ba237cc9108d8e80bb000c725806d193a36c402b8e250096013c0008d6702d6363c13c88a113f609241da8d291eda3752001c00b009636c40008d670eba1d6c17082ef0b9a159c2d0872f000616447238269049627aa02bc04b00ae392c39a856680af002c02580571b6200046b3806d193a00c43ae82ef0a0e017439d8e47236e1f5433f90d91b1e05ac2e8904b036d01760058db1079a012c027806d00021d743ad82e105de16741348c41186e27cc13c827b1b1e353c2e884b10b2237cc2d28102809f36c4388804f0ace392c38b871d1c8e1674712404f8e2236c4000875b05c21d5c3ac82ef1c6a013c39088891c4a391c387861d0aea124a025c06d193a01fc71a807502d601746f988030002359c6d8803104e6012c2d48e4680ff01d40b5805d1be6200c6d880011ace01b464e803105d20bbc2d185a51c8e37548db87dd104e2fbc71284af09620a6a02ec00b00ea05ac3ae875b00ba38d42e8807b8b42164202ec38b00ea36c40008d6700da3274018875b0a020ba43ac82ef0a0e0eac2cc807b1a9e0a6c02e856d0f361c447f2900f096a05da03dc0011ace01b464e8075052a22242b6407584e600046b3806d193a0ba41778d8f05320a5c25c8df321821fa484b8cb30966389202bc2e905de015c03a8135052d01d602b806d193a1d743ad850105d21d6403b81a500fe01ec0d781a902ae37cc43f80751c6a0eac5f68bbd06ba2e0a03acdb10002359c03682e105de168c2d293231c8e040c1258bce80af01b4280850700ae01fc03d84c500fe37cc64e80011ace1d743ad87590bb621fc38785a10e2215b471a40578016015c00e8db10eba142c17a850109f2363c0c98e4b00ea37cc03e84af0cbe1a946a78e250b421d342d782771c6a329c6ea40758326) (ReplayFast.packedGroup 6 0xd3c0e7448791c6043c460427782d605bc81a424b86420c8c4be40218042009400a81171216138c293858b0b0a15f42c7853f08d2158c24e845308b2002a010c02111c624ac8df88c0804313744718015004a045c13b88c1121614ac00e85030a3e043c8a787c1109a1b8c29587570b1600842ad824b08a6116435483ff120623ec287836508c2121a13bc52b0d92127c9bb849b04ed0e160ad88c684ef14ac2be80150d92127c13b84a109fa0e1427dc4570ac5126e3648415094109de2c5857d235e0c64326424b8b1615f4935845d08a61932106c6c92041054e27c88e30496126c13b88c10496009400a84f9022e00740a98933068604dc106890b068b15146ce420d82d6043c75d8eb304fe1bdc760415389f623cc4608231049605ac0a988db067e231c106892b235e242c7d486a924d2057a106c53d063a0c1445e83d123123bca0a9c76b09f607fc1a281531182092c012801509f2045c106892b1182092c012801509f2045c8d7890b021e3b0a27dc8c10496009400a84f9022e05ac00e84fb066a0ccc19b813711b624cc106892b242a242c0878ebb119a4c4c07482071d1508363a98305027208c40b581691d863bcc7738ed3049e09fc106903289f7126c13bcdb11f0d092e01284f9093600740b4824b026e093419a8f8704ee238c1248d6684ef009400a81171a51093647182a511e5092e27c824d11c6009400a811702d605a446682771d623abc13c824b1d6e140475a4277919a05ac0b4827704f63ae475f824b0a023af2126c4f902d605a4126827711c60924772424d89f205ac0b4824d1d9a0924471424d82d213ec1268249119a3b3c76885018e5e46ea27dc4f911c5126e00a802509f2045c27d88e3004a007409e849b026e36bc0b581690a02092469582771aa1140668482771a0913ee475849b85ce05ac0b7849a89f30054012816f02d209a413386d1023112d649188e30d6624aa251c5412569126e37f829889271c1c14f4483854a486a215c43b249d1076338877c882f067c784440b8a9611048f48b0e87c70874044821687b7110471b43d7809e06bc2e583ea87ab08d4282875b0002021c13443d197e2053a1e6c7510a3a202a1e1c65519790ea61b2851b09110e9e28d8365081506d60da8778874311c409684be872b1c1c380804e8727029c7c1434983c20d221b5c1e11f920d2610b839303f90bc617f87bf00c90bbe3c08f671ee90ba624f86df09350a7e2a28774852f14ac29f85630d923da42ac925300a20f0a148c7811ece38ec7bf8764851f0c5c3b4428d9ec64052116c5410a561de40da877a83f34d9c80a41f78a3e043c24141d583ee07e417b41c78ed213cc27d87791f0e022a0dfc9df0c8618c402741b58ba6188402941b38df2273a0d7c6210baa013a0d2c5130aa1066e45a88bb0f021f440a881999c76269444941958c1a1a5a0c9cf0f1ea609e477f41898b7e071a005c00b263905de0058cfa82eb002c942413580161afa095c00b025504860059206823f002c904410b8016338a081c00b069103c60058d1a81c7002c17840c380161e8205ac00b199502360058cde8117002c3fb408980164d42043c00b0dc9020e005928880ff002c661407b80161bf203ac00b25bd01ce00592d280db002c976406b80164b42034c00b24f1017e005925c80bb002c82c405780164042029c00b0241013e00585908053002c014404b8a8a1bdc3ba403f8a2e14d43c7403d9eba366201dc2a5229900c601681be800700f471a803b0006140428380310e6e1d0425d4031807a38d401d8df300061404283803f051e159c6c782910b9212f401885a107a100fe01f803d1c6a00ec6f980030a02141c72585c5009e12ec2628d8f006220448918c9d074a327c7074031807637cc035803f007a38d400180011ace1d640e68c9d020600c41d285a5217e383c20b8d2919a207cc02587d50cfe066485881ff1c821a4c33e404b8002359c3ad8757031205cc723824306d500fe01e8e35007637cc001803f1c82170402588350fd6013c8c68d8e809f14042838ffb098a12f439c828e8097417c1c68d8f00d23fec6a7403f801600f471a803b1be6000c3ae875b0b9600fc4c8807a807f00046b381c3039a363c64e905f006220d43d183d4807b00ec2808507007a12ec01d8df3007a3894001804b051e363c01d8df3007e390401e8e25074e00046b385992619012e1d385bb0002359c2cc87110be221d48188ff51b1e449c9a78c9c807f00ec6f9803d1c4a0e9c2dd80030eb614043ac8507007e363c025900f224e1ccc64e8e47269e42cc44e404b807600f40ca403f874e00046b3859900d600fc725934b2166427a01fc06b0002359c1d385bb0b32174c5068711083a066c43a82732062162201ec03b1be600fc64e87b7000600f439c828f1b1e00046b38599007637cc50685d3261a390201fc003007a1ce41478d8f007637cc2dd80011ace00c41d58a0d0aea4d3c0008d670eba1d5c41688331fca21f4439808303d61a0c325403d807637cc01e8c9d075600046b38e4b0b7616642f0803f20fe020c38885e50d0600046b3875d0eb61d5c2d490bd0db607ac239848f184e375201fc3ab0002359c02f8031213100f6725800305e60ba401e806f007e0704146829f19e615c4845403f807637cc6c7806b0002359c2cc875d05e6)) (q (ReplayFast.packedGroup 6 0x25ac053852300924d647db400b85fe1404005897712e64514292881510c60d2c125801d1eb225d200ac8cd054605b41a3857d02d60054012816f23764c4c04c8003043e093408b89830a9e09dc8398319002e024420c84b3094211a425b82b0843f0a8c0b783150a9e13e410f438586820bda1a7c0e503f90cd62d189b2850f276461e4037806e1aea09bc5231f6d04663548482803b05ac0b6801c80430bfc2918142803b0d042874017918224ac47191bf1215002e00a80250016135408c8017026e137426a849f0afa163c36d8eca802f2304495800b09aa137401082a301f20c841c2400b8016007400b421f92460aa44754017802e2332010c57d002a00942c781690232354a00ec92b003a23042be8015004a163c1f2892b00161794460401d8042002c27c8315118224ac469853f0c4a240c4e682868017230410f86e7066a008415b892b11d60c7401082b705460bfc00a8025003a15b408c86a900150cd646082a305fe056c49588c712460c844d992db0ada205448586a90a0d087e19a88c112560d3c01082b705460bfc00a8025003a046400586a904ba15b47248e4b06363e1a005c02102de05a413782d9043e002c010401d8042149429f82ff003a149c23486d120420bbc25f81051f9a20541789247229a27fa1a7c8c112560d3c1918321066a231c9008932869f0a8c17f816f02d20d2c2b688150d521e047b38e3b020a3da41a785ef04de179c23e923d124511f617f834b10263d742e285bb0c2224ca22bc6a90a050cd6460833500420b0c37b87331336002e29282a30a7e0bfc2be8015004a115c4e6800b071204642f7848706460bc42b685c508fe11f479145c5942618944da4487944218944e04457854624cc2f385c4866b115c49588c10afa0054012858f066a0f9636e81171ed20d3a19ac2a305fe05bc0b486170e16179c2438335069615b440a86a90f020f941374617854624cc2acc32301f1115e2c2858f08ae156438746118a724a1a2acc2a30c220ad42ac88131eba24cc4eb83848c2323042be8015004a163c36e81171ed20d3c09b8a29147e147c1784559918201944cf4457868e0054012870b0b760b241668457001604642f781528017162c2c2857d0b1e149c2ac800b0a19115e29f89cd0b1616142be858f0db6098c29384690a1a1274005c4570015141e3c085068be345143e545e5862a17921a7c34f026e355a2f7c16f02d243ea2f3c315050f0a1c4694417856a105a2f2c16f02d209a613485db891a099a2e4c1052241171619182ff02de05a4292856d1a3e0bc20f8c13910262054404878103e24d6a2e1d1ef029d17063cb80648b7715044e645af88ba158a2d1c8131ec63d7427e459d854a164e1808cdb0ec9164628b858986020aac4d7885a8af714544ab45718a2e36fa2b6d0030695121e09e84868acf0bfc2b344fd987a432494f41ed8f7a27ba0a9c1ed02a6140427e88d28ad3132c0d245678a6e14641a58fb71026206c0538f63107e05442a980c7086a03da2afcf67254d0cd6190831d12c5054e0f680170546234c4638321118227b4481815301f224aa0a9c1530c760cd448d450f8ce20862286c53f09aa158a285c5170aa1141e71d8503820a3da2280c16b02da0cfc24d44b58a6a1dc2243c75906863e1a0f6c15311e504de243890a802f005c989809911f5005e1cb81ed02a623cc49188d3026e244c98980e9096a133c17e88eb01d6005c40d44b582da140a09bd313003a03a42c291bb0afa184c0b6802502b6230446384b50a0604da25ac92302da12d428082a911d6140e4c184fc8a031b9c280870b126640a403245018b0a163c38784a309fb088446d44b582d60a7447582a90442236c10d86711c7e24ca19ac8f3044e234a0f6d1bb0c1a4c4c0a9816b02da05a4074833503da085c19f93330042057a19ac0e902a605ac0b6872f096a0cd427c44b582a600840af9201217607b2126c24d11d50cd616c821703d90a1e113891a83db07b44d189c7044e27720f6c1ed135608944dc41ed8442088c5024153866a0a1c16084b503da0b641988152866b07b419b8933050e0cd415f88cc866b05a40f682d9050e05bc133810504d21aa425a8335063613f4463853d0a0228e46ab89528a031bac3b788b51ece24ac46988c106163dba27ec28702d207b416c816f04ce09a400a80250dae046225ac1ed066223aa102cf5d101208143b8428783da0cd4463828703da0cdc499428783da12d40f6833109fa23ac18d88e30ea604ec14344fd82d607b429e88b506361f2c0a880c706360b843b844b58666236a170c20b04123a52143c231240a234a0a3c7c5028d07b614381ed09fa1d5c25a84fd0afa163c143875703da1b7472341ed85c20b144c0828709fa008417082c505761d3c3ab875902d2262c4cd899f132e263c183851704620ca46318d6703da202482942e1850e0b841a844fd850e0b8438d828705c2389c14382e106a20a1c1598999131e163c3ac85850e1e267c3758e4a850f05b40b782870626143224fc34f147227dc35b8a28869f0d3c4f886b113e50a1e02482871f0d126e06d8216869f1acc35c8a24850f126c466830f05f20d3c460828712560574489809902b223ec49184b5118e133c29b88a4850f24ac8dd86110c1a00840ac88fb1226246c4638447050d126e0b58169119a) (q (ReplayFast.packedGroup 6 0x3bd216fc2e705be08b2325c84710721012311c753126916ee291813b06b20d5c4068847117620e42dd929f126917ce1a0822c8b0b13ac2f985850c3b04ec1ac83570a764afa2f9c35306ae259c4b68939088617ca30bc15b119113ae0ad84ea8a87150c2b146118a56158a2f7c1330e16489a0fbc6b703ed179e11a8dca8a070dd428186a909ee0f3c80c45e5814e454a2d7c32306020bc422b856c89d7232427584db0b5e11643d5442f86aa0d5c29d842f02a116be2d789348b8b18ec48e45af82ba13ac2d789050c8e18ec48e88f5044e23522e1c83b080916be27585af03db14f43a9813b06b20d5c461891d0a4618f442381ed11a916ee1a983570d1210122d7c53d06aa0d5c2d745a38b4643d22d7c43b24fe168e32e88428b1f04ec1ac835709e21f4c0a74557860226ca275c53b125a163c09d84eb0aad163e0ae88f48b1748e492c45858a4a14844a4457d86a60d64358851d207a22522abc35906ae4afa275c52511850f36180832126d50a3e1ab8359079a24b4295884b06a6120435486b7051e2392244c7cb2029121624284eb0911153e2a78f25073e3cca2a7c3b707563c6a06fc4dd01bd0a1e7b18f5d050d143e41886f50dde020a286c35706b2202a283c3392565140e2968d57206604144568e012295140615482a7159113ee56a82a515ed0ece29587ab09f6413400883b30ed20c649099080876715043ac92bd09150e6e1d9839b076a3c447828fdf1cb513ee20a930889f30c8c18083dd0a2e0d2c38e872324764cda25bc6671979045e19b83130a62045a250c235262d127e06d821a88f310ec87a865d116103762d48623009d002e00580dc8477002c11d43a180160e8208bc00b022d05a6005816882d7002c0b54091801602420b6c00b02d906be00581ae872b002c1ca43d780160f5a0dfc00b037d08b6005822c86bf002c23c418b80160d7a0bac00b02e904d600581348257002c09541218016048208fc00b023d042e005810a8187002c06140b5801602d2046c00b0119022e005808a8107002c041407f801601fa03dc00b00f501d6005807480e7002c039406d801601b2035c00b00d501a6005806880bf002c02f40578016015a029c00b00a5013e005804e8053002c01440018002062a033c067218d121e351876882a72b6c54e82211565002e466815303d6002a23ec517099e14cc21e924d10b511ae41f8f58806f027c01b441fa586290c7a283b71cd1107629f84dd139906a629381a888333d747b1853d029e49bc4eb43e588d2135425f43d5912e4cfa1b5d26125521dd21a7c6210d2d037e29f85ae81bb037c06e8029025647d2157c60d0497075c02281d0847b03ec88c8bc8847714bc36486350c521da43a182db0bee11ac02741a989c213ea02ec33925c6078410b81a900ba3f241a7823b0caa0e844c1804905ee0c4411e815b04962a5c5238a95150e2a0c547829b864614d48e7424b847a056c19c92e303c2085c0d4823b00ba012417b83a1130627a454a8a8f0a662a4417c83da847b0ce497181e1042e06a411d805d00920bdc1888983150e08f419c92e303c20e844c1836b152a0ce497181e1042e06a411d805d00920bdc17c8fc9069e0e844c182af07aa092c091829b0df22a4a125c321049610640d983e517ad10661908bd507cb14ec2e183d084971494125855687ab0c845a881b30df214ec5a7829b16a6092c6db42af83c2260c523833925c6078410b8fc9069e06a411d865513060f5419082731b024a7c6be88bb117a1ef440987d1131226344498e3b00ca30f404f80fb006a0abc030915087ab07844c18a9686d707844c18a62847b07844c1823d14c60ce497181e1042e06a411d805d00920bdc18882f91f920d3c1d08983152a0dac5a383210e22495c4578797083e0d2a1b5c6b3055626cc40a8f670ec508f619c92e303c2085c0d4823b00ba012417b831113062a1a02ec3390eb61d647e4875d03c2085c02e86391f2508ee19c82db047608f4034836a87430ce40f0821703521d5c18c83a100d204fc8b343a186321d5c19c81e100923cec1b5434f862a0f521a6c10f05e1092e6ae87ca83ab0bec125400180020752149c2e305250cd60009186864b149c286420d8a5e0832179c54707410b861888f1685630d0420e40e385ca038a13bc30922f5095e1868f74849b169c5a5424b854a47ca124c2fb2399087e2d091f6816b0adc05a41b58002095a0b7c3190649038e17980e282db15147ff862f072902462a2809082d715140b4c313066e045e0da900a81230e543bc4025950e089c53f401d945a154200bc28d10c1002e469858b0b0a05ac0b6816f02d2002c00b831103fa0124048801d0c7a009433c834d022e0394100c2e11d5a081c7804117862205b40b481fd01de4c4c4c2401d862205b40b481fd014e0072048c16d02de1d6419b82f6802f002c469801711e500764608d751255005e00b801c804b1d5c8f8401d91b6089448d401791b618f4495831f11820bfc09c816b02d21d4492b80f9114622b415187950bca38ec4718245049220241008ee4802b0b8465e400b8016234c0b5816d02d223cc188834f0bd5002e46988c102d60bfc00a800b06420cd44d98815228a24ac0b6816f02d21d5c18c864703fa029c024813705ee0d04510400b8a0205b40b7816900161d5c18c864703fa) (ReplayFast.packedGroup 6 0x1acc0308f851aae22b407d810d0f2a04a444991410f710b9e3e588b513ae437c168c6e702461242025c52d06be0dfc8a5400586aa131c1a9800505ce17bc2d783c50096230c28c853305a2154c4368797080a23d2168c5af0a66110421c891d120a18ec168892c85cf16bc1aa82e70c990f16173892486b30c7465d4357872a188a1aac5af0a660d4c00288c30b5e146409c835906aa0d5c8b984eb24010b9e1a9924700090b7e451929885a3230c18687510b5e146409c835906ae49c2002c0051191012e00281591191001646185af0a32001402582df0b15012e2d785371186146409c835906ae0b9c1e282d1000a16bc46185191456132c0258a3a85bf1d44496404b8b1e0b7c02543c5878a1d4422843c5918604e41ab83590b5e146429b880d115a10bc1e286a920661146002892c885f16bc29b8005020a114449643c5898e230c09c835706b216bc28c8537101a22b40029257078a28742349108878b230c09c85af0a3214dc286886312ad0b4600285af0a6e0b44461851902720d641ab8a4105cf1d442a1400585ce0d1c0a4800502bd0b9e173852f06a605ac47a435385a224d2173c5af0a6e052416888c30a3200141aa82e70b160d4c7118df1078a057c32584e685cf0524002815f05a216bc325864c85a31a94461845705a248542e1830d12590b461ac83570b5e230c96e88b50a6a0b443b786e708ae1a9428c8753027245cc26384f10f8e24348a784c911ca23f4160811d05ce2472168c4570d4a13c43e388c305a20cbc19683291192237447682bb0b8624348a781330dfe10ba2e1c8c30b5e146422b86a50a6a0d641ab87530272203445692150d59115e46185af0a320d641ab8753027214d48b984c709e21f1c96e88630c9a249426788fd08d2115c1688143020a430c4ab890488af230c2d7851906b20d5c3a981390a6a45cc49292dd10c619342a984c70f9622d43b884570b851a9647a85af0a6a230c28c835906ae4b7443185530ea604e48b984c7101a22b440a88b505fe0c8c99b834b0ee21b9c151871d0d12249448e86a50d5b1d9c49646a58e8e1d2c35e85f700e51a8e189817489e3230c2d7851902720d641ab87530a6a13c2025c04b146508ee11d86350c521a6637d86f1009d1a4e0f3812a8d230acc7f74451918604e41ac835708a107260e490d28cff148c05983211f6d19e62378d348cbf08c415392828c3b339c23485490f3a187425f42b18e160ac2329c7150ec9055e2a3807502ad048630581210e95194661e85a3884e154a16fc4410b460b7c32a8d2713c5170e46485350ede48cc37388ed0b86489a327c12324a5193648684cb1249192e5e289348b473d6442085a2892719b424946238a8a11a41a1807519ce055c913861d898a135c8fe4617863a00722e2c3430e1635b22e1c1331191163e5e28a0680971bdc2a28005145e0d541ab92b5009648044f1858f0caa25e429980cf086616ee7b581508b5f001448a45a386aa0d5c299842c8b170d641ab813b0a6e45ca2c2c545022d15f6336804a89d737c42578e2281af0c0407540d381ae034c014435386a60d641ab8dd31b9e45ca0b4c52f02d113362f48726800b057400242df86560b7a240d29f08af109c61e4005800a23d2228ce3b0a4a4582202c15511d90ece70c8612851f3d9c3c08e3b08ae40ca002c4eb11fa056c46488c3080a0a3c1d9891d08a20014266848087670a3c2638405076624d422987ab125a149430e428f880a0a3c229848087cb14fc1f24481864a2432147c4050a3e00142be82ff0a760c8409d892d051e1d5c40a85c501d6089c1a582ab044a23b446a88e50a0a2372002c925000a24142298529090224d426e83ba8903230c0ad88c90902247429e8753000a241409c835906ae18ec49685250a8720344569256890313ac47e83b3887e0eca217d19911c910160028904876714e41aa83570b4507b629285ae800b001448e815b03da150495a858f0766232446e843705bd07b62408325000a07b422e8a3683db1614202842f000a07b4464442f8902149c21785428b0b11742c5440582b624d427588fd086e161441c85c306a60d5c20245858ea6170c1ac83570b0a16ea2e1c5230a4225622ddc75306b20d5c4bc85210a72211c09c89388903056c002891d126a12044b8894d0a7a04ec3a9835906ae148c17f88470f7a228c4f789b70c7a4a645154481926a146c1ac875306ae232409d853d108e228c3de8005241e12022c7c31f0642257a2c5c005123910be002891d09aa243426e853f085e131c492857d126a24b495a863d11ba088446a4585827614f4423442f885e185a240c91d125a18f446a89ef118510be26a842f0a46146c4a6442f89aa14f409d83230ea6131c1ac8357108e14342c787bd1026212445a89d7085e13741a9835912aa289c01089ef00ca453c2408105137a0a8c13d89f50d520c5493a89fc885f131c1a98359121a230c240871700c9001627588fd0886185c29d8004876713ac47e40059186185c29181490802001409d835306b20d5c32585611c190b9e3a9835906ae14e42c542df819e10ba002c585120a230c49680050c4614ec2dd40058a460bfc3d5843506420b7c29d800485bf0d4c1ab82a31366170c40a40058f5603b407a82df09d60d4c00283550766374c78d8f031cbe3a74856858f18e6)))) (q (q (ReplayFast.packedGroup 6 0x36fc354874915161bfc04c81d71f860fca3bbc88b113a1c6c3bb8533113e2ae45898b11162a0c0401e850a8eef227438d81111572102c3bb887c91172274445489f863e0c8c614488b8222110438d8ab911162c3a44ec4390221224e18b806b0ed1223e3658e2f0e861bec039471b822210e45774369809e0b0c3a24111822245b21b3c36906ce1c6a446c35d162917be28a85ee911718f443e48898c7a21d2268c53309a1220e53c8a7b01fa29120f2c1e303ca0ffa440c51510ff0cac3e6487b844a15fa3dac2211559081e75382071df9170e5258ac11566146437589868aff088455441118f6a04442bf887b15722c545b885c290f715fc55c857f022221ec43ec221154521ee2bf8111044a1ddc587457f82221ed42bf887b0a2a2f8c561487b8a2a14cc2f78957147a2cca2bfc57f10f62a645258625158521ee1108aad149203f49238aaa8aff491c2bf48739496215692b8ac28aff15fc35aca4b158203f4561457f8a2a14cc4ab88611f7a15fc43687970eee1ad23dac7b50222215455c8a55162a14642e148558f6a044442a851510e614cc4ab88630f0221d654c89ef149521ce28a85ef10df088455748558f6a044431e85150a66255c4308f5d10aa216655f90f51589215628a85ef1097089459647b58f6a0d0c088884b10aa2ae20dec1bd10d921561128b0e8f6b044428a853312ae21847de857f10da1e5c1a192470f6a212e314863501211ed635a8a4b1566055456046b58f6a1ad41128b288f6b089457246b582aa1aae1128a5a81730d0c05e80b901ca055a2bfc5470d6a0cec32a884a82232bbc28a8ab514a2215457c80fd15ee491c42c40fd8ea204e41fb85330a2a15fc4ab886110c6211c3c08f67112638ec42d9033015e03f408886ab0f6a119a42acaef0a2a2ad442a885995f612de19684b68477136411d48578c6a1a6242aca5115de14cc28a895710c61e044f78a9f0c7a214e900901b0e0e434a0a3c309027208c40a3484b818e21020c7c535031d013e71786cf009d11b62368144842b151435a870b04291876099870b0c391c1638291dc9093168430948438cd220e241ac835152513062608614908314cc9274839866e0242397c3310e5d0a769678bdc842b085414e456b8eb215aa1eccb3115820f645944835948e2a5491e8a8c906711a44594827a5ae2a4a260c38f0b9a1302411c5450d6911be237841a8c03135c300482182f220462618f829007200c5af480d808e010c24e460180ae0e3c30083f0900f292c4498ac290072d8442d8b5a900342b45bf87a183ae1e840e741d383a6125c7e747f78a8a227c7e192908fe30fac1f987ed808e4d4a3f5cb1916562b4c8df8a5a82f71f2c7b187811ece21840bd47e98666078418887d704be19223f3c1791a723e0a3f0c697069e1a023eecabb09922ada3edca670fb30f6453b41739fca05ca3ebc5ad03f91f5629a8a7c8ad30c1c1828b68826b04d42b447d387ee033c403418d861a06323e6c0cf0f15063645a818d11751f26393827b0e591f1600b8f588f6f1b2c3db893c8f7f011c1f947bb8a8a4ad22fbc6970bee020a3dbd0e5203d1ece36786030e991eb6383870101051bf616186fc8f471b643ae407d88d212ec03e90aa8ad3136437b87430c161e8a277c323063a2e720b6c4ef0ad1042e085816c8aff48f4265857e8f4b42a424690c48563151415847a389b211a42a286f7068a0a7c7be84ba8f43169c3094789895e1e2239fc86310da1e5c39f43858eb207841c2479f864246423c5c537258d1e2667391fd0f391e0e560877f89962aea313c627234d13ee3bf84fb15b51dfe27d8ae705562b1a3bdd0230ec51dde1a1862d0c7202423b7c32310c2358443645e7856e179a280c60f1a1d13ee28084fa8ec708d415047618c8a18cc02741b5836a07f2303caeb054a2b622fec5fd0c0e013a33bc54f0ced1d761be937280770bec01d475b9662132c58f47558ce2349a20cc1a708311386225837509c20fb2377c8310dea1bbc039474f8c86406c3a79200801b04a43dd800c8e9f1bbc08547478c8618c40274741a052055239fc301222626ca39ccd63241d1706431886d2226170239bc30502891c7e7c6927e8e371c6c38f47358a2e154c7d988708e671f2480a405586f20152398c65503291cbe3ad8f3a847b02349004005800a08f20cdc0050335066600281988ae700142b94725800a45c2006c00500191c8e002878a8e4300143bf471f800a215a38ec00510dd1c6e00287888e3300143c147178a52112c27283ba8e1f0af48be46fd8c1a3c2a372c30709a11436159850c8dc73d746d946df8b9a1a5a36ec6f50a110a063e587cd0f0e2004140442b8a7610aa35fc319045910ae33080cf202a3dac21546bb902a0552134c31502f208d413446ad83c247444c18655018e10aa352d2411f6615a2326c5d321a5192e8e388628bdf10e42e1c66717f916be220865d17f9163e22083728b171e047b3858a855b0cac22080cf0559142e409886111460d2c28587230ae1162e002830d0a4a38ec0a2929901f600d43d24543865e1d4c09d8f631eba41b4404450d861e08d4278c9d505cd080e101878689d708d415a8d8488af0c0491a8f5b01d511460f083391bbe341c0d58082885f228c92b4405943628221e2c2bf1fdd0d56291832f026e27149964353800a) (ReplayFast.packedGroup 6 0x117e1038015009e117c25bc15914e1117e195840b0f990fce103801515720fcc22dc51914a90fce1968667081632f21e1c30f056608d44ea8b3a840f005455c804f002a081c1e18b150a8a402c42186351625081e00a8ab9009e0564103830b002a29c428b83d9a08e4052103c0151572013c00a83d9040e2c542a2900b0cda210c2bc86350106301a103c159040d0f6600a8ab9009e05641e1804f002a0f641e1804f002a405458a87cb0a8a402c4218f670c72495c5ab43d9974607045c543c3809e056400a820686f7199c21e8cbc840f0d74538411d8576047200ac439002907062a28599201506ee1118b2a835f2aac2658aa4802b07040dd8015035e013c0ac8b93172a2ce418684d08383013c0e08bc5037600540d781590a2a081c198c7d50aa5081e28a88631ece1f6446041c1837606bc0278159110503f607e8a7a837706bc44083d8802b00540d7804f0382117c0dd41c1809e06bc00a845f08b614541038bc507860702103c04f035e005422f851507e612dc0ac8331098e116c9738a7d08d2151419b900b10861fdc302837b040e03a41fa43f3809e06bc00a888908be15544318f6708b6183c0ac8a7d07e6166631c884286630564198901714f9117e28a85370aa621844318f5d1ece220422f8bc50482195494f8c3324ae2d8a22fc8810d690056027801508be06ea25ec65d157d117e0d7801507b32b0c28a85370aa6218c7b39257149506ee0ac8a66802f0cc415d91b905b635f200ac04f002e14540dd8bc5002a12dc0e04015898e052429b855310c23d8c00a88a486d71b9c6c841bb809e005c0dd8bc5111207060ac8a7c837705240278017178a0f642aa88611ec6229200bc04f002e0dac28a801710fe1efa00ac535065a261c2a9878b0dce21840638f63002a437c04ed0ad2649005e027809d0382005c0ac8a670aaa218c3c081bb158a151480588430c7221d200bc55510c63d9c3c0804f013a06bc00b888902b229f42a2900b108618e4532887113de2d021f9ca7b10e229920e0c55510c63d9c02781af0a2a269c0e08855100507060ac89a7226e15544318f6710c23d7428a80171b3207021ecc6f70aa90dae0ac81b083832eac5d6885b172d06ee19785c2802f005c2aa41b194f2133c537409d8a2a013c2a58159013a117c0dd84c710821efc1ec88b9036211a42a2900b0246070425e41bb8fb6013c2a2809d08be0dac2aa88631ece05640d7851507e622c42a5832b0f16031c0dd445f809e44dc450409d8a96013c0ac8515013a131c42087bf07b211a42a28337201644dc3fb88b90c9e07068fe81bb88be081a04ec04f0fb615148058655066e1de42aa88631ece21847de81af0b5a0d4443988b31e7e12bc3ee8f2f013a081c0638748813b06ec0e181c11dda3d147348599075602722d6c55510c63d9c17c831110e616b4111929915591f6e02781af02b21f6c2aa88611ec640541f947db8aaa218c7b385150fb623065a19257175922e645c84cf14de126456e48b994f2126457348b38a96117a458cb8724ae2cd2446c09501ed1f767b3878110e2088c4f78b7a8f13292492b8aac8b5b2aa44388b2a87e715544318f6710e506be02781af0b5a223490a83f3098e1e2421a87dd26bd215e18986cb0c7a305416082e320891f7630682c5069e215c3a547898a2a1e240d7804f111a48541f9877f096e1f72446c439035e0fcc3c493430f7e145425b47bf956e133c56043f388721efc02785ad0f121554431878110c23d8c0ac863d111240541f948898aaa00f443047bf8b5a1554431878111111dfe58484c9163d0f661ec84b70efd0f661ec8ab68eff2c241ecc4cf07b117e65848365163d16b63c488a1009d12b62fc869687870cb41e1860e87e72e344f78b42835f10e43c4804f07e6137c2d6888d242a182c22d82410c6a12b41e881af0f7e0e22307c60f1e8d0fce3c4804f0a2a228445884c708b60c4c0ac877f0a5e1da431486c300ae0e3c2fc869707e6021c0748099040e2a02458c04f02b21e242aa886110c61e04458460f8412082c34b8efd1d4e183c98248b19eba3d8c452863d1b3221d2453c32d14cd2296562901514f922860ac888d8a2a2234430889f8a6615ea446cf5d1ec6223480a889d9b3229f2446ca67157e222e5ae8ac49083441c58284cb15fd1e26420804e8eff14cc973855310c23d8c3c490150efd21062a283370ef21c0480585d300e6151419b87790c9a402a3c4ca79202a2b022d6c159009d00062d680008e9310e4420471b89621e22310c5330b1d15a617d856889df0c84277456d83c2260a20bc339082d07c618481f085df0c3417743d785fe15b21e8c62107ad0e4619083d083bf0c340ef429789c60a5a011cb1515fa2c2c5668a550a6a13240d2810f004504d618e8ae482233d6c919404f913a0444027843d15f9013e09a81110e361d2444e888b111a10d4205804f0721223653883210a662ae45898b11202a0c047b1850a8eef145c44f46f7850e21821c8c88d1571074e3148776826b22743a48a70809f182c26f85450dee1dd43a1874b226e15f4334804f026a0b1c3f8809907223eac8f281d2913f0c0400e487d93b6483a3bbc89300d613d431a8073072a34d23a4c88b113a1c6c0888777248e14cc26f843515722c4c5b8840b162a0c0430586671b32365445a82a31ece)) (q (ReplayFast.packedGroup 6 0x8d415984f086a73e144518f6321be0d4c61e42898abe218a0e5c32f03964c3a0ecc1d9002a15943dd8017040e2c5452a8acd0a6a154c43187811ece453c585823b24ae2c4a0ecc0150f760ccc00b8159162a14d45388b1114aa0cbc0ec85190f1632f44c383130aa6031c32a86eb1e2e2184431821b043a2b7c7b18781051207a44d38661159a453c58541d9802e29c4197853716262dc400a8553130e218c3758f6715be4a9c566886310c20acc91283c3174105f625c84b10e85005e21c864b002e005419f80db202604c4096812302b20cec0ec817d0a6615ec431886d0f021e5c95c84ed0a2a189c17e864e8c4f29240aa8a9c8a2b294465b8a9e82fb005400b833f01b60cec0ac9013024604b4098864b03b2491c0f080b9067e036c8098131067641ac7c192810ce6056427d82c902f9076628a81d90c4e14cc2bd88630f0206ac2d78a61196e2aba325c017002a0cfc06d9013026204b40ac833b135a048c28a81d90c4e192c17e86a30a6615ec39a886310da08ec3c0879713de293c5308993229a00ec32a82a3149a087418b82eb0f6d1a8e17e85330af6218c43687810f2e193e4f786a28c9714545248a9d155e04e417f831d13261d4c29a933b0af61954431886d043a1e5c0ed859b04ea1e1a313c1e11f9201a483582170caa3e0c0c88bfd15b2092457541d98a2a2bec56d8a510a66264c2bd865510c63f243c089ef153d04d6113813482fb024478685a102fa03d40ec444588c2211a202c60b09be223a0bfc17f03b10866313821907fd0cc6312822718c1005e00b916c81fb089c5324017802e03f45328cb7148903f619880150cea005c00a8331178a1eec5228a77088a03f453c4331802e29f400a86e50d6a0cc400b8a65002e29dc29a840514890cc653b844514fa14d428a8a45066248542b28a7314d2192c2a9433194ee29f453c833110c23d749198a6b0742031c32e864e8dcb005c53e85350a2a10e435a863d14ca154c50d8a448d6b005c21c8a7d0a6a29ec28a855310c617ae8a28a448a9f089c528443195ea2ca4572815514b5005e00b86b522da2f1400a840b0682151429b85150862154c2a7886310ca44dc0b483c90f021e443bc84ed054606ac37385eb057e291c2028a7e8bd716ac2028a570e5629322d5ca49153a2a6c32f8aa48a9f14542a988631ece1e22218c0150cea14dc00a840b0622078421886e51fde0afc921867310721f5c07280ef01e617ac73485a10b56225c2a783ef15111b9628a85370aa6218c3c086e515d2297c56b83270e6e1ba43c544318a2a102c2a988630f0221847de801510461a4432a86e514be2b5c1fb84310e6e1ba606380a70fd11b968a28a5b0dca293235ac0150f76005a351c4ed14a203ac52740d7955a2aac06b8a9c8c0b12b431486a289db2aac4f78a5c875b029c7c18a9683572aa44f78a5a802f005c8b641299656483c57a4017802e14dc0948b2d1412218c3c084ed002a14dc0948b2d1412218c7b388611f7a111428a8a6124ae2ccc0d58aeb064e1e2c06390691f2a17ac83485d70e8d06ae0f083110742031c02483f708621cbc32a86b5075904a620586e910c20054199919f03c20bac4318f670f021ee43e692150c0a031460a81ab02511f36199919f03c23d744eb87cd13de29743758a4f0fb3460452347cda4fe2aa23dcc333233e078429b87898e6a1e22374c5370a2a102c2a940b18cee2a2200bd16d002a0ccc05880170c7a08ec91180c5152e0ccc2b28129087214dc28a855310c611963c081ab93de291a094ca4915362a9454e830521c2453a00bc5370fba005429b87cd0fb60ccc5568a49061a170c0978017153902c629b87d90c7a02c42bd8a6114362aba058c63d0fde10e4197875306263c5c1998537027614542a98cbd130e1e2c43088630caa16fc0638f63233e1e0441d821b21be07a44f7806103560fdc33180c914ba22fc52b88470dd61ba42328367025221a43dc80b10e311fbe19783131e2e0ccc29b85151556292421c857b130e218443186eb1ec6467c3c08a9d05d607a415986611536453c55247d98a6e1f643eec57b1666218c8a28a608fb314dc3ec87db88721cd628a85530e6a218c9888a5e8fb31f345568aab14922344199830d0b8604bc7b18a9d21be30f4912835305662a6a3e6c3330a6e07848cf88610af519be33790b485272fdc1b98bb4829b067c95b82990246053414947999eba3d8c86f84fd02463622330c3330d4606ac337870d0542086c091814c835721ac35181ab03460b2a256c66f09590cc628a8661066214d42228ba88e9303b434b47218e421e6210cc1e904311c1e0cf913b13051bde15e819f0132460a35ac1ab0e8d19d61a08545255a1de438086750e8d19865048a768c9f21847de87488c1f44bc5c04605857635f22e1c30d05bd16b68cf91428b332b9c1188ad48a9b133c2a645118a8a0cdc3bc87070e0201ca276c4ed155d07d6185875113de02cc3de87c31c3a20243f781f489db27bc530404f89be013a135c30d219a04146aa826a89d31ef48a744d18d9638bc160885700e6183437d874488bf0cb43a9926287e714642888b7102d62dca103cb7104762dba08ec30b0d49013e37f811c802b005455c83f3040e0054027845f0a22145c268815909d2144427684410cc207e45d1816b25e1134662d816b18b9) (q (ReplayFast.packedGroup 6 0x67c2b6852701aa08647f841298252052c10a857f157d085611382251531052e0d984ad064214841809299044e228c5558f630b1229fc54d819f056a456c29d8db682530c840d98521029608545948a5b0b122b4c11a8477102a3d9c0944477862a0c041a582a3152232040bc85da842b0c842908301253222b445782250f2a1e5c5258ac11502050c1a58589020a0a8c34a8ab082970c841809299114622bc7b1879706960a8c02e80c70296048c10a40d783da0abc06b833108ee2afc3998521025112b6554862514b511de52d92b90862451440a40d78a420c0494c88ad115e1e543cb8225009e035c1d6c15b14cd035e0ad8a6b229a089c83a8a6514c60c540bc8fed1a822912027c8af0f2e089445687950602089c2ab82a3009e2acc54c8a810076292c4038ab10286029c0bc81051021013e4578797009e4ae406b404f860222bc3cb8557115a1e540f083ad0e220aa427d8a4f009e2a121d6c1e1060222bc3cb8557115a1e541d68145014e4ae427d8f8315250eb695c8a5c855f2bcc57a8a5107ba2bbc290830d24ae22b43ca8143115620f445181390ea2041429d83f70876499c423836308c211dc578852709aa12720f6c1ed055e2c9c57d8b1514c22cb459992570c4a228c5578f63044a2b140ad8a7d06422a5c2b680c719d50abe0f682af075a2be45928227155a12b425bc15b14f512b61128ac308b7476454a43ad875a2bcc5778a5124ae18944518a9f07920f760ad8a6c87933d7436692a115690eb61d68b0d044e2a8c1e483d582b629c21e4c22507ba2ae21d6c30125320e4e4518f5d21e90abe0f68b0f16420abc198c15b14ed0abe5958a5b0c4a2aa4157835d157d0abe8ec8a908483048c1f241ed83da09040ad8b0c848307b4120815b1649090612081ed055e056c52c42af855e056c57142af8662495c4578797055e35d40538625044a056c5538a8f1f4e2af2157c2af0663056c57942af80764152120c1ed02b62c820f6c24103da29dc5368a7d148a29ec19186251aea03e45328225014e41d45338fa714c507b60f682af15d6293c56d8ae924ae18946ba89db153a029c5598fa715090abe1578b2b16662be452f8355044a029c0598ac3155a07847c18a94855f0abc57d8a61165a0cc42158aaf1aea2b140f083ac855f0abc1b48a5105eb4dfc93f42af8a422bd41808d63025107b6157832f03da2b945278adb15d22b1c45e927e83db14f417a81ed06d22bca17acaf914be2b5c17a82ff054a36520f6c1ed06d22b2438f91c086d31484180873883db2bd452d8ad30fd60a940f642f58cba2caa165cb2518862bca157cafb14c22ccc27782758c0e03e2120cb1315de2c5452a8adf081629c20c0c603058606046f341df8a2e483a0e3c23502220c5409540098df2339c3fa85d7046a04f419e8759001106f60f3802883370f241898629256a1bbc338883109e60b2c02985fb0e9219ba0c2c60d057a1a5c1a7863500f61d1435e8087116d060e31c80c282ef35c404641138222044a0b4c3150eb21b2c3218631038d04ae7b387811b8504460bc811082271d6418a8cd303c60cf411a813d1ae2044c13786c70db205dc046866d19cd044e08a81130256034c3ce41118eb20c5466981e3067a08d409e8d71030a060c046812b19ce1dec3ce404f87260512005c2bd033e0abc00589830d2645f2011c6e70299005e7b185c2802b005c22d801714aa005c00a802325722c440888b0f009e2bbc89b8adf037a3d62088c0150f76008e00b8b150046116c00b8b0f009e16bc5774023802e116c00b8b15033600540888023086a10f457e860b09be12b41a7863500e61a6435e87428047005400b8b1502d2036c088819b0476077c56f804f15de264c99d86550dce09042de821b1516008c0f481a30c1a0da2088c0171622013c5778a5505fe077c0888ade83bf005460781688337005c0278aef16e20bd400b8a55002e0f54585801503362b7c0278aef16260c0419185350ea604e40ef818d085e102c03293370ee229c413a865521f216f21eac01714aa005c0278aef16e22c4c1038b1109b211a400a819b15be0c8c29a842f1eba4cdc3b886e70caa102c5388547244e127c091819107aa092437e8acc88170c041f9cd6324ad0bd62d78b0e8337005c0278aef16e22c4c1038b110dfe066c5858a55002e00548df8acd082e2a2a0cdc017002a013c5778b711626081c58883010a6a11a426c92e914e2066c2a9843d15fa1bdc54540b5816a0bd428243dda3b22a2a103c301064614d41ee84f90a1620547ae8f670ca64cda0ecc32306422e8a0e5c65d1b01044608880ea833721842c6886c826b04d41a54169a2da013e00b804f178a066c58a404f809e102c00b81cb1546066c52a815914e214dc58a854516220dcc589913702d20f2456f8b0b0cbe2b3415f8a8a8397005c0cd83f314aa00540ac8a710a6e2c54027840b0aa6218c8a286751625066e00b8a5502b2013c28c801714e22d74587404f802e12dc00b801503b2066c5888207087a2bf42b28acd0666295418287bb162a013c56f812f0f7a228c0a1914f24ae0414585820d1625066e00b8a550a32005c00a87bb162a076421a843d03962bf42658b0b03361814589419b865e14d400b890109e22b7c89f926d0dd6321484180cd024a066a278c90104e60d4c2868acc8787) (ReplayFast.packedGroup 6 0x186c72d8f0f1e220efc544405f8876089c54d8a4900be0aac555405f8a4614ec1fb832103fe04dc1a580af0156204c40a8f631f7a1e040a8842d0286031c08389830796075454e401180be004454840fba1be30f44eb80fb01961bac00641bf82b629e208dc15b14f9017e08d804f0a56004457a805f0466190c93586c915a606fc3548b190c6217fc52d848315ca05c603d82bd025313743a5405f961e2afc1988b2900be0d74596405f94b6148c57a83190a561da4354805f15ca0aa40b78a77045a0b9452d848905fe1e043fc932d014e3e0c0fe8ad302e2474a008c11b002204a457741a386ba2ad20d0c6eb0e81046e08d8a9102360044545411b809e0c6429586310ed216a4354815b0be6046c57a8b2d14b629dc29e81a1046646bc5698b19229e120c3de8ae51ec601ec19c82bd0299068659491d915ca4784218411b82b6013c18c85f300222bbc58a8a5514e214e417f91d90cba365456f82a9054a2c441198acc80d307840d08213047e01a200ccaf7044a2b02008c04f08ee00642958319235e1da42d4815b0236068c1c187ed19ee0e2422c801104c9068e08d852b037e0c648d7823303ca068c2728031013207b20d1c319235e068a100ca5115e2043c56441a38346110c790836503f72aec1128af083cb19f407680f508b215840f685ff034606e42ec85dd0e960804151828a83472bb41128ab6823714ac4ef81bf063246bc11986310ed216a40f08f6503ca046c2d484e50bfa00c41e887f101d2177410d411b83c206fc18c91af0ed21aa40d180e901de0e840fe811b0f0a13e41b281fb15e22b3c1528ae083470c648d781bf0ed21aa40d182030e76107c544420395120f9c2e7841e834717fc0d1841f03ae0af408d41e5863214ac3b486a90ac2116407a80ed0742046c0dc81758baa42b410d411b95ba2bb457f8a5309062b2a00cc04f08ee0062018c3f50b9e0fb200cc3190a561da43ab815b0062046c176801903ca05d415182f482eb0c64295876902ea0c949664175863214ac31887690b52014c0ba8f650fda33dc0f19135184a03da0f2c0490b52156c22c89e10706079424540198062046c176815b04060a8c00c82f5864a0a2c1128a6d14a22b2457d83c909d22bc2145cab514962b145588abb0a460d3200cc11b05da0b3c29585610ab6116407a80ed0cfa00640d38201156a2b045628ab70bd211e200cc319009218c43b487570e8e1a840f283ff051600641008fdd03722ada101c15b05ea07ec10c822514da29445648afb079204ec1978523060a1d4c29e8ca10f7a22d445d81430fa20914101815084332ad410c8ac085eb056c2b0845901ea07b440081b916122adc1ae8a6e85db0c6429586310ed201ac17682b503d90bb60f68179034e49dc0e880ef0b9a44d47c141ed871a2a0208dc3190a5601243b485a90eae078419c8f790742121c07683250dc100c60ad83190a561da401882f50236076c0f6426581ee003c07041ed956a299c5258ac1158a2acc17f81550a86204a08dcab509de07b2018c31903fe078413284fb059200c44f0845908763c32018c2c909f60c643188f0303f6158422c80f5006216d40ba811b09e107ee78181eb05da039407781fb0a1500c616484fb0ac2116407a80f31e1e396c73f839b00622b2c5848aed160a2b7437581d484cb078418c852b0c621da42d4886b00d63d9424b81e103d6099427c850501ca03bc0fd850b25f2068c93b450b9e1a3a5c72d8ee70886016463545059f064be417644f99e421a243458f270b963c92176cf031cfe100c786426583c2158422c80f501da03cc0fe8f8304ca13c45e181b905da3692278cf031e1e396c3ef8ec2892f078416682611f06068c07280ef092e086a23bc04f063214ac3b486a902de17cc02f8477046646bc17a84ad956a292c5598ab109062aea23bc52b02de0c643b4822d06360b942f9805f05ea07b21c6c225150d0bd6112842b14d907b63548ab514962b0455982ff02aa0aa440a81370ff2029c0fe817123a62ac47c18a80809f07b45868b25009e2a9c157c62514b1013e0f6804f02b229d45928b2114b20abc17a8b26855f07b45928a5916422c346ba80a7009e056453a82af009e0c440f087d70c9219cc94e42af88562af20f6c15d009d035e0ad927f14c9013e0f6804f15f22c941578b2b059612dc5898b2b01ae0c8429d8a950ada1ab406385ba855f12dc5958af9055e0b2e1138aac855f2cac58980d715f2297c17f8ae9063a24a458983f7087614ec95c8b2f0552055409b83911026206405780ab024a049c7b18fbd110e1c640a8882d018e4a0432a842d0d1a178c2f4838c81af10ac561404f855e013c5908b0d0596228c4578fbd0f2e089455e80d708ee29d406d8a590c4a2a9c2b68a8e88ef089455e82270a762a9c3568a8e81af089455e8ae30076089c5478ad1154e05e418a81e103fa0f3c52c404f855e07b43ac80d7161e013c0d98b1107aa052c52a85250b122b342828128842b03ec0cc404f809e0f520a5c2271545013e1808a550a4a013c3b34129844a2ae206bc1ed055e035c094814b042908661558ab0842b056c53286251489052e0d9814b042a2ca455f8a7714b60c7c10c8ad307af1acc15583d684330c7c11a81c7102a11da10ac2250759052e19e85410eb2056c52280491ef229a48df8a6314e6))))) (q (q (q (ReplayFast.packedGroup 6 0x884578404f94a229241108a4a8017273c381870900e50016008800b009e001431e8b2502b2296453a87bb22aa2c9a002c00b02b22af453a832b161a044459285210016004402783111222044c568814715c6032c59182c117be305452c8b2705c60c3429e83f7202a199c067840d0f961f3c0fc87811ece1e4c21b8145028609ac21980af0156049c00240cb94ea2b440a38ae312220704593926d0dd622d445d8c850f023d9c3e880cb21be049452c816fa47a06620a3cb4514b214345934113957a29d42908147178a2c9c0898a750a7a1aa435c8b1709b20fdc333840d03f21b9c21b87430c162c020a3cb230d661484089d0150f963d9c8fc4111802218f4027c00b161a00445538111009e2b440d58565164624444358159134e2c5c53a8a59167e2b8c28d80b313de0c9c3dd87bd0f861f1c5938f631eba20f43a9853d0dd6437c61e877307ee24fc09281270192198c332842708c60d9c203404f961a013c0d58aa6809f002c0ac8111001600441898f17154e29d402791b90dde2b8c5938c4d04621d4c90a8b17054609dc52c404f94ea04440058011154e2c34591813b0606090c1998a5913de1ef43ca8f631eba013c571819b189a08c459387530a7a30f437582d7018e3f643b94111822229d40ac800a82232a9c55e81dd00162c3409d832b0222044c568830f0582269c7478a5915c62c9c4f783090ea614f43de8f631eba202486f8c3d04fa082c3b9411382760cac0ee814702262c920a3c32b03ba48540278b1715c62f145938753028e2962088caa7161a04440d5411383ea2962088cb23157a002c008811115a2269c5718511164e1bac2064111957a0cac09d804f15c60a9c1188511164e1bac29e845f116a1f2c3ff8773187a083c141404f86261abc547400b961a0044579804f0222002c57181130c7a143c0f08b25164e0da453a813d067e14e40b78ad10c720c54683807f003d05be1b48a7506020a940b7411380162b8c088804f15e62c340088aa70226071c56881ab10d6296458b80b313de1f0c41e83f7074e101458041c7838e2c944388f730075071e11882a5135a2c9c3a9831d038e2962089caa700162b8c0278af3161a004453a8113164e08bc59281d515a2418c4358a590c6a18a427a84f3162e02cc4f787bd0f863d8c41e83f721be0e9c0918b010d32137c25f422f85fa4d520eac00b15e62a9c0898b27009e004452c8ae304620a943a9831d038f09dc11d8b168227044402787550021002e088804f0022044c0058a8e82df365432a801e822700440278111092a2c9c53a811323b22a3a089caa714ea04440278b0d002212545938a5913de1ef47b190df187a048c063870f151d04460278af3161a004455e8111164a05bc1108aa70306044a0b7caf30a422af453a81c704422a9c0b78ad103aa21f459341d5951e18340bc82c30afa40b20b7ca7502de2b8c11882a514ea04ec1808751063e296480a8f9f162e0a040918344838f29d455e913702df0d74593411180222bcc31e8221154d013e0088b0d009e04440f081c7164a057c06d816f13062a3a0e3c63d022106ae1578b2482232bcc553804f02be26b406d8b2706460cec86889ed14b1013e5798abd063e057c0278aa703562c940b7811102272964593937f1b3104465918af3060229641eb8ad1038e0c5411a81130222205458b834b1c0a0a8c70a41ab809e18f4553416f96462bcc1808ae301d620548a28a588207148c18f82ab22fe04dc1788813015e02ac07dcf631eba03ea027caf304422af2008c10302b200440278103161a29d452c8b2108562af419981d5154e19d45938f611bbe031c8769068820700445798b0d1642013c11f83190206057c52c852307ee10ec0b78b27064606aa0b7d20120361d3c37a90d2820708fc0088af3161a2c8452c82ff07ee10ec0818b27064614e432e8225151e3eb46ca8abd018e15b46a241038022013c11f826514b204f45798b230632480480d816f0ba614bc58b810315a20aac941822f070a434a081d01b240204f432181030c990996008815e847f0044119caf3045b2c841138aa6835743d432e8225116a3eb455e8781018e007c19f932d1f2a029c1a4405f811a1df2008c15d009e004402f8af5155208cc0d5822125722afa0d5caa9165208b458785f306820b7418b91ff15a606ac37382ab0f7a3d8c3fe8331064214ec0a88a91018e260c10b8ae5032208c495d423380be2aa457a8b0f165a08fc52d81ab0f7a08b47b183230ea6056c53b90df187a048c0638a9104661c3c572423384662b4c152823104ee0a5c58c423f80be2bd4596832315522c3c5948a5b044227b455f82ab05522a445698ae502b613ac53b422d84422afa109d17f02972b4c2758a9080bf017c0a58ab503db088c54f414b83da052a101c15b148907b602f8227153210ac0ad8a6480bf017c5778a9f14a2075629189ef01661f0c41e840880bf017c0a540d7854a293a02fc05f044e292453f80d725722aba06bc2331536056c53280d700ca00ec1518a9d244a36143de82db229e46bc552405f80be07540a541e58a464cb20eac15b01fa089c5558a49155e29fc06b862722fe13ac54d40d7902620547ae878113de035a02fc14b068247fc37392af0caa17cc18b82dd05f2017c0ad80fc80bf10ec02f82cf07f23c3422c80f50ac2) (ReplayFast.packedGroup 6 0x18f425b411f832a195408f8521026f2854907411f8c5a18e40ca860d0c7a297c0328ae9028e2b5c26e811f02330c943a1811916390196306817080a7008422e862d0c720654306863d00a601940b88147026e046c3168639002e030c045808314d629a483a91ff04620b8c7cf915d14e504de53080c31489019659980c314f5014e010845d0c5a18e40ca860d00a601940b88147026e2b145598ab1002e022c11882a5010647fc7cf82e322ba2aea09bc301026e181c03941478c1a0b0c16a8de3198d04de31686390eb2150400b808b211e020c046c2e30a421d4409d83f70a7640543e58f6710161d9423086a90d4d019622e862d0c7218345258a610a82005c045808323fe1f4c21b82e305b20b94529915d09ca02647b283f480a718f40298b32804318f4032808d0042040e0ad8a6280432a54010835d158100860558a810a7a115c180852113b607543b280210d5204142ac82a307f2128454240ab86ba292a046c0ab037e18f405584b704060eb418f863901f22a5c1548a63150a480480d8669011902ae549863d152a291c290858906022a0c0559145102a03ac54240ab8c720c540248235152e273c19e817680e70c8407c406580e601940df863d00ca12dc10183cf0c7a019425b832304060f5c05580fb815e0a8c07c40af82f23e0c3f3848d098502ae0ad8a6880cb18f40328521060202ac0578ac08157148405580fb014e07943de87810f8e3d7440a88af079a275a07dc53d08ae14842c480cb15662ac415a8235062a05e42ed87e68197148443e40af93b61d9a055c53d08ae16241808a4b149a293c4ed82b5046a357c3b2406595862cbc4948a5f02062b5c18a817900ca0a8c1548ae9046a099c08281d5004101962918323026e02bc055806505e203ec40940738196046c06581bf019601cc0a380a702b635d45224147819601cc0a3831f0759051e10183d70a4218e4316920f01f222b41518795004204144108a69047a13ea065c073019614846ba830107b2292a065c07301962b0452e81138be24052065c0a70602148422e86830b12032c1ec81eb14962adc558822b015e10dc0bc87f302e63bb2065c32108ba026407b80c7241e228c7b18cea80e718f459984b700a718f452f8ac300a605242a0863d158640543e5878100e62c1c059c4370f5a1f4a039c63d14be117404c81a901ee2c748a78ad71f0614040f18c2480a7029c0a381e480170014008800b094611740ad807315462c54538805301662c4c29f84dd0ac613d406540b380e62a8c089805389462c540ad8a710a7a2bbc0ec8b1100a62c4c22b8adf0a7e02cc585846909aa032e5aa842f14a902ce44a92db06b6228a029caef09462c5458882fd02b629c422e852b14aa14fc19285631616136c02987bd1026453c0758acd15be13ac545405396223d8c7ae90df187a13f494f89d70246031c32a86eb0d2e2b7c31a85d100a61862039c073153e02cc57c862514a102ce29580df0a56056c53684a315f6117457b8a5113de1ef43e08f63109a30f406381f9159214fc192856315e2131c26d810f0d6e0ea4576407382b6128c0398aaf14ca292429182ff01662ab40658aab0a7e137406f84f516aa0b7a065c53d0b12115c54d8a9d09d629fa059c0730a56117429f83250ac62a9426d8aa106ca4c2421b8f2080e7056c0e38073016614849078625114629147b18f5d148e08bc27e819f149d02ce0ad80b280e714ac06f852b038e0c8c3a9815b08ba01cc53c8a5d09da1ef47b190df187a048c06381f903360a8c06583f88337117429581f915aa048c54980530b3209dc1928b1a80a719bc19c819f2582260c33582eb05ba014c15040738646056c1058a4513de27b43de82a305520aac5318a6b03360ce40cf84170e0a1c34039420b8a56117429e820b062e07e43b480c70daa1b1461e807f00e61f2c34b85fb08c9082e19182fd02b6117410589ef13da1ef4155819a841729348bf82ab102e36543c8853f064a19542b18a570d2e131c35b884e81670c8c52f8a7b13de02cc4f683550f7a0a8c9128ae8838f128c53081c70c4a2cca0e3c4a314c227bc3de8f6302b629f4190845d0a5614ec0a880c703f22b640e380df166107e618b87690daa1b1403f80730d2e174410d41c793de128c29587c1109a117429f83250ac62c7c26384db021e1adc2fc8484835745fc53c419b854613ec9128a68819745f427d40178cda1b72005c0050016056c0658017153218945254017802e2a7c0cd8a6c802f08845328a49002e4052005c00502b60014008800b0226013a0a2c22114fd044e29580de80170014008800b01972bbc55182211571002e0058145009e14ac0658113062e1da4362807303562ad454c8ac510ea292c19087bd01660d544f68153252a0a8c20c41ab838e06aa0fac2211491071e110835d155d051600580cb0486051410c81c7153e294457d89ef03ab0a1c3de41c7855607061108aaa828b051455a8a990cfe292a0a2c14503572a7c0cdc19b14a10516110886f11a22aac0818a488017002c0a28aad158629ec52f819b93de051e14687bc828b18a4295845d0226224c33686df0a11044e5648a9b04422ac2005c00b009f2be455682211585002e22e800b009d032e5368a650442299a027c04f0196044657b8aab04422b02065c1530486197c19285ab1576)) (q (ReplayFast.packedGroup 6 0xb0c0e889432035070600c81c102b229420e4c5350d49070628c8019038207244ce8014839314cc0ac8afb1b3222ec41f886b252e15420e0c0190a32056457c8afb061a49ec6cc41a38a6610f42a6414582b22bea00cc14500322ac20a2c019028a0064526801902ee2b34110889f1536218c31e8f6724ae2b5a0bbc2210c7e2a6a0b2c37f06fa0d5a0a2c22515a5046e33d85d50975006600c8145002a292c0b2811b02ca214c5618177099622547b381a282ef059422a8ac315760d0c3ac8547027a14b403e9061098e135c38d83fb07fa068c3c08f671eaa04142b886a91f7e0dfc1be817682cb07240e9886b0382132c0b241d3958a14641038ac283932b1428c82070c762b0a0a2c1450029070628c8c2d0b5e30ba0a2c019028a292a0d1c51910c616da0b2c1c710c23d7442c4145803205149238ac0828b00640a285e71581051600c8519027230640a281c70a66068c2a9810503822b040b28ac515862aec3a9842f08ea06344238421096905164318f670289071e28c85b68383267456041a39eaa1f1c4578145958226740ef8ac28033051400c419588822dd20bbc395034505160bb8853028905de0a28015203619b4900870100d9051600a814502ee191c43d4177802a18ec0a2c1450d5605144258519040e06520a2c14502d318fc00a414583ea14641108aaf040e2ab200cc177028a0d1c06581c102d2006459441c1828a032c18b901b0d3e07220a2c015028a480480d85d30e021d820a2c14510f5066e2278502828b05140c1863f16e22c445978a5d0a6610e42d941458382376c061920103020512099c3430676208c2e2870b02661d8c15a902280fb15243ac813d20c20ff41fd84690f460e54311807d05e60454025417782ee066c3238014833721bc0e0899d044217bc5514177802a066c0bb863f1095068e0ab8075098a11c4069419b82ee066c0d185ef14a9068e112863f14b5066e0bb819b063e199c0d141a98a5a095a0d1d37f0969066e0cd85ef1625066e31f8195844a2caa0bbc1f502ee21ea0b3c167165905de0bb8221154617bc55741778a320c7c22a82210a662ab45578d990cce063492d8cbd154a131c21e8503154105ce379915e82d30d0c0b44167844e2aba0b2c6d120f9051e263872c826f198c332871c82330324030858a8127025c049802880e7001432380730c760012039cb2100e605641194073954e29d4119813702320ccc3f2823302320ccc09b814702ce00145718b2314b20c2409787bd106e221444c865d00e61b5c8548165160101ce59186eb190a03244eb88bb0fa2437c0638309162e147c9ad8143014e02b45478b17024a2c8c375891100e605c458090d7087e17a4266847f078105c604c844f01ed04de0a38233026e0464593833315a22b8c181880f164603145474167826e2c9a0b2c43f0021051e119813702322c9c8c08a8e826f0014116858515e504a636b90a8823f07a47cd411b862e1a7a085c62f0c82042c1ca86c50cf10426369875c801b0424006411984462af2081c3390e0d03ee175823907c5032e24981d281671b8c3cc40838cb619642b9407b85564ac2039c1270e423222034c16502ce2022029c32f114d008632e8804802f0c341858a48802317a4346400b801615fc57a400b844a07b2002c00b02ba0012005c0050022002c00b802115de18f457c852109462bec0ad8a6d14a2014c543845d0c72294431e8af90c1a06541a7807f00d22b240328adb00e60a8c26e906680e708c47cf832515e1019619c819f057a01ec8ee405395ee014c56d937f24d9014e0f083390b5a2b2418a804908a100862518021162a18f4589815b14e2295429e852501062c44039845701962b7a010c02108ba056c032852100a60c8c0418a450a7203ec19188bd14c61cc43b8408388ba14f404180b30206291c8a288b50f964a1c86f827b1509044e7f08a84820714f418089b31b2a204c32a85f709ba1bc43cc40b38d9a228c907405380ca00842518a9702b6128c53e832114c2117431c8053032a01fc034827480cb008408f863d14be117431c860d032a0d3c032807f15d201a40598ad680d3078418a8f8300d20b52059c4dd0d320462010c4a30c7a056c01080b30646040c53c8a4507ae03ee53480fb14c5040e31e84a302b60084059853d00e6032c54984571509032e36688130aae01241fc831508a101ce29e832323b2032c07d84fb00e503ee1e780fa81672cc453e8a6106420f5c56c80b31b8e2a5a010cb3314f6116c01040cb94ba115c52740b39662298457591450d7500865998b2f14be06845744017800a0044005801714aa18f45898ab902260f5200bc0050022002c01083dd002e02360d18afa81170c34148401787ba18f457c8a51061a2ad404580170119022e55a8af70a8218f457c8a51061a148480a87cb1ece022c0598aec811715040d4923f15e1020e0ca8655026d014e306834f0c7205c2010c0050022002c029802102062a0431e80cb1529008602980210106046c31c80c314c5020e029802102522a5c00b86390c5a020c0a3808b0a1247fc34782e322ba38bc16391690959051e00b811f0602023631c862d0106022c04691fe825306cc54b411f8c7a2a52029c02108ba18340ca865500a60c8c08f81470a420c0490788a3115e3d743cb876d06961b9c1518128828f) (q (ReplayFast.packedGroup 6 0x32a068c17f00c6131c121802701a2036c01682c305820a8c19f9013026605f426f909b05d60b740ef81bd178e07420dec6770379077e022930682ff090c013802d00c603444ce833f027a097412c90af2179018e031817f005a18242ff8243004e036c19f8e2f01c60f8a0bfc0630486009c0abc17f0267036c19f9013026204b40ab835f026505fe04a817e83b3086c10b85cb01c5018e121802701a2090c01380db067e018c80980db067e04c4096835f0266055c83582eb05ba4392031c243004e0cfc06d802d133a090c031802683a3014413741bd94a62bb40a08b0883730cfc8098131025a12e40dc837907e106e60de906a833b0c2428c8142805b0564016416588d204f4296856b07f605920c9cbeb169221745d8411583aa1552079ceed1e4208a4742406b948e050c1848a7e805b00541218027005a115406d833f20260cec098812d06be04cc07b8157012a011402182cd098641aa016c06b0059034606d833f027a078418a801f0182341c1a4406384be42f2016c243004e036c19f8149027a07fc2a3801520260cec098812d06be04cc0ab817501a20484016888d059a03cc25c8897104e3aa47438f531dfe064c04f80630b8e42340ce40f381e6210405b402d8802036c19f814903fe03d422788411d5239ac02c825f005903461218027002a0d7c0ba81330a9612c4068888d022905d60f0831526910456079800309ce4184296811506fe0fec85e8fbe81e70de40498e4507dd034600a854b089e000c273840f20c102de7548f31084a3cfa016c0f301ea3a1c735809f005a03443d787a7016e07cc85c8eee80d70c5c121802701b60cfc00a90130a6204c4096886b06be1da4317806b0266055c0ba84c71082113c04b8379006105d619f80db002a404c096813106be04cc0ab854b029205d40e88ea903723cfa0e8c015025a04c41af854b09ce025c07b41bb88822cb20bac44f09ce3aa4743809f02e906e621384251e9e175479841759d5216d40ff80f5089e10540ba8e6b03723cc402c87b1269d06be797816b86c23a9a099c1e7227904a612d8a5c824311a47e3411b94ee07e453241179fb600d203ecb33163e298491e8b30804f014c099816b002a009c101863b00fa11a42968117098e079428b835d202a298404587ca822f0cac0f28517024101f600a811702360b0403e835d0efd045e0ef81d8804f014c013811706ba0ab45964117819e0054195853702a21f4445d811703ca00544ce811b025236649a1411b86ba1d6a08bc537065605443e888bb1ec621840e8930f0aaa14640ef8d9902522db42238b7c804f06bc06781170a2e0054195930f098e046c3198026823714dc19581510a2e1f1452d817b1631045e00a8545022e0cac0dd8633004e131c06781d0804f11a42a287a3072a046c01341d18a6e05447b18861261e155428c844116f506ee00a8545022e07420d7c1bb002a2f142a28117035e14b423480cf0a2e0cac29b8151261e1f2c263808b00e906ee00a8545022e06ec28c8b7b04462d620ddc0150a8a045c0dd87c5181506ee00a8545022e06ea0d7c32b16ee074410581af0241082e067832b0a6e05447b18223085e296a0e8cb770656033c3c581c188822caa0b5c13300a600240b5820b002a26745e282c1061e3054171863f00fa29f40e084c703a21ecc3688d330c1a1d320e0c1c10cce21e2105cbc5002a267453d8a7d14ee15bc2f588b482d704cc029800902d5006600a84c725ce00640d8416b82d6080c00a816b0c7629ec10592e703621e94522420b802a18ec0e087d50aa221847ae889c840700542a2900b0c6e210a069ca6514f629cc0698a7c82d729dc0b58a45038235a453d41f98c4229ea0b5ca7703f20054298816b0c8e110459b8583171907e61118a7683db0c3429b930f25fe15447da803482f70c340bd41e586ba2cca0f1c5170a32297a0efc5190a260d745bc41d9865604820e8ca6f099229ca0e0c5170a322d020c1c44d0031060628c8513167905e6220843d173d0486067930e806b018410a8142801b0c249ad80a9028600d40064053956204cc02980090242299c5ef8ac50a6e0b0418784d11586145c5258c1505c62754093c8b50f96218c328929e824300544ce8ac30a2e2afc5338bdf1115014e004813302f2299c5608537149614640938ac500a6005431d845515860c343528abb02424b3c97f899505a22aca0bcc009157e299c0938ac5149605be28c8b5c824f005452581270f7e1e0c3d281291585049e5258ac10266049c89b8ab2824f14640048a670a6e15444318f670f02236419392ff261e04940938545022e05bc5614133801245b2090c4c70a061efa06ec227153100661ba90a925921b1c0364009803200240ac8ab481a70c2c0e4400982b2002400c8ac881973c8c7a68eef19623cc2061c1d10496492203ec4df024100260e08019001101d6524822314b5002600480150c7e214a004c15914a22a7c184853300122bdc0998d3d00160054065807515f21a94578400982b201f40c18af500120e3203ec159153e088c57a80c31bb648040c08a86801300240bc407588aa15241a18759027a418403e83fd07f6135c38d8075017e04541bf84130c6e1b1c06e83951c3219b42ef407580ea1e7411b80d283ab218c7b3883483a72be45788a9f06e22bda0bccd3d02f2) (ReplayFast.packedGroup 6 0x154c431886d0f021e5c7aa80b326590356177886281a70cb41bd40d19ec63d7424040a98bd2020e28c85370aa2218c3c0819d26b602a4432879110ce221c19384990f1601843e4872501061a3205dc32b019e10f43c540b7a226166a059c3030ea60c8c0f7859a81634b2c0a1409d854a03e2044d14f0f02218c265816d03ed020645188ad1ec61e540a780359ec61d4409d815100d200d203ec23513a501ae8418c85022e275a02ac9d721be13f4373809c805b14dc3ea401980aa00641218027005a0052014c7590682356c18a802900920e12014c31503c2030405281750fae03ec014402d862a07841998fef018201240da40198032005200dc43d0aa5006600c854b005a090c013856502bd0066040806b098e006c121802708d2060c3d18019268619c42a28fff0c560e5200cc01b00d6131c040818310d600640f1807d099e2bb41038b068033006c12180270f76020403584c700322cc403ec86b165e145c0168a790a5a11a403e808b14b901f629b8126803300b400d806b0032133c121802706660c3c040886b0a5a131c234818326862c1c03e8add046a13ac17393190256294a03ec51711f211cc121802700fa294a040c055003601ac31d8b77005a4b9c29b8243004e1eec3ad808116362cbc52e817b002e063486f8c3d13ae4a7c09180c70dce195421392370922154c0ed8ae70a862182040c243004e0ccc1878b770a6e132c12d8909163a01f41e180b280fb0c34375812f210632143de803480d7006c12180270f76152c016815f010201f443580b100d621ac239824301122cbc490851703da2972058c1e3056608d41218027061e14dc2a8886110c6489459989d514c1022643581e310d611cc12185370aa2218c3c0806b25fe4c3c0308089259e0494599893103322982044c8e915d207b4527408180fa21ac0168a7b14ca145c18585330f1d01f600d8243004e1eec0408b77005a090c01380890a6e15444318f67016e01f40e98b770a6e15444308f6321be30f4030832f10c61e04980801d0ede0a8c91280b0816f2cc45998aaf023a2c7a059cae915c2047454e408981a629e203ec243004e006c3dd8081005a078c04485370aa2218c7b3807d0102078c0168243004e006c3dd80890a6e1544431878110c23d747b1833321be30f44eb929f024601843738491084e02c40c7812f14ba0c2455540b1949e2b84474800d1539022653c8a7b148a29cc53e830d0391020631d801a803306c4226801880d70cbc0ab401b805a152c0af8243004e159400d4055805a45b200dc01b0029010e53680fd14ed006e0168243004e152c0af83c500aa4bdc12180270a9600b400d815f078a01543488333068e21ac0ff806b01d203bc07a92191bea07a4040883906fa010c079406b803611a412180270a9600b40af83c500aa186c199806b248a1514339877910720df43d184af016101ae121802700aa006c2a5802d02be0f14348886b00d603b4040c61b16a602240c38f450d0e3e847a3406b8486009c02a801b0a9600b40af83c50c361a44199886b01661554040806b10c6225c7358f4d1ece3cc41d58192816721ac044cb53011101ae435802d0486009c2aa886110c61e047b38081112e3d740168243004e038c068861b10d62d4c0c9806b0cee04142478bc725e502062aa88611eba086c32a935701c64a7c14940558486009c2a5802d0036057c199830f02420d4200dc243004e00b42a5801b0d22057a00dc54b005a057c1218027078a209c12180270036042c1e2802d02f9006e00d8243004e0f14413401b8a96006c2738243004e0f1401680b28037090c0138333061e0d441e2802d089e01542ba8f930c820ddc6898081112e06dc6f5801b07de324412692f28103020410d40558486009c1e2805516ee0454044c441030d02065bb80c7022a02ec0bf930e80ab090c0138333061e0d441e28347014a00b43ab85310ed218bc362825904c60984024889305ee0e3c04492a501260154072835f035a020202ac0a50126113c07b80d900aa00a2044c44f024602dc0448211035e065406a92ff02ff0cbc193844118a10356220817e816f02dc07280ef19ee07641f740b783fe035407480b7151a0f7c2898187088203ca06ac0f7018e02ec78e85190a262d3205dc7d5030215444308f5d01c502960f380d507fa02ec05240fb81b203ea0cac5190a2606520c3cbf5053a2fca0bfcba917364b3c5d3417d96ee298c29b81d50aa102ce9ab8a8d034a21847ae80e301662a5a0abc32715d5048685482632189038e5c4860f170903468cf8a96808b0784022402d805a005204dd12110c5018e1ba844f07d5010e21e8a88805b090c013802d008613640908132808b43b410b4043802a00b4121802700c6010c30682c302ad010e03184550486009c06d863f005a0cfc071817d00860adc0688df505d60b740ef809b0036486413740438086026c00d90511f45010e022804304da130c31b86c107c505f60718243004e025c09940e380c61154121802701b603dc05f813281a31b3c360873d00fe1a5a065c4df25c1018e03192470059018e01685e700c600b40658243004e0b0c06d833f2026426c7fd81e9183a127a065c17f0486009c016806301a21d0c06d82c30e220cfc1218e2f202604cc0be86fb21360bac16e80e303be061c1c081b926be)))) (q (q (ReplayFast.packedGroup 6 0x61494a4075807a015c0b48abe80af00f455a801d158a16bc28c8a4a807b00f40ac802680a7297c8a78b1c809f013c594403d807a009c0048057002a014c03a817503e901d60138009003a14d431f80b680a7009c004803d00ae005429a80750a32014c2a980bb0f6a089431d857e817718fc32381c080eb297c31d812a80af0cb41218a510cce366400a8519197a496c45a80d3086a131c3c08aed26ca1cdc08285e50401014e09c82fb065a2184431886d0f021e5c9b2810b069500f601e801d028a009a01ec015003a009c004803d14c246fc58f852d063e0454598802700120c1c121801d08d20bbc26c881525d2181c1a5403d803a0054599802702b2048457d402780a6299c02b8053004e005401e807514f6145c52287a501a629ba03ac32d002a291428c8667197a110403a403d94e629a4522914f007a1ef203ac63b14ed015e03a80538176015c029811681c7034497740538a2e014c29b801511b2292c084852d01b238ec08280fb218a2b0455b84d901c5045e02b80bb002a2b0c525851916ba18ec55f41098a32014c29b8abb01b2453a02bc05701770d7408480270222145c00a801d15b246fc58f87a501762c22084c35d022e042408d41218c8e21ba08dc519003a1f14596411786ba044600e8a608213005400e863b1665007e00f8a68812300745998ad9254e2cc2041c10f149501d600e8a7c80af2b1400ec01900ea1eec00e805300ae01d400a801d02ed01d600c807480f707841a080db042e1e7414a920080eb0074569801d00ea015c56b83010a660f6a03ac01d15a6015c00a8647003a05b202bc075159200760be92470039007e8df8a72803b007c00e80150c762ca403a8af7044e191c555401f803a05f400f807b002a020c40d883f0122131c2a4813d0eb211a4830810907f60ff41ca816519ce13fc27b85d500ad024600a863b0aaa11040e38a5a81070aac17d80150c7600ec041861d0269020e30e8647153901ee00f801502fa007431d852f08e6152409e824300ea1d645288af5031e14cc220851920c213ec2a983fd10c621940b287810f224d9408292d91f7e20cc57686a9098e368200fc01d00ea005431d804f003e191c1138a4901122a92027ca5b01122c6200fcaf10112294200ec01d0a2e005400f804f14ba46fc58d87a5160a14cc21e85530e7e049453c831d0c3a2b9a027c01d003e013c00a81150636191408d401f802a01d40888a50803b013c0418ac3003a00541a0801f0ce61914048401d809e297c0f18083158614cc0f08341165e01d457c82ab05f629ec190807b024200740638fa3226e133c8358099160d020e597807515f20c7c8c8881510361e0441f801503c6297c0c99365020a43140d18b06809f01d40f1804f14a2297452f80830d660aac900870b0b26293a027c04f03fe078c03a856902fa48043738117237e0054088814d032a0274573414d8d664a9c15583d7115222b416987fb0f221e5441f82530e5211b47ac847a822f013c03a817d24021b9c2b48af9165e036c3ce833b02462ba414292e501d504468df8af715e211f43d28aec809f01d40278a511496297408b8a5e809f05f403a8569009e0664088875102724a9c45188af0f2e06740a68a9e833b05540a94199a37e01d40c7819507ae0c7c30e8aba832b187458d418f8c3a2bc2027c075009d05f603a916c829b2ad40c78ada810705f45284075802a01d404180c103c20c4419b87d7023718cc0484083802a16145e280830406006454d8ad70c422b4a041c0150406020c0e0844114b62ca48df847d16321e94581408382b2080c08d8537032a080c00a807502b2046c29b81e30aa6218c3c088611ec60cdc0c98aad165624a45978a5f033a04148628b07099e17a40418a9515d20ae4385814c832b145c1b9855305122aaa0c5d1d1033e062a03ac0750b0a005203ac15903c6065403a8203157e2f1402981a5158101d60cc8195004e01d40d6861f055a298a0d6c1e3035a0ab453441ad834a0ab453c41a5a54e11ac4564199832a009c1018ad314ee06645e28b2883331ccc953419583c6080c5958ac30f8a29ea03ac159178a01d20c9ca5f165e022458e40758406078c03a80190326014c54d822315a5064e08d853703262afc561858f1531064e3e2901516523e2c595418f83ba091a0c3c6410c5e0e520c1c25126c901d603a8a4a816f145c0c183470ebe02dc2a981bb06460a6c45e8d990979060e52d85af14c106060ac8af882ff089c596408d811a29b20beca4514be164452e41758cce0a6a0b6c2271535011600f833f01b60112095c6ab149502de4308f5d016e366457d8a6102562cca05bc86d0f2e218c2b48ab514962b1405b8ac282af110421e8c5282570c7c092410b848a042a093d2430ce60242092c30510c63364436412186420aac2b3407b8a6e0c8403d406b861a01aa08ec429019a032442387230d3a119a08bc31f022b46447b992a682170cb43a982048197182c0654013801e004a032c57900c902f642090d6809702f40ba40278486009a009c013009503ee89f835281c710f407140f58b92218a018c64106ea113c018861507e903ce1828513021e026e29b809b0aa1039629a83230039027618e809c81c70cbc3a98519027232f42a9878b10c2218c2148445011503663de878101a24d32059c5190272) (q (ReplayFast.packedGroup 6 0x2bfc21e85b2803f00740158013237e2c7c29a80110ea2146409c8397003e2bc41918207053622f499b812509a619942a9885108422244217809d0dda1a74423401f803a00ac00991bf163e14d400483050a3204e40ac801f01b2455439b9365154a02b40838069085d004e0158023002200540168455060a146409c84c7001200745998535004e11cc0189365020a043408390c500262c1c099843d14f602442a94031803a2ccc29a851900121e0406c881514f6303c0ac8ae900762be2013c009002a0074599853503262c7402984c901b22c1c53d8027026500b628c8b2b003a2ccc5ae85af030229ea015c011004600ac52f83070a2e00542638009003a298429a802d0eca2fe43548a57215214b42348a5320424dcc174843d00a2154c0998861148a3d8c7ae84fd06d6275a016c01d14c214d400488a3115a22bc41f87970aa603440168a4514a2303c05d402b94be00540888535060e145c0048a5d0056216c60788a3115a038c52240238012008c1998313002a14c40189215018a488c1a8876905461aa45238a8d24362a12018c0110046005431d803d007e0c140ac8043006201640d8816f009d01661ba90a9013218bc300403180120054011863b007a004401f83130666131c01892f6809f2c0c2678b28806319040528757218a42a401886c3012604fc07f810101e213041c780628087146400e9343165a431407a8f58807f146400e875b02b24b9c5ae804e807b004400a80090c8e29241818023022200ac3ec802c805704440948a4f14ba08c491982a7099e22d40418a52804700f401180150c8e00ac021863b00b21464044820d020a0bc4152803f15c9022628c832305f61d4c01f8aa915ca2c64118803b054a043c0f8818280b3034c0154043807a00ac17d802309f6166c40d883f0a6a365416480090a96057c06d8e97013614642d1402b802a008c01e85350022294428c8305005618ec02186c9041a42a408281570161010e28c820102861ef47ae8adb225e2bd2015c0150a624a5c2348473059213ec00a8401098e00240ff854b02be052406d8e97026600ac05f837f101a39fc7818e5b013e0ed402c913106d900fe28c85ae804700242a580e480230024011804301121d4c29a80a902721464182855110c2004405980b7065208c492d88090caa076c2de803e816714d428c855110c61e048a78f67002a032c42d911302822bc40d48af6802302a428c80890a6a1544431878126ca04148a78867110e218418281390ea6010c0118015001202cc31d80b7065208c492d88090caa076c2de8a73242a004205bc15914d502ce0548519011214d42a888630f024d94082914f10da1e5c01180b3259e00ec57b820d15e102ce00a864715b62a74113863b15c902a6021802d0046010c04480a90a6a02dc1948a5f0166294205bc53516ce2d9419180b381ae1dda054c02d0137034c52840898046010c08883050a3200745758a7d02b214cc57d86070c2d010e01180430136022404d832f0a6e002452781e314be154492d930f060e21843b78655018e150c52881db246d026e29b813b0a320c14079809b0aa20434083809180d22182044c043004600540048647149e292418180d314a202cc1998513101e295c90a8a5c808714dc0118015003a010c088851901e615444318b33163e3d9c29682ef0121010e00a801d0c8e044428c830501e6026c0828aeb12622abc58f820d218a18ec0dd8b31161202a45964023804614d404481390a320c142a8886110c61e049b2914f021a041c0348043016e056401fc03f14f502de004853502721464182886110c61e048a79365021a041c0348c0f14da170453d4043804614d404481390a320c142a8886110c61e048a79365021a041c03480150c8e02dc31d92230012303c02140b7802a008c29a808902721464182855110c2218c3c0914f26ca04340838069020a219c44380b70c760564008c01514e629e453b90c514de05e432e8010816f00240118535011204e428c83050aa221844318781229e4d94086810700d221b43cb8c0f035629b2034cf5d1ec61d4c1978c3d253e275c034811c8113022401680090112035401185350212008c06a80b682130aec912886103c61542072cc0f02bd022606a802303c6022206ac0090046303c52280d30fb22942069c0150c8e2924113863b14b500b60ac8a448047044401180d3002a14b428c8009003a2ccc3d28c0f161200b423e855101aa2cc2069c0e50221008e08880e50012005432383050a320ce400e8c0f14fa00b404d8551020a2184432820d218a3d8c3c88b31161210f431d8b2d0bd2034c39687270546008c54b40d3820a14c4354824f01a63efa072c009003a2c7c0798c0f14f9034e5b584151dd9032e57c8ae9054a050205bc53514be145c05b40bb81ae166a05bc55110c63d9c42d8a5c8113022452840b38012293c52892cf062629748c58a4681130c8c17d8009103e039492d86e70546291c32a850681071fe48628255215101d62d78ad280af089c550403d803a2bec00a863b0c8e059a013c097019500260138159007a005400e8ac50a6a009c0048ab500ae2afc5258075153202cc21e8ab701062aec31d87a51585020e01e80751532015c55f801508aa292c28c801d158a2ad401380090486020c04491bf05e22b0456182a502a6) (ReplayFast.packedGroup 6 0xd7452591d9148d000602480530092293400280c1006a02ac8ec8000809302bc01a804906ba2ac48ec8a8280930cbc29e814901aa01249bf87708093001406080010ed6197431f80ca800308d418a804903c2012c19c800103f902be292830d02ba001431f802115e900ee01d8a4f237e0064570403b860e00ec0ae83f300ad00ee01d805382ba294201dc53f0a7a001422b803b00a6204c4e68f5d24fe296a01ac005018200d4057840b14ba293420e8a5b044a292c0f08f83148d02be0028a4f228a18fc45a927f15c900d629e83470e22115c5278ac7006a0a8c05792f880a7001406980c9165e138c31f805316561ef43c08f5d102a00ec57481b321ea2cca064c00509aa044431f811314ae296c28e8bf90d72228c2ce8a4f044a06cc52580c914c21b345224113a37e495c58c88a3115e1e5c01d822515c2032455d81b314e61b3458f411194ba46fc58d405780ae2bdc08883dc80af29440698af9237e2bc426a80d315f229448df8af111e2056c53680fb00ae2bea088ca5101a62be400284530a5246fc57884e30776006457d410f84420182035c39700d504361cb836e80470edc011410b887e008a084c3b10045041e1d7802282030eac01140ff874a008a07cc3a3004503d61cf802281e70e7401140f18732008a06fc3bd004503761dc802281b717a401140d98552432a03dc3af00f501962c380648127169404940c982b60112040c5250101003628f800c814b032495c8075014a0364076803081b3089406c40a5978a0144052808281b32f1402840c9800a151426e8068818b002c06e406d88de01b2054c33f01b6056c0228031202604c4096800508aa0d7c099888d0039015e02885270a8202a42b1402380ae008c57640ada5561f2a011c15d0045015e02b80f101be2adc002864704462a8202bc00501e2089407880ad01be2e3c5298c2300ae272c0648683068e00442ab80d90546303404e80c48023089c40988151ec60042078c0df156e2c0c1108aa101db18fc00240df81da089c01180df019103b60648341004603b435f8aa081b3008c01d879f01b103b60768815015a29bc52982ff0046128c4d980f100ae300a078c02300523dc458281b315ba00ec56540ed94a62c1c01184a3160602b453780ed06420392076c05700522b2a072d11301f1004629d83210022335206fc4a31605036658281b315b903260648b0881ab0ad413440c9800a02b45378a5302720bfc3a9832301aa43d445a85f50cba03647b08d81019a03242c58b070c8e2a8206cc22701ab2c0c06a80e5160e008c00285291606294c06f8019160a2bfc31f81a1006a22545508add05460364451922525290396011815b14dd038e2008004806b0c04191834b102614f41c888150f024b6c29283d7006903661a3882f1ee213ac1ae8ab681af00b4027810f00c5035631d800481a7191c00240d188aa0012014c029000902de0e6861a80ff057403f409f842e047c10d407f803a0ae40cf809f134e0ccc1a882e105b60b744e98983251e12e407480ed0ba6075c0e78b6b0b4e1c1425986ff00fe0fb43d0409f82ba027a058c52b00e5027e04f82b90039027e19c835102ba0b6c14c819f003901ee2019091228e01aa022c04502b202da022c09f010601ec341804480f7036c03d809f01a202c404140d180f600fc04f80d1009e036c3ce8123067e09240c8808303c2126a04fc22701a101ee068807b013d03460ac8050819f14fc26e861081972cb455f835d14ed03165f08bbd044a2f9a02fc33d00bd01a62948068817f002c55f40bb866200c205cd103113502de028822500e902ce039802a81631e741a181e1213602e47c140ad82b6008a054c453000901a6229856280b3016406780688123007402882a3004e0aac027802d0122057c0028073005602740418c0f014b088403a409f844e020a04ec0c1015d026e036800481270f840238386801300245c84073801201ca048c00921a1022e0048d168113002453a408380122a9a03ac009157901ae004844880d30024609406380122c5a030c009185501660048b9880ab00245d2405180122bca027c00915a1010e0048910807f0024571403d80122c9a018c009164100b60048a5880570024592402780122c8a011c0091601007e0048c08803b0024547401b801230c200cc32f0a7a0a3c45a87cb13ae053c3738240800b0024002401580121c5c0024013868247fa008c119029d002600c801d02b2004c29a801f00460c3428c801500222384534832f01b20024567808100d607b4296903304ae1c5456a4009802229a40098535003e1464004801b002a036400e863f15362384011830d066606340bd8481187a437c2a9806110c204bc006401d803a008c004916d01b6005400d845500222b241918133181e02fc446811319750076011800922da004400e8c3b181e30e430383588047004400a801b0c762b5a00dc02302b2006a011c01300222b4c534816f003d006e008801f0036146403a8ac8803f0044526401b803a2b62009c01d15b20046008802b0026007c00d8535002a131c0cd852d00121464234808b116a1f2c40a88630aa6015421e8a6f181e056456e803b15d9006e009801500560044263801f033600749a180150a5a146400e8b0905de218c299801a803f00ac00991bf0a32007458f8535003e))) (q (ReplayFast.packedGroup 6 0x43b580570042009406d8aab152606fc00480010ed6015c0698b2f000a0574322892115ee005411280111582155c01482a3031613ea012c009001600142298f44802b0024000876b00ae0014010800b08a6042c0558a5c800300240ae8015004e02a402980010a9e292400ac015004a014c01380a90cba0c34292880524ae0e4c53640258012057401380a9004a012c0698a7a804b0024002845300160084029802700560094341802d15f2072c7b08123018e00c419c8103033e027a018c0090cba042c3418adb019e2bdc06d86eb1e823e747a1402d81720b2c004853d0cba072c7b082271b2a048c06382a322fa2a7406c80cf155500ae029853d004e001406980c103c22be432e8f6105fe365406382a3152a01747c18ae9054a2b5a000c00901a629140008a5e8043002426d80138026002200ec3250011002e004800b0027001429f806880170024005800508a6004c00d92af00a619740858f468037136c004401380121a0c2e5801309b62122009c0a50055002e4a1800900161a0c009401582ba0022009c0270ed6150402b801a8017002426d8009000a009c2a0801502b6057422986830f56002c00e86450c6600b402f8021071a089404c8a5114da2be457b8013202a02b40fd402191b22b0455a8a6714962b0c5598301004100b6004845321de0f1c07b806b00f20382015c5cb1fad009e004805302ba056c01382250119009e004815b02ba299c55a8227153200040698ac2803b1a0c00280c10015005e2b0800880271384004c073005600b40048031002e009c045801d009e3e144518f63000a01140448043237e03ec031803d202a01d403f803f015e0df4009401d848600b4039802b061a005c0138005008a02240048031003a0afc04e808310ba228c4548d751ec61e44053805100ea01fc01f83270a76053c0a88081018e11cc3588171017a036c3e44051801201f2010c01101d5005e0168073005614941868057008a022400480210061004e1a0812680130074051808b00260144161800901661834068804501da15940168017043e0d3c29280590d521d94044873300e9016634c874480a302cc009860d00a20b14016830d0a4a01643a2874b0d521d9445687951c76136406b40598026034430686970ba6026c378801280130164004805100260af430680d100fe48ac0618697069e069c04387450df21a02004c0130c1a03442c0806502e600243f0405980b20114187815e80b3004c8dc805080270164045929d00b219c403a8045011240543e580130165016601e8091005a021404580b3061a451445a87cb00b24a7c61e83330caa031c10e81db24ae228c2a1803e80b314f445a87cb187a016491a802680b3011402c4085a26e022c0428045011201fc05040a3868e022a050c35d00e9024602280888117057c022c04500620564054805100ea001431f8221010501ae05180a11f8101862d08f9680ab02ec05a401f904a2114035401b803616841a08f97017e1dd200dc5a1076500660e29334801302cc05280c50122022c06480190012006c180801f17f6015200dc06125b6006a00fc019018a022c06480ed00120c040528091069620547b387650a3a043c00f40c9818a0142045c0c500a2031415880a50032018c045809125b6009a062c5450189015653986b100a9031680588430c6e001200cc073003102fe2e585770c2500d62e38034817702ec07880ff1cbd02ee73181091e3502e617f82fd149102d67908e6901ea3cba057c4690a5a14943598f85054e499445481050f22431424e80db028d006600c802d061a02a403a876b00ae05640488051063e039a00cc15b0055004e8a2802c801b02d405d8aa9003202bc1398a7700261dac29d80b915ea246401880050196114c0678a5b165202fc40988151ec63d743c090df187a4a1c09180cd0dce0f940068b18817f02e41098af48177034c00cc0af14ee004c3b580cb1656296c0188019163246fc0a540af94ee004c05c8af515ca02bc59480bb1656102c52d40bb8062001422980ce815f29dc00980b915ea068452d401381722bd4018800500a602bc3238aa904422afc0c380128173057401840af815e02ea05ac15b006102be5958af50642296c05783210ed6015c59483d715a600c414787cb102a155c0aa853b05462b940a7833d1fc502be57a876b00ae2ca41eb8ad316324b6c1548ae515221c2c06a8417017d002e00580c5156901f6111803080af0294029c05314fa056c01e4053800a01f455780530c7e2cb2029c08515f600f403e8aaf14c20014060864716660c841128a97158a078402b89831f062b6402983d7166101f60428afb02fe021403e80af158901f605c8b31016a2ccc530842f228a3d8c40a853b00f902e601e841d000901f60428afb0642155c0a7812300f902d600280b50c762cb205ac085044e2bea03ec08515f60a8c15582a915b22a5c03e8aea815f088457d40ab81b63d12042c15d0079015e0f0815d15f6298400280c1126200442ab8a971f06181a029c0050c8e2ccc06380b515b248ac029832114c214ec07287cb19a9014e02881b315f5012e07e8a6c80932074415403b810a415c033403580ce09fc2524001800a05241978001007600d40ae8057117a4a7c31f80490d9a1ef440988a3017238ea024c76b0cba032a01ac0010076) (q (ReplayFast.packedGroup 5 0xc40084017806200740214011803a49ca004c013002e004c00d80090bc200fc008801f1cd2041c72f85e1007e12bc73990ad1fba396485b80351ce1007e00d802301be3c842578f4b003e05847a4401f81be42b401a8efc802300242f0803f0026000c00d85b50baa17742ec829f003e008c06f8f211c163d1c77e8f4b0022058c7a4806700a6165434d87130fc6015c32b871c803f178401f85d90bba17540018e69193239bc72c8e73020e1a1472f80111ce216543898056802315d42c08025091e1b6c1c180b1082212aa004c0111cda39a40098025003e21240048e6304e23944213868f1cdd00260088e6d00260094002801f1092326473480030716002405d401f9cd2172c2e78e6f0846398a008c0130006006c0088e0b1e8a007c85f8ec7000a008479780271e9600b42e890ff1df900b6012800910bd009e0018e0b000a00942e6806100130024036401f8026006c7908055006642b42578efd1e96016c01d40118026007c013802500aa00442e7810904e23a74213868f1e4d009e009801b000203fc85f80211bde3b1401780250d1e3cd42138ea3176e43a477c8e830ba201dc86e833503863bac6448f0503e61e6c7f28c70803f00140848051002638cc01f80030012129c20d401b803600c476c401b800a006c76a800b003e00b476b80ff004e3952016c01f0016006c76a843500433ec4007801d2641007e005801b1daa10d476e80df01f2037472a8ed71db642942578025225200847708ee31dbe165438985bf0d361a142f6869710ee28c409b8c5e80370014005801f06c610d4084801b21de395200fc063005a007a031cedd00be39da016c68b1db9007e0778435005a3b7472a80050066100400f902a80bf1a2c03d4021804212bc894877480bb03c421184251d35009e0498015804e004a005c015001500462e788488017002c00840599e5e3ccc0838f1a80af16e42f6904900cd014672f80df1e4900b676c81071db9006e0168ed68023002400d8010809f10449844045808a013c07881071e65011679080451e8900fe02b803f00a203fc73640579e8a3cbc0808e6880a303e401f404f9e423c6c07c8f24809700c402a404581e63cba01ac7130069010e1ef804724e500fe79980df1cc500d634d80348057167c0f9802a807b01c488240378b962122018c0d1000100b676a80f11db100ae2018036805320ac40e8188801314fc004402789aa0022012c4dd001100862a08008802b112c00440118ac60022006c55d0011002e294800880030034004802100021dac0ae80570022002c06d822715ed002e00480050042002c229810b1e890046010810b0012) (ReplayFast.packedGroup 4 0x2800b00260004004804b000e000c0188009007d001e009800189620002001c015009a4c84007800700260034027800309520002004c01301d2004400483df07d2025c04c803101de005c7a28f211d4e3a1407180390b2e00c4086882510521ea43c6932f23ce07ac94d8eec802f10947558e7500be3a72008c00907a60f7c1f480311e5e3c6c799805f0021002600084b1002e0d8c018801901e2016400d8009007a3be2004c0010966006c01284b10032005c0788363006201648ce8eeb003a3ce400f80090d1e3cd200dc0010962005c1b18031003203c402c804100363a0a004c0f100024674775836300de463c80f800900523b1200fc0f106c600c402c8001109202dc30d80370b6a174400480951e6a3be480f820904f2065c0248ec4802f005c00084b10b6200660188019002e3c8200cc031000212c4797802501e63d148ce8eed01de3a1400f8f2f01e63d140f9808f1dfa168400c401f81d23a9a00dc0a706c6004c1f4800101e2467477580e9003500460778e8280133c140788f02800300240088031225200048778696803700c478d8f2f1d4600ac741401180620044004801b1e5e016400080e91d461a3c2138f34803700c40088009008a03a4000868f00ba05aa008c009008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38283 : (runProg 6 (evenMask 217) (s38283,get4 s38283 0) p38283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h39 h64 h72 h76 h78 h80 h88 h103 h107 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s38283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1149 24),Z4516,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1924,Z5466,Z1924,Z1924⟩,⟨Z2664,Z6618,Z2664,Z2664⟩⟩,⟨⟨Z139,Z3803,Z139,Z139⟩,⟨Z1381,(R (R (R Z4938 u12 12) u20 20) u76 76),Z1381,Z1381⟩,⟨Z2157,Z5998,Z2157,Z2157⟩,⟨(R Z2839 u103 103),Z7003,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4085 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1504 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2320 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3037 107),(R (R Z7629 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z924,(R Z4254 u20 20),Z924,Z924⟩,⟨Z1757,(R Z5196 u20 20),Z1757,Z1757⟩,⟨(R u113 Z2512 113),Z6434,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1203 24),Z4618,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z1980 39),Z5548,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6650 u64 64) u128 128),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R (R Z4956 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2186,Z6034,Z2186,Z2186⟩,⟨(R u113 Z2927 113),Z7139,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4109 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1556 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),Z6220,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3067,(R (R Z7747 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z968,Z4313,Z968,Z968⟩,⟨Z1823,Z5283,Z1823,Z1823⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6510,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1304,Z4731,Z1304,Z1304⟩,⟨(R u39 Z2038 39),Z5614,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u118 Z2777 118),(R (R Z6700 u64 64) u128 128),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1452,(R (R Z4976 u12 12) u76 76),Z1452,Z1452⟩,⟨(R u107 Z2239 107),Z6080,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2976,Z7246,Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4132 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),(R Z5071 u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z6270,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3098,Z7804,Z3098,Z3098⟩⟩,⟨⟨Z1023,Z4366,Z1023,Z1023⟩,⟨Z1844,(R Z5333 u20 20),Z1844,Z1844⟩,⟨(R u49 Z2587 49),Z6548,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1348,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1348,Z1348⟩,⟨Z2083,Z5871,Z2083,Z2083⟩,⟨(R u39 Z2797 39),Z6848,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4069 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1488 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2279,Z6128,Z2279,Z2279⟩,⟨Z2996,(R (R Z7396 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4200,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5113 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2479 80),Z6390,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R u93 Z1070 93),Z4412,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,(R Z5363 u20 20),Z1860,Z1860⟩,⟨Z2628,Z6580,Z2628,Z2628⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1155 24),Z4553,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1948 u54 54),Z5489,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2669,(R (R Z6625 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3830,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1388,(R (R (R Z4942 u12 12) u20 20) u76 76),Z1388,Z1388⟩,⟨Z2162,Z6006,Z2162,Z2162⟩,⟨(R u24 Z2850 24),(R (R Z7035 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z466,(R (R Z4093 u12 12) u76 76),Z466,Z466⟩,⟨(R u29 Z1508 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3043,Z7706,Z3043,Z3043⟩⟩,⟨⟨Z931,(R Z4261 u20 20),Z931,Z931⟩,⟨Z1763,(R Z5207 u20 20),Z1763,Z1763⟩,⟨(R u113 Z2516 113),Z6442,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z4666,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u39 Z1993 39),Z5558,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u118 Z2762 118),Z6660,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z255,Z3876,Z255,Z255⟩,⟨Z1420,(R (R Z4962 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u107 Z2219 107),Z6050,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2946,(R (R Z7157 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z536 u12 12) u43 43),(R (R Z4113 u12 12) u76 76),(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨(R u29 Z1566 29),(R (R Z5051 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3074 u64 64),(R (R Z7767 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z979,Z4324,Z979,Z979⟩,⟨Z1827,Z5309,Z1827,Z1827⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6522,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1321,(R (R (R Z4906 u12 12) u76 76) u78 78),Z1321,Z1321⟩,⟨(R Z2056 u8 8),Z5670,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u118 Z2781 118),(R (R Z6710 u64 64) u128 128),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4055 u12 12) u76 76),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1462 u76 76),(R (R Z4980 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2253,Z6092,Z2253,Z2253⟩,⟨Z2984,(R (R Z7277 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z724,(R Z4155 u78 78),Z724,Z724⟩,⟨(R u24 Z1617 24),(R (R Z5078 u20 20) u78 78),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 Z2424 109),Z6284,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3102,(R (R Z7816 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z1030,Z4380,Z1030,Z1030⟩,⟨Z1848,(R Z5339 u20 20),Z1848,Z1848⟩,⟨(R u49 Z2591 49),Z6560,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1355,(R (R Z4924 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u109 (R u107 Z2110 107) 109),Z5960,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2815,(R (R Z6862 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4073 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1492 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),Z6136,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3000,(R (R Z7530 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4216,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,(R Z5146 u78 78),Z1730,Z1730⟩,⟨(R u49 Z2494 49),Z6406,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u93 Z1083 93),Z4422,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,(R Z5379 u20 20),Z1864,Z1864⟩,⟨Z2645,Z6592,Z2645,Z2645⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1186,Z4588,Z1186,Z1186⟩,⟨(R u118 Z1956 118),Z5522,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2674,Z6630,Z2674,Z2674⟩⟩,⟨⟨(R u72 Z173 72),Z3850,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1396,(R (R (R Z4948 u12 12) u20 20) u76 76),Z1396,Z1396⟩,⟨Z2177,Z6018,Z2177,Z2177⟩,⟨(R u118 Z2869 118),Z7099,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4101 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1528 93),(R (R Z5026 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6196,Z2329,Z2329⟩,⟨Z3052,(R (R Z7722 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z936,(R Z4274 u20 20),Z936,Z936⟩,⟨(R u107 Z1800 107),Z5230,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u113 Z2521 113),Z6494,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),Z4709,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2001 39),Z5578,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u118 Z2769 118),Z6668,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z266,Z3880,Z266,Z266⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z4966 u12 12) u76 76),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u107 Z2224 107),Z6062,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z2958,Z7175,Z2958,Z2958⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4117 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1580 93),(R (R Z5055 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6252,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3081,(R (R Z7781 u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨Z983,Z4334,Z983,Z983⟩,⟨Z1831,(R Z5317 u20 20),Z1831,Z1831⟩,⟨(R u113 Z2557 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1328,(R (R (R Z4910 u12 12) u76 76) u78 78),Z1328,Z1328⟩,⟨Z2070,Z5704,Z2070,Z2070⟩,⟨(R u118 Z2785 118),(R (R Z6747 u64 64) u128 128),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4061 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1468 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2265 u12 12) u43 43),(R (R Z6100 u64 64) u128 128),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z2988,Z7318,Z2988,Z2988⟩⟩,⟨⟨(R Z748 u16 16),(R Z4176 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5085 u20 20) u78 78),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6350,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7831 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z1037 u88 88),Z4384,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1852,(R Z5343 u20 20),Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1359,(R (R Z4928 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u109 (R u107 Z2122 107) 109),Z5974,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z2822,(R (R Z6882 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4077 u12 12) u76 76),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1496 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),Z6144,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3028 107),Z7553,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z883,Z4227,Z883,Z883⟩,⟨Z1736,(R Z5163 u78 78),Z1736,Z1736⟩,⟨(R u49 Z2499 49),Z6414,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1101,Z4442,Z1101,Z1101⟩,⟨Z1868,(R Z5385 u20 20),Z1868,Z1868⟩,⟨(R Z2652 u20 20),(R (R Z6599 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1196 u88 88),Z4608,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u118 Z1966 118),Z5531,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2678,Z6642,Z2678,Z2678⟩⟩,⟨⟨(R u72 Z186 72),Z3858,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1408,(R (R Z4952 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2182,(R (R Z6026 u64 64) u128 128),Z2182,Z2182⟩,⟨Z2893,Z7129,Z2893,Z2893⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4105 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1535 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),Z6208,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3060,Z7733,Z3060,Z3060⟩⟩,⟨⟨(R Z959 u20 20),(R Z4302 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1819,Z5253,Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z6502,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),Z4722,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2032 39),Z5597,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u118 Z2773 118),Z6692,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u72 Z276 72),Z3884,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1444,(R (R Z4970 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u107 Z2235 107),Z6072,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,Z7202,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4123 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),(R Z5059 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6262,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3088,(R (R Z7796 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z988,Z4354,Z988,Z988⟩,⟨Z1835,(R Z5328 u20 20),Z1835,Z1835⟩,⟨(R u49 Z2577 49),Z6540,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1337,(R (R (R Z4916 u12 12) u76 76) u78 78),Z1337,Z1337⟩,⟨(R u72 Z2074 72),Z5783,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u39 Z2790 39),(R (R Z6817 u64 64) u128 128),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4065 u12 12) u76 76),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1484 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2271 107),Z6114,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2992,(R (R Z7376 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4183 u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5100 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2468 80),Z6368,(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z1041 u88 88),Z4388,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1856,(R Z5350 u20 20),Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6572,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R (R Z4934 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2150,Z5990,Z2150,Z2150⟩,⟨Z2835,Z6951,Z2835,Z2835⟩⟩,⟨⟨Z406,(R (R Z4081 u12 12) u76 76),Z406,Z406⟩,⟨Z1500,(R (R Z5010 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z6156,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3032,(R (R Z7604 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z920,Z4247,Z920,Z920⟩,⟨Z1751,(R Z5177 u78 78),Z1751,Z1751⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u118 Z1139 118),Z4472,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u45 Z1879 45),Z5418,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2660,Z6606,Z2660,Z2660⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1151 24),Z4520,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1937,Z5469,Z1937,Z1937⟩,⟨Z2665,Z6620,Z2665,Z2665⟩⟩,⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1382,(R (R (R Z4939 u12 12) u20 20) u76 76),Z1382,Z1382⟩,⟨Z2159,Z6000,Z2159,Z2159⟩,⟨Z2840,(R (R Z7008 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z455,(R (R Z4086 u12 12) u76 76),Z455,Z455⟩,⟨(R u29 Z1505 29),(R (R Z5017 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3038,(R (R Z7696 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z926,(R Z4256 u20 20),Z926,Z926⟩,⟨Z1759,(R Z5198 u20 20),Z1759,Z1759⟩,⟨(R u113 Z2513 113),Z6436,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1205 24),Z4656,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u39 Z1983 39),Z5549,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z6651 u64 64) u128 128),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,(R (R Z4957 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2187,Z6036,Z2187,Z2187⟩,⟨(R u113 Z2928 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,(R (R Z4110 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1557 29),(R (R Z5048 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),Z6222,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3068,(R (R Z7753 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨Z969,Z4314,Z969,Z969⟩,⟨Z1824,Z5284,Z1824,Z1824⟩,⟨(R u113 Z2550 113),Z6512,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,Z4732,Z1307,Z1307⟩,⟨Z2042,Z5652,Z2042,Z2042⟩,⟨(R u118 Z2778 118),Z6704,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z292,(R (R (R Z4051 u12 12) u76 76) u78 78),Z292,Z292⟩,⟨Z1454,(R (R Z4977 u12 12) u76 76),Z1454,Z1454⟩,⟨(R u107 Z2240 107),Z6086,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2978,(R (R Z7247 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R Z694 u16 16),(R Z4134 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1595 93),(R Z5072 u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2412 109),Z6272,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3099 u128 128),Z7806,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1024,Z4372,Z1024,Z1024⟩,⟨Z1845,(R Z5335 u20 20),Z1845,Z1845⟩,⟨(R u49 Z2588 49),Z6554,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1349,(R (R (R Z4921 u12 12) u20 20) u76 76),Z1349,Z1349⟩,⟨(R u45 Z2089 45),(R (R Z5950 u64 64) u128 128),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u39 Z2801 39),(R (R Z6855 u64 64) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4070 u12 12) u76 76),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1489 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2280,Z6130,Z2280,Z2280⟩,⟨Z2997,(R (R Z7397 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4206,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R Z5114 u78 78),Z1712,Z1712⟩,⟨(R Z2482 u128 128),Z6394,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u93 Z1076 93),Z4415,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1861,(R Z5373 u20 20),Z1861,Z1861⟩,⟨Z2633,Z6586,Z2633,Z2633⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1158 24),Z4556,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1949 u54 54),Z5504,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2671,(R (R Z6626 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3842,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1391,(R (R (R Z4943 u12 12) u20 20) u76 76),Z1391,Z1391⟩,⟨Z2170,Z6008,Z2170,Z2170⟩,⟨(R u24 Z2859 24),Z7042,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z469,(R (R Z4094 u12 12) u76 76),Z469,Z469⟩,⟨(R u29 Z1509 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z6184,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3044 107),Z7710,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z932,(R Z4262 u20 20),Z932,Z932⟩,⟨Z1765,Z5213,Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z6444,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3327⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z4667,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R u39 Z1996 39),Z5567,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u118 Z2763 118),Z6662,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z256,Z3877,Z256,Z256⟩,⟨Z1426,(R (R Z4963 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u107 Z2220 107),Z6052,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z2947,(R (R Z7162 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z550,(R (R Z4114 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1567 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),Z6238,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3075 u64 64),Z7770,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z980,Z4326,Z980,Z980⟩,⟨Z1828,Z5311,Z1828,Z1828⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6524,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,(R (R (R Z4907 u12 12) u76 76) u78 78),Z1322,Z1322⟩,⟨Z2067,Z5671,Z2067,Z2067⟩,⟨(R u118 Z2782 118),(R (R Z6712 u64 64) u128 128),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z317,(R (R Z4056 u12 12) u76 76),Z317,Z317⟩,⟨(R Z1463 u76 76),(R (R Z4981 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2254,Z6094,Z2254,Z2254⟩,⟨Z2985,(R (R Z7291 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R Z745 u16 16),(R Z4156 u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5079 u20 20) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,Z6288,Z2435,Z2435⟩,⟨(R Z3103 u128 128),(R (R Z7817 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1031,Z4381,Z1031,Z1031⟩,⟨Z1849,(R Z5340 u20 20),Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z6562,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1356,(R (R Z4925 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z5962,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2817,(R (R Z6868 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4074 u12 12) u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1493 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z6138,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3006,(R (R Z7538 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4218,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,(R Z5148 u78 78),Z1733,Z1733⟩,⟨(R u49 Z2496 49),Z6408,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3211⟩,⟨⟨Z1095,Z4430,Z1095,Z1095⟩,⟨Z1865,(R Z5380 u20 20),Z1865,Z1865⟩,⟨Z2649,Z6594,Z2649,Z2649⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1192,Z4594,Z1192,Z1192⟩,⟨Z1961,Z5527,Z1961,Z1961⟩,⟨Z2675,Z6632,Z2675,Z2675⟩⟩,⟨⟨(R u72 Z174 72),Z3854,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1400,(R (R (R Z4949 u12 12) u20 20) u76 76),Z1400,Z1400⟩,⟨Z2178,Z6020,Z2178,Z2178⟩,⟨Z2872,Z7103,Z2872,Z2872⟩⟩,⟨⟨Z495,(R (R Z4102 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1530 93),(R (R Z5027 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),Z6198,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3054,(R (R Z7729 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z953,(R Z4276 u20 20),Z953,Z953⟩,⟨(R u107 Z1811 107),Z5231,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z2522,Z6496,Z2522,Z2522⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1266 29),Z4715,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2003 39),Z5586,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u118 Z2770 118),(R (R Z6670 u64 64) u128 128),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1440,(R (R Z4967 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u107 Z2225 107),Z6066,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z2959,Z7177,Z2959,Z2959⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4118 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1581 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6254,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3082,(R (R Z7786 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z984,Z4336,Z984,Z984⟩,⟨Z1832,(R Z5318 u20 20),Z1832,Z1832⟩,⟨(R u113 Z2558 113),Z6534,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1329,(R (R (R Z4911 u12 12) u76 76) u78 78),Z1329,Z1329⟩,⟨(R u72 Z2071 72),Z5713,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u118 Z2786 118),(R (R Z6763 u64 64) u128 128),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4062 u12 12) u76 76),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1473 29),(R (R Z4987 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6102,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z2989,(R (R Z7352 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z756 80),(R Z4178 u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5086 u20 20) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6358,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7832 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1038 u88 88),Z4385,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1853,(R Z5345 u20 20),Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,(R (R Z4930 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z2828,(R (R Z6883 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4078 u12 12) u76 76),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6146,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3029,(R (R Z7587 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R Z904 u20 20),Z4234,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1737,(R Z5164 u78 78),Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z6416,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3237⟩,⟨⟨(R u24 Z1107 24),Z4458,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1869,(R Z5412 u20 20),Z1869,Z1869⟩,⟨(R Z2653 u20 20),(R (R Z6600 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1197 u88 88),Z4612,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u118 Z1967 118),Z5542,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2679,Z6644,Z2679,Z2679⟩⟩,⟨⟨(R Z191 u76 76),Z3860,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1409,(R (R Z4953 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2183,(R (R Z6027 u64 64) u128 128),Z2183,Z2183⟩,⟨(R u49 Z2895 49),Z7133,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4106 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1553,(R (R Z5039 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z6210,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3061,(R (R Z7740 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R Z960 u20 20),(R Z4306 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1820,Z5254,Z1820,Z1820⟩,⟨(R u49 Z2530 49),Z6504,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),Z4723,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2033 39),Z5607,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u118 Z2774 118),Z6694,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u72 Z277 72),Z3885,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1446,(R (R Z4972 u12 12) u76 76),Z1446,Z1446⟩,⟨(R u107 Z2236 107),Z6074,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2970,Z7216,Z2970,Z2970⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4124 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R Z5064 u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6264,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3092,Z7797,Z3092,Z3092⟩⟩,⟨⟨Z1017,Z4356,Z1017,Z1017⟩,⟨Z1836,(R Z5329 u20 20),Z1836,Z1836⟩,⟨(R u49 Z2578 49),Z6542,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1344,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1344,Z1344⟩,⟨(R u72 Z2075 72),Z5812,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u39 Z2793 39),(R (R Z6838 u64 64) u128 128),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4066 u12 12) u76 76),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1485 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2273 107),Z6118,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2993,(R (R Z7382 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4184 u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5102 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2470 80),Z6374,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1042,Z4404,Z1042,Z1042⟩,⟨Z1857,(R Z5353 u20 20),Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6574,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R (R Z4935 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2151,Z5992,Z2151,Z2151⟩,⟨(R Z2836 u103 103),(R (R Z6958 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4082 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z6158,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3033 107),Z7608,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z921,Z4248,Z921,Z921⟩,⟨Z1752,(R Z5188 u78 78),Z1752,Z1752⟩,⟨(R u113 Z2509 113),Z6424,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u118 Z1140 118),Z4474,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u109 Z1905 109),Z5421,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2661,Z6608,Z2661,Z2661⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3582,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1152 24),Z4538,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1945 u54 54),Z5470,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2666,Z6622,Z2666,Z2666⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3826,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1383,(R (R (R Z4940 u12 12) u20 20) u76 76),Z1383,Z1383⟩,⟨Z2160,Z6002,Z2160,Z2160⟩,⟨Z2846,(R (R Z7015 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z459,(R (R Z4087 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1506 29),(R (R Z5018 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z6170,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3041 107),(R (R Z7704 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z927,(R Z4258 u20 20),Z927,Z927⟩,⟨Z1761,(R Z5204 u20 20),Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z6438,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1210 24),Z4662,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u39 Z1984 39),Z5550,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z6652 u64 64) u128 128),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1414,(R (R Z4959 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2188,Z6038,Z2188,Z2188⟩,⟨(R u113 Z2933 113),Z7148,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,(R (R Z4111 u12 12) u76 76),Z524,Z524⟩,⟨(R u29 Z1564 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),Z6224,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3072,(R (R Z7758 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z970,Z4315,Z970,Z970⟩,⟨Z1825,Z5304,Z1825,Z1825⟩,⟨(R u113 Z2551 113),Z6518,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1310,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1310,Z1310⟩,⟨Z2044,Z5668,Z2044,Z2044⟩,⟨(R u118 Z2779 118),(R (R Z6706 u64 64) u128 128),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4052 u12 12) u76 76) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1457,(R (R Z4978 u12 12) u76 76),Z1457,Z1457⟩,⟨(R u107 Z2241 107),Z6088,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2979,(R (R Z7264 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R Z695 u16 16),(R Z4136 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1604,(R (R Z5074 u20 20) u78 78),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6278,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3100 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1025,Z4376,Z1025,Z1025⟩,⟨Z1846,(R Z5336 u20 20),Z1846,Z1846⟩,⟨(R u49 Z2589 49),Z6556,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1353,(R (R Z4922 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u45 Z2090 45),Z5954,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u39 Z2804 39),Z6857,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4071 u12 12) u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1490 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2285,Z6132,Z2285,Z2285⟩,⟨Z2998,(R (R Z7500 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4212,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,(R Z5127 u78 78),Z1723,Z1723⟩,⟨(R u49 Z2490 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u93 Z1077 93),Z4416,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1862,(R Z5375 u20 20),Z1862,Z1862⟩,⟨Z2640,Z6588,Z2640,Z2640⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,Z4564,Z1161,Z1161⟩,⟨Z1951,Z5511,Z1951,Z1951⟩,⟨Z2672,(R (R Z6627 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3843,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1394,(R (R (R Z4945 u12 12) u20 20) u76 76),Z1394,Z1394⟩,⟨Z2171,Z6014,Z2171,Z2171⟩,⟨(R (R Z2861 u54 54) u64 64),(R (R Z7067 u64 64) u128 128),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4095 u12 12) u76 76),Z476,Z476⟩,⟨(R u29 Z1510 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2326 109),Z6190,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3045 107),(R (R Z7711 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z933,(R Z4263 u20 20),Z933,Z933⟩,⟨(R Z1789 u43 43),Z5221,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2518 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),Z4668,(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R u39 Z1998 39),Z5568,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u118 Z2764 118),Z6664,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z264,Z3878,Z264,Z264⟩,⟨(R Z1435 u20 20),(R (R Z4964 u12 12) u76 76),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2222 107),Z6058,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z2949,(R (R Z7169 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4115 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1568 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z6242,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3078 u64 64),Z7772,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z981,Z4330,Z981,Z981⟩,⟨Z1829,Z5312,Z1829,Z1829⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6528,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,(R (R (R Z4908 u12 12) u76 76) u78 78),Z1323,Z1323⟩,⟨Z2068,Z5701,Z2068,Z2068⟩,⟨(R u118 Z2783 118),(R (R Z6730 u64 64) u128 128),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u39 Z318 39),(R (R (R Z4058 u12 12) u20 20) u76 76),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1464 u76 76),(R (R Z4982 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2256,Z6096,Z2256,Z2256⟩,⟨Z2986,Z7307,Z2986,Z2986⟩⟩,⟨⟨(R Z746 u16 16),(R Z4163 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u80 Z1638 80),(R (R Z5081 u20 20) u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2456 u64 64),(R (R Z6290 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3104 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1035,Z4382,Z1035,Z1035⟩,⟨Z1850,(R Z5341 u20 20),Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6564,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1357,(R (R Z4926 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z5964,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2818,(R (R Z6873 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4075 u12 12) u76 76),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),Z6140,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3023 u43 43),(R (R Z7545 u64 64) u128 128),(R Z3023 u43 43),(R Z3023 u43 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4219,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,(R Z5156 u78 78),Z1734,Z1734⟩,⟨(R u49 Z2497 49),Z6410,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u24 Z1096 24),Z4432,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1866,(R Z5381 u20 20),Z1866,Z1866⟩,⟨(R Z2650 u20 20),Z6596,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,Z4596,Z1193,Z1193⟩,⟨(R u118 Z1962 118),Z5528,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2676,Z6638,Z2676,Z2676⟩⟩,⟨⟨(R u72 Z179 72),Z3855,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1406,(R (R (R Z4950 u12 12) u20 20) u76 76),Z1406,Z1406⟩,⟨Z2179,Z6024,Z2179,Z2179⟩,⟨(R u118 Z2878 118),(R (R Z7106 u64 64) u128 128),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z505,(R (R Z4103 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1531 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z6200,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3055,(R (R Z7731 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨(R Z957 u20 20),(R Z4280 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1814 u103 103),Z5233,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2524 49),Z6498,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1281 93),Z4716,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z5588,Z2030,Z2030⟩,⟨(R u118 Z2771 118),(R (R Z6672 u64 64) u128 128),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z268 u8 8),Z3882,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1441,(R (R Z4968 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u107 Z2232 107),Z6068,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2961,Z7185,Z2961,Z2961⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4119 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1582 93),(R (R Z5057 u20 20) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),Z6258,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3086,(R (R Z7793 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z985,Z4342,Z985,Z985⟩,⟨Z1833,(R Z5326 u20 20),Z1833,Z1833⟩,⟨Z2575,Z6536,Z2575,Z2575⟩,Z3420⟩⟩,⟨⟨⟨Z87,Z3732,Z87,Z87⟩,⟨Z1330,(R (R (R Z4912 u12 12) u76 76) u78 78),Z1330,Z1330⟩,⟨(R u72 Z2072 72),Z5714,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2787,(R (R Z6778 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4063 u12 12) u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1477 29),(R (R Z4988 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2269 107),Z6106,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2990,(R (R Z7361 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z759 80),(R Z4179 u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5092 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6362,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z1039,Z4386,Z1039,Z1039⟩,⟨Z1854,(R Z5347 u20 20),Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1364,(R (R Z4932 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2140,Z5980,Z2140,Z2140⟩,⟨Z2831,(R (R Z6900 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4079 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1498 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z6148,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3030,(R (R Z7596 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R Z906 u20 20),Z4238,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1749,(R Z5174 u78 78),Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6418,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z1120 u54 54),Z4459,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1870,(R Z5414 u20 20),Z1870,Z1870⟩,⟨(R Z2654 u20 20),Z6602,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1198 u88 88),Z4615,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u118 Z1969 118),Z5546,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2680,Z6646,Z2680,Z2680⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z1410,(R (R Z4954 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2184,(R (R Z6028 u64 64) u128 128),Z2184,Z2184⟩,⟨(R u49 Z2907 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4107 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),Z6212,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3062,Z7742,Z3062,Z3062⟩⟩,⟨⟨Z962,(R Z4308 u20 20),Z962,Z962⟩,⟨Z1821,Z5257,Z1821,Z1821⟩,⟨(R u49 Z2531 49),Z6506,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),Z4724,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2035 39),Z5608,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u118 Z2775 118),Z6696,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u72 Z285 72),Z3886,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1448,(R (R Z4974 u12 12) u76 76),Z1448,Z1448⟩,⟨(R u107 Z2237 107),Z6076,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2973,Z7224,Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4128 u20 20) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1592 93),(R Z5066 u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),Z6266,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3093,Z7801,Z3093,Z3093⟩⟩,⟨⟨Z1018,Z4359,Z1018,Z1018⟩,⟨Z1837,(R Z5330 u20 20),Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6544,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1346,(R (R (R Z4918 u12 12) u76 76) u78 78),Z1346,Z1346⟩,⟨(R u72 Z2076 72),Z5813,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u39 Z2795 39),Z6840,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z340,(R (R Z4067 u12 12) u76 76),Z340,Z340⟩,⟨(R u93 Z1486 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u107 Z2274 107),Z6120,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2994,(R (R Z7387 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4188 u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5105 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2474 80),Z6378,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u29 Z1044 29),Z4406,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R Z5359 u20 20),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6576,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1376,(R (R Z4936 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2152,Z5994,Z2152,Z2152⟩,⟨(R Z2837 u103 103),(R (R Z6970 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4083 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1502 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6162,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3034,(R (R Z7611 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z922,Z4250,Z922,Z922⟩,⟨Z1755,(R Z5189 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3263⟩,⟨⟨(R Z1142 u88 88),Z4503,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1906 109),Z5462,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2662,Z6614,Z2662,Z2662⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1154 24),Z4547,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1946,Z5479,Z1946,Z1946⟩,⟨Z2668,Z6624,Z2668,Z2668⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3829,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1386,(R (R (R Z4941 u12 12) u20 20) u76 76),Z1386,Z1386⟩,⟨Z2161,Z6004,Z2161,Z2161⟩,⟨(R u24 Z2847 24),(R (R Z7021 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z465,(R (R Z4088 u12 12) u76 76),Z465,Z465⟩,⟨(R u29 Z1507 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),Z6178,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3042 107),Z7705,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z929,(R Z4260 u20 20),Z929,Z929⟩,⟨Z1762,(R Z5206 u20 20),Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z6440,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1216 24),Z4663,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u39 Z1987 39),Z5555,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2719 113),Z6658,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1417,(R (R Z4961 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u107 Z2217 107),Z6046,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2942,(R (R Z7151 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z529,(R (R Z4112 u12 12) u76 76),Z529,Z529⟩,⟨(R u29 Z1565 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z6226,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3073 u64 64),(R (R Z7765 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z971,Z4318,Z971,Z971⟩,⟨Z1826,Z5307,Z1826,Z1826⟩,⟨(R u113 Z2552 113),Z6520,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,(R (R (R (R Z4905 u12 12) u20 20) u76 76) u78 78),Z1316,Z1316⟩,⟨Z2047,Z5669,Z2047,Z2047⟩,⟨(R u118 Z2780 118),(R (R Z6708 u64 64) u128 128),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z300,(R (R Z4054 u12 12) u76 76),Z300,Z300⟩,⟨(R Z1460 u76 76),(R (R Z4979 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2242,Z6090,Z2242,Z2242⟩,⟨Z2982,(R (R Z7271 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z696,(R Z4152 u78 78),Z696,Z696⟩,⟨Z1606,(R (R Z5075 u20 20) u78 78),Z1606,Z1606⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6280,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3101 u128 128),(R (R Z7814 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1029,Z4378,Z1029,Z1029⟩,⟨Z1847,(R Z5338 u20 20),Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z6558,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1354,(R (R Z4923 u12 12) u76 76),Z1354,Z1354⟩,⟨(R Z2107 u43 43),Z5956,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R u39 Z2807 39),Z6859,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4072 u12 12) u76 76),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1491 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2294 u76 76),Z6134,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2999,(R (R Z7521 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4215,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1729,(R Z5136 u78 78),Z1729,Z1729⟩,⟨(R u49 Z2492 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R u93 Z1082 93),Z4420,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,(R Z5378 u20 20),Z1863,Z1863⟩,⟨Z2642,Z6590,Z2642,Z2642⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,Z4584,Z1167,Z1167⟩,⟨(R u118 Z1953 118),Z5512,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2673,(R (R Z6628 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3847,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1395,(R (R (R Z4947 u12 12) u20 20) u76 76),Z1395,Z1395⟩,⟨Z2176,Z6016,Z2176,Z2176⟩,⟨(R u118 Z2867 118),Z7091,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z478,(R (R Z4096 u12 12) u76 76),Z478,Z478⟩,⟨(R u93 Z1527 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),Z6194,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3047,(R (R Z7717 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z934,(R Z4266 u20 20),Z934,Z934⟩,⟨(R u107 Z1799 107),Z5225,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u113 Z2519 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z4703,Z1254,Z1254⟩,⟨(R u39 Z1999 39),Z5571,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u118 Z2768 118),Z6666,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z265,Z3879,Z265,Z265⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4965 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u107 Z2223 107),Z6060,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z2950,Z7174,Z2950,Z2950⟩⟩,⟨⟨Z555,(R (R Z4116 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1569 29),(R (R Z5054 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2361 109),Z6244,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3080,(R (R Z7775 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z982,Z4332,Z982,Z982⟩,⟨Z1830,(R Z5313 u20 20),Z1830,Z1830⟩,⟨(R u113 Z2556 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1327,(R (R (R Z4909 u12 12) u76 76) u78 78),Z1327,Z1327⟩,⟨(R u72 Z2069 72),Z5702,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u118 Z2784 118),Z6740,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u39 Z320 39),(R (R (R Z4060 u12 12) u20 20) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1465 u76 76),(R (R Z4984 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2259,(R (R Z6098 u64 64) u128 128),Z2259,Z2259⟩,⟨Z2987,Z7317,Z2987,Z2987⟩⟩,⟨⟨(R Z747 u16 16),(R Z4164 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1644 80),(R (R Z5083 u20 20) u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2457 u16 16),(R (R Z6292 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3105,(R (R Z7829 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z1036 u88 88),Z4383,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1851,(R Z5342 u20 20),Z1851,Z1851⟩,⟨(R u113 Z2604 113),(R (R Z6565 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1358,(R (R Z4927 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u109 (R u107 Z2121 107) 109),Z5968,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2820,(R (R Z6880 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4076 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1495 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2302 45),Z6142,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3026,(R (R Z7551 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4220,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,(R Z5158 u78 78),Z1735,Z1735⟩,⟨(R u49 Z2498 49),Z6412,(R u49 Z2498 49),(R u49 Z2498 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u24 Z1098 24),Z4436,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1867,(R Z5383 u20 20),Z1867,Z1867⟩,⟨(R Z2651 u20 20),(R (R Z6598 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1195 u88 88),Z4604,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z5529,Z1963,Z1963⟩,⟨Z2677,Z6640,Z2677,Z2677⟩⟩,⟨⟨(R u72 Z180 72),Z3857,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1407,(R (R (R Z4951 u12 12) u20 20) u76 76),Z1407,Z1407⟩,⟨Z2180,(R (R Z6025 u64 64) u128 128),Z2180,Z2180⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7127 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4104 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1533 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z6202,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3056,(R (R Z7732 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R Z958 u20 20),(R Z4294 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1818,Z5246,Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z6500,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),Z4719,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2031 39),Z5595,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u118 Z2772 118),Z6690,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z270 u8 8),Z3883,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1443,(R (R Z4969 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u107 Z2234 107),Z6070,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2962,Z7186,Z2962,Z2962⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4120 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5058 u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z6260,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3087,(R (R Z7795 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z986,Z4343,Z986,Z986⟩,⟨Z1834,(R Z5327 u20 20),Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6538,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1335,(R (R (R Z4914 u12 12) u76 76) u78 78),Z1335,Z1335⟩,⟨Z2073,Z5752,Z2073,Z2073⟩,⟨Z2789,(R (R Z6805 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4064 u12 12) u76 76),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1483 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u107 Z2270 107),Z6108,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2991,(R (R Z7369 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z776,(R Z4180 u78 78),Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5093 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6366,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z1040 u88 88),Z4387,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1855,(R Z5349 u20 20),Z1855,Z1855⟩,⟨(R u113 Z2614 113),Z6570,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,(R (R Z4933 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2145,Z5988,Z2145,Z2145⟩,⟨(R Z2834 u103 103),(R (R Z6931 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4080 u12 12) u76 76),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1499 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z6154,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3031 107),Z7597,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z907 u20 20),Z4246,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1750,(R Z5176 u78 78),Z1750,Z1750⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u118 Z1128 118),Z4462,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5417 u20 20),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2659,Z6604,Z2659,Z2659⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1199 u88 88),Z4616,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,Z5547,Z1972,Z1972⟩,⟨(R Z2705 u54 54),Z6648,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1411,(R (R Z4955 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2185,Z6030,Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z7137,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4108 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1555 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),Z6218,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3066,Z7744,Z3066,Z3066⟩⟩,⟨⟨Z967,(R Z4310 u20 20),Z967,Z967⟩,⟨Z1822,Z5273,Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z6508,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1299 93),Z4730,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2036 39),Z5613,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u118 Z2776 118),(R (R Z6698 u64 64) u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u72 Z286 72),(R (R (R Z4049 u12 12) u76 76) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1450,(R (R Z4975 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u107 Z2238 107),Z6078,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2975,Z7225,Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4130 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5068 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6268,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3094,(R (R Z7802 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z1019,Z4364,Z1019,Z1019⟩,⟨Z1838,(R Z5331 u20 20),Z1838,Z1838⟩,⟨(R u49 Z2586 49),Z6546,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1347,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1347,Z1347⟩,⟨(R Z2077 u103 103),Z5870,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2796,(R (R Z6847 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z343,(R (R Z4068 u12 12) u76 76),Z343,Z343⟩,⟨(R u93 Z1487 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2276 107),Z6126,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2995,(R (R Z7394 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4199,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5112 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2476 80),Z6386,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3158⟩,⟨⟨Z1065,Z4408,Z1065,Z1065⟩,⟨Z1859,(R Z5360 u20 20),Z1859,Z1859⟩,⟨Z2626,Z6578,Z2626,Z2626⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1380,(R (R (R Z4937 u12 12) u20 20) u76 76),Z1380,Z1380⟩,⟨Z2156,Z5996,Z2156,Z2156⟩,⟨(R Z2838 u103 103),(R (R Z6991 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4084 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1503 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),Z6164,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3035 107),(R (R Z7617 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z923,Z4252,Z923,Z923⟩,⟨Z1756,(R Z5194 u20 20),Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3317⟩,⟨⟨Z1148,Z4510,Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z5464,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2663,Z6616,Z2663,Z2663⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38283 ok38283)
