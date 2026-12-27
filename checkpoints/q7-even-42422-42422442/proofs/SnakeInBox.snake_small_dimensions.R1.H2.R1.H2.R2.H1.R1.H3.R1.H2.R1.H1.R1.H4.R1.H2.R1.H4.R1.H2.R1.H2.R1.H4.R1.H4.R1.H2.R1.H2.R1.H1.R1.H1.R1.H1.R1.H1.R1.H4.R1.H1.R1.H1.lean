import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s26349 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 123155503644696) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1315079681447600132) (lf 16845832248) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 15436669062) (lf 101165002326036) (lf 15436669062) (lf 15436669062)) (node (lf 16443662547) (lf 1153049061915361384) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885804043) (lf 105563719991326) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674252) (lf 1130522266879852612) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406036) (lf 108862657576996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260675)) (node (node (lf 1543675923) (lf 138550143057966) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 747672308155727880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 134155988795496) (lf 1728667) (lf 1728667)) (lf 3408193)) (node (node (lf 6715326495144419672198) (lf 1130531058946473992) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8389107765) (lf 9445471633052583362572) (lf 8389107765) (lf 8389107765)) (node (lf 15638241477) (lf 936856486981173304) (lf 15638241477) (lf 15638241477)) (lf 3506559))) (node (node (node (lf 2483200005) (lf 9297933718055750565916) (lf 2483200005) (lf 2483200005)) (node (lf 11745419399) (lf 17180917787) (lf 11745419399) (lf 11745419399)) (node (lf 182526178721860) (lf 7305793440084505690132) (lf 182526178721860) (lf 182526178721860)) (lf 1135041812513849524)) (node (node (lf 95118293049483) (lf 6715425585324827770924) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 1130533262130511942) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 13153894448) (lf 119311441748119) (lf 119311441748119)) (lf 3277079)) (node (node (lf 83418980732527781374738436) (lf 7896161326730020814902) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 8560172030501967134728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 9445840941416167948324) (lf 16980386013) (lf 16980386013)) (lf 3391829)) (node (node (lf 48932092846089) (lf 891797947766325260) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592303) (lf 9002902897670079692812) (lf 4362592303) (lf 4362592303)) (node (lf 7986798631) (lf 8560181070686570725444) (lf 7986798631) (lf 7986798631)) (lf 86871082516496))) (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (node (lf 15637880969) (lf 891803996086911014) (lf 15637880969) (lf 15637880969)) (node (lf 12470512451469814947858) (lf 90170020102166) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 14020102025498824769596)) (node (node (lf 2080497675) (lf 7896161321232462676012) (lf 2080497675) (lf 2080497675)) (node (lf 1482805) (lf 1130534362850115672) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 140749837434936) (lf 1777753) (lf 1777753)) (lf 3195173)) (node (node (lf 117110136348821) (lf 138551351017536) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 1107999866670202888) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490641) (lf 1098992669428711462) (lf 141302345490641) (lf 141302345490641)) (lf 3539297)) (node (node (lf 972878684850667668) (lf 114359612325902) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581121) (lf 13959806990) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 9445795923012080205892) (lf 7449976939) (lf 7449976939)) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 138005219033136) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 828744798566744086) (lf 119311307530437) (lf 119311307530437)) (lf 2105473)) (node (node (lf 1187857) (lf 7822239238048180518958) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 6124994647185017716744) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905638552) (lf 135253218738246) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178801)) (node (node (lf 84023517546404981246148614) (lf 10402988040) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 90169349013516) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 1153029265336860720) (lf 1990887) (lf 1990887)) (lf 3277175)) (node (node (lf 990878240020267148) (lf 1130538756333289492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 696389) (lf 8781532962685419290638) (lf 696389) (lf 696389)) (node (lf 138554371817644) (lf 8707908146763358076998) (lf 138554371817644) (lf 138554371817644)) (lf 6420241640352802766872)))) (node (node (node (node (lf 1138823) (lf 7084261378811794538524) (lf 1138823) (lf 1138823)) (node (lf 12148121765) (lf 16845946950) (lf 12148121765) (lf 12148121765)) (node (lf 7047012421) (lf 129752305074196) (lf 7047012421) (lf 7047012421)) (node (lf 16309182643) (lf 1108019662711341172) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 117658348077086) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 1130534361507938372) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 134151425392676) (lf 1761367) (lf 1761367)) (lf 3482023)) (node (node (lf 14161191059) (lf 7896071253637961613364) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 891787497708060680) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 135255768875116) (lf 1810525) (lf 1810525)) (lf 3375437)) (node (node (lf 7896026205551489900678) (lf 1130538755527983112) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559221) (lf 114358604922892) (lf 12953559221) (lf 12953559221)) (node (lf 15906676901) (lf 8707755016679445807160) (lf 15906676901) (lf 15906676901)) (lf 83572547584016))) (node (node (node (lf 10000343173) (lf 7822203199355556839452) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 882795697320525860) (lf 100617059360903) (lf 100617059360903)) (node (lf 7449665551) (lf 936857584076898324) (lf 7449665551) (lf 7449665551)) (lf 7986667575)) (node (node (lf 95118293049477) (lf 98967589650476) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622097) (lf 1130538759688732742) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311441649815) (lf 15570108464) (lf 119311441649815) (lf 119311441649815)) (lf 3391773)) (node (node (lf 117108257235091) (lf 117659958689846) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 936857583271591944) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 1107976775717486630) (lf 16980353181) (lf 16980353181)) (lf 3490135)) (node (node (lf 84122774184073) (lf 1044920335097200652) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 9076770938758344933388) (lf 4228309023) (lf 4228309023)) (node (lf 15638257863) (lf 9445624786226239815748) (lf 15638257863) (lf 15638257863)) (lf 7822194185559232315408))) (node (node (node (lf 2617434119) (lf 7896071240443822080028) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279761125512) (lf 1044926383417786406) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16309215443) (lf 107762206408726) (lf 16309215443) (lf 16309215443)) (lf 141304224653533)) (node (node (lf 96216999387275) (lf 117659287601196) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 1130537662727225452) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 127556503011396) (lf 53332287348761) (lf 53332287348761)) (lf 3162407)) (node (node (lf 7822230220957885309074) (lf 138552693194836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516147) (lf 9002983960264349253640) (lf 516147) (lf 516147)) (node (lf 141302345441489) (lf 9445777892120896274470) (lf 141302345441489) (lf 141302345441489)) (lf 3342691)) (node (node (lf 237595) (lf 1062927584632987662) (lf 237595) (lf 237595)) (node (lf 11806492703664705601592) (lf 134149948997646) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943819) (lf 972891882009591878) (lf 16040943819) (lf 16040943819)) (lf 116557896908816))) (node (node (node (lf 1677860873) (lf 7084324430306089467934) (lf 1677860873) (lf 1677860873)) (node (lf 59926672416781) (lf 1130512370469748792) (lf 59926672416781) (lf 59926672416781)) (node (lf 117112149942421) (lf 1107967979624464406) (lf 117112149942421) (lf 117112149942421)) (lf 70926889394241)) (node (node (lf 26939175837705) (lf 9297978763947629002798) (lf 26939175837705) (lf 26939175837705)) (node (lf 6936804533563976614036) (lf 9127198728) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 190221686292506) (lf 15839395948) (lf 190221686292506) (lf 190221686292506)) (lf 3391797)) (node (node (lf 87421443301511) (lf 1130494775062216712) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466523) (lf 107761535320076) (lf 1466523) (lf 1466523)) (node (lf 7315726437) (lf 1153030364848504880) (lf 7315726437) (lf 7315726437)) (lf 3219847)) (node (node (lf 1302559) (lf 137998776008726) (lf 1302559) (lf 1302559)) (node (lf 15302557893) (lf 972891878251495438) (lf 15302557893) (lf 15302557893)) (node (lf 909415) (lf 9445795924111591833670) (lf 909415) (lf 909415)) (lf 6715398552731947221016)))) (node (node (node (node (lf 1089541) (lf 6420241642551826022428) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 14496784472) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047012361) (lf 140747421515796) (lf 7047012361) (lf 7047012361)) (node (lf 13724904574675183108148) (lf 9076843038133824847960) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1946263563) (lf 138549069316126) (lf 1946263563) (lf 1946263563)) (node (lf 91277957943850287122169870) (lf 1130538759554515012) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426915254295) (lf 101166210285606) (lf 65426915254295) (lf 65426915254295)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 116560312827956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 1062924286098276360) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321693) (lf 135256305746036) (lf 6510321693) (lf 6510321693)) (lf 3490125)) (node (node (lf 31337759301653) (lf 698140415009931276) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 8707691942095406694412) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 1062963873617641528) (lf 1892455) (lf 1892455)) (lf 6641530507245635469328))) (node (node (node (lf 11074117765) (lf 9297942725255005323292) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 1130522264732368932) (lf 11208532105) (lf 11208532105)) (node (lf 1835217) (lf 972891878654148628) (lf 1835217) (lf 1835217)) (lf 135805928128694)) (node (node (lf 774704907479523466) (lf 7896026213243641315372) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1369129474381430800) (lf 138004548681836) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 135804653068487) (lf 17180917808) (lf 135804653068487) (lf 135804653068487)) (lf 3522845)) (node (node (lf 86321931657349) (lf 138550679928886) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639157) (lf 9002902895471056437256) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 9445561719338782097446) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 119307280507017) (lf 1107970729880502284) (lf 119307280507017) (lf 119307280507017)) (node (lf 516127) (lf 8781325797102559870990) (lf 516127) (lf 516127)) (node (lf 16040911015) (lf 1071971073677705284) (lf 16040911015) (lf 16040911015)) (lf 95667175669776))) (node (node (node (lf 10134560903) (lf 7896161312436369653788) (lf 10134560903) (lf 10134560903)) (node (lf 10994736874783114616842) (lf 107762541953072) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48933972369477) (lf 127553416003606) (lf 48933972369477) (lf 48933972369477)) (lf 9445872513900345000124)) (node (node (lf 96217938911371) (lf 1409068) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 630578717843881992) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 135253084520516) (lf 5973385241) (lf 5973385241)) (lf 3309863)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (node (lf 352283) (lf 9445795890026731372552) (lf 352283) (lf 352283)) (node (lf 1153045214564942032) (lf 1062950674377408560) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3285391)) (node (node (lf 1269907) (lf 738675560972320788) (lf 1269907) (lf 1269907)) (node (lf 141300197728441) (lf 9445480641351349747726) (lf 141300197728441) (lf 141300197728441)) (node (lf 8389501035) (lf 1098992671576195142) (lf 8389501035) (lf 8389501035)) (lf 1179664))) (node (node (node (lf 10268778631) (lf 95668115193886) (lf 10268778631) (lf 10268778631)) (node (lf 130303739125925) (lf 1107986671322202139) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771141) (lf 936856484699471894) (lf 134704738771141) (lf 134704738771141)) (lf 141304157438144)) (node (node (lf 114908697059469) (lf 105564793733166) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857884217955877012) (lf 13959757832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 17181573248) (lf 2056413) (lf 2056413)) (lf 3178809)) (node (node (lf 118207768879239) (lf 1130504670667014152) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056347) (lf 127552744914956) (lf 2056347) (lf 2056347)) (node (lf 7852630117) (lf 134154378182704) (lf 7852630117) (lf 7852630117)) (lf 3473789)) (node (node (lf 10551816850382935736334) (lf 1130512368188047382) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125358554259588) (lf 1153035863346642958) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407344877742) (lf 1044953874765250648) (lf 131407344877742) (lf 131407344877742)) (lf 9297942723055982067736)))) (node (node (node (node (lf 4630585349) (lf 7822194192156302082076) (lf 4630585349) (lf 4630585349)) (node (lf 1324114368627269638) (lf 15838961772) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7047159817) (lf 972858889278455828) (lf 7047159817) (lf 7047159817)) (node (lf 139104664461493) (lf 9445831971600308535400) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3020136461) (lf 7822203208151649861676) (lf 3020136461) (lf 3020136461)) (node (lf 855780147877691534) (lf 138002669551686) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104419557713788998) (lf 129753513033766) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3457297)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 936849886690082824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1024093) (lf 9445561718239270469668) (lf 1024093) (lf 1024093)) (lf 3457359)) (node (node (lf 48932092846103) (lf 1130493675819008012) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980091053) (lf 9076680866765797359628) (lf 16980091053) (lf 16980091053)) (node (lf 7047274535) (lf 1153035866165215288) (lf 7047274535) (lf 7047274535)) (lf 9297861653864642740240))) (node (node (node (lf 13221798021) (lf 9297969746852769595420) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 137999849750566) (lf 15637733513) (lf 15637733513)) (node (lf 15034097808) (lf 8560262109091584475156) (lf 15034097808) (lf 15034097808)) (lf 2056435)) (node (node (lf 25839664226315) (lf 7896071249239915102252) (lf 25839664226315) (lf 25839664226315)) (node (lf 12148170899) (lf 138005219770486) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 118759604551736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473695)) (node (node (lf 117108257235077) (lf 117660629778496) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 1044949471886901256) (lf 12416639129) (lf 12416639129)) (node (lf 193522637217884) (lf 9445624769733565399078) (lf 193522637217884) (lf 193522637217884)) (lf 3375457)) (node (node (lf 119309428007061) (lf 747682759824424974) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292335) (lf 9529851918) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266164902) (lf 8560262135479863541828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 16846028848) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610133) (lf 140747555733526) (lf 64327403610133) (lf 64327403610133)) (lf 210015311806574)) (node (node (lf 783705509597364358) (lf 98967723868206) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740181) (lf 81372987424776) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441764505) (lf 127556637229126) (lf 119311441764505) (lf 119311441764505)) (lf 3522861)) (node (node (lf 47832447000599) (lf 698134917183275016) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548459) (lf 9445372553860781031436) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 972885277557686320) (lf 1892581) (lf 1892581)) (lf 3277173)) (node (node (lf 85837127663780156267462668) (lf 891797948303196180) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922748) (lf 936849887092736014) (lf 140750441922748) (lf 140750441922748)) (node (lf 139104127590573) (lf 8707836089169320017990) (lf 139104127590573) (lf 139104127590573)) (lf 7084252369413516525592))) (node (node (node (lf 10268844169) (lf 7084369466302363254814) (lf 10268844169) (lf 10268844169)) (node (lf 130303739076749) (lf 1130512371275055172) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 91270471270436) (lf 121510330671253) (lf 121510330671253)) (lf 3162371)) (node (node (lf 936828446616682632) (lf 117659421818926) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508519) (lf 130851011411976) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 135254426697816) (lf 2056415) (lf 2056415)) (lf 3506491)) (node (node (lf 118209782145171) (lf 114359612276744) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 140746884644876) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 1108004263508508720) (lf 7852564517) (lf 7852564517)) (lf 3383707)) (node (node (lf 999903581552459926) (lf 16845668388) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5839052807) (lf 9445804900524521013262) (lf 5839052807) (lf 5839052807)) (node (lf 7986913395) (lf 1153040265822339160) (lf 7986913395) (lf 7986913395)) (lf 116558433779736))))) (node (node (node (node (node (lf 1106053) (lf 1245208) (lf 1106053) (lf 1106053)) (node (lf 1315106070263595045) (lf 13154607172) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 126458200121478) (lf 108861583835156) (lf 126458200121478) (lf 126458200121478)) (node (lf 16443662515) (lf 1071986467645800556) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 105563719991326) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1044942876092203076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 13959987236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293443)) (node (node (lf 5570207763) (lf 7084369478396991160372) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 7305658325498614562824) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056395) (lf 135255500439656) (lf 2056395) (lf 2056395)) (lf 3506497)) (node (node (lf 7895918115861830975622) (lf 1130533257969762312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 9002758782482003574796) (lf 4094009373) (lf 4094009373)) (node (lf 15638241445) (lf 8707746009480191049784) (lf 15638241445) (lf 15638241445)) (lf 3539327))) (node (node (node (lf 4630683653) (lf 6641611578635998052380) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 17181139072) (lf 15503581351) (lf 15503581351)) (node (lf 182525104783372) (lf 936856484565254164) (lf 182525104783372) (lf 182525104783372)) (lf 1103514964915290292)) (node (node (lf 86321394720901) (lf 7084360466799689891884) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 1071965573368102982) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881991) (lf 13288128560) (lf 122610110881991) (lf 122610110881991)) (lf 3408153)) (node (node (lf 83418980840614172431630340) (lf 116560447045686) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 8707745983091911983112) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 828753594659766310) (lf 15101304989) (lf 15101304989)) (lf 3424597)) (node (node (lf 10330428896601853558792) (lf 114359612309516) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592287) (lf 9076689873965052117004) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 8707755023276515573828) (lf 6912794663) (lf 6912794663)) (lf 6420241635954756255760))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (node (lf 101166211170440) (lf 1130512369261789222) (lf 101166211170440) (lf 101166211170440)) (node (lf 14430150867) (lf 91269531746326) (lf 14430150867) (lf 14430150867)) (lf 14020102025498287898684)) (node (node (lf 3154370575) (lf 116559775957036) (lf 3154370575) (lf 3154370575)) (node (lf 31339638579221) (lf 1130538760896692312) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 108864805060676) (lf 53332287348821) (lf 53332287348821)) (lf 3227941)) (node (node (lf 117110136283269) (lf 117661971955796) (lf 117110136283269) (lf 117110136283269)) (node (lf 864792845495992472) (lf 1153035862943989768) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709890961617) (lf 1107999868683468838) (lf 123709890961617) (lf 123709890961617)) (lf 3162467)) (node (node (lf 7969822186296669536392) (lf 138002669092878) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 70922862534705) (lf 118756785979406) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040960235) (lf 9003083072441500418116) (lf 16040960235) (lf 16040960235)) (lf 7822284257551779889168))) (node (node (node (lf 7305658333200028598407) (lf 6420241643651337650206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 882806692436803640) (lf 26941055131661) (lf 26941055131661)) (node (lf 134704738771155) (lf 882787994900496406) (lf 134704738771155) (lf 134704738771155)) (lf 8658067553)) (node (node (lf 9346855575561) (lf 7896026214343152943150) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 675614714117668872) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311374647448) (lf 140750776959046) (lf 119311374647448) (lf 119311374647448)) (lf 3211569)) (node (node (lf 87421443301523) (lf 16845438984) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 91268860657676) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 114362497417264) (lf 1990891) (lf 1990891)) (lf 3342711)) (node (node (lf 990895282651873428) (lf 10403102742) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565253) (lf 936857583674245134) (lf 565253) (lf 565253)) (node (lf 138554371768492) (lf 9076843028238220197958) (lf 138554371768492) (lf 138554371768492)) (lf 7895981166252251250712)))) (node (node (node (node (lf 1204359) (lf 86871887822876) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 1703963) (lf 11611185285) (lf 11611185285)) (node (lf 4765294601) (lf 130851816718356) (lf 4765294601) (lf 4765294601)) (node (lf 2007157) (lf 1153055658985128052) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 117658348077086) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060967) (lf 1098986071620747332) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106587207) (lf 135250937036836) (lf 48934106587207) (lf 48934106587207)) (lf 3514795)) (node (node (lf 12013723795) (lf 105565196386356) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 114358336487432) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 140753327095916) (lf 6510321749) (lf 6510321749)) (lf 3391821)) (node (node (lf 7896026205551422750854) (lf 1153059502443986952) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559213) (lf 1098955282677366796) (lf 12953559213) (lf 12953559213)) (node (lf 16443547845) (lf 9445624779629170049080) (lf 16443547845) (lf 16443547845)) (lf 5829873768000938803216))) (node (node (node (lf 11074084997) (lf 7895990175650529263644) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 1130511269615927332) (lf 127005875364007) (lf 127005875364007)) (node (lf 22415261766) (lf 7969885233938512265236) (lf 22415261766) (lf 22415261766)) (lf 13798700558169410289718)) (node (node (lf 6346382602072256233604) (lf 98967589650476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605713) (lf 1153059506604736582) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804250415255) (lf 15838576688) (lf 135804250415255) (lf 135804250415255)) (lf 3440925)) (node (node (lf 99516339626131) (lf 123157516910646) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542169) (lf 7969885227341442498568) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101321431) (lf 1153012772662280230) (lf 15101321431) (lf 15101321431)) (lf 3178841)) (node (node (lf 101715094462613) (lf 1062934733606715404) (lf 101715094462613) (lf 101715094462613)) (node (lf 516151) (lf 81373390077966) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 972891881875374148) (lf 15638257831) (lf 15638257831)) (lf 94567664025616))) (node (node (node (lf 4764917767) (lf 105563585773596) (lf 4764917767) (lf 4764917767)) (node (lf 127555698213000) (lf 1071947981182058534) (lf 127555698213000) (lf 127555698213000)) (node (lf 14430134419) (lf 108861718052886) (lf 14430134419) (lf 14430134419)) (lf 141304224653501)) (node (node (lf 87420906365063) (lf 117659287601196) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 1108019656671526939) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401625) (lf 129755526299716) (lf 5973401625) (lf 5973401625)) (lf 3211559)) (node (node (lf 7822230218758660702340) (lf 123159664394326) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516139) (lf 9076770936559321677832) (lf 516139) (lf 516139)) (node (lf 9445746397716005191888) (lf 9445804913718660546598) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178857)) (node (node (lf 253979) (lf 1071941932995690510) (lf 253979) (lf 253979)) (node (lf 11806492703664705601584) (lf 135249460641806) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15772246187) (lf 1044949476047650886) (lf 15772246187) (lf 15772246187)) (lf 9298113855443775946768))) (node (node (node (lf 9739988966106397196292) (lf 94568603549726) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403915789) (lf 1130522266074546232) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319253) (lf 1153003976569258006) (lf 134704470319253) (lf 134704470319253)) (lf 141304224555201)) (node (node (lf 1224988445433233416) (lf 7822284274044454305838) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424759972) (lf 101164197019656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 15973613678) (lf 1827037) (lf 1827037)) (lf 3424565)) (node (node (lf 100615985504407) (lf 74770012135432) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056371) (lf 108861046964236) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 118761215164464) (lf 7852597349) (lf 7852597349)) (lf 3375485)) (node (node (lf 1288046537603203086) (lf 882790749182656534) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 14228693124) (lf 1062963870799069198) (lf 14228693124) (lf 14228693124)) (node (lf 909359) (lf 9076870049835984470086) (lf 909359) (lf 909359)) (lf 7822203197156533583896)))) (node (node (node (node (lf 872488965) (lf 6641602571436743295004) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049348) (lf 16846094424) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047159877) (lf 6789149498030877360148) (lf 7047159877) (lf 7047159877)) (node (lf 139104664576213) (lf 8781713147352444665944) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 24740957921293) (lf 6641611587432091074604) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 1153029267149291588) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003847) (lf 107763280150566) (lf 65426781003847) (lf 65426781003847)) (lf 3293449)) (node (node (lf 1220629) (lf 9298113875234985246772) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1098953083654111240) (lf 135802505322647) (lf 135802505322647)) (node (lf 761941) (lf 140753863966836) (lf 761941) (lf 761941)) (lf 3539277)) (node (node (lf 48929945346069) (lf 10403020812) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 7305793435686459179020) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 1071971072872398904) (lf 7449944167) (lf 7449944167)) (lf 6715317483540607893520))) (node (node (node (lf 13221601413) (lf 7896017197248293535772) (lf 13221601413) (lf 13221601413)) (node (lf 15637733541) (lf 1044925283906158628) (lf 15637733541) (lf 15637733541)) (node (lf 1712272) (lf 1044949472692207636) (lf 1712272) (lf 1712272)) (lf 1112522164304265398)) (node (node (lf 774704907278172292) (lf 100067101294636) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 130855843618926) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 107764488110136) (lf 135804116066455) (lf 135804116066455)) (lf 3359007)) (node (node (lf 99516339658901) (lf 7896161332227578953792) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107974297) (lf 9076689871766028861448) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585337444088905816) (lf 936856485773213734) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3473755)) (node (node (lf 119309428007063) (lf 9529679886) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575607) (lf 9076473702282449567758) (lf 12953575607) (lf 12953575607)) (node (lf 16577781959) (lf 1098992671441977412) (lf 16577781959) (lf 16577781959)) (lf 95667175669776))) (node (node (node (lf 11208302727) (lf 116558702215196) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 138001863180336) (lf 11745468587) (lf 11745468587)) (node (lf 64327135158293) (lf 129752439291926) (lf 64327135158293) (lf 64327135158293)) (lf 9445872513899808129212)) (node (node (lf 96217938911367) (lf 138550008840236) (lf 96217938911367) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 936825697433911304) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510288921) (lf 140750642741316) (lf 6510288921) (lf 6510288921)) (lf 3326247)) (node (node (lf 17044108140563) (lf 1835104) (lf 17044108140563) (lf 17044108140563)) (node (lf 11584834534455200006170) (lf 9076870015751124008968) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1153045214564909264) (lf 1107986671322202160) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3482023)) (node (node (lf 1269899) (lf 1130494775867523092) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 882783596853985294) (lf 106115624304824) (lf 106115624304824)) (node (lf 8389501029) (lf 1107999870830952518) (lf 8389501029) (lf 8389501029)) (lf 138548129792016))) (node (node (node (lf 84122371432581) (lf 95668115193886) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125901) (lf 1130538758749208632) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 972891878788366358) (lf 119311307415701) (lf 119311307415701)) (lf 141304157438144)) (node (node (lf 114908697059465) (lf 7896161322331974303790) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 118756383326216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 127557845188696) (lf 1810587) (lf 1810587)) (lf 3211577)) (node (node (lf 118209782161559) (lf 882790748243132424) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150015983770) (lf 129751768203276) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693637) (lf 135253889826864) (lf 7315693637) (lf 7315693637)) (lf 3506557)) (node (node (lf 105014031999119) (lf 1044920335768289302) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 8707836058382994440206) (lf 1630279) (lf 1630279)) (node (lf 16040935598) (lf 1071975472529522776) (lf 16040935598) (lf 16040935598)) (lf 98966247473176)))) (node (node (node (node (lf 1409392645) (lf 7895981168451274506268) (lf 1409392645) (lf 1409392645)) (node (lf 1324114369164140550) (lf 15973179502) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15705137290) (lf 1153002877057630228) (lf 15705137290) (lf 15705137290)) (node (lf 139104664330421) (lf 9445840982098098176110) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 80999653353768227677749252) (lf 95669054717996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 972886381565771846) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12617969311018801217558) (lf 130853024677926) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3195157)) (node (node (lf 46731190542357) (lf 7822284278442500816950) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 7305793433487435923464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761885) (lf 9445624768634053771300) (lf 761885) (lf 761885)) (lf 3539279)) (node (node (lf 31337759285257) (lf 747682759690207244) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091037) (lf 936857583540027404) (lf 16980091037) (lf 16980091037)) (node (lf 7986864231) (lf 9445831945212029468728) (lf 7986864231) (lf 7986864231)) (lf 6346391609265000529936))) (node (node (node (lf 1105927) (lf 7084369465202851627036) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 1130504672680280102) (lf 12416491657) (lf 12416491657)) (node (lf 1728595) (lf 9445777882225291624468) (lf 1728595) (lf 1728595)) (lf 2056427)) (node (node (lf 25840603766799) (lf 105564659515436) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 1044953871208480856) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 127555697705016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490079)) (node (node (lf 117110136316053) (lf 117660629778496) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 1062963870396416008) (lf 12953526453) (lf 12953526453)) (node (lf 193522637217880) (lf 972891879862108198) (lf 193522637217880) (lf 193522637217880)) (lf 3408225)) (node (node (lf 119309428007049) (lf 85221681004558) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292319) (lf 101164599672846) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 8707836088069808390212) (lf 1908841) (lf 1908841)) (lf 9297969740255699828752))) (node (node (node (lf 13355835527) (lf 9298122869240100470812) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 138003205521456) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 747680004737122326) (lf 64327135043605) (lf 64327135043605)) (lf 210015311806526)) (node (node (lf 783713206245908618) (lf 98967723868206) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322573461) (lf 666607514862911496) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509721) (lf 129755660517446) (lf 123709622509721) (lf 123709622509721)) (lf 3457327)) (node (node (lf 30238650327059) (lf 698136016694919176) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548443) (lf 81373255860236) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 1062957271447273520) (lf 1925349) (lf 1925349)) (lf 3162487)) (node (node (lf 103914386137229) (lf 1130512368053829652) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922744) (lf 8707691943194918322190) (lf 140750441922744) (lf 140750441922744)) (node (lf 138554371817700) (lf 9002983994349209714758) (lf 138554371817700) (lf 138554371817700)) (lf 7895909108658213191704))) (node (node (node (lf 684626317392527492) (lf 100066161770526) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 846771849111306380) (lf 114362363895876) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704470204565) (lf 11006246948) (lf 134704470204565) (lf 134704470204565)) (lf 3187075)) (node (node (lf 114358941237388) (lf 117659421818926) (lf 114358941237388) (lf 114358941237388)) (node (lf 65424767508503) (lf 134149546344456) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 140751984918616) (lf 1826971) (lf 1826971)) (lf 3522875)) (node (node (lf 100615985488007) (lf 138002669043720) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389140541) (lf 6789140486433576091660) (lf 8389140541) (lf 8389140541)) (node (lf 6778560549) (lf 1153049056546455600) (lf 6778560549) (lf 6778560549)) (lf 3408255)) (node (node (lf 999903581552459918) (lf 16845684774) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 127008023044231) (lf 82473304375316) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852679251) (lf 1071984268622545000) (lf 7852679251) (lf 7852679251)) (lf 116558433779736))))) (node (node (node (node (node (lf 1138821) (lf 6346391615862070296604) (lf 1138821) (lf 1138821)) (node (lf 1315106069726666756) (lf 16845930564) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 126458200121478) (lf 13959856148) (lf 126458200121478) (lf 126458200121478)) (node (lf 16577880275) (lf 1099008065410072684) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 116558836432926) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763625100) (lf 1130533261996294212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002017000365523092) (lf 118758262374436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3416479)) (node (node (lf 10134659219) (lf 7822239241346715402292) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 936839991085285384) (lf 105015777091735) (lf 105015777091735)) (node (lf 1663131) (lf 140753058660456) (lf 1663131) (lf 1663131)) (lf 3522881)) (node (node (lf 7896026205551489900690) (lf 1071941932593037320) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389107757) (lf 9445480640251838119948) (lf 8389107757) (lf 8389107757)) (node (lf 16443613413) (lf 9002893914660080746552) (lf 16443613413) (lf 16443613413)) (lf 7084234350616960499728))) (node (node (node (lf 4630814725) (lf 6715398554930970476572) (lf 4630814725) (lf 4630814725)) (node (lf 12282290311) (lf 17181925504) (lf 12282290311) (lf 12282290311)) (node (lf 182526178525196) (lf 7969876226739257507860) (lf 182526178525196) (lf 182526178525196)) (lf 1135041811574325428)) (node (node (lf 95117487743109) (lf 7822230229749414133804) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416622125) (lf 1130534361642156102) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610110881943) (lf 1703984) (lf 122610110881943) (lf 122610110881943)) (lf 3424537)) (node (node (lf 86321931657363) (lf 116560447045686) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558581) (lf 9002893888271801679880) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353237) (lf 882796790993518630) (lf 16980353237) (lf 16980353237)) (lf 3359063)) (node (node (lf 10330573028832560988180) (lf 138002669076492) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 532543) (lf 1062963870664851468) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 9002902928456405270596) (lf 16040927463) (lf 16040927463)) (lf 6641602564839673528336))) (node (node (node (lf 1543626759) (lf 9297978754052024352796) (lf 1543626759) (lf 1543626759)) (node (lf 127555698213028) (lf 138002669289510) (lf 127555698213028) (lf 127555698213028)) (node (lf 16309199059) (lf 10066722838) (lf 16309199059) (lf 16309199059)) (lf 14020088509751603462204)) (node (node (lf 81604190059559036492267526) (lf 116559775957036) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 29140480991253) (lf 1153059507812696152) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401685) (lf 13960249412) (lf 5973401685) (lf 5973401685)) (lf 3260709)) (node (node (lf 6641530511650192507012) (lf 1736788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516157) (lf 8560262102494514708488) (lf 516157) (lf 516157)) (node (lf 141302345474265) (lf 1153035864957255718) (lf 141302345474265) (lf 141302345474265)) (lf 3195235)) (node (node (lf 972878684850667656) (lf 1130522263255973902) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11806208975238779568176) (lf 127552879132686) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906726091) (lf 9445804930211334963268) (lf 15906726091) (lf 15906726091)) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 6641602572536254922782) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 1130511270958104632) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 114359276011542) (lf 119311307530389) (lf 119311307530389)) (lf 8658067521)) (node (node (lf 26939175854093) (lf 100067235512366) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 7305586267904576503816) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866687640) (lf 14497218648) (lf 123159866687640) (lf 123159866687640)) (lf 3244337)) (node (node (lf 100615582834835) (lf 738675560167014408) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 9395634188) (lf 2056383) (lf 2056383)) (node (lf 133056612319460) (lf 972886377069330480) (lf 133056612319460) (lf 133056612319460)) (lf 3449251)) (node (node (lf 990895282651873420) (lf 738675561106538518) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6778691653) (lf 8781541969884674048014) (lf 6778691653) (lf 6778691653)) (node (lf 1957999) (lf 9445777909713082318918) (lf 1957999) (lf 1957999)) (lf 94568200896536)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 1704091) (lf 15369347237) (lf 15369347237)) (node (lf 7047159879) (lf 134150351650836) (lf 7047159879) (lf 7047159879)) (node (lf 68727329169461) (lf 1153056758496755830) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7453250302387237781643) (lf 1294366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 1130537660042870852) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254343) (lf 140748495257636) (lf 65426915254343) (lf 65426915254343)) (lf 3547567)) (node (node (lf 14161207443) (lf 105565196386356) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 972852292208689160) (lf 135802102669463) (lf 135802102669463)) (node (lf 794717) (lf 135255903092846) (lf 794717) (lf 794717)) (lf 3440973)) (node (node (lf 1253401) (lf 698136016963354636) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 1107962482066325516) (lf 12953559197) (lf 12953559197)) (node (lf 16443547813) (lf 972891881070067768) (lf 16443547813) (lf 16443547813)) (lf 6346382602065745772560))) (node (node (node (lf 13221568645) (lf 95667980976156) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 891802896575283236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 22414934030) (lf 8560181044298291658772) (lf 22414934030) (lf 22414934030)) (lf 135805928259798)) (node (node (lf 702640716170477700) (lf 7084369473998944649260) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369129474381430828) (lf 138003206504536) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135804116164807) (lf 15972810800) (lf 135804116164807) (lf 135804116164807)) (lf 3473693)) (node (node (lf 117108525670547) (lf 1490998) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405154423445291032) (lf 8560181037701221892104) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101321375) (lf 936849888703348774) (lf 15101321375) (lf 15101321375)) (lf 3211609)) (node (node (lf 119307280507029) (lf 1130533258238197772) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 82472901722126) (lf 4228243487) (lf 4228243487)) (node (lf 16577847527) (lf 1044949475913433156) (lf 16577847527) (lf 16577847527)) (lf 94567664025616))) (node (node (node (lf 4765048839) (lf 105563585773596) (lf 4765048839) (lf 4765048839)) (node (lf 127555698196616) (lf 1130537658029604902) (lf 127555698196616) (lf 127555698196616)) (node (lf 1089988771796639890) (lf 13959872534) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9445872513900345131228)) (node (node (lf 96216999387271) (lf 123156845821996) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 1130538762775740532) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288981) (lf 130855037943876) (lf 6510288981) (lf 6510288981)) (lf 3227943)) (node (node (lf 7822230220957683957892) (lf 1753174) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516123) (lf 8707908112678497615880) (lf 516123) (lf 516123)) (node (lf 1013431976714764496) (lf 9445840942515679576102) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211625)) (node (node (lf 1286299) (lf 1130534357884059662) (lf 1286299) (lf 1286299)) (node (lf 11806492703664705568816) (lf 140747018862606) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9224444023324234301610) (lf 1062963874557165638) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 94568603549726) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421238059478307651596) (lf 1130531062167699512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134705007239381) (lf 936849887629606934) (lf 134705007239381) (lf 134705007239381)) (lf 17249042656)) (node (node (lf 1225005488064806924) (lf 7896071250339426730030) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9002857885867424759956) (lf 107761266884616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 16376266868) (lf 1810643) (lf 1810643)) (lf 3408183)) (node (node (lf 118208171548823) (lf 85221278351368) (lf 118208171548823) (lf 118208171548823)) (node (lf 1400987) (lf 13959790604) (lf 1400987) (lf 1400987)) (node (lf 7047258181) (lf 129756331606064) (lf 7047258181) (lf 7047258181)) (lf 3391869)) (node (node (lf 1288063580369010710) (lf 1130511268676403222) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 15302434948) (lf 1071971070053826574) (lf 15302434948) (lf 15302434948)) (node (lf 16040935654) (lf 9076897071433748742214) (lf 16040935654) (lf 16040935654)) (lf 95667712540696)))) (node (node (node (node (lf 1409359877) (lf 6715389547731715719196) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 15570526312) (lf 1368103) (lf 1368103)) (node (lf 5973254153) (lf 828743699055116308) (lf 5973254153) (lf 5973254153)) (node (lf 139104664576181) (lf 9076870059731589120088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946296333) (lf 6715398563727063498796) (lf 1946296333) (lf 1946296333)) (node (lf 105015105872015) (lf 1153059506470518852) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426781003799) (lf 108862791794726) (lf 65426781003799) (lf 65426781003799)) (lf 3244301)) (node (node (lf 15944596496403) (lf 117659824472116) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 1107960283043069960) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 1098968476816900132) (lf 8389369941) (lf 8389369941)) (lf 3359055)) (node (node (lf 31337759301641) (lf 16845471756) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091061) (lf 7969876222341210996748) (lf 16980091061) (lf 16980091061)) (node (lf 7986815079) (lf 1098992670636671032) (lf 7986815079) (lf 7986815079)) (lf 7084252365015470014480))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 1062939682415673380) (lf 12416508041) (lf 12416508041)) (node (lf 15034097808) (lf 1098992668220751892) (lf 15034097808) (lf 15034097808)) (lf 135805122822326)) (node (node (lf 774704907479523460) (lf 100067101294636) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3691421747) (lf 138004682899566) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 108863999754296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408159)) (node (node (lf 117108525703317) (lf 116561118134336) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526455) (lf 9445624753240890982408) (lf 12953526455) (lf 12953526455)) (node (lf 193520556802136) (lf 9002893904764476096550) (lf 193520556802136) (lf 193520556802136)) (lf 3539291)) (node (node (lf 101715094446217) (lf 10403037198) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 90169483231246) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 1107999870696734788) (lf 16577781927) (lf 16577781927)) (lf 6715425569931664982032))) (node (node (node (lf 13355786375) (lf 116558702215196) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 108862053597232) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610181) (lf 130851950936086) (lf 64327403610181) (lf 64327403610181)) (lf 9335178535360133824700)) (node (node (lf 6420178585566483398790) (lf 138550008840236) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 78074452492296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210438565912) (lf 13960265798) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326251)) (node (node (lf 30238650343447) (lf 138553498501216) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564861) (lf 78074720927756) (lf 1564861) (lf 1564861)) (node (lf 1153045214430691536) (lf 891820483057057840) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3178869)) (node (node (lf 10478164998020038606868) (lf 137998641790996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231151800) (lf 1071934784022118414) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389500973) (lf 1153035867104739398) (lf 8389500973) (lf 8389500973)) (lf 138548129792016))) (node (node (node (lf 9731907717) (lf 9297942726354516951070) (lf 9731907717) (lf 9731907717)) (node (lf 103915460010125) (lf 1153059505665212472) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704738771093) (lf 1153035863883513878) (lf 134704738771093) (lf 134704738771093)) (lf 17248813248)) (node (node (lf 114908697043081) (lf 116559910174766) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 127552476479496) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 129756868477016) (lf 1827027) (lf 1827027)) (lf 3359035)) (node (node (lf 100615985488019) (lf 891797947497889800) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 134149814779916) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 140751448047664) (lf 7315693605) (lf 7315693605)) (lf 3539325)) (node (node (lf 855771350710796430) (lf 1130534358420930582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 712775) (lf 9445777878926756741134) (lf 712775) (lf 712775)) (node (lf 16040902830) (lf 1098997070293794904) (lf 16040902830) (lf 16040902830)) (lf 100065759117336)))) (node (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 16510050422) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7315628101) (lf 7305739396888977145876) (lf 7315628101) (lf 7315628101)) (lf 1135041812513980628)) (node (node (lf 86321394720907) (lf 95669054717996) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 1130522267014070342) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104419557713788950) (lf 135251071254566) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3277077)) (node (node (lf 46732801155093) (lf 105565330604086) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 936856483759947784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369885) (lf 8707836070477622345764) (lf 8389369885) (lf 8389369885)) (lf 3162451)) (node (node (lf 48929945329673) (lf 828747552983023628) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 7969885229540465754124) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 936857587298123844) (lf 7449927751) (lf 7449927751)) (lf 6641539514444890226704))) (node (node (node (lf 1006706695) (lf 7822239228152575868956) (lf 1006706695) (lf 1006706695)) (node (lf 15637880997) (lf 882796796832153638) (lf 15637880997) (lf 15637880997)) (node (lf 5839167571) (lf 8781713109969049321492) (lf 5839167571) (lf 5839167571)) (lf 2072701)) (node (node (lf 2080514063) (lf 105564659515436) (lf 2080514063) (lf 2080514063)) (node (lf 16308953267) (lf 1130531064315183192) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 129754720993336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522847)) (node (node (lf 99516339626117) (lf 1572928) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703129) (lf 1071971069651173384) (lf 106115288703129) (lf 106115288703129)) (node (lf 123710025179345) (lf 1062963872409681958) (lf 123710025179345) (lf 123710025179345)) (lf 3490145)) (node (node (lf 828746454143238280) (lf 882790748645785614) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226783) (lf 107761669537806) (lf 12819226783) (lf 12819226783)) (node (lf 197919140266084) (lf 9002983993249698086980) (lf 197919140266084) (lf 197919140266084)) (lf 7822239221555506102288))) (node (node (node (lf 11208417415) (lf 1277980) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981860438154) (lf 127553751547952) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 102762974726248130400632900) (lf 7305658333195195957270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 210015311740990)) (node (node (lf 783713206245908614) (lf 9297969756748374245422) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103916265447589) (lf 936830095480487944) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622493337) (lf 130855172161606) (lf 123709622493337) (lf 123709622493337)) (lf 3506479)) (node (node (lf 47832447049751) (lf 698139315229851656) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 82472767504396) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 1098986069003108400) (lf 1990885) (lf 1990885)) (lf 3211639)) (node (node (lf 121506572181645) (lf 114359612375060) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441906360) (lf 9445561706144642564110) (lf 140750441906360) (lf 140750441906360)) (node (lf 1135037413930598572) (lf 9076770970644182138950) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 85772107743256))) (node (node (node (lf 1138699) (lf 100066161770526) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 138002669535300) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406084) (lf 101166076067876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195139)) (node (node (lf 114358941237384) (lf 1425454) (lf 114358941237384) (lf 114358941237384)) (node (lf 65424633159703) (lf 135249057988616) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 129757942218856) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 118208171532423) (lf 972862740790706184) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 7231862344203410636812) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 1153052355081388080) (lf 15906709733) (lf 15906709733)) (lf 3441023)) (node (node (lf 8191210140077751713934) (lf 1269808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15436792007) (lf 675621311187435540) (lf 15436792007) (lf 15436792007)) (node (lf 7986896979) (lf 1099005866386817128) (lf 7986896979) (lf 7986896979)) (lf 117657945423896))))) (node (node (node (node (node (lf 1204357) (lf 6715326497336932417564) (lf 1204357) (lf 1204357)) (node (lf 1315106070263537668) (lf 13288824902) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 5973270597) (lf 118757188632596) (lf 5973270597) (lf 5973270597)) (node (lf 16577880243) (lf 1108016364176457838) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 116558836432926) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 1071964473856475204) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 129753378816036) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3449251)) (node (node (lf 12013707411) (lf 100067638165556) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 882780298319101960) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956932425629850) (lf 130857722298476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 1130534357481406472) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107741) (lf 882782497342357516) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 936857586492817464) (lf 15906676933) (lf 15906676933)) (lf 83572547584016))) (node (node (node (lf 9463472261) (lf 7084333436405832597532) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 828752501791981604) (lf 15503515783) (lf 15503515783)) (node (lf 182526178721804) (lf 8560172037099036901396) (lf 182526178721804) (lf 182526178721804)) (lf 2023543)) (node (node (lf 95118293082253) (lf 7896017206044386557996) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365777) (lf 1130537660177088582) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804250415303) (lf 14496235568) (lf 135804250415303) (lf 135804250415303)) (lf 3375389)) (node (node (lf 99516071190675) (lf 117659958689846) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813337) (lf 9445615746041636225032) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803997) (lf 114360349753382) (lf 14832803997) (lf 14832803997)) (lf 3424599)) (node (node (lf 10330573028832560971784) (lf 972862741059141644) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228309039) (lf 8560262104693537964044) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 9076689904751377694788) (lf 16577798375) (lf 16577798375)) (lf 7084324422609508073488))) (node (node (node (lf 2617368583) (lf 7822284264148849655836) (lf 2617368583) (lf 2617368583)) (node (lf 127554490237064) (lf 1130522264866586662) (lf 127554490237064) (lf 127554490237064)) (node (lf 14295916691) (lf 101165136543766) (lf 14295916691) (lf 14295916691)) (lf 141304224719085)) (node (node (lf 87420906365067) (lf 9298113870836938735660) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 1071986461069115419) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106603545) (lf 118760409858116) (lf 48934106603545) (lf 48934106603545)) (lf 3309861)) (node (node (lf 7822122132367603810436) (lf 138552693194836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499763) (lf 8707836055084459556872) (lf 499763) (lf 499763)) (node (lf 141302345474257) (lf 8707836071577133973542) (lf 141302345474257) (lf 141302345474257)) (lf 3309923)) (node (node (lf 972878684850651272) (lf 1044920335231418382) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 96718788228421268288241712) (lf 130851414065166) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906726059) (lf 9445831951809099235396) (lf 15906726059) (lf 15906726059)) (lf 105562780467216))) (node (node (node (lf 1677795335) (lf 6715389548831227346974) (lf 1677795335) (lf 1677795335)) (node (lf 59926672416805) (lf 891813891691561016) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470319301) (lf 972859988790083606) (lf 134704470319301) (lf 134704470319301)) (lf 8657838145)) (node (node (lf 26939175854089) (lf 100067235512366) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 90169080578056) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866671256) (lf 15570960488) (lf 123159866671256) (lf 123159866671256)) (lf 3309873)) (node (node (lf 118207768879251) (lf 1130493675550572552) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 101164465455116) (lf 1466539) (lf 1466539)) (node (lf 1876069) (lf 1044943972181000240) (lf 1876069) (lf 1876069)) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 1130494776001740822) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5704818693) (lf 9445624756539425865742) (lf 5704818693) (lf 5704818693)) (node (lf 909419) (lf 8781713137456840015942) (lf 909419) (lf 909419)) (lf 6641611576436974796824)))) (node (node (node (node (lf 80273610948740) (lf 9297870667660967264284) (lf 80273610948740) (lf 80273610948740)) (node (lf 12148056197) (lf 2056400) (lf 12148056197) (lf 12148056197)) (node (lf 5973270537) (lf 135249863294996) (lf 5973270537) (lf 5973270537)) (node (lf 13724936101522781798484) (lf 8707908156658962727000) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1155085) (lf 138549069316126) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 1107993270875504708) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 11140464678) (lf 48934106488855) (lf 48934106488855)) (lf 3178761)) (node (node (lf 14161436819) (lf 7896161325630509187124) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 1044909887320358920) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 140753461313646) (lf 8389402717) (lf 8389402717)) (lf 3457357)) (node (node (lf 13745439023113) (lf 698139315498287116) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980123837) (lf 1152998479011119116) (lf 16980123837) (lf 16980123837)) (node (lf 15369543845) (lf 1044949475108126776) (lf 15369543845) (lf 15369543845)) (lf 6420169578360718196752))) (node (node (node (lf 10000375941) (lf 95667980976156) (lf 10000375941) (lf 10000375941)) (node (lf 12416508069) (lf 1130512369127571492) (lf 12416508069) (lf 12416508069)) (node (lf 22415261710) (lf 9445624759837960749076) (lf 22415261710) (lf 22415261710)) (lf 135805928259766)) (node (node (lf 774698310208405636) (lf 7822239236948668891180) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369121227842879504) (lf 138004280246376) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 118211661586583) (lf 16509747248) (lf 118211661586583) (lf 118211661586583)) (lf 3490077)) (node (node (lf 117110136283283) (lf 138550679928886) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 8707754990291166740488) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 8707691956389057855526) (lf 14967038111) (lf 14967038111)) (lf 3359067)) (node (node (lf 101715094462601) (lf 1098963530625744908) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 936831195394785294) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 1062963874422947908) (lf 16040911047) (lf 16040911047)) (lf 7822203192758487072784))) (node (node (node (lf 9597689991) (lf 9298023790048298139676) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 138001057775664) (lf 3154485291) (lf 3154485291)) (node (lf 1744981) (lf 118757322850326) (lf 1744981) (lf 1744981)) (lf 9445872513900345131196)) (node (node (lf 96217938927759) (lf 123156845821996) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538661720085) (lf 76974940848136) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287332377) (lf 134153572876356) (lf 53332287332377) (lf 53332287332377)) (lf 3260711)) (node (node (lf 7822230220957885309060) (lf 138552827412566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417835) (lf 9076842994153359736840) (lf 417835) (lf 417835)) (node (lf 1153045214564942040) (lf 114361557778480) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342697)) (node (node (lf 1302683) (lf 10403086356) (lf 1302683) (lf 1302683)) (node (lf 141300197744825) (lf 936839991487938574) (lf 141300197744825) (lf 141300197744825)) (node (lf 1941613) (lf 1071971073811923014) (lf 1941613) (lf 1941613)) (lf 123154966773776))) (node (node (node (lf 9731907719) (lf 6641611579735509680158) (lf 9731907719) (lf 9731907719)) (node (lf 90673421238057828838834188) (lf 1130534360702631992) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510599237781) (lf 9076626829067826954262) (lf 121510599237781) (lf 121510599237781)) (lf 17249042624)) (node (node (lf 79724190736521) (lf 105564793733166) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 108860778528776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 16510484598) (lf 1810635) (lf 1810635)) (lf 3424567)) (node (node (lf 100615582834823) (lf 137997836484616) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056363) (lf 118756651761676) (lf 2056363) (lf 2056363)) (node (lf 7047258149) (lf 130855843250224) (lf 7047258149) (lf 7047258149)) (lf 3416479)) (node (node (lf 1288063580369010702) (lf 891797948437413910) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 125358554259588) (lf 1107999867072856078) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407344877742) (lf 9445831952908610863174) (lf 131407344877742) (lf 131407344877742)) (lf 95667712540696)))) (node (node (node (node (lf 2483101701) (lf 7084324429206577840156) (lf 2483101701) (lf 2483101701)) (node (lf 1324087980348203014) (lf 16846225512) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 7046995977) (lf 882786895388868628) (lf 7046995977) (lf 7046995977)) (node (lf 139104664461525) (lf 9445804950002544263272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3020038157) (lf 7084333445201925619756) (lf 3020038157) (lf 3020038157)) (node (lf 131403384938639) (lf 114362498113606) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 13960003622) (lf 65426780905495) (lf 65426780905495)) (lf 3162383)) (node (node (lf 29139004465171) (lf 1474612) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 1152996279987863560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 8707691955289546227748) (lf 6241820701) (lf 6241820701)) (lf 3408207)) (node (node (lf 48929945346057) (lf 738675560435449868) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 8560172032700990390284) (lf 12684992669) (lf 12684992669)) (node (lf 7047274567) (lf 1107999869891428408) (lf 7047274567) (lf 7047274567)) (lf 85771570872336))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (node (lf 15637880999) (lf 1130533259848810532) (lf 15637880999) (lf 15637880999)) (node (lf 15034097808) (lf 1153035863749296148) (lf 15034097808) (lf 15034097808)) (lf 2072827)) (node (node (lf 1171471) (lf 7822284272944942678060) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 134154378502260) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 13960151096) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3440927)) (node (node (lf 99516071190661) (lf 116561118134336) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 972891877848842248) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585337444088905816) (lf 936857585284857894) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3318163)) (node (node (lf 119307280490633) (lf 16845488142) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575583) (lf 91268994875406) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 1153035866970521668) (lf 15503777959) (lf 15503777959)) (lf 7084360451406527102992))) (node (node (node (lf 10134610055) (lf 117658213859356) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 138001997414448) (lf 15772000427) (lf 15772000427)) (node (lf 48933972254741) (lf 135249997512726) (lf 48933972254741) (lf 48933972254741)) (lf 8658018415)) (node (node (lf 711647915559436422) (lf 6715425586424339398702) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740197) (lf 639585917098639368) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509781) (lf 118760544075846) (lf 123709622509781) (lf 123709622509781)) (lf 3457325)) (node (node (lf 47830836387863) (lf 2064508) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548467) (lf 9002650696090946486284) (lf 1548467) (lf 1548467)) (node (lf 1594336947366314084) (lf 114362363183152) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3195253)) (node (node (lf 10478164998020038606860) (lf 882790749048438804) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1153027620231151800) (lf 1152999578522746894) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104127639725) (lf 8560262136579375169606) (lf 139104127639725) (lf 139104127639725)) (lf 6420169582758764707864))) (node (node (node (lf 10268778629) (lf 98966650126366) (lf 10268778629) (lf 10268778629)) (node (lf 130304812884133) (lf 891820488761327684) (lf 130304812884133) (lf 130304812884133)) (node (lf 134705007206597) (lf 9076870023447705403414) (lf 134705007206597) (lf 134705007206597)) (lf 141304157438144)) (node (node (lf 79724123619464) (lf 116559910174766) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772698647) (lf 129751499767816) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 130856380121176) (lf 1827019) (lf 1827019)) (lf 3391803)) (node (node (lf 118208171532435) (lf 1130512367248523272) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 135249326424076) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 1044953867785797680) (lf 7852564549) (lf 7852564549)) (lf 3359103)) (node (node (lf 999886538786652302) (lf 11007123492) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 843847) (lf 9076870019049658892302) (lf 843847) (lf 843847)) (node (lf 1990771) (lf 1108004269548552280) (lf 1990771) (lf 1990771)) (lf 105563317338136)))) (node (node (node (node (lf 4630618117) (lf 94568469331996) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 16846340214) (lf 12282355879) (lf 12282355879)) (node (lf 7315431437) (lf 8781478922788425629716) (lf 7315431437) (lf 7315431437)) (lf 1135041812513980596)) (node (node (lf 95117487743115) (lf 9297942734051098345516) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 1044943975603830854) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 140748629475366) (lf 119311441748167) (lf 119311441748167)) (lf 3162391)) (node (node (lf 46732801187861) (lf 105565330604086) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 7969876220142187741192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 9445777891021384646692) (lf 15101305045) (lf 15101305045)) (lf 3293523)) (node (node (lf 48932092846101) (lf 882790748511567884) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592311) (lf 8560181039900245147660) (lf 4362592311) (lf 4362592311)) (node (lf 7449927719) (lf 7969885260326791331908) (lf 7449927719) (lf 7449927719)) (lf 7084261372214724771856))) (node (node (node (lf 1543577607) (lf 7896026204447548293148) (lf 1543577607) (lf 1543577607)) (node (lf 15637717129) (lf 1130511269750145062) (lf 15637717129) (lf 15637717129)) (node (lf 7718215763) (lf 9003083046053221351444) (lf 7718215763) (lf 7718215763)) (lf 70926889558125)) (node (node (lf 3154255887) (lf 9298023798844391161900) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177462849682) (lf 1130533263338471512) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798001593970114710) (lf 135252279214136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178789)) (node (node (lf 117108525670533) (lf 138551351017536) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622745) (lf 1098992667415445512) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490649) (lf 1071971071664439334) (lf 141302345490649) (lf 141302345490649)) (lf 3514795)) (node (node (lf 972861642219094152) (lf 891797947900542990) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864796144030826654) (lf 108861181181966) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638249700) (lf 8781713136357328388164) (lf 15638249700) (lf 15638249700)) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 138548935098396) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 130852286480432) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 936839992024809494) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 210014640652350)) (node (node (lf 783713206178758790) (lf 7084369475098456277038) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 82472499068936) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159866687700) (lf 134153707094086) (lf 123159866687700) (lf 123159866687700)) (lf 3522863)) (node (node (lf 84023517438318590189256710) (lf 698140414741495816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564851) (lf 7969669056758351577100) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 1107993268392067120) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 846763051944411276) (lf 1044920335634071572) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 936856484162600974) (lf 1613893) (lf 1613893)) (node (lf 130307833233580) (lf 9445705852119044259910) (lf 130307833233580) (lf 130307833233580)) (lf 6420178589958019465240))) (node (node (node (lf 1006739467) (lf 9297978755151535980574) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 972885282054144068) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117540287063797563540) (lf 107763145932836) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3219847)) (node (node (lf 114358941221000) (lf 138550143057966) (lf 114358941221000) (lf 114358941221000)) (node (lf 93694038668630720082395158) (lf 140746616209416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 130857453863016) (lf 2056403) (lf 2056403)) (lf 3375425)) (node (node (lf 118209782210711) (lf 1130522262853320712) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 9002749775282748817420) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 1153056753127964720) (lf 16443580645) (lf 16443580645)) (lf 3473791)) (node (node (lf 1351717) (lf 2056240) (lf 1351717) (lf 1351717)) (node (lf 14362927238) (lf 91269397528596) (lf 14362927238) (lf 14362927238)) (node (lf 16577896691) (lf 1108013065641574504) (lf 16577896691) (lf 16577896691)) (lf 117657945423896))))))
set_option maxRecDepth 524288 in
private def p26349 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2637086c89f0b0d6414c469f8ece1a7a7c1c2f704353e0601983ec85bf0b9423a862285b30b7c16c83729eff04040b04f7d8b523ae27bdc30306e53de625685069da3169c76847698c060dca3b1c6fd0ec51d163b487450aad1d6e3b3875a9eef0104787c5a11e1d3dd62e185de897b12f42ed4f738d521ad27b8c25b06e53dbe0ed814c9edb168417e821a9ed715fc3114f69806e0fba7b3c5a304353d9614482188e9f1d3c36946f185ee0b343788f509ec7000c2c5847107dd1296001800b08ea0b940a544a1894a12842834f618516086225ec5630c3912ee25d84f509793d7e0308ea89ebb110c25c4f5b8b1611c43b64f5985fa3d423a7c6fd0e9e16f2349c7370d250c7e2d9805508050c7618e835f063d3d5e01380ef1e553d56003800303013d4e00181829ea31664024821a9e9f04040c882f70436058436786a18ea21a82179c05b08010bbe179835705dd3d3628f852b0a993d2e0b6852f09713d2609a852709013d1e25383fc997316042df4189831230040ce8cb88313066c0d08c06830b062400581848c4b344c64682d1182112761d1849c833306646038cb90322313a0ccc625180206645fd4625833e064c6234621820a05122f1c6250aba18822f0c5e30ab617827a2c519012e3b8c2ea826d0daf1dc43a986d69e8719bc2a946d98e0e1b627a0c58f04253cfe23485069e7b020c0554f3b8bfe187a0fdc35b06aa14b40fd4f3987760ef41164f3787720c5a79ac105030517be2ac855b0bdd1b6e36d82909e67007413582049e6304140a54f2f82820bb2796c08301a93cae04180ae9e5318dc33846359cf2188a318c6310ac218d272dc1cf1cb6141a78fc12d1e3d3c9e2da822c9e4b17ac3f64555876a3a6a2a9c55509d6154a37dc78306a61c1c37d4f2386021df4377c7650ddd3c862c583f10a4e11ec7104f1f8a4e388278ec30d096d07960e681e49e3714b42a64f19810602b278bc1d3039a02b23abc7690ead3c5604180d69e270b640a24f1184aa003a787c2f904353c361da83d28eb31b143a887589e170adc1b94f0986b60db413d4f078b621592782c5f30d1d3c0e08684a108993c0611d827a8ebf11843b646c18d821da434846e58ebe1b9277fc5f30e951b863b386e09dfb002c00680d69df7094c14c47238eca1c8a3b6c02d07dd0f1e1d083c68d0b1db43428ef98e7614da77bc05100f517c614c85f09deb16942df4ef38c7218042834ef1859215bc01082068de30cb436487670de13bbe5b680e517813bb630d86509dd704140a340b58a1a108a058c0b1000a02d2723c3bb1c8d127624e85369dd3072c1d4815503d93b9e0e583ad018607ba766c3a11d993b9630b86130ac93b8e1c285d50c853b861bd850f1dbf14e424ec3cb07bb1cf439f870283f3073c0fc414f893a1a1c35b41498292001c0a743db87ba0d541ed467f806e0faa33ec0010cfe19f276ec5c908353b6e04380ae8967017c2594ed98a723b5e32e8e998eee1ce2352c7650d4912ce2598e989dab16041f44ed38ade0812768c4a7080511de23384770a0d0af615e83729d9f0adc18c4ecd86f60f2a379cebf0de53b2e00681829d93388c04b881e9d8f00e40074ec58b0e0fa2761c58707e12736129827a8d371da434d49cb939a272c2834ec18b1e00e41f64ebf8ed21b0275ec4a907fd3aee2d484009d7312a42014eb7820e0dca75ac03505ce052a046c1d301193ace04480d69d630b344884eaf8b6e0a6a751c20b001d1a3635e85390d1a1d02359cea30d653ab62f2829e885b10b4720c6890d711c6672087189d57170c2f64ea98b6e1002753c10b030138962918e249d4b0e5c0f14ea38ef21ce2750c13f025a003a74fc1290272003a74ec5630c3d3a6e129829e83c7149c0f14e998b66101274bc5b708093a562db822c9d270e341ec46958ebe1a52745c1cd1d151c563bc87148d3b1d4434e4e918bfe1872747c521072a194e31b86528e4b1de43924e8d8d521cea344c6890e311ca671c873a8e4f1cfc39446878d0e1c9a741c1cd1d053a2e1c681e49d130e2c7324e878dd61d943554e838a523a0a742c1cf03a6035a741c39b03c93a06129829a9cff169c2df4e7d8afe187c2b085be9cf715643174e798ac2158c2f64e778ab2156c2f64e758d161dca739c08f0b9e3992738c5ad0c5d39be3bb876a9cdb0e2c1e94e6b86820f4a734c33d1c59399e19083670545399612982809cc70d6414d4e519ca20f22730c6890d3203b272fc7010d531dbc3544e5d84120e4413d4e5b821a07e2374c76f0dd1396621e849c9caf0adc72ac25307220dca729c1c90a3a0752728ce390e01393e1c981331c41393619c81c49c9714743204e498276071a723c1cf02d607e2722c57f0b7d390e2c583ee8beb1afc2f9c7670d9103762f9855f0be9036e06d800901b91d0e3c183c70e0b1a3438246df8d1a1b7a33dc67b0e86155a36dc6db0cb939063a9877e8db71dfc3a986da9c7f04140074e3d839e07ea71dc443090138e63b7876c9c6f1bfc71ac7790d6538ce3c086bb8e7e1aea3bbc7790eed38c61ab83189c5f0cec716c38907a538ae129839104f938a61e58e278eee1de437f4e25872e0792345c68b0d5d388e04c80950f59078e0e6813503c538860e681e29c3f0724288837903a938760e583a303d90f36194839f079917362e6836d0a0d) (q (ReplayFast.packedGroup 6 0x1bee37d865e9fab23f44e4c5eb07ea37aa37ec3b507b11b661da829e898b118c283449987ea18a4262843d093110962918fd484db09b44ab434f8c52196a136c8d1122e0e142ea85190bc209b4838834f0c8a1dc43878353884e026442e434f8c1621741c285d50a32026421387130e1e1ac43b881d91dc6046433089451006147c26e854f09ea1092163c4f508f909b61c285d50a32148c1c681e5011e03c421387130e1e1bf436c87710c8a3b8c33083d9073a0ed406e826d069e0b1c137426d91fa093c1a9826d158e0a344e450658a564192212c47d09020f7c0899067084941c6289837d20e2175430686450ee21c3c839c3e1084141c6289885f07c202648379063084541be1be85130132047c0ec506d819e1d42835c4dd0a3e153a834c34107b5419e83181d8a0cb135c2a746df8dbe1c6a831c70f0d591c9e3938780a0c316cc7cb505f8dfa1dca82dc3b3066a416a82ec41b0a0d416e1ed83d30cc219ac1c5838d12ae234442e90598a321754771809920af1dc43878426a0ab029c0f246a38d521a8a829c33507a5414613d82570bb5413e240847d206700dc3b74e2d806a40ca197c3b3065e38b2826c33507b5412e2ea8956a0930544313831aa08f087c14c50458baa146477187710e1e109c210809907c2214a821c0c311fd41062918e8a98bb030c47e4b038a460792572c05f07fd2b8634c86b880973174572804d00962b82572cc5d160601245724c5d807e01040218c5ca07f15ec805503d83523cd2196d01105960cb281dc03d01ce01aa81cc02f029a07340ee85069c7f015c71f50378b46086281ac107057d3ad623a8eb49f23015c7c8818aa06704240a2503180b63ee2817c58f1f0140b62b18622a0570e341e942c980be12e2100c2c9040140a62bc82d100d61b0410350278a5e38f2301c603057d3dbe0178f6ea04b00cc1f550238ade402a80ec58f203940862b1855b0c45407e2548e96a03b00e41f744a38946127c28341238246081a80dc4730cfd40662c08f8088f700dc23d471d8e1e1c727b0c59f1ec1405e1908342a02b018475d501185964042809c05f1d7540462bc82068de70adc18d469d8b520bca196c6f30659048e34e8122a01f03cc7d7807a9def06c477b500d808e17d47b2500b803a0994102500980460b241034f8380923e0a803c4a91f95401627584b8a00704ec71d500182ce04427ffc3b51c5d3ff627a854c9ff701342d18f609ff3011c14485990dc11b161c583d306c20a0234ec69d0d893fde12f8f568ddb1bb418047cf8f9a1f3c7fac4c30f91183e237860e9fe70cdc1e9408584e6171c0424ff18a6e1bdc39d4fef856e0ba27f6c4c90f993fae12d85649fd304440074fe7892218aa12ec55f0bb50216042825c9fcb0edc1ec4fe390063f86264894c9fbf13d423f4fdd8a4219327edc35903c93e9e0248fa69fb304bc0884fd786aa0c827eac38d1c413f4e1db81f49fa30ae40884fcf8b4e3e2a7e6c52d03ed11ee23d8e429f9701541ff4fa380aa1d1a7c4c02d1e8b16041f64f13945a28bc2834e678772399a76ec0871db93bb60238fa29dc316bc20147798e9616f2161c57d0b7d098e13182c30d011dbe2c383ec8ecf027400747659cee3bd23b0ce791f611d4e1dd87518a5a38f23a4c52303c11d1e2d484028e7f19a4770473d870a3d122e6c63b0b991cde01e8fa28e6b01047b24733809a3e22398c1071e251c1e31b8eec83ab07240ea41ef839607ba0ebc1c903ad07660e481d883e3072c0f841ed839607b20f5c1cb03d51af638386bc8d631c1c35847118e7e1cf237ec73f0e21094637e82508dab1cdc36a46838e6e1a0a387c7530e1d1a663a986988dd71d9437546f78ede1bda340c76f0d011c2e3b7870a8df31de437c472f8ea21d82220c767088119e63b386788aaf1d242ab471f8e8e155a274c73509d11c7639984e88df31cbc27446f78e6213a2220c71d08811b5638f844086a71be41a946818dee0d4a128c6d504a1000634080008cf319e400046838d0600027c3c1cd1f0d3f262d783fc894b06e42524f4d89ae3d327b3c04d1ecd3cce2ba8f329cdb0ed47364ebd80be3af275cc05f1d7138960e68e248223074408841df839a077a0f0c1cd03c1079e0e681e68ca318dc328464f8c6e193a326c6370c9907de0e781f683fb073c0fe41f5839e07d232ac6370ca9392e1c38e4a9d2b018474a4fc786ce0d8418c4fc5888612d27e1c163001d0a16063800e84ff09fc1ac82849f8316cc2004fbf8cfa1d327dec00d01553eee02a8fb98b5e100218fc4a7063d3ede2e185da9f6b161c7c04e578772395a357c6af06a61cfc37c46d38dfa1b4a7d9c4ed09693ec62d6862c9f5f001406c4f478b663d1a390c76f0e413eb67798507021a11327d5c0611d2d3cfe084850688f311e479f4fa9851e08627d3c5991f053e9602e83151e4d3e8e2cc8f649f43016c2024f9f8b8a141a7cec63f12ad3e6e080819302c13de62588f789efb017c7be460f88ca141a2e8c5d10c1d3d3e0248f4e9f3316a47cbc05508013e562cd85c10c561d143ae46978ece1a5a7c9c6c9055d3e4600680de9ed316042398f688deb1de437a83529f1f16a465c4f8d8202064c22b802302453e2e2ff862c9f130bdc7b34763836e00a403d44878c561d8c3694483890613b42434f878a4e0782370c2190562) (ReplayFast.packedGroup 6 0x896112831ca16f171420d50b587361942843c529210d427e294909e9c830d641aa82211c8142ce2c68212a14314a485042a186720894121429d85420d8414e50b1826a3e1a36fc3930dbd3b8e28686851dc542be21e86f8a15b087c18e50ab9de61132854c13508fd429e1dc821f1f8e0a6a852c5830425428e2918e4ea14304cc84fc39b1c41427629584db0a9918162908604a137112c0885099876a39aa84bc38d1fe542561c7866b07b1424e2598e97063142461d8865c8dbf04cc0ef429185221b7c217508f876a39a2816c585205a177a302c66b0ca50b4e302844c84c3098416943d787120f5a756c0b71d591b7614886bb0db9423616281d8a0cb147c832508b843e0a6a844c58d0b121952843c39b0ca5421628c8ee2a1070e6c0f150818a56154283fc5851ee941f61148f36a0f70e9432d4ff387663fca83cc3810c1a1902839c0a520e541de10482e8a0eb16ac2df5073813e003a838c209048541b615b82eca0cf089418b505b8a463894710802f0142049400750578dde1ada821c58b07d9369e1cb8da69f23111c0884e41819a0a626d3c52320a9341e1a0807103893176323827c987f08241754bf787161bf25f0c443096d2a3e0538e8291cb029c0ef487b84a2154a420c4330aa5202e38885328e3b3904217471b8a5a391a37dc629056a1bea24ac38f0df90e161de906c86a716cc1fe426d818617ac21787170e361a2437b86bd0efe07c424a865e84a3416c136838b04a20d4c82a8385125e210433586530392146c37e8fe507b2173c472887b073a030c2f5842f0e2e1c6c344870b0dee1af43bf842103e2197c1f0849512464194493438584da0e2c1a9905504a20e1438e866b0a36217a38ec26d07160d4c82a8385151e1bf47f283d9073a419428d871d10152a3e289851b10a50e161c2894504da0e2c128835309321bf47f283d9073a4194683871d98ba1c747c888f88e3b31dc2f59066870b09b41c58251070a0f6424cc66b12ad0e161db83b5073a09441c286610cd6223c6d390430b950e161db83b504da0e2c1a9905504a212641c2888c89330e2c6d38a8f0ca2194c30585cf0bd60f8421087090e1a1c94391849911f214ac2a784c109b6117c08d87ec870b09b41ed838b076a03741b0844f070a03c405283eb18ba0f845f0438584f60a042e7871d085e0e1438b471d816e08ec07b43858e1641ca1a9c25104da0e2c28485470a3e14847f286fd07b2251c4478da706c20f84821842f0e2e1c2c210871d08450946136838b04a2151c28f85230dfa03741a983848e3b023c2e78280870b18f42f1891710ba251447e860d023e0f842f58c3f0cfe370a1a9c2510a8e1552128c26d20b60d4c5fb86610a920e2c82a871d125a0eac1c590550a32097c48b885d111a0ad40e483b704a21d444a280cf070a23f43bd87718bd6197238ec1e903960ec4496851904be1c7448b885d10060ad41288945070a1dec32e85eb11fa10fe1a08e6c84a30e0430683e11c961dac3b887770dea1be4387865d087e108421185e70bd617a42e9809104a2155a5fbc35304da0e2c82a905b0dfa3f945fb4f9182ba0fd421681f097ef0e2c1ec839d20ae3e445fb887b1a0f21c444483f50bd618a4683842a9f2314ac2a784db10052fde06e8631125a31dc5fb815d129931de314894c97ef23f42f580c318ee3e445fb50578a321c72563c11903a91c7648b885d125a22341c081191dd23dcc0ea47198abe16fa1a9c3530aab0cec1ed4353a0b624b482d826d0cc215242a08555071641544a2885d07560d4c563833d1cd239b41db88fd111a17ac06185cb8cba1c642174353870e07241c583e10a32172c1a987090e261c3c3bb86f90d621dc432e84530c8617ac0ec85cf11fa023c73245cb8a32392c3b8870f06a70d4c663408b8502022c2e5841a8aab0e2c82a855510ba0eac1c2877b0cba17ac7ff88fc8aab14641c59055108207241c2877b0d6a415c2aa8481090610ec38e83528aab050c097907110f60ec432e8ee703de179447280b70aa941c61db81f90ea2015c1425057870e072428c860b1c961dac3b887730df21c3c345843b06a611fc08981d4a08b0d8413e435387be0d4c2e78420870b38e4385851903920e1c72586f70c86182c21d85cf08fa0d4e1ef8ec10846023c13f426d84da0e14330866b0a8e255c1c48519208a19144688ee30ee21c3c2ea851906a5411682281e5011e234428c85d520ae3b8a822d04511a10e1613683890dfa03741c25067885e341e38c865e8c8b05047104385870a147c13683890e0e178437e86451a0e30f62f588fc951f17ac416438584da0e142a1852107b60cf45478ac7900613444a24a8f8bc2191467a4385a0b609b41c486fd151e0e14322d04b11a10e1606e85e111a2255c47e8945070a14642f583e108422b1c6df87090e1e19fc37c8771187a114c3224da78bd623fa547c3890c6e194432986150c32182c2e785df07d2157c2e285c30c5e369c295854f0982251428983e108421c34391845d0876141c5478a870cae2a4a6d3c3fd125a253431483f51392369c7eac3e111e909b682d892d04da19ac1c785210ca2194c2c285df0ac6188c136866b0a424194136838f0cd6148432886530b0a177c2af83fd129a416c136838f0cd6148432886530b0a177c2af85630c5e1bf42e186291fa9))) (q (q (ReplayFast.packedGroup 6 0x6e40a2409b86b60db404d827b03a2074c7514965802600644cf495f9406102c503495d86b60d8c1e947b18f621f144adc2a50f55177674e85dc8137026c4acc57d0e32177a46cc28b113522a62fa82188dc716942f6401f81360db40e8835b03a6007c3718ec704f626aa371cfb90dc6105c20889b08dc725d420489728a0b25e420b8a7a803f27f404d801f12b2106420b84110a0a269c4cb899f1342005c2c3903307d223644c784710dc626344d7803d205206340c788a88a0b045c2dd89a2822f141427d84f30a023c4c08b8aa292b3007c4fe8959130a259408bc5930ade43cc811401f83a2074c763811712b226144b985930812104c4ba897d11b2256c0e981d1001e00d44ae807f1d8e25cc00f856d1d7a257c02281011f7e16f208bc1d303a23b1c4fe84170822267c53b800f022e23661b6836303a6073c06f8eaf05e5045e01a89d701d2004c543836d039a0d8c14f89bd00fe00f4146882d041e236408b81190cfa1a4403549bf8b5e17b24d8cfb914ed26ae2c38f7493473aa4123499188e20fa2454c59d13211b8e07380e913191a562e18f068b3b07440e784a9030515ce108827a81f31b04035409b93fa026c50c40d5807e063c035409b86b60db414090f101aa026c4b080f9005a107c5014369940e102450a40f992b200b40158029133e26ac07c89a91152263c4cb899f06b613cc1b48501135e0bc4242857281f33ee420489a08137264c06a90f101f21674021809b0822271c87b8287052e29242d182190d96102c75f8a831e6600e4519409b808603a4134801100fe104420f8a83007200dc51989df1e661afc36186c70cf21a54349809b022a01aa2cec0111f7203a41348a9f0b3a1a4436586e3055e0a1c4e8803713b243dc4df8eed207629040c7819b0b6208b44f7830914cd167628281d109f613cc28081d31d7e3ccc7898ec713a103e6074826901aa43c4008835b06da0a040e683690b3a07fc2ba900b0d7e1b1c34988a913ee03e4021806b081629ec55b803705e2277416888130122045433c40f98aea402c36386930d7e1694074826900ca00441ad836d050226c403589a301f240c44f249a3802207343c689a3012200dc33c811513b926c601e89b093ef035475d835b11521694134836d05022794205840f13ee32e453f49f78b4a27dc65c8a8a93ef13cc1ad86550b4a27dc65c8a931437152421849f78c7e234a4f2ccb913a3107c53b49b1938240c454b499d8b4a32e2454c57f1de9167606a85a50b3a1b9e2c185be8b3b169420f8cb9145115ce22d82d1114903561b6836301aa0a7c14390f103a6073c2ce88a900221b9c4ac802d0056267c4d589970ae60abc102899b9d7e1b8a373c269055e1b8c75f841f1e661b9c01c802d12c91b9e4b9802b145116761b6836301aa0a6c14f828721e2004437389ab0b3a15d410286c30dca0abc1b683631d0a0a7a373c36d06c6035414d829f21e2074c0e786e71153038406b46e7806a074c0e88ec7050e00440e788a9133609a415786e70d26107c03589d7031a063c0cd89eb14c60c247aa499b933e102c4cd48a983a6074476380431152266e2e689a09153107c53b85cd8b6e0bca2cec0110a0a13ec27985011356265c074859d055e1b9c349841f145200dc4e888a900d6010c2e648a983a2073c0c6819b031e289c4f283090301035651a80d513ed17361798f128b3b16dc2d58a2d082228ca06ac0d5146a286c4d58f330d861b9487781d3039e037c4da40d581aa0d6c1b6828121e228d450d89ab09e613ec28285010b9a00444cb89590aea081435f85f30b3a266c33dc0411ec116762e089970aea004410286c70d261afc34f835b06d2292c4d485ab046e26742ce867b0bee15942bf89af05d60b2c454459d8b3616744d889a11da21a744d3898d034240ea525c417082210644cf89a1134e00dc80f8e971d2a263c4c8848905ea00fc0c78f7e81ab264c878802d146a286c4d581d3039e292c79986c30dca107c4d190ef01aa26f2877c28d01ca0aba525c02d083e28a251aca1b21e200ac0e981d11d8e28d4134841f12e603a45258a3d21db0a2c2cf8041055e1b2410c4a4b83a60744763822f04662a0c1b183690822106453b8a7f1d2a3a5c2db8eb9094e0c6a51ac0350056074c0e88ec70022267c4ac898f146a266c11990ed135128d60e981cf0516167c02082190da21a4c20a89a701be2634214903b1342063c75e8990935728d487789aa946b09941348a34937326e41468289149526e628284fb09e614044dc89cb8516272a87bc1d3039e037a87ac3a30791268e4d1841f14f5035607980d4a1e73afc3a685bca1e307440e9800ea1df099c4cb4e8581c23a12876c1d303a23b1c4cf802b082e2562383c525072a1c1a875c09903ad43a610f83390495439e2c3858508f94396334850f1ca2190a871c511158d4386741802f213d437e0bb817d001d43760e485110ded436e12c829e8c33143421346158c2a18642b250cf849e02fc86750d9877614bc0bf81f8a1af15842ac8622a1ab0eec0b581f4a1a714bc0b681f6a1a314bc0b681f8a19f0a9c866c3af0bd61b6a865c3bb02f607d2864c511217a3a3429b50c78a2242f4862ce8d0a71430e27e84f7097143060f790bf8d6614da854c4d9215142f61c1809303ad42ee6d68b390816372a85cc21f0539) (ReplayFast.packedGroup 6 0x445e1d8911698d70adc18b4c1b9836063c635513183f2015c71e4f7f9efe09ea647cc8f17720a3c656512f80a20602896c36704f544ae013807aa253169c317512787620d3c0ae90fea24b0e44108813d05d1448e0288186a243009c13d511784a60a6474080b70bca445c0f7511f84560a6a717c3b71c5d447631c8564a237093412280531e4d446601482eea22f38cc848506782f6419a72ac3bd1ca94456054827a9cb3131c72c4f138a4e3c4a889c39f06520f223acc7590c21444615c810505d1443e1b382f08c830dec320510d841209fa797cf2f1355442e7b989aaa213083c1745107841e0bba882ccbd18fa09ac5b3510386f226aa454c04911511e0e3ba8782a203294487fce3303d94126528904903d943f635482ab0e020f2a756d0911d5a07ba87dce75137114262848e4e9f8705a47e150e585524392730ce610d7143e60b18f90a1cb036c5dc50798a3a0e1c87281d481a7034c83c50f7a10a417c28c50eb81760eb40f750e59cea392a7bace3d01063dd285ec12b027a003a797ce5f07953c261c98f2e8a3314642ea8f08a16b437c0fc50a986ce0d64175507981a2003a82dc127001d415615c800e8dbb3b9c1d686dca08f0884069829ca053388481481e4a07b3fac1b9503787461cf2814c02f015d407e0f28e21005e3caa1a5c2ab06953bbe7778ca4a01305740f84fbf8aba1564319428385060bc279cc3911e713e4e4ee8ee89eff095406c4f7583f238f402b80d89ecb00cc1f84f63886a33c27a0c21104fd3ce613e8f1785ae0dca789c14103cd3b361548ecc94bb149c52e4f09812e109a728c39f1ca11dd638283c88e7b02f40f7434b86f6421439e877506961c141e54f0587760dca768c15103811af635e84e88c8b0e4c3224ec782ba07b2757c25913813aa628e90bc85070d9c1414e9d8726388274bc25304f93a160109028946b010451a4c3f86f64392563c58b07d125f62bc897c92b70aa44ad42a180e20a8255dc4432151035600a80d4956f0dfc5634ab3872230fa551c0471ec91bc60c886f094f70e0c53d434f87560d3a4dcc38713712a7e02690368b3b017c2ce4a9b8a2a41e254bc05120792a4e1cb90548c8b149c3224a8b876e1d424d4c38d03c5180e2c489a885b70b6c3014605871e1812543c52921692a0e01c8f4094ff0edc8684a7b8a3643aa53bc52d09ba153a533c51b0792397c8754a639d823ed413d4a5f83ca43840574a5d9c4207940418ea094ab04fc0f34a518762196a525c51502360e1c0ea4a49872a04ec30d82ec9483087c79b4a3d86ee0aac1e24a299c6a1ddc0f682fb0cb526ae28d89aa9433199c29b49f3872e416a4f5c5110a6d053e0a781ec93bf0e4c0f149d982ae07b24ebc53713a33a6432d49c7898639624e0c3b9208d13a628984e8937b0d9c1ab89bb841209f24dcc51d03ad26ae04a81d6935300c413c8212885b10b40f549a39e7207e2301c1070c05268602881050352061a4cbc15702b221f24c7c1d103a61cda25ec585097925f6168820692f3161c4c849739ec6100239ac05701bd14160278a4086d301bc007411792e6045c02a898e858701ec0dd8244822f045c4b082c3143226341b442c3943215f483a8a190afa3bd408b836d06c60a6c39a82c312e6013c4dc850512f201bc4c9836d06b61e8c11f827a92f3264c1ad836304be01bc12089968a0b0b0c001897312f201bc559836d06c60a6c282497981ea3c5a4b9c11712c1257e012857b04090b0e08b8a19003e43c401382c312f11cd64b6898f14aa297c0278429137514160e780db138210a454b41179432141408b876f12bd045e50c8697022d14162828a190e6a045a161c003003e15f416147358006007c019857d0e6a0b0e161855f0bbe0294219473594f6102c54b46d18af6402234bc5a9058514160018ebb022f019450c81171f6a1b4450a8411082e141453b8697000600c44d14697943207340e986971e2e02cc51e80f104be09e42cc89bd14521cd400b85f51da51cde018800e8d1f097c05941178d1e045c39b8a9f082e3b0453b4737803e000c39b8a1892cb168c39a41178d1e2864784801f0006276439b8a9f1342105c53b89ab022d1cde208840b0ede2a0a347c01f00ca0184123801f00b6018402f803b132601941258ec10d1e1b46528841714b91a3e7608965138e1a3c20b89d1147a27ac4b9873713ae1b4434980d48d1f271c4b289a913e629244be8a8300fe105434749c7938e105c4de468f818a2aec347897301aa277a520c0ef003d048e2bc82d1024528d6144819505ee40ec78282169467162c4c84a2d8bea0812513c36d06b607340e980ad016200c413e469783a2074c030800e82b700bc05940c58d2e17cc10b80c502b619e2501c4db07f927f607080da93ef000c06f49ef80b2037a4f2c51d070e190a4eece370791276652e841114a9274620b841914fd26d638083c49363388c3cb49afa046266e4cd82ae934f0a2c7c98f60933f09a41574993803e27f44c980e501d226d40278960932f0f4c3d8401f803e263e8788a0d00ea10ca4c2c98f130a10242098a9a931f29dc541840d14fd26164c28a9e931b161c01683ec86d30da45014985880e2aea4bec9c705122922100c1d103a600b400740f981f208024bac33f0485026e13d85e0803f007c04d8a1492e707440e6803505c2)) (q (ReplayFast.packedGroup 6 0x439c2ed863b1f3d3dce7b981ec9e470ad4791524387163fca920c5110f2d48fe2d483fca47b0dfc0ea523b875e275a91cc66712a522fe1bc88bea0130ea4804518986724622883c33f220d43e609490f88ee30ebc3b84a778a3e29da4bec02112f9438e1bf90e2a46f0db408b85cf06b60a0291ac0171905031602280c48df70eac37d426d876209b2849c05f212547461d588de9daf3b5c29b50018706075a45fc383117d21e61a788789fdb002400180b29ecb049c8004b558b023d925a2c3a313b12b561df83728157002400180aa959f47445678ad501d22d52595cfed17810a0e14183ea963f367c58f8b2b168948ce1ca8654a46347d43c049d193a214e2917c41f194148b620f8b6ca45704240a352298a521952913c3a51db122fe1c388be9e270e4c7894fd9888e3f62912c4470315488e20b8daa9e0b073c7824a678706299a910d0bd1c41375e0478db986f2075a6cfcd9f1b72102c6eb4b2b88122caa6cfc411082e367a8a9c37b22a5458e8b18f2aa003112c800521fa43e205c1548810a43f0aac1538826a43b05cc635521b84ce09945d252199d820fa433f858b05dd297e2948e830106297a90bc58107dd4856314893aa4270de41bb881e850700e41415211910e130c445520f872604f401981dea4034804652520d8726415485e82eca4173e9425a520982a23c5a903c09510093f6615c8fd8a0030ae48004fed994a039c57844c59fda1e22236c46d0989416e017905aa40b37246f88411166d480e2c38f64959f039c0728acea3cb007c2834fe9978247945b641b5836a06bc7f451e581c62bc285fc6b303d93c5e85f81ec85bb0b7478b4283872200cc01b82828ff747943ff84c30ff548065b680e915e147fe1b3835905e147a68f4893aa3fb100c8fdc561089947e682a8372a3ef015407e4c9b851a0a2464d51f58e2214e23e7c5310f9d47ce2b085590c3925d61048974a3e30e8c8f7c5390d6607ba8f6c083004e02ba8f5c4cd126d47a62618936a3cf13b408850c18746430260ccc67161a063c60c51e58992478e2678942a223082488851e18a4e2a4a8efca7b1cbe0f2a83fca8720fe421a8eec2b52379476e0b78229063947662c6861e9577149c55d51d78a4e07928eac33506760afa8e9c057030544561059114a39b02a409881de86230c448e651d196ca2ba40718bb8a2bf00148af51cf835e07e206bc0050006035a8e6c10b2391472e19f820f00ee090a8e4c607057d252e1d4894aa37702fc8dd51c7a13e04948e390d4a31305948c447438e860d3a1ebc33b07ad42d629790b4a3070e2c1da918294ab149c1cb80a914a9197e1d5865ea0930ee48244d2b851e34aa8e3d0e101a547161bd8642a38715e410251c19d06438452f8f2b21b52c3e5868b0f081a2c228dfd177225546f6127837d0d0146ee2f5842ea3730c9c16a51018772087c1d88a4122020c628dbc38d232946d673b8fb692ab0e347f248cd92aa175446651b3845e09ea885d10b0e7946c62f291aaa2fb0e641b94e53a2fa394a8d7c27b0b8616242ed40d9801a002c06c4e879d0e2ada8d6c60908960afa7c9c3b11f25445e10f83b9222d46ae10f83b91d011b5e1d286d6a353003400380ac9d5b38d43bb8eaca34f0dfc4d546598bca1962829c3b320a53cbe1bc8f2ea34b145c73a8a9aa3470cac3518ab68eeb45fc3ba51a1804e02b2735c3b71cd53c8e0ac8f22a33f0aec18d519d876e466e1c583d8947b38d451e5199886a2db28cbc5ff0c5d46561d9833507a9464e2d48564a3230d5c18d514b8776452a7b7c02f1f7a3dba8c7c5ff21ae18ba51ec6ff1479462e8c589c0a31b0a6c19c918b86ce29028abd1570d5545fe1c3917ea3130aec5204f23875618a4791834e8bbb16142ee518784520a62187c30f0531461615d8372a09338d43bb904906ce3ab28c1c25313721dec35a8eaca303160c13f517f8d5238e472982cd1c9545f61688e4a8a2f0dfc28b811f03a945ee1cf83c893730e1c28e86a91c7226e2756c3b11d593b1e01481449ce70ea476349b9937239cc32150578d5207524a5c15d0602415c0f6492b925618a44a551798006051a02cc29f0536016478a51778012000c0575175876207b28b9c3950c36149432a4a29876228a28b8c3b103dd45be1de83d887130e24786516d8bc2342a8b5c5e5016e0a723c1c05d05391b5e3c1865c85ff415c17f426f8dae09ba8b4c2230539197e314865e9ee318ec7b8429385263cda8b3d149053905ee0bd8175001d45962218186a2c700bc01882eea2c3001403d515f800603628a2d145150d45762ff8e7b0c39456e2258506a2130e4c09e910887970ddc1e54f098c363c228acc6b722af1a940d25049876238d43bb904885230ebc05f85eb0521419e1dd90669e0b0adc782414f898e053a8aac245049a014c1165107826e441a8a9c3a50cca0f2a0c0c057030145462d5822ca29f00cc79e514d9e5a000c79e514b8a5e05fc0fe51498b6a18ba8a3c3b71cd14516172909ea287146c21351418cea1c1a351ce5f0791069e35181a6a0fb145c83e513f8a2e0de483ec11b03a93ce60b7907c89e718dc1c88f3904fa13cc1718654a27b0fc480e803304f544ee1c88211224144063138151220144e627b80a1011944de1c389aaa26b0e1c729414f887a053a87fc3b121fe4242899c4091651) (ReplayFast.packedGroup 6 0x1a1432152778072320c1338a58a4e70d941ec52719cde4212936c3c3197942661c69098a44f0cdc736519b8cce489a822c38b208a466a77dcefb21c549ae1c58e6a94db033c536526386461bca916ccc5245a33a2929cb21046a39b290ec38304d2075a8ecc03906de0d7413e4e619cc207ba8c9cb451c6e43d2899c37924a544a6288837924a144762088b1ca0fb41f408d81a68d6713243598b44a21f19a432050fb87ba0f22359c6b30a691b7612780c30db91af60e5843d0d7a2d120f3c39b03cd439e1ca82eca0ef330c24b8cd0a05f32d457584111975409e2058af49e9f149423f49bd937a2aca72fce5f03a93c561bd91129df73a3429d4e75816e07aa6d0c3af1dad367e21787150d4d35e667d8cd308ae30426acce990a6513a635884e8995b32b432b8cae98cf27a462745c78b8e3592596c3b7204d2c861da8efa959b0f0c6514abd99660f0c6504aad8a5a148c2a74aab84ce4992553c3bd21a12a662758e20952b167c7c14a9199e62a362048cc6950735642058d6494f3367c2078419082a368253ac407081a2c82539c413165929be6638cd708162bca536c3bd1c7929ae1b7803904f929a629f85450a0d299620b913294c30e44104910f1cb928e651c913494b70adc1c8907694af0ccc90e4a4f817a45c2526c3a5079128e673a89e4940343ec4f245c79af2125c63345c38b86171c14f40e38ab2157c2ef406b81c601aa37ec38d0df927c66538af301ce2f0a4f6c9db19c927a64f48c4b092233824f4c48f091a315a4f3c47f208612024f0c57524c5276e673840d19a9275628f854c93a70f6c1e9838f0cd9271629090e69317015c78a47799ebe1de2317c63b06de0d942f680dd0b620a62185c6390b6a0c2c3174989800e000c1848186930325ec2058a7c92e3152431b866c8da725ec2088a988aaf03845568ac101e6271452d8a47008e269a10ec5f905fa155c369821c863f0a3444d403980723d7c504831f12c6104401c8233142d1d2e31c85b50c590f5631c83d4807327ec18f803912c50f562d984a70c5900e64c085f30e960f5401c8ec112e2166454685bc930301041ea841708223b045298a791ec21de454449718c7218dc17191d88ef318ec1b783650b5e17c681885f087ab00e411e8a16807300e418f824a807326044b8831f13d2169c2d2836b06ca0c642c18a4f1312407401c89f1155100e61b5836506320d74207877907aa00e44c58f6908e20bb44ed89ed1472274c4ea8a4c93b729844f08acd13ab0f0c166890c93172b0c4f68a46807300e41b7835d06d62b147b484710ede40641768281150526261b5836506320d744ea89db0ef20f544f6898b155526065008971063e26042c189e712d225bc1b7836506d6169c2d2831913120a6c93c8986949f18ec31c9192947716a4125497192e229949368a0114da169c2d28a7314de1de432b8a7492e30c7c4b88a3b081629a251dc63b0c72280453685832325280618f85bb049527d655e841112fd27c61b783650536295c5219279154927b617c89ec93172a54205898a93db18dc48f8665126127a62c189e78c7644724edc9891552102c54849d592d2290c2058a3e8ef30d741b286f18c6e0f4c337458f8c7244a218fc231047649cc535858f20c20c7a2b4d02f15590c7e18f836b06ca0c5c27c84ff096e18c218fc31f0ef249b480e8f5b08e615a45348a430de227c22b4c31f0ef211cc7ad85690b5a49ac1b58365062e18c424484d913b628e452789d51e9e27a24edd26b0e9e0d741b582ed13da276c4f389d3149a064416687f293db28ec53792711ec1276e026873313d23d844fa477986d60d9418b8779081227b451f8a6505ee294c51f836f0c720d94738829b24ee2a223bcd26b0ef1163e5359273047608c4500926b0b1e276c3bcca69148627c453c87791f4d276e2048a048de32a9c37889da940329ac27c84ff1402499e25c8fcaa05f104c53e4a0180aa29ac939823100560dbc28184f906ca0dac27f8fb9053628043b1811103f2003c06d808d205e287c9338a050b2a1de62f9856d0ef12806118836b06ca08ec535831700f20d741b283d31402200c564c92d065224f2535cac91d7a2b24259805124e608ec118858f14d6104c7dc927c94d70dac1b28319148e29ac56182f9125949f61b7836505360dac18c8a91147e29945299279151149ee46888fd054a24f293cc2f924ef0a2c4734ac9959249ca509ca13141149d654c840914f9163e015858f07d92a0693a8409081a2a0293aca9d082629e2509c40d14252b2650484091d8228122b4c5690ad62a344c68ac8a4e708fc50b527194d2013451d526f8ab218b2936c63b0c72163c2b2526b8b2e16645215269931a2afa933c9fb13fe3bb44db4a8d8ada15ac54652658b462a8c2fa895ea1cf0e3c873526384ce0812930c0090835497e3a78eeca4bb150c251525b8b1638ea4d1c30913454966333907aa4af17543e952558b4a16c4123430f86ce0c3a929c11b22ae41f2928c3a31dbd493e29683b703f149360aa8ee9064e4562258c4b106a51b260708432855b1b24156524b809a269a924c04f00f5491e1658db2a46348c483d524586aa0d5c2598fab062d2c2658384071611230e2ea88c2900314ac5f047f98ff213344005179801645e285ac3b72169439e33586509c77147c26b8e3a9f3f)))) (q (q (ReplayFast.packedGroup 6 0x19d43294a8194fa321c1328caa94fb09ac1348c7a94d70284054800e94b301dc1058242948f186c8014a458b523e82521c21f1d9d28fe92b87aa8d2b0a7c34a8298946f29d458d4a318012000c0564a2fa2ae44d2516c3b7212927764ee81ec93eb002400189f4945704ec71d4a1387420a948ef4a099b3e26aa4ffc50d24a127ee0ab84c91e2d27e61de80cf03e925fe1de897e878f0a941e349f58a5a3f0c06581f68d1b1a34527426d839609b24d6c38d0a462c0c4d68e2093e3112c0bb84b893970034005920c938713244f549b7a246001c77b49ada49e258c54549a586f2024c87e90009333142c33186858d0a2a6a4cac667251525a63338968930f094c74d82991cca4a4c13d498386f2397c52649818cca43aa4bfc52d0ea238fc0fc497b874625de8ac81ec92e30e543284969874a275a0a7c157029d086e00b8041145a086a13bc27104ee0dca3add0110bf21afc3ad862a92cf0bec17b8d2885f331a417c8c5a92c7020c0178e3e91b338f4467c35503c901ae290852d0736388458190e10ea207e40418e3e807b016c1ff4013807a004c03548658a1614da24dc43d093510b605e842c8f4714ac7e24779a17e14d21f8c03324060fc4378c58b0ca91b8e2e286d3810e106a317c4010be3157c20d45ed80063d122c7c58f15de101c576458f882a103c66145578a1e49e21b7c893018621921b5c02d07d50d963b5831f8eee1dc2185c32522f506d683084b6813728941b2809b036907f61948f92836b0d74378409b8136163c50b409b8b1e00e40fe809b00ca091a04dc1b50b1e07f44b3809b03fa27fc27c84ff20c20c2c0d781bb24cd0c2e1b783650ef20a6c1858055254a00e44fd899513f226dc31792a28617015480741b58616287c512809b061627fc0fe81b5063e10342f6858f0be218c436984ab13ea2a041b5855700a206bc016807a8da713e427f8971096d17c6512809b1426152419a8f288bdb18e427c84ff12e22b0c7388f1d1f610c7e31c84f909fe2aa418f8e711f6225c478e431f8bda290c1b783650da50c2e512809b13fe06d4185831f0be11b4e14d88d9154917c646885ed807228bc31b82670bc22a8218fc9ff01362894206831f12e20dae01c8a3104ce0daa18fca13144a026c0da81bb063d06d60da897115010dae9348a80863f103431384f909fe0c7c25a83f511950c7e512809b0a920c7c794833b11550c7e3f28a2509f213c427f85491e52139446784bf1df6014440f92a51d1507f611a81fd12c50c2e4bb840d12e225fa0feca2501363d7c20c841112e22a7204dc9ff01360dac016876f01360dac0da836f09f20d94185805300a2013c52281fd053201bc4e182890ad21e8c05e88628617163c04d81b506d608d42f8802d00720b0c522830b005a18ec1f685590bd90c2e1b7836505360c7c077830a8be327b411a89fb046a00b40da836f06ca17c414c8fb9063d18be28184f909e213fc14489ca863f15a455a831f138517c61b7836520620a6c18584f906ca03bc371430b8616226c1458ab486d7163c1b586d3155d0dae2c7836a8ad349dc55843d59ebe091a1b5cf5f12cd0c2e01c830b0be228da185c26704ca26b20dac03906de0d7413d8fb514d5026e2c78a17061600e4641809b156a164c53e857b004a0d941b592750ad2105c1ea897b00aa06ec0da9023040e2694160802700f603840778235138629147e58ff909520f0480b41b58072320c2bd90f2813729f404d841712f5026e0da803906de0d7431b809a836b25a4317802706d613fc0778083036a01ea4b4c04f0c5d259e01c82468dc701ec8e78f2c8617281455889670dc616542cc8ab9061629124b3c58f155d1b8e01c836f06ba09f420b8c8324ee25ec0128ed30d7e17cc20f89a51eae270c55182351489163e11b858e8be309a44cc458f944a00e431d836f06ba0d942c785a90be226044b8869d197216fc15182410afa09f44ff896712d210545608a31148e2afc4f880410dc525a601c8a3f14562a245048a8492cf00e44b489671306261a2f8c5a90be1260601c863b06de0d741b2863713020a6c13e8a59156a00e46418a4514122ac24c1c98314130a2c133889a8dc7099c4d3458f944a163c4b88a0e8b1f18ec3718a250b1e282412084f906de4a9c1b2829b09fe12d41fa88f8a54f261c2078ac091f317ac47c49818afa176a2c7c4f909fe163c953830d096e28244b885a70c7618e412089810b021592953c6390b4e18b2952c0f522554a8e07289aea54300a402881a900f54a7e0848e5b06aa388294ec3790a2243140eb529b8656464a94cc44309ae11f2875cecd1c6e43aa751c28104fa020c751529786ce0d6417449af84ca26ba3b3c0a30ecd4a566238aeb031e3002917d22f16c94a4e2c48694931f263c00f4f53800e3d4a719c7711c663b9a948c49719ad4a3e15583ca8e470eec0b583330de51c3606790d48cb71c8c386434d887a142c29987390eee196c1a686f8a50333ac9408cd4a51b1c1478a43dd8a2228641ee8a4ca5170dd419583c8a513430424e828d1dad29361bc8a4c9afb13c427c8550991f02dc6474d2b892e328a5ebcbd71a5635f2740c3b51d01323e64d8c8ea50f0e2c8295285876a40aa4ecc3b113b14a0e19b816b23214a062148bc0a32346447f9527f84d609946b6527d875e17ac05f85caa4f3) (q (ReplayFast.packedGroup 6 0x83474b40278422415200ec24b0056091200ac0271a060054668840919c2165c2b6874f004e340c00a8cd1082e2bf42048ce1003a322c6578fbb082633e402084a918ae2f440214041804e340c00a8cd1082e2bf42048fcb19c100761328cbf002a33440138d03081233842cb841319f2105c57e801d036206dc62b8c0f1de21afc2f98f830081007600a8cd1004e340c677840919c2105c57e8055254a2ddc65780271a060054668841715fa10246708fbb1a1a15b400e4265804e340c00a8cd1082e2bf4677840919c23eec6868055082633e42b681bb254a32bc5bb823b19160076805801d04ca1b0c64e86e50b6e43bc1798bca8b9b2a640fc45b19ebe092a2cbc0271a06166402044bd8c8e12f22b7c2bb213507fe2b185de81f306c44db4027804e2bf42b780f91939009e2b78c9d004e07fc00a8cd1003215bc64e840b082a338467c8f7d0d3a315c6578a35179515be00a8cd10b5608e4119823715fa322c6578cbf0032102c20a8ce119f23df434e8c571796065481d86911d7e40447228d1081f308fc01340438462327200ac0150086340c01b8f44808715bc67c80f9081a010a2b7d01b0029009e0138c8a81f303e419185bb051b3b0412240f9802a32fc07c8c8b203a11cc11d8cf908322bf207cccbf01f208d457e8411008503e60138c9c802b005465740419ebe327200ac0f900822f2c00a8c0f00420a3457e801d193a340c20885cd19c10a3600e8c9d1a0615bc75f874d0b9a0a34670456fa0463b4c7fb8b7680833b04645801d193a303c01080411a12278475f874d002a340c021828d8ade165c2de40419d82322c00e8c9d002a340c607802100820a3468685b1050e161c7da8b7701ca408c363869307da000c016822d15fa093406a830918ad0f7e4f082671335010600e8c9d25462ddc02080439ebe3382020c5970ade3ed468490f313c100566078043179632bc0208ce11f322bf400a9015193a00746458ebb00be315c51a81fe808332bc607901916ee0f7c64e8ec10082322a1efc01d01f107fe11e8cbe8087010c07ccec11915010e6078027193a32bc80c869d16ee3384020c265004208e457e80e9008608dc65f804101f106860808122808306840cd8cf91ed2303a013ccaf003b010457e801d19c23e6468185990ade009c92f8bca804f010457e801d19c2009c668802d05e603162ac83ec804f010457e8027179633bc0798027179600940208afd003a338434e8fbb1a06031476986bf0be62f4462b8413200e33e2062c25f04ca47b45bb4027803a33840208afd00aa07fc10a80c516ee009c1ef80e11d76340c161841319f10f7e677804115fa03145bb8047051202dc1ef801d19c2015410a8fbb254a03d4686829d1ec21b2c75f895f04be02c41f087af15763f2a062c04700822bf400e8ce1207e1afc2f98f611f763432020c01d19c2005c0208cd1143e340c2d4841519f23ae434e8c571796287407380c516ed287e020841719a10106020801d19c2287c6818edd1ec23bb4686903117953b7600b86cb1d7e408c4f08b771f6a342250fc01d1f1e338250ec01d19c228744f08d09082e340c00e869719c128761448041143a287c35f85f31ec208646868591082a33e46778edd07fa267692e8430818b0094144903f00fe031435f401d809a3bec00e8afd0816334480c8b7704ca03a44ce89a71a19007677d85a3009a3c746688025080e33bc67c801d048232fc79186cb1d7e27844af90111a12097c68880e31c893c8e10c8aa31f060a1c5e58c57009e3ebc77b4f1d9f123bee68185a303fe08542088409081a2bf46778cd119f2007477d802d0586408c02786bf179617cc5514efb9a0607fc10a8b77082210242068afd19a233e400e8027058628c48bb90250a4e0e5c2398e20803b168c07a80f316ee2f2c132801d154649943658cd11d7e3e247698d029d9f000c1ff4e9b873648a2745c57f0afa1932467c1f703ea13ac4674187800e000c0c3416182020bec0c881609cbf074483992369383094c4e049c3a1c63a344e149878772094c14c82290c6e0e644c3907303a246124c3c3990c6e0ee41299237057a261a72ac4c10901394e93f8b8883b7076c7b7449b8986126a13bc03904ed291e26c8a469b3f0dd494d4d53839e395253ac40f14e90c3e1af830e9a970c9c79149678a3e259a3d1c4d70f4527c629789f09397001c4e54d298a3e4a62141cec50505348e1c9922085bb00e416e4d1587464a3a647c44708fd2fe687d853695732ae45fc82891a9531a631b917c940302545004a89951243d2630c5eb1a1d2ee66478bb898b703bc13d4bd180923d846868f5919fd2ee65db8bc705162ee25c8c3a50cce3b7a58dc2e506852c0e5e08c97051e33aa521c33114852b0e29681f895131bfc71a8777157d0b1e4ea851f058d2a065408b7314fb29f45448b609583143c88746a386f21a8c89f4abfa2e245ac84849678a56135c2a541e78a52079a17ccabf12ce0be4630496785fa259c6914abf9aa6259c6344ab98bca2f5c146828b17a1171e4f485c6956b2ad413582691a292ad65bf826717152ac668b8d5104ca2e42537c58f14dd2abe2468ce295531aa471c917f1ca631f24a5c629129525ee0ab897a954b2b74614840b184528f651e873c9543144c13649b58d0226d254ec37f23452a261338b64950b) (ReplayFast.packedGroup 6 0x48020f2c531086a4aac1e7834103ca457c06d852f22623dd403d920083cb07949558341225500e601c850683cb4aac1e7833b066a0d040f24527817e2f020f2c1cd25560e2c298927508721fe42938a551e3e38840f28a1d014242d433691cd239231a413986551e42465c66285a70826339a8e6c0db16564a848e647f989a61fe2744ce89253209f295ec02d1c854aee93a8cc5082a2bc295cc19515b12bae1db852f039e07e485a8089094106260c48ad915d6067c579425d8ab20972548ca9119ad3ade0e88eb6a0a3414413f47f98a621fe295bce951e4e12ea895cb2b1dde28c489552b58502162413d52b3801e29ac04652b19c6a45d2957c8db11ee047c41751b9856a04648dc52ad8832104c58e4d118cce3442955c93d0cce449294fd29f1a094aa606191ee948f149452352a78bd61eca141c3e90b160a0a7aec443096a017c7ae431386260efa892c53122494a8e2738ce4897f0bcc25f50cb8a22432a427c50f0a22213a94fc40919c54a761cc84ed089219447ca865292ff05b4297897f1e954a6e04a884ca53300c478c529399aa339c2048411198a00b4578527f8a623d8a813d27f25261024813529399b2105c577527f998633242088aeca2b707448ad5279805a00dc0df502fa05e00b46455277850209fc01a8f10a4eb14c421c8ce4a4d30e5c7104dff9bfe37f46198dad08b615dc2fc82d0a4cf1634123525f8bae495e8108e9aa4a31724914c08908350c9e9148327123d48a619387f50656241a910c90d1282183449b50a9a15209ea514c3a50e721d0451487051ed940162769004a4371f243ea860d0f7148361d28994a23b016c25d50bb8bd623c2532d0bb14ca44746ce51d1874a0ebc8e851ed9e2202328f3c4ef011944561299114a3c70034225905ca22b0e5c88a430b86ea0c2a8e0c17123813e562ec86229ca70aec63445718eee294456091c51ca617e42b88a291f29475e15488fca39f01ec77b804f03ed034e29783bd1c7a07e40bb80d298af0c943068c569a0f05c468351cd80aa12ea8e0c167001d0d961b28a9aa34f198c3e951a3866a39b262ed29718ba0bba8cac2091cba09fc32390a8a30b1b8c28342db86e60b6c81a8e9b03ff15740ff414b8016000c0a547fda3c61ff2884d1090ffd40f6733822b20791a861de806a80031a840005125886a19d467845658bb2175c2b250678662082415b8f05252e419c89282550256003a8bfc7610535422e1dc908aa2fb31dc4935139877a094c1cb91350b9a3e840698fc3227238f22e6c163024a17328bdc37f03ad45ae028818a93ab13744ea515986aa3dd274bc4331d2d44a68948914a26b0e5c8e64e6f9cde2a6a894c60d1285443e16985068d071a0c38f51098656245215ec639057902a629180a88cf319e435f51019c4e1dc287ec329125143ee332834a9f7b3ef40c14f7b876a0e2c1298f7b1cd943e61c5919495c3046408d890e81d745c457080eaa1e7334c877c549198d43ae1558a34a1cf0e944d250cba53a44a407291f08ff71fec2708ca6a17f1754842905fa0be18622e5c5eb0b9540ae1d9833520551c7677380c30bd61c72714c3a506ee1dc41528e288e53143c394503f8bd6466a394d0850e5214e280bc6b522e9405615b83312201279628e86a70ed648744f2500f816e434a805c0790385401e26081c0a0070a1471e4a3d86560e8c51e50018ece3a0a7fcc57f0afa3a6a7edc1e321620d5c1aa80a3013a3f6a36dc6db21a604c4092828491cb0e5c47246db82da434486986db06be0d540658e2123ce1d9a7f3c52f050a07dc7f388d88283110c293861b22e605047898fb509093fde2978b2d076e3a0c84f896303f13f9e04e90de9fa3112c0bb812b1fa13f6e87c82851f8607d2467c8cf050b032c1424fafa1aa3e0c1424fa1877a034c0fa4f939f060eec29381f51c7a05d427b876717a23dba7c1c0cb219519a628786690a6d3dbe7508f869edb199c1e44f599d8a28cc3264f578a4219ac2a740438a56010a248c49114a13cb604d85069e470ff41ff855900060fb2712c3ed1a5125fe25b85b305e502a61cb8e2501423884054897e9e3b156c20d4edd85ea3b7277dc63100293bc6016865b80aa01ea22ec4210cb61172767cecf07d53b76318862900293a5e29685230aa1394e1bd90f4817f02fc05e88709ca30bf410d4d118cc62502686c2b706624424833800e9a070cc48364c1b98362c5a4dac3a5049e0ddc4da4cf98772087c14d8a8906ce0c8c8804cef8a4e3a842424ce1856e439a668ca99197f3a348d34caf873614a48e04c9d872e029c7324c8b996632ec2048cb498af0dec7288640864f315c19383291219315e3f983250fed303e290865497a31d9c7ed808c9797486c7294b91824a1d9a520c52d02f607e232cc3b3148242b410f83670c4e196414d4b7782d643540de80c701963a7a57ec1cd253e141a54cc50d0a71297e1cd8a5e946b0ddc5c84a1f849e0a9c1484a1d801e05140a580a123ad26de54780e3210d266e067829c8eb30a24023821685a30b443ac47698bf23f9a3acc759040d1d360248f6c8dbb1da432846db83be07841aa84eb03f1131e2f586dc834b131c0d2469183260674571468588b2068601081a08b2f0ebc36d44b9872a188a1e6cee91c6e0f32132c50f0a71083628786848087110c26b84b88083))) (q (q (ReplayFast.packedGroup 6 0x29c64e82bd256a1a523f6c919210a22aa3f5ca7b11a11fa629887e7a47224f23efc0010fbe2a6230cc5cf0c311f8639c8e351dd224b23efc7390eee38d410f8abe8faf179488f475594f622aa390d15b001d000600088fc8cc701d412344cf8cc6255a000c4cf0cc619840008957071e3f9438e888c8e330ebc8ee46419202421444e453b812e481a269ce8d1531133e47e87210e32134c000831f111a2cb405b8641076e14bc0fc84c1099e14c433680dd128a32c4687844305162ae464f431f863e14ea390c71921b2223238cc1e90c211a0e6528ceb0516325a269c68309a6200a38aca1d09691b562f78ef48d0714c4218863700021a0c29284430c22073c1db852f0a0e2cb40fc8ce515d60224254841b2526156c38c46838a624a8a18fc31f0e71184628686108c83143432087390a71190638a8f25085d184629c87391c6a223477388fc8bfb00dc7ba45fb9e224aca2f4c6672461179e221929c8ba70e5c83345cb875e172a2cbc3a51ed9054e02481528ae3256c070889a8aaf0dfc8dc445f89862192210c3bb14810f9e2be8e7e87cb122476e43dd8cce0f721d6c0d312990e861dc8a42869b03844c9421d8676178a0f3c387155105fe1d189dc82c3130c1a641538b420872091c021024505063318556820702dc2cb40c1814a03fa048c3a1074621c2022c50f06f62fe200dc51106f22fe2000c0010cce23c400086670e3a040c441400182fe0eb402284890206143400d800101220e8c29c87410e0a4a2c46d80c112021ca444e40c18a721cec71c92ab014e24048e285cf221902462868875074a14e4394873b0e82218c71c87052556029c8e2928b0b9e4434437401b8fe21f7c8cd85390e721cec3a08e390e0a15c2000c50d000221cc1d1801a800300043ef40458a1a05841d681e7074605fc29c87410e0a4a2c46d80910282079c0b083ad02fe0e8c29c87391c6a07b40a991f1008a1cec390870b2462466c2cd81cb0dee17f447b84cf018105860bf87ee81231434244817f075a079c1d18001003714e439c873b0e8238d4354870503da0f9c417400187461f5c28692310a7247c439c873b0e8238d4354870503da387c6dc8a4d020201140b0801b012200020f3c17f020621ca060c50d0182179c1f28421016a173c0478e9b03ce182c089845e87cf0de470f819121e905fe286903f02fd0f961f383e50d05110612a825708350eb6478817f8206143429c87391c6a3b9c441417d875a4aa208ac3291499040e081817d1a21040e0be893d02061c7c08a850d0a721d04382890106f61ca478a8895074a48c44ca8f6d077605fc3139263112505de44f88e906ee444a08ac7e10e521fc2081c93d02fa040c28692ab23c204f486c83a502ee04542208453a3ea1c0a220d28b11ae3c5446e41158fe21fac3f38c570fd1040e244871f0206143429c87410e0a045441887ed06f60e9491889951eda0eec0bf862724c6208a08ac50d0a721cec71c86a90e7212240e48e1f227e2adc08a8901238a190437c85d30bf611043aa8610820714343eb87f10392466c91885390bce17a439c873b0df21aa471c85fd1c3e471432081030ba6114c36a4afd9e2a24b23f6c8311e2a20920bec93d0cce24f43f68afd1fce14340be8a3505561eca0bec7ed02fa22727f3c71f127923661d088d895fb14c457e48d9854a0f2a3f6c93d0a1a14e439d86a90a6219d438f87ed105a44fc55b88f70e0e236a38fc50d207d1b5636a871e82fb2a3c95541778a5e172c05b8e3d03ee0d540bb817d0ece23640ef90df1e3f00a407b43c786ee0f1a57ecf1f15f904f62978fd1027a028c04e828521be07da09ec52f1fa204f446790df050a2362794cd590ee104f61c9813d03bd2bf62978637210e14a474190e10dc62bf47f34f1f8a5e07343388f290a520e6c741909f21c23f9c0958f1f15fa478c371925692b723bc15388ba91b338f41b091e711b1226e4ad82ab11353a1610980350062079a45fc8bf03ad289e08b8a27246d030e06187a09d0316a425a4e51805600a494b913a8187030c3d94bd78292303201fc03f031e3a1255cce952415298e7608a6304f90bde2d08e5081a71f4495580d317ee0bda454cb4318ea063c61b464f95722f5a17bd2ab01a60e2c17b83d88b27408c2c9828b11510b76788827a83cb194c327852521ad035e1a0824a81a74aac0f2843f255607948d192ab03ca14c40698e6d13260ed4129838b0cda10d431b8c692392035c77e8e8105ba0b6413d909f1e313a061da825307160afc73c8e8100b246ca069c1e513264aac59680d101a614bc1da8253071614c4336863718d2438474486490bb2110c8d6913d22764602744c25307163a22324c6490bae41728e6c0571d4d47269298b2a9327045c4c98a278b9e289a8c0c5310872139c95d51319d3e071a7a7c4431e9d39ee2be91808eb30d9c0888f108a4f157473d41e5a5560e2c0f283d305ef0edc29884350a4d0ab614482f7055a1d62890c20b224144ae10492971cb942d62d386e698bb110c62e8be100f53e9612a808c9eeb1dbc23d86549e43191c93b4c5d805a00a423f4be180a201545f04a1d9f4a12da3fcc20918b915be7af87f882f305e42b747f994761b9e12586e7048510de0738bbc83cb14c421b81e50a4f036c29341e583ca4aac1e7852f165a07e47ba915f1dee) (ReplayFast.packedGroup 6 0x251229aca7b0d521cec29a46438c86174e0008fe10a1a25342e9888c8e7f04648ab45d382ae174a392c3270686311a379c1590c523962359cf831f26031c52e8f6f1d420d5c051876702f63e42321c1770cc246722e9c3b10ef115c615487d289c315c43d844cf866231aa1a2c34513550e8615b83311e110c7e461894685d72b84419811d10a108a612c861482ef0c7c2868001109605dc4a685e921d618a411482eb116a000418f884b02ee08a4175850d0bd2189c875871f07422272175c2eb0a1a253424dc6f30bd10bae4a6850d0d660bac24d8637039a395c2e9887289370bac1e0894d09920e94298867109c224048eb873e85d714c415486450ff508a618f817715321cec35491030002253428685e90c52189c875884b045220541d0871f102108a618f817715321cec35491030002253428685e90c52210c18f817715321cec35491030002253428686b310960adc11482eb0c6e20346a9882e85d70f042988673144a288c72b882c84532a6439d86a922061d043828ecd0c86217a0bbc84b063e1434175877d099225a431481770f8214342648a190e821c144b486270f5a23641d087b282ef0c7c286877d099228643a087050e7638e41d28ed70bca25a4314878705d6212c26782290936236484281770a52239c43e83bd019e411c86d8d2282ef21fc0bb9047077a033c53690db09d6348a24dc50d0992286439c872512d218a41d28ed70f0e219c32288af087a1c7c44a80cf13f2054424d8ff1085226ca114c84b063e1df428684c914321d0438289690c4e08a446c83a111f908a6425831f05d61df4267850d09921e1c38f83a50a1a3b5c2f287bf113a21b4114899a8f7f143450c871f12d2189c39d8e390f7d133e28684c914321cec35489690c521ff42678a7b1085133e28684cf1431216e1b3835905d91ff628684c914321d04382873b0d5225a431388d111b229ec1d0882c8f7f0e84320477d85d60c7c000877d0f4e232c1bb90fd0b2d1df6425831f0002143438f88fb0742189c2f442eb90960c7c286800105d61df43df84c912d218a43fe8a8f0f811ff632187bf8f9a2a3c3d38927022a215a3bec2eb0c6e212c18f850d000225343c3877d0ba622323bec94d0c8714342648a190e760f04298867510ba1c1c3be894485d7212c18f850d00020bac321894d099225a4381c6290f7d190e2868643099225a4379c6291259190e2868643014e3c4c37987030e221ff450c46f395fa253a321c50d124e0ca4229885a85d70c7c425800105d6253428684c914321cec1d286f285d7212c18f800105d60adc4ab84c910e90bae28682eb014e3c4c4a787fd14321cec71c89690c4e0e9432142eb8a1a0bac39d8fe3143121d6286888e8de70adc3ea8e3910e9190e1c8837b1582190c5fc860b0b9e0c8c83689cb050249dc1b08fc700ba1bca447ca190e7638e41d2887586f62b045fc860b06462aca42dc3a5149a0f241bd885a85d738e435482b70722082419882eb05d2182c0898ac11c3e216a425c31f122e48343d3c7030e222a62272c7a714f61e52270c1cd0c8a395c2708ac4863f0c7c0008531129a132421a84e519c91df621e90dc8d2b14cc39c87770ee220ba18fc84b000221d418f892d12720d3c3148d4b02b21df448586870c8a396449a431f90ea212c000888f1f0624e4264831f11de033c4fc869502ea22ec3b38ee31d0624fa447c50d111d21d642580012056143449683ab129a132431489d6909721bc43a889b0992143429b87390eee0d3c48e84c90a1a14dc39d86a9039e212c55b8a7b063e242c45d88ef1cae13e4536489b8992143429b87390eee0d3c496885d0a1a132429b873b0d522adc449c32f122d223e49c8787110121d6437850d0f0e2232437c001129921960fb89a101ed218e90a891e904b18a40b047e5869e1dc441247aba1c23cc484f4787876227ea30cc7390a5f1ddc3b888f0892b0d3c43e413f8bd621ca04bc6ff13ca0f2a000c4950fd2000409f852f14da034c24a8661012e0e3c8b740978cc223448d3809712aa178429884350162412c5d244958f56219424a850d0c3243ac3c347ab90ca034c3f284958a1a18648cd85e50f56125443280d3000204fc1de8cae892b218c30c850d21d6218c30c850d000204fc43280d30f5612542868a990e821c14875920d229603444558fd11a19218e30c886501a6143443785390e821c143d683770b2e0ca43e047c586ee0dd43d247ab8c322194069886f10c5186609f886510ea1eac44787c5012e2a6439d870b027e3fdc29886750c32421a3e2cff70f89223e7fb80d311751eae43280d30a6202c43d5888f012e4662447c86501a623423d5c8650f56219428685390e761aa453d87968f57034c3d5487590ca1f82437d0d9027d196619a865890cb04fc2978a6d0001218e286886306ee143429c873b0e821aa43828a7b0b2e0ca442148638a72133e3a08705103e045445a44958a721d0446a928d116904fe09f880285570aac1bb89fe827f04fc3f48001027e198424a84ce904721ac2ea888e8493087c12447f18bca42e23f0c5310cda49fa187c21f215a0c640a88e75061d18561dc8f0a827f1854446412d827e04b43efc0c9019a003a30aca990fbe1f82114c637039a0e6c1dc82b706e609647b8822b0452185485e8d028d2b0ee40e6839704a6)) (q (ReplayFast.packedGroup 6 0x403c2e54719898635643f246f58f7a266c37a46df904a1ed2334c36512a10f2e336906887270e3c7f9417d82fa2e920f6c24f054a070e2f5810282fb22dc38c891a81a32074416409781a20b0404b8b2c81a3143404b817d11f9025e0688ae107261f844ef908f027614c419f807903da1b7c42d884f074623441e589570cd213040e181511c3a38d404b43cb87461cec3a086a91c721c141e589570a1e471490e885c90b70cfc15b821f23123ce48e5800f01923aba427c84f117a237429b84c1038605444a0885b2109237639c8e35123a39cc49c46dfa11e45020f6cae10fc201e419f839313be04ec26c8a470dbe070c0a881ed0746387471a88d112ae025e04b885c83db2b84847839313be291c0f6884f0a71216e958876a83db1ce471a8e1d03da0ea448e47e18fc22a6457083930e720cfc30d813b10b629241af8eac87270e4c068c0d1111922fe0e381bd09824822284ce371a290e4e1c98ab9202a22fc1bb850d132624b21c9cae111ba23441c9893d0a12233a46ec8d111ba1e0c068880c91bb21744a288bf15c22374261894d136a1b7c49649b58a220ddc4c9ca290a71237628888cf87460ddc29b8bf90e720c8c5149049125922fe45f8ae08dbf0ee436f48bfa11e24f23c1c4d314f51b7e10f8a5689bf233c42c44939196130c4624393a11e2b82177c15d02fd08ae15b8f390266049a114c0570f0504ce0e9822881a32b84068807915c20cfc0688a6d09d6033c68183bd0a6204cc1ca8675132619442c285c30bbd04ce57080d10e1a0ef48688631002a27e406789b51a0614c433888dd011e143429c873b0d5222fc42c81331c92233c67d41339442130475e8ce309263fc2068cd03077a2b8406890a107261b7c0f181331c9e13ac71e8f2b241e434428685310ce208ac67d8d7923d21f2487588c48457434429884de81a30ef45708d0d056e05ac39183331e723cdc11590d11c8e435427a80d1024e06f40888fa100563e2c1774d0d877a2b848688c751299340e1de8e6915c131d61f28843163f22d486387c094f30054626849719a91f8e00087e30fb529d677e91d28f0f13243c3422180de08840314a73a0ae1cea321cb1f0c8629e453a8a72891f37e463a848f1ba932be14e82990b4a3faa64ec1912571083e107911884b7096c14f4c61870614440ea4c578a523eb474d457384a60e442b94c47899a2512477c07311dd30664b181c48e2b3a5438a4c079da238725fec073001d2e963bd8770967338cc47e4b2d826e2232562c881054a21aa560c07920e104de09b8916957f0e3c73547ed9c721fb2549d2710ee1241e31880150c52241a15fc609057d23968af924889171cec22f4137891604dc8a3893c91b7130c86448cf898621523fbc62910851fce0bb87f6891704dc3f9442ba1ba122c21547f382ee38bc3fb41378e3e04dc46d41e191ca2a4c89a812509de078209ec1770fe504de38f8abf026e233c5604137827a04dc00048cf919e272e47d83dd87ca239a09bc9cb02da2b140398137098220bc1ee81bc8fc729ec3f14afd80ea03fa1eec32307b92076152881c95d705dc3ee4ae182ee200a56cc92d10ae209442949b59c9e1b7c051809d13692b164e58137139605b403981be958305dc3f74abf8cce0f048924ab9899a2312559c2a50f51271e0bb87888e4f18a41a78727138d2aa631489d0951f144433390e68deb0d3c3de46ed805e3c7a345c1691fa50e9e26c913084df14741be809904de42143b587730dea1a2c84642b5856a0e9c8de86ec84df175404c826f21092a160b2919e94bb290c59b4a5986ae3f5a526c0070006062a521d2ad0fa5290602b8ecb0e6928de6038bfb032e2b6250ecb39240a103459449ff806e0fb24fdc05f030527de00289f68cbf1bcc393865e8d2330643488bfd032e2b6a4f2c0a51e81022e283864901152776220850693af146c54e49cba1a63d9414249b59f8613b427581f903ee0d7c065828520b60442467d0d502d63e0c19988ce9367172478346fb86fa093c37d46e98ba61002340c2bb02523e42130c37d0dd20984340499b8e321dea4cac0791c99264e1ca8a8492ff0e6c29490891d09256e4bf90d2925718c449580148df717ac37d48cf818e01e409381bc8bf701e419c8b768207040c86a41e1814e0a1446781690bf5077e1cb9135014e077c46e81250fbd04c609881e0929f027c83991c100da07123a1c3a50e85235e33a88d692970374630490b93f2033c0b1816920e62372474c21f2312270419c88e891e349b465548ef80da003a474c0cd0192296400748dd80f203da093c127026e003a46bd087205a2a1a0ebc52506fe0e6491e81d70226023c24086471cc9227e19c918a913713647e247f58c521fd244ac5210cd61542108c211001d223e12782a5219913a60e4906f087a13a243fc299046a03f243ac51f0901219e839827e909709e4123483386b20964814477d8efa0ff240ac2b512951ffe1528325056a26d23fec51b1b711fee25b84bb089239c48b347e9873217642bf86548fa736b46f8841516711efe20082f323ed1ec63ff878787ca1fd23bec03d0ba51cfe12983b91ca5190e58f8a79146d174e2d78f5f053914d639f8ab685a315e416843c586560dd41e241778a6a1fa40bb45358ba605dc330895500023f84321850d11a214d442e47798e0e) (ReplayFast.packedGroup 6 0x1ed20b4c169003608341b28511075624b486a8f8302d6070c06386811d3e003c03981bf0982186429943ab8e1a247c55f893086cb08340b4801b1fb60d9449690d5038602dc2e5882686cb1c344228abf107508360b4801b03da083416d871f11390b6e06c8a130bf6272a106c70d0f0622d20f6c01b1fb6083440f882f03da210a106c70d1085070e86a8f8302d60cdc063868117fa2dda0b4c01b01b23f6c1f2885702d224ec55f895082d3006c06c8097122a05a446540d989b203620b4c3ab064a299a0b0c5eb08563ca2098c8591196072422840d98886256a00dc01b02c2036426f90cf11ed03660b080d90f91006e0b08169003643dc462401b81b2058400d8097026225220b4c0d902c2006c04b8131154e1ea43e587cf1dc5058606c8161026e05a40e1894d14fe14c433880970bc6058c081850b06ca25020e1c1370986142c1068f29120105a600d80d914be434c4a690d502c2130c28585330e721ddc1a78f2911cd058606c8aa7129a05a40e182db076e130c2858533041a1ce43bb834f128205841de8627250624c21dbc4c30a1626641b2d0eb11a90b6e261850b012e14cc3f6873a8387130c0e1820d0fa9070e04b87a51dc61eea0b4c01b01b2025c09841638f660d943ea4131877a073c31b909f0a52471c1cd902904b20b6a081c60d1a25036600d86db01b2040c098816311ee05a44628a93129105a61db838d0b9a438480082850d15058e8f4850d1e5223aa098c01b01b204dc36d813102c619a400d81310cb2058e06c86db11f603642f481368263142c081801b01b21b6c84f90e11d06049404e8faf050a3f0c7e991e90262218c91d413191da209446f41038036036409b86db020623dc286813109263ca2098c943049e0a9409881c31249040e00d86db08be040c24981688207117c00d80d9026e1b6c152824f0cb2058c2f581031251196628584c31e51117e00d80d9026e1b6c22f88fb0bd3130c106890088bf0f0400d809702fb14c446b41698a163ca20b1c32522020f1a098c2a5023f0dd43a140d994da27e406784eb09ee05a40b1876717a204c400740b5a18e22f200dc0b5023e006c53f80d902fa1b7c37c40d9803605b453f811f016a05f437c8511012e2a3c45285390bd21d043138705061613a4457401b823e02d432c801b218e137a00dc659026e117c08f8511039202d400d80970f5e1f343d487c30dea05ac19b90d501b2457c2f5814d200e368232cc45f023e02d40be86f90a22431c29c88c10e721ddc1a788af02d6196237cd0c7116d1b7e54784dfa4fa226222fc11f016a05f454788c482fb02d400d87c8823f215405ac01b0a1602d408f882d026e0ef436f845f09be05ac0be862702c2253236fc09714fe1edc86388a289bf025c26f86df218e229a36fc0970986432441288a089bf1b7c3e6445f812e25343db88db1145047e05a81c90a16047c09b85170d4e1aa43bb873b08be253492c8a190c4e13047a5843b0df1047e05a801b023e05ac28585e90c4e13a208fc50b09be047c4c18325163d137e1d2850b012e137c4d288aa89bf025c3dc40b58f1a02d409b850b00361e3c3f08a7f09be1dc429b873b1c722a6c1c9879910411dc605a850b09be14dc39c87770ee21f94415478f8a161e543c785eb14fe137c6d0478d816a0e9409b83750782142c00d8695243e3b7a34ac78d1c521e3a274c339215902d6553894d0a162a9c00d84df18ea02d442683bd02d605f4313816082fb0cdc8c840b5812e006c05a837502d614dc3a0870512d2165c3138323215902d640990eb0f21006e00d869509d202d428888f702d617ac40e8da080371a540e484e9026e02d400d8a7f02fa2484460845111e505f605a83e51249006e0e481370ffe006c0be88ea803704dc00d83250f79006e868839d06be05b486985111306006c08984c12136205c0df47ff826e07243ff88eb116e24cc37d891a8fff072440c892111821ffc47948198e321ef64578e2911c11c661a78e2706151a5627480b5103220a434a883d07ca214453f8e29108d1a5605a84e91052435405b85ca89d302d404b8aa700f2033c38684e90a221a5407b808f0a723a348bd4695920a243c1d58aa889d320f41f28850816b142c27481370d2a145c1bf86a70d521ddc380873b08be1c643de80b48e33117c09b850b10361c640b58537103b13044ca481ba1a20e740b690d307920c8c83d8a190c4e13044f881c5102f01cc14247198616238c46c88b08d2b13a4285871914fe1a5441587710e4f3a6454c471989d2142c38c90d90d2a1c9a38cc4e90a161c6439390d3016e172c4174727909220ac714881a89d3142c40b881d09d21c9c416d0c50a2d207640b8aa7019e01e428580b5103a20b42698516905b025c3c188a6903b142c22f873b0d52375c07b4817954e1c3456c47e1902e433c41347998f32433c4184743864a1d0a3deca7f12991c9e04b8a7f122913a621e84c30a66437439d40b589d202d439387b5a1aa436405b85cb11d91c9e04b87270f7a22e43da88968f7b474483786a70eee42ec32e445193361dc205ac0970e4e072455388b9013241bc35386ad0d521be4387873b016a11442994727826e2a9c48444e98e4e025c3de84c31e5213a444b4727812e1ef44fc870d02a21c9c27488ac8f7b04dc386882512051a5626186948f6b))))) (q (q (q (ReplayFast.packedGroup 6 0xedc554880684230edc24940d1876e0342099c391066604cc11582b71fde3ce410844939d4a006a05ac3b7109a1f1c4e183ad016907b628683b7109a07b43e3448b8d52122a112c339150a29ac0b7822480030edc00080d30035124651e880c88bf0edc29c44539372210a061c3b703c102fe05f80c2876f14c41db87e6887f16ac18e442b87ca1f02211cbef17d212345f143cb80a2060a1dbc66120d22b820fac3ff15ca016c0fa43af9f8607da1cecfcb07fe092602d80f683c32b840efc01b03c210fc00d81e111d2077c2888539125a24f41ce81df06f209221cec01b03c2242c44641e1967207841ce43ab86fe1cec3ba8740873b23f4298867512950e0e0b681be86fb149424085fd08f90786446926b0035077e42e801b03be2ce442e801b03c22232115c33304550d96244886284430334110430b867e2b0216dc4c114850b460528572857f074439f42ab821e0afa0bbc18d02ed0a9631b864885430e443fc426383a2478a124c6671451075631c86dc82830084168401b91a2050400d90c70fa101165e58c828037006c02289a910b9050603c801b06820b6c02289a90a62274c1ce885d0a220e0c0ea88bf0982044c0a041ef9832071a022cc470089075628888bf038a044c0a88f7318c105065398536808b006c0228531079501160228e83011e05044a2404586fa217428685370e761aa428b89448037006c02288bc82fb0f8449b404580360114298817d2106178433b80a31a1505f60be801b23d505f600d804502fa420c0ea417d82fa006c0eac50d0a6e1cec71c90851281028e2ea893e8037234400d80a305561f4200dc0a30a1a006c87587a082cb05cc72640a38146025c0b281d503de1ca428683770492098c22990f484c701e41bb8323064a071449884c12182127405b82a5113e2402124c15102e605fc192893083df1ca448c41d582ca006c394889082cb0114286809712fe420c84f8e83011e2e440b281410a721d04382830b054224920b2c911028314341f084cd1df21c2c21140a381460e943d3928e81471f4400d8377008a075409a90831f0e07bc1d180a302ca175413184c10281059684189508147006c0229083026a3e1c0f7850d074604d4051908504c61dcc260880a814704d47c380a303c60d641aa908307ca0924498890102ca1d9c3ef918684c742142ea876b187e38d41918c0683ab025c29881d502fa19c42f18d13225225420eac01b008a0754298817d0ce2098c8b6417d812e05f402241d586ee143490885370e820754382909f1d0623645c8888b07ca25a42cb887d10e6189c19191da84930e8c1bb88d904924a22131c50d07460ddc2ea894709864a2446788fe84930ebc37f41ef811e42fc44841d58e7638e4842889083870ce41244023804619e436840458036070c0ea83650a22011405b83b123dd075642681c3838601140ea80b70a2247c20eac1c3076e006c04c81d482cb059434041c3808a098c05b83a303de38d437f81c3075638cc40843ab91b220ba0e1c0b7103e0e8c0f786bb0f0238d437f809706ee20dc185884302d342442f28cf881a31dec35a873b075614da022c01b01a201140b48511085614e439d86a9092213920b4c79509be2022022c01b01a2124c02290cb02d2117c3d64169812e070c3d240458a22011429d8168808b144404b879d008a1e6a249c49309b2137e286868c89b30e8c04b92410d2a1f1454c8a291db21fc43c944938f16201428690ea89231444346445f8a220112228c509206d10ae43490c70f3d0d963c1886883ab14340b4880c808b14e439d87410e0a1aa46dc8e1f03920112068c93d05b6034442e84c103aa2a62068c3650856143406885370e761aa43f5442b803609bc131886b0122477a1b2c50d05b60e8c29b8f170e761d040a886a90e0a03441b2830b14f6227c4594365812e1d52068c0d106c90ede00d886c875f38d43bb83ab892245d2177c32505dd0df604b891683ab0de428887390e761d0471a86a90e0a38740ea90f502a2044c191900a86cb025c41a42db80362232137cac510e1098e00d880c81a30e8c1ba849d1e2e2fe40a8832501a2227c496424f829a074479f420d9d9226c20f6ccbf0a71070e86385110f6e02640b4d0c50ff9058638c8842808b0df41d28a3504c6165a00dc045003614c40b09083135219cc7b14161808a02c42988435026321747118b6c819f36441338d4e808b006c06c8fdb02d2033c098804502c204dc10688b1107e23ec0e483af049d05863868928808b04c40678169003603647ed816121aa3e0c0b580c7074a1a0474f800f00e62ddc0df8323098201120b0c8b120b220fa098c0cf02d2006c0f6813102c243547c1816b0386031c3408e9f001e01cc0df84c11dc622f2098c1ed0262033c00d82db0bf622d20f6c1690262033c00d8fdb03da0eac7ed884d03861f92098c0cf02d21c340988161916a42142ea809920bd04c638680cf00363f6c42140cf803603647ed8161019e04dc09888fa819f05840b4801b01b2033c03c80f7011e42fc465416182d2143c31e801b1fb60edc1a7877b0efe38e4344836502c21902127c24f04dd0ede0b4850f00363f6c53680cf00f213d4275834f0ef61e043548e390e220edc1c38e4b0c1603dc04781d90a66044c72a43b7869e0eae3bd8e3906cb421440f420d8386) (q (ReplayFast.packedGroup 6 0x47c74b888d0702049208fc1330c7a19bc0818097123e1f1c1a7877b0f0238e435d8a9b126e29dc08f88828267040c04b813312ae0284350888d06ea0492099c103012e02844a0891f0f8e1a841a788830f02057435d80bd03d50496177892c823f02f48044103812e0284092811f0c7a19bc2f18103128904961dc871b0a46420c09a84dd03c642c433783590a9e13d423f8f490b16187c73c8058823f025c38d80a1091204cc4488e83023e0492099c0970142255c88b812592fe028410f909f07360ee438d85230912073480f883305460af47d884e9152e39dc77a81c2823f0ee48d587610449034619288148177087c8c640a1812e028485189168143028404b80bb0e360f72050c125026e034405d80a1012e1c6c3328133026a047c1548ab2824b04dc09280a0826f122405d80a1012e1c6c4d680d10c7a0b043188365026e04cc09a85e32442246c45b8acb0df504de05d8097135a028406885230a5a04cc09b8661155a06b47e681f906aa407a09bca9b0a5e1daa099c5230a5a1d248ac8e2081a302ec0508097135a1c6c296863d058227cc752913500120ebc02d80d1024a1f2433282a9023f047c4924125824a199493e41258c7a19940b140d1891218c42f1922106ca0fd46f640a191fa1f4404b81330142034450f88d481a30aa475280d11291028605d909f024a3a0c841839b0c6e148c2968489039a028452f90291f9a021c2838c5703fe1132050d09f024a3a0c84186370552148c38d852d058212240e6925f0142106c283844d0c022a1c330811f125904ce04b80bb0e36122431889ad026d034621e851323760a4438b83510ded02ee09980d1017604f4439866502c2221c75290cf10d9058605d80d1026619941d28a9b0ed61ddc09f865c827b1e8405dc133074a03443e8813d1d4a42c404780bb21f6227205dc0bb0552398209ec98111ee199454d876b1c6a40da09bc365002904ce47e888d127a03444d489450a2a09b2068c8fd01a222343e880bb21c9034e0ae86291765034649e809701a2240449e809701a2224449e809701a226a4550894681a319ac83440b5a06a2b5204bc00112a5006e05b888e800300041d28ae104220edc0b08511155204ca000c0d10a2200041db809715c204dc12981df01a6006c1de80b5042214e439c8777069e24b2068c00115c204dc84784c2816b0e44782816b06661c8c3a58c6a803700045708211076e025c09b8391016a006c068813d13721dec24a413d89b203461db8001012e2b8409b842b003602d428782110722449c22980d0816b02d415b8ae100361444108849b00022b841088137211e10d2099c92d003704dc1db8001012e094c570908f072214c400d86731446289430a40b580022b8410883b7012e04dc847842b016a203c404801b074a143411540b5876e2b841089127125a000457083b7012e10ac09b885f003718dc15f813280030edc0f0813d00020edc00d821101a602d41c581d6816b0edc26980b5000205da09ec0010279075e7f9890682ef243488187b8816b0004215883680030edc0f084cd016a0eb400040b582ee02d409b83b700360e2c0eb821103da26e43bd834f19a20edc00d838b1fe61f020f6c3b719a21f520ebc42b04220edc00d886104ca0e2c39c8777069e3fcc421417782c202d41db8cd1076e0eac54c41618856217205ac3b703c202d2000c42b000213243ee40b5816a2b82000c17700021f6a05ac0b5099a08440b083b70036034c318838f026e137c2888253076a18dc260842b08be289c39d83730d520aac5fb81d7091505861c980b5876e078426680b503da05841ba83270b2e1c0435487870939058610883b70e3210ac285816083db02d43f983b70036084406980c386ca3bea05ac0c303da02d426683ad90de0edc2448cd1098907b62668211076e006c05a81ed075a14941d2813704a60e6428883b9076e14c433a86510ca63b6430987d70ac90eb61db8cd11fe902d606184e504220eb44a690d90856207c05a87dd09221e5a05ac42b016a1f62272c4cd085613243ee83b7003610ac09b884d0a1a46c48cd44cd8186133226cc42b10190eae1db87c7074a0eac3ea44cd876e133428484e509b214261db82110a1227ac39c8777069e142e66887c08a130edc00d80d30c62137e108842b0fee0052266c3b7099a137c272c5110a6e1cec35490e319a21e2226fc4cd09b310ac57544cd899a0edc66887d083db10ac0f644cd826e0edc00d9227076e006c26183a5026e0edc28691b11dad130e215884c893b05dc2158211075a1f8a215cae1056e127421583a50a1a04dc1db801b227208444e8862910f9127621583b7003614341d28137076e46c476c442b826e0edc00d9139042210ac249c3e510f910d61db872710f110ae1db801b026e44e484b8882856f0adc28683b70d190ade06187d0826f05dc09b849304230edc00d81df075904de10883b703c210d421582b7026e0edc668882e886b10ac3d94211885610d410887ee886b0edc0f0842b0a1a0edc29c87390a6210d450590af11e9124e3f7842b82ee0edc93e842a89170f9431880150fee122c492442b8986124c1db801b0716077c1d68ff30855124e249871f076e12740f0878489870edc0f089c6893b0edc0ef87c689170edc2454493876e49f2245c48b0a2d0ade1db86108457) (ReplayFast.packedGroup 6 0x39b4077827b045e077c14d40ef8062198404d83b502064254018838b1ffe39b41a08da707ae05240e880ef0aba173c08b880304a60dcc15591d50216114c2e781170062067429f8545230907467368341100602946d383d71ffe0524129838b00620e1408183b504fa476411d822f05360a6492881d1019a1f7c1b98ea7021e1172077c803070a173c2ed81170c76170c2e28f71239a03bc155845d94d20672229ce6d04a60e2c929823b18b510d64cb87f487af09440818f4d056318c414fc01504c331dc49640d5849a41d4121403187b60d041288803053e0ed41ec81031c8210d41ac83d707b62fdc7499095070a03841e0887f0192114c07f80b300223d54018845d1d76035428f855109ea39f424240d5954a178c1308c83050e01ac10386c30d8e1b9434982b1188a0354574445d81fe21fc06480b30062198c7af8a6488a70ed41ed83d906b2040c43f843506ae2fdc7498385047601d407787df08a641940c28f9088a70ed440183d7212a17846028a8100d622aa14fc45302060ed421a83d906b20d5c1c283ed07d641940c28f910fbe39dc14f445380ea00cc12880fe886b0ed41eb891710f60ed474983d702060f6c1919095070a13040a4906502262174318888d002a1ec48be924d02ae28bc49741038206198482643c58aba49ba081c103078a0ed410f905306b245fa215ca511119040e04b8893070a0f1431382511e9a0cd41ed8499111a040c4a243e5829206221eec521012d0f1619a83b91e1a0d5c10f831886cb18dc1b243ad875a38921dbc59f1f510ebe2bd820680d7046403543ad9a5200dc71d42b5922e046415a43a187423084616841318550e861d08c39080e309a1d0c40d07410eae1f48ec50de10ba619d82e887431024612439b8a8612821cbcfb30a9d0e0e6c08d8708162c620eac6510ca607547ca43818662296a1b2c13301350d4650e92050832103c6e5434f93d225ea192ccf715f2065c62a430f89023b0c60742ff89da3ff2177cf4d07dd0b6e29087e8856f314c15b8af6857b167411542b7831e3022159cc55031e302a130c261191215dc63f42618af615e466741cb894647f20ceca370396063c0ce8c4e83972bcc0c98ade834b162c6074169850a3f3209ec36d13b904b6802909c80e701b403980f501e647b4477401b812e006c096892d0652265c0c68489030a0f0442e888d168a1adc39286a5027a191408981a5128904b600d87d110ba369c4468b451c6a1aec37f8781025a255c4688377078204cc8a9816924f504b65a28e350dfe1ad41d181cb0fa2369c46881cd09120f0431b839b1d06427c04e81130d7a25141d08ea1122e0cac6cf83c50cc249ec1308a87136e41fc09682b30c26185c7c58229056d0ad648b806b823a214a00dc7d1012e0af400d83bb00d6217200dc7d1012e006c496885d02b20ca43e8818d070a0f046d384890c6223f44a288d10c8a18a448b834314e20ad215ec01b078221744a286b30c8a24b448b81331a95006e42e8097070a006c4968c3d0cbd006e04b838511fa369c46883c1077601ac3a8813300350ade1dc903c855314ac26d8f56854714844b84291a0e639ea13ac27516122c3213aca83082a103c6aa426d961e09b46b284191acd09b620784111aed05b686c838513ea434c0b6895b018e4adc225800f11de0e0c01a86630d3a07ac25d42659d0619ba0b3c1670252426a112c8c3118d066e94a8adf03362fea0e8c22503a20d6c0e787df019a141400f9053005e0604401822b939e25840c789e2844b0d041da835b07a505de4aa81771fee26b43364177a05626b40bb402787220dcc8fc8027014a0d5c896421187fa3eac51d41ff8a260f8422e4001800223320f6c00109a907ae2938e7e83c347cc722417987460ca40aa81fd1dd20d1c17f40a7a35646d4053817904fe3b049164179a356029c0ef839706ba48dc1298e5d02f246ac2d28e7b0b7d05e64e091ab24a2087c8188431086623a4079824704163b043ef864302f214f42a1844708da183c242417b984630cc2048c2882f305240bc84e2814f078488a80a71382020c0f5817b131507ae10f83b9099e078481581eb014e034440191ab0bca025c05481ed03fe0dd419586d683ff445c44141eda22e21da0f5c661236e04ca0f0c9c12356078413a821f03c6091c92a8e770b7d078e04180ef234107868d589c1043e094c1dc81e1019a397c83982bb06e639dc7db91d883c3020c51891a91e324684751820b1f6e15f412341df84a646bc73241d7800a000c16880de83873c4472e4177800224aa0b5cab104ce09a45bd413d8a463a7209bc097129a04f41c2871b13ea04da09ec13d10ba05ac44683e5125a0ee453d86a71c6a01e419c821f21d242d4187416b911a04f412f927b098e23f20b1d1a5118905864f49291002904f6468813d129a22341f2892d0e3a23a447e415da0e603fa09ec00112a627d438d890b129a04de1ff80dd0c6224b447e8c771391049652e82db24461f4a081ce6f14a10346050894d012e148c219909c81870dd454440a18142428c04b40a1922e028408186610dfa040c04b81250cc23a5c061892d01a22232061c48901850496050809702061984092813392ae199449e41258772148c0e6839b21062a1c84385850c460af408fc2531065040e0509099012e040c099863d0cde))) (q (q (ReplayFast.packedGroup 6 0x3bd403c82a10472200c15a81f2824f015c04b83dd073207bc0d18f89024e195432882c7052a08fc272807500de41cc16e412780ae07bc0d18f9907ba1fa440180971b4e038412f861b024e11d412085bf05de08e42d2850503e7142c6098c1f182a492c60e412783de068c02b861b047e025c7a68fcf1f323e2440180651b4e0f741cc8f1b0aa60bfc23f866b0c8e044c54b827d024e094c4f480dd11f233aa0f7c07900ad068e04b8f4d00ae369c1ee83990c6e200c0f986610cd6068c32a85d9049e14fc7e5829505721d7c22381ef00ae29840379072857304f45318484852b025c29f85cf022e18dc232860f054a1b8c139c08901f5093e1ee8399012e369c02b880303e6198433581a30caa0bfc82741a3812e3d3442e851b00ca0f74305861b122e1414285837f049e3c6c91e86ab0d4a1bac0d182d50a1a0d244eb424f9eb611d47e5817a83e7025c7a680571b4e0f741cc86510aa61c1c7ad84751f9607be282817a83af48dc11f807500de09ec788844104c611b427141d5854a0a020d3c149245604f472e415da46e0f741cc8637001a111c045412790ba245c285851b034e48f2088c945127a223435e894c820f065c20a8c7081973d3404b405780ae0f7408381250fd2032c2d485be8197041c537805780ae03f2060d25522d1015e04b8da707ba015c07780c10196427409b40cb824e015c06680c9012e03bc1c28107001e0afc0658343064e0d3c0c284a90705032e02b80cd0192003c08880cb07ba18dc0ae826309c5057602b82530732175c4dd41278222032c02b80cd1cbe03241298385012e369c1ee83990c6e049c0a481d720aa003c71f922b0a0e106c2e28c0f061e09f2093c1110196015c06680c9020e025c6d383dd0c6e427409380ff007a0294532824f0fd217c42df41118196015c0668e5f012e0e640778253070a0f7427a852b0a7e194c32880ff20e609e415f815d18d20a540ea811103de06e412141ef9636090a0eac1850366090a0aec39906be0ae40ea40cb80ae0334064809701de0e1408383dd0732137426b877d14ca1fa42df855f0b4a106c8d58185019614fc328870708ea1292065ce5f020e0f7431b846d0c1e13940ae4057820e025c1ee863703de137426b803d14ca1fa42df855f0196015c520852d018e07cc07f841b1cb641ca065c3dd020e29943f4809703de16fc2af86370196397c139852d018e07e407f841b06be41cc3078f9084e7137440184d704e5032e04b81ef09ba200c26b80cb04e703746758c4d027f04fc0ab88f883df041c04b8da707ba0e6431b81ef13ee0c1c19284210e6a037c02d830b0caa19442e785d70a7e045c20d80ff0a0e09cc6348609089a4274401814709d90c2e1ee810703de108406f805b14ca1fa44f7873506160fc2252c343069d0c2e838830b094a200c276caa5189a063c57841ff898207fc08d894483ff07fc42a4325864a108604f80fe864b07bc18389f7012e0f7406f89ef00b60c9433590690cd642042714325877e0c942108975012e369c0a3838088430f740838a650fd20fc686b85be864b0f741b1835f012e369c1cc89c50caa1944330853f077e03fc152827904860ce491582f1077e0ce42768802860f003400580de83df025c6d383dd073218dc0e78a2d0a5a031c06580ff0aa241cc052842103de0c1c1af81f3064a19542eb8279054a098c08482f1069e04dc1a1434f837a200c1939294864b0f741cc864704fa16341878ef30412188a187c4fd083604441739020860f073c04b8c6902162b0a0f7c3610882396a083c1070a2211c40f74107820e03f2177c0970cd60f6a083c10703df03fc1ee839907e1041e04b83dd1e36041c8b981d70edd04be05282ee820f025c09781ef07ba3c6c1cc8107014a082a0f7c1ef01fd041e04b83dd1e3604bc6d3839901fe027c401854d031213ec23d81450caa002c083827904e6037c6348295048504be09780fe8417082c177c9cd13ed0aae00682a4825f0f74155839907e202942888097138a03f417f830f05de1f7c15f8129025e0d0a177c0fd05560e6428880a507ba025c17f830f12c619542ec82ef04e6027c78d85cf022e27146d380df00b604dc04b80dd02260c8c6d388030e6231a41df8307064a42ec47c834f027d14461ee83990caa173c08b8651012e14fc07f809f07e2118415242ab8b1603fc05283ec8287050c155450f90ba245c28d85090a69143644081571271142e48b8509865624f2282c9170232217227bc9c1030a0882276c917056a217428d893d0656260a272c447090906963b781a507d9112e27e844b1f4a003a0efc0551f72077c7af84df977223f226ccbb9255d135645e866b11a9134e94f8cd2899f1c0c3e644cd9ba236cc2058b3e89932adc08c81a6898f17e40a044c580be3b821c2c385012d056e2428cef02b5130e04a914281b30f0406c8fdb026d12ee0ce880283374a5464e819a893b05240cc8802893713dc2a7449986f2442a24ad2010fa1096e20d85c904b512461f6925b07d5122e2a5809688bf0bfc04b445d8a9a025a229c74f1f4d02ee1dc80ba887b146c21e86f687cb245c1ebc9570c1a2512155c61b23fd009e72f80268533322c8178e4285273a1c2ab425986ce0a4a046c25921b6023414c8e771cf226ca0efc5d31f2d07461f2880281df0ed484a838b04a6) (ReplayFast.packedGroup 6 0x12720bdc09700ae150401380f507ba0e6431b817b027a05b413d417b80e6025c02b8541010a191c2ec8da7004e0e640a280f5246e11342b086090b7e09dc1d082f10569021602b802701ea48dc04b83dd073218dc6078281088242ac09e4073812e015c0138399028a03cc07a83dd010a120c23f8c8f1e9e191c27e807304fe200c05a816d847606620a2c02d034902d602891230ea6060a042c6530a9e26347ef4027810a009c10883dd0732009c05a812f0bfa29ba0a1c7df053904be0e38189100502d60428027012e015c1ee83990c6e152429e86530ca2173c2eb811700c6141c2368ef31e06113408481bd0336200a042c027012e015c6d383dd073218dc29580850a92136c26b86530ca2200c2e785d7022e098c031839b03363ad40a380a5052a09ec1b08ac2810b025c295802707ba0e6431b808508860df409e824f14c615bc25a8e7f0c8502161ee809707320eac2958637010a0034005826322b6156c2af862f0b7e190a042c0970a560f742a78085004e025c6d38399100607440c48147014a00d44f286472151021604b852b07ba153c1cc80271b4e05b40e38295029a253c8ca4027812e015c6d383dd073218dc01386550ca2173c2eb85d90a82152408b80630a0e02141d5809f016a04bc0b68143037e12bc0b8864320e603dc11e820b05b9050e14a833f029904be2a4809f016a15046d388030286051c09780a5052a09ec1b081f303f1050e0f9819c816b47ec12b409f821204341134085812e015c1cc83dd004e19442a086550b9e045c31b85d700c6141c2a485d901de369c1d68447088a15940428a630906027c097827b01e241cc05a83850ba613da097c2e11c5902d65318da7014a051416c80b515ca29ba05ac16906620efa04fca63013e173c08b813b027206ac74f8169016902161ee8399004e195404b80570ca217641d6854901de369c1b08253010a09c407b839d02f61dbc0a1812f158605440f78137100507be06e81ef11f2132c28741ef99ee2be42078cdc82f715245374165899624ea013c0ef012e015c1ee83990c6e009c0f7824f03fe184c30d81650a5614b42a0865302f6094c042827101ee0e7409781a514dd05ee296852b14c611fc14a817b05050a5601a812f0dd90a0e2958a63013e14b427d8da7028a003c05ac0b51ebe0e7491f884a816b06ac19c82210169027e004809f07fe09ec11e864282cb07bc12781ff0c36009c04b8da707ba0e6431b813d14c611fc0b285cf0bae191c08b906b0a0e106c002800d028905960f783dd004e093c0ff8097073218dc09e8a6308fe186c0778da7050209f411e809f014a190c0b283ff001604dc0a2416582ca157c1fd8263001d0596200800b1eba05140b29196849f025c02b83dd073218dc2ec858d0ca609f42a0813c83ff0f7404b83990756009c0ff852b04ae435c172824f14dd095e2df83fd0c8507fe1ee809703de009c31b813d03fe141c2a783990c8e0a0413e809f05c6408420d41ff87ba18dc09e839907560d8c72f81170b9e09f4279823d21ae188c4c283fd0bfe0b220f7c63709ea13f428081ef08ee2b1a0f7c1ef004e29ba0f7c1ef0c02009c7af825703fe188a12bc44308d6093e5728227837e12ea0ffc3dd0fd2499a0f7c057012e0e640f780270c360a0c17282e304fa09fc1b080f10ea20cfc1c08803033a06140f9c4af14dd07be27a8027012e0f74323854e8183037485d88631c29009e04b805707ba0e6431b85490a7a194c2e785d70bb2045c031846d1de6009c311856504a60b8c13d80f10181018e371841b011203da013c3dd0732015c04b85490ca6173c08b85d9146614f43058da701c2097c31b80dd004e0d8412a8441027a02142368ef308763c0c07b82df03f2037c4f783070076016c22684db1006018c093c2b315f1018e401806319462ba42058ca080c7269c0ff8bfe804f0f741cc8057012e152432985cf022e17642eb8a330a7a03bc31b802704c6049c07886e320e63bcc1cd925d00c6089c2b2412787ba0e6402b80970a92194c2e781170bae14f431b827b01ee0b8c2f392290a0d009e013827b073a08f481340278b9e045c07886e3004e07dc283846d1de63c0a013c5cf022e027c371850708da3bcc271844d0c46002c19983bf004d03be04b80571b4e0f741cc860505de42542ec836114c6044407780a50dc609e41a0909507660d8c1af89c50cd628b440181270a9e14ac0c2819d05ca05140bdc00b07fe29ba093c9c50c6e14f4283846d1de648ac174862281df0e6402b8097138a0bbc84a836102220ecc30285d701de03743358a2d1b4e09ec07b82e3060e27dc1a0823d045e200c0a28181033a14f409384d70bce435c8c784be824f18c41ce84e30b723b92088c0f51e01015e04b8057024e04440f7817b257a0f741cc863709c614ac8408647245a01bc839826304ae26ec810411180ae049c04b83dd1e3615342a9852b0cd604420bdc09707ba05ec2a6852b1e36049c02b89c5022304440d1c079100505ee1ee83990caa173c08b8651024e015c04b8da70a7e05ec01481b7028e48ac155417b8346025c1cc83dd0ca214fc09380570caa17643b685cf022e175c6d3863700ea01bc03c880309c6098c839800f01f6298404482b5094605ea0d1c3dd073219542ec8651012e271409380571b4e038412f8f990482)) (q (ReplayFast.packedGroup 6 0x122404a869d041616a463d84012026000c01d8205242e004c583896b16222b5c571802503ba2b6c3488457020207b4396872b0d3619f434f8f8d024201fc0408f9b02be107416282cf22f60ea435741dd8b5216fc00985a90802000c90b8b070af63d7c580901315c62c444b7896d0012156c2bf8b1308aa084420d8229162a08547bc818d03ba45e2114c45505fa16842fc87690eba1d5c2e8874484232c4473d8ad104d62312009c5a90802000c90b8f5f2026122434e84151ab6318c5298bd30422065c73f855b0afe35743428c17042a2e1c79986c10025085625684b10b5210040058009083640e419f88028423005c6ad8c631a4a357c2ba82fd0b421d3436586cf1d7e1cbc10387690c560b046ae85f71ed5081604a820b15d216a420080030012404c63d8f8f082a005c22784891ab6318c2ba8197100607b455d872d1d7e3ccc102868f170d082e34b809483ff2c2c20a8d56812b07fc651840f080e2c1c2c0901915a2082c762876f12b20f9c2df8a55162a0974246802708721e8c42c80950f99082e651840f080e2c1c80c8c7b162209fc2078407160e4064568826b11a107fe585840f1ac507ce2ac8f9683df1d3417e848683d33f2c01e80fc83bf10d400a41d7967a37ec2088dce81573d4c0558fbc83ab0fd466a41d18132175421341a38346336467984071991070e662841319c906d667d8cd3082634120d3c5c102a5069601684908347068c20684131985068e5468cd683372f0c5df8407177906261a2873c82f7147c4f3412d8a560bfc0da812c82f313bc24d416d8b32114a096c4db025905961e08136814b029457e4047808e0eda0b0c0e101a105762c0876c828f0a8c04b414587ba48ca09ecfcb247e0492095c2751daa09b2089d01d14c9044649e811112ae0dec09981fc822324f40f481111dd21aec3c0812b0cc210ac0898c7682573ba435b86870e0e251437981131299044648b893d06522054088894c8227025c2958329072a14840aa813d022625142a782a30ca625e4260913310ba45141f08cb2822704f44a2832902aa0ea433086a310ba3ba40fe90ff02f20f34741909f02561adc1a383770bca085414581130dde234447e8977060229ac14e84c10c4e08a488e413d812e1914832885d0cc20de40fe411182aa0bd40c681e9012e0b042848343127a0dd43928f550222419433081fc822306343d58eeb056a3002085c65309721932084c16118cd03be40184dd1da90216295839680e70f641da80da80c316dc030852b080901b613c85de80af1f1c19587b8804f015c01380f303be009c03c839907ba015c04b806d0a92194429e802701ea369c31b807308ea0212039c39900ae0f7404b806d0a921944013853d0c6e01cc231813d022203d432985d703ae0514645809700ae01b403985490e0e200c077850a80e718dc1cc83dd012e015c01380f500da152432886530bae01cc08483232255042629e84e304c603d40eb829902220954045c07506d101ce31b839907ba025c02b802701ea01b429e85490ca2194c2eb81d70bb203cc039825304f608c431a829c80e701b4045809700ae200c1ee83990a9219440778da700e5022e1cc83dd00ae025c29e80270c6e044412a844109c601d4037872080e7037414c807321760cac48b4073856a302a036c057004e03cc07a809700e601b4045852d0ea20eec432408b804e01bc02b802700e6022c0368a97005203d40848fd90385042604b80570732009c039808b00f2200c0a2806d152e03cc0778da71d8e111c1be810b04a603740848241046a2a445dc84cb11f5042606e81091f9e08e418e810f9772272a085c09700ae009c1cc807901ea0514401806d01de09ec088823f02132a4464584cb22120592045c02700f20e641ee809700ae022c2a0865100e6009c0a280f51b4e052417389cd01ba30f467b8ccd080e3372045c02700e600a404b8da707ba153c045816d028d022e02b802701ea48dc1ee83990c6e0034084808a810b00a40d3406d804e01cc014805701e603d404b8da707ba18dc2958085034e00a403681a9089612da042c09700ae009c1ee852b0a9e0e640a280f517c234a40ae8f2080e701cc4a2809700ae05b4401802707ba02142958399028a03cc07a863709a2043c08589871cca1fec89785d704c5043e3a8836104f608fc548410b812e009c0b6880309a20e640a2810b04822a42085c09700ae05b4401802707ba0214295854f01ea48dc07980ef0c6e06640288075232a112c08784b506220c4c6344085804e01e4085809700ae200c01383dd010a153c27a83990332044403a806f0eb1042e04b80571006009c1ee80850a9e14b41cc865100e605140798da7016a0614085838102f60d840c4824104723f3c18c418987420bac2658a9082f70e0402b8027073201cc04b814501ea369c13d823f056a0e82042c09700ae009c079808502f61d441dd82b082f7009c028809700ae150407a923701e60f741cc863702da02d47a9800d021a043c0ea416d80f2009a087c13d021a3c42042c0270346015c01380f5010a05b413f4085804e025c02b818d010a00346d3807301e615041cc814501ea48dc32382a514c2043c0c489cd01ba0664120823509b20e82042c0971b4e015c0138073031a15041cc80f5010a191c0bd835f06c209ec0c4c23b05da) (ReplayFast.packedGroup 6 0xec19c88030662245c04b8323018604dc4a288fd01223e0c1dd86b3158621740ba851b06fe046414888d1013207643548701078e24f2048c93d01c202444eb801b129904de09c809681870cc448b8097046e0c8c2c0857f070a04dc69489350186221209bc339012e08dc2c0857f0ab215744a2862d0a3e1d941dc8385053a422c066836706423cd42728182807709c412b809701c20f8c11b82410b0616042be85bb0ab2157409b81d10c6609840b68d09083e39dc14e821501e2152401d41d1812e0f8409cc5810afe095209bc27104ae025c1f083e3048216042bf81370a4e05b412a8260826f04e404b85810afa15fc33781451ff20d0c4a28d29026d04e604b85ef01c208dc12085830b0215f42bf85bb1fba074429382151a5223d418f81390c9d085613082151afe34846a6828b07bd09c612b809707c209042c0857d0afe19847ee89451a5204cc135c09704a20cd4318826102d9095e1f080970b0215fc2ac83fd04ab34a44a2424f817615240d1423187c23312114c40b1b9d085670b8e1b078a39fa109c6430ede07aa108c3531f922b94733420b87723eac8498f36840b3b140f6c647209d07ae0f581ed081a10445a341ed965e10646ec41eb969a383c2078de083cf2bfc66981db8816338a0e8cb511bd2102c6e040c18c6242ec43180c116a6103c6f541cb83962cbc5a384071645072e0e58dbb081e368a0e5c415081637620e1cc83246a009458e41c188222bc2051c0a3117506d680d84910805044e0898af08237244c08d883882fb2bcc2068aee82cf37e46db8415168501c657a807115e5058e812836b01fd04ee0da85470386339a09cc0f11cf503a628d8a7b20c60742072cd611ad2102c58b40bb99aa33142048ce681732d0c2058dd481030d547c2407188262bb201cc039174e2e7c2038b96807300e45ca8409173900e620684131725007604b802300720d0405d801d002a098429580e900e2455412682450ab216dc03b889b010101c607080970072025401180bb003a005413080e901ca02e411880708173035c74a80b881d3025c01c8095004602ec00e801504c20384683915100e3036c06e84de803b07ac1a086311a0e3c9c293895d01c2446c00e807107de3f040d1407180e228ac10940bb812e0d041ed866b004602ec00a86310a4e45742ff91971e76147c22191490b4e04ec146847e8177025c01c802301c2189c13080bb0682341c29583db0cd603948f991550b1a18742248401096903962198f4c81770d041ed866b1a0e078475d87a280e318c4154852b0a3e110c0388f9f23b101c6318844320ca3a9428f82a90a56141c038835f06c20f3c0b3838b1f3e1b1413e808714621cda038c6310552149c7348f3b075900e601c8097076a0d041e9835d06b639b401180e100e20ac409c851f076a14ac68384430a0e3a7c76d8089011901c604b8039076a0d041ed8e6d2132425473483c10046025407081c1038e0544038807700fa177485980bb01622a0205dc661103e1354455886d03ce405a03ece3b244a21d201cc097076a0d041e983591cda426484a8e69004603842f18039038e01c403b807d01ca02ec5b38b6f16b6116475840e596ea02ee79e90250db21ba4049c765034501f603e809310b901f673683db0cc20f0440f84d502c622aa01cc097076a39b41e98e6901c2076c84c90950bc60f9404a80e116ea03940748bc915f601dc77e814c8047025c01184dd09b605f41ed866b00fa0f143188e911cfe414c19780bb248a1db41f2803880fb008c0be83db0a92038426d80a1012a00540f690530766490c0e58357063208e410f807c83db136c13041cb81c202847f983b306ae0e2c18c831b1f5606c407092011656453c532417d8682008a050c0a1129901261a0804901ad05b66da8dd308162d02089cce7082e331205dc24b049a3eac05cd01d204d02b606d8ace80fb0384900914d1655008e01181dd00fa0ce410f90e90dce169c2d290a680fb025c26d82b0809309347d581128073333c66f84091a01008e04b807700e206ec0d881b701c2137426d8161129a02ec0f685430a9214f40e5834d0172008c0728bbb179a0f0c94d4023807208e47d1823f192a300c6258cb516d632040248101015a01f4011403980722dac5b38b711f5615b45b1816d16b900e605691a9010e05f47d591fd00720b0a0beccb519c60f0c0be40b9869a0384204820501ca02e45b88c51142e02b48d48497010e443c00a40b981ca038411c823f01722d746218c410162097c93240b987f2125c00a83e7017232f46488aab18f902e607280e1041602e46048aab17fd02e608080b8841732345b08c79078602c412f82ac8173038401186d100fa02e435f91a10be62a7c5b1420588122eb45d58bbb178a08e411f8bb7176a1ccc2fa86d0839701c405d81ed0a7a150c26d894d02c2137403b81b101c20d341b58a05177a31240728b69015a46a4043850703960b4c83b41ed836202ec6268eef01c2136c4a6816109ba01dc03881bb036e0ffc1b580ad00fa33541fc8cb7180a331408084090046339c11f8c82817702540d884db13fa0ac405d876109d1057e1f481a2812b02540af81dda3ae24f20afc09524d6048647e82a711a1025604b83bd21a21c6c158408187de068a03fc03314c900ee5cc8ba3080e2ea2009c095247e)))) (q (q (ReplayFast.packedGroup 6 0x1afc2f98107153e36746e88dcf0596011c20f8be3122e2e6c4de9162820f03846998d411a6e34fc20382cb085234ec5e789170046083c92441018ace15fc2be8581002600042c18c8304ce039436186e51cee1a0c15740e58076080c067d2471b0102e614385ef1c05020612b8d5680cf02e46db403b804a257c06790111ae2099c702400182da00ec080858101ea48bc08080f51cf600ec009806705de0944000406780ce198408080f51cf601bc03c80f3007615647cb82390b0616042be857f012e152407288031502041c0a28ff9181e207c040876504de0ec40cd8c9b06de275c44b41079006152408390ef09a2132c0b58224820f208c401841f07c20894694848311923cd4265815716bd019e04b810100260f6c07a8e7b01e600ec2ac8f9704721b242c185810afa15fc2b38fdd00ce041c0918137033e18fc53e88d4833f107c5c74137826e067c0e5841f1701072e165826704061afc20f83f70be62e145518b58833f34c468c8aab17b904de31f894111a60f0c8824123883e2daa083c0f519422344133826916f9019e55a81071b8e36946ae8d85078634d402689a700ce370a083c41f17062d5c5d08b8b15562dfa01dc57d0b02004c3648101047215647cb80970246041c1ed854900761d949538e131bce101c6df41078afe271411c80130b0616042be80f301ea01e41ed8e7b020e410440186610a922a046558137103e067c51c88d48247048c0b6c6c90fa1048e2bf857d0b02160c0098101047215647cb809701e603d403c8e7b1006048c2a48a81195604dc26884cb118a05ae69488ca826f36ec68e8dd917e649946a341239a162a0447888bc820f34bc6c48d831a2e35445ed816b24c9040621881010a9205b47af8581020e048c0ed8afe8247130487941078202152400983db0afe15f409c8132820305b47af85810afa15fc08081071fba048c7ce81ca824704dc091410782da3d7c083416d802605b2083c6610b02163c57990f30816335a080c107020107761ed8132834f06c47a98ef682db15643734137826e103c20a8da8826f2cd42038b26820f041c59284071661048e57f90f30816377a083c40f082a3692080cdbd1bb6102c5a440e5951607ec607866e807f1d943378c0f06aa398a01dc3b507a61d9473140178b4217e40f740138076005c34e80130b0200fc21b803f002e004c11b85830b0215f42ad8ccb18fe324c13390ed137e333201fc2410b022bb200bc0170b0200ec66140178b02090401d8aed081e005c2c0803f0076030e8778096802f025c01d82410b022bb4661857d0b0200ec00b8cca80cf168c02680e50dc1005e2be857f1fba00ec2c1858118fe15fc2c080130076019c00b826713c21afc2f98a9f0cf625941438101020e18fc06141078bde3712080c5ef1b85030e01f80130b0616042be88d31cf6411449f857101e22ef2033c237192500fe2c08241046e004c2c18c83007e070c2be813713c21afc2f9803b163a34cc6ce867b153e03946d8403f8186019c2c18c83002608dc12085810afa15fc2b38f7d007636bc58e8d331b66308c638826702020bdc01f818f024636d4011844f094e138a061c583048216040e18c83002608dc2be80c3007700ec04b40c3818636ac6d78b1d1a66278435f86c70be61a4c33d8db120622f7c551903b0b4236d425981068187030c6d58b1d081e3672061c0c3082a102c6e440c39652101c59b40678372030c2c18c83002609042c081c30afa04dc4f086bf0be6019c4014137826e36ba033c013046e09042c081a704821604009823700ce07fc33d81d90bde0a1c10c82170b420bd40ee816c83ff34cc2058d3683bb157433d8e7103b308a46d841a7963a2ca458280e7153e039614385ee818716042be857f018615f40d38a0d01c9069e8ec856911a1030e0618cec81cb156c2ac8214818706e423784e719d215142908cf10c7e08c44a34013994a030c12085830026329a061c0e50ab210040d385ef0006002c91f8f471efa1a741208a1b012e280c0618043067607640a68803195a306a0d3c69d046e1d9414e40e58482025c2a485431d161604072813304a210ca061c1a70a92030a0d3cf7d046e15f42bf85671ada35c46328f471ae61d946938b03034e35ba061c57d0afe3f740998cb0808307743e8403b807608dc12085830afa10cc64180c304be4764513895f0d7e17cc02081ff04aa1d9407342558ab6156491f84010a56002420d84a30a9907fe2c0855b0ab207fc6b58b0b0816358c10ad23f080249842514041848208dc01d80c305b639ec21985590a46147c518840104ae00ec219857f0b0209042ac8e7b1462100426685831906097c4af86bf0be608dc2be80e70bde01041c883e481cf039c5948b051ff62cf2073c40b045219ec69b40c38b0610cc64183e10b0215f42bf855901ce107c06186051ff2303c058835506b239dc5c4829b09c1030e20f843307c228fc10a80c30162095413382579616102c6b14255947e10cc1128d29129a02841fa880300d22ca210ac2f3080245dc7f440e79ada2cec09b923f05e610046948beb22ee039c02287a883b30d040a5842483a319842a38f2c8273025c2a48fdc826f37342058b3a81872b4c2058b9a81232bc42058cd4807709042c0857f012e095c01d8251138a0cec26683e51a5209aa01dc27107c2) (q (ReplayFast.packedGroup 6 0x76c12e804d0396068a008c1cb002201340f985a9037d00460c584bd036a01f401581cb03da049402a9061002107b60158432831706d40158433031506d601581cb08660ba203ec02b039610cc174807d027900ae0e58243035600ac7cb824e805706ac12181cb0c8606d4179802b01ee16c42008f5f0bc23fb4123909f05c2180a0e5c5cf1d823b14819876f0b0e3ed44c68205044e001c00182a103da088c0d582430cc6045c2008309039601748b242a183b60f4482885e0844710cc0f64221969638442088ddc83db3b1413b82a108be07b2102d033131a04ba0bec17d00e107ce0d58432839709a450d82131d8a08147cf402b835600ac4c68a1b039500ae2e78117048606ac50d821300c607440f5805d0c863b0476290330b0e3ed423380d5048e089c184802a83d70bcc7af884b01ed07667a982268397090c7cb81a2836b0d44092818b1d89030e038817d0832105c061417d99e61054664414182fa10642088cd680ef04dc3b7400f87223944888800e805729841a1401180f6072c008802b005201dc6418803036a37dc6188dab0bf2116c0a041b589a237fc2098db5098e308a0d5c24300990676147827718b9062e0658f230279036606c807703920fb41f581f30369062649e87d11e5e21720bdc45111a103660a981c9051e117406c81c908be04a209dc021065904d626187090e2638d4358818882570e8c24c4129851e01340b58e80814742dc283407d855a0f7403e82ad0196028c0e481d901b309c4060c6610275028e05180cb1d8604dc90184948147072415683dd024a01f62be825d0b7d017603c83510c863b04126824706720d041b282ed03d6017433f89ff03560bac09a812905be0594051827f20e608842f780c080bb01e43218ec1048e093419c834106ca0bb40ce805d00fa0e14116893d0ab203641f4407d8c863b04123805d013e0b6c002803301ee27bc143822300f9027e526818b07d6027c0bd407d80ba07ac3218ec101c20b6c008807d02560f7c6408c85081e2b9a03ec07d232e0b1a176c0790b9e1dbc1218ec52066018c08b8007000649e4116838500fa062c147847685d70f7431b867f08f617f401b846905c60d6c109816d0a0e022404380f6837f06fc67242e9849e09c2173c2430f7d06d616f8443035205ea04bc1b5012d07460e8809685cb3a3c04b42e39fba025a01fc03f012d093e127809681cb039404b413b8276025a0d2c1a5012d0b7e400809682f705ec04b407d80fa025a030c061012d03be0778096816b02d404b42dd90ea025a0bcc179012d0216042809685b7124404b40318062025a16cca2d012d0b56840809682d305a404b42d393aa025a167c895012d02a60548096859b1a8404b42cb981e025a021c043012d0b264b38096858f1e8c04b42c59afa025a161c425012d0afe92780968573425404b42b39516025a156d09d012d0aae30280968553410404b42a7a0ca025a151c841012d0a867a1809685331c6c04b425184a2025a14acfcd012d0a463a48096851f14ac04b428b8a7e025a141c53d012d0a0626b809684f7137404b42778a3e025a13ac52d012d09c62a9809684df154404b426b8a9e025a134c547012d095e2a2809684ab150c04b42138a82025a0f7c523012d06fe66a84071989067603c81be8333025c0c68199025e0f2c7a9844702f5060604b864304263b148198fb5000e067409780f71ea607bc0c0424988122af2121c0e3004e0972031c5c500c508e667e8b71083e3322118c09709fe13c427c83710a0608a40e8854e8453026c31b8133012e152493942258b5e085e200821580aa0922028c05101ed083e1d98e311fe5081e2d487be840717b43a3413780ea04da0fdc1fb012d07fe121824b006a42920fdc0691006038405085230d9242720f7c30d0f45076e335809683b3161c3b641cb9bfa36cc2098df48393136c04b41bd867200040cfc16b087e16fa0cdcf69037904b6096809683070b3448b416d8cfe0fb478e847882d7000473f415380f210ca09bc03301fd048e2148ccd081233fa067c631019d04060e489d9087a1ad203fc07f01fd039626e9218819f133c00a406d8b1201b205cca312352060a023c765008d013600085be808f3eec009cccb19fa102466d4001800216040098f5f047200ee0488cc4804b076459e40138b06000464180130b0215f42bf8559007636446d78e051a7a009480886bf0be601347cb82f317d639dc023404d802600042be803b1b2215fc7028583190616046d7802520221afc2f98d3d1b9a013454f81011ec202e201dce7701ca160c0008c83002616042bf85590ace00ec7cb82f3247e404c0e18489019e048c09b804717b22fb454a8bae826f34b46a08b051a7e317c20a8d3b1e8e350c2cd82fb0eb5011e0238b3d1b263ddc20a8e071e8e37ca091cd331b62011c5ef40cf8d963afc10380cf0d963afc10381231b2a34b458c8d9317b231b420a85c1051e054c6c68f471b2d048e1658cec8077160c64180130b0215f42bf81230d963afc01d8d568247004c2c08100820f07fc58241019a9e355c6938d63080e01343998f671ad63c3c63282f51ae612ac7df40e58b06000464180130b0215f42bf85590ace090c7cb810101c239dc07282871606036c04a88e481cb099c07286bf0be6041c6968a9f1b0d041e070826701ca) (ReplayFast.packedGroup 6 0x4e0178239204e004c0798091012f2dac20f8cc2812310240918bbc810700bc128807d04aa0a0c0318a1b0982090c01f827b0502200c04180650122025c42e851b02660b9448b850b0991025e7418132812300bc1ce80858472338c2048cd2810700bc140839d204d01f604185b51ebe156401f805d00fa068c1f489ff07da0b1c01681d880fb020c7af803f0b6a15640af8f5f00ba0b1c03e864313fe0fb41138989025d01f613b827501e607dc03e80b5000e0fb46474083810602140798bb8810b00fc0424083807e020c079808580863b041234083853a23f202bc27f00ad00fe02685ab007e03cc14e84de807f01342af802f01ee48a4128803f04aa0a0c0318a1b048616a40418081018a286c12a82430ab2158408584630271020e1ad8653018901c61418255000a000c20d801f0101018e2af855907d20fb4230800500060d9420d91e4807f01342d385a90ab200fc0428a6f07d227fc1f68277044e04bc001826b04ea027c19c8f52807f094401782650cc2026c1098251009a00bc07b82430b4e16a42af8559007e073c49e80c7074a106c03183e908ee0b1c337885d02ca051428d8803153a245a031c071009900fe1098251009a00bc07b82430b5616a42af855900c60334064801f083601c4330809b07d211dc01f40718b5229ba031c9f71e8a29ba019c251127900be0178283006603d41478063247e29ba031c02f050600cc07a8042805f00cc07a802f04aa29bc018804380e205f420b8419198d00c62d4804c805f03d401786d300c6158c2ad855f0062286c0418ebd1e8e0ff4021810b009a00cc07a80971a0a2bfc20b8cd2810700bc369855f01ea00cc026902680631b4c2af80f5006600c40268642806305e4369855f0ab603d404380330c5e0ff402f90c31cfe030a017c0a3012200bc01980f50062110c224804d0ab216a45378a1b03ce042c04b403181460244017803301ea48fc5378a1b00620294041864d018b04cc0f340a5814600c407880c5014900c601980f5247e29bc50d80f107b600c482686d5139608dc5dc40c5809a1d940de85ab053a043a052c03301ea028c91f8a6f14360244017850109fe03c440184e3052a11b4307864d009a1d9409385ab02660a7409f8c58814700bc28084ff006603d407880a3204e128c7af8fc90efa137a041c50109fe020a051c03301ea030c135409784a204ca048c1ab048600cc07a809107fa409a048c00f04d600bc28084ff006603d44ce90268107118c7d6402f8102045c2e78081010609ac1ad81cd03a6073c01980f50122009c1658fed016600bc113847f025e025c026812921ae0cc45264097931e0f54321409184a219ba041c08106b60d8c50d83d90ca604cc511408183a2141c048826a80673e048128ec100663ed42ad82770da6020c14184610102141c048c35d045102060e6835b06da02048784083810603d40a080f52032020c57a8cf3081e3362041cf810ab61b4c2ac8fb51d8240942008f23051e0a9c22181d1039a0d6c1b6808184fa3fb203fc27b00b9016e164894d059207a40ea4011804e0f7407f80fd0106004403f901b08ca11d4532805b02b501fe008828101fe03f40418027213e02cc7f683ff00fd004607f80fd0106058c532805b012200440e483fe8023138c00880808123016c0418027005e02cc0e68b9109c602061ee863700b618bc251406d818a025a025c00f00963b0402bca8111a1012e50d80ba80230af4401400f8cc2026c2e780111436095c145804b001e1dbc02b82430356045c75c8a65024a06c428384a1021a028a02bc04b00223af4007804b00223bdc3b78a1b14ca1d944ac804d0b56097c2af825d03b6191c266808101221b2c75f81b500da08f410492010706015c0c588028123041c01280e70cf62c72007c04b0022095c50d86610136003c0ed85e104ba013475c8091014a299476085871f6a0a847db8e6d187a075a052c0050b9e4a1c07c811702e90246008800f03b6178450d80a4801f012c0088ebd0022286c025818b00060014048898d017615f473f8959009a16ac120825d196e003c32583271f8e4482048ccd503162bc40488411198a339c7608ec508e2256402685ab19060a04676825f0b22325c2bc818705ea086a0c5c27b03623b140898cc51efa02420bad0b70941028e05a8285079501f654b89a1005201de1dd81752005013e36586cd1d7e1b944af82af1941012e03e80110516095c50d8661013601dc0c5804f01461d944ac804d0b56097402586470c96063c01284cd187a01342d581070b22097c14382190d963afc0da8279092906d60e191c31905063e760876f1f6a27348af40a381462994401827b1d89013e0c5898d00fa01dc1278011009e1d8c12b8959009a08fc934825d03c6192c4e68f7e831701f40088a1b189a062c4c680bb0eca4a020c5ccd501222bc466284112036339c602818f01dd028e532901b1d8a1dbc1158461000a028a03bc07d0022286c03b81ab017504963718273216d01f60088a1b05ce004450d807d1e463f2c071d23f022501f60088a1b05023b1403e805507f60134089407d80220a0476281c9093e0a2c50d8ebb080209740718a0d02264584152402b87ca0ad461a4011839600440ed825d009a00ac03e8f97024901f6219802b0022076c12e804d0bc23e5c0f5402b8022))) (q (q (ReplayFast.packedGroup 6 0x26490b81e116aa441c8af8fe9243633b2028c035001e09ec50d80491d9e2534028876d078a29e2028c035001e09ec1a08a1b00923b3c0cd80988093003c50d803500723f2c0078a1b007206c401a894d008b02ec0b58a78807300ec0188112806f014404c4025801e001c00e827b006a01e402480fd00ba291436a8c3d00490076007801d058606e4942401d876a0ae4007827b006a00740038103211e178c318826107ca382200ec00f006a00dc9138bf7019e007450d8ca4806f02c42198130805f3f2c4f6400f805e01e43e88035005e01e41a083db014200dc007827504263bbc06d8e6d026100de01a802f00f20d044a680a1235202c40f1838b1cda0acc7f98631003a45ac2e38e9505f224b2007c037006a0d041ed800f0d8a02340228ff306ae0d645b28121041600e43b2908a811b00d4017807901420832022c0350c6200741308b8c806f00bc016803705a60faa01bc153005f011406b802f008a00d419b81c507b600dc109835109663eac1074037811a0cdc0e39097065e00dc0e28105029a002c21982d2805f011401a800b1f562534136801d005d02360228643006a3eac06b4045868200d4022838b1fe60232022c045006a071c068808d8c6203ca022c04508be001c01a80a10162038c3e880f30532087c0564045806a038c07a83b305320cdc1c9800b038a02840b78ff307b62574107835d071608cc05885e1008a09a410985070fa202b4759808d04b5011690080450f5903d607180f3806a0a7a071c0350c620cdc7f981c7038a0e2c18a80d1865e07fa01ac035039204a4065845e806b03641a080e301e607240e281c700160344082814d006a0932079c1c9038a05cc0b880f3051e09dc22183a703a6141c043808904960a3c38a83b50119038e19e81c90712038a079c4f101860ab2078c0bf17a9038e0058c3d01c6037415980bf178d039e496893d073e0622071d14701b5037e00a8aaf19f503361ee82d48197002c21940c9805a01ec029828c818f001c21940c59d7a409a061c35d046103061b58281033902d6271800a815f001c02d40a580c2101402f8320805f18c4381802f0441024e17d813a8047033c00a80230125028e31885ad0c5a181c18b405183920144071409f8b2a16f477f874c813333540e08ce6812f49a40578290812734ac6224091932e249c0aa8888810b00b48e74077877601dc0fc40839632361c2088d8e802730cc0098c28810337f466f841115f50016141846108e209dc17186510ede0d6c00290b7010101fe7008dd508222d0a03ec27504dd01c60038ca4807f001c01f406d800e04dc1f7406b800e07bc137406380d6046a02ec1371e89015e2fa897c80a309ec0e48ece8043302415b818d00a20a046298191197a32ac67480070482253467e8159046a08ec64c8c871ea200843658ebf20463b4c5b9825f237d0146629819319e9011e02a802d00d900fe145805a805f00bc599840d169d00be20784191bc5004e2088adc8017002c0178fcb0026001c4ed800719c900ce1bc817e8027002c7c48012805f002c009836b000e032a013cdf91686103c6ea400b8026001c09b80ff004e002c7a28350804f09dc81240138026001c17482710182002a00fc00704e1004e0038207037d002e003845d051e07a2003c0071d82007c0178056800f001c3b28007003e00bc01980131436002c0138047007e021411c8249012d00fe003802f003e002c013804701e6038411c8097081232845b48bbd007e08d4649403f9dda0a2436686e5133d009e3b290268027004c003401f800e090c75540138126002e0178224800f00fc009801f001601744018ec1000e1984128802f00a204cc0138e830e0e217448b88d102322a0404c903316b501467608ec500ad002e01f80070026007c019902701e6002c5dc8235157a01442f5812319b901465df84091789002e009801f007e409c128893d11fa03cc14e8007001608d455e400b8016001c01f840900c6014465d4063878632a2028c8fd01e608d414e400b8026007c003803f005e03845668cb504762dac6518cd9135e3202003c03f00c6004c00f800b00ba200c760802f00a20014016803701ee0a4403880df000e01f448b807f150229f400785e1030225e40a3407f84a222ec4359213048e087c0fe88b280fb00bc148805d10063b04128807d150222ec40f886b0746275a03ec05d10063b0403e4007805e00b407b80050016037c01b800700ba200c76082d110ce245c03ec5cf001e06044bc862480e3018c028803f0026007c760802d00160e1413a8247049a268c116405180c63b04017876f00ad002e02e88031d820944017800307d61dbc13f807100fa110c23482910016066454083231176232443592132325002e001800b02d20a14028407d80e2000c1f5827700120fb42c58481013601f4109816d142a28442068a0680fb33ec671840d1a0901c600183eb04ee00241f68f1d0506286c2308a2301010176017805d00fe07241f483eb0aba156c003844d00e1018e009803f003e018c50d84d280c700fc0d1401f805e085a009c251005e157c03e82550506286c03180830122026c0098f5f073a085424f8263003e01c404081432452193c7ea8cd2802701f412a8243005e09441418063007e004a048c251048601f404185610ab2286c12a810b0265) (ReplayFast.packedGroup 6 0xffc38380030686010c3b78a5903c9005600b800d0012001c1a88061051e253413a803d1006132c00a8bc3017e084421a8c72802f002400b880319ca31340cb8af0802f0a3c1a9828f0426003413a8068801b002414784eb09ea00c40068fcf0b4e32e423e400d851e0122004c007051e09d47a9818514ea0c141818309061a003400b80190036084c5378581002e0a3c4a68423003e002414e401f800e09d405f401b800e10cc14782751ea600340c2830506060c3400b827100330a0c7a2803a802f0a3c2d480a4801b00341418036801b001c13a828f14ea3d4c0a8832309d6005c330821306a2017c4fd8f35001a025c05c8fe90f8e1e5c01987a0802f006413a828f1ea6005c821828f04ea3d4c27a82dd02661c1c5438620802f006413a828f030a0c344a684f5002e0b7479a805f01bd0066147827509d613d423f80ad0c85005e14782751ea6410a009c6ad0e1e130a008c21300d1002e1f28c0c8013037473c83b9195d001e00480130cc2026c005825700de01d40088019000e07a424f90f10a0e005c04580890035005e003800b0012004c00887bf0abe07a4330809b04ae006413140098012001c0898011000e1a7407e4011802e007c008804d0b561d94004800701c208fc0388c970d0633546418a9f04ce013a00fc011009a090c0038ce88037021c07d40178012001c01d4011800e02ec004c0090016406c003813705b601141f640099d82005c004824d0016406c003813702c6004416d80af0cde0cd413040098016406c00b8019002600b40d2836b008e01bc330825704c21184100809b00ee141c00482c3250e012c04380b28033002c011828f007e02d200bc00700b9004e05780130046200c00f80190036019400384e3051e01ac04e84c110ba251483e837900f1004e0118803003e001c1ed805b0aaa138c147806b059e052410e802a8003000400b8039100500060008cf10026005c62c8021047608d40c684d31f7601549528d05193e32c46468d0f0b262de2010c18d000200640098017004200a432d84d28043008462c4001802e3164000802504820082012c01700a2200a000c017006a200c00b824100020f6c660819f159100866608191182100660038cf08027005c009800700320b241b540198046020a009c017004a006400b8013005a3bc403d924900a6009c12080670042015a033c017005a410a02bc0671a3630bc69c8be71bde379402b8d6880cf019c5f88c371a8a382c6418d7500af015c77640679c322fd46a48d1f187635ec4be85a32019009e00b802d00f6014c00c8013004e0b240ae8244804f008400b802d00f6014c77880190026316464180271eb6138c4a6844f00ce056403e83f5185d01f60c88d8b1b3602046984067986e06847054027802609c2010c0171de2004c060901b091e253200cc0170476006400b823f01910066012801680270a8c00b898d005a31640098f5b05063bc480d82e3010a03044018f451d820fac4a680690042055c8228822802f031c01380190b7601fc0338b4318b2105c6db8f471c1a005c4b98e0a802f01f400984e309123d7c00b8d4480fb0b241fe4067803216ec03f802718b216dc2d98b43082e36dc6a28e0d00ce382c2b5809e80cf15644c840199686009c70080191ed222a40774019804e004c401802700ce3d1c706923f05923d7c6a28ebb1b6e00640098c59032a22a43a68d9902961b2c11e82c11d7e0ebc64140278196009c0b3807d1bf2380420c8b428163003c401407d9daa0b24101401b8cc2001c02d8323003619840ee401b900602c433083dd00fa0c8c33083db01c222344a6893d003604044a2407d800e01f2058c661000e0334330832303b902b602f8f34813b0f741374091800a032a034c00500160a8a002c0ad001201a400984e30cc2001409940698026138c0048661015e2534049888d0fa2055c0348c4d034e2bc2004c09d018e0024056801309c6016c401847310ba0244058891702323012058c47308e20cc4670866e812306140488c4c813b031c00480ad026e004c271803f04ee0d942398461039a3e1c28383ed013a3c72004c013018e02b41b28099005a01ec004801309c609dc23083ed19e228342ad828b20b902b606380ba8127004c401408d8c62077a041c0af0169020602b8f6680ef09d403b4079870e24fa036c3531e8e0a3c2454039835e014201ac1a900a1008e005801384f600d4009800701fe409401c4013804600d403c806d00f2008c00983dd006a09ec7ac80c480f310cc0008023036600d413d8079203a0352009c00f0cde004a03cc035007101b650d80379d7a0262009c0c700da00d413d800f00263b540998066802701b401181b3035a00d413d8a650026039401b406d9d7a008a01bc0830bc6060c040402384f600d401b800100da05ac01881bd0392008a036c00700da00e201bc0c7006e00d60d8803480a3014406c8fca80a301e42198035025a01440b5802e80a300d409680498212253201ac1c91f96009450d8035017605ac0e48a79129900d60e48025143606ec0db827b0eda3d6c6268fcb129a40740c68c83006a01161e28014806b125c6018cb50126337a012c15301b22534138827b06d63f2c022402380462532007c341001e0f6a00ec4931115003e012801d001e09ec01a81db1436012476780510362)) (q (ReplayFast.packedGroup 5 0x12008c94d099607d41fa81d519c6286c66b4005801a001c0028803001e05840088015853202540734011927a002e006885d02562232002c00d12ae004400a800b02ee02a4002834b11a1002e00880150016005c33780c719e1005e00381ef023e073416182a9071a0ed41e980591d6e0dcc73c91d4802b004c0064011801a0044009d27d11f900464ab800d000e2174500913720b2173c35488d10e02094c008893d071639b4744827d045e2c82008c115014e24b2006c0070fa1002e0618a0e8013030c1624005815243dc45e40038582000c03185e3001e052400540038006001428e81190012230c1eb90790cc20a4c87c8922801314740098ab6800b2154001c60d023a0b042f1800f17ad0006147894d000e1f44147827500060a0c00080050c620024084801d07e610b2002c005001900060068001001e0a3c13a833503090036001821307b60002002c3350001000e00080b1000a055c00140098002003c14782750119001614782b1000e0004007828f04ea313453a8b2b000e0004007828f04ea29d454b9287058602ac77740018006001c3e8893d000e000414780a102562172000c00500060a3c4a6827500020614318801501a624b2000c01500060ec4004800d0d761e04528828f129a200c0a781330cc200140008bbb0ef2142a006d17100050026003800500020a3c13a86270012018418e84c513f60aec18c83b90021002600183b1001a054400a81f100121ae42f28689085d00560038003017a1f42004c005002a195c0048bbf000a0a3c4a6848d178500260028008802b00145e34011808230f4078400d800e0a3c4a68627000a000413a90ad01ba30f405f800d092e2f92006c00704ea037461e80bf17610016003827501b6003414b8001000a0042006c007001a0004147827514ea0c74008c007001a0a3c13a8a7500022534401899704c22b24637400d800e0a3c000863104ea29d406d801107720964006829a8023001c147863104ea087c06d400d800e09d406d828f0c620ee414b80a280130a2c5e64005800e0a3c13a90b9211629d412c400384ea2232000c001051e138c001923f1f963b3c021400380060a3c00084e304ea2534048824102d629bc0848f53242d000e147800109c6000c0df8ed513d9000e1478ecf02790006000828f04ea09047e580110002000c1478241005d000e000828f04ea3f2c1208004800313ac000828b0506000c036816b0131000e001800900020a0c147894d14f20a0c1478061007a08440038275017e2f02001c00900020a0c147894d04ea024c4cb8c4c800300241478275001a005c00a8213000201a4099806107fa) (ReplayFast.packedGroup 4 0x32000416c888d0032000415585cf0015000600286610032001c00482b3016e0afc0e78003091200044ab885d070e004c07482b1187a3dec4684007911a000442e8007070e255a003c0010032217400180b113b21ad435480068017005c000885c800700544a68019000600060f780008007255c42e8387000622341d880108007255c42e8387001e200c00286610566002415380b7128a292c356870f00060034009800b122e173c61e88d10712354c16b8e2a803300540998004802b0f74000c0050cc2031c000400d800e418c00a40038006003200bc13500190056261800c802728240064011a2160032005c5190019001e4d5800c80030004137400580160014008893d10ba22340038957001a293c71986b511fa1aa48c18ea911a1001e003800d0022223405e800b127a076c1c780731799002e002801100150016006801300220014741808f07820584401888d017a40dc0bd81110d7224b434c80ed222e475a009c00d002224f444680bd03f60aa404780ea8023003400380170022200c0b080148023005c49e801300322b2486c83bb0021004e006837706f2234442e80a9002500660068017127a00141d286d7079230f438082cd0d52440c42e401785b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26349 : (runProg 6 (evenMask 217) (s26349,get4 s26349 0) p26349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h63 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u36 := (R (R (R (R (R Z5783 u56 56) u60 60) u100 100) u120 120) u124 124)
  have u38 := (R (R (R (R (R Z5811 u56 56) u60 60) u102 102) u120 120) u124 124)
  have u39 := (R (R (R (R (R Z5832 u56 56) u60 60) u103 103) u120 120) u124 124)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u40 := (R u39 (R u38 (R u36 Z2031 36) 38) 39)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s26349 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5047 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z6308 u16 16) u80 80),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z7191 u16 16) u80 80),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2927 113),(R Z7807 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z5264 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1145 u88 88),Z6544,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2185,(R (R Z7402 u16 16) u80 80),Z2185,Z2185⟩,Z3323⟩,⟨⟨(R u1 Z408 1),(R (R Z5584 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,(R Z6806 u88 88),Z1383,Z1383⟩,⟨(R u109 Z2324 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3615⟩,⟨⟨Z559,Z6008,Z559,Z559⟩,⟨(R u29 Z1507 29),Z6958,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2551 113),(R Z7689 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5100,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z968 84),(R (R Z6345 u16 16) u80 80),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R u38 (R Z1945 u37 37) 38) u40 40),Z7248,(R (R u38 (R Z1945 u37 37) 38) u40 40),(R (R u38 (R Z1945 u37 37) 38) u40 40)⟩,(R Z2995 u124 124)⟩,⟨⟨Z281,Z5431,Z281,Z281⟩,⟨(R Z1199 u88 88),Z6584,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2219,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2219,Z2219⟩,Z3427⟩,⟨⟨Z481,Z5687,Z481,Z481⟩,⟨Z1412,Z6842,Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z7566,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3708⟩,⟨⟨Z585,Z6066,Z585,Z585⟩,⟨(R u29 Z1555 29),Z7006,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2590 49),Z7735,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4781 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5134 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1035 84),Z6414,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z2107 u33 33),(R (R Z7293 u16 16) u80 80),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R Z3181 u61 61)⟩,⟨⟨(R u39 Z315 39),Z5488,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1307,Z6640,Z1307,Z1307⟩,⟨Z2242,(R (R Z7443 u16 16) u80 80),Z2242,Z2242⟩,Z3489⟩,⟨⟨Z504,(R (R Z5750 u60 60) u124 124),Z504,Z504⟩,⟨(R u84 Z1456 84),(R Z6861 u40 40),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2469,(R Z7609 u40 40),Z2469,Z2469⟩,Z3764⟩,⟨⟨(R Z614 u80 80),(R Z6138 u40 40),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1606,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2682 49),Z7762,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4846 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5190 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,(R Z6488 u88 88),Z1096,Z1096⟩,⟨Z2164,(R Z7332 u88 88),Z2164,Z2164⟩,Z3264⟩,⟨⟨Z353,Z5525,Z353,Z353⟩,⟨Z1347,Z6766,Z1347,Z1347⟩,⟨(R Z2291 u124 124),(R (R Z7459 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3545⟩,⟨⟨Z536,(R (R Z5970 u16 16) u80 80),Z536,Z536⟩,⟨(R u93 Z1490 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R Z7651 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3855⟩,⟨⟨(R Z719 u80 80),Z6228,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u38 (R u36 Z1723 36) 38),Z7133,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R (R Z2784 u102 102) u120 120),Z7782,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5062,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z920 84),(R (R Z6316 u16 16) u80 80),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u36 Z1821 36),(R (R Z7197 u16 16) u80 80),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2939 113),(R Z7815 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5299 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,Z6556,Z1154,Z1154⟩,⟨Z2189,(R (R Z7408 u16 16) u80 80),Z2189,Z2189⟩,Z3335⟩,⟨⟨(R u65 Z441 65),Z5602,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z6820 u88 88),Z1394,Z1394⟩,⟨Z2329,(R (R Z7481 u16 16) u80 80),Z2329,Z2329⟩,Z3671⟩,⟨⟨Z563,Z6024,Z563,Z563⟩,⟨(R u93 Z1527 93),(R (R Z6974 u40 40) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2555 113),Z7700,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z4748 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5108,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z6362,Z979,Z979⟩,⟨(R u39 Z1996 39),(R Z7257 u40 40),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u63 Z3018 63)⟩,⟨⟨Z290,(R (R Z5439 u56 56) u120 120),Z290,Z290⟩,⟨Z1209,Z6596,Z1209,Z1209⟩,⟨Z2224,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2224,Z2224⟩,Z3452⟩,⟨⟨Z489,(R (R Z5695 u60 60) u124 124),Z489,Z489⟩,⟨Z1419,(R Z6848 u40 40),Z1419,Z1419⟩,⟨(R u109 Z2365 109),(R Z7576 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3722⟩,⟨⟨Z593,Z6078,Z593,Z593⟩,⟨(R u29 Z1565 29),Z7020,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2604 113),Z7740,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4806⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5142,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1039 84),Z6426,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z2121 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3198⟩,⟨⟨Z329,(R (R Z5495 u56 56) u120 120),Z329,Z329⟩,⟨Z1321,Z6680,Z1321,Z1321⟩,⟨Z2249,(R (R Z7447 u16 16) u80 80),Z2249,Z2249⟩,Z3498⟩,⟨⟨Z508,(R (R Z5850 u60 60) u124 124),Z508,Z508⟩,⟨(R u29 Z1473 29),Z6866,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2478,Z7622,Z2478,Z2478⟩,Z3774⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6149,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1629 u16 16),(R (R Z7079 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2719 113),(R Z7769 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4886 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5211,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1111,Z6500,Z1111,Z1111⟩,⟨Z2171,(R Z7341 u88 88),Z2171,Z2171⟩,Z3280⟩,⟨⟨Z365,Z5530,Z365,Z365⟩,⟨Z1354,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1354,Z1354⟩,⟨(R (R (R u45 (R Z2312 u37 37) 45) u47 47) u61 61),(R (R (R Z7463 u16 16) u40 40) u80 80),(R (R (R u45 (R Z2312 u37 37) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u37 37) 45) u47 47) u61 61)⟩,Z3564⟩,⟨⟨Z543,Z5980,Z543,Z543⟩,⟨(R u93 Z1494 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2523 49),(R Z7659 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3868⟩,⟨⟨Z724,(R Z6248 u88 88),Z724,Z724⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z7145 u40 40),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7790,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩,Z4967⟩⟩⟩,⟨⟨⟨⟨Z35,Z5088,Z35,Z35⟩,⟨Z926,(R (R Z6322 u16 16) u80 80),Z926,Z926⟩,⟨(R u36 Z1828 36),(R (R Z7201 u16 16) u80 80),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2970 u60 60),Z7821,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z5310 u60 60) u124 124),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1172,Z6564,Z1172,Z1172⟩,⟨Z2199,(R (R Z7412 u16 16) u80 80),Z2199,Z2199⟩,Z3352⟩,⟨⟨Z455,(R (R Z5635 u60 60) u124 124),Z455,Z455⟩,⟨Z1402,(R Z6824 u88 88),Z1402,Z1402⟩,⟨(R u45 Z2333 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3677⟩,⟨⟨Z568,Z6038,Z568,Z568⟩,⟨(R u93 Z1531 93),Z6987,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,(R Z7707 u40 40),Z2575,Z2575⟩,Z4755⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5113,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1018 84),Z6376,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R Z7265 u40 40),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z297 u102 102),Z5448,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z6612 u40 40),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2232,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2232,Z2232⟩,Z3458⟩,⟨⟨Z496,(R (R Z5705 u60 60) u124 124),Z496,Z496⟩,⟨(R u84 Z1441 84),Z6853,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2435,Z7587,Z2435,Z2435⟩,Z3735⟩,⟨⟨Z600,Z6094,Z600,Z600⟩,⟨(R u63 (R u29 Z1569 29) 63),Z7064,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2614 113),(R Z7744 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5172,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1065 u17 17),(R Z6454 u88 88),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z2138,(R (R Z7301 u16 16) u80 80),Z2138,Z2138⟩,Z3207⟩,⟨⟨Z340,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z340,Z340⟩,⟨Z1327,(R Z6719 u88 88),Z1327,Z1327⟩,⟨(R u36 Z2257 36),(R (R Z7451 u16 16) u80 80),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3505⟩,⟨⟨Z512,(R (R Z5860 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1480 29),Z6877,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R Z2485 u80 80),(R Z7638 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3823⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6178,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1645,Z7106,Z1645,Z1645⟩,⟨(R u38 Z2742 38),(R Z7773 u40 40),(R u38 Z2742 38),(R u38 Z2742 38)⟩,(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5231 u56 56) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1128,Z6525,Z1128,Z1128⟩,⟨Z2176,(R Z7354 u40 40),Z2176,Z2176⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z383,(R (R Z5539 u60 60) u124 124),Z383,Z383⟩,⟨Z1358,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1358,Z1358⟩,⟨(R u109 Z2316 109),(R (R (R Z7467 u16 16) u40 40) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3581⟩,⟨⟨Z547,Z5988,Z547,Z547⟩,⟨(R u93 Z1498 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2527 49),(R (R Z7664 u40 40) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3877⟩,⟨⟨(R Z750 u47 47),Z6260,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z7151 u40 40),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7797 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5095,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z6330 u16 16) u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u36 Z1838 36),(R Z7231 u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2990,Z7841,Z2990,Z2990⟩⟩,⟨⟨(R u38 Z267 38),Z5424,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1195 u88 88),(R Z6572 u40 40),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2210 u47 47),(R (R Z7418 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3395⟩,⟨⟨Z471,(R (R Z5650 u60 60) u124 124),Z471,Z471⟩,⟨Z1408,(R Z6831 u40 40),Z1408,Z1408⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7521,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3684⟩,⟨⟨Z575,Z6048,Z575,Z575⟩,⟨(R u93 Z1535 93),Z6999,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2579 49),(R Z7711 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4766⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5125,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1025 84),(R Z6404 u88 88),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z7272,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z303,Z5458,Z303,Z303⟩,⟨(R u93 Z1286 93),(R Z6624 u40 40),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,(R (R Z7437 u16 16) u80 80),Z2238,Z2238⟩,Z3464⟩,⟨⟨Z500,(R (R Z5739 u56 56) u120 120),Z500,Z500⟩,⟨(R u84 Z1447 84),(R Z6857 u40 40),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u47 47),Z7604,(R (R (R Z2459 u16 16) u40 40) u47 47),(R (R (R Z2459 u16 16) u40 40) u47 47)⟩,Z3758⟩,⟨⟨Z607,Z6118,Z607,Z607⟩,⟨(R u93 Z1590 93),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2626,Z7748,Z2626,Z2626⟩,(R (R Z4835 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5180 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R Z6464 u40 40) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2152,(R (R Z7306 u16 16) u80 80),Z2152,Z2152⟩,(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩,⟨⟨(R Z349 u103 103),(R (R Z5517 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1336,(R (R Z6749 u16 16) u80 80),Z1336,Z1336⟩,⟨Z2272,(R (R Z7455 u16 16) u80 80),Z2272,Z2272⟩,Z3534⟩,⟨⟨Z522,Z5954,Z522,Z522⟩,⟨(R u93 Z1486 93),Z6900,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R Z7645 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3847⟩,⟨⟨Z696,Z6198,Z696,Z696⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7120 u40 40),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2778,Z7777,Z2778,Z2778⟩,Z4910⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5247,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1140,Z6536,Z1140,Z1140⟩,⟨Z2180,(R (R Z7398 u16 16) u80 80),Z2180,Z2180⟩,Z3317⟩,⟨⟨(R Z402 u88 88),(R (R Z5573 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1369,(R (R Z6789 u16 16) u80 80),Z1369,Z1369⟩,⟨(R u109 Z2320 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3595⟩,⟨⟨Z554,(R Z5998 u40 40),Z554,Z554⟩,⟨(R u29 Z1503 29),(R (R Z6945 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2531 49),(R Z7671 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3881⟩,⟨⟨(R Z773 u80 80),(R (R Z6296 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u36 Z1774 36),Z7169,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2895 49),(R Z7802 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z5038 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z6310 u16 16) u80 80),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7193 u16 16) u80 80),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2928 113),(R Z7808 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5265 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,Z6546,Z1146,Z1146⟩,⟨Z2186,(R (R (R Z7403 u16 16) u40 40) u80 80),Z2186,Z2186⟩,Z3325⟩,⟨⟨(R u1 Z415 1),Z5587,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z6809,Z1389,Z1389⟩,⟨(R u109 Z2325 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3618⟩,⟨⟨Z560,Z6012,Z560,Z560⟩,⟨(R u29 Z1508 29),Z6968,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2552 113),Z7692,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5102,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z969 84),(R (R Z6346 u16 16) u80 80),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u40 40),(R Z7249 u40 40),(R (R u38 (R Z1946 u37 37) 38) u40 40),(R (R u38 (R Z1946 u37 37) 38) u40 40)⟩,(R Z2996 u124 124)⟩,⟨⟨Z284,Z5432,Z284,Z284⟩,⟨Z1200,Z6586,Z1200,Z1200⟩,⟨Z2220,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2220,Z2220⟩,Z3433⟩,⟨⟨Z483,(R (R Z5689 u56 56) u120 120),Z483,Z483⟩,⟨Z1413,Z6843,Z1413,Z1413⟩,⟨(R u109 Z2359 109),(R Z7567 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3710⟩,⟨⟨(R Z586 u16 16),(R Z6070 u40 40),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1556 29),Z7007,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),Z7736,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4799⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5135 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z6416,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3182 u61 61)⟩,⟨⟨(R u39 Z320 39),(R (R Z5490 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1310,Z6648,Z1310,Z1310⟩,⟨Z2243,(R (R Z7444 u16 16) u80 80),Z2243,Z2243⟩,Z3491⟩,⟨⟨Z505,(R (R Z5840 u60 60) u124 124),Z505,Z505⟩,⟨(R Z1462 u124 124),(R Z6862 u40 40),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2472,(R Z7610 u40 40),Z2472,Z2472⟩,Z3765⟩,⟨⟨Z615,(R Z6140 u40 40),Z615,Z615⟩,⟨Z1624,(R (R Z7075 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u113 Z2708 113),Z7763,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4852⟩⟩,⟨⟨⟨Z139,Z5208,Z139,Z139⟩,⟨Z1098,Z6494,Z1098,Z1098⟩,⟨Z2165,(R Z7333 u88 88),Z2165,Z2165⟩,(R u63 Z3267 63)⟩,⟨⟨Z354,Z5526,Z354,Z354⟩,⟨Z1348,(R Z6767 u88 88),Z1348,Z1348⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7460 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3546⟩,⟨⟨Z539,(R (R Z5972 u16 16) u80 80),Z539,Z539⟩,⟨(R u93 Z1491 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),(R (R Z7652 u40 40) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3857⟩,⟨⟨(R Z720 u80 80),(R (R Z6234 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u38 (R u36 Z1725 36) 38),(R Z7137 u40 40),(R u38 (R u36 Z1725 36) 38),(R u38 (R u36 Z1725 36) 38)⟩,⟨(R (R Z2786 u102 102) u120 120),Z7785,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5069 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z921 84),(R (R (R Z6317 u16 16) u40 40) u80 80),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u36 Z1822 36),(R (R Z7198 u16 16) u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2946,(R Z7816 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5300 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1155,Z6558,Z1155,Z1155⟩,⟨Z2191,(R (R Z7409 u16 16) u80 80),Z2191,Z2191⟩,Z3337⟩,⟨⟨(R u65 Z446 65),(R (R Z5604 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z6821 u40 40) u88 88),Z1395,Z1395⟩,⟨(R u45 Z2330 45),(R (R Z7482 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3672⟩,⟨⟨Z564,Z6028,Z564,Z564⟩,⟨(R u93 Z1528 93),(R Z6979 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2556 113),Z7704,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4751⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5109,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z6364,Z980,Z980⟩,⟨(R (R (R u39 (R Z1998 u37 37) 39) u40 40) u47 47),Z7258,(R (R (R u39 (R Z1998 u37 37) 39) u40 40) u47 47),(R (R (R u39 (R Z1998 u37 37) 39) u40 40) u47 47)⟩,(R Z3023 u60 60)⟩,⟨⟨Z294,(R (R Z5440 u60 60) u124 124),Z294,Z294⟩,⟨Z1215,Z6600,Z1215,Z1215⟩,⟨Z2225,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2225,Z2225⟩,Z3454⟩,⟨⟨Z491,(R (R Z5699 u60 60) u124 124),Z491,Z491⟩,⟨Z1425,Z6849,Z1425,Z1425⟩,⟨(R u109 Z2409 109),(R Z7577 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3725⟩,⟨⟨Z594,Z6082,Z594,Z594⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7038 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2605 113),(R Z7741 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5144 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6434,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3199⟩,⟨⟨Z331,(R (R Z5496 u60 60) u124 124),Z331,Z331⟩,⟨Z1322,Z6701,Z1322,Z1322⟩,⟨(R u36 Z2251 36),(R (R Z7448 u16 16) u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3500⟩,⟨⟨Z509,(R (R Z5854 u60 60) u124 124),Z509,Z509⟩,⟨(R u29 Z1474 29),Z6867,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2482,Z7629,Z2482,Z2482⟩,Z3793⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6154,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1630 u16 16),(R (R Z7080 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2726 113),(R Z7770 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4887⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5218 u56 56) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1114,Z6508,Z1114,Z1114⟩,⟨Z2172,(R Z7342 u88 88),Z2172,Z2172⟩,Z3306⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5535,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1355,(R (R Z6782 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u109 Z2313 109),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3566⟩,⟨⟨Z544,(R Z5981 u88 88),Z544,Z544⟩,⟨(R u93 Z1495 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),(R (R Z7660 u40 40) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3873⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z6254,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z7147 u40 40),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7792,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩,Z4972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5089,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z934 u81 81),(R (R Z6324 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u36 Z1832 36),Z7216,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2978,Z7823,Z2978,Z2978⟩⟩,⟨⟨Z261,Z5418,Z261,Z261⟩,⟨Z1186,Z6566,Z1186,Z1186⟩,⟨Z2203,(R (R Z7413 u16 16) u80 80),Z2203,Z2203⟩,Z3357⟩,⟨⟨Z459,Z5636,Z459,Z459⟩,⟨Z1405,(R Z6826 u88 88),Z1405,Z1405⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7487 u16 16) u80 80),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3679⟩,⟨⟨Z569,(R (R Z6042 u16 16) u80 80),Z569,Z569⟩,⟨(R u93 Z1532 93),Z6992,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2576 49),(R Z7708 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5121,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1019 84),Z6378,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R Z7266 u40 40),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z298 u102 102),(R (R Z5450 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1254,(R Z6614 u40 40),Z1254,Z1254⟩,⟨Z2235,(R (R Z7434 u16 16) u80 80),Z2235,Z2235⟩,Z3460⟩,⟨⟨Z497,Z5732,Z497,Z497⟩,⟨Z1442,Z6854,Z1442,Z1442⟩,⟨(R (R Z2456 u40 40) u47 47),(R Z7589 u40 40),(R (R Z2456 u40 40) u47 47),(R (R Z2456 u40 40) u47 47)⟩,Z3738⟩,⟨⟨Z601,(R (R Z6109 u16 16) u80 80),Z601,Z601⟩,⟨(R u93 Z1580 93),Z7066,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2615 113),(R Z7745 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4823 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5174 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R Z6456 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2146,(R (R Z7302 u16 16) u80 80),Z2146,Z2146⟩,Z3208⟩,⟨⟨Z343,(R (R Z5504 u56 56) u120 120),Z343,Z343⟩,⟨Z1328,(R Z6723 u40 40),Z1328,Z1328⟩,⟨(R u36 Z2260 36),(R (R Z7452 u16 16) u80 80),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3506⟩,⟨⟨Z513,(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),Z513,Z513⟩,⟨(R (R u29 Z1483 29) u61 61),Z6879,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2486 u80 80),(R Z7641 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3830⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6184,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7108 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u38 Z2751 38),(R Z7774 u40 40),(R u38 Z2751 38),(R u38 Z2751 38)⟩,(R (R Z4899 u56 56) u120 120)⟩⟩,⟨⟨⟨Z178,(R (R Z5232 u60 60) u124 124),Z178,Z178⟩,⟨Z1131,Z6528,Z1131,Z1131⟩,⟨Z2177,(R Z7370 u40 40),Z2177,Z2177⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z386,Z5566,Z386,Z386⟩,⟨Z1359,(R (R Z6786 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u109 Z2317 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3582⟩,⟨⟨Z548,Z5990,Z548,Z548⟩,⟨(R u93 Z1499 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2528 49),(R (R Z7665 u40 40) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3878⟩,⟨⟨Z767,Z6270,Z767,Z767⟩,⟨Z1765,Z7153,Z1765,Z1765⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7799 u40 40),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,(R (R Z4988 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5096,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z6334 u16 16) u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R Z7237 u88 88),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨Z2991,Z7851,Z2991,Z2991⟩⟩,⟨⟨Z268,(R (R Z5427 u56 56) u120 120),Z268,Z268⟩,⟨(R Z1196 u88 88),Z6574,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2211 u47 47),(R (R Z7419 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3413⟩,⟨⟨Z472,Z5656,Z472,Z472⟩,⟨Z1409,Z6839,Z1409,Z1409⟩,⟨(R u45 (R u38 Z2338 38) 45),Z7538,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3688⟩,⟨⟨Z579,Z6050,Z579,Z579⟩,⟨(R u93 Z1536 93),(R Z7001 u40 40),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2586 49),Z7731,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4769⟩⟩,⟨⟨⟨Z88,Z5127,Z88,Z88⟩,⟨(R u84 Z1029 84),Z6408,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2083,Z7282,Z2083,Z2083⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z308,(R (R Z5460 u56 56) u120 120),Z308,Z308⟩,⟨(R u93 Z1292 93),Z6630,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2239,(R (R Z7438 u16 16) u80 80),Z2239,Z2239⟩,Z3465⟩,⟨⟨Z501,(R (R Z5740 u60 60) u124 124),Z501,Z501⟩,⟨(R u84 Z1450 84),(R Z6858 u40 40),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u47 47),(R Z7605 u40 40),(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R (R Z2460 u16 16) u40 40) u47 47)⟩,Z3759⟩,⟨⟨Z611,(R Z6122 u88 88),Z611,Z611⟩,⟨(R u93 Z1591 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2628,Z7749,Z2628,Z2628⟩,Z4836⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5181,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R Z6468 u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,(R Z7320 u88 88),Z2156,Z2156⟩,(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩,⟨⟨(R Z350 u103 103),(R (R Z5518 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1343,(R Z6752 u88 88),Z1343,Z1343⟩,⟨Z2275,(R (R Z7456 u16 16) u80 80),Z2275,Z2275⟩,Z3540⟩,⟨⟨Z524,Z5958,Z524,Z524⟩,⟨(R u93 Z1487 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),(R Z7647 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3850⟩,⟨⟨Z714,Z6200,Z714,Z714⟩,⟨(R (R Z1657 u80 80) u88 88),Z7123,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2781 u102 102) u120 120),Z7779,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z4915⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5254 u56 56) u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1142 u88 88),(R Z6538 u40 40),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2182,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2182,Z2182⟩,Z3318⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5574 u60 60) u124 124),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1370,(R (R Z6790 u16 16) u80 80),Z1370,Z1370⟩,⟨(R u109 Z2321 109),(R (R Z7473 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3596⟩,⟨⟨Z555,(R Z6000 u40 40),Z555,Z555⟩,⟨(R u29 Z1504 29),Z6948,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2532 49),(R Z7677 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3882⟩,⟨⟨(R Z774 u80 80),(R (R Z6300 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1811,(R (R Z7173 u16 16) u80 80),Z1811,Z1811⟩,⟨(R u49 Z2901 49),(R Z7804 u40 40),(R u49 Z2901 49),(R u49 Z2901 49)⟩,(R (R Z5039 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5058,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z6312 u16 16) u80 80),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R Z7194 u16 16) u40 40) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2933 113),(R Z7809 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5294 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),Z6552,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2187,(R (R Z7404 u16 16) u80 80),Z2187,Z2187⟩,Z3331⟩,⟨⟨(R u65 Z434 65),Z5591,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R Z6810 u40 40),Z1392,Z1392⟩,⟨(R u109 Z2326 109),(R (R Z7478 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3619⟩,⟨⟨Z561,Z6014,Z561,Z561⟩,⟨(R u29 Z1509 29),Z6970,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2553 113),Z7694,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4740⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5103,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z970 84),(R (R Z6348 u16 16) u80 80),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R u38 (R Z1947 u37 37) 38) u40 40),Z7250,(R (R u38 (R Z1947 u37 37) 38) u40 40),(R (R u38 (R Z1947 u37 37) 38) u40 40)⟩,(R Z2998 u124 124)⟩,⟨⟨Z285,Z5436,Z285,Z285⟩,⟨Z1203,Z6588,Z1203,Z1203⟩,⟨Z2222,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),Z2222,Z2222⟩,Z3434⟩,⟨⟨Z486,(R (R Z5690 u60 60) u124 124),Z486,Z486⟩,⟨Z1414,Z6845,Z1414,Z1414⟩,⟨(R u109 Z2361 109),(R Z7568 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3716⟩,⟨⟨(R Z588 u16 16),(R Z6072 u40 40),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7011 u40 40),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2602 113),Z7738,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4800⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5136,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z6420 u40 40),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z2115 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3183 u61 61)⟩,⟨⟨Z321,(R (R Z5491 u60 60) u124 124),Z321,Z321⟩,⟨Z1315,Z6652,Z1315,Z1315⟩,⟨(R u36 Z2244 36),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3493⟩,⟨⟨Z506,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),Z506,Z506⟩,⟨(R u29 Z1468 29),Z6863,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2473,(R Z7611 u40 40),Z2473,Z2473⟩,Z3767⟩,⟨⟨(R Z616 u80 80),Z6144,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z7076 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2713 113),Z7765,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z5209,Z141,Z141⟩,⟨Z1107,Z6496,Z1107,Z1107⟩,⟨Z2166,(R (R Z7335 u40 40) u88 88),Z2166,Z2166⟩,(R u63 Z3268 63)⟩,⟨⟨Z356,(R (R Z5528 u56 56) u120 120),Z356,Z356⟩,⟨Z1349,Z6770,Z1349,Z1349⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R (R Z7461 u16 16) u40 40) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3547⟩,⟨⟨Z541,Z5974,Z541,Z541⟩,⟨(R u93 Z1492 93),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7653 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3861⟩,⟨⟨(R Z721 u80 80),Z6238,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u38 Z1729 38),Z7141,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2787,Z7786,Z2787,Z2787⟩,(R (R Z4963 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5070 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u36 Z1826 36),(R (R Z7199 u16 16) u80 80),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2965,(R Z7817 u40 40),Z2965,Z2965⟩⟩,⟨⟨Z244,(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z244,Z244⟩,⟨Z1158,Z6560,Z1158,Z1158⟩,⟨Z2197,(R (R Z7410 u16 16) u80 80),Z2197,Z2197⟩,Z3339⟩,⟨⟨(R u65 Z447 65),(R (R Z5605 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R Z6822 u88 88),Z1396,Z1396⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7484 u16 16) u80 80),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3674⟩,⟨⟨Z565,Z6030,Z565,Z565⟩,⟨(R u93 Z1529 93),(R Z6980 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2557 113),(R Z7705 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4753⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5111 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z988 u81 81),Z6366,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R u39 (R Z1999 u37 37) 39) u40 40) u47 47),Z7259,(R (R (R u39 (R Z1999 u37 37) 39) u40 40) u47 47),(R (R (R u39 (R Z1999 u37 37) 39) u40 40) u47 47)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z295 u102 102),Z5443,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z6604 u40 40),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2229,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2229,Z2229⟩,Z3455⟩,⟨⟨Z492,(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),Z492,Z492⟩,⟨(R (R Z1437 u20 20) u60 60),Z6850,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2412 109),(R Z7580 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3726⟩,⟨⟨Z595,Z6084,Z595,Z595⟩,⟨(R u29 Z1567 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2612 113),(R Z7742 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4810 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5145 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z6440,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z2133 u97 97),(R (R (R Z7299 u16 16) u40 40) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3205⟩,⟨⟨Z332,(R (R Z5499 u56 56) u120 120),Z332,Z332⟩,⟨Z1323,Z6704,Z1323,Z1323⟩,⟨(R u36 Z2253 36),(R (R Z7449 u16 16) u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3501⟩,⟨⟨Z510,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z510,Z510⟩,⟨(R u29 Z1475 29),Z6869,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2483 u80 80),Z7632,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3794⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6156,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1631 u16 16),(R (R Z7081 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2731,(R Z7771 u40 40),Z2731,Z2731⟩,(R (R Z4891 u60 60) u124 124)⟩⟩,⟨⟨⟨Z172,(R (R Z5219 u60 60) u124 124),Z172,Z172⟩,⟨Z1119,Z6512,Z1119,Z1119⟩,⟨Z2174,(R Z7345 u40 40),Z2174,Z2174⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5536,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1356,(R (R Z6783 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u109 Z2314 109),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3574⟩,⟨⟨Z545,(R Z5982 u88 88),Z545,Z545⟩,⟨(R u93 Z1496 93),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2525 49),(R (R Z7662 u40 40) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3874⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z6256,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z7148 u40 40),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7794,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,(R (R Z4975 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5090,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R (R Z6326 u16 16) u80 80),Z936,Z936⟩,⟨(R u36 Z1833 36),(R Z7227 u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2979,Z7828,Z2979,Z2979⟩⟩,⟨⟨(R u38 Z262 38),Z5419,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1191,Z6568,Z1191,Z1191⟩,⟨Z2205,(R (R Z7414 u16 16) u80 80),Z2205,Z2205⟩,Z3375⟩,⟨⟨Z460,(R (R Z5640 u60 60) u124 124),Z460,Z460⟩,⟨Z1406,(R Z6827 u88 88),Z1406,Z1406⟩,⟨(R u45 Z2335 45),(R Z7509 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3680⟩,⟨⟨Z573,(R (R Z6044 u16 16) u80 80),Z573,Z573⟩,⟨(R u93 Z1533 93),Z6994,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2577 49),(R Z7709 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4757⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5123 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1023 84),Z6382,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z7269 u40 40),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z299 u102 102),(R (R Z5451 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u29 Z1255 29),(R Z6616 u40 40),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,(R (R Z7435 u16 16) u80 80),Z2236,Z2236⟩,Z3462⟩,⟨⟨Z498,(R (R Z5734 u56 56) u120 120),Z498,Z498⟩,⟨(R u84 Z1444 84),Z6855,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z7594,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3741⟩,⟨⟨Z605,(R (R Z6110 u16 16) u80 80),Z605,Z605⟩,⟨(R u93 Z1581 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),(R Z7746 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4826⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5175 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R Z6458 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2150,(R (R Z7303 u16 16) u80 80),Z2150,Z2150⟩,Z3209⟩,⟨⟨Z347,(R (R Z5506 u60 60) u124 124),Z347,Z347⟩,⟨Z1330,(R (R Z6733 u16 16) u80 80),Z1330,Z1330⟩,⟨(R Z2265 u60 60),(R (R (R Z7453 u16 16) u40 40) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3525⟩,⟨⟨Z518,(R (R Z5864 u56 56) u120 120),Z518,Z518⟩,⟨(R u93 Z1484 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2487 u80 80),(R Z7643 u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3842⟩,⟨⟨(R Z694 u16 16),(R Z6188 u88 88),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1654 u88 88),(R Z7114 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u38 Z2754 38),(R Z7775 u40 40),(R u38 Z2754 38),(R u38 Z2754 38)⟩,(R (R Z4901 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5233,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1138,Z6532,Z1138,Z1138⟩,⟨Z2178,(R Z7376 u40 40),Z2178,Z2178⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z392,(R (R Z5568 u56 56) u120 120),Z392,Z392⟩,⟨Z1360,(R (R Z6787 u16 16) u80 80),Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R (R Z7469 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3589⟩,⟨⟨Z550,Z5994,Z550,Z550⟩,⟨(R u29 Z1501 29),(R (R Z6943 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),(R (R Z7666 u40 40) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3879⟩,⟨⟨(R Z771 u80 80),Z6280,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u39 (R u36 Z1770 36) 39),Z7162,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7800 u40 40),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R (R Z4999 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5098 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z962 u17 17),(R (R Z6342 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u38 Z1941 38),Z7239,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R Z2993 u124 124)⟩,⟨⟨Z275,(R (R Z5428 u60 60) u124 124),Z275,Z275⟩,⟨(R Z1197 u88 88),Z6576,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2212 u47 47),(R (R Z7421 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3417⟩,⟨⟨Z475,(R (R Z5659 u56 56) u120 120),Z475,Z475⟩,⟨Z1410,(R Z6840 u40 40),Z1410,Z1410⟩,⟨(R u45 Z2339 45),Z7547,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3697⟩,⟨⟨Z580,Z6058,Z580,Z580⟩,⟨Z1553,Z7002,Z1553,Z1553⟩,⟨(R u49 Z2587 49),(R Z7733 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4771⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5131,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1030 84),Z6410,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z2084 45),Z7283,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3158⟩,⟨⟨(R u39 Z309 39),(R (R Z5461 u60 60) u124 124),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1293 93),Z6632,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2240,(R (R Z7439 u16 16) u80 80),Z2240,Z2240⟩,Z3467⟩,⟨⟨Z502,(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),Z502,Z502⟩,⟨Z1451,(R Z6859 u40 40),Z1451,Z1451⟩,⟨Z2466,(R Z7607 u40 40),Z2466,Z2466⟩,Z3762⟩,⟨⟨(R Z612 u80 80),Z6130,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7072 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7751,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z4842⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u81 81),(R Z6470 u88 88),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2157,Z7323,Z2157,Z2157⟩,(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩,⟨⟨(R Z351 u103 103),Z5519,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1344,(R Z6756 u40 40),Z1344,Z1344⟩,⟨Z2281,(R (R Z7457 u16 16) u80 80),Z2281,Z2281⟩,Z3542⟩,⟨⟨Z531,Z5962,Z531,Z531⟩,⟨(R u93 Z1488 93),(R (R Z6917 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),(R Z7649 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3852⟩,⟨⟨Z715,(R Z6202 u40 40),Z715,Z715⟩,⟨(R (R Z1658 u80 80) u88 88),Z7127,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2782 u120 120),Z7780,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5255 u60 60) u124 124),Z194,Z194⟩,⟨(R Z1143 u88 88),(R Z6540 u40 40),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2183,(R (R Z7400 u16 16) u80 80),Z2183,Z2183⟩,Z3319⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1380,(R (R Z6791 u16 16) u80 80),Z1380,Z1380⟩,⟨(R u109 Z2322 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3613⟩,⟨⟨Z556,Z6002,Z556,Z556⟩,⟨(R u29 Z1505 29),Z6949,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),(R Z7684 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3883⟩,⟨⟨Z776,(R (R (R Z6302 u16 16) u80 80) u88 88),Z776,Z776⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R Z7176 u88 88),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u49 Z2907 49),(R Z7805 u40 40),(R u49 Z2907 49),(R u49 Z2907 49)⟩,(R (R Z5043 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5061,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z6314 u16 16) u80 80),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u36 Z1820 36),(R (R Z7195 u16 16) u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2934 113),(R Z7813 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5295 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z6554,Z1148,Z1148⟩,⟨Z2188,(R (R Z7406 u16 16) u80 80),Z2188,Z2188⟩,Z3333⟩,⟨⟨(R u65 Z440 65),(R (R Z5595 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z6819 u88 88),Z1393,Z1393⟩,⟨(R u109 Z2328 109),(R (R Z7479 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3620⟩,⟨⟨Z562,Z6016,Z562,Z562⟩,⟨(R u29 Z1510 29),(R Z6972 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2554 113),(R Z7697 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z972 84),Z6358,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u40 40),Z7251,(R (R u38 (R Z1948 u37 37) 38) u40 40),(R (R u38 (R Z1948 u37 37) 38) u40 40)⟩,Z2999⟩,⟨⟨Z287,Z5437,Z287,Z287⟩,⟨Z1204,Z6592,Z1204,Z1204⟩,⟨Z2223,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2223,Z2223⟩,Z3451⟩,⟨⟨Z488,(R (R Z5694 u56 56) u120 120),Z488,Z488⟩,⟨Z1416,Z6847,Z1416,Z1416⟩,⟨(R u109 Z2362 109),(R (R Z7570 u40 40) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3719⟩,⟨⟨(R Z591 u16 16),Z6074,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1564 29),Z7016,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),Z7739,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4802⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5141,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z6424,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3195⟩,⟨⟨Z328,Z5492,Z328,Z328⟩,⟨Z1316,Z6673,Z1316,Z1316⟩,⟨Z2246,(R (R Z7446 u16 16) u80 80),Z2246,Z2246⟩,Z3495⟩,⟨⟨Z507,(R (R Z5848 u56 56) u120 120),Z507,Z507⟩,⟨(R u29 Z1469 29),Z6864,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2475,Z7613,Z2475,Z2475⟩,Z3773⟩,⟨⟨(R Z617 u80 80),Z6146,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1628,(R (R Z7078 u16 16) u80 80),Z1628,Z1628⟩,⟨(R u113 Z2714 113),Z7767,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4856 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z5210,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1108,Z6498,Z1108,Z1108⟩,⟨Z2170,(R Z7336 u88 88),Z2170,Z2170⟩,(R u63 Z3274 63)⟩,⟨⟨Z359,(R (R Z5529 u60 60) u124 124),Z359,Z359⟩,⟨Z1353,(R (R Z6779 u16 16) u80 80),Z1353,Z1353⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R (R Z7462 u16 16) u40 40) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3550⟩,⟨⟨Z542,Z5976,Z542,Z542⟩,⟨(R u93 Z1493 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2522,(R Z7654 u88 88),Z2522,Z2522⟩,Z3866⟩,⟨⟨Z722,Z6244,Z722,Z722⟩,⟨(R u38 Z1730 38),Z7144,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7787,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩,Z4966⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5071,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z923 84),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u36 Z1827 36),(R (R Z7200 u16 16) u80 80),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2967 u60 60),Z7818,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z247,(R (R Z5308 u56 56) u120 120),Z247,Z247⟩,⟨Z1167,Z6562,Z1167,Z1167⟩,⟨Z2198,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2198,Z2198⟩,Z3351⟩,⟨⟨(R u65 Z452 65),Z5632,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R Z6823 u88 88),Z1400,Z1400⟩,⟨(R u45 Z2332 45),(R (R Z7485 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3675⟩,⟨⟨Z567,Z6034,Z567,Z567⟩,⟨(R u93 Z1530 93),(R Z6981 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2558 113),(R Z7706 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4754⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5112 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),Z6368,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R u39 (R Z2001 u37 37) 39) u40 40) u47 47),Z7264,(R (R (R u39 (R Z2001 u37 37) 39) u40 40) u47 47),(R (R (R u39 (R Z2001 u37 37) 39) u40 40) u47 47)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z296 u102 102),Z5447,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z6608 u40 40),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2230,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2230,Z2230⟩,Z3456⟩,⟨⟨Z495,(R (R Z5703 u56 56) u120 120),Z495,Z495⟩,⟨Z1440,Z6851,Z1440,Z1440⟩,⟨(R u109 Z2421 109),Z7583,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3733⟩,⟨⟨Z599,Z6090,Z599,Z599⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z7060 u40 40),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2613 113),(R Z7743 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4819⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5146,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R Z6452 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2136,(R (R Z7300 u16 16) u80 80),Z2136,Z2136⟩,Z3206⟩,⟨⟨Z334,(R (R Z5500 u60 60) u124 124),Z334,Z334⟩,⟨Z1324,(R (R Z6716 u16 16) u80 80),Z1324,Z1324⟩,⟨Z2255,(R (R Z7450 u16 16) u80 80),Z2255,Z2255⟩,Z3503⟩,⟨⟨Z511,(R (R Z5858 u56 56) u120 120),Z511,Z511⟩,⟨(R u29 Z1477 29),Z6872,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2484 u80 80),(R (R Z7635 u40 40) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3800⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6174 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1639,(R Z7099 u40 40),Z1639,Z1639⟩,⟨Z2734,(R Z7772 u40 40),Z2734,Z2734⟩,(R (R Z4895 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z5222,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1120,Z6520,Z1120,Z1120⟩,⟨Z2175,Z7351,Z2175,Z2175⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z380,(R (R Z5538 u56 56) u120 120),Z380,Z380⟩,⟨Z1357,(R (R Z6784 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u109 Z2315 109),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3575⟩,⟨⟨Z546,(R Z5984 u88 88),Z546,Z546⟩,⟨(R u93 Z1497 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2526 49),(R (R Z7663 u40 40) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3875⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6258,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z7150 u40 40),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7795,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R (R Z4976 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5091,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z6328 u16 16) u80 80),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u36 Z1834 36),(R Z7228 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2989,Z7839,Z2989,Z2989⟩⟩,⟨⟨(R u38 Z263 38),Z5420,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1193,(R Z6570 u40 40),Z1193,Z1193⟩,⟨Z2209,(R (R (R Z7415 u16 16) u40 40) u80 80),Z2209,Z2209⟩,Z3382⟩,⟨⟨Z465,(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),Z465,Z465⟩,⟨Z1407,(R Z6828 u88 88),Z1407,Z1407⟩,⟨(R u45 Z2336 45),Z7517,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3682⟩,⟨⟨Z574,Z6046,Z574,Z574⟩,⟨(R u93 Z1534 93),Z6995,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2578 49),(R Z7710 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4765 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5124 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1024 84),Z6384,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z7271 u40 40),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z300,Z5457,Z300,Z300⟩,⟨(R u93 Z1281 93),(R Z6618 u40 40),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,(R (R (R Z7436 u16 16) u40 40) u80 80),Z2237,Z2237⟩,Z3463⟩,⟨⟨Z499,(R (R Z5735 u60 60) u124 124),Z499,Z499⟩,⟨Z1445,(R Z6856 u40 40),Z1445,Z1445⟩,⟨(R (R Z2458 u16 16) u47 47),(R Z7597 u40 40),(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,Z3756⟩,⟨⟨Z606,(R (R Z6112 u16 16) u80 80),Z606,Z606⟩,⟨(R u93 Z1582 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2617 113),(R Z7747 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4827⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5179 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R Z6460 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2151,(R (R Z7305 u16 16) u80 80),Z2151,Z2151⟩,(R u63 Z3216 63)⟩,⟨⟨(R Z348 u103 103),Z5509,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1335,(R Z6736 u88 88),Z1335,Z1335⟩,⟨Z2269,(R (R Z7454 u16 16) u80 80),Z2269,Z2269⟩,Z3531⟩,⟨⟨Z519,(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),Z519,Z519⟩,⟨(R u93 Z1485 93),Z6898,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7644 u40 40) u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3843⟩,⟨⟨(R Z695 u16 16),Z6194,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1655 u80 80),(R Z7117 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2769,Z7776,Z2769,Z2769⟩,Z4907⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5243 u56 56) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1139,Z6534,Z1139,Z1139⟩,⟨Z2179,Z7393,Z2179,Z2179⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5569 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1368,(R (R Z6788 u16 16) u80 80),Z1368,Z1368⟩,⟨(R u109 Z2319 109),(R (R Z7470 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3591⟩,⟨⟨Z551,Z5996,Z551,Z551⟩,⟨(R u29 Z1502 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2530 49),(R Z7667 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3880⟩,⟨⟨(R Z772 u80 80),(R (R Z6294 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u39 (R u36 Z1771 36) 39),Z7168,(R u39 (R u36 Z1771 36) 39),(R u39 (R u36 Z1771 36) 39)⟩,⟨Z2893,(R Z7801 u40 40),Z2893,Z2893⟩,(R (R Z5009 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5099 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z967 84),(R (R Z6344 u16 16) u80 80),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u38 Z1943 38),Z7244,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R Z2994 u124 124)⟩,⟨⟨Z276,Z5429,Z276,Z276⟩,⟨(R Z1198 u88 88),Z6578,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2217,(R (R Z7422 u16 16) u80 80),Z2217,Z2217⟩,Z3422⟩,⟨⟨Z478,(R (R Z5660 u60 60) u124 124),Z478,Z478⟩,⟨Z1411,Z6841,Z1411,Z1411⟩,⟨(R u109 Z2356 109),Z7556,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3704⟩,⟨⟨Z581,Z6062,Z581,Z581⟩,⟨(R u29 Z1554 29),Z7003,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2588 49),Z7734,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4773⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5132,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1031 84),Z6412,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z2089 45),Z7287,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3169⟩,⟨⟨(R u39 Z310 39),Z5462,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1304 u81 81),Z6636,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2241,(R (R Z7442 u16 16) u80 80),Z2241,Z2241⟩,Z3488⟩,⟨⟨Z503,(R (R Z5748 u56 56) u120 120),Z503,Z503⟩,⟨(R u84 Z1453 84),(R Z6860 u40 40),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2467,(R Z7608 u40 40),Z2467,Z2467⟩,Z3763⟩,⟨⟨(R Z613 u80 80),Z6134,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z7073 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7759,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R (R Z4845 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5188 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R Z6478 u88 88),Z1095,Z1095⟩,⟨Z2162,(R Z7324 u40 40),Z2162,Z2162⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R Z352 u103 103),Z5521,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1345,(R (R Z6764 u16 16) u80 80),Z1345,Z1345⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7458 u16 16) u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3543⟩,⟨⟨Z534,Z5966,Z534,Z534⟩,⟨(R u93 Z1489 93),Z6925,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R Z7650 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3854⟩,⟨⟨(R Z718 u80 80),Z6210,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1712,(R Z7129 u40 40),Z1712,Z1712⟩,⟨(R (R Z2783 u102 102) u120 120),Z7781,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z4923⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5256,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z6542,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2184,(R (R Z7401 u16 16) u80 80),Z2184,Z2184⟩,Z3320⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5582 u56 56) u120 120),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1381,(R (R Z6792 u16 16) u80 80),Z1381,Z1381⟩,⟨(R u109 Z2323 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3614⟩,⟨⟨Z557,Z6004,Z557,Z557⟩,⟨(R u29 Z1506 29),Z6956,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2550 113),(R Z7687 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3884⟩,⟨⟨Z883,(R (R (R Z6304 u16 16) u80 80) u88 88),Z883,Z883⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z7189 u16 16) u80 80),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2921 113),(R Z7806 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z5044 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26349 ok26349)
