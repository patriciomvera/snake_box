import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s36494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 12819030159) (lf 83572547584016) (lf 12819030159) (lf 12819030159)) (node (lf 1728707) (lf 116561923440716) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 8707610877302113878028) (lf 1990885) (lf 1990885))) (node (node (lf 9740205143287027277828) (lf 3350935) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 128104447402121) (lf 11275534360) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053954476615417994) (lf 16845471756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257865) (lf 129753378816036) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731956871) (lf 3309933) (lf 9731956871) (lf 9731956871)) (node (lf 1369121227842879504) (lf 7527091322972686172188) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 1130533259983028262) (lf 1728595) (lf 1728595)) (lf 140753327947984)) (node (node (lf 117108257235077) (lf 112163273637964) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813337) (lf 109962706092076) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 17180917787) (lf 2056413) (lf 2056413)) (lf 140753999134952))) (node (node (node (lf 1597587) (lf 3522845) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 900812294115098640) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 9371864833728054919240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 114358605185036) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3408207) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 109961363914776) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 1130538755930636302) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 1044942872669356080) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957193) (lf 3473789) (lf 1140957193) (lf 1140957193)) (node (lf 33538930286613) (lf 8265060165114212745244) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544200348022960848916) (lf 140746078683163) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 68727329169461)) (node (node (lf 118207768879251) (lf 13087703092) (lf 118207768879251) (lf 118207768879251)) (node (lf 499739) (lf 8264961095818015064110) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 76974940848136) (lf 8389369933) (lf 8389369933)) (lf 70926889558125))) (node (node (node (lf 13221568645) (lf 3375405) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 9297942718657935556624) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 2056219) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 9445669792535699652622) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143932933) (lf 3539287) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460010125) (lf 9371909843336049639448) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436432399) (lf 1130537656821645332) (lf 5436432399) (lf 5436432399)) (node (lf 16980484301) (lf 8560172056890246201400) (lf 16980484301) (lf 16980484301))) (node (node (lf 936828446616682632) (lf 810727102260609040) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916265447573) (lf 900818892795478068) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1130531062973005892) (lf 1761367) (lf 1761367)) (lf 139104664461493)) (node (node (lf 13745439023113) (lf 14362632278) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004373065187498) (lf 116560312827956) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 794719) (lf 1152996279987863560) (lf 794719) (lf 794719)) (lf 115457138711704186634616894))) (node (node (node (lf 9597689991) (lf 3424565) (lf 9597689991) (lf 9597689991)) (node (lf 96218610196615) (lf 138548129792016) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 1130531058946473992) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 130851816718356) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552868493) (lf 3195235) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 7895981168451274506268) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 1130512369127571492) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452463) (lf 127556637229126) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190542357) (lf 10939990040) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 1144024267790205000) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553853078) (lf 13959299099) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114783927)) (node (node (lf 828746454143238280) (lf 963882476215304259) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309039) (lf 138550679928886) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 140746616209416) (lf 141302345490641) (lf 141302345490641)) (lf 2105599)))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1138821) (lf 1138821)) (node (lf 14899724430) (lf 6641530507245635469328) (lf 14899724430) (lf 14899724430)) (node (lf 46734412128261) (lf 139651667968076) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 936825693676109836) (lf 1990887) (lf 1990887))) (node (node (lf 110512261111943) (lf 3227973) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160329) (lf 94568200896536) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551710733) (lf 1130537656284774412) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241449) (lf 11140464678) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745222791) (lf 3195253) (lf 11745222791) (lf 11745222791)) (node (lf 3691421747) (lf 109961632350236) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 1153012772662198299) (lf 5839151123) (lf 5839151123)) (lf 16577896691)) (node (node (lf 117110136348821) (lf 810742501865848876) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107974313) (lf 123156845821996) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 1130534363923857512) (lf 1728715) (lf 1728715)) (lf 140753999036600))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1144006673993547792) (lf 1351717) (lf 1351717)) (node (lf 4899528711) (lf 9298113888429124780108) (lf 4899528711) (lf 4899528711)) (node (lf 7852564549) (lf 135249326424076) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3539279) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 123155503644696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 1130504671472320532) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 1062958370958917680) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 64324987297813) (lf 9372080982320913285148) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 16845832248) (lf 134704470319301) (lf 134704470319301)) (lf 16980549875)) (node (node (lf 100615582834823) (lf 13087719478) (lf 100615582834823) (lf 100615582834823)) (node (lf 352283) (lf 116559910174766) (lf 352283) (lf 352283)) (node (lf 15101305037) (lf 6789068426640514777096) (lf 15101305037) (lf 15101305037)) (lf 114852565098911132447113276))) (node (node (node (lf 11074183301) (lf 3522861) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 7822230214356251344912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453641) (lf 1130481580922486792) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 82473304375316) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763674276) (lf 819747501627588636) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449698375) (lf 1130511268676403222) (lf 7449698375) (lf 7449698375)) (node (lf 139104127590573) (lf 7674737355146901635140) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114358941221000) (lf 918813493921603600) (lf 114358941221000) (lf 114358941221000)) (node (lf 103915996881045) (lf 918834390816620598) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672326) (lf 1130538759554515012) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2023543)) (node (node (lf 1677893641) (lf 15033720928) (lf 1677893641) (lf 1677893641)) (node (lf 8389107765) (lf 139650057355316) (lf 8389107765) (lf 8389107765)) (node (lf 1040479) (lf 8560117987306438590472) (lf 1040479) (lf 1040479)) (lf 9445881521099734106334))) (node (node (node (lf 10134610055) (lf 3408183) (lf 10134610055) (lf 10134610055)) (node (lf 127004935774343) (lf 7822338300747308433424) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044949476249747652) (lf 1130538755527983112) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 107762206408726) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552966797) (lf 3178857) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218744414351) (lf 7379481341585722294300) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223377) (lf 1130533259848810532) (lf 6510223377) (lf 6510223377)) (node (lf 16040960209) (lf 140750776959046) (lf 16040960209) (lf 16040960209))) (node (node (lf 46732801187861) (lf 954846689523949592) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 6715398563727063498796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007709) (lf 1130533262801600592) (lf 1007709) (lf 1007709)) (lf 140204310421687)) (node (node (lf 221203) (lf 1008922871206674499) (lf 221203) (lf 221203)) (node (lf 1564855) (lf 7822338321638029361206) (lf 1564855) (lf 1564855)) (node (lf 140752589668572) (lf 6789041407241773760524) (lf 140752589668572) (lf 140752589668572)) (lf 17249050849)))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 1138823) (lf 1138823)) (node (lf 6509797393) (lf 7526974222785304559632) (lf 6509797393) (lf 6509797393)) (node (lf 125907840344261) (lf 139652204838996) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 1152998479011119116) (lf 1925315) (lf 1925315))) (node (node (lf 110512261111941) (lf 3457353) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118005452542083208) (lf 7822203197156533583896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59929625468997) (lf 1130504671069667342) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638012073) (lf 114360350015526) (lf 15638012073) (lf 15638012073))) (node (node (lf 1140973581) (lf 3309943) (lf 1140973581) (lf 1140973581)) (node (lf 12282388627) (lf 123155772080156) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 138002668585008) (lf 16309215443) (lf 16309215443)) (lf 16577880243)) (node (node (lf 7822230220957885309074) (lf 900814494413422636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639145) (lf 8265042159511796252716) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 1130537662727225452) (lf 1810525) (lf 1810525)) (lf 1040507))) (node (node (node (lf 4630618117) (lf 3309861) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 94567664025616) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023060679) (lf 9371909871923351961676) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 91268994875406) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3473749) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 7822338305145354944536) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886822541) (lf 936830091722448916) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 15838576688) (lf 15906726093) (lf 15906726093))) (node (node (lf 44533509398537) (lf 3506559) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568007182266614972436) (lf 900814494748966956) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007206549) (lf 1130537659237564472) (lf 134705007206549) (lf 134705007206549)) (lf 139104664576181)) (node (node (lf 14429642899) (lf 1135007169977540662) (lf 14429642899) (lf 14429642899)) (node (lf 1548459) (lf 139649654702126) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 90169080578056) (lf 16980353237) (lf 16980353237)) (lf 9445872513900345131196))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 7527091316375616405520) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1130494775062216712) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 101165002326036) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 3375457) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763625100) (lf 954855490448949276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879407054918) (lf 1130533258909286422) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 69826438324271) (lf 127556503011396) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013707411) (lf 963849490866397200) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 14362673238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248573974) (lf 1044943973456347206) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 69826975162423)) (node (node (lf 10330428896601853558792) (lf 16912449603) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058221) (lf 8265096207105371308084) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 108860778528776) (lf 17114587351) (lf 17114587351)) (lf 9408965512754617893054))) (node (node (node (lf 13355901063) (lf 3178809) (lf 13355901063) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 9298113855443775946768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044949476249747592) (lf 675616911731638284) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 197919140266084) (lf 11006246948) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 7527046286980976582794) (lf 3309929) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855780147877691534) (lf 6715425576528734748700) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432137) (lf 137999849750566) (lf 14027432137) (lf 14027432137)) (node (lf 15906709713) (lf 134154378182736) (lf 15906709713) (lf 15906709713))) (node (node (lf 117108257235091) (lf 13087506460) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322663) (lf 9371729710346070769708) (lf 135802505322663) (lf 135802505322663)) (node (lf 778267) (lf 15570108443) (lf 778267) (lf 778267)) (lf 16577896681)) (node (node (lf 85837127663780156267462668) (lf 1135024762163740739) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2089151) (lf 9298113876334496874550) (lf 2089151) (lf 2089151)) (node (lf 843877) (lf 7674512144379207122956) (lf 843877) (lf 843877)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 9371648630159615164432) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 138553498501216) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3457357) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154485291) (lf 8264952076524132401176) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 9529679886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 140748629475366) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 3375485) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 7896107269240841109532) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 138004547862576) (lf 64327135158341) (lf 64327135158341)) (lf 68727329415221)) (node (node (lf 1237015) (lf 11677491246) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 9371909854331165917228) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 1153055653616377972) (lf 6510321693) (lf 6510321693)) (lf 2089211))) (node (node (node (lf 78582687194285503361908741) (lf 3227943) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517145063557) (lf 9371720687753653223440) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035937878814244998) (lf 9372081013107238862932) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 1044913185855242254) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217674763) (lf 3408215) (lf 42334217674763) (lf 42334217674763)) (node (lf 90673421238059478307651596) (lf 8265096191712208519192) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 1044916485665652756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 17180917808) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059469) (lf 3342721) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025331) (lf 918829992770109486) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269653364884) (lf 1130517868833275972) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443547861)) (node (node (lf 14429905047) (lf 13691805772) (lf 14429905047) (lf 14429905047)) (node (lf 2056383) (lf 9371909855430677545006) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 891787497708060680) (lf 16980353181) (lf 16980353181)) (lf 2089087))) (node (node (node (lf 2617368583) (lf 3211569) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912193109418018) (lf 112159850332176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912455614661) (lf 1130512367248523272) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 8560181044298291658772) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 3490145) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 6420241642551826022428) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879407022094) (lf 1130494776941264932) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16040943791) (lf 135253084520516) (lf 16040943791) (lf 16040943791))) (node (node (lf 945853788350218387) (lf 1135014318145765392) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1499191) (lf 918844286421270600) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 1130537660177088582) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16577880279)) (node (node (lf 101715094446217) (lf 17047249022) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091053) (lf 112162400469046) (lf 16980091053) (lf 16980091053)) (node (lf 8657838175) (lf 129751499767816) (lf 8657838175) (lf 8657838175)) (lf 211114890608736))) (node (node (node (lf 9739988966106397196292) (lf 3440955) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101716168335525) (lf 85772107743256) (lf 101716168335525) (lf 101716168335525)) (node (lf 614411) (lf 1130504670935449612) (lf 614411) (lf 614411)) (node (lf 197919140249672) (lf 8560181053094384680996) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 25839664226315) (lf 3539307) (lf 25839664226315) (lf 25839664226315)) (node (lf 1071961176664227982) (lf 8264952078723155656732) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206729) (lf 1130517866820010022) (lf 15101206729) (lf 15101206729)) (node (lf 140753462198504) (lf 135255768875116) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 86321931657349) (lf 1597608) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 9371756731943835041836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 16846274670) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17248985321)) (node (node (lf 120956816359564) (lf 1144037463741677664) (lf 120956816359564) (lf 120956816359564)) (node (lf 680003) (lf 117661166649416) (lf 680003) (lf 680003)) (node (lf 942187) (lf 747674507178983436) (lf 942187) (lf 942187)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3178761) (lf 90119) (lf 90119)) (node (lf 12751913102) (lf 7379382255796850196496) (lf 12751913102) (lf 12751913102)) (node (lf 1613893) (lf 117661435084876) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 828739301008605196) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168319113) (lf 900812294651969560) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 1130531059214909452) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 134151425392676) (lf 15638257833) (lf 15638257833))) (node (node (lf 96216999387271) (lf 3342701) (lf 96216999387271) (lf 96216999387271)) (node (lf 167129056133136) (lf 7896026204447548293148) (lf 167129056133136) (lf 167129056133136)) (node (lf 5839167571) (lf 1130534359494672422) (lf 5839167571) (lf 5839167571)) (lf 7986913395)) (node (node (lf 117110136316053) (lf 116561320149076) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405154423445291032) (lf 112161729380396) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827027) (lf 17180917883) (lf 1827027) (lf 1827027)) (lf 1153056760913526968))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 954855489643642896) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 9298167929425630068808) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 9076734909961325903884) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399558) (lf 3440975) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15772000427) (lf 112160387203096) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 1130493676355878932) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1153029265336860720) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 3506557) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 9371864809538799108124) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879316) (lf 1130511270958104632) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 64328208916533)) (node (node (lf 10268893319) (lf 1008905279020490804) (lf 10268893319) (lf 10268893319)) (node (lf 516123) (lf 9371765740242601426990) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 639585917098639368) (lf 6241755165) (lf 6241755165)) (lf 114852675792889672658419804))) (node (node (node (lf 10000375941) (lf 3391789) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 98965710602256) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 138004682096667) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 127552879132686) (lf 1892455) (lf 1892455))) (node (node (lf 42334217674757) (lf 3359067) (lf 42334217674757) (lf 42334217674757)) (node (lf 130304812884133) (lf 9372080980121890029592) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747527) (lf 1130538756333289492) (lf 7449747527) (lf 7449747527)) (node (lf 16980484269) (lf 108863999754296) (lf 16980484269) (lf 16980484269))) (node (node (lf 936828446616682632) (lf 10939924496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973625493) (lf 918833291304992820) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003847) (lf 1130533261996294212) (lf 65426781003847) (lf 65426781003847)) (lf 139104664330421)) (node (node (lf 1677910025) (lf 14362001475) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 117659824472116) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 7231952413996934955016) (lf 8523620447) (lf 8523620447)) (lf 115457138711704186097745982))) (node (node (node (lf 10134560903) (lf 3506485) (lf 10134560903) (lf 10134560903)) (node (lf 127005338443943) (lf 139647641436176) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 1130533257969762312) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 134150351650836) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 3228003) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 9371720694350722990108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448785) (lf 11006148635) (lf 5436448785) (lf 5436448785)) (node (lf 1144045712696983726) (lf 129755660517446) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29138736029701) (lf 10201096216) (lf 29138736029701) (lf 29138736029701)) (node (lf 93696104730989123407855638) (lf 954875282463555660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 13959651408) (lf 778333) (lf 778333)) (lf 16577781975)) (node (node (lf 101165338640520) (lf 1008918473160097859) (lf 101165338640520) (lf 101165338640520)) (node (lf 8523341879) (lf 139650191573046) (lf 8523341879) (lf 8523341879)) (node (lf 141302345474257) (lf 9445777875628221857800) (lf 141302345474257) (lf 141302345474257)) (lf 17249067233)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 122058542596238) (lf 6715317483540607893520) (lf 122058542596238) (lf 122058542596238)) (node (lf 97926681079912863791333380) (lf 117661971955796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 9395634188) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 3293509) (lf 84122371432581) (lf 84122371432581)) (node (lf 828755251310133384) (lf 7822194189957278826520) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162629) (lf 1130538755796418572) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908937) (lf 1044926379994775590) (lf 1908937) (lf 1908937))) (node (node (lf 783705509597364358) (lf 3277173) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282405043) (lf 112160655638556) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 138001057775664) (lf 14430150867) (lf 14430150867)) (lf 16443662547)) (node (node (lf 117110136283269) (lf 11544059948) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974297) (lf 138550008840236) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 1130537662458789992) (lf 2056403) (lf 2056403)) (lf 140753864818872))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338053) (lf 6420241635954756255760) (lf 29140078338053) (lf 29140078338053)) (node (lf 6912925767) (lf 9371900864724097204300) (lf 6912925767) (lf 6912925767)) (node (lf 7852564517) (lf 140746884644876) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3375445) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 1130511268542185492) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788191944845590572) (lf 1153030364848504880) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 44533509398541) (lf 3408255) (lf 44533509398541) (lf 44533509398541)) (node (lf 93089501971846011145191444) (lf 783720904437121068) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 1130531062167699512) (lf 117112149942421) (lf 117112149942421)) (lf 16443662549)) (node (node (lf 118207768879239) (lf 918834384642531382) (lf 118207768879239) (lf 118207768879239)) (node (lf 94905178124558540946620442) (lf 117659421818926) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 81372987424776) (lf 16980386013) (lf 16980386013)) (lf 141304224719085))) (node (node (node (lf 13221666949) (lf 3359023) (lf 13221666949) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 9297969740255699828752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259986953) (lf 1130484879457419272) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 7305649324896429572116) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 3490139) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 11275567132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5033746447) (lf 1130512368188047382) (lf 5033746447) (lf 5033746447)) (node (lf 139104127393965) (lf 108864805060676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 918841536031588368) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 13423149128) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996332616565440534) (lf 1130517868967493702) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 69826975260759)) (node (node (lf 3825410069) (lf 15033172035) (lf 3825410069) (lf 3825410069)) (node (lf 4094009373) (lf 7822338320538517733428) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 8781478916191355863048) (lf 15101321431) (lf 15101321431)) (lf 9445881521099734106302))) (node (node (node (lf 11208351879) (lf 3424567) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 8265060158517142978576) (lf 100617059360903) (lf 100617059360903)) (node (lf 936859236700815496) (lf 1153059502443986952) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870068535266164902) (lf 8560172038198548529174) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6346382602072256233604) (lf 3211625) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 7527055294175667142684) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 1130534359360454692) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040927441) (lf 9003056051943247773766) (lf 16040927441) (lf 16040927441))) (node (node (lf 46732801122309) (lf 10469269532) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669463) (lf 95669054717996) (lf 135802102669463) (lf 135802102669463)) (node (lf 761883) (lf 1130534362313244752) (lf 761883) (lf 761883)) (lf 140204310323383)) (node (node (lf 221195) (lf 1135023662652096579) (lf 221195) (lf 221195)) (node (lf 17114325175) (lf 7896125297933001785398) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 7305550241306580729868) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17249050849)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 6509764625) (lf 7822122127965194256400) (lf 6509764625) (lf 6509764625)) (node (lf 112713432342661) (lf 123159664394326) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 7674728317161321299980) (lf 1990851) (lf 1990851))) (node (node (lf 92919001391241) (lf 3375437) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044936279962468488) (lf 7895990173451506008088) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551661581) (lf 1130511268139532302) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 9445669805729839185958) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 3449251) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308953267) (lf 138548935098396) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 393243) (lf 14430134419) (lf 14430134419)) (lf 9224480056519836713138)) (node (node (lf 7822230218758660702340) (lf 918828892922937388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639129) (lf 9371846803936382615596) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 1130537662861443182) (lf 6510321749) (lf 6510321749)) (lf 1007731))) (node (node (node (lf 2483200005) (lf 3326245) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 7379472327789397770256) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 9298167931624653324364) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 828740400520232974) (lf 15638241445) (lf 15638241445))) (node (node (lf 909820592747806859) (lf 3490133) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 59926672416781) (lf 9298077831044803428376) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 936830094608564244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726061) (lf 15972810800) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436219409) (lf 3539327) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 819750800967778350) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 891820483057057819) (lf 134704470204565) (lf 134704470204565)) (lf 16980549861)) (node (node (lf 118209782145171) (lf 13422362691) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 8265042160611307880494) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 6789149491433807593480) (lf 14832803997) (lf 14832803997)) (lf 9445872513900345000124))) (node (node (node (lf 1543577607) (lf 3506479) (lf 1543577607) (lf 1543577607)) (node (lf 30239724199943) (lf 7822239221555506102288) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874249) (lf 137997836484616) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 7674728321559367811092) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093899) (lf 3408225) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433647) (lf 963862689703706652) (lf 1433647) (lf 1433647)) (node (lf 12322848423588385046542) (lf 1130534358420930582) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 69826438291503) (lf 129755526299716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161191059) (lf 963877532305375248) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 15033761888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038389123694614) (lf 1130531063107223622) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 69826975031351)) (node (node (lf 84122774184073) (lf 16913031292) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 9298113875234985246772) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 9445624753240890982408) (lf 1827031) (lf 1827031)) (lf 2105473))) (node (node (node (lf 13356032135) (lf 3277113) (lf 13356032135) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 9371900831738748370960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044949476249731208) (lf 1130493675819008012) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353597059760200) (lf 1153011673150652452) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046286980775231620) (lf 3342697) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 98966515908636) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724066449) (lf 1130504672680280102) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248919761) (lf 129757942218856) (lf 17248919761) (lf 17248919761))) (node (node (lf 99516339626131) (lf 963856087936163868) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 98967589650476) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 16846225512) (lf 680011) (lf 680011)) (lf 16577896633)) (node (node (lf 103914386137229) (lf 1135030259721961539) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 9371954895824997842998) (lf 565315) (lf 565315)) (node (lf 942181) (lf 7305649320498383061004) (lf 942181) (lf 942181)) (lf 3293443)))) (node (node (node (node (lf 1335435) (lf 3440925) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 783718703803252752) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 139653010145376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 8560181039900245147660) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 3490125) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154468875) (lf 100065759117336) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947084) (lf 16845488142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 936849882931986480) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473615) (lf 3391869) (lf 3288473615) (lf 3288473615)) (node (lf 29140480991253) (lf 9371846795140289593372) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 138004682096688) (lf 64327135158293) (lf 64327135158293)) (lf 64329148440629)) (node (node (lf 47832447000599) (lf 1008901980485607470) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416524441) (lf 98967723868206) (lf 12416524441) (lf 12416524441)) (node (lf 6241820749) (lf 630578717843881992) (lf 6241820749) (lf 6241820749)) (lf 2056435))) (node (node (node (lf 9463472261) (lf 3260711) (lf 9463472261) (lf 9463472261)) (node (lf 125906229469349) (lf 6715398548333900709904) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 9372081019704308629600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 7674674275065304383502) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 3424599) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238057828838834188) (lf 9298113859841822457880) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 1062930883167870996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 1153049056546455600) (lf 16980484325) (lf 16980484325))) (node (node (lf 114908697059465) (lf 878287698908119056) (lf 114908697059465) (lf 114908697059465)) (node (lf 99517816152213) (lf 1144009974139043886) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 13153894427) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16443547829)) (node (node (lf 7896026202252887867526) (lf 14228414548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 100067638165556) (lf 1466539) (lf 1466539)) (node (lf 9298167940976408625308) (lf 936823494652854280) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023792239))) (node (node (node (lf 2617434119) (lf 3244337) (lf 2617434119) (lf 2617434119)) (node (lf 10847144907794593103878) (lf 116557896908816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 1130517864806744072) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 8707754996888236507156) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787525) (lf 3514795) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060967) (lf 6715389547731715719196) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879004368910) (lf 137999715532836) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 17114718439) (lf 140750642741316) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 774702703288090648) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 954873083440300104) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 1130538759688732742) (lf 999917328870719638) (lf 999917328870719638)) (lf 16577880247)) (node (node (lf 828746454143238280) (lf 918844286085726280) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091037) (lf 116560447045686) (lf 16980091037) (lf 16980091037)) (node (lf 8657838173) (lf 130851011411976) (lf 8657838173) (lf 8657838173)) (lf 17249067261))) (node (node (node (lf 9740205138888510980100) (lf 3473723) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 92919941079177) (lf 7526974227183351070744) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 1130511268005314572) (lf 15772262603) (lf 15772262603)) (node (lf 1908967) (lf 8707755005684329529380) (lf 1908967) (lf 1908967))) (node (node (lf 3154255887) (lf 3178861) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 9371756723147742019612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027399313) (lf 11140382747) (lf 14027399313) (lf 14027399313)) (node (lf 130857723298000) (lf 140753461313646) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 99516339658901) (lf 109962437656611) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076626847213796245654) (lf 100067101294636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 16375513115) (lf 1827037) (lf 1827037)) (lf 17248985273)) (node (node (lf 120958896808084) (lf 1144052852273938499) (lf 120958896808084) (lf 120958896808084)) (node (lf 1614019) (lf 123158724870216) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 7231871351402665394188) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457285))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14899396750) (lf 7822104113566684741648) (lf 14899396750) (lf 14899396750)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 882782497342357516) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454791) (lf 3178821) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160357) (lf 918826693161484312) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388921925) (lf 1130533258238197772) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908965) (lf 140748495257636) (lf 1908965) (lf 1908965))) (node (node (lf 11745239183) (lf 3285391) (lf 11745239183) (lf 11745239183)) (node (lf 167129056116752) (lf 9297978754052024352796) (lf 167129056116752) (lf 167129056116752)) (node (lf 5704933395) (lf 1130537658029604902) (lf 5704933395) (lf 5704933395)) (lf 7852679251)) (node (node (lf 99516339626117) (lf 138551552704636) (lf 99516339626117) (lf 99516339626117)) (node (lf 171527639580696) (lf 116559775957036) (lf 171527639580696) (lf 171527639580696)) (node (lf 1827019) (lf 17181925504) (lf 1827019) (lf 1827019)) (lf 140753999134904))) (node (node (node (lf 1089541) (lf 3244321) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 1008898685172187152) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 9371954905720602493000) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 127552744914956) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 3457359) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745452171) (lf 116558433779736) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 1130494775867523092) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 13288128560) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3539325) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 8265096193911231774748) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308434414017740820) (lf 1130512370469748792) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 13724936101522781798452)) (node (node (lf 12282175639) (lf 12215148598) (lf 12282175639) (lf 12282175639)) (node (lf 417835) (lf 109962840309806) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 6789041405042750504968) (lf 8389369885) (lf 8389369885)) (lf 114852675792889672658288700))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 7379508356586416799760) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 138005084799003) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 130851414065166) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 3391835) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 783718704608559132) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436399631) (lf 1130493676490096662) (lf 5436399631) (lf 5436399631)) (node (lf 15906480301) (lf 8560181064089500958776) (lf 15906480301) (lf 15906480301))) (node (node (lf 114358941237388) (lf 9664225296) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702591025317) (lf 12215189558) (lf 134702591025317) (lf 134702591025317)) (node (lf 65427317907527) (lf 1130534361507938372) (lf 65427317907527) (lf 65427317907527)) (lf 134705544077493)) (node (node (lf 3825410071) (lf 14362894422) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 123157382692916) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 7305739390291907379208) (lf 778327) (lf 778327)) (lf 115457101795695841518534718))) (node (node (node (lf 11208302727) (lf 3522869) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 7527172381168909221904) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455598217) (lf 1130534357481406472) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 9445804903823055896596) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093893) (lf 3309923) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943850287122137102) (lf 6715398554930970476572) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223433) (lf 16845668388) (lf 6510223433) (lf 6510223433)) (node (lf 16040960233) (lf 130855172161606) (lf 16040960233) (lf 16040960233))) (node (node (lf 46732801155093) (lf 13087473688) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 1144026466813460556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761939) (lf 16846028880) (lf 761939) (lf 761939)) (lf 16577781943)) (node (node (lf 101165338624136) (lf 1144026463994478659) (lf 101165338624136) (lf 101165338624136)) (node (lf 8523341871) (lf 9298059833138968330294) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 6051171644292049518604) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17249067233)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 1946361873) (lf 85771570872336) (lf 1946361873) (lf 1946361873)) (node (lf 97926681115941660810297348) (lf 123159530176596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1044912086343614476) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454789) (lf 3162439) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468516) (lf 9371720692151699734552) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388872717) (lf 1130493675953225742) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908905) (lf 107763280150566) (lf 1908905) (lf 1908905))) (node (node (lf 1187857) (lf 3162487) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 116558702215196) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 138001863180336) (lf 16309199059) (lf 16309199059)) (lf 16443662515)) (node (node (lf 6641530511650192507012) (lf 11543273516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 139649520484396) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 1130538761970434152) (lf 2056395) (lf 2056395)) (lf 2056315))) (node (node (node (lf 4630585349) (lf 3227941) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608674) (lf 6641602564839673528336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5839052807) (lf 8265105227498765598796) (lf 5839052807) (lf 5839052807)) (node (lf 6778560549) (lf 9003083041655174840332) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3391829) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416811) (lf 139648178307096) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 891794098334777364) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429720636300764741676) (lf 1153035862406725680) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3288473609) (lf 3441023) (lf 3288473609) (lf 3288473609)) (node (lf 93091568025198314593337380) (lf 810742502201393196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 1130533261190987832) (lf 134705007206597) (lf 134705007206597)) (lf 16443662517)) (node (node (lf 118209782161559) (lf 954863182198366262) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 123156980039726) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 6789077433839769534472) (lf 15101304989) (lf 15101304989)) (lf 139104664395965))) (node (node (node (lf 13221798021) (lf 3408175) (lf 13221798021) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 100065222246416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 1130485978969063432) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 7674593213570546450452) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 3539291) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 900812294920405020) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449698319) (lf 16845553686) (lf 7449698319) (lf 7449698319)) (node (lf 9298226494919463764140) (lf 9445624786226239815748) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5570207763) (lf 954842291477438480) (lf 5570207763) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 13691584588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672278) (lf 13288128539) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 69826975260727)) (node (node (lf 31337759285257) (lf 15033983072) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107757) (lf 9298077846437966217268) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 107761266884616) (lf 17114603743) (lf 17114603743)) (lf 9445881521099733975230))) (node (node (node (lf 13355835527) (lf 3506487) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 9298077826646756917264) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560226109437932765320) (lf 639588114712608780) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 140747555733526) (lf 1908841) (lf 1908841))) (node (node (lf 7526974222789667537028) (lf 3228009) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131404458746023) (lf 7895990175650529263644) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388905489) (lf 1130537657895387172) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248936145) (lf 9445777909713082318918) (lf 17248936145) (lf 17248936145))) (node (node (lf 86321931657363) (lf 10940022812) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418983) (lf 7379481350381815316524) (lf 135801968418983) (lf 135801968418983)) (node (lf 778323) (lf 1130537660848177232) (lf 778323) (lf 778323)) (lf 9372058511608756486326)) (node (node (lf 1286173) (lf 1144030862041055299) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 8265060179407863906358) (lf 1564847) (lf 1564847)) (node (lf 140752589668560) (lf 78074720927756) (lf 140752589668560) (lf 140752589668560)) (lf 2105569)))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 1335431) (lf 1335431)) (node (lf 158331553644560) (lf 8264843985735028801552) (lf 158331553644560) (lf 158331553644560)) (node (lf 117111478853765) (lf 138552827412566) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 107761535320076) (lf 1990819) (lf 1990819))) (node (node (lf 110511187435657) (lf 3391821) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279962452104) (lf 9297942723055982067736) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947140) (lf 1130512367651176462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742795) (lf 127554489745446) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973577) (lf 3187075) (lf 1140973577) (lf 1140973577)) (node (lf 16308920467) (lf 139648446742556) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 2056240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2007157)) (node (node (lf 7822230220957683957892) (lf 1008900880973979692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973658265) (lf 8265060173910305767468) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321741) (lf 1130538762373087342) (lf 6510321741) (lf 6510321741)) (lf 1007723))) (node (node (node (lf 4630683653) (lf 3162407) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 7527046280379342618640) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575462789314) (lf 9298167936022699835476) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 882783596853985294) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 9371864807339775852568) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 9932333076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 16375513136) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 82209907429028706310520840) (lf 3211649) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 93091568025198314593222676) (lf 11678318638) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364932) (lf 891820486613844036) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549845)) (node (node (lf 12282159239) (lf 13423370312) (lf 12282159239) (lf 12282159239)) (node (lf 1564851) (lf 8265060175009817395246) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 828737101985349640) (lf 16980353229) (lf 16980353229)) (lf 9445872513899808129212))) (node (node (node (lf 2617319431) (lf 3522863) (lf 2617319431) (lf 2617319431)) (node (lf 56628540203047) (lf 9297978747454954586128) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101532530700077023300) (lf 1130504670667014152) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6912794663) (lf 107762072190996) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835723) (lf 3440993) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189349415) (lf 1134999475544096796) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182422974478) (lf 1130538756467507222) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 8523735087) (lf 130855037943876) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 1008885487811190800) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 16912810108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 1130533262130511942) (lf 135804116164759) (lf 135804116164759)) (lf 13798700558169410289718)) (node (node (lf 101715094462613) (lf 17046986878) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 2089183) (lf 114358336749576) (lf 2089183) (lf 2089183)) (lf 70927023841377))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 9372080975723843518480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 1130494775330652172) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 107763145932836) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046286980976582788) (lf 3391851) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071952929991475342) (lf 7527082315773431414812) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206733) (lf 1130511269750145062) (lf 15101206733) (lf 15101206733)) (node (lf 17248886993) (lf 130857453863016) (lf 17248886993) (lf 17248886993))) (node (node (lf 117108525670547) (lf 95668786454574) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 7379508371979579588652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679963) (lf 15838576667) (lf 679963) (lf 679963)) (lf 17249001657)) (node (node (lf 121508719730829) (lf 1135030264486920288) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 112163608428616) (lf 581699) (lf 581699)) (node (lf 827459) (lf 90169349013516) (lf 827459) (lf 827459)) (lf 3326211)))) (node (node (node (node (lf 1597579) (lf 3473693) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 810740301567524880) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 139654889193596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 8707754992490189996044) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3539277) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7181033515) (lf 7527091320773662916632) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939107644646129676) (lf 1130531059349127182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 891820483057057840) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957263) (lf 3416479) (lf 5435957263) (lf 5435957263)) (node (lf 64324987412517) (lf 7822338307344378200092) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 138005084799024) (lf 64327135043605) (lf 64327135043605)) (lf 68727329300565)) (node (node (lf 10268893331) (lf 12080930868) (lf 10268893331) (lf 10268893331)) (node (lf 833265998702641304) (lf 100067235512366) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369941) (lf 6789032397843495747592) (lf 8389369941) (lf 8389369941)) (lf 2056427))) (node (node (node (lf 10000343173) (lf 3309863) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 95667175669776) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575395639430) (lf 137997836312584) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 107761669537806) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 3473751) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 9371900836136794882072) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 1130533258775068692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 7305793459875714990136) (lf 15906676941) (lf 15906676941))) (node (node (lf 114908697043081) (lf 878296495001272336) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 819754099502661684) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 13154345028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443416757)) (node (node (lf 1253401) (lf 14227767363) (lf 1253401) (lf 1253401)) (node (lf 2056371) (lf 109963242962996) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 9127198728) (lf 1826911) (lf 1826911)) (lf 70927023726655))) (node (node (node (lf 4764917767) (lf 3375413) (lf 4764917767) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 117657408552976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035271) (lf 9127026696) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 114359142055956) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293082253) (lf 3539297) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 94568469331996) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 1130504672546062372) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 9445777908613570691140) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509587) (lf 783709902542848024) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508519) (lf 963880282695057480) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 1153030364848939078) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114783975)) (node (node (lf 84122707067016) (lf 918844288233209928) (lf 84122707067016) (lf 84122707067016)) (node (lf 1135011022027194524) (lf 117659958689846) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 8657838161) (lf 134149546344456) (lf 8657838161) (lf 8657838161)) (lf 17249067261))) (node (node (node (lf 9740205143286557491204) (lf 3506491) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128104447402149) (lf 8264843990133075312664) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 1130512367516958732) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 114360215797796) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731956875) (lf 3195245) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365777) (lf 100066027552796) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206673) (lf 16845684774) (lf 15101206673) (lf 15101206673)) (lf 140753462198480)) (node (node (lf 117108525703317) (lf 109962438402120) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651826838) (lf 7822239236948668891180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 16846323828) (lf 1810643) (lf 1810643)) (lf 16443580601)) (node (node (lf 120958896808076) (lf 5756068777307456864272) (lf 120958896808076) (lf 120958896808076)) (node (lf 1630403) (lf 138551887888456) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 7305658327697637818380) (lf 1892581) (lf 1892581)) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3227913) (lf 1106053) (lf 1106053)) (node (lf 14899724438) (lf 6420169578360718196752) (lf 14899724438) (lf 14899724438)) (node (lf 55531042086981) (lf 138552156323916) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 891789696731316236) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325703) (lf 3195205) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447385737) (lf 6715389545532692463640) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 1130534357749841932) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 882796790993518630) (lf 15638241481) (lf 15638241481))) (node (node (lf 11745222795) (lf 3482023) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 9371765730346996776988) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 1130538757541249062) (lf 7718232147) (lf 7718232147)) (lf 7986896947)) (node (node (lf 117108525670533) (lf 783720897659125804) (lf 117108525670533) (lf 117108525670533)) (node (lf 171527639564312) (lf 117659287601196) (lf 171527639564312) (lf 171527639564312)) (node (lf 2056415) (lf 1130533264412213352) (lf 2056415) (lf 2056415)) (lf 135256306679992))) (node (node (node (lf 872488965) (lf 3293473) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 1134999474738790416) (lf 1466531) (lf 1466531)) (node (lf 5839069255) (lf 8265096220299510841420) (lf 5839069255) (lf 5839069255)) (node (lf 7315693605) (lf 129751768203276) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3490127) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 117657945423896) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323589) (lf 137998641790996) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 1044943972181000240) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3288473613) (lf 3359103) (lf 3288473613) (lf 3288473613)) (node (lf 64325255864341) (lf 9371909845535072895004) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509764628) (lf 12348489755) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 13724904574675183108148)) (node (node (lf 14429659287) (lf 12214362166) (lf 14429659287) (lf 14429659287)) (node (lf 417819) (lf 112161863598126) (lf 417819) (lf 417819)) (node (lf 15101305045) (lf 78074452492296) (lf 15101305045) (lf 15101305045)) (lf 114852675792889672121417788))) (node (node (node (lf 13221601413) (lf 3506477) (lf 13221601413) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 7527082309176361648144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874311) (lf 1130480481410842632) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 6789077440436839301140) (lf 7986815079) (lf 7986815079))) (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 810740302372831260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747471) (lf 137998776008726) (lf 7449747471) (lf 7449747471)) (node (lf 139104127590605) (lf 127555697705016) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114358941237384) (lf 13087408144) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702591025301) (lf 900819992307105846) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 1130537660042870852) (lf 65426780905495) (lf 65426780905495)) (lf 9298262528114529304756)) (node (node (lf 31337759301641) (lf 15033172003) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 138550545711156) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 101164197019656) (lf 8523604055) (lf 8523604055)) (lf 140204310388959))) (node (node (node (lf 13355786375) (lf 3359031) (lf 13355786375) (lf 13355786375)) (node (lf 127005875314855) (lf 9371846788543219826704) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595131529) (lf 1130537656016338952) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 101165136543766) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 3342691) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943849737030778894) (lf 95667980976156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436416017) (lf 1130531060825522212) (lf 5436416017) (lf 5436416017)) (node (lf 17248936173) (lf 134153707094086) (lf 17248936173) (lf 17248936173))) (node (node (lf 46731190509573) (lf 918817891968114712) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717107859607) (lf 1144052855092527228) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 1130531063778312272) (lf 761931) (lf 761931)) (lf 16577650871)) (node (node (lf 237595) (lf 963886874261880899) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 9371846809433940754486) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 6124958620587021942796) (lf 123709958095056) (lf 123709958095056)) (lf 2105597)))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 1597573) (lf 1597573)) (node (lf 6509797401) (lf 7379400270195359711248) (lf 6509797401) (lf 6509797401)) (node (lf 117111747322053) (lf 138552693194836) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1107962482066325516) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325701) (lf 3293511) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 95667712540696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 1130494775464869902) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638012073) (lf 108862791794726) (lf 15638012073) (lf 15638012073))) (node (node (lf 9346855575561) (lf 3252619) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 117658213859356) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 138001997414448) (lf 14295916691) (lf 14295916691)) (lf 16577880275)) (node (node (lf 7822122132367603810436) (lf 13087637548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107875993) (lf 7527172396562072010796) (lf 101717107875993) (lf 101717107875993)) (node (lf 1126021967398977738) (lf 1130534364192292972) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 1024123))) (node (node (node (lf 2483134469) (lf 3260709) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 6715389541134645952528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 9298122895628379537484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 666610813397794830) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 7896107267041817853976) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 1130512368053829652) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484331) (lf 15570108464) (lf 16980484331) (lf 16980484331))) (node (node (lf 5435957257) (lf 3473791) (lf 5435957257) (lf 5435957257)) (node (lf 93091568025198314593337364) (lf 11544100908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 1130534360702631992) (lf 121510330671253) (lf 121510330671253)) (lf 139104664576213)) (node (node (lf 12282159251) (lf 1008906378532118582) (lf 12282159251) (lf 12282159251)) (node (lf 1548467) (lf 138550143057966) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 82472499068936) (lf 14832804045) (lf 14832804045)) (lf 9445872513900345131228))) (node (node (node (lf 7231862348606289805445) (lf 3440943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 7379517363785671557136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 1130493675550572552) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 828743699055116308) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 3318163) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 918826693429919772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449665551) (lf 1130531059885998102) (lf 7449665551) (lf 7449665551)) (node (lf 1957999) (lf 114362363281476) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 954870333050617872) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 14228455508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419007622332438) (lf 16845946950) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 65428660084791)) (node (node (lf 3825410057) (lf 16912769148) (lf 3825410057) (lf 3825410057)) (node (lf 8389107741) (lf 9371864822732938641460) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 9445615746041636225032) (lf 1843423) (lf 1843423)) (lf 9445881521099197104318))) (node (node (node (lf 11208417415) (lf 3522871) (lf 11208417415) (lf 11208417415)) (node (lf 127005338427527) (lf 9371864802941729341456) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044945627757707400) (lf 1130484879725854732) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1621353597059760200) (lf 891802890870849572) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046280383705464964) (lf 3260777) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 9297942725255005323292) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 1130538757407031332) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248919785) (lf 127557308317776) (lf 17248919785) (lf 17248919785))) (node (node (lf 99516071190675) (lf 10469531676) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418967) (lf 7527055302971760164908) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 1130538760359821392) (lf 778315) (lf 778315)) (lf 17249001717)) (node (node (lf 1946329101) (lf 1008923977362178134) (lf 1946329101) (lf 1946329101)) (node (lf 17114325167) (lf 9298077847537477845046) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652176) (lf 8707502790911056789516) (lf 140752589652176) (lf 140752589652176)) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1597575) (lf 1597575)) (node (lf 158336117047312) (lf 9297861653864642740240) (lf 158336117047312) (lf 158336117047312)) (node (lf 125908377247941) (lf 139652339056726) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 8707745985290935238668) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261177481) (lf 3440973) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 1130517865209397262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 109412288176133265261412394) (lf 130853024677926) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 26939175854089) (lf 3219847) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929043885775664726162) (lf 7527172387765978988572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 138004279394352) (lf 1744981) (lf 1744981)) (lf 68727329415253)) (node (node (lf 7822230220957885309060) (lf 11678277678) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622761) (lf 9371900847131911159852) (lf 12416622761) (lf 12416622761)) (node (lf 8389402717) (lf 1130538762775740532) (lf 8389402717) (lf 8389402717)) (lf 2072827))) (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 7822194185559232315408) (lf 125905692598437) (lf 125905692598437)) (node (lf 963880284776317062) (lf 9371954912317672259668) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 9529851918) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932939) (lf 3359063) (lf 42333143932939) (lf 42333143932939)) (node (lf 90671650296583557193433100) (lf 7896161310237346398232) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707800064226900869260) (lf 16845537300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 16509747248) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79724190736521) (lf 3244417) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740197) (lf 900815594260594734) (lf 101716973740197) (lf 101716973740197)) (node (lf 990909030104334484) (lf 1130512371275055172) (lf 990909030104334484) (lf 990909030104334484)) (lf 16980549813)) (node (node (lf 14429642887) (lf 13690830915) (lf 14429642887) (lf 14429642887)) (node (lf 1564843) (lf 8265096203806836424750) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 882780298319101960) (lf 14832738461) (lf 14832738461)) (lf 9335178535360133824700))) (node (node (node (lf 4764803079) (lf 3178801) (lf 4764803079) (lf 4764803079)) (node (lf 10846928735012479320070) (lf 109960827043856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101424440460528091144) (lf 1130511267736879112) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040927463) (lf 108861583835156) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720901) (lf 3473761) (lf 86321394720901) (lf 86321394720901)) (node (lf 34637904994343) (lf 1144006674798854172) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879407054862) (lf 1153003976569085974) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114718443) (lf 134153572876356) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 1134986279256612880) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 17047027838) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 1130534361642156102) (lf 135804116066455) (lf 135804116066455)) (lf 17114783987)) (node (node (lf 101715094462601) (lf 17046683715) (lf 101715094462601) (lf 101715094462601)) (node (lf 12684992669) (lf 109963377180726) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 127552476479496) (lf 1843297) (lf 1843297)) (lf 211114890608764))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 756690509505986584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 630859) (lf 137998104920076) (lf 630859) (lf 630859)) (node (lf 197919140266056) (lf 108862657576996) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1171471) (lf 3457387) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 7896017197248293535772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027432081) (lf 1130512369261789222) (lf 14027432081) (lf 14027432081)) (node (lf 1153052362330144976) (lf 140753058660456) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 117110136283283) (lf 1376419) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 7822230229749414133804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 16846258284) (lf 614427) (lf 614427)) (lf 16577798329)) (node (node (lf 103364630315148) (lf 1144037459110920259) (lf 103364630315148) (lf 103364630315148)) (node (lf 614467) (lf 116561655005256) (lf 614467) (lf 614467)) (node (lf 843843) (lf 8707601870102859120652) (lf 843843) (lf 843843)) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3490077) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 11275468816) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 8265060189303468556360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 9445624755439914237964) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454313395251101828) (lf 3359055) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745468587) (lf 9297978751853001097240) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 1130534357884059662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 13153894448) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 3441021) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987412501) (lf 7896125283639350624284) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262509879364) (lf 138005219033136) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 68727329300533)) (node (node (lf 100615582834835) (lf 12080144436) (lf 100615582834835) (lf 100615582834835)) (node (lf 499755) (lf 7379517380278345973806) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 7674476113383164837896) (lf 6241820701) (lf 6241820701)) (lf 2072701))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 7527055287578597376016) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 137998641618964) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 108861181181966) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 3490135) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 9298122867041077215256) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436432455) (lf 1130534358286712852) (lf 5436432455) (lf 5436432455)) (node (lf 15906676909) (lf 107764488110136) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724123619464) (lf 783705504496336912) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573461) (lf 12080971828) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 16845930564) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104664461525)) (node (node (lf 1677910037) (lf 14228676692) (lf 1677910037) (lf 1677910037)) (node (lf 2056363) (lf 112162266251316) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 1044909887320358920) (lf 6510338135) (lf 6510338135)) (lf 115457138711704186634747998))) (node (node (node (lf 4765048839) (lf 3391797) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 123154966773776) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 16845438984) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 127553281785876) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479126669) (lf 3162467) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049810447) (lf 7379472334386467536924) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448841) (lf 1130511269615927332) (lf 5436448841) (lf 5436448841)) (node (lf 17114718383) (lf 114362497499206) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004497941) (lf 10200834072) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 1135017068535447624) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 1153059506604736582) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114783959)) (node (node (lf 101165338640532) (lf 954875276826345539) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564735) (lf 123157516910646) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695248) (lf 135249057988616) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 141304359002337))) (node (node (node (lf 9740205143287027277830) (lf 3522875) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101716168335497) (lf 9297861658262689251352) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772246155) (lf 1130517865075179532) (lf 15772246155) (lf 15772246155)) (node (lf 15638257833) (lf 127554355527716) (lf 15638257833) (lf 15638257833))) (node (node (lf 96216999387275) (lf 3244397) (lf 96216999387275) (lf 96216999387275)) (node (lf 167129056133164) (lf 7379517370382741323804) (lf 167129056133164) (lf 167129056133164)) (node (lf 1008921229187940496) (lf 1130531060959739942) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140753462165712)) (node (node (lf 99516071190661) (lf 109964250382408) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 7896026213243641315372) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 16846340214) (lf 1810635) (lf 1810635)) (lf 17248886969)) (node (node (lf 990895282651824268) (lf 6641512492847125954576) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1663171) (lf 139651399532616) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 91268860657676) (lf 1925349) (lf 1925349)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p36494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17aa43ac92910ea0eaa816c21b2059411e096807ea08b0fb4101504387fa196c2308438a083088c7a4503f8ece0dea29fc1d3014114ee29d857d0a7d40f615280cf01fe3d72210c3fb084140ee2d981f8a07316242c285589f73096c18188359f7220d2488c35b04b924361fd80471221223e447890d0ea9020610d8080a06f1a4c356502985a6042a7e3c3f506c2406c8179029111d2446258841e86e31d5c30b436d86da0dc41e048e1922e23842fd490d919e244213ac22304e9194e48a890c8103194c7e3407f80fe0004040503586d209d2819c3f3005a1032818c1d51efd221e15383c0900b2014443502f8436195412e502d85b2096a815c3f111e71754103483f91e620fa814c8cf1079409e2c284b2a04b186c33a50238cbe1db4810c60f0dc5407e33a888d11d13ec616d825a8ac30ff422d8fb08abf157c2c185609ecf01cc7b3501d8a161572789c3fb1e2540561b0901491e722044798670a03719442a3842e90133fe402b88f100fa0df6467880886f70dec1da837ca03300ec09b8fde90e3086443850158436405280bc21b06ba09747dd8676a02b192c02d825c886b0ff421a501380da10e21abc23903160d4e1ab83af06a53d260398f48a023069c2e9855ca01f05f42d98538a01b2f1c1e68b72a01716042bd83eb0f9940263b0852ca00f08840228246a00b053c0c6500389f23faa800c5a70bcd3ffe00c80d31e393ff63c785a1017e127c35482b91ff72484422c9071089212644188489ff3192433a4ff78ede14e27fac29905c53fce31f824e86d70dcc1b5828c8a5714ac2c74ff1815203aa7f7c5cf04113fb61f383749fd71fb42f64fe9912a24744504f0b85c61e447854f7d9efa0e1a7f3c88111e53f960a781929fc717f42ff86e30df53f86054810a9fbf02a40774fdd9e6a0f0438883169f5b0eac7d689189e573cac2c74fd182ea3f427edc22304ef199c13b4fd982160a8405482ce8bdf272410989608bdb17bc2bd85ec926724cc43fc3ab110621fa7ebc3631fab24b4435c91310d53f4e1fd863b084616cc29981fa9fa316cc0fd4f9d9f3a084c1088a789f9f173c2f34fcd815203b27e5c50d0e25242648b89089f93089415080229f8f0d7412e490b87ea017c2174905905e24144854fc586160f027e1c2230cc6185a401c8df100520ae03d882b100b245c4024fc191da216e487885a9f7f19cc7dec25b1f77237c4744fb9922a215a7dbc453088e3162660cd31064633027dac51f1f67247c457c913115d3ec602084209f5f185c3cd870f0b1d3eb649488749f57165c3d14fa990aa0b9a205c3f30815223648a888c845f0864117412f824204bc0968e089c8f07240e181cf1c8d1e8e3c787a28e171e6c3854fa787e6187c226840a8e171c2c2c7487186461884019823087070e0c41a891510e11d0e3a187b29f4b053c0c74fa388ee165424b40f58baa0fc43e740f181e2002407a4f1587d23c527d0c5af081e12d239fc68b09e21c02397c73f0e5e185a24fc3cd0d521e9a24cc4990ace127a7cfc7970b621cd43db4f9d9552083458847b58b6a1ed20cbc7970f661ed438486350c2d06460c8800b032d0296110803f0c7a0d14141824c8147029400380a29f37012c20e4f998a260084009855d0ab6199421c4f978d3e1202250c0ad094203ba21ec07108793e563cc87570f9a160c3894f93924e234240ac913102910f61fe85570cca10f27c8c3ef0fa13e3e318841a9f1b1884117452d87d61f2a294c5290a5a163a7c5c6450ced3e2618983c09f0f16bc25c4f858e7a1e1a7c1c30b06ed3e0602581929eff053c0dd47d18f321f427bec8ef10e724144394f7b87f608840268022895f18dc257841a9eeb3dd433a4f79853e0b1a7bbcc9f0b1d3dd67b888ea9ee718fc026841e9117233c4454f71922e20aa7b7c65b1ed920ce0a883c08fef1fdc419443787fa10da7b6c3fd08713dae330866905e53d9e1fe8f669e1f08d401148a59e1e22927b4c79904ee198c33387d09ecf19a421c4f658cce09d27b1c22304ed3d862d68f009ebf0f5c77f4f5d88fa02ca7adc18702ea008a7acc1710302008a7abc29f05ed3bfe2d98efe9eab16bc29b4f5387fa10f27a8c3fd0cd210f27a7c2230cd209da47fc7e30fb6306244fc929113d219648788fe900320044324937921e24da7a6c7970f693d2e48b88869e9319a413a48b7925222da3fec7fd1149210e48e88429e8f246c46948bf91b622fa3fcc7f911753d1645f88db10d920c644588cf106103a62db80e89e7f16e479f47cb8f321f2a7a1c6751e83221c48b88ea9e7f0f6c0fe4f3d90c2244c48f4f3b853e0bca79cc92712313cde07281fc9e6b089411383c09e670a7c1664f318f2e0f6436587b69e331e3c78c4819923a2062797c23307a20b1a796c10904113cae0ab820690bf247442f4f2987fe10042c74f278a061532792c30b1e470a7c1e883c09e430f4c78fc17b03f53c760fe81f907a6064a78dc38f03c53c662d287a49e2f060c0f24f15834a081a789c63b08413c4641488df922a20d242ac80110a91fc63f888df0bf53c2e78587c29e1f241c4974f0d85c63c2e4978851920e2142425c92910953c260a780229e0f142c29c491b923a246a493c929124d3c1605a82cc9e070f4416440e981d23c061eb81fc8fff1ffc40f4eff82fa07ea77ec09903c9) (ReplayFast.packedGroup 6 0x9e47a45125809a10827f3cfe700f5448e22c88e6a11b012c84648e7808e239a890c49b223f226446150df84fa437a7d8c64f1f614476142863322370d0c1265119864a44627b7c0711edd117632d845ca23318ac118511788f61a8a88ac30b06f1444e03490cc9007200c12d445d88ba404a888c66904e5443e03280a0a21b41a404e510b888e19ca884c061026e02a48665107805e0abc117510580b60d6c83251038a46440645788c4a1ff18f412650e5806e110c8728230a1fb0c047e0cfc10be143ee2bd855ca1f317f47b650f787a23cca87ac0e1096d43ce0d08158a1e341dc37d50ef80c6075c05050ed8c66092a875d0771ede1bea874c82d21cf216c18250e59ee223ac7fc45e78b06179a871c05905b2192c7dc50e19eea236a86fc65d0c6609d4139824d1e4a092a86ec63f0499436e1db82cca1b30104232809ea1af18fc125446180ce118404f504380ce410a86ac87121a73dc44758670a1a305ec1e985b703f5433e01b86210ce623ac7a58f71081608bc24182ab203112f63108674896f12dc2bf84bca143237c866902f00324282866c65500be237c814825aa1971b1437d50c985de431e3318f62a107053c8414f3785de3cda862c3e906f13e9e4758f4b09c63e9a855c61f215542e639486168d3b0f0415fc2bf0d3a42e2861c66704e543061898fcaa17f0a9c30b50bd8a66108a85dc6a1217302ac15450b78e7a14d285ac535032542ce2458fa6a1630fac1e050af8b561eba856c3b103f942ae7a18fc69223016c48850a98cc23d4a853c3f1214b175410450a391e217c2850c3590375427e0bb81589f8f00c47e346298c52103284ec19b085d426e0208631083d426610183e907da09c284bc30d02b142561888158a12716dc0fc50918a6e162425a467987260dea33bc41f083a18ec29c45f18cf217c433b508f8b9e0812846c5331e2542260338436944b1394512506b8baa082a41ec7f31079419e7fe861f006a23ac7a5840ca0c70164831501b8c96096a7fec61f0ce53f1e2468fa69f7f1e2c38487889f7b187433c4fa38c6e107a7c6c0cb00453da6346828c9e6f198c1394f2d8c3e3fe2494c61b0ce12476334843a922f3ca483348098896202248ac64b1f7d244e3258fbc921f192c33b49078c9641aa1c1c055070523e61e68ffc91ef088c7b448f58f3a163a473c3fb21110dce037837291cb017c7e348e387ea406a46dc2191f19127e3c7849e8e871e5c3a148d989c23e8a467c5b71e6d1ea63c787a8845b08641164231843208c20f8c1e703e1095e10d8256885f0fd4217425b8436096a12cc21b04b1220e1f68f2c8f8b1e443e247c18f221f023dfc7910f7d1e963c787a48f4f1e3c3d347c38f221f0a437c88310dd208644188209023220c408487b91b621ea459c8db11b1229e46d88b29137236c453488191b6226a3fac8810fe9202e440880a8fe7233c3f94827919e209a466c907119900e648380389133241c44c4891920e2242430c91310c1232e48e88ca90f3247443c47ef923a1fba44ac91d112921f6494887c90cf24a44334825921e2092406c9171019001648a80048d2f23e434b48cd91ee1a5a465c8f50d2d17ee47385fa919323942fd48c791c617ea2bcc8cd0af123164638578918723242bc487d918615e243dc8cb0af121e64628578875721f41d5487790f20eaa3fdc87b07551fbe43b83aa80731fec01c40058fde00123f9c7f300091fd63fa8004a117198421a4fcf8b5a3f3a817c05f205d404e1fe90129fe708847f94fcb8f363f2a7cbc3ff1f2d1ed63cb87b49f370fec7cd44af87f612ba7c7c3fb1f1d1c4e3cd87128553089415447c98f321f223e6c7990f991f3e3cc87ce84e7088c139448187fe1202127c221049d0936110824c84930884124424b8442092a138c22304e110761fd841c88470fec21146a38f3a1a8a3d9c7970f651ec63cb87b08f5f1e5c3d7443b87fa10ea18bc227062d14562008514848f088412347b78f2e1eda78cc3cf1e31107e1fd841e88370fec20d4f6580de3d92829c66520a503d63cc80f49e9f01cc7a74f7387f63dca798c5b51e614226254841ea10f0eec1db8376a10b0674011508381fa008a168c7090ed90976325821b1f760972165c2cb07620b42840c7670f0d41fe22d8f6ca0fb192c339507b80ce3d4a83ac579075641d4465507980ce41de3308f6c921b18dc4864f2587ce3c9240fc81f075641d646d887c86e7053c1b950738afa1562838c3ed04110dce1b981ba9f7b086c7c582db1f793efe10d82db1f7d41be0dd8019021541b630e866e9f2317447c84f7d9efa19c245dc57911761532835c0811f773eec33a50698012042a7b2c22306e63d927ffc5b71ffd40d61119034915b247445650178c96405a833c70b0b1e055c28a4f5180e63d42297c1530b1d14ae297852a881b0fcc206506584360972488c21b0c96244213bc06f04460dcc13b4f4984463d227d8c21b1f6122ee45d8913118d3d261b38f48a0c7192c8165061815a163a82fc06d1ea5417630f905b8c8a19ca82cc12300f5415e30e8ff8a06b199c81a4fe790163f9c33950559fce202a825c1d92095414e1fe80710aae10ea828c5af0a7110e61fe8067087123f648b88fc87070d741c18080a09f0acc3128493206d413641a83009f73086c7dc504b807a0282824c7e50b9a)) (q (ReplayFast.packedGroup 6 0xb1412552e7827a00ec04f482b905608ba972c5a5079e1e9a888c07322214b8e81a855ca59344f49648300a5c30b64595504d85b641347d852df8ebe1562418c0370c5a20c488352cf8c6e010423292cea5bb110c79648319062102a943c165250d29963ed87b2941f299450780c5146542ae32484472155032640680c8a5b71ca438952ad80924ab296cd155028544c602b9130a5af012c80252d580ae10ba969c6991f854b463238674a59f129c20f52cd889a42aa610c7bb18414b2e30386cc967b0d7459e41c194662b7c05e8b8e80f3014c0e08078a2af10fc2f8490180ae186c225915691172404445840aa5933dc442c52c780aa3ec2962c2dd02260c02961c2db0c9e0154180883504b54b06375828ea57f025c14752bda1a6236a3a1c5b107aa1d0a95dc25f071e0a4a358c6b10d7a185a95cc5d30ece06e42ae52b78fce0f6c2dc92851e9a1ca495352b58b6602c4054858f076607f2959cf3f00864982209c4f1082611ca958c1b1036e008a957c5c30f22079c2cc8878a55b0d2c93d52ab854a0bda954c59524414a9e35d86af0c2d4a9639887410c2d4a4e14c80fb25254a8e1f485d30372081a950c5bf0b86305a94fcf3f0b720f6c0fd804308463f4c35d87b6a53b0fa40d28202a537174c0d38204a533134c94bc7fd11794a562e981a7040d4a4e17e83e50daa3c2a948c3e9036a080a947c6c109754a3607281fea51716242c2855ca51325b41088942a50f167439087a91f664a0a942c3db0f654a0e2818522a2ff16848bf9236a46b16e491a52618b724982940c5b907b61f9c3d9527f8126052293ec5b907b61f9c7a6527b8c7a093a933c5b924cd49e61f782f98ebe17443e642f585f20edc17a527782fa40ea93ac72117ed493e1e9924e893f16548e8849ea4e7140c43e527184be0dea937c7e524d71b7c935526d82fa14da935c3ef0f9d49a649687c0a4cf05ec930526581be3cfa931c7e90bd91f7e2d585cd0fbe17aa930c3db03f5497e36a82e2a4bb037c0fc525b8fda17a2786c6d51e1a1f1292cc0b503ed23e614c82fd11f1495e390832ea4ab15f42ae525380d609c290dd21b123d49462e685e8a49f05ec0fb524d8c72092a925c76d0f114926171918b09ad24961e591970e4220844929236a48f1c3c28a4fd59faa1f12922c6390491490e3b087cc86370c6c0f8504989ea16a482452418b4e466291fc25f05e548f631e86390f6d48ee36087b4a4730cbc42e886310ea229c2ba8522a46f1aa42d087a8a46b0f6c7a652338b9a1f8c2f452318b42127a917c3db1dfd48b63ba855ea4571c848f952298c7a1e1a913c7e10dbe4022912c09307361a3414a522382b61482910c4770935487e3f491aca43b16b43f185cd09fa17aa90dc8af0a4548661358feca42f1fcc46452158d7e1acc30b521389c2177a908c3c90e421e92907d1870a994836119830d0699482e2128558a413036490447eb87b21faa904c0cd0045481e1858350a40b161425c52038c6e108243dc87b124509961328374a4033d141b151ff88ee1e9c8c18494a3fb0d8c7ea87c0a3bb1fb48ee51fb88ee12528fcc1830a7147de3f291dca3eb17343ef85e8a3e70f2479e87a48fd716ac3f551f18c76107a8f7c89f09ad47a61eb91e8a3db143c0ac47eb8fd6474a8f5c7eb23b947a62d6917ca3cf1eac16451e584660d3a8f1c50b0ab5478606e8f3ea3bf03740fb51dd89fa17b28edc47709ad47660c18350a3af01ac01151d5810e0a528e9c6c31e99474649188b30bbd473e36291cd81c20b328e5c5cf1e2946963c88753061246928c9c3ed232547263328434a38f172423b91c0a38b1a9416651c38daa1f0a8dbd1b709a13cf679e832ea3831f0c45284d6a37f0eec16451bd88063dcc24b80b5059546ee05a81f0a373100c0ad8536a36f22943e251b5831207ea8d9c6d523421d4c8c387c4a36322dc44951af910224c28d6c7370f6546ae43d8930a35322bc28f4ed9880a3b628c4c0c52311469e39a87b2a34b24cc3e251a3884e15428d0c5c9084e1d4c2818548a33f1d4c3e0519d83e20ca415d431f863e07c28cdc30910e946662e585e8a31310148cb91890931465e1e2859b018a46560b481f0a32704147f751918b4e17a28c7d18903e1463608282f6a31721544545189913220728c3c8bf126146163328438a307220449151818c7a09228bfc9211132126a8bec0dd03f945ee1b38206a2f314e429a917780963e8a8adc04922b545d60f78e54a2e70124123517184be0bc28b7c633049145b62d681fca2d701c421b51078c5a441a8b4c63322cf00fc1254f0980d23c228b2c13100fd458e0a78f7aa2c3195412d515f82a20c5a8aed12d0781432603590c8a2b7054c0c65159824201fa3fdc2e310a21fea8abc07b06fa23c47fc515580da41da8a9c045029118a628e8628a2a300b4404514f89ae1ff44614f3780d63cda8a6c87510820ae28a5c4530be1449631f9124a2930df403d511d809244728a3c5d304111c363868316a28b012431e834b0499450e45c8548a283011c20e513f804e44d289ec621220d44ee31f804d084544e60568f96a26f428c03f5135a14601ea899c85b060144c6324844b00563f9e3108fe6a25f0aa41e0512d8d420aa203ec02d00f9428e1be90a2a25718843228f75220d44a6310905aa24f053c1a181929e93) (q (ReplayFast.packedGroup 6 0x4d2aa2ec5d30372082aa2dc68d0e0109ce1398378a8b31b6c3e554578b16160429b54558d861eda9e1c0d12786008aa29c5d51e5151464568522a89f144c2ad544d8cfa1bea8e0c5c92381512e43288eca89306a490c433d87760cf41644db58f2e4c6c07a85d50cbe065a087c10f1b69511e1e8823f283551162e981b70415510e2c280d10165510633d8788a87f14443ac872d273150f61858374a877081c0348208a8730f440c280e303ed50de48c9435924e467aa19cfe1040519fe33f8616a86300ec04e42738cce01ac139542f8a2a163aa16c33b078150ae4338816a8530f4411f81850699509e03181baa84b002c0dd542384da0bcaa10c0652185507e0328274a83b0a5414680651fb5431e03290c684cb06d41324f2387da3c8a9a0c6bf2681506e07182c685cb1b5417254198ece06e41bc54178b42123c3d342e581f60b92a0ac3e7053e0f44119838904be0b2479d86e50519504e0db8204920b241439348f78baa0fc447b54118e6e4a02a07c3d5281b1f9c91d540b834e077aa04c73d03060d4aa03c65f0ed9500e3f39402a80b1a2c23854038d864bdaa00c73b04760d4a9ffc6c505954c0e07a86d72605065e7948196a7fb08e41a653fb84720d4a9fcc6c70f6d4fde0bf834ca7eb1b3c3a49366a38717248e153f3808e14da9dfc3f10baa4efa9f8c06100d207729f7c6910f154fb62028e04a7d713b42028498a7d315f42c484baa7cf1a3437c53e583060c349e74227844e4e4a9f1c29f07de1b7c98293870cce3cea9f0c6df01e93c7e1e883ed249e3c7c06880e30af6160444193c9004548162bd9204a7bf1b147e653dd8f3a0a8c1e053db87a2090439d834ea7b31a2c3c35085834642129ebc061013d42961f880f721494f5639d8352a7a71f8480453d18d4a1ea29e7c19d23d94f36273842709a54f2e346823305194f261868f22a73f04249cf53c7a4624f168c19364a51b061494653c3851a019414a53c180d6042a9dfd3b9249d4ef611f8fcca7771c543d253b9841202a49ba53b780de09ca9dac5d51e294ece2dd858ea76302bc9ba53af82e6061401153ad8fc24eae3b0931aa6871a3c9a153a9881e12da9d3d0d70a754d962d086a926c9419e28e9066a74b1a6416453a387a20eec19d82c6a0f711f49ba48f791ee01ac852506fa6361d848374411882241ea85fc3bb076242fa9d0c3bb07620d3a9cfc10700454e760b78022a737081c79581baa7330c3c3895397869e0d44024824aa72b16842d28b209f231d7c7c85393861a008a9c8d35718194d562d7840f26aa14d29c7c2fd05320f342d086a9017e4d2c423888124411dae0c193508ed31dac3b4538d84c2042417a51b58b6e0f4c8da88cf03f6220c7ff938b82e6008a9c3c2f3270e0bda9c4c04708e54e160fd938503f942fe79a90bf07814e1e0358274a70b010c077538383fa07ec0218fdea70308cc147537f861e0f029bec86510594dee1e08f350546185a9bcc06f11ed4dde9ba80af01520b329bac20704124dce034810aa6e3011c211506f8baa0fc498d820704121d7c034906ea6df00640dd507b88e641ec234536d80ca09c29b5c40f09654da611f82caa6cf17541f887d08ed31da430b53338b664cca9b2c0bf2443138c910534b8d524d2a9b1c2a3222d4d8636780f4a6bf1b7c37c535d87d20f029adc26705194d6615186a2a6af0f4c8da53558b1212ca9a9c1830a754d46207853aa69f185c9a6826d06ed4d363ad87650c2d4d2e05f82b8a693220442350c5861643129a3d33d0df14d161e981faa6870264980534187a2090499fc29f05914cf636c86dd0c2d4c4e3259024a1cb18b4872510b8c92442a7ffc0091ffd4bfe2df8f26a5a3187496851338c5644ca943c3c9250d4aa627092a8a52717249494079805201e2947c5b5251d40b602c902c919b1e5446646978f2a1a5a465c7951195467e1f1919ea5ef0f54989523780ce4bda8b0c05f22c148462ce92108c5300d431451f5879a48da8bec3d722f946d62d991b491c716ac8fa405d80ba238a97cc63925fd0cfe19f92f8a17b18ec85e50d7809a435a942c5b9250945a61439168a137119c84d491d80e624727f9c04d1fe54cee1f786e104c63cea99cc5cf0bd14cde7b9890d058d4cd60fe92b301dd4cce0fd81fd01523d6a998c18703fd4cbe12f8feca33f171c8cf532d8eb61d9435845e58b5213d42f2532b81ba493a994c2630dba3cea993c0df24ed4c9636f93238fc203d2990cc810b1d4c7e1db83ad05914c761f88208a2e30f9c8b8531b8baa0fc43e6531988ee166c2bc53178af6160c8fcc73d23f14c560d283e906e94c4e39b87b0a6230eec1d782330591475e17982f70152475a8dfc3d1237e0d3a8f2c3d1072e08cc8df91e4a61f0edc1d686c505994c3658480bd17e94c2e0358fdaa61316dc0fe53078d961ed2982c3ef0dbe1f2a1b8c75d06e14c0e1f885d501ea1f3436d8370a60308cc14a506b87e241aa97fc045058a093a97ec63525a54a662e285032532152a97dc02b0c42202297cc1510e19406e02a901aa5ef117c97350bd809642f297ac063029e074c0dd5133865208c27ddcfbb04b5282608d913293ff00dc316822e93fb27f44ff8161141127f60b4816513f94bce02a8914a5e3120c977c61f08154bb622c84a6a5d73d1c3d344a7894e3dca974c0450c72) (ReplayFast.packedGroup 6 0x4cc6cd55af8b6a12caad6c39903c9567e1e9822706a20d3c11093aea96f0884acf509fa96e03ca06dc0db00450c36186909ea2cf18e48b350f3861a43ca965c5fd259555fe1a1957e8e8b1d141a755ab8b2e165453655a994ae084458455a7943e56961088acaab474d9c1f89053040d4dee1e8937aab43025c0a3539d80864e72acfc2230515567676f8eef08963752acdc00d01e5566631b841aa6e318dc9b85597807a4e74050559580ce00fc04f5593807e4f5a858c799061642c2ac8ca4d04222bf2ac7c5d71f3a2834ac6c20f1401562e1dd83b106a95626186816f02b1561e0d3855aab0b01a4035943cab0702f456e558185fa2eaaabfcf73068a14eaabec5970b2a301aabbc3d327273cd49c983c09d672cd4abb8b2e9d2f0b7416c8e9685c30b84759530981be4c22abdce0b056a39c2abcc02702462402abbc2fd143d30a62cb85950b2630a2abac57d02b155ce2df8548a6df00449b7517f8d520f348bf55718532211aab7c21312c955b62d9917ca977004c00381948e571caca5d556b8126051aa6ec5b129b955a686b9245200e12daab3c5b10e5e1ecaa92c7152a495596184952aa2e7401c8b981f6aac718e41275561909a0f027eec2eb1fb9457600c831122b950061cb9400a83708d4a0d4db587e21e641ed8f351b69557e071817903ed36ee1f893ab05f206ea426c36f1099367e0978d9f024e36ea9fec00927f955760eb8206aab700fc04d5559862e0f02aabc6c9109f1ccc3d8484d82aa15a2388c3950472023c14545698e220c5a171c309078e079c14c83e105c61fec426884f0ad22064421886b03e20adc1918362aa53172407d9528a32b0f1c8ca55558736078aa9cd26102da54e494e51958b3e4652aa9c27126da01bc0ed55518c6a1d1aa9dc5b702f254ea896c19f2259553e39e91d8aa9b06acaa5c06103c5552636a8fd6aa8f00ec0ed55458e2a1eba998c5b307ae038c9984fed87c63fb2a80c15f2a01550e2e9901caa83460492287b0aa7f02d479f553d80920b1aa9dc0e503f14cbe188932eaa734acc9cf5537834a077aa9acf3f25664cd47ef92aa9e7b3cf4a9355338eb214442ac55318eb21d8c90a4faf8cca3eba83dc58520f554be0b29282aa5b0a6417e9478aa570a641e287eeaa531b54a7a552787921ea2810c60920414cbe1c8932eaa4b056c197552390be0cbaa90c381065d547e93092b303254c1e1ec9306aa3b0f641e0551b84be0e3c98a5519846e0b2aa8bc237051919fe344867eaa2b0e6ca89c68d0525544600c80130215013e20c804eaa1f0e041b1457185c6492442685710fdd54361f0919aaa171b0ca5c87b0aa130c4c1bb550784be0f9c79d4fd787c63fb43a9819b1fad3f561f18fd506c90b463c482d10f1554163cd8315078147ce390859d02ca47ca7f6c5c71fd9540e34786f8aa03059459254ff800e108aa7ec235011e0a52a25d44b0d5953ee1108223051953e611b8746a9ef1d9c3c451a78b62469aa7ac47709c6135aa79c23501ce0b2aa78c03b01d953be0cd94d4a9db0c441bc54eb8d821eba41ec3f510791b1e2da86c6a9af0a34a6b8292a9d31cd43c246c78d8e539e39987aea17316d43da87b30d6a1b1c85c54e58cb6185aa71c3af06f1538639a878aa9bf140c29054dd8e6a1ebaa6dc3ad041151761f4945c907b017c41e91608d231a4414954d9a2e20eec997512d86224cba175c2eb2259535e01f927aa9ab0f8c3a98fd7233d09ce94e81a504e64c52a69c3110781534614f8f33299f0b2402294cd8c660932a65c313207f1cac7e541ad8ece06b481f91110abd4ea627893a8a99348642c48fa0a4af05a492b54c78e721e2a915c5a502d248aaa62c50b2021530e0ce8316a98319643b650dd809a4372a5fc061021552f60058013013552ee39c8616a9730b34164804521fd46b61ea91ac9f4b01247d254b7808a010c1a654af8fba4f82087ce03021e38caa12d4af284a03baa5ac68f052952ce003818ea92f3e94a4b54b186a201241a754af8022001c07754ad803a003c07553f784724fda7aac41903163d52a55d497007e0d32a54c5830415529e15280d31eb952963a493d8a947435c25b54a18a1648662078f54836b06d490c549fa78e3012a4ed3c523e9526e03782f4a933089411182f2a92f0d34a3e824a9ff73fec15d549584c60bd27f6c7530f89221e3ce888685d30ba47f654938a1616bc2078534a92306d40d78022a91f521ca46c06f05e1522e1288364a6ff1e6c9bf5489808601141a9548785ee0bc4331827494cb0f5439b8a64a90b17549dc548387e24ee29fec007021544b6057912c9b6b16e491a8db50d3203d2946c5b707a64a329c5c3d3030a4ff2467d35707a616dc86888cf1ffe4e2c9a2541987d25062a40c5c728ff1d4c8cf85030336483aa3ac73d0b6651d2921c3eb248551f61a6863d06a151ee3258670a8f30f9407d86d50b92138c23b9248a8ef0f3415c8ffb0f5109961f48264a6bb0c2c9ae5471a8e22eb2a3ac1891e0d51ce1a78639272d3c362e48f0ca29b0a3414a80651ec5211e15c914d108e15dc440849aa8df16d4a37547185fa2e22a37c6c10f6d4fee0bf93faa8db06e4a1e546b84aa094c90b54698ba6082aa33c5c5113e22dc26b85730a995196345878aa8c70a6492fc3e501f6497aa30c5af0965517e1e691f51ff6)))) (q (q (ReplayFast.packedGroup 6 0x47c16e8cfc8be70a0c1fe82870f3a1e6c11086612452185a16ecd2906ba35fa16bc0630276117c04e929522d5047e1de83b904f60a0c1bb962f1a2a237c3ce83bf0f320b5c178811f05ba418c16d8431193d0b763ce8799191e0b742188d02823f09645cf8c8f08be025c67c811f14750b5e13d962f11be0b5c12c8cfc85af09ec68a879d0f320b4c16b8d0705b63654218c6610dc50b5e13d8cfd04f60a0cb178d1505b60b4c1de83b906ee018c32982d70132025c1fe879d0f361e64110810b26de150421887550c2e1b8c381863d1b250b5e143827b050658bc68a82d505ae0b6c1de83b906ee03dc21285f111d623f4329878d0f2e1e648aa8be517ce310c3c487870fa61c548b585c923861504495892f0eaa246c3fe85f90be61c1c26d87ef0ace11dc1e686ad0f4558c60e98fe4ac5f0a1c47485f11ae542d60e9814f216958b632f86e2ac4f1e743cd822107f618fc30b560d850e35ca83cc2d30dc53ef61fe879d0f3608847de86170c8619847fe8f8b1a8940966c7905d1a853ef631c863d204a192c7de8d04a04b40948368d909f2f19243258cf69c2f35dc9678d649c0333f468a9063193537fe30f861d1a8d37de4ff882d10b6046c1824de780ca09fc04f42178dd6085c27e84f501e2389210bcf9709fa13d407882171b41379602f8fba842f13f427a80f11c161bac37486ed09f2175c83c8de51bce01846fb960d1bfe380470b861f042d37fe30d80f12c1a175c6ff82178c9619cc47488ed104a237c03080f11c3243348b08009013a06f4b168216ac1b01846fb8dfaa31f186c41f4dfd856208ba6fdce19088638526fbcf730082107c20e90d9013a18ec2d3828d03b237b6b0685389bcf379427c907909fa13d40788e0b0dd2379c6f68dfb0082107c6fb86191c3a38043248dee9bf737f42218f751bf537f66fe8f758236438a6fbc61b20f237dc6fe864b1bdd37de3248df69413282441c4df79bfe37be41f90629bcf13f427a80f109f213746f386211bee192c88686731bde23ac1588f71231d37de3108e011bfa0ac43248f75231d379e27a84f91bce38046f78df7221a3dcc30f8e169bcf186c6f38dfd1bd6443602c910c9bcf186c27e84f92c4e379c02f8fbb14ae58b617e8b80ac4f13f427c9630a21b0b647dd4de589f241e427e84f501e2382c37586e90dda4434b1296272c5a58bc6f296318236295ab17c64901e21374310867311d63dc48c782b11c4d463e5c78adf045a08bc4ff84770b460f1c019918f092d58b6b128e1d1bd637cc15885f1146623b407d962b90b60bfab13c0651c32110c70a8041083e436431d827f0f1537d61588df4ac4b019401f827b013d443603290c905de472c8864f9789fa13d40788e0b09f213d427e86eb01e2589427e84f501e21bac27c96271c32198483b84350022001c7cb8e2508a2172c70a8c81083a107c29596298c76582ab13c4fd09f204b452b56259c4a04b42258a56ac474dbc9ba562181e2368290fc6570cc60a3a7ddc64b1f753ba61ea85ab243d14fe031803d0a7d3b6e7748de1088a3b6a41ac05f05b63ec441a82feac3f037c25b561d80c2027282cc02720b1586e02a807a92171954485488b892600c4445904eac33109c6e85617925620640f856158b1215fc29a56138b5e14d2741ce830f423a12a59c0132965584676b8edb0f423b4a6eecdd91bc21e846ee560f8b4e14d4b06c5830bd1582e2d38f069e8f16942ef8f471e3153be18494eea3b30c2c1c591d8ac130fb42ea90a7040e06749cf55d78d821f743d755d18b32164c50995d72ba2581e3609116ac0b0fbc3e556038cb610d2b00c7e7260d57fe3f387aea22f1f9ca6e46b58d6a445a90dd2110e42486a762cec508a2112c74e53ef87364fba9e5c397279549b62d9926caaaf0f64aab512d871e44b29fdc39527f54f3e0b893cea72b165c9ca51c387ca470aafec5a7267144ce0199132a14301a485051d7a932475a8d2c3e32349420e0349082abf70f8c5ce55bb87fa088cadd4e45ab925674718cdcd089a375a170c2e11c62391416d8e3685c33a5c1708e88abf30f343d253a783061cf49d39408abef0eb41bc55f5a4622b72aeac3cb2ba950261cc9408abe7004400380f2a1e705bc87955f1a46228c2af7c6690c2d4dc6023841e8227044c6d381231bd912c62589370abdb370c2218dc49d8b3a842228ea69d833b042228ec4ab9757246dfcdcd2b96375a6dcc071040936de6df8db7088636e221dc5fd0875044e08981171b4157ae2c4857f0a7157a617e8b8cabcf0ed41d6834eabcb02fc8bf55e380aa405aaf0c019001603baaefc153031d5776ab78946a77b0f4416493bd0599576e2dc87b6a91352247e655b980d656e2aecc0af0781575e2cb8599142d57561e78b8aaba7114c895430d8a1e0c32ae8c5990b2a2842ae7c4511d9d57369d781faab93572476884451dc1572e2218dd0ab93112c2288ecaab8f16542c98c00ab8b18e436655c3a24a12daae0d4891fbd43ce28990f2ab7f2b7417e8ae6ab7b48c457755bb8cd21ac2adcd25321864452adbcf7308363e6c31d8352aaf3353c6408c5f1aee55e46b955b58b723cfc0549334ab67170c24f412f825e1072ad8c5970b26303a6cfc2111499366e8cf8bda963b16642ca859316390cf61e8833c825f0f4c0c2804703ed04a66cf812f0252) (ReplayFast.packedGroup 6 0x310c0e68d0b1a4634c4653823904664b7401688eb11e23d2c1be92ef00f6120c0868123022e31e47ef8c90839b310c22586490f1a34fc0168c3f188a17e40e68cbe987f187c0168ca706962024016844b0c921e340e68c3f197f4b7447588e91e96223465f92ef25aa166c281852308ee17148804ca78c7a1e6c3cb87470a2e4b747a08cbe9887112c324828504f2310c686906d11e20df482381cf1a45310e14282790896015c016905711e20df403e807b039e04b4685490f8092449a142c28519f91c1e2218628850b0a14327c05b18bd0a16621828511be23a4327844b1a55193e14288df11d220dc7a58c430e0e329c48784031aca193c2298f8a998719c48a58be6994f329c487c90f0f361e5c1a2863d0e8e145c69f8cbf8c3e11448194ca7a8f6186c2f8843f094e35da487c64b1bfe19c2142c05518860a14228844b121d325e68890631f6235ac6a59155192d2f9e30d861d1b2235b49768d58921f34547d8864e850b310c383828517ce330c4874be7805a19aa142c70718860a146538cbf11e20df45f38cc380aa1c1c6218285194e23c41be905911d222347d890630c9641941ac901b05a635146498c7b0152330c80a8cc900d2331c69b890b219a1504086903100f600a46554cc78f3a1e642184cc39a8a1e743cc962d1a912f9e0168be6997f37fc83e4ca78c960154686802d0c3e19ac68e86750c3e23ac4788f4b06fa40cc314807d0a2e329c0de80490686064c0a781c3198d19ae30f879b0f2e0d1431e87470a2e10347a0907c850b345402a8c430c961c1c1428fb11b1a330c6b581310cd60d141a18d93197e18740148cd38ce64154b0d466b80aa3ec48318c9f0c7e0fec32590650f3a16342c38581044219ac6ca8faf1aae428c82c807f190e4be46c7931311d22234485819b19a601a466a466b80aa3ec48318c9f2c4e1d2480a866b19a601b466a8c872146416266ac05525f202a46c78f7b2626053c4788cbf06fa00a403d4cc3988617c462187070c96015483290631b1a589c32f8f7720360b4c8518cc3202a0d64474888d121615046218707199a380402d8587077201a48188cd5021a4ee40944cd580f600a465b4cc380aa41641ac8ca11ade322c098807b00fe00a40de8cc306864be477c931311d222344858541033633540348f7e9eef589c32f866120c632546ad8d4b202a04c466590a300d2015482c807b18fa00a40549163195d363602a8fb11886418cb13901b05a634ac478837d20b235e4330865f1b1a32546ad8c7d202a04e4054937319953636b138c4300aa3ec469588e91af2197c3308707050a016c37490631afe55e464d9015027202a48898ccc9a5717c46214ccf8f3a0efc1dc879905e2327437184c5194b19846a94c6f8f3a0efc1dc87990cc2455417886e298871c1c1428d7297cf04b4b0d4be58556589c31f80551a2e19846c48be51906448c6b3813120992f96b1386611b120aac02a8d17024641325cfc79d0f360ff4a724857839a32da3aac027005231ba383c05b2a25194e67c8cf519ee4bb4680464f9a9e34fc6bc86612c4d01f6228807c8bf3187c8a845f39ae6112c62f432198be353c2228d3e84b334fc2268d6481031874338405b85ba0c8402d843f0102414c1fe960d050609ec143879d0f3608843c3863d0c2e190c3308cfd1a2a34a46bf8d791a7e0d7416d861f107e0962190c3bf0102589c330805b087e00fc31f841f0ac20a0c8298287076617cc96788e7059a0c822f9d0cb06433e14127408184f60a0c02d960d06420202217c42f088e113469b442f9a96110c69c411f8b0e0ee408f40819f2e0d6c6a7844719fa34a46bf8e1700be463c040432186b6589c1908d1486b7353c2218d3e864317f432f8d4f077e0ee4179843f0766110c2238cfd1aca35e469f82db259e239c70b82cd19020acc5b542d791ce0b3212bc30110ae216c46f88ed22c219c430e8d04823f04ec104405b850e047c02d82571aa5016e08f82872c5e237c1418d2b04f633fc68b805b199e22343cc805f0caa4584817890b1f6240b416983590eaa15048118d8884af047c143962f11be0a0c695827b19fe345c02d8ccf0f361e6416b8c9d05b2016481682570102190c1ac842f1b190b5e143827b0506047c68b83fd2c5e237c6958cff00b6333c01f879d0b1a161c1dc858104420c846c482d70c9e0b6c12c835b06ba3ebc6c6435b8c721bea190c43d0be5016e3ce879900b644141ad8fb10c86095c83c8d88823f047c16ec5870772081a08fc27b0be223ac7a5811f0c86192c16e8f96823f0a0cb178d150be223bc43988df0f361e6408f85f920c6096c83282d306b21d541908665085f155c3b64321911a237c7d8906506b22e7c12d82d505a6418c2c6879b0b0e16043cc858b085e4bd43b6865f1aae310c7bb8cbf121617140e58707070e026419091a517fd10be3ce87990a8210bc3294b9f8f361e64697865f0eda15042ab842f1a491d561ac82831a5258bc46f8fb1111a0ecc2c383b90b0202046508d950be6356c485854125ea330c0fd81cb0e0e02640498b09277207bc6454707911a242c2a090a1012e2a8216ec27b07fa00fc3ce879b0b02162c11096270c2e33d431e823b1a0a18a485a8ca4823f047c21e82dd0bf1194eb168d568bf309ec67e411f84f6047c67e82dd80be353a08fc27b0506)) (q (ReplayFast.packedGroup 6 0x35dc9749320870709740ad945700fa1094053805b070619b42348b5b0a3a35f21c1c25d02b6515c03e8cc9014e016c3838c890a3a2d6c4c18d7700b61e743cd822125d218e41c18c828e0f056c02d83b30b0202d424681ff16c62b3c28e816902c2362c5a18a8507321c1a12ec05b0b02162c65b91450a6a0972644c05b1b224ba46444cd5826e0822653c9810705097612e8b5d80fa3592314c68b08d110265aa8b4d0d520c1212ec05b196e18a4245848d04ba35dc97484089013130c6c744098dca101e2618c8684bb1234245805b014e09745a48b5b080e10245ae88091906311c02b92dd11e23e9c8a4480980b64ba46968d871012318a5aec05b0b0e0ee429f8206969301f42128468920f018408f425d80b6451403e8425014e1e5c62283430c7209746c848bb8a06440494147079a62016c4c0879d0f360ee41de82210c66185c32e865906ee34146cb835d169118a602d807d199226040538b59084a1e743cd822108d218cc1c1425d88d225ea03ec0a700b6241c31488bb16ba34fc6948d7f18821874324878d20da23ac47488f11e96237c446837d0e0e01f465b8c5f04ba33f47b282dc84bb017c488825d121633341ac854125e92d763408d729683227ca9448bb920e2d0203ec649005a40cc03e92d50816140c2e284770b3622ea5a3c8df0f3a1e6c3cc897f16c2185c333865f19ea351436a91609683029c02d87970f3235fc6be876f1b0a33545ab4629920e1a042128d731afe19243b98d7d1a7e35cc053862920ce32dc053805b0b021e5c2c59145068614d46be897b96be2d6c3908b408c5334fc6b9861f014e016c2c0858b09f611bc05285351afa25ec3148cb692f700fc1a181d9297a064a483c681084a241c4bd8d73194e11ba314cf430c5125ee3288681014e35cc69f861f12f6333480f805c92f734fc3408d73120e029c02d8587084a1d242c585590ca21e647fe8b6116ba23a43a988df205e2d1c1b38cfc920f19443a48681084a0fd4053805b0b0e162c69f8d730ab234a430f89070cde33f447588e91e96223402e8ccd00de34ac6b9866f11d61d243cc897b16c22d743a5878911c21bcc3768d770d2635e2695c0a700b60efc1d985870772160427884fb08de556c01f81d303f632dc3148d7d0c7a43fc12587890de64ef41044d1d9a3a2d5a691c4c910f934765a987d516a933565a58b5509f21f545a9490780be241a653c03f1a7e187c32880a70b02162c05285351afa19bc47588e91e962234383805d196e33341a19630988b012488d4809805a073c40446818d16016c31980a70f3a1e6c110897f17c917e61df83b318890e0e3408616814f329c2fc96270cb2197402d90dd063210fc89280a7197e44746bf8c5f1a5233f40e783828bf3029c2fc83209993016c2c68581096a4ba42594cbf8b02162c39e8538994f329c05385f90be6354a653c5f9014e317c64fc44b1a9d326e7ce958f14bd32467db8c5b0896352a622c13d05992f9633d8616907b130c64f411f80c6082a053c0a700c601841dc85870415029e01f85f900b6029c21f809f07f6047c32940a7887e016c01f809f077e16340538c4525ce04ec05940a780b600fc21f80a1013e17e43ce83bf0b1a1e6c1d98587077216041de858b0442008c0a58c4525ce04ec5f2959702b2075c0cf94ab28fa521c16686172aa64b3c1ad8d4f1ae634549908d3f193633f432b8e970062029c10d883c988b10fc02d803f014217e42c0858b0ca643748fc91248ca734fc6a784411ac917e621f865318be016c01f8067014256541fe83bf0b1a08842fc9237027602cc0118be521e642225f2c05b077e0ecc123824d0c720b322fcc43f0bf2194c62f8c4504b210fc3298c5f00b656541df83b317c9311602d9595047a0efc1d98d4117cb435c8e78f728ca717e411e86531a822cce11e82210c7e045c67f805b17ca435a329c5f9087e114c599842500b6088469f90d70c7e589c7b982ab022e190c33084830ca635e4b1386430ce201547b9848300b6435c15588eb11d223f446f9037084a325c9768d768ca7194c6818be78d26512c4944b338bf2109421f8d3f00b64374892873d17cd17e613e84510bf210fc2268b3318bd071e6328c51077e0ee417981c718a52cce110879b0f3a0ff430b8661022e016c01f959504960aac0868d651af204ec64d8d1519fa193e02c904c8bf309f4228843f21f2019c62f428587fa016c1df858d0766088491b80a101660b3401190f3048d09f66b9823d844218cc5cf41c785b62cca02dc285038e10fc7b3805b1a9d071e02d828504f209f432781c71a4a354c11e85f890af439c476423d838e016c687812d0c9d071e3278857047901f602981c700f9215e0968d14847b0a1413e82790c9e088408b863d188a08f411d885705b917e62fc85f090af16042c585351ae634a489b81bd1fca215a622c05b050a088431f81171a9d310e334807308e63db261fc02d216517e6478837d187d045e3ce879b07fa57ba02dc05b022e317a134cc170daa2eaa0e6c4c318ca198c3ce8799098a1b8c1778c48822f045c142827d1ae5045e22585f1039a0a1408b96270cce09a41338d1508961924474888d25aa1504478837d0bf130fe0e7807e8bf317e4096807f037a06ec0a788568bf3333402e8d7e839b0a1413c8d28822f112c02b828504f2) (q (ReplayFast.packedGroup 6 0x20f2337cc590c67130c63245f980b63e1486e40c78d4a031a142cc8318ea322caf18c78818f13740129627018e0094b13867b00b6009486b83bf07660b3403a84dd2c4e161c1dc84710df63dcc36e82848817311429c428581c24ee2120cd530367130c6c440c7847a00d633086fa804b009426e803500ea06cc11e8c43048206cc11e8035004a029c063861b0816343467a8055050a24541698cc71a89102e0128241014e00d40d9823d018e30fc7a588eb1f79031e6a08d1719fe00b4312848b0262031c20544098c9604c466942419aee09040d9823d07fa00d401284dd1992029c02d879b04424ba431c8409242a045c33085f9091a320c6438c7718ea187c97945f9844206cc31c8117047a00d40538d410d02343467a8055122509f616d874e848300d403a81b3047a009426e8473004a137466480a700b62d6203ecf671a0100d601284dd199200d4053805b077e0ecc110827d0c6608f469b8c59007e45a4a66866f1aaa0b3424582411aae01f42fc42418f3a1e6c32b82410c2d19be01a823d1a6e18cc01284dd1992029c02d879d0f361e6411092e90dca31f43778d57091a357c12086170cb219f46108d5a84fb09f40d945f9898e325213ec27d0bf219bc3408d7707fa009402d879d0f36088497486390c2e190c33092cd190d1a061fe879d0f3608846a18d450c72198430b466f804a137466480a700b608843378d4325d218e42048c7b022e34341558cf502560b6c87e466f8c8a0094053861f0cde23ac7a58fc700b616342c385810b161c1a2fcc27d07fa009426e8cc900b61e741df879b077208846c38d4125d218e464181170c2e345c2468cff0cc2362417982db167109f613e8d731a7e17e40338221022e18f402d90410cd23d4c840805b0b0e162c7a492e28bf3009435284dd014e1bec67e864b0cc2186c3ce87990ce623ac7a590b3000241e47dd427d804a137466480a700b6315c245847316b10096012803504fa1a046a9427d84fa009601a80251a9d0a1602a8fba804b00946b2805b0f2e1e646bc866b0dda13e468e8d84804b009468a411f807e016c2c383b927ae047c04f40259aca0094352805b0366200c01f806708be565409d85f9050a10ec1254803900634fa442c2db2035200e6b28025014e186c4458c811006317a402c2d305b6444462848038f321e5c02d80a71aca009482e88ed10b623ac7a5802d25de1b3c0d988f106fa200c0968804901b1b3c36a8f6705e62cda402ca2714521aa436a830090070efc1dc810d0272586c03d82f700a2444464741b3806a353a012c035036634dc6aa805b25d231f43788d531a1e1ba46ab802518b2459c15580a70f2e1e6482e88ed10b64b1464a813b0de6564c6af84f91a39009602d92e918fa1bc46a98d0f014e048c012905d0dd2355a063c8052c35009630f805b25d231f401880a711d623c47a5880d06fa0094206915900f60aac28b81bd0006014c0638ccb03da05847d28cae836708f40d98d728e9f048c02a88032c3506ce1fe879d0f3608840d986610c2e18e46bb466b9ece31ba0d9c74f0366221468c866b1e820092442c0a700b622146c792e922ce10246438c6509e213dc0918a20910b029c82e88eb1e9635dc012c0a700b64934204802525e11d3e053805b077e0ee41108d431a8a343431c811719ea0bcc16d8913166e015422f8c568367029c11081b3204a18e408b8fbc8cd7187c053905b1a3506ce11e83fd014e016c3ce858d0b0e160411081b31a324ba431c8c77022e3ebc0188cf10de61e043358788836735e41fe879b044206cc33292151aed06ce476885b11d2237c15581b30e9e341c16d82fe83670ff402d83bf0f360ecc2c383b90b1608848888669208201cc08b921504863d4c16691d7036615723a7c05b077e0ecc1dc82f30e9e1bcc1668d01246e0b6c80d8c628e9f029c02d8cfd0f320b6c80d8b3b166e1eec22f8c6a88131e743cb95c484831a2c4ee407d80c200fc02d8581026e3f34790955a806b01f466480a700b600d469c8241195645143408d410c9237fc3a78c7b25d2350c33988ed10b634340998d0d0f2e10223a7c0351a1a1a0402d8035048232ac8a2804900fa34e4053812b0e9e0aac159924d1a851d3e6a38d410c92215c836424180fa00d469c8cc9014e016c3ce8797044209046a192e90c721b3463d82ab1a1a260c6a0812b07073f04182424182b601f401a8cc9014e016c3ce879b0f2e1e6411086a50d023504324861b0ce623a41c1897f16be2d643548b310df609045a38fc31a92097467a4241814e016c2c087970b1618f4120853d12f6351a1c1c6811691097644688df07ea086c817890b0e9e1d4c3f88b670d4e2d9201ac07d1992029c02d879d0f3608841c180350c662d742458ca716b100d61c1825d006a056c03e8cc9014e016c2c0858b110a18f429e88890c9226048338d6c930342cc7a08f2c9113359c6c5848b0a3a2d8a442c3830c4a097401a807d014e2214324867311d63d2c8598d64910b0e0c31286a504ba00d403e8cc9084a029c02d879d077e1e6c1d98d6709162d644c0840b08da2214444803f10ca092c15590371b123f0c1668ccf221233fa1c1c07d070635924c1c79d0f362a121c1c0a700b608841c1863d13061e743cd8d73150b19ec345897f0c2d260e02d858d0b0e16042c590ab0e0f) (ReplayFast.packedGroup 6 0x109c134402187f60ff4190835d070613f41fe80211d4a04b44a3402187f60ff4ae482d50042003c00e844507fe169c2d485ab0b5a13f40768e150242256449d894b22ea03140ca893d0de258441a582ca87ff0ffc20085cf0b1d0e0e1fe8dd107f63734190835d05aa101c1c1800f003a13d46de81271b42031c076440789fa0d721c1c2d50706109c4a94383a482172c4a78f29080a16a44a5435d87fa0fec1ae8dcd1ba211046ea435d87fa0fec1ae8449089e3b2a1aec3fd07f63b3c2228ede868b1a2c04a846e85af1dbc2ac42d587fe10042f085e30b1d087e9be9036843b087410f87ee850b1f846dd427d87da081a12ec3fd07f613ec314425787fa100496f423d903622bc29041c790424c620d9c58928c1049601d9388823f1bc4165411980ca412a028c0510232114c03d411791be223484e9064822b015c015882a818f16b499c40a5814a04b408d8da6814b38dc08a8dbc80f33b146db405b891a20c2026c13703ae019484c4035806e1032012c0351aca013402d802521ba01e439e80a4814f437439e912480f3016c01280790c7e31142c0858b0a72029a03cc02500f2029e89280a589e244ea03cc025009a118c6b98025009a1194b1380790cce197c22c80a7014a17c447488df018e33dc6ab92c71a1d031e68a88e900ae237c6bc8fb119f9029662c8c5318ca314402f891280f3009402684630bf1013602d8025076618fc86b83bf094e0b5a01ac04d00f219b401a805b004a4374052873d0f16589c32f84dd21ae432c3f68b5309c22d32052c04d006a01e433685f90049013601a804d004a18fc02d85810b1602942054035804a44ec01a805b21ae1b146bb4079809a009403c84671ae501e6026802500b6437486b8f73224a031c1df83b3022e060c03c411787660ef439e8350818f00948928f73009a016c31f858b014a31148284079a39e028a026c035004a18fc02d804d018e3114092807916660094b138643014e016c6aa8d53195e4ba432b865d005231f46878d5704fa33da03cc12500b6009431f80c7188a43741a2804d006a589c32190d705560fec053879d0f36045c6aa8d59195e4ba430e802918fa047c68784090ce233dc47688f11f86216c1be8d5706024b1403c82d3192a332c1b39252822f0884012863f022e33f4012962700b6437409282210c7e045c08f858707f616043ce858d1f5e031c1a2804d006a190c053805504ae01ec1be88f11985049602d8025009a00d486b82ab2c4e029c6318c5925d208f43308c4718a63184632812b100a43f2063c04d004a589c31f83fb00b61e742c68587077216041de8221018e316462a81171f5e1984628837718d20d740e340c7809a016c01290d70556589c31f83fb014e1e743cd811f018e19743348fc31aa6343c6ab88571f15031e08f804d00b6009486b82ab2c4e031c5998d531a1e33dc32b8055209a355a063c11f009a00d401296270c86029c02d812525d2031c63e8d0f1a4a33dc013874f00aa405c16d8d5b0cbe355a063c66d023e0094b13864300b6435c155863f07f6029c3ce858d0b0e16041108faf0cc20a1406381b31a1634bc13e8cf2836706cc1c18cf08367015480b8d1f209a3652092c05b004a435c15596271aaa3464680866100aa41346c7404d824a047c02b80252c4e01343ce83fb0f3618fc7e1865d006a029c02d81b30986363c974913f190d04963ce802507f61e6c31f84c7009b0094b13804d084a00d426e805b21ae049432b8d870d8a11c47b94125806a009402d90d70986363c6c4868b0d8a3dca026c04d0c6600d402d80a700ae428c08f807b004e101c9748808823f00d402d8131024a34649748c76809b19b401a80252c4e016c053865f009a015c08f8d0119e24ba409880c72269047e01280572c4e197c01a82571a2a029c098811f2c35095e33680250c7e029c02d8029018e4ba477c8cbd202e3114696411f814e428a063c0250c7e029c02d80270eaa3114142404d804a589c32f86cf07ea00d4321805b21ba0c6486b82ab0c7e029c3c68c63187a314c6288c6925d2086c02f8c47202e04ac62a8345188a319c625870325a2187412b88eb11d20b5448488e1111a1c94393890b0b3a146c2a284bf119a230a01ac4dd004a589c35280c70dca013401a8c5900b6009486b86a5077e0ecc16680a707f618fcb1380c70dca0134630861b023e02a432187970f3210943408c510cde379432f867305a631a447488e504ba313407093728d03031c02680250c7e0fec3ce879b098f3f0c319411f98a631843ce879b1892443462886691f861a0462c404d8dca016c01290d70d4a0efc1d982cd2c4e029c263811f0cc601343838c951aa6343c67b861b22191c1e08f805b004a435c35283bf07660b3402696270cc61b9432180a7098a327430d867311d2237c700411f80b6009486b86a5077e0ecc166811f0d02013602d802521ba01341fd83bd0b160884383411f80b6009486b86a5077e0ecc16684c7023e355a263c05b004a435c22d959501c23dca08fc6a500b6009486b83bf07660b34012811f08b6016c86e804d07f60ef42c58221098e3254383c061026e02a404d8f7b210a4e740ac411f80b6009486b8f7301c2047a372c05b004a435c35283bf07660b34063962721ba08f432b866f08ce426c89280e10146060c65f4681898a))))) (q (q (q (ReplayFast.packedGroup 6 0x244e49391c2921704141f68f5692071a9493e48fd87da463212ec5d30fed003e007825d136923be05a88e5879e07c246bc6a52551233606e82c6911313ec444488b8faa48c2444c68b0dfd21ce1f286d501f6470242bc02519c920f60128e7d05623442372c3bf0dc920ee79c923090731fb42f548378b3a140c0b2921a906b0fa4103478d85fe273200ec01d0f1920c6a08951e905f024ca8a482b86061f0a404d1d12421200e2e187be8e4b373c3928dd28fef0414838478d93b21f544e94755820a521a392c4431bc51c1e10889468dcb009416446ab804a0efc1d982c88d030414853401d87b6182c00e46739132235a337c7e10a89195e21384d0803b48ec00e465589f602540a34611802e1842326c427080a3b2231fc6c124690dae98d836b20d518ce27489468c530fa40d291148c271cf49a946118f32514a305c6c324f9119e360927c87fb0ff420084668bc316e41ed923524761782301c3d90d861ec22fcc3d923a517863619334803b16e400e93348a8b0fc417c451d87b607fa267c3f12529131e2db925c895b57b422584511d79129e1f8937488cf174cac34463812a0792214c57b1e29102e2e083ff89c2127a1c3c68b0e010e1644f881686bb246c908434b892614740f8434588ee4aba181cf930bbd005e00789b504ba0c0c4b885b913a61e3c2db89b90b6626fc17f89cd0b2215ec1fe8401128e13bcab78f150b8211dcac389a9138a140c00b85df11a2249c43e919f1b021f844ec4017802e00743e987d513b249ac08590a686070bfc4e6800f136a0ff41fd8211041e251c1a2896485ff1fb42f684f9001e26d216ac7470f150a2623b95e4849b172c2ad421f9d5239bc15a8e0681df0edc16340218b5a17a2007c3fb01de003c126868d12f1003e4bc868d06060a24779821f1c860fec077802105fe3a54007813d06ba389415982d4801f0a24181821f1c860bfc74a80ef12f2008421f8017001e02740de8eaf0caa180c007902d107621cc16a82ab0696093c1418319070e3b1a16ac65505a90bfe1fd8ed112f2008413d8eaf1cfe0d2c6fb4289843e0c0c0778979004210fc3058017001e0fec32484431c7a3b4c30d828905fe3a3413f8ebf1d3e0ffc42d962b05a63d8c1ac83050ce20434477809d10e606f41c243ff87f603bc221864906063b4c30d88ed0ce10bfe1fd8e9f05ab0b64504902c851303bc22183fb004225e410f8e3d06063b4c1448e7505623a7a144c61b0c9209ec74f8def1d19096e1f69294843f005c010813b060603bc4bc83fb003a0a24241810b043e19242218e9f1da6186c16a8ed504b609ec73a82b117cd096e30d864905a6096a16ac64905a60bbc12dce8d00be20fc12d421f803a005c010813b021603bc10f864d0caa3bd41778e94843f0c0c779801d002e008409d828902163abc1fd8ed105a6003c21f809d01de087c1778e9500be096c41b88391ee2216c16a8e7f069627fa16ac603001e0bfc15582b3049e389486894ac843f0fec7688ef31d5e0b4c1f68483001e10fc00b8021013a03bc3018ef50852087cb128e951e76096c127883721a223f47f8904f1c49087e77986251cfe0d2c10f89fe851310fc010813b05120ffc16a84fe87ff003c21f8017004204ec04e860b0c26007427f810b07da4f842e79295239655749254303860612b437983fe880f15ec0fd43ff8042007409e94f1087e031c27f430387fe101c37884f71c4a0c0c757440787fe03bc1fe83fb088637ec74f84f706050ffe077802107f60ffc09d86f10dd2101c2218ed5099e38f2203cef5099e390a1ffc97901de0084308860307f61bc437483ff1d5e38947688ef5080e1b3415588351d2a09ec73f9107105a216c0938304880f03bc326843f00421b0c4c782af1cfe589474a805f05b63ee405f89b887ff03bc1fe83fb088637ec74f8303824e251a144c3fd07f60d6c6b940ef87fa0fec765802112f20a2474782811dc2113476f827b1cee18b401b8ea5001e00741ff8303227a236c6fe8e19055603ba181c00f087e005c01083fd12f20a24747827f1d863a9413d8e7705023b841fd8ecb089a3b7c1ff809d037a18b4305882d105e3dc442d887311d619c41c2864506b23b948a690c905a638fc08d830287ff043409e8e19055e43a489e428987fa0fec7658979004210fc00b800f07fe39dc2058ec305123a94770844d0c963b7c1cd809d027604f471f8e19080e40b2205c37f07fe09447b4897881df03bc2568ee2880f3c4489e43ff87fa0fec765897900420a1c770844d1dbe3a94141843f002e003c1ff809d037a0ff4770864b07f63b2c30f8ec30c06003c203824f06323df2203c3fd1d4a3b847ba8e3f0c960aac1fe8ea507f63b2c770861f002e007433888ed10b640a417f43ff82763dd471f43839d4a0d7675784431d3d0d2e73f82b11de5095e1578e26849b093476784431ddd093622384411da100864bc83fb07fa008434695c880430d7401086f506950086010879f06ba180c00783fb1b9a0d2c37886eb0d1a4bdc6ec8dbd1bb6093431286931b6200dc15886ab12061fdc6fe402180420ff41c183ff13f2095cb0c89ee87ff00841c189f507fa0fec76d835d06961bc43758ddd1bb61dc43dd8dde87070e0c1fe83fb1db61f544ec82572c3227121c1c9850d1a0d2e1fe83fb1b7d095e2e882568643) (ReplayFast.packedGroup 6 0x253c67e4057804a36246758d030c42014e89e80518c96434a026c0270b0e0ee44838d8512f200b401390f100a2161c020839b013a0ee42c587750722156402692f5040d01362c08587008216341dc804d19aa12e2028c0410b0e0ee4aae80a0809b16042c586768053161c1dc81370c49009e016805112f2361401280270052014c02b8e7d19ce313c670845316621bec14784c5009a323202bc02500ae3244598828f0be223ac7b888db0056316c0e68c5880af359c6c38c611aa604c431384490229014e01480510f3a1e5c31b890d0d9a1b9c02982411acd014e0078053004a1e6c3cc8c9113222e4c59886b1051e190c13184bd16da23ac36a8f71227a321a029c02500ad00a60128029121a1b9c02980579cfa33842618cea80a70abc6418c7f188e31f40989130805300940298073026200a46748d8722623552014c00f00e604c406d8047004a0ac46738ce108a6186c885864900ae240447488f1098600a41be8959098a328c03f8c8d015201341478cd912fa045c7848cc4809b1e743cc866305de1b8a013c02d12f236140128027009a01cc02d8ce70562361a039c025189e0ac4631405b9b0a25e40168027009a014c012845300b633a4310802b081201f202dc05308a6009430d82b11ece336488686fb22aa3232029c83d1ad10136012805300b639f462d86210056236c7b888eb0ce2191c026405b804e016c8aa86fa80b7014c028802700b63d9c6248025077e0ee414782f125c2314202dc453026228cc37d9155028d014e0298027004a1e743cc8ce71ace361c6308627026200ac117882d10ca216c18082d300b6120c81b84311b11016e007804700a20ecc20f841d0c0a17f402d8c9d00da02a499980f280b70b4c16c8cff00e6016a029c02700a216342c084b901b6014c6b38d8718c2320c2478131146a4b6437d4053804e036c028805300f60964623407b88a604c403d425981b604ac03d845318bd036e01280db12ca33a206dc2b1055e321203dc6fb25b228ca029c425004a39f462d8c7f024644f406d882905a6237c0298cf900e619a402dd11107223d8a029c055192d009e02880250f3a1e6c3cb8637121a1b3437395bb051e014c0138e7d18b631fc6b58cf902460b6c06d4027877e0ee41798027004a314466c8d032ba631d2013c0250c96016c03d8c4f19d631cc22982db004e1d3a03dc621055e193c623405b96622cac22982db18c9014e0128ce71ace31846418d8919fe04c415792c280a300941df83b3058e2434372402d92f235cc0168d64809b1dd46b7402d89163614026802d0dce35e442b8645089a161c1dc805b12a616342c385810b164c82016cd8509160134226861f00a21b9c62f802d0812014c32284c3259a31f47b38c7480a70094675805b190d014662f8d850916013442b8d8512f209640078131226200b4111844d0c3e1b9c217905d11d623c47a58f7106fa00d4118805100fe01ec0b280531ece32546658caf0152010c784442f9ece355a12cc44d004a0efc1dc8799051e096466c8c5102622d8489886e719ee20346814259889a187c01283bf07721b9c1798b3705b633ac6328037081101360128cdf0c4210bc15582af18f6013467a825918ae193e229802b0811096667a802519be18841d98581007609648868c9300c204dc04e8ff103b207ea026c02519be10bc1578c7b0c9e315c01d827f00ca379c02680a08c9f009466f8131226225c2217c02519be18842178c5708a604c40158409226225c467a442f877e0ecc012842f058e161c1dc803b0dce35144bd8cf5098634dc0338625021a04dc3278c9292f7003c01d83bd0b16088c13f811900ca379c877815924111896aae809c885f189462b897b085e04cc3738f671a8a009466f83bf077233d417982db0c9e28ac06d8c93026e31ea4bdc3bf07722cc4373827f1a8a33d417982db16d918960128cdf08a600ac46d86e71ee235144759128891725e46c28025091618943bd86408c4b350412c800f1a82009466f8d430562189c69c85810b1a12cc1df83b305921e743cd8b8f13222cc424786fb0c2e487c63d8fc3203233d48868c92891716042c684b312f200946bb862512fe19044c0848b12f639f441e8037257925ee2458025089a25ec672448b801e00941df83b305921e743cd8ce71ace0ac42458b8f1326110437d8ca50c2d260600785810b1a12cc01283bf07660b243ce879b0c86185c4c08ce71ace0ac424589929303088c325825919f2122c4ed497f8ef636124bdc625006e0ac487049798efe36124b8cf671a6d25961598c7292b3009467582b11b1d1d56051875526d9254e8678208929f0b6c09380da927704f4a18478d807a018c0e9809c82a7054c79583ad03f51c1e28585348c67003c16682c901523c3a316c3bb07620d3206dc2af2591033e00780cf01b5184600780d71f1910067238da9037e36b21fec00f0c724b4a00bc2190c5a00dc90b400f801e005a1fdd22324c10bfe082929c803b22bc44b40178e0e005c3c687d30c22007200bc70712760fec200861113b20bfc00b89cd1e4249b42e18633134226fc1fe8593138a140c2ef88d3115a246c90889d3129749840ad89478a461c54940493d8b8e1e4428185930bbe234449388b70f821efc2a483a31a451c1e4b887070f1924ee3c6800f2bb924561ec86c31f3d)) (q (ReplayFast.packedGroup 6 0x3e2e78fef001e081a385c09303c91c0e2d6925085870af416183c08ddf1ecc2bd87cd1e6a0c92372c0a90086003a358c2090d270eb40fe42718c0e0e3418586090bfa09c233fc5ab0b9e0f6c0fd916d25663fbc10380a9001d19de03684368ceb1a64330807c8cdb1c2c29487468cd7469c88b83af075a3e543e586db026119a63cc83f11e55194e28185bf0a95151e0cf81a9019d017602e8547111d193e09c8fde8c971a6c05684808c8f11248b2400f801e3c22313c00f2c11189600795cc8c43003cacf461b801e4dea113c00f044d185e00793928c0b003cabb45f3801e559a2f8c00f2739174600793ae8a7f003c39544c5801e524225ec00f2109123e00795308917003c85c444d801e54e2218c00f119d10be00793c28843003c8da4409801e4e7a1ffc00f217d0df60078f1e86e3003c9814367801e1da21adc00f26650c9600783708603003c99642dd801e4b4a167c00f25f90a06007921484e3003c9a74263801e4cf212cc00f268d0906007934c845f003c958422d801e3d620e6c00f256d04c600792a68257003c3584119801e4a9208bc00f1eb50456007920881b7003c84140c9801e3f2204ec00f1f850206007872e80fb003c30b4023801e008a03dcf6d0c0e1202039c5d10ebe1f2202dc06720fd015e1c68f8280a7191c040404d9542295c1068b08806b140c017c59d243500b62e183fe8053010420e4027a1860de4138401b92262462000c0270052006c00080250b1a161c2c0858b19ca34a4310802d1a9e3fe44758f7110e232dc8468d7d009a4464116802f2642243402940278052009c00d80011a7e3d9c0128ce50c421e6c3cb8d4f21ca3fe418c804d11d63d2c7b8803513fe145c3a3863500a735dc1588d14805b3d9c01340298002006c01380290e2a009430e8ce5009a3d9c6a7864921a6353c223866d0be60094672822d00e63452014cd291afa00a47b3835a8053003c0128ce50c42088c3ce879b0c76423430b8cb70c864352013c01b0cda00046c28025005a0a44029802719fa34a40148c5f004a0efc2c683b30b0e16041de858b08a233946be8d3f0c76423437988e7069a32dc6bb82cf26420c8c15a8b2c80530094336829118be00941de83b30e2a0d3c2258ce51a9e00ac0269119005220a482988df12223332016c001004a006c336828d1b0a0b7429f8057004a0ef41d9834d07722d1459f83770ede00b202bc3b30b0207ec01283bd00020d341dc8d850f2e1e645aa8b57167e2b2c01683c90b4a1c543d287ed12322d4c493820f233e2a0494a8b5080a70004012801b0cda0a345a5404d80ae34a2014c3bd07720ddc6948cfd167a35fa00dcd7300361e6c6c2800100521de4012879d077e0ecc02680530c5e0b2468a80251a52339402d82b11aed016e5968057864a35f2029c79b0f3a01344bb800f0f361e745f2404d801e52dc33f4029804a0ecc1de8028803735cc0008d85004a0ecc1de801b00531de41a7401b9b0a00046b982dd00c61de41d985810b16006c31880412136108429c81d3013a4c24802401b801e0ecc3cd8053004a1e741df858d0b021bbc37a86850d1a19ec16484b3009a14fc30b802903f6006cacd405386321de4016803d076616042c582dd00c6074c0a79005013a064c984909b0a6900b6012802d19ba33b41938ca2809b2dd44c48b9f0ca500b66608325065232a2014c02501b6336c63b82b51a31000e32e8281283d000600089791ae5000602b8d15000236143bd8775009a000c64f8d7f19fa19ac3238d79107e2212001c057004a25e40008075051e2d2a000c0571a2a000c4bc8d85005219ac012877b0eea0134016807d0002322c683805319dd0006335804d077e0ee417980250c8e19c447580011ee2016c66c40018c8e0efc1d98025058e019c026866b11d623a47b888df202a1bcc06d807b019244f41178c8700023ec2064c21b004a33ac67682db0d261c0c4c388e080fb019c91b839b127501ee0128cd119d2075c89e893b190900b602683bf07720bcc0128c51051e31a46328c670436192c40287030ce225d447588e10de61a4c63140299a2a015c6c2802d0ef6013462f835b00823e5c012858d0b0e16042c58ce50ce223ac4748f7111be44f4700932100c200a2039c02519ca0ac470b835a805b345402b80031b0a00942c383b90ef61dd4026802d11d623a47b888df00e631a46838cef1ab6418c8b0913d19420b4c645813b277101ce62f858b0b0e1564012802d11d623a47b888df00e6338467b913d20c6405463e8c95199604f401d806103ae0272039c88d11be017467e8e01199a04ec0eb90a080b744f463a405780ae317c7b38c9f00b636143ba85870772081c037836700e60ee42c382070b160e6c2ac8aaf2062072465b40738772161c103836704123454096805b1b0a25e4001805706fe1e641cb839b00e604e4379957880e729145338a4f29de280a02dcd1500ae161c1dc917b0b0e0ee48208c5f025a327c1048a21020a494a02bc5870772081c032827f077e0ee41b381d70ea9013601286210c3a33b2016d07d0cea191c683402798be114c6b240039a2a25e46c285810b1600b40138041009a24349018fa309061b9c001827f02321dec29c40038b1a161c2c0858b2642009402b8ce5005e0abc02d8d6719fe04ac16d904d0602000c064885880b7) (q (ReplayFast.packedGroup 6 0x201613d8b62801b00346254779801a310a3aac00d171d19ae006866a8dcb00343aa4675801a244a319c00d11e5189e00686e48a5b00342964547801a151a312c00d0ce9003e006800e8c2300344834271801a09c2306c00d100917ce00686328be3003430840cf801a033a2f7c00d0c4d174600686248a7f00342f944c5801a17c225ec00d0ba1123e006853e89170034262444d801a12f2218c00d091d10be006848a884300342264409801a10c21bec00d085d0dc6006842086cf0034204435b801a0df2192c00d06e10c760068366832f00340cb4301801a0d6a142c00d06490a06006830084c700341404259801a098a125c00d04b109060068240845f0034117422d801a08b20e6c00d039904c60068130825700340954119801a046208bc00d022d0456006811481b7003406d4081801a020203ec00d00f9008e0068022844b0b0c125422388ee2cda110c1831252162490c41cf83ee07e41d6805b8af6081a00fc1ef1c0500562da94ea801b25dc0e7801f001a17bc18e8225044223344dc8c5b0bae262c306822312f62564346837f072e0e4414789f9002a0a1400089cf132e25844ea899d134a170c184891123e627044dd85d30b66142c409858f12a61de402d96149027170c14c83cd0b2e1e3c1118221134224644d487a70e2a0ac4741431d839e17bc006801f12ee25ec18e8813002b005481548138bae0a1475c431d92f626e41128221119a04341118779139e262c4cb89610f1e0f3414c87e112862564346837f072e0e443ba828f133a269403a8d131ce23a2475a8eb7063a0ca41b08875102607422f7c9770bde00324bfc3e51e1517be2eb897f0bdd316e111822113931a3c95f400d92ee00344e4401f92ee007c0e74a0989e6052200fc01f148a25641cd8830839f25dc0e789592512282262cc5cf2bfa1bd480041cf92ee25ec0e7800d801a25624a1c94313aa0f944dc899698a30f4c984428598a2272200ac015003e0a12404c5971011315e2e789db26e931562e784f51071314e1f68a2a98a327543ea89ce989f08dc99f4c4da1ae012429d4c4b8b66045c7834c498dfe1a643804c478fda4662622c7e9215d310e0848107004613149974c3f8d1a30f6149803f05193086af0951e880f101c1034be781f645825f2c06902160804aec4b9f8eb60c4c1bc4b938b3e05a42914b8f8b621cd43f391170d761abc3d98781075e19ec7e5807c96eb1a14a6345798b4211dc2bc4b6d89ea3faa5b3c3db2bb51a4e10282030af61a4a5b2c00b000e06ea5b1c03f221d2d863ea8aaa96bf0b2c5aed0dd096d2d6e0ad81f08eab0f9c14f82f104d61e5c1ec875529a604523aac3d90f2e0f9c14f8f890ea92d6639e9465111d244e3f093d307261d8436b86db0a7e1e12335c7db12261cd4335498987ce0eec1898900929f13dcb0f49298b5e2622161c025058519a62ea866892230e04a7746458c8a24a2487c02521bd1f363ee89108ed3174c3e6467f929e19fa383c00b0ed1192e2d3870683ab075448743ff876e0ffa252c4a50c951ae635c93628437086ca35442f81c610ba5a4d43b2735065e3cb8196884343442104b47a6de509259ec5c7234918961e9862496770f3c92b4b378b8a4f32599c3cd26950b961f282e496630f947864b2d8baa568a097d357025d2cae1cc954e955f0e4ca7b4a85872a4fda1ffc3bf07fd0dc63f0837094cf0f6c8d34a458e6a4a02479c8f301b6429a51ad3b924ed1b2e1ec86cb239917be2f78942946703849ff4a2b8f2e5472466c3d7119928264e4800d872e00320e7c1cf12c1280e39b8f3093f326941f0899693eb1ba417a41ad872606b24f7c7d5233d17ee38f87190bf527761f4946c93b7173493745e58fda17924ecc7e12635274e48d93ba939b1fb43c547798ef21deca7d49c5861247ca4dfc5b52bad26e6111822507da261a4dac5c30f8514762dc851c9353165c3ea95f89343249c43a87c31a420b6c684499385323eb24c8d52b131f24ac8e1481f903e465a4c4c4f126d5261e08282f092db13dc0a441cf9392083c4b641cb839e371c0e58daa839f073c0e48e509307260c0e181c91c91260e6d581bf1b5d10067238401038a36ba30ac1cf0386399a250c6a9250d003600691dd128500364c1810d0fda173c4c385ad2332260c006801f0c2a46442f581931e3a14540fd83b307ae12842c7498792c208344b649858fa64ce24c1c97f12ed26063f680c692ff0e6c4ac470b87361c2a4bdc39b12f525f61cd809e92f7024ca5b49798b4e48ca4bac753127525c623b912092cb1fa42d5933892b31a34a7d49538ab2156c3a4819923f9253e3cb83db1e6924ee184950e92271d743ab8131222d244635789110f9e15ec2c28f4d07621a8a488c3ad076e3d342bf86a28a5b0d9c29649078812429a480c2f705ba0bc246dc2f729321022467c011000e03b2447c6131ee65022446c27b283d22163c7859d10f121c61f68fee90b31714273842709b11ad615386b490af0fb40828202894f175425346e18eba1b84b02400f87da003a41fc59b080a1272381c7e30e0520f62e5882d8fd217a2406c01b24212016104943b06b51f3628981b10ab91da600c80130c41130e3c884bf098621e449587be87fb0a7c1fe4755853e3d5c1fec2f11e660ff4163474f8732077a397c53925ae14d2395c5cf1105) (ReplayFast.packedGroup 6 0x272c0b6817907ea194c0cc869399521a4a1d0c45713d232a465590a7135a27e44f68753074132de4de8457196e272a65ec51f1f6647d265bc9d10b7e0fe41fa8cb7249e32f445c854b0332073a65ec3f307f222b428f8721133d32de05a80d701960374226902b136e31964c683f307ee1aa424e88991242222c4eb49df8b2616544ef49a387e60fdc4c68c65136d159622b89e90aca268a41ad53b02da07f41d68ca904061ac40d18835089932a60808ca899574a7446a8ca981fa008a22cc1bf08ce1164652c17d1dfe54ec6524459937a10ec4e890d12a76267c2df8c950aca1c842ee8d7b07e60fd46548d611a9a116469d4ca987e63c4c69d4ca5a4ee0ebc06993cf089a008c1d68ca3a7e2080a64bc3ed06ce080a64ac59d190115963c783f307f20fdc2ce87210ac931de1f983f907ee164c63b4c6f889a40aa0dfc1bf12c5299e46a83e90b66080c10481af0b0a17c44bb8c5c91ab040494841bf837e25ba1d0c5bf07f20fd4ab98c7b0ff20e8c93441c3874221f20dfc43b0b7e23540df819b033226f44d3902b07d2275c1018a670386274410989452ada040407e845b131a045c4db8c97093d070e1ed81c30601299e53387d513a131862ef8673092d070e036806103860fd46e849f993d61f544f648d591aa10ec4b783f507f216fc2a588bd0ffa22e444a89f894cf1f4c53349f98fa6084c2ed85dd13f227443ea89d726c232924fcc3f307ee3cfc64e89f891ab06fc21d896f07ea0fe42df854b0ff2235445c891b112a0fcc1fb821318c23cfc05a89f90b2a328c24e4c658d521272630c5bf137a27444a293570b2e55b44cf85df131a0f2426e92310f4e26dc352930901be116c1d692050411317e07e8c5d822e40ea41ac58512ed116e0808c94837f06fc21dc457139506fe63783f3037e34ec63781bf0a2e15041fa845b1a9a10ec41a8c5c88b731bc0df83f508b620d62c983f307f20fd40e181c918c2194a2b0cc5f1255116e6a6845b18b906fe2c985c70f220fcc1fc81be8877019c21d8560837f20d463288ab037d328e352894501ba49f44c686a913a131be6518c6f13ad329685380f707ea0fdc2df84da9947115c65187e113ed328e65189d6837f06fc2904ca38b2616fc3e983f307f20fd481581990ca622e43fc88ad11aa14842ef815b12de325e27484e1128a131c4db4c6f81ea1b3c98d874907f20fd41fb85c50a9222f43fe89b3a14a136a3efd02b1e7e498431390a68bd70fcc1fc83f71949115e64b83f907ea0fdc4e1845712c61f7c4eb87910b8e173c8e589a707c61d4c2a488b90ff224b43e087d3136613744f085eb12de164463749b38fbe275c64b89c308ae258c8e589a707f20fd42e387530a921fe44968fed117a1ff41fb84d30daa03dc438899891c727e44e847df91c627443ef84dd1952325c4e183f507ee40ac853819901ee4a62471d00307ea238c5968d4c91c732a42ce878f192e270c81581991955115e64b89c308ae25bc0f38ca90b3e05841f983f90a4222ac1fb88e313a21e3c2e2887c91c7325c4e1845712de079c654859f02c20fcc1fc8521115620d447189d6906b0fe41fb87910b8e21f222bcca9200626cc1f983f903da32dc41a88b9117a22b444885210b3616744e889f91946115a41acc97138632f44eb85c707f20fd42a581990336173c41a4cbd996e32a464b89c307e60fe41fa83f1205619fc0cc89d10b3a148445588b70b8a152a65bc5ad1952056c0b29345133d32be1fc83f507ee171426892970a9131ee1fc83f518f532ae2e28c649953329c4de4835906a269a653c5a7191932962cd8497003a1482651d00309ce26ca650c8ab0a41327e0f380bd1885325e2e58c970b5a496a64ec0b5092d325e64b900307e60fe41fb8c9d193e32843c8896f136626dc0f384ed017a125c44985c910f9328664f896f13ae08342678962993f47744a24c9d92de168c4db4c978b961792632c3f907ea3192596d0a722aa2cb264ac0fd022e131a649c22d0046106429b4c918dfa323e3948258991b1fb499c4c8b8002163a644c435086e17f4003841e990f107c3254c8580e23db2641c6652025319e3c883f907ee319a007c3d71ec203440fd80e3001d20b62d5882c99030fcc1fc92110e423ed263fd0110ab61d8c8094c7d8e92152263dc997228531e690e83f120564dbc62b445787e60fd403b845698ef44042904c759e7e57844184c73812a069c808877503c531be0f3887898d716b41eb8f610c4e07ea634c30b2831319e8e185c9235531964cb88b90a95318e38a87a70d4a4d52630c8b918bf22b429049e18b9e16b42f5497393c249944b94c5b87ea0fdc27184d29897258c4de922f12dd310e88f8496971f0fe41fa87530aa52d8e04a81dc93f326dc4a2926512dd15968d488c48a4f174c8f145258a4a159429349d5846e1a2414a49cf86160e249c582650045270614f83af06220b247998045004526ee4dd8edd088a3bb24ddc45108963b324dcc5b3022e14f24d2c29f04b24f9ca5c49a18d861f7491a499d846650724cbc3f707f221e24c5c68b09e211ca4bdc3db0b7254d24bbc5f1215a02ca4b0c16d0be125662e789538916081a4a1c2ef01524f02489c1a5253a076c07e81010459054e0a9858e920f0f6cada49058d861bf2479ce9906c239b2409c10505e908c619489050461)))) (q (q (ReplayFast.packedGroup 6 0x18ee12c82f6848f091c8c08c4c8bef05d490c45f58b5e033c20c90908ac319944c64245848a4f5221dc7db0ddd0fe6119922487ef0f64983841b2b3218ec3d843f58c76106a1f9c67b026100b6016843b04222514016843b07e616640f383f513ae0fdc633899887ef0fe41fb843b005a4abc45c85c3041e258c42b825d05fe06644e18b8f134d0fd621d85c1005a0fcc2cc81e707f20fd41fb90a701ee1f8407a931b0d9e1d7426d87fd118615144c68d5c88b316c404087ae87e71f4c016843b0b32079c1f983f907ee17742ec85f513ae1e443ea887d112622ac4e88459075a469c91d89bd136e15840f7849688b300b421d820f12c617d44eb83f907ee4abc45087910bb217742cc81e7252a270c63d87bb08b117d621d85d90f721f4c016843b0b32079c1fa83f70a8a4c6c07a83250eba1b3c342898d0bea265c45089b28beb17dc2fa83f50f1e1f5c49b88ed0ce235424c6cf53087a01b483547618ec2490c2c1898d2016402436d86d70262539c03e498d86264b6a389d43f25ee1cdc1cc81310ec61e12377c79714ca4bdc1ea87370afa15ec35d86af0dde0a141da87130f921b6c098498b8eaa1aec35789738ec61d6403e496f854a122a4b4c7db0a891a6e34d8f4c8f9b1b5c3e64967aa76034c4a4844d19452576047912d010e008a4adc1f3030e06a4313830100da149a105c5d3045e082a3b5c73d0ed5255e207898a92ab1a2c4a8c4fb08e525361b382089293034c0728022906b4c9c81590a7034649dca9d86111fc10e861d092608c670fc4319477f808e3f4a336c44d040d194e26380df0b6e20d22f5ceff093b0eb494a4433815207749f8803b004510564a486528773174c9ab850b0b660e8478381fb0a6e07e439c83ad076610543368207015a08ba1d0c5d30a1605d40c381a9256a08bc01184330a4d06a62e9850b0b66081410486b1045e0ee4830402d835225bc24e843b0742270c3bf802d12c61f542e19295075a3bfc2cb83f307ee26f464a899f249e434405a85eb18c226da2f5c94509de26da016c5eb0ca600b44ad893f87ae477a016c5eb098e194c4b387d50059194e0d392952536073c1da83ad020207ecaba85f08bd71f542e1879102b625440258955129a17ac32988ab0746249c3e1893f04ba1b544ae49558b6605d42b1495182b625444a685b302ea061c2b1c5d3195208142b186b092a30fcc69d8652929b25a44a4c179127f05b4654929a8eff1f544e187b90efe3254109899f128a174c1e983fb261226dc49f81fd03ee15fc0c28948927f165c05a80dd18c91dfe4de87910b2e1f544e185c307e60fe41fa83f70b66142c1099357128a267c2e992a304ba55b41e489a7133226341f1838106120a6483a8c411b0234ec6a68d270b1e3fcc7a787750efe1decaf5928b19c633ec3b48d71030e06dc6898ca90be2438c1578c6c8ce719cc2ef43a187422742471c4f7028515861f983f90b2614821d0c43b12de15844db84e1074229144de4561890615844b1843b0426238a2b0c96f127e25bc2b087d3093a10ec2e1879107e6056c0be817913a226f41ed928518ee18fc7e98d3a8ac3127421d85c312de06a41f983f90ac227c49308f3f245e056c05a89e70b26148445888ad1132234c2ef84e911b225cc4a8456187ee24fc0bc816d0ac2069c64b899909d221ca49fd26113a115860d3929525360ed41d683ed1dfe25340bc816d0ac232a449f494da4c2073c0fd895701ae15f40ac8ca88ac30fcc1fc815b02f205b4654894d0b2615848e1494999521a4c104822f076e02ca4a0c7e7039a1d8ca20465387f20fdc2ce91010bd70fcc1fc859d0a41158e065822e893b06a44eb866f138511661fa83f70b82134222bc1a702f61d3a1fdc513036205cc84b43a18b2a0fcc1fb83a12a7e125a1d0c3f307f2225c45783fa80e71b6c03941ff8d161e0a0dfc5c109a506a64b781bf08ae11641d081a90bd625540ff922f0ac507fe22b89e307f20fd40ff889f116e171462d854b01ee03ec0cc9045133507fe2dc83f307ee224c455865303fe240c24e465388ae0fcc1fc815b02fa14844f445eb88b226dc0df84590742194c0d481bd09de49840ad8f3f016a17ac625465383522524270926102b605f44a6953f0bd506a64e88941087625142df81a907e60fdc4db84ef0ca6177c24f88d3131a22541eb9259092d194e3e987d50ca6275c3a480f50d9e32ba0ffc457016a02fc0ff83d71329268e27184969283274422b89cb02fa05ec4db815b035226f42df83f307f20fd429088ab115a22dc46995730e92194c64085df09de2502329c7d30faa4c6c4eb43a1837e0e842b5ceff24ee0ebc1d680d7019615aa0d4c4570b2e16844f1419f833e06a42f8456ba79e32a42b2c44d04050e860df84590742158c2b289bd24c2056c1f983f907ea148445588b1116e2264ab9926102da3cfc05a92b307e61f7c655856b0ea623644d5456b87e623644f24565a4c205b40ad92b308ae0fcc1fc83f513d214843ef8cab115627dc4d788b70b8e1d4c2a4456388ae277c4f4859b13c50e8622b83a10b22158c2b58c291e4215944f943a188ae0fcc1fc83f5196e056c0bc816d074227cc4f58ca91956148485389b1115627ec45b87532ae50e8665b816d02f2056c1f983f90f1e0e8429088ab116222dc44c865301ba02d44d1465388ae) (q (ReplayFast.packedGroup 6 0xf7c2678c81947a298c4c68a5888c331e464a8c81099e175c23087d318ee1dcc9428d1c98ef32044b3929b099e502caa6816d004602a479f8d1c88c332544b3929b252a0edc1eb84610eea502caa6816d004602a421882cc88c332543ac89671902115c94d81a70bd60f5c2e98c772816078caa6816d004602a479f8f010afa156c230878b21fe1d1c31a8fd8992b259c94d81a70abe1da4808806d0afa008c0548f0098ef069c2e98c771929328e0368022992b32042678b571902115c2f580e9192a2d3465189b1175d328e27785c3136220245d44c95977e26c45cd4c8192ce4a6c0d385d30736502c0f1954d02da026401180a91e0215f42ad91850ab931e62eb8c7907da4a5464d4c7b89c219ce33992a898f3563cad381a70736078c047929b2a9a077c94a83b7075a042c00c80a90be63cbc2189543032931de30185f90ee6495263ac62d23ce0d4a3d5c2331e5e0b2c3d593a098db0c749824c6b8026001c0c9415180320544897496392c625941ad4c6787b2469a33fc3ed0cfd2e3e28091208ce319c4178496392c6304a4d2c7e707b21b0c30195570e5226924b1c35b14ba2e3c1088b0f0fbe0f6c60b8963247603a437787d3170e4a4c5d5496386b60f6c3ef8c1724c205b49338f3f0b721e5c52e8c0312c62eac62583ed08424e14055870d87821c349428b670dce25ea4b1d52d1362258c5c3490f921e0bd2632d5570509318e142960498c3291463a4c5791a62254481c90325511c3e07180228bef143c2fb46c98e1e055c28a46b78d921adc03e4b8f84262a9a408c38904660c2c408935c918f0e24119830b21622046316826528520a840b9802286b70d6c60a47cba6761b7c1f7868d0fc24d7c3e5875704c50d6e4088b8f14ba0d6c4638c5716a2276c3f6868d073626b47df878b0f121cec12582590dfe13d436692cb054e1db41f3923e935b1a341cd8fbf0f1626b43c44c5b8cce1db262bd581170d315613080872a292516346839b29f9231e408835b128a1fb44ed8a5d182e172409381330bda400c27a8bf9180611dc60185a1128a0a7c1ad878f171e312cafe8871161e302c0f383cf080a125c449889d113221f4410892103e2465428d8bc3118e1ea24a2cb5106b62e3c3f691cb2bfa0e6c3468789128a1e2c7df94f92839313613186f898970fb414f83d712ce101c64b8367089a510c1044407833a05b42034811902230524ebc309245520465c7835b13ae29745b68c030b42173c1f6820901ee11dc2718c4b0fa6031cafe85ed161e302c27c83cf017a2fe42028497113a20444108135232a07c403a8bc302b656b2625cc030b9e0fb41048107040e11346258b0f0fda400c05e95fd17f23844605840522823a8a625c00f2a762e1c9e38c0293af0d6c52e8bab13ae305c4c08b0f0b4a173c3f69003232217942f68bf91816300c26e8405017a54a423b8c4b114127a6202849693af0d6c52e85cd0fca41246018703161e02f41f895fd18ae4ee40048c0b1806400c5fc841d27d926660c081de906b325c2c1816d21290d6e41a835b171d2576344895d2575259e1eb955e90cb219481b435b94ba304c1088b0f09d2275c1ad8b87278e300c86889d707da259c4cc8c0a92cf3bfc0be9277075e4f3c4b3499997861704404435b93ae17041ad8f5f1786202460548c99e72484241acb8f14ba304c5d58211161e23245c3938f180620d44d389e8906b16dc3cc8325094e17548538601003202c441a942e919329746098211161e2e3c52e80e918060f5c5d588c91362305c1f883250baa429c35f937691930f5c4cc47f38fe623223fdc5770ff526663e989a726364eac3cc83f10baa429c81593750eae06744cc80af2ab1312e44a849698833fa49104b8f935e3052599c68d0f0529963cd8f88918f1a949de400f8b5a003a432c865118d27ee8e18b268bf70c7498d402d805a17ea00bc02d002d086e016821a8feb00b43fa4005805a0012463c02d118d232601688c891c300b447047f1805a1fc23f9c02d0fe527e6150848a92b30f5c4ac49af935e2a9a4fbc59d0e42549a4d7c9af14ba083458749f388ea12e24f8c2fd05322cca4f5c3ed0d8a0f4414f934121ee4dfc35580e704b24f2446d49e5850e1c024d7c9af0b5a29742e789e507da1cac4388207020e31ac2e88b87178627ac3e989e109ba13d48c88c03181602fc4f6c4770e4245fa4f5c5ad278e315460149e5935e173c2d68a5d175627943e989e109ba13e427a8bf9180611dc2d0938f170e0f5c7808959016a31e460b9529114222548c88497080a302a4f2c9e5170e23e4601904913d34a4c60b49e787a625624f2c3d701d225646018c791362305a4d7cc13135e2a9a4f1c3e11275270e14f83d707da4d049bf944704b20bdc46d8109020e270c9e449df86ce529a4ebc7d327c2269a4e8d5190649272e3679322938716042e849bd81ca31724dbd3c91e4a06ea4d9c263267d26c6a9488a5238526be1098a5c935b535c333825f0ed926ae63187a4934f1f5460b499f8e2a26a24cdc3ed10e2081c0ce836692b316b48b681fb00860fa44ac80a91fdd2666a1c924f015211324cbd1832551265613189c0931b1b5427091c692c71f4c2fc49458d1a26743c449378d4a0d3c11482ba8fd31fa4063467182aa19c2377d26102da3cfc9598c9701a61132338c06f0375) (ReplayFast.packedGroup 6 0x6c40db8a890be20cec66081f7154a12f49088a96843719bcac780b92afa086c1078b1515ce2c4c2e083e50daa1f54415421ba546174c5518a8f15362aac5568a7907c21f548e1898d125603dc48d8209040a48c497283ad076e06c40db8a890d4a045416640b98f2e174c05c80c38b723cfc95980c31aa6032c2b1822f02a6144c2528b670ede1572061cf3f07b616e46af91ad234e070c61040b992d2563c6b4820f162a2c2c57385c10b2a02e43e98d6681732c2c05c85d30e5d02e65738b150daa4a8c66f87910b8211dc57e85d3161a35ac579819107020c240b280b915ba1b0c1ec86030e2a030c06c80cd045e081409c945b13b9030e16582cd04520edc19882091ada217205cc3090b2a170423b85d305320f1491c87150e461c6c65d86a50d76398437480b9196202d443f889d255102e6352829920421ba416e8cb11be2393443f9075018602e434b8505043532ee65d87b101ee536a65dc3c50532135c92488a110be54ac19582b1197535ae97b943f0e6e1aec357813112e619ec3c18397159535a64b48aa3151e2ab42ca85c11ace1b543c88a792b1e174c3e98d690e5f469c28585b10e861cd41d6872f040d35a62e08aa308ee4a8c54d85d3154a35a405a8d6b1512500c06c80cd152e08bc8ca8205102e35b607b91ee9ad70f8414c881f152e4bdca1f87370d761abc09889730cf61e0c1cb8a80903f0f2c0f38309103d35a655281e707c235a454486c307b2500c30182cd152e1c54165829706120f1c0b4822910ea21741994d69954a079c2e08aa308ee0f842ca82990796031471084fb1542101446c8893113a21f443a8821061207c454b851b25ee1cdc3748e2c9acf0c0c8e14d65982227145e44d6187a606140fb4d5f8ba61e5c91a85b91e7e4acc25281530ac53576af48bb09aa7354c6ab87e71aa61f843e98d5b8386356652c8a6114c656cc5184d5789c22962669c209076e334c3584d538fa6070c3f08d529aab2e3447c8c089aa7084c5568a8925262a3a28ec24f0092011428e4d519a2a4032695cff308dd09ae14f826a93bb1c0437e867b299a34ac37141b993ba06e4adc945c94371b5450d4be587c62f9251dc6d51475336666c878297cb0f9451d45698ad22f926a7cf73266e0b22130d329053e09e41308f79267e1c3ca8282629a9b16c42c74d4ba7fa3f326a4c5c123b534ae15193a4932b23dc695426b84d626541e04d47853e0984627870f2a0a02724cac31304da26526a2c57b204d350e1dd81590191350616686fb054658b269fcfd10e1d34e686482929a6f0a840594d31808200f429b4d2f84ee156a63ac23318e917ce06485f29a5b0a3c90f8f629a5708dc1474d259a4a1572694d4cf059918f63c4863d0f15349e07d8b309a4b3dbc2ac4d2380d601841494d219e9e3f6c2af4d1f919e50c268dc5970b2a2aca68cc6ff18921b8a256c4ad1d810b567df82d48c7b18f44b9447f8546008c23f8d1780461c3c0594cc185423302344c6892a2d34561e483c71625344e184815f2a41344660387d51811343e346839b2a2d34365e487d5178d342e03987cd00f9342628590b69a0f2f6c5ec840517ad243e14f83d121ee0b249de86f9119e08fc4874d05813a421a527c73b0d0a1e2a503c2a300f91a6e8e18a0689d7293c2758a508ca3170423b84e109a50176328805c832f1a6c0cb4d038a164ae2680c5990b262c3267fc55d0ab206ac83b4cd5aa861d8c66a4cfd8cf61bac9c34c7fa24a0b2a0d6c1ad0d1a2aba629c1a70ba631fa5afc29f18a5039e07394f316bd2816116853893fb27f45098a0502be292267dc395268533e62708a6c99ef0b341658049019133d634f80b109010a46148913b08dd0c5e1198f0284eb0c5c304827499e71c3c1664c69871a31a2678c3d707824f7414f86e299df296c5309211148533b62be90fa99d711f408b4ce981f62ec2673c76f0eea0d42672d3db0c35338e3c083470f113386012942c99bf0f94afd4cdd836e08bc06480b28487090c1654cdb8e8e19ec3c049bb8a221572392c9bb0e4933662fe874699ab142c2478973082e584a669c57f0165331e14f8cc699a331ac8348192999f0e441454ccd86220dd2665c00903261472664c0e3046a0b2a663c3d728351c3e068870e998b301c6009211177d330e6278258997f0edca1d80c8995f174c1f68209040e06c41b34c818a1616bc8fc4c7989c229ba0d0c1a102da077a5f2c0c9078114662e084e11011070e2e98c7907ae070c1f6829f0412081c083822f01c654f40fb446187ca26320e1cc79197e070c3e984610a8a298a230c7b90c1632da0e1ccbf08c2070c63c433b87ae16cc780895b03f5070e07483d72546174c5008a4d14b216546578c8114c61e641f887df205650ec3068a6114b61e3c4e28a4327722f940fb833b0b82138423b8fd90bbe1a9446888d3112a246c24a8fab0f4e14640e14c81940232bc07b8a3d254629341f080e90f723202657d2a3149a174c1048205195e0edc52d8cc1045e4acca1c8a61138a290a660c0d1016615fc78049c58702271265fc46118f2084c65f87d3198215145564cc18426182c5b04cbf88c2084c5478c7901d22a8c33789b1155932be99881a898ef26c4551446198f2175c2678c9508c232bc3e98c770ee64a1465bca630faa2982657cc7901d2118494d80f7252a))) (q (ReplayFast.packedGroup 6 0xf40258cf702921bcc37884fb086e378c3928ba49bdb378c5d7840b16d536de1f48209040615ec6db4de7a542305c6f18bab020a1fdc42b857b1b6e2d948be88031bcb2e1c2058c1487470034950820f0b2a2c5458784e11bc6177c1d18ae69bc716546ecc4e11acd374e2708dcf8ea624f26e3c105291e215a6dfd19f23862b92401c3db100536de46a8a67035e17c478e813f007a07e22a1c3db0fce50448d392b30a8536c6418926111b3181c0a848038fce50448d385439fca49821d1c8d111a6225448d854315ba48c4589854315ba227c49387910b2a11dc27088030d9e0e8a401c4e10fce23f444483b11612469c46c84051619150e44f8927020a0fb43c885951eae1b3c23b84e107471f0c40184d10746150c43e4daba6fe09624b4c6bb0d5e09021bbc78906f20ddc346867b276d00364b48aa312d20034109825d14b1155e2ab878092d325a43e9800d24f236c46d38dab038602e4ac74db19b56070c4b487d3001a49e4109958f18c232da6d6cb8d0faa2e2a4b4c5d3001a36ac0e1896907da0824544958f120e35a650093c7155525a66d6800d1b56070c4b48f910d9e084c8538d9501ee35a26d6c4e1001a32bc1098dab0386563c9598d58847308e414a4dab8ba61fdc00648d98fce16548fd88d905663ae26d4c4fb012e05226d3cb611559144628892da81730f6c2dc8f3f256649848d380b89b2f1b74a4a4d95abe229826c9c3e71f8919f627d86dd0cf909be13782f49b230f6c2dc81cd0fce1b7433d826d05ea1bfc09c81fc820703fc08180229b1f025c3484d8d880a47ea6c5c02504d52c1658987d516292b6e56d92311609362607b8d3e9b0f05140a3803b01e5265e35489969ad335a448c4d85a35e4aa26bfc0f708c135f691886a9018a265a6bdc89925511efe2e183030f7d35be6b787009af30a648cd4d7189f635c26bbc3e50f2255926b9c38509ad35c634582d71adf4b2c68c4d6d9fca07da6b5ca75246228e26b4c89f1a7d359697c86fa9ab70a546abcf730e49354e27f86fe9a5f34bc2ac467d8cfa1bfa6a4c4e91aad12b603a84ac9a2f032468b481187ae2042463c3d1118d15e63c78578844b18e41124d3f89c23522689c3d71a7d342e3ee8d0a99c30f1c689434986923382632c7db18c933061e8920c99770e6c77e47138fce1c4a4bac3e312e92696a0189a480e71f8403947618fba1d82261c29f22e109c61f3827089231724261434b89220d2a1bec2c506f925d60cd897491b70fb446d4cb18b4e37b2418ca45106131e61ec9454816702cc01140c389d231e2006c00d01860cc627084e517e9030e0618331001930869188a8886634a8c2ee84e91aae233410784e1180e2c2c5ec856307720cc24adcaa309de2802061c95b1546083c0618b0a93bb2a841078b0893170f5408c87b292b713840064905919a1f7c10788ed89c22c2a466c4e11545232e1cb878290b72ffc3ea8bfc90ab30443ea8c0e902b2f8c3ea8be08f5309ec16547518fce24123a6c30706f11cbe15082a309011c8e5f0923116f51c6e7208e9305b23ab2282c5950b262ac21c3cbaf0faa2ec21b0c3e50daa1f14268874924150c164c5911685af13ec1c3421b845e081a061c5d30f2e030a0e8c5d30a1606a495a81010272317205cd1ad2bc2064a029cbe31aca307200bc1150289003610d80b92afa4a8c00b87d31aa6158c182866f001a0d840298722801b1f4c2e9850b0b660ee4000858f035203f4080807b05ae00320d4c5b30ba606a406b86b080a7170c2b1850500a60742282c5c3092b359c5d7436197b2301c198cbbf138a3002182c66f0a09005e05c957d0a8a005c5d38c091a22014e8e185c10605005e05c821b0a8a1414109957d002e356c95185450e46337c2e183052ada014c5d7849f16d50c162b192a319be170c0298baf03a32ea44048b9a80a711dc2e986d52382014c07b80d701961c6a029c5d308ee1b548e080f713b9005e05c957d043614143918213196e005c02980d70196256c0d4822f026e260a029d03b0e5e308200bd2a30faa2f8465b8563178e0c241c08baf0daa337c2e185d3181e059400b80d7019603741178b8b040a03dc3d440178faa32dc2b18bc7181e05949518be106120e045d786d508ee337c2e187912afa175c61080f71a921ea445088a311521ff45c5885f102a215449783d70f8a07dc3a8874d002e0e7c92482e704a20d8468e830503a21a3442d8075052623b40a4828f09f608a489d81d517fa0cc420280531cd5005e44a885f06120cac11488cd05960a5c35287ef05ce232c24a81e903d6094c00b4c218ba62776104820519a60eb411781f7131b00f409f47a9878a0a6423b92491a92228442f889506560abc15892a88e47084c9518a6317c62ec460e85c10ac61c8c5e489c5182255b424f8b8c8e47084c531856325462f8c1f08c1d0ba634341e4872301ae032c06e822f171a0814103829902020eb434b830118211c8e3918c110b6640ec358872f830e05d4654472387920c241c083e10e42059434b832f052e0a644308b8d123e0f5c8e287a88ac7174c1fd856301ae032c654871b845e081234bc78f0e420e0418481652471158e2e983fb1ac21a4c1178ca919a5141695185d315462a3c54d8aab155a0f8423b85c10faa1b543e18873131a24ac50080f7123608241029231075a) (q (ReplayFast.packedGroup 6 0x17c465481fd0af6334a401c8d5145e0e34a08868d1b6e35bc07e813b097a072a0f9c4891bca014c0f98c61194115d60cd87531e4d07ce46c84891bca014c2ca800d03e61e5c1ed81cd24fa4a0452292611e7e4acc41886070d4a1c540ad80b51006215c0a883df112e15d460b8e171821225e2ca8bc3178221de6bd92828aeb1e442ca85752552224c44b8867115e25d47084575970e2f746058bab078a0e046ff41f3a54236b44d38d0d10ee307435481f3250e30420f9c4e10b664a846d689a710ee2f8c184819b078a38dc1d683b10aea04143fb82f71bde160c36c86dd03e6123c29c4575a54236b44d3887717c60c240cd8c1d0d521e3c1e287d317620f8414c8d7117fe109c6f780b50aea4aa26f7d03b030e05d46548def0d2538de2d98c1d0d522f8c4d392a11fa207f40fd85f1016a04047168bb110ae4bd403784772552051c409889309f61b3c44f865717fd38b660e86a90f1e175c1f082991a3a02140a384fb17fe4aa42138575912622dc43a85750a9521de1e287910faa2f840cd838112ea0c241f1875310d221b44358fd7117e1b3c2a685751aee21dc5d7829711f923662448de511b231846f3c1cd0c0e0f6c3cb83e9057e49840a8883091b3014c68688d91943084c65b48d980a612246f28dad001a236453388551942128460e4ca180a61f545aa805309123794533885502ca003446c87d30ef235c46504a6791aa299c07e830118ba045c1d780d70be2122c8f64d9181ee04146f38d3e91b30fa44b189a70f2e0f6c0e692611062364446c4e279e8a3c9a70bd52f1af735ec4584e11aa5e2f6a6ffc309053248e26f2c48900a61f4c00685d7254237f46ff8e11235a1d0c5998c9b0af6083c3fb8b15161a2bf4573875303363c9c3fc892d1bc938462eb8c9b1bfe003402984891bfa4a843e9820f162a2b745798e1115fa1d4c0cd897507020c24434886d1fae22fc3678f270a9a2c342ba91a71aee0ec447e8ae69c23083c58a85dd25421f4c23b8e110d1a0e443bc8e0115ce13ec1f286d513ba109c26887fd125e1f143a487889c23083c5654e018d1a0e4437f870118921aec12087830e520b3ca6b4dff801a083c5874dfd841e2c126f6c3092a912cce1ea873725ee0e3418586bb0d5e51cc1208b328913014c3e9820f04261224361860b18ce500c5068af303222c3416b816513ba0fdc69dc4051ca9122602985d90426083c2ca800d0bae2c1465b89a707ae0374ab689f922fa07dc42a8d0d0af6056c28187f71bfa3e6c6508c1d17fe1e3c9438c7b080a22bc69d8e1509122312650c5030b2a1f545d78bfd1bda10146504dfd81ba37de6d48d1c98f71c84a9749f987ae03744fc8c7a84d70fa41eb826a9bdb1f5444f886712ea2f846db80f70daa34fa6f3c6d5175d20ce1e883e9071a0c2c90394b1069e4f749ed8349048220ca4d3c9a71829379636a8fec98db1f343ee8c6d0d763d32632c3d701ba379a56cd5bd15b126de3e687dd0f9317e4301857b2aae319439487c90db601f23e5c7e10dbe1f2c9e993e2920b17541f893b1214d1c6e3f0932520dd014e10980530b2a00342eb820f136e24143ef8c9b161e16fc38d85de936f014c853800d136e37942df80f70b2a37b238dc8d1113e16fca5787dd15ce4c6c07a86cf08ee138469f84d101ee109c8358b0904ee13ec38d4d6dabea2c4a4dbc0530f3200346b68df707e21754815943b136e40ac2ea83f1001a4eb4b114df7801a014c6fb943907a2037431981f69adb014c0068df707ae35b44b18a4307e217543ef860d14c220dc52d4d6d87ae014c00680dd2ada07dc635902b1ada18cc6fdc14f007a33dc0a486bf0d661bcc374852c9bef083c2ca8b0f214e16fc07b8ded89c2272e2ef88d1113e272c69f4de7a056429c5b280db03ed35b606e83d7205655b45b28d6c9b63083c49d83e115cd364e245902a9ab30a946c94c7ba87245f40fb857b14ab05cc6548df0945f04143fb88d510ae15ec2c281af12ee17424fcc0dd07ae50e478081f711aa16040b980c926b927061dd83b106a125be4b7935c906727e4862405380a620cc481c21314c520ce10988328ef30e4412f8c3f0ef245c44b794d89067014c481883318c235246ac4903801a014c95089031065064e7f294ed0325240e00689630426240a135c29f04d6299435f826304b2508a481c60b14c2240c52189c31bc628f2481c59512220f245268d491bc628f413585df0d4a4baa135c29f07d20f5c79986ab01a209ac1e082f102122702419c0532b1d146646888d3124e246c8cf8a2f246229521d1c753241d0afe0828db680a700341d18c7b2542165427085df11a6225415f80531e7e02d44814053983a102c5c683d701ba55b48be81f700a615ec6f8943902e632a215fc3e90a3230743cb83db24fa20c479f92611066364415f451991aa102c5c683d701ba55b46db81f7182203f425e8519179131ee00683a31bce4a842ca8c7b020a1fdc42b8db70af62d948be880309c2177c46888d3124e246c8cf872298f700341d18de7254216546d88ded24fa3cfc35280b518f537b66f683d701ba45f40fb857b1be2040407e84bd1bc62e744888b9a9be308146f7d2f5027d36c61d183e91bde1e5c1ed81cd23c236c26f7c3a3001a4a846f68db701fa23541f483d701ba55b48be81f70af612f41038fe5035e) (ReplayFast.packedGroup 6 0x732733c76118350aa63ee82a89ca313ccad04e4d9aee24aa724c0931e35391e3a98975122221b43e988bf234e3c9c6064e4389ba135a720c1af019d38f627984b693c7278c03e4e379fe6491425d447d896e12e420c847d004538b61cb89368a3b0f6c2dc923d0a39385e7f688a50181384643a8899052e3c142cd4dff98a64a6a6f7c57b008a4be493d87ae9bcf46b42bd87f6926f0c1c1d283d5126e1ec26f2c4770daa35a26d8c6d51679364611681dc96671f9c5994d7586160e2c46a81a5253a0fa413980fd012605bc0ed4d718fce1162246c4770f22168c0f381690a0627a443c8817115622848ca84d7091a14824b4c3e904e5244e049838f122511661c9911712d253a20cfc5b907b607ec79f89610106067a18ec7cd0fba116404086bb063a04c2673c29f19cd1a4e06e8ca90d26068c68b4d6f82f207e26b4c7910a0646ac7f6419f8726067c0f14d61834e078a6a6c8212329339e42b82ff07da04140ce81a31b8e04546234c9f911e0e6404a8f16988f024c09f416f82de05fc01147e997120314588431d863a43022acc5c5229d0d860ad91ba84472aa45518c2f14021c6c55687910446172c3f487eb155616849518a9b0fda400c8c891991542031c552857d09da101453c81e7017a0f3c23b85c90b36310c449889d1132249c44f882112420d842ac81f1232a2a3c367851b152e4f4448747e98446172c38d8aad0f2228045518a89017e1fa453c81e70b460f2c3f6900323222a844168aa509da2aac20286a9093211dc2e4889d22fe310c410851b03e11fa62d687e907d61f4c8cc49f18b5a311a111c71b155a1e445008aa312c6171c11187eb155616842e787ed200646445508aa509da140c202847713e2327c53c49f19ec2003c05a8a8f0b363fa4a94422392c628045518a89017e259455586a90b9e0fac3e9900323222a8455293eb1126227444f884913e22a3c43880f70445332e3fc8550803b00742924c6d88ee230c44c883e985f47745544befa86e48c24f4c5c524e5166e2cd847709be27a25e6d52923160b923aec6df260a1d749c340c18b8a11dc26f8656816f07c406080b7282e0e8c2684a5580361e9a10dc5d3043527e60d88016838f079c8cb8503038d15661f185c909a23fb43e2842512c61d242ac49e387ce097c1c882412a11274e218855893171a1435f87008c43188421a48d987a64d140b988cb8be207f244bc47701f6138c2e292489007158c4fc46978ce228aa330c33d2971188633b86208c5729e45528169152d18863308f6705e90fae6b48aa2855348d435d89a10b721f341ed879907d6188463682a88c0b1a141cb823b2839055e02981570c5510ae99288f72795055e0ab842b01720034383822787a61e641f885d518ca40aca1d90a726de2d941138605097a0bac07a8ce726cd18ae1098a5882af055c38d80b882af02e402981570fbe1a5a0abc42b01721e64029800d07e21754383902b214e50ec5b281bb0c66055c40185b3169233d407a8ff726cd08c631582309007300c6038bbf106e30023f9d02b11aa429c0d785f11ac232a2310c7dd0f9a262c216c5fd085914b60af8161179510b636d852c88574eb405c43a3885610b43f940b980a6302405c87070746176c31043a38172165c3838053001a30bc61482130bb64d5cad58bcd14ce24445f742bfa33e066c1d140b98172014c60440b9857e1f4c3838053001a34442dc83db0f66300c2fc8715235a291405c8bbf1802379ca978bd912ea21bc45a42bf80a6302415f87070c435044006805318061f9c30580b91bce2f644888bbe857f014c604870700a600342e1880304264d5c6018c0714b230044fc8b83079a0afca3f8bd8857f0c2c1c682bf11aa24ac4e98620857f0afc3e4480380a600341098c03177e24445ec8c0714b220dc5338c008f93470c5d3470780a61a5e1078b0a8a9b0a9401141f38f9a1f22029c0530fa600340f987990baa03d498d86cf0e921a5c3ef820f0bb2429c8158b0f01ee33d40cc8d3f11461fe497f854d161a14046a6469783e6014c3e9931b0e9203d436b86cf27c217541f887990b2a003410790a7205650ec07b8cf503324eac142871b1b762d249b78b65029e05543838c650b660bac30283c107861a5c69f88a310d61fe497f8ba917b6278c5e0470795fa34fc451886b1b622bcca008aca8d2f2eac5c38c1517862f7460583e105321a5a29fc42717ad0aa629686db22ba14fc0988a652176332c1544489891e1e020f9c0531bca07cca088ca1001a014c2448de503e650444d38dad07a64a842ca935710aa140c3838803183a1e3c3548897020a1fdc42b857b26de11dc270934503fa174497a80b500de051c89089f51ae9225e00680531bca07cca08870710062ec40068053091237940f99411134e1c1c4018be3033636b460e86a926ae2154950847709c2225c2bd88d9016a45fc38a88ca91b30f4c6b08a5503ed232e0cd87d30bae4aa444988b71e4e34743a4868d1195225e2708477183a1aa41e6878f26ae215428183d30b2a4d140fe818502e602d42f88ca922420e9c7164803934e4d5c42a8503254216543c887d517c2066c1f1875325fe22e445e88c10ff21ff4437892d1fda1b3c23b8d910daa21e45d783a729160bd2383c053091237940f994110fa6175c4018d1c8c430f4ca5887070c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18403684709de7170c0ab835b04264d5c2048a5b0a060afc52683e9071a3bca77ac21314193bceac292909db7079c2cc8edb0fa63bb43a191ad25ee16d4352800d01722a8c9508aa7155a2a94a0185030f222a244b8c0c509c225c2776c20f1b4d3b6e2cc85c11db63bcc55691c3126222cca078eec9de7503c0ab4edb8b8216641078aad238624c44598edb1ddb484c5514edb9d8e083c55583cf0b322ab48e1892b12361e9438a87a70d4a3b6c54491e515013b6e8e18931116624bc42886d507ca170414c8edb09ca2a845408397012e39443488edd81ee09441734edb8b32177a1b0c5af1252103c9d4858906c214f2769d19f15353b3648d89aa9d931f4c5ae4ec784225632762c73d10653b0e06f84c70c663b0601e81489d7b0f746134eb7a056429c07e844d011606741f885d5287625b6067896c9d6b4d249544693927e45f44b3816d0afe1a4a756c4f701c249fc4c645f5820203f49e7822d0bea32a2754c0e10d8a570c519424587e21754122430f81ae0f4418747f3811a0522113c7f3044d0916853902b287603f40b7844d064a0e64122430d835e0c3235ec4f7064a1f8434286bd0e013a8e27d809528093a6607083d10d8a08fa74bc2a11eb93a562898ca886eb0f4436291cf06ea0edc150821a93f703f4080816f06a63a540678137033a076a41dc9fb10762c7a749c4f72ad5184e0678144898b170c53f83d326ae4c246148dd91565035e1cc861328123c5c04990d681973c8492780d701961312422c84502fe3a4a74ac4f724fe528a749c845034e022c0ee4e8d8e0e36d405c4e8980763fc2741d3fd1fbd2cae3a9919f230e4bfa28ad02b033a429c26785d50f3216dc65284a70162163c28a87858c020c92314c3d107320fa4185862927b64f74120475b8eb6532a187c3990e7a2cac8ec87850f160c3ca604e7f82f6493c9a280e301a215ec2268205297e076a529ca73233e294a718d01903c92d762da91ac931b13dc07086c516ba28ca021d00500862632613c79907e203d498d90a7184e40aa079c147027e13dc079431b8b4a1e3c1e280c51c6248c448c892310ea1ffc18d4e7589ee037c0a24e6f81260694127c1db02da05e465541518ef20e441f480931e2a0694912858703b60124655824f0bfe0542736c7e10dbe1bfa733c4f701be49fa727c1e5255a1e2a71bc4fb08e1324e2d78c928a8f151c21680ce9c631aa40628ffb2461007e00f8e4e9c5b13dcab44d43a48a45bc37c4d3ba00e38da617c39303c106a622d81a892a70fa44a94c2d875e0562613c2eb2ac1307e7188dd4870b012c20f41f3870a58040f94bb58aea461c7f6437581b24da2013c02706e9197e32f807c83e70e14a0181f2831b001c0c6472f8e5e163a0f9c1f3037a0e1436187e7122a182c16b819107ee2f146028c0d17f6540469d41f3870a58040f949ad876e0eec1c7837491ff22542cd423f85960b3411f83b70542113410382030b0604040b78d4283e70e1461786c303e61f9c4d282d70bf215f447f8bad17be30145fd86d51c2e37fc60948ff870a1f9c2fc857b1e2a30ba0f9c3850f3e306c47f81f2908b4a6c8798ca8898b11342be857b040e08141da8101195213140ac4385870a503c5c48c05176a26b43f3838507aa469c6138c0d018a0f2c0f38c1f07c61e443f38385235a16442bd873702c207c440b881d108a1fdc5d6829910ea38b45a945758b8e15d2613c38528222c4260fc38516662f7a5dac9ad0fce0e148d6857b07aa469c5998737185e1c4c1cc946517be0f8c3fb85c91cce309c6168c1f23662ed2733cc1317f62eb46d8c6d51c2d26b61c2843b1835123625e9260870b2e245e287e7070a0f14246922f234e0c143358459075a0ec460d89ad175a0a645888c1317be079c6d849ad935a371a723c3c5053236c2246c7e7091a1b0427b945b16a533861c98272891b0e141e287e7181a30142468bdf0612399c60d8ce10f220f8c3f48b11103e46540b482970532206c5d6886107da391c6e34e67870a52bc47b90a7205603f4226808b2a2a2d4a246c19f05fe4a7478a92a3276a2c445d680f70b7a304c60d86d50919391e346839b244a08a419987150f1539062da87e70d821ebc394923b075a1b1c3e6828528b201f2670c3850a3a48945a944a5abe603cc11693f281ff03fc955442d862205c48f6438597122f142528385078a2aa45ef8b1102be10b460683050cd6581c6098c1b180a25d4a158e6c885b1f9c0f3830907020f147208c1b0f220f8c7138c1304ba2eb414c8875103e2174602842d19c139063f394af0cde4c6c8158bad18261d240cc83e10b8a48047934e278b8e25d43a9819b1c4d357e35786bb026225cc28844a5a4fa30bc3f385b9070a1e5c3ef8d5f1e7e20c425281530b7a2f141ed8bdf1836304c0cd8e4699231f9c2da86c109ee1b1c64887ae931313dc72049018fce0f9c88b91a70d5e1aec4c483b1048240fc480442d8b6a1b04aa24385870a2d4a18ec7dd0f9a10b418e43859cce0e12735c25f020a204c46a885722e206bc1528023011a04fc0a380452581399e12f87e707221a34a6b878a870b39ac73387e71c0213dc27d8c2f25462e245e28bad162230145fd8c13078a057c36a80c1070a39b223ec0cf08f939061f488d5040639040a24e6d96221fa42d181f09cd714741c8868d26b6) (ReplayFast.packedGroup 6 0x12be1468c3d2ac50d1606b8344882301ac94843459486084c54b42218ac242a49b340d781ae08841cc83250fc2293a110c0d70442089c19293ad0fc24c6c3028a80844f19bc11386bd0e0d0afe3438410847708ec3a2423f815e008a110c71b01af0afc06b822083df139458440d7908a4a8426281e70b32035c60b81ef0fa61f9c60e823f193e302460884e108ee140c2ef888511a508fe42284f7047e13945ff80950d1611c47a8882f16ad08fe4228e990b324a841cc8f470bbe1c54469891b25ca1a944fd8e9316ad07be06b8845182e13142cc81e725420e646ba830f1822140c11f8b8d1d32500c6048c1d08ee1e3c46289e9115e224c0f78bff09f612fa0f7c4050b3607bc290423f982e0c3c60885030b32079c9508399047e307439b940f25ee46b4a328c090d4a12bc5ff8331018a11dc2028d3d224108fe60b830f1822140c2cc81e725421e3c11f84dd09ee302406284770d52448211fc399068a1cb411f44bf812a1a2c238835f83c610f43c4423f847e2d5c417945b059e1bfa1a2c23f0f06408c37f423f8d1a2d5a06bc4c50b32079c42292a11aea08fc06b87d30faa0c3c1a28e992806344442a8de517c10d163e987910b32079c1cc86d5068a1cdca0792f728ca1a941af8bdb16f62f645eb8503018a31b21afc35f1802385c5fb435f9fda24b43fc8d69234211dc5fa43458daa1f541f287910b32079c42a8dad17c257542818d6905321d4c7f6892b125a24bc3f787f910a24bfc2a4835f09960b9a06bc23f098a21149508d7509821f9c06b8e99193e0d1206bc5990732035c8e1892b125a24c448d87f9116612fc5ed8b7b17c212444d485df0e921c5427293d917ad12fe8e1892d0ff224ac48d87530922303c25f8b4e898308fc2628845254235d418784c11d320d1636a91c3125624b43fc87230ea62f6c5ec850306891c8e2cc8491180213843df44c187ca16646ba86d5238624ac497893110a222cc3918bdb16f6140c14c92af0bbe13041738251105e2d12391d1c3125a1fe4495891b073235d43a98491169e12fc049882f0d1a303c7a78e37281e356c5fb44bf970a4b9478c888b0d4a1c543b58c00892316640f38503092224f211fc3e50f2213140f38845073208fc3e987d5061e30546058737281e500c97b946518062e1c3528bf9018a11dc1e58299097e20fa11fc845098a16648e1892b1032225448d87230fce30541e792e51e321a9438a893707a23a6464f8c03047e302c27084770696327249bc84507322e1c4458b5118061dae4fd8e928e47470c49888b3098a166442292a107321c8c74c921318051c8e5a880930d1a393c91244c59aea032c57e80cb108a2c3c58a83990daa3fb449687f9098a1f4c582830f0e6e2c34a3291a1161113160658845161e2c5436a8fed125a1fe4495891b0ea60e6426287e716261c8c74c8b0b193e138449e8b0c8e47165c0658add079a26a44458acb0f4e1c545858e930d4a27ea262cb15161e1d4c950830f161a164c49e85031b021246248854884430afc11084c50422298a110c2bf0442131225fc893113a21d44248936844308843919403097d1c8e39189630fa60e641088cb70daa3b2439b8b3314b251945268e1714ad1c8e38984bf842232da110c72312c60884a01821114c2470c495891b25ca3c64352871523ca287a110c5c3073216641088a31238624ac496893112361fe4459876b0fce29846ca92e5135229643528715097e296c1108a57133f13942ef44bf8b8616640f685030bbe4abc27284bf2b525294ab9476b8b860e642cc81ed0bbe3524272940f2b5229844cf94648e470e640f681c30e2608445308a31238624ac48d92e5111626a43528a590e2a287c64093fb252a4a6c6b095e71fe2026489293e918a5131626287d307321c8c5068b050e6e503c3a1946516162c34a018b092b6e2b7407895bf080a02fc70247238732499c8688e7f196e34446d68723271e3072391d2671b5a4344a968d1086eb0dd42ef44c5898a2c545068723038618a45878afd233e24bc3fe876b2a522c2a3b5c62915fa467c49787fd0ea61b5427480fb127a2164586876b16111c8e9498adc898b0e6493390d11cfe13145318d551839131622b92a121a20e649338e7f08ae0d6c0bd93450af63c541ba83d31dfe4344ae384099a92177a1bac8d111a6249c48d919f0e462f6215fcedb08120afc53c8aad16c20afc53c8c5115462ab44018a890816504426242bf8172314415f940f16090afe05c940f0172314458985970172314458a85c309ee0dd415f8b0d0e7a16bc8e1892b1262246c45985df09ca2c2420789ab2c2a12d41e680e115b90afe6288b0f09ee2c542e18503057e2bf41f4830b071a470c49888b30bbe1394584868b18d22b741e891cf01c21b1441993dd27b63504865872d1a0931a62728b09238624bc42886d507ca0a6456580971ca23b7414943758172314458a8c5118d2165c2e191c3125624c448d88b306ea177c56e84e513522c2438a8acb0d160e5c04b87871ca24c2c14944099db6102463b8a79155a2d86a088b6098ef3b6c20487d301722d7476d8ca10813102463b941114f131de0ab940f0813102453c8aad140231dc500890381d24a4c544440982ae240c2e18ef51de6174ca3a95b10426470c49888b30812177c0db8a1f09ba1394102868d14ae)) (q (ReplayFast.packedGroup 6 0x41442b83ed16ca4dbc0798d8700c64bd427d8a8681430c643db80d704ba215c082898909ee051c97a8063028a00ec37d873d26a2062c0bb80a08df7314418c87b701ae09743fb858510ae13dc0828989028e4bd40a283ed0ce215ec65080971b8e1bec1d88c7706aa4ba464e4ca18632035c42b8105028e018c0a2803b07da2a1e05083971b2e23f431dc9c10c75238e06788e28f6f1edc1cc831901ae215c0ce81a305fe041451283ed03ca05fc0b78a8704dd327e1ff86a28f6f1edc868924f1e4215ec1cc831901ae0fb4636c209203212423dbc31901ae185c99287b68c2f1cf49d393fb0c2d25361088b0c8f6f0c6406b83ed252a25345cd896307321d14ac8919f0ea624b43fc8c6d25fe0664101810702121eda636c4e914b51d162df87452b2131a69238c2189024eca5f8c20718d231b25cdca6304222c521a8c8d111a6249c48d919f06a12b6e2748dce91ff23fc46947b38fc249aa1f9c3d50fce1cdc3d9857d0f621e0c9cc83f2953f3d44a0246fd8dbe1f8437e41e189f6078254ec06929352a1e15283492449289642b81a3033a0bfc08283ed0116024c1374491820e0424248494d861606941c59449253a041c3dbc16f03bd18eea0082f10c7609ec396835289d7030c274919f09d518e65f8919f1871185e1f693e5262e2532259c7b30de61eda1b9cadb16010d3e6108aa284e31cdc5b383d507ce0c2c1c6834f110e18e4138838d06161cdc1ea89e3272d0d4654e8a8724622a7a19bc2eb0c2d06ce2db8fff0ba1062e1f6873d072e0e340828a25031613dc0d99357291e4dbcac592f501e508ee2d796132c2a0cdc2594177820a365c34687790e7a0fb49b7867104760bc403781bb02ee4d5c1ab835304f603ca11dc73d076208ec1a8903f25ea0dcc14943378a1a04aa112c5990b2a29ea0d9c5af066e0d0c11290d7036614f20c5c5af0832062c5b294a90a7928965cd8a24993b435c2594c818fce379a0a1c88d028523f639d872d07fe096447e444988923b8263bc73b0e5a1dec3be82590dfd31b610182071fe24812634d205008e351261ec3ed291e080a37dd48f07621bea512c10507da51a40db81b10416033c5e34239811a08e2510cc5b0f111d0687683528e633b4c556454d87da0a7c9a083d11b56242a137c54d290d026e36e826e80cb019404d423b877608ec1ff46fb96ca525c338c3bb0ce119762eb84e9144a288208cc4f707aa1b04a3787410e62096435a82f50df6197408c43fd820a0fb414f83d1121603849bf83fc844301c41104bc7854a3d725cdc50b1ea92dce1f683fb251a0d9ca53820a96c312f40fb4a7f8c0217f43b64a4f8b2e166453f4a09872e363a4fdc2fd1fe926a62e184e51acd25c6346878a929f1bf437f89378cf604aa462cf4f1a5d0786345809508e21e2421e81e0908b1a3441fcd390dfd1dae27b80e10ed63aa23dfc157154d1dae04a8a088c0b1a2c71b449182de0792231d4031665089e2748a3c81af035c1138605173621140658ae71756079c2cc85bf048a2ec43c884630fa61f541878baf1752503ca0192f70a062e9c5b586a512e1118e6ba8b9d108a2eac0658ae70b3209145d887530b7e0e648cf892d12621fe445984910bbe2ea4272818308c62e923a2c303233d181606b8227173628f41cc87451cfe18123a2ca3d16d618143a28bb10b8628f43b58ba709de499c5d787d5093d1d169df87448f0b467c3a9892d0ff2124211fd511047d1dae8688745947a18161088ae6844f18143a280d71736089c54747458c0a035c5cd8a8f017231441078ae68c0b035c1a2ca3d04262a3a06dc26700ad035e302834501b6035c75b902b214e03f4226808b033203dc2ea83f12876133c11087e126460c9498d86cf0d0a2f0c5df87491c6e16fc69f8bbd0e47228c2138cca8c0b035c30280db0d7a0d12302ca9700a62efa1e5c4f71d85036e06b80db17920f2c1a287d31a1a1c8c5df860517861b5423b8745177a030470b88a11776067c22c8af31782140c9574745812a1a2c27d888905ae11c481086bb0c4918161a280d70c091c8e27b86c128b62cfa1e5c34501b6035c1e58ead17922efc2e08de2899700440038083020203ca1e5c0db01ae2f245b980d7068a132c57985990b860f2c6ec8bbe8d6335fc94d43cb81ae0d142658af30796079c14c83e50b861e4436a87c312561fbc183860517861ac45dd83e9034a0e4c72482728d63132c57983cb0f220f9414c81e70b8613dc36a87c312561fbc183892d0ff21d4c2488b3f178217d47494605834e4a8c94d81011a4220bc59f44cb8b86194c6f18bbe81b7035c54b80b901b6132c68640db868a035c54b80b901b62f220baca6708b605d410194270281036e27b8a97238624ac48d820f15e64c2493284c701be16dc1d683c3178e165c3d386a5240a253c35882070096036a265c467098b083c579434581ae290c06b860509960d143918d0d0c161312302c0d7068a132c3028723898a17541f887990d0f259c1eb84071e2a520c65f81f707821e148af46058996035c5e484c501d226c45df44cb8996035c52144cb81ae13141a284cb01ae2dcc30287df178e14549c78bbe8c0b2dcc5e48d0d08ce54b45df44cb81ae1314265834501ae1f7c5e38b7311f214545df44cb81ae2f249498b72898b084457944c1a7fa587225fc4271dbd) (q (ReplayFast.packedGroup 6 0xc241f087db26361d2497f88b91b0654aa0dfc07102d7133c01c8b1d161e17048158199214e03dc58580eb89c211dc2ef88d1113e22dc26b93f525fd01c601c807101d630446008c0b2536096c07b8461175103ae0388039163a304460085bf09c2359c2ef8ba911a20bfc4938d9a80e300e458e807101d606fc2e181eb02d64a7495180f7180611845d5416b80c607a40f3816b04e22e1c3588b6a84e3337c2e181e7232e205c41089270f8226d43a485c30f2209a498c8501202105ae5ec8b8302d62e9a0f5c06303d2096c6018b87232e138440c88d30bbd07a606b825b178506fe0758c1725464a6c12d81a702022d5c0498d212a2903ae07581e900c606fc3c885bf03d609c46b3833107d20f940f48063037e1e440f391c309c224ac5c188192a56465418380b51b523382138c5bf1ace16fc270878517b107ae5d381c716d507a603181bf0f2216fc42b82ff03322cac5ec81c716f506fe2df80d705fe1e145dd40eb8a0616fc2a081e700c630245c68bc9232e24940b488171036206460e88af11a607a42ef848510fa1f9c6c1407180722c7407581eb253a4a8c07b8071164e2c7c2308aec80e34a7407b8f150b7a06940318071037e09c41a7846116150d3e2708aea84e31e441ac85df1012234449e874b1ace227c5758aef0ca211dc4f487e7084e017466b41bf9646138423b85df11a2227c0df8425084e3a8c58d41eb80722c7407581eb04e217041a78b011bb22b921a7c5c111da337c2ef88d111a6249c48d87c11616359c3a48ad915da069c2af87e71e9e23ca138c1eb164e4a6c0d381011a4220bc56b41eb8b7e2c546df8931116623b42ef40eb80722c7412d8a25020a0bfc2e080eb163e13840a3813f09f602d42ef88ff163103ae2e08b1d028e04fc26e84fb016a177c46888d3124e2254075919f1602166c57f40eb9646166c58d407195ea035c57d825b05fe2bdc6e98af08073340401c80eb0422296c01c80eb042201c42678a5d00c6140c0f58a4314c205a4017416b9aee263a038c0eb042200e452d80eb007201c410881e700c62e6c6778a31148657545308791123205a4017850312c64a8c12d8a4d19be35e451e40718422018c2da86c1173628c4521816b147a470c2e181e7125601c46bb85032b224a8c4b1416b8b8616d41f6825b14ba1e14ac8929d034a05aa075c0eb099e00e40f5806304570f743f08c2683d70fc481585d50f3216d4a5789bf20f6245a075c03901d6062e4a68a1282ef13a440440eb80722e6c0758963252a0f7c1d681a72536018c57985c3281a2c4c90887211012246448f84dd124e22bc3e0874920221da4676928b0a02147c291840302b610cc25a40eb80c600e45798b9b0b86140c0bb8f15253a06942bd858503162c4c40492110e4200bc26e891f02b622bc28f8403096a02a4075803b185d062e01c81771e2a16142bd83e9034a4a74360818b17e24ff42788ff1251e3c4caff418b82ee3c542bd83e9034a4a74360816b97e2137449e874902d505de3a2959109ba467c3a9892b125a246c3fc92ff0332062c06b921116261b040bb8bf08317137403183ed17e21a943608d510f4e13a450b416b87262e7c938837b06f23cdc13683af0d6a01f439993f8825f069472481e304e6022c1888caa80e305a44958931103222b495788b3232a148423a85df016a100c26e84b480733adc038803901ae062c0f5806307ba13dc097816b02a22d3a0b5d2a302d205ac8e1892b1032246c8ca9211016a49fc5aa416b983a00d460b412f83ce035c0978c1102d6263a097c0d71a2a079c115812f03ce035c8e1892b123635dc9088be0845730745f18b8d0f1e48441f08309132507ae06b8baf1752484449187ff232a02d427b927f1669062e01c807101ae2c345898ae72422246475b892723862c52097c80d171500e603880391c82018c27b86c103163c5446a9205025e35120f4cc1129be305a0c5c6c109ee170406b85b503d207ac0c5822b16f62e1c3c28b848457079c8e1892b103235dc5ee816b232a140c05a89f3255d07ae36084f716ae1f9ca2d41e98b822ec45ce8ba90f0a2eac0c5d29502ef0eb4a06416b970a35dc5ed40399c8201c403180391e2a23542c284f70d824814ad7812f819e3fcc18883e9244a338201cc5c100e2035c08681bd09ee2c3456e896b042a2bf458a8ae70532470c36a8823104a0f8c495892f100e35dc42887fd159615dc0f481eb01263a4c93f80f7016a0b9c4bf91c109b6094c32381ef084a0014347846d045605ac20180388233024caaa406380c616642c98595025e04640ab8a7b26ae2ac208cc17726ae018c2cc859716260c6409780d70142041408c4177825e018c6808c51014104be18c80d70c2e018c2c88f211a0101c65128857020a068c0ce88e280c71edc031958f0142055c54480710fbe0faa038c0630f6e028400689630632035c0ab8a892b1e4d5c038827107d50286ac793570632035c1b881b316e616f42ea81092522258c038821314c62934a3f8a5a80e328045568a9b15b62a92031c3190f6e035c3fb857b020a215c050800d02ae018c1e98a2f03f6236497a809b153a01c40a388fd0dda1bac27d812f0e4a1e2c1cb8a8280c70c643db80d7014200340ab8063166605dc5518a89155603144cb834e82ef0c6406b800d00c61de40ab8a7680c7) (ReplayFast.packedGroup 6 0x24ac2df8d770aee079c0f78b090daa195a219c4210036018c01c80d7009e0c4427b8b9d0792165c8cf892b1262246c45989ab0b7e267c5d244218036018c02783110072035c210843309ee2f8c0f385bf0792165c3c7830907c22e3414c952b10ea234c48c89ab133e2ffa219c6531629108600d80391761013e2d78f15253a23540d289130b0a03f42a3842d1a76008c116808b009d065e33281968623194c00d803901ae09c418884f706e2307460a817982f22f821b8d29525360ed42fa4179971605e4589431180722eba138d6070035076e2858dfe82f3079c72340398fee215c81e858303460674649401b8072006c017817904e2076c60042718fbe303a0edc40b170905e60ed8039003600bc8158199214e03dc26787df02f2258c13880d70b7e164c27480eb06e109c601c801b099e05e44b1902b005e066485380f70b2609c20bcc0390036133c188902b033a429c6548179011607941cd8b50862316fc01c801b205606748538ca901160fc42ea943b0be2076c06b8593005e066407b87df01d60c441b8c809180d0c4626e814883b74c9400d402f8ca6136c28a401b86e2006c0ed802f06210dc60178c10803700bc00d8a5a86232ea49498b8483b70dc4274802f0072136c00d825b12c6018c0618c2903b6108418883c9037e10cc2e085de8867234446989271236467c3d38be90d522df2210c371003600bc01c80630186096c4b184db09d230a42e081bf060618e21b8c01b005e00e426d80630186076c12d8963146e29a4538888b1232249c0df8a52862329245bb8bcb278e2f4a0edca7318722e5c9e38c2a8187136c1f6879724c216e421083db02da4e14152870c805f006c01c80c303b611ac188802f12c600e494d9295075a4e0c2be80f72546337c06b85c320221d243e0892b123648441b841cf801605e421981ce86e3018c1b88baf136233121b8ca4108c229b2017c65d01ae00bc32383e919f22324275431186e200e400d81db120e4a6c4b1926102b6030c27485030b86164c18843718072006c0ed89072536258c94e926102b611ac06185030b260dc4275cbe5233e28ec4da446b83b6030c00d846b0072096c4b18593037e0dd62e18d4906e906fe78a81a5072606fc2bd81792a8e07e2017c50309d6146467c9211005e24640ad8927233e13845288617872654da28cc4eb0b86164c2ef880914da146449e8f15034a4a741c987490af6538c9c144eb80c628b4523840b149511ae01c801b04b6258c28181db0186170c2c9926125664a7c210894b02ee22ac456819903a6249c45b88d30a96177c21284dd08d613aa0edc01b0072018c2db84db03b64a6c94a9511075a07f44a4806100da4a541d681a7037a35842af839b245a1ddc75991731d7639cc6e092fb1d55076e30b80390186006c4b181db09b6197606b84e90b86164c404849483b7136c06b86470a062984017815b09ba136ca9d85b7212607ec06983ad089a080ca19806100da076ca02839b0cb9191e2e185931012359c520461788ce00e226dd53b02ee06744ef844c82ef0fb464b820702da101c2c18c2c8187006c01c817701864a6c12d8c0914c62e345d8890711f23072061c177003600e406189628623177c18888d283d74aa453740c38a0616fc2c980c30bbe234c456894b03d6202460e41eb80c62de45e7840b17a905de00d803900c617040bb84670b82035c60e880909d2298a0bbc6ef14c62f240bb8c1c837f3c540d28834803706fc5c28039037e07ac32984db1822006c600888b181d136e01c81bf00c61474242d225169d07ae0b58ba8837f00e40c5816b082a170432981eb170e164c0df8273971a37645c141eb807205ac06b841503d609cc2428c17101a3052242c41500c6102628e922516a109ce0b58415175507ae2c9803903161704329806303d609cc5f18dd917b109ce2c985c10ca609cc204919f125624c448d88b30bbe138466244099812102c60e42738a06164c2e0865324c23cfc0ad80b504e6467c1b8c92b062322b44a342739812138462b85de83d700e40c5816b173a00e40b586531762374c5d341bf96e22dbc6e98b68831705ac78a88d507d20e4c2bd8e6f04e60ebc18888ca82d71fdc42b81050af616140d1819d0be225dc6b78022825f06fc58a4071962a467c57e405d87d204ba01cc071007207ac038818b007301748158199214e03dc267807100722c740b5821104e229720b5c16b00b909c62df80eb14b1017602e8071031607ae1088a5a80bb01c402e8039163a08440318b9b1462290c52c85c3232e2064469840880bb01c402e8b9b141a06fe56e929315cd0176038825b12c600e458e80710b822c2c28180f11736283456e8d490f2202fc23b893d0bbe1d143a9874b11a24a740d2889f10fa03dc59b865100ba31c2038c039163a01c434090a7099e03f40df81eb180240ac0ce93b504e10d3e14c83e1063509c606b83c703ce40ac0cc90a701ee17543cc8063170a2ea45ed80c505320c241f0831b181e1f743e68c2701ea4c6c24086cf0e92491c69f858f1142228c3d688192a5621ac0f88d99064e0d8a0f5cb0d037f01c485380f70d02133c01c8b1d037e07ac60180d7170e465c4928817182a227c69f87dd26c107ae340902b214e066407b85bf01d64ed481580d702d2140c01781e703322f645c18ba7180e)))) (q (q (ReplayFast.packedGroup 6 0x2c6c6b38ae88c73170400d86c307b21f9c3d887291f3e555cb008b1d2806269425f82a300fa19ec38086f909ba1b3c5738ad707ca20aa1efc5c107bd104e34584128c5f4cac73f4617801a1efa23ec5af08f917d61dd866088574eb421543b98d2631921d0c3a1077108c6008823084e3165413841b3a6ae06ca2f5c1bd1d19164e4c68e2c8a8f167463d45058a0a088a112c4eb044914be17f8d748a231d6428845199a36088a28ac2ab003513ce18c80d68907035474b40b9837a02e20abc1bd02ad014e241805289d706f438342ed85da351a25fc3d92a1509861eb8260891f0f4463a447b83623372118c01912ed00ce019823088d7339c06b44599a560a52219d27f0c4e55aa12bc257085b55ec1598df484af3a0412b8eb0885305a401a4425812a1a2c4a88ff3244a2cfa210c17d0a160c6c81d4419812a13ec3458e3720be05021efc4e510110dd62d88735222e14e43528b8e832b065493f437389ca12fa1b8c6df1cda1f8437e862f18c509c62e09212832b48943468d64825f1f9c70040398a5e065200dc12f07e2175401c801b04e228d401c812f06ea018c1ee827100360dcca88837113b10dd6097866b00350dce853812e86e30fc43cc86751fba4c8a169c3250fc22dd2138d325025d065e0d294c2825f09c400d81970072258c2f5821104b604ba138c371007235241b8801b032e00e44b185d3034e40743a4850b0ab6109413885c3253603dc94a825b07be1f0449787fd09b21b543288a3e84e300e41b8819712c6006c2f5827106e6084416943738072065c4b1830500350dc600d8197007207ac4b14271832e00e400d8a5d0bd62e6a0f5c1a70b5e142c2e98cd508f623d20cbc1eb032e09c400d817d245e00e430b957d06e90c6e0be85b3201e14dc39c937083d72e340cb801b245e09c40f58c09278e30720f5c271032e006c93b80b5245e00e451c8a6f1ad629d449086a9113207aa138c01b194a065e18d821104e2065c270803914b10c6e13884e90072065c13884e1142109c618d827100720d3e1088a3086372b74138c271042200e40cb801b17362964062831b14c2265c6ca431ba22e1f9c35284591b3e36148cf42738422290a138c197003609c41398b13278e2c2a139d1170fce1a9422c8b0b00e202fc6c242718072065c00d8a11143209c450b888b1232249c8cf831b0852282a138c0392ba2006c3f384590e89065e0cb84e90072065c5cd821104e2006c2d78039069e06941c98f150b0609cc097434f8b2e1d12138c01b2c0e0844589419784e200e45cd8197003600e427295a912ae0264ad3431ba33e282c0d28f150726160c139869a832f00e4ae885bf00362834530831b1e321c540cb8745034a10b464b8d6714790c6e2df91d085a72b8c59193c7165109ce0f18d31047509be10382030b060424083822d192607740ef9219001625f2097c12f141908ee64b817103bd08762c18208832f060420c853a807300e400d856b00c619ac1154039847608740cb8039003607bc2b5805d17d62dfc6be8b02847708ec0cb821d007201745ec8d7d16f508ee0cb826f043a00e400d879f0ad6017458383731232249c6df421d803607bc01c81970476087406b856b04e60b4c5c383e303ce035c601831b05322eaa169c1e7173230c41a78bb884e72b8441d8aec8477087406b81970476467c495891b06120f8c16992310072165c5b585bf04e50b4e0cb878f01ae006c2b5803912360b4c0f38b832a562e9a169c79f1ada2c2a11dc21d01ae065c01c801b0ad62c540f38b8d18120d3c5d841efa536040407e822d034e2d8c0ed41978036065c02e81ef17c20c145ee41ef80ba065c5bd8039032e08ec16985bf003601740f78bd9018a2e741f28be10eaa445c3a486a51b0a1f02169c01b00ba15ac57e405d85fe017211dc19704760b4c02e8be2832f006c1b884211716065c5c3442186e210842e1843307c6006c24781e7043a11ac6bb892b0f821d24a628755182911ae5d592950a16076c639846b175d123e1b8801b0ad62c4c0cb8b0e88d70eb48d3443380c6035c12e8bc28843006c1b88c17060a30720cbc5d3252a069c285855b2022076c63987970b620eb40cb858e86e300e400d856b0b7e0dc42108add0b3209ca210c421233e24ac3c8801b0ad60dc416980d706120f84a9581e716261f9c6c04421971a006c2b5837105a6035c18483e100720f1414c842103ce16646048c1d018a1cd43f391170d4a4aa4449889d10ea2084424919d1b3110862b58b1486e308745b5823b043a00e48cf892b112a006c5738ba7175e0314188c8d7222d08ee11d826f174601761c9805c84df006c01c81ef87da1fdc42b810505fe07ba11dcbb1043b0d6401c801b07da1fdc42b810503df05ac512804f8b0615ec0d1819d028e04fc252800901fe09bc36e86d90dda1bac1cd848f0f1500e6031801b009e07bc10e8bdd0476194c031801b0072035c02783110f1e07bc10e8c17170e0c241f28b0f03ce264211dc01b043a07bc01c8baa843b076c279837083df018c00d804f0622165c01c80d70ca6108421981ef043a02544ab421d93522f5a0f7c4f707ca0f242cb878f0906018c184919f1256246c3d387a513561c5438f871903de11ac0f3821d0fde0a7435688fb0fe2190c11d8ff3244a2cba235c9a915bd07be8cf892f0ffa) (q (ReplayFast.packedGroup 6 0x26a45fb8da9169d05d698483ad098e037c0ba422b806a083c11883c9106e165c02184f7000208ac58a8b0d15ce26a414291c28463010c11883cb064200d2118c03500860c8406f8467046230745d7891117c2299cad889a917fa36a45aa4321841e0c7e02184f716261b043f3945b15950a1e93280428463010c08a822b806a083c0218b15020a24444c48afc828704141f684f712160a7c0708a330c86130c36e814305e1078636087e70e7d00d601a804309ee000406b8105028a2a5c0708062806b0c6402180351c821f840a0c0eb07963af208ac1051ce900d6021811509ee010c98483b1075a131c0ad80df0a8200040f0803504563d74101814125ea00f4245422b88b62a920f0d2651555045618c804309ee150400081e11a2a2aac3c7811507da04143fb8857028a26242c3867101c20f741e0829714f2079c5568a9b0e620c241f18932822b00040f08aab1a2a293c18c85bf151e08ac544811504610a164958ecd13b908c653c81e7155a2a6c7268730822b0a643c780010086262407b8a7903ce2ab41f291c30daa0452115c001008613dc07086c51466263407390f5029205146d49205050e4c3c654912501ee081c8658f87035e1b3c23a8aad1542144c27291c083c3010c27b80010d821f9ca2d8a80822b25fc49587ef1032246c3d387a505660c7a075c4f701c21b14519898d13ca052204dc881075502063f0898b0649010e0218001001a020434087f7020a215c2bd80eb1b6e45f45b280631fca498404d40eb8fee16f4340800102ae141455188cd0bbe234c40c811500c62a5c5528a79232e2a22040c04301ae02040f08001001a055c5538001001a13cc0f787df02ae2a8c8158199214e03dc00081570b82141411880eb157507be8538101205624fc06e83d7077237ec7f241e18002055c06b81e1001a07bc5498abf156e203456041ef8002035c0f081ef045603dc6db809a845700040ab8aa30002055c2e0822b04631384404849f151507be00084f3001a055c49f80dd22fa0f5c0ad857b03de37c407b8231156200d45594231845600d455e8461152108ae54a8461158507be0008c6b07d2081c7f281af009200f40258cf7029213ec37486f30de245ac77d87251dee3ae4715912b1d09078679f80b50002055c93e86a515460a140ab85c10a0a19ca040c0810002429c07b81571546003455385bf0a0a23344e540818002055c46681e0808707bc34081ef000200343fb83ed020a215c2bd8585008655b453382310ce2020404dc00102ae2aac551800102ae2a249188919124e1cc430b408187b6498444392f5022e051c04d80810965010e0008043022a055c5518aab08162a2208ac85703321fdc2de810507da055c000829f0a9a242c17886cf04a201bc08a81af152e055c556861715361d4c1848fd4822b045400b813f09f61ba440282ca8087215c08283ed000200340ab822b0086018c54b4043800200341f6810510ae08ac3fb857b0b060c64021832116ca4dbc6c380f30e6a445c967853c86430414480422b853e1b9434b41ef83de08ac000800d063b16cc3cc902b14ce429c2ea83f126de04045a48c5d22724c8a115c00109e6003485380fd063a08ac000800d2056088485383250fc21afc342898b05ae04ec09c89dd1aae0b2a18ec3f10baa1e642d8831d0f9a12045a441ef8002055c46681ef03c200042e08a67148a185c0ab8321156a2a342058ac28643055c28c83510bbd07be0f78001050b055c46641efaada07860008225001a055c55692a11ace2a3a0edcc490db60a1424440a787b21f9ca0186c30ea2180caab945b0e024084a5c867b140d000600d8ce70036090c0004039812a255485e81e0800313cc00d8ead00ba076c00d8001012a255434584fb02920fdc06c83f88003006c23580a70002022c3238331078e144c0f740018002006c2358513014e07b401c83208a27337c5d883e117c50c8619883c703df17042cc81e70bbe234446e8927113e0c842c940399bfe4a5494d85d303de18e42be85890a260eb41db810100720454a9e43218ca62ec460e8be317fe305c3c783090642030416f887e8ca717044da87c104d2470c3a98b9c8c8f37fc74a929a87ef051c0a480fd020203642268d9083b7006c3f385f90af6191c3f3801b0d860b5c2fc857d1bfe24541fb8653105e1a340ed8f670e4a2ffa0edc01b105e25143468f670e4a2fd40ed8ba48ca724543f383f70bf215ec30187292aae12fc1db82a3040e01f48b5867b0e4a2d2a323c093011612fc1db82a10cd914ce2998c2e82df00640b74639834e07722c9c7c918110c8632883211a7d029e00d8693014d05be1ca816f1981029e00d80a704870c94853902b020203f435f819d089a045412140a78036191c053809512aa195427d868b0c0a052403680e101b204540ce81dd02e20fe621184b11fc5029e00d80a701260fe44178945073627543468ead1ece107cae5801b014e0fe475689450c8e2c6c5748b1703b7024c00d846101ee04fc08c80cd0899029e56686390c8e006c23580a715ae2b5456783df00ba2b145648ad10daa385c0ed8ad2814f1b1451985930ed6038427b90f51f0e029c0c195ea8c8f339c00d46438d8a28cc2c980e121ed18e600d83d90d862694b008f9f0fce0b5c58e85c10c72024ca2d882f07361a3426e8f671ab6) (ReplayFast.packedGroup 6 0x742a08c910d8e516c1248acb01821a2c04a848508e21bdc21290a902d252ec2ee8e5c818334042df8b4f0a06079c38a85dd01ae05a45c988ab116a20848ca80b5096e12e48468475196621f204ec09d09f61a2c04a847322764894201807f009e029c00e8d010a821f4c11880d715962d345978b4f0a06065204ec04f00fe1f4c0bc812f042a024c41792250d1a0944060955707b2180c36185f9128a1ca437c857b013a0a8c16680cd0272113410240c183ce177400e8d010fa603040c582d90a06079c2df87d303b607bc5df842705ce08f45d342e785320f9472386d517b24a7407b84d923160b9a060cc1117822e146008bf701822ea411ec1050fee37bc09f40c185320f9472386d517b6030494e88a901ee3ea210ac17903ce013c03f87d3042a2694aab83d90c061b0c2fc846b097e1c5439485f50af60f1c14b82a300fa19ec37c86cf047a140c0b48b93116a20844009195016a0b2c114833506660dfc1848969168908f66088b3d1e2a2f6a10ac17903ce0074680807f169e062c16c801d00fe05e45a7818b0a06340410a412f82f2013c03f87d3014e08f4049839b025e1a3441f956a847b01fc0f3801d1a022d3c0c5823d05b32e0c1158b8c847b140c10ac1db169a07be0f3822a832b05a40ca41db979230240b48405032b08f48cb418b8b7e2fd45c08bbd17fe1e440e341798bba007468081bd009e01fc2a0810d0fa62c2c5868b15161210141158427042a209c4788179159620bc912891d1fe634ca0bcc503080a180c38a83ab0a3d05460538acb105e04bcab590c90329029e4d280a6809f01fc00e8b05009e3bb204dc39916b1013e03f801d009e13dc04d831901ae041451281468137175c3e98ead07ba347475681510661013e03f8d11003a2c142cc81e70b7e15043e985dd009e0c641cc830f08d6035c42a8dad046211dc28180c510b61884adb8427080a34d4621404f80fe344400e8d0d03b6017404d83ed020a339c51287f7009e215a04dc07f00ba343404d817909f6216c205807f09f6216c213805d0a26007468a8b050b32079c2a0878f0faa2f8c5d883090316205c0f781f1016a07d472b8ea5030205c46548e3f027e0b64049936d1d1d07be2eb815b0e1634720bcc54107ee0254844837310b5026e03f805d1a1a00745828dad018a34540f3809b183a05e45d7409b8a261e3c3ea86a917c62ec495483090532026a0edc07f1a22007458285bf10aa140c0f781db1b5907be03f801d160a21540b485031a2216640f385bf0a821f4c16f847710b607bc1158c1c83b7079c4929197183a20843c8931881d7057c0b28b0c80ff01fc00e83fd01d61e7c3dc85bf0a821f4c21d94af136e390433587d709d62a8c0c8893512be2a9406b8a8902da0c940b481c70c321a143c98795197232b432488e081d7007403f83fd08aa13cc20c807f003a16fc3e9820f1d7a429c815931b01ea03ac0ed80f703321d243678aa315421c8c69f44558fa64f8220cc541003a1f4c27987990bae3af485385d5263603d407580fd19ea1b5c2dd866918d10ff63e98a7909d64f8472084f305090ee628184270b3646c4ab9416d8ac24c6a03fc7b902da1e7c3eb8939101619ac72081bd021a1f4c2ee83b9087e13ec04a807f1ba90ee698d80f5214e40ac3a486cf01ee06641dc433189ee024c749839b10890b7e27d868b012a18144448473131653fc854416d8fa64f8400e87d302d9076e27d868b1112262c0ed41f5a11210dc036813e8317109c44f887501820b7c328416d81ae090c18c8ebc803b062c0fa87d30c7e02e400e926102b63cfc05a92350d4a4a1438a8aa30b2a291443b8aa4803b062c3e9863f245e571c930815b1e7e02d491a86a5250a1c540b5801d174e020e43b8ba8803b062c930816d256632ac3e9863f245e3cfc4b0808302b602d42dc85f924ce147494283db0efe07d491a86a50e2a48944aa833107fa2f646838bdb003a12621fed5c7169a2d5c43b8db117ed07d60c587d31b6907be3c787212205062e0f783fd0316037c2eb8df68317062c1fe84f70a8205d40f7816b09e60ff427b885b0a821f4c0fa837287fb07bc05c8da7031707bc2eb818b1cce34720c5c1ef0bae062c27d868b012a11cc1fe817d197634721fec5d72276489468e418b819607bc42d8d0d2afa34440b5818b0ad61a4c42a8dad0a0610141fe840b983a2ebc6d88be087fb1c8465e41ef879607ba18eca8f152e559454441f5886a472430485fd19b507be0b583fd09e615043e980d7063a4c8c2ea83f120564c6c85381ef0d9e50ec0cc8dbb0e9203dc67a8c270cd207d41fc8da90bba2d54a3388ab1502151c5a743fd8a821f4c99185d507e240ac98d856b214e1b3c36d943b033206743a480f70be210641fcc331077316fc1dc88bd0ffa34fc26c842717e90ee62df855125fe109c5fb43ab880a109c45588b1113e224444c80c108aa19148fd43518ae61342190c47713d2224c6c6431b863649da115c50308ee16fc3c88879114222e41154231812a13eca02867d20be1952115c5030182109c3dd957282d705ac3408857022a02e42a18da68287010c1fe8062806b010c11580d70286018c08a84c5006908ae1158043079608ac11880430f3e0c643f0828581d63af2115c231006a20dc2a0822b0086037c2cb84f7000204540ba8c111752))) (q (ReplayFast.packedGroup 6 0x22ac1bd88b718f90306015812e803300642f0407f805600743e982252b1e01fc060821115ba070c4d286c30bf215ec78a95a70d1a0e6c37c90230f11030603f802b003a2e6c3c8958f044a176c3e981791462079c1e381c3134a0f6430186c30bf224544b1818b0e2a15ec0b58f1502d2140c0a88523115622d4a868821052e3c140f8407f805600745cd958f00fe08943e982ab02e2084458580bf0302096c4b181c715fa1d4cad2868d073653844a683b92b5232ec9f780990181071e00e87792b4d06060b8807f005600745cd8211161654b45734171803a01fc15580f100562e6c3c8958f044a17742ec85db0fa605e452c81e7018a08c412d896308ee071c52d9117234e0dd41d88e21030205c437488da846300ac00e8b9b03160f9414c817900fe29643c8958f044a17643e982310d1a0e6ca70816b038e207c4b18aaf1b3d08c600e95a680ff089400e87d3260e01fc1a78adc80ff1f4c112801500561ca4363801d0d821ed41d6958f252a258c5cd83af0462084403f825927ce569a03fd30715ce56fc14c80fb16621d243a98afd19c20e4c0d2807e846308940159607003a1f4c36087b5075a563c94a896317361e4498380150e2a0f0c2da85d90bb60c640bc816b03ce05a42818523115622d443e882108ea07c405a84bb09723fcc27895a9211a01542138e4b056a396a112c02b003a32dc1088b048443560c5c1421584ea0f020f7c2d514fe1e22033c68b09e2255c20785f708d2019c4a48fa119d653220f4c6d500a5006600c883083b70e4c0cfc2410f11065600e8a008317007451e4179803a28320b5c01d14b5054600e8a4c81d70f5ca1d8967080e15a2060d2ad296901ce16482cb0c820a8402384a901d900ae18c801d0fa600ac9f085d5263603d41f88db50e921b3cac7902b214e24149da9295033208849bc884d01ee258c51580c1143e01cc3358e4107f1030610895bf15fa2b745738e4107c20a6444b8b0a805700ac00e871a80a703ec14c82fd009f1fec2b8402b8bae1f4c00e83190056013c1cd868d00a60d6c19293ad0baa4c6c07a83f102da23dc9dc902b214e1d243678d0f00e6066407b8c2707ba00bc93b83f8814f10d48e4860919b101e6346839b013232ec3c481e302fa09dc21e82d500720a42027c39b0d1a014c3e583ef260a1b7c37093e718aa1d5c0958f53009e13fc04c845880e70c94346839b013200e4169829080a71d7c3c4402b8056007401795a6807317f427882be80570074ad3801d06321e643e993e1064a0fc48158601120a065c1e083d7143e2cd45a68b55271e2cba00ec0a7003a01cc01c8c9100a600ac38981e8805700ac5e14073814e007401c8c9100a6029c12e80a700722694648831901d601cc00e87d3182e300c5c38b0f0f220bfc5ee80c107c620bc1cd92250d1a024c2708f511fe653843028c0b17f2207c8c482ad00f100e603980eb160a3bb4039801d134e1f4c01c84f702a20e6c912868d189218f201cc7d300e60544417839b244a1a34049878b0072216c7b38f732b950546039812f8bae3472029c00d00a503ae0b580a782a201cc3e980a7025e003427b80eb1bfa369a0a8c0a7025e003406f84f70352424c7ff9309075a0506760821a825f1f4c05381ad09e604bc0a086030d8617e4aab82d70e5215f42bd88c5105e12fc151807d12e619ec67f86f882831f4c053812f0282127491d41418fa601cc05381ad025e1054182851309e6035c94a81a7075a0464aa08b3525362cbc5a685dd02a205045a2415189f604e42168b4f159646245a541418532358c565881f169d04be03980a70bae069c08c8d1c814f007405384f70fa601cc4d386c128b6030600e8b50814f00745d58073182e0f943c884f31786300c05c8aa7134e1f4c2ee80a723c20f6430186c30bf2319c16f8b0f0e2a15ec6058bf903ce0f1c78a8169080a2f7429283091156384445840a7970e2eac60b83e50f2213cc5e192a104d211dc053819f1ae24a745878c0b01ee35cc8cb40a789e62f0c5c383c517560a645ee830908122c3c0f380c5103e21d46058893062101ce992801d0fa6029c0608e4100e6014e5538053180503063e98545014e00743e98aa700a613cc0a08c0280e701cc17c83b5075a14446af884f1a15029e00e87d30a8a4eb447b882f16a1027690092fe812b0ebcafb407f86f20dec1d78267085d013e9138e6d06e20a9c346875c803b013c00e802b8632320406b401d8056007402780952c0e13ac48a807f155a1e4488b86a5003a13ac53c8aa3151203140f387d3234e0f0c11287350b6216fc2ee84772552448444e8501104207c40ad8538812b01fc027809d09f6029c015801d03221f4c2ee809519660304075c6c128b62b2c1078a80818316fc2758aa314f22a5c55281c715110276015801d0322340403f85dd13ba025465a8e5d09ee13ac5518aad04562a9204ac62b01d6131202ac43722d601b4101402b8fa6013c04e85b10bf2150408687351ae2030421f84fb0d1602549f78471048e410411885dd1baa3a447778e7d0056015459a8b4504aa3f9a060c09d0fa6013c2d885f90a8201fc6b887552c0e445c39a91790a1a316c41791a7280e007406081e707620eb417980d716ae2cbc59a8e47168903060a891170de253841cd8aca813b1f4c027809d0b6a1b043d7930709ee) (q (ReplayFast.packedGroup 6 0x165c00e8d6680e301fc53182131559013e00e800100561e7c00d81c306b616fc2cb807f009e283404e84e902d627ac579812f129a08ac181807082d700ac0278b0b0056013c00e8001141a05ac4a6809d003601fc3cf81c306b608ac0388931116609c20b8c3ed0406081c08381090b0615ec502416b803a0004015804f141a13a403f8b150f3e006c0e1835b025e24f457987530c522bf204ec01d000200ac0278a0d09d2007400d802b009e0274573807f162a00043cf81c306b616fc4b585970a2a035c0d685de813b00ac027801d00022834573807f13622c52027c01d0036312c00e801b01d23d7c000879f03860d6c027809d01ae35240e3812f1362300204ec07f1822302406b84ef025d013e00e801b01d200043cf81c306b616fc2cb807f14c629646ec8a3c805708ec015804f162608ec015804f0bae3e74015801d003608ec027809d134a2b9a04ec01d005608ec2e184e910e6159c6b3404f821a013c04e804f003a006c0748f5f1852170c603816b09de1252027c46724c204340b88213009e2a3c63081418b7231e4135833f16bd013e0b882130282013c551414182e2084c00e8902809f00744d8402b847600ac00e831f141900ae015801d14c20004021803509ee4c2406f84c7182a0eb40d48fff028100ae015807f009e05ac0bb8a0082d70074625801a809f00ac0278a5d08ce0032027c02b01ae00740278a4d122205ac500404f805628f400e81790daa470c500892f009e4a743fe8d8914b108ee03f823b021a2e6c109807f183a01fc00e816b155908ee03f8c1d047601fc0158b14828700740a184f2847701fc531423180fe2f8a115c393034a089e4cc823a844b041ca53421da9425494a4941ef94b6019c52b41e9803a24443bc8a4c80331f9c00c41cf853e0f9c5328259053e0f9c5328f3b04da362c13182c8838f089c5d7812f175106b61e483e511a2234c493891b0f861f043d287a70da61b443a5871f10c906860d28678832b24545304175835205d20c5caa7238606a4495835d1549060603f801d006a298a0bcc07f02ef119c05c4171803a05ae305801a80ff4c9403f80d682a30f5c3878f32826b09cc579407f803a0c6403f8135037a055c3f08e41050a563a09ac07f003a04d4ac780350cde2a9a09ad0a700fe007400d8001276a4c8c19290c91a1e569a097c5bf01830074404407f803a01fc1e58042814f280452d89c5149901fe03f871a813b29841098aaa810700740ab83eb151101fe1f885d506321e6400e801b18961a1a027c01d01d2006a015c01d050d003600e800d0386006a00ec01d0106504404e401d8fa6020c04e802b014e01fc00e821115b900763e98083013a1cdc0278b5d01721d0c03f801d01822c2c5868a79017e0e6438983f328ca258c3a483b916110306108807e814f180c361833d16bd00ae01580d6813b00ac04180d7134a01fc00e87d3014e17ac54b80c30139029e041807f0fa618fc04ec211013901fe041804f003a1f4c03f940f28221cdc3a185eb02d606541cc871328ca258c0bc81e7003a57445318a590456295a041c04f0056035c1f68d0d003a32dc1088083160a0e6486889c3249e3c842bd8c6c813b00ac579407f80560074521404f80561f4c9f080d6805700ac00e87d300fe013c00c8083803a32dc1098da6809f01fc18c801d009e182c061809d00fe013c79f80b524c2056c00e87d3246a1a9494287150c1618fc483922f0bba17642ed802b25364a744b18513014e0c240608791025e020c09a8b850a0603ec23b8c99224104d61e282fd2ae104be3c88ba717060f140f440c197622e346ae8c0905320f1475a82b8814f2e745ec8b7b2a5a2f8a04ec07f009e182c00e922f02d63cfc05a926102b61f4c91a86a5250a1c5431f89070bb64a6c4b185030a4635ec52c404f80fe00ac18c801d0fa6175c65b804f04b606fc62584db12c620546d68d11061202fc0608c1d0ea60f8c05388550772216c345812f033202741bf81ee825f0fb40bb81cf0405030600e802b196e01fc0278c4b1b5a136c68880bf08ee17742eb917f0e422154053c1351a3901e636a9529114a3fb2027c02b003a01fc02780e91a223d7c42a81c312c6259c2ee83190fa6175c68e868d073601e442d80a709fe1074326404f80560e1c00e8cb70bba36b41e282fd053203042898815061204bc3c880fb0daa013a09ac39b1dfe05f46529277075a079477e9019043a0c6a097c02b01822054184801d196e144c1c38dad05320bf41e2807f0bba176c2eb8c1d025e2154390945f1a2216dc68e839b026a0d6c94a8d6103420eb4043894903f904d62eb801d005601fc1c38dad196e0bf40608815183a0a642ed85dd078a144c184812f10aa1c84a2f8d110b6e34741cd868d19d21e3c18c87d30a82140c03c885b014e054440788411156148c28f815b080607e405a8135056e0c8c2564151913e54342bb8b36825f1e3c65292771a2202d43548846818300ac1c38dad0532007465b82fd078a17741c9929d034a0fa407b80c1183a1e441f28b310f761d243a68052818300ac00e8cb71e2a15ec03f929d2a221f4c0d6896307d206941c98dad070e17642ed8319271e344465288550a061c84060807910b6109c09783af04ca0de44a48749212655cc0ad9451117104be28181fb03fa056c4a485230822) (ReplayFast.packedGroup 6 0x1a344a291d502de03240118f2f1e06035435284b10dce236c4ce80350f0e1c540c541958002306a01ac001006a2e820c5c0010ea6467c495891b031630cc61a8ed91845062e9ca87a283030f4494a83b5150a0edc072810d253605f618b93df1e5d039608680e481ff0004609800100ba2f7c0f98c19178a2c440be868119ce0fb442b81050fee289460d84cb1712067432a813f0b0615ec5fd80cf180a249470b8c0d0d9e03fc252417d80022eb400081811d5a301402e8bdf03e605f460d86d51c2e2fec5a984fb02310606000805d17be07cc5e28b1103ce2e247238c1b02fb1f841218ebc82331c2c219811882f3079c2d1832082ef00bc4b189f1005e258c267800101ca03ac2338b890b6e00bc4b18c1b25364a5412d9511075a2eb40fe92931a3a25241cd954c81d700bc4b189f1000203ac072802f12c62e245e28c0502ee30340be84211976039a0bbc00118321aa49e289f681d700bc4b185b9107a03ac4a04175813235820b5c00117123064602938f1759055e0008b89293e30620a1c4a92281050660f81411dde113c768414188a6573a09ac02b025f0004a38411d87ae032438782c681cb312c07241159c66047474d40e593020394075c39b01cf00045a940e5805e258c0728431252a0edc94d951107ae553467940e5805e32544b140e180da157a06fd35900f9030e5ff8ba513622fd203cca1b145100be061817b005e0e6403c924f21a23c842bd83ed1c62082206bc39b0d1a0284a6b8fbf1441030e4c0806281830a245fa40b99a0e14fc76540a78d9e2a7204ec5cf1335018e0008bc50002018c0178a5f00f22e2404e80a709b63012053c00117be527438a8721181a403c2c187b318362fbc3e98b5301430e6c4b8409d837e00ba041c0010fa6171c2a08c0d0106140c5fd842710b21eec2a440838d1600e416a4079989600ba031c001005e306462580c2805f26040008bad005e0e6431793bf00c600aa038d4370f49018e00090d100c6306a017c001005e2f12027c001272100be4c08001005e2eb201ac00100e22fca017c001006a0c6452f802f1836013c5ef875300f22e2417e807f8532349a03cc00101d201e4602404f80020c6401a8a5f005e306c1f481a5253a3c541c980f70af654440278b8905fa0a64598874903420de420883af1fc207f2027cf012a961c3a017c0010f3200bc9da85d507e21f84602931b271e03ac5c440438002010c60d4035930200045d68981009e00d2038c9b117d9013e000804f1832000460d84670c16018e602952d1711010e02192931711010e00080e90085013e00087df1831010e4d88c04806b2604015c00114bd007614c8b30803700043f589a1183500360a092608003007400d8001001a083c060401d809e0004006820f09e6007400d804300561e3c0f38a8f006a0f9455392a31536018c18e898e80c713dc07086c5261e051407380fd0435013e000800d041e01fc556401b80023b1c0064001803a006c027829f001a084400081c314ba16fc0f6807f17360fb4031813507a218a41cc89eb26824dfc6cf82590f0a3cec52d8c5b111e1cf49ec4063809e0074000800d03da0fb403f8b9b00360a7c10881c314ba00ac2148a5b0456367c1f189ef0ea60c24495892d123621ac78c871502e206640ce836504a20bc4ad3894506cd013e0068211003a000400d81c314ba00ac1e7859903da01fc5cd8a3d01ae10a452d91c3009e24ac362881912363c6438a8361135256a2027c01d00020034108807f03da2e6c00d81c314ba16fc2cc8d491acd00ae006820f003a00ac7638035009e0974553404f801a00ac10780d7078e13cc00e8ec7008600d40f3807f15562a3c5568aa707ca1e4495191c3153624ac18487ef063a0a5c365402b8056035c00e801b001a084400089a514c100ae0068211003a000400d81c314ba16640f6807f14c22e6c0ca87e714b617e430181690a0615ec38a85231e2a22aca1a8d9e801b0034027801d2b1e00ac573825d006a2c3a015c02b0f3e0034027958f02862bcc68a801d008601fc58a8a790b2e00d458792a315fa0e0418489c5161a470c495885f043a26a44ee400d813a013c015807f003a003405c821301d208940318115148601c44b192a30ba632bc0538883137901c600e807f001a02e407480630426027408a8a43009e01c40f48a1e801b0274027802b003a030400680a1044a2a5c04189630ba632bc44180e52126317401e8aa508260f7c5504083809e007404e80c1140213a403f85c10056165c2ef88d1124e1cc43bc8a80801b013c04e80c1140213a41f6802b0f3e007400680830c2e0f5c135829f13862a5c0978aa51fa24cc464b81bb06ce5232060c01d04ba00d4553409d809e00ac00e80d7013a010c0ab816b006a13dc0ba8fff0182037c4e2880d173a4a8c5d540df803a00d40219309075a131c605821b09ca00f42098bf68183013c00e804309ee05d401a85c10056030427b9309075a037c7ff8c0b169e1fcc10d416b82ae007404e804301ae013c015803503162a3a0abc01d013a010c08680d7009e00ac03f8aad0302305c0d492a318222714118409d81ae013c015801d013a055c0b5821302f2258c9518a4d138a05da0bcc213009e055c015801d106e05de27281ee82d713a45004157803a055c4ad409d809e01c42e183450056))))) (q (q (q (ReplayFast.packedGroup 6 0x12f45b0917f11263f7c38a889f10ce0114ae094f506aa0dfc1c687bd0f760c1c1b1811082db00ac1568176825f00ac2bd812f0222059e78a8f9c825f00e43e9802b1f3a04bc07385af01360d641cd801f01420b4c29881df034e035a097c02b1f3a00e43e980d5047a16ec15085910afa059c1438503025e0dfc1cc8087061205a43908b3b10c6229c291412f805615f41ac8167050e05b408a80fb01ce007c121812f017605d41929323263640ac367874903320b8c145808682eb06543a9801c82db15ec1f68209040e06741b380e70d1a30fc04790c9107e12ac9f3401d832a045407380fb003e090c097801c82cf4a6c0738c53073605d20aec5c50b920a1c2a28194807300ac0bd8f9d035608f406a83790b760a8401c80bb06c2090a01cc57b0b220a1c2818f1502220f3c0f382750b8a00e40ca919f0ea601c4495892d0e2e1c7440c891b110a1fe40f887a708f21a540b3815d0746152201cc2870fc21ecc19283f102da00e49dc8271084e387a1bcc02b02f63e742d7815706c3007c073423b88ee268a0d5c17b00563e74267825b032a04540739293003e090a0bdc361005605dc11d802f050e43cc0bd85b70e9e06ac387815686c316dc2d9802b050a1c6c0ca836106eb09cc0ab92a30666270c1b9c9b102290d8614285b3054216dc2c0857b01aa0a1ca4088370222021c1e9815707d24d74a1c8209040e02bc245431586c2088a189d59d06260c546e84371811a454a1b4cf6b1ed90d968c8819086c306440e542ad805e115c4b1423b821a493c0bb421d84760ab4062821c847702fc05d823a868b0aac1a28a0f01762c5a1aec69925961b8a1a8c351190d0886191822101762c2a1a8c64b0096582a1a7ce19069b3b8c2498eca867b0cf472b43458646283a19ec33d1cbd0cfe147829506d24c2a19ec4431ca90cd683985e88667021c06a82a1138a0442198c11507ca06520b7c67b0d0a05ba134c16104d10c8e05e80bf15b9084e3c8878f04250c869ab8c9a863f300405e8b0c863b0f1c0f38299017621d440b91948637174c4fc8204862f2fbc0ca4305860a092218ac4471bad0c4e2298448862315f42f3430f822206545da82a0860b31441114303813a21c4047849085ff1cf4b0542f9810e20dc15042f78276429a06dc38906160fa41e8883327ba4f6c396824101b6186a177c3970f110b9e3b48ca885bf566463f428b8516500216cc4fd14610b3e2d2919f00e224ac38a881916b60d4a012c3bd004a0d32166c38106121c8479e42c381d2326a145d02b07e205fc0e985ef120a23dc1a4828a84bf0f9c12f81a52a3653644d68313020e48fc4ae8258858318c431b870080cb09fc03242bf96ce0f6c34e8f3e856f1b545da4001800254020f9c00103e5088e0008222856b00043f442ad800229aa153c0010fb10a8e0008ab885430004606429180022eda144c001186d0a1e0008c12850b000455442758002271a139c001180909c60008bfa84db000454c426980022f42124c00114f9091e0008b94848700045c4423d80022c4211dc001164108c60008af8844b0004592421d80022852109c001187508460008c24841f00045d941ef80022e420f4c397260103b6076950707ce4ca436c89e3039f1afca8c40ed898602a407683d703d2313c0e740ed8986097c07682c1199e040e054813729e103b626180a92a0e0a7c1f381e90592313c022825901da541408141e98d7e073a0e3c8cf25cd070e2d68f2102ed06fe2e287c5125a24bc3fc87fd06a215220d6c00123ba30620d4c25907fe0bda0c5c0011f9e30620b7c79b0f3a01f2094c2410341007e00f86bf02de0c940ca401f83160e6c00f868d1a4625140d48023025202a44e881948353043400f9511031700044a280e5006a021c00f810d04b60fb41b389a50bde4ca43bc896301aa34540ca811102de2c442d2818b075e0c547998c4f00fa3f3412c86b8831700044a289a506ce1a341cd93cf181a1c8403887d30df20bbc68782d48253000408a810d003e25141cd868d1a4605bc07b951102161b542f980a9075e0eb4165929512c6062c0888fed125e1ff4a948859180a2fec04c84f10251062e1cd81a5262a09ec0f14181875a436a0b7c79101ca1a9436186c501aa05bc08a8001272a2c4460280bd02fb3104a94416f80021b1435289450d1a0e6c072801f021a096c1f683672652258c1318315279e0b0c5888c05181a0a54271817901322fea08ac001175904460008bde810f00045e2401f928a00040b7810d2536258c853929d006a03940ca85c707361a345ef8b11178a0f8c3a983c702fa1f4c3f387c101aa24ac2d28819123601c49088715181a1e1c53f8181003e07c405a8121022202f46d18e2f180a021c7ae822c803f1c541cd815b064e14ec65d801f11ce04520c0c715078e0e6c0998127023607c40ad83270a7632ec71d88e71bd105f6000868d073605f47df94070eda316c6cb82e1175905f61cd878882df0edc1508564806b10ac01a40d58002306201ac0e504660e540868035279633ec3468945260247540b780c900463cbc781817d01aa060439682cf1aa50606af383530f1a080a01ac0e50c5206041e88233072a043401a8737091e1eac50191bf2bce4e84a44937f04061adc97a8683260100d63e980e5032a08cca048629021a06044b1839519f6) (ReplayFast.packedGroup 6 0x1fe374927d0f3e01fc00a84f509fa1fac27c821703821f9c2d594dd054a1ccc20d828b25ee1bac0ed91992115076eae58383218e3acca6b839b0446064419e89fd064614b4adf407f92ca01fa0e0c345038101fe3b082a505161ba493e87e70dd607cc0ed960103c20ad409a802b0f121d243b391c900fe258c09a84271d4901fe10781ef00fe084215ac3931935076e0f986e924fa326c0f982a50e6613fc374927d05161f9c97b86eb0726076c3c486a1056a1f9c3cb84bf07b202641b69514856b00ac09a817b01e2382a152c6e924fa1f9c3cf8c450f5e07cc01580150af6059a145c733191d09be20f96290839091e3c7847710f647d211dc3f10baa1b7c9ba4201879e079c2ce878f017a11dc2bc84e32242310c410834a837b0ad413940e187a6013c401856301c21e6481590a707e201a49918b6526de0cda070c111009e200c0d981ed060a4d5c62885630f3e0a1c070837f01ce1a341508195061e520436787d30df24b2c16841b3879a090a070c04f18a209cc027856310064d5c0f68305050e0f4c07087d30b42066c1508243032a057428186a907c615d43a988b91182210c456886f06c60e941d382b9110a02d4243922303ed038618b8242809f00ac64d832101c2270c1f683d30f3e044401c8285009e090c0fe93450b3a0f3405a815b030a05cc3088caf192e0d9c0ca89af037601bc187857529021b3c45c82fb108622b414b82b90f424a0a070cc9b07a60c843cf80e10446044401c804f03fa4d140b9816b0e1e06cc034819506ea52044d74069a05601a485341b399360f4c3cf80e1007207f49a2818502e605ac068870f022a0c843e981b30ba608bc102806b040106ce3cf8039044626bc0d9879901ea4c6c3e383f122722d220d9c1950daa0c3a070cc9b06421e7c16181b3251a3ffc2538285048604540ca81ab05321b54598830f0e920d6c2e9822f01c2081200ac1bd050a00540734175979a065200ac0d5045a08ec086940d1c8200541d6929512c605d408840158d821f9c34686c7002a1ca4125417b821a05ea11dc0d5045a1f9c11d80870e6e028211dc01f07361f9c34694e1021a0c640bb8273047a0ad412182a10b46465c40e88990476166c201827101320d7c237422d842a0352113c0cb19ce28940828c3d028e04fc1dd83b1054a13dc84f421583e600aa0dec1bd01aa07cc10a8c9a843b07cc00c401b8b7217e43e98373003508560f981bd003106ae07d811482f70c8c10e824682e313ec04b8da90d1e051c37f8701020a040497c8d2c82db054c2e98205036217c4669813f011a08ba0a9c5d30202504a0a8c5f1027d04be2458ccd004504261dd82e881072444088404587da00e406a802b008a05dc94a823d050e020c0a88273017a138c992822b025e065408881990ea6081c1018171044e160c083810907361dcc11681dd0a6e53c486c8e22825f138c23b80bd0b4a079c1f69295050e021c1e4878f264a08ac0ca811102a60c241f18753025e0d8c2808869103222540f891b9092d054604180d5005601140bb823d0b4a079c1f69295050e021c3c7932504560654088830907c61d4c0a88199034606740a994d5025e0d8c3e9850110d6324c4968107178e02ac7f6848304121b3c1ee80d70b0e085417d415382224c940ca85a507da4a5414380870792039c00f80d704861f4c05d8071233e0c9cb0b415187da09ba097c75307c617141b1886910da21ac43c88bf125a154c2648fec81070fb40229295050e17140158177047a021c06a82a10a0602fc0418272817f079c05e8d4d0af1020e015804502ee08f404180bf0221020e9928195010e0a8406a87210b4a079c1f69295050e0f243c7830900e20d8412180bb232a205c40d8927113e22dc4f488611fda133459d837f010501160158f9d008a02fe3bc80e6808b0a140438111008a0a1c05f82a10666389c3e993e1032902fe1428111050e066c1c0830901aa00ac05f85d5032a25d43a98fd710d221b43678895117e045c033827326ca090c1eb829f26623f4446d4117850e17148d18270817f0fb401c8207110618349b781bb07660f5c62e811702a6143caf084a30a6d011601c8caf0012001c022850b18ba061c9f9404587da174c10480f7040e0664657800700160a14043811107020c2406a83c9007200ac15083330b3a1c840b282cd0fa60cbc352926b02ba21740ca889f10ce0f8c49d87bb29ea09cc4a490931f0212ec25b84751c8500e606a857b0b2204bc2d985b7054209cc0b682850e36065401c80870792059402283ed1106081c05f81111c4e0b3414386a50d5206c40a88242817f4a8c13582870942090a022c2a1010e1c841e4828500560454022811125460fa41438207041250ec94381af017e1aa412140bf87ae1c3c66881f6808b05941848381065e2d0442e403981aa00e43e9812f02da00ac38d819502ba0a142db85b3054216042bd83d3008a04540b59439017e04440bd81ab07f60adc14341ab8af616041e99439017e1c6c2d985b70afe06ac1028d1700de08069e580e683570cc408a819500560a1413982010daa54a418787fd050e24bc3e2874919d905ee1e99439041250eca888cbf0e1e0f049d181f6817f0fa49ae8207035e32fa022c3d30fa60574139802b07da270c44182070412090c0cc80f7020e11dc2719365017e)) (q (ReplayFast.packedGroup 6 0x72c7b2803f0c5a0bca06bc9db0386173c1f682070e5615048e5896520061fb41ee843701ae04143078197110d04163f68127038617b410b8d43200625942a091cb056e04142fe868505a1041608680f10d9a2cbc0bc8104856f049c096839902ee04340458b6d2c422db4801810d056e02946a58da0856f0a7c0b4825b12c60ad60bc8dd0856713dc11142b18b8a22ea108c29903b605e492f86d510a6226c1084291a3860a42157c0c50d52126a156c7090cbd0a966769198854746642be8ced230a093214bc5cb0ab648b42be85e884bb45d470a41d99dce3bc412e8ed680bf15fc02f408b83b2075c073808b0b9e081c1f6828b211d022e2e78207076a423c045813b19520c440ac428ba00604c213fc43f0819003e228800e84e313b4007426d89be003a134c44b001d099e222800e84bf110c007425d8882003a0c5cf6b031504be1f4812e84af0efc397424985b2090a123c3950605032e06582ac847f450416f40eb821a03aa118d29d1b6d089e09b8e88838704340e14177821a05da112c5550d9100961d98024843f3ba40d1421d87ae0bb20c6c6310709004e009818c842313642b784d4841f021c08882a113ae08f2100c59d0b4a08920f7c759137507862e5833480ef01dc00741db89ce003a0bdc89b015f2164007409b821a026c057802f06b6493c94d825b1d05026e121810d015e035413981db02f604549e3810d015e096c1ad80d5272a09cc3e993e10732026c0ca823d28ca0a842e381e70e2a140c123417b821a02bc06a82730d524e540ed817b05fa0a6447c94770fa61c541cc946483b7223c1cc810d001e05ec07895b704e60a84276840509fe384a0e6c0c322aa1bfa042c08d010a008a0e5c1e50396088a0e0c34322b506d60ee807e835307246ed4141828211cc00741a383e602ba077c3ad01dd02ce0468085027604f4059418b9ea2417c1784179884e003a0b4c3ed1ed60da431090132889045e08b843682a3095c5974117a15251347a94105843e04146f982b11c39041615782b31cf503ce39d872d0351029e2388313001d020e8c981f3020a429c10983ed041215ec12e816901061534053929d144a089c32a8f21002a051c749800f09ba0a1c0ca8111048608f413986a917de05e43e9809b0541029e08b808307da0414104857b04ba429c42b9193050a0a1c079935711b2029c18740f3820a045c12e885716ca4dbc041854d01e64bd40c54117a326045a041d1930106045e73580e68107045c8c980830509045e12e885723260414512819d0346054407f4083a326215c0cc825d020a429c0438287032a0444041830912ea1d4c1c087d31fae21b436788bf1112045a0b4c10510ae066412e90a7232605a473581c1039a06d473a8223010e0a1c0ca8111010625d43a987d310da05c445f8116836b073412e8857232605a473581c116ca4dbc1f68105214e076c3e981b502e2051c079800f09ee3d5c3678287032a044470b827283b70a14041c087050e020c0ca41cd872e05a20e0c16904ba215c8c98105033a068c1ca8c470be203fa0dad19307da0414104857b10ae09748538e6b072e09fc00a92f51026261c367829707620a7c0fd81b3047a079c0438287032a2cf4088418b820a0fb40b483971b2e50040d4872d0c7505a68c980e682130e3c12f40c388da391400740c1ab96003a057c79f002a0c2c05783d50f2e03046ac838d036a123464d40c187d20c2c057802b0f2e03047ce9261068e0afa060c0af01824acc64d40c18f2e0f549ae83e9015e030410482030af6122c05581fd19350306ac2823e815f0f543cb80c107160fa49ae929d034a02bcac28109021503063cf8014817f101400740718aa215b42a7404d8162328a007c271009a2ffc3f18271009a2ffc2e6931d01ee003c584801917fa16943c781e701ea1b3c82493390bda2fd42d384dd17ee11dc0388bf923ee062a038c5030ab101361388ca702d2295c3c88271001e2c240f38bf70b3e030c5fc85c70a0600645fe83cf009a472c5eb81c100e21f4c99c85ed0b5213745fa930d018202fc23b8b81177a35a489086cf0daa1a944878ba4838309c42e781c10bca2fd20e0c01917fa2fdc0618bf90a06171c0b48a57001e0804584404d801e05a4026418b84e2003c02693390afa37fa061c2710b9e05a452b87b9001e013412d8dff0afa4ce43e985e5018505a68ee8270820f34943c4400f84e22db4138870317fe2fd400791e9232613f48f58b81174a27840c583cd0d521f4c2d08a54801f09c438185ad14ae003c4c280c2801f09c40078b8117ea138c13885ad0b9e19fc395887117fa041c06093c70ba21f4c5de919124e904c69fe93d682532db4111407f9306088a00cc79f0032259400a40638f3e00648f58014803325940f987e70032073433d821d005e2abc4b14019803207cc64d83930d5e1aec1f481a502522e7c098826701cd00663f380190df21a3407380190fce1be433d86850b5631147a68729076201f4351805f8b0a17a200cc1c100321a3407340198fce006403f8700803300643cf81c1002a1aec35782410d861b0423181f300fe1f9c557839312c61e0c0318729051600ac078817b0c4a0b7409a8e071c1e38346fc8e091c06017c2239016803307040f9801919350006000824904da05a41514001800209a411841c1a4c6) (q (ReplayFast.packedGroup 6 0x187c018827e81f306ac71c4065855a408c23f81b10a4d01664fa824a806f50746cb89b2800b022404880e5055601941418e71023a08640a581291d1638e47538ea100b227fc01b8829000a237c07c91608253455c47588e91ee2237c4ff8e351d3a2f9c743411389f213ec0158f9d020713e427d801f005501ce27d84f90056007c03940ed8fa61a3c27884fb02520f5c07681310226073c11b817f1286040c147411389f613e4278812907b203b409883d107ae0ebc3e9868f022640841c8941904ca42a40c48747193602640d2817c831300ac9f78f9c82fb14cc23741298fa604c434784f101da04a40bf839102f905fe2fe85ff046e0dac371417d82521a3c1f487d30f1209049ee836f040504c63e9868f026104a627880ed0fa613ec3478129026305fc37c4129a7fa544437481290be5044e36b85fa8217044c08581310fa602e434786f902fa05fe35986bf0722067a0bec0b9021613ec27c8779026904c627d84f90056000c0988f9c828726c40ca413189f613e4278810b02261374098827307d2050c022826b12f5050e23b802b026a04541eb801b10e600e40ca948503f904c601581a300da055c40883e90072505478085872771042e27884fb09f200ac26e80150f3e04c40a183d302fa039c1398157021611dc4e182330de604541648873120a06520bec7d3021704c40a183d309e213ec27c802b0006049c00a879f0226039c139803901e61a3c2d081fd01ea06140b986f9032a042c352817d0229050e27884fb09f200ac0938131002a1e7c08981430fa601140738273022a168407a9503032a0546352817c828700543cf84dd008a00ac00180150f3e09cc099c223005600e41998157022a11dc78088731a2601a40ca413189f213ec01580031f39044e27d84f90056044c098877900d904c627d84f90056000c27886e90dd6044c09a80e704e600ac64d83e9003600e46648f0101a2122ca19820302530e44691411389f2044c088411b8dda1bac374931b11ee0c9411b86890ee60a3c2328640822713ec27c84f10226021c26e811b0029048e2d083c9035604540ca84770245046e184802b0006088c1c083c90f3e1b3c08d812719360114139803902d604542d0847707ae3c0406883e103f608ec0ad819502474704a94817d11421e84a91411389f200543cf84fb0056039c37484f1000603cc64d818502e600e41e981fd021605ac1198f030d564c4438783b7120a022490f8cf08217270c64b8caf168d03ce64d8039268901b6001806d021a03cc0738eb312b22b2c1068a8081e7039c0018129041a2b2c03685cf0266049c13589e70b5a19fc41c84f5169a1fb48c88b55167e2cbc4f68b4e817313e4073406d80da039a039c3d7193501b6801806d000605fc1118077020a37541388b4c80db06243f68105000605fc036818901720e74039873d043e088c086896300ee2d145aa8131033637747d18b651b5d01ceabf873d0b4e043417f850b28ea34241a8818d068245e40398b4d0fda1be419182168173000c5a7817f044601dc08280b9047e03cc5a640b980ee2d3407981431ee656640a8406d8226000c0bf822300ee041408d8da50246062408685cf00da3acc32780f107da081c4f88b6480db06242e781050226000c0bf822300ee048c08d8da5015204340c5925326ea4ff40858db3075a0edc7e6806d1a9e37146e1825f1b921bac3788d291b964d5c05c418b8b9e0fb41038627039506260bf810d09fd05fe5b680e6824704b40938d9c8227039c5b680030226039c1bf81230e7a04c47b98353031a2732098c2230a7606241068aca8247000c1118077169a044c1bf81052b6e03cc5a7411395022d141c08b3e820b043400180a281730b6c05c40d78246044c70a845d01ad03ce05f8dcc81af099c70c40b9969e02fc59c40a59c4a385412f8e18805f00bc4b1409d921a073201fc0e502ee434404d4003824e029401f85cf0386000c086809d0fca0fc43e785ed2772085c0e78324813b029434680a5013a00fc2e785e5105a472c001839b0fda3efcafe878905a2501c53f941d0df20b5496582bd058a3cba052c003166a00fc0e18acb0b9e17945a680bd105a043404e835b011e000c07d80a509f2071c8448179026237aa052cfeb007d027601f808f0006043494d828b007e023c0d380990fda0a8a045c39b0115023e01f85cf0386000c08685e5011e352c052408f825a049c6d0404d8b4e142c8f1804d0b1d00fe001810d06c204d201dc1950ea60442001c00307da043400c803f0406081c2c180450732562401d403f834a067400c8003021a01141cc803b007e0a7c00f8c3c807f0434001819d003201141cc803b01aa096c4b1802f047a0f3c0d28111264a065409383ed01ce026c3468d9705a203cc3e993fb059e11345e380ab05e20d2444681e480770d9c248808f01cd000e12d8133024e046c09683ed021a173c8e5809d0006276c103829f0fd606640c5835b0bca400c3f689450bda57f411f80b9007e1d4c15b803b1eca3cec36e86eb05a100fe6048c1102f211dc94c403b9c5200ec6ef400396da070c08680f10b9e0fb4103809d04b6472c093812d105a0d6c08287491b4200fc0e981d70fda035c2f687890c5a085c00182f2820b070c08680f10b9e0fb4103809d024e38a43f680d70bda05fc1238399042e) (ReplayFast.packedGroup 6 0x126951838907d20124a1e801b061600f40688f510d1a08e410182071952160c2bd85850b0e056406d805b014e089c04b80af096a088c04880a880b7001427b813b2b6e0302024c1af007a034400d83890d1a08e40c78ca9047a01246d489892b6e024412e4049803603441c481af0616099401e823d019e088c0248009015a02ac0c794010846072c04b80b3054209cc048816104da394a024c38909161a3411c403d87d2039400d823111aa03f401e88d9139e06bc02d403d81ca0e4400d823101fa2354072868d007a06bc2458085052a25b402481ca807b006c46a83e9040e160c2bd803d03f242542f8403d80360fa410380e501620264068868d046203f446a92a3010600f404681370276025c0c9812f03ea199c68c87d30ede0254057d203240a3e6a04ac5850af61e7c25a81d904460be4057403d81ca0344346801b007a4a8c118808307d20254149800b1ea2064c19f8ff30187030c00280c0812b006c1f482070af62354118808301ca17c465481fd00920254346833e81a30fa40d2929501a60344072802f01260e3c12740d38a5e006a068c0ff00350266116810d003500f611880fd11aa03741eb917d127e15ec01e403f85220a2200dc01b010e00fc14282a101324a8c4b1801901aa151c455884b250e1a9441b87d3193603943bc80b1032a0344161803528b5034608a802b048604d4a314099802a0f2400d803f006e00ac05882a1032a0444142872107c60c240b2832f10ba212c44f8099022a06ac36a952913f609cc1618242813300543cf8044807f006c05882a1007e0652027c6d502ce16f4001892710961f14172874904a2068201fc0e70f2200ac0bb823d010e007c12180bb232a205c425803f002a04443cf83e30612011418e8114807f007c12180030212518c08a401b8036326c07383950056000c01f825b12c6013c0028099153e1a42027c3ed00aa03aa01fc01b1936039c1ca802b007e090c0588195022a013c94987d30d1a1e22027c01b0056326c0588749003900fe015801b06c2326a00dc1a3005602c407283d3007e0a14150819501aa00e4079859d03fa06140b980b5003603a411989c301a209cc08a89cf009e258c10d8151263d013e08880b1032a0a84a40830f0fa61b3c346839706fa1be200dc1a30056039401f828501e605cc0c280d50162006c0278135192e32bc0dd8963271a1b3c187401b834600ac072803f01e605cc0c283d3007207f44e7801b01a605aa076c3ad29a103ae0bc8ea4816340ac853806b275a00543cf85d507e21f84992931b26ea0894058406b87e2020c3f0931b205609dc075806b252a091441780e501fd03ae85380f70fc24c6c041902b04ee066407a86cf0e9207cc06a82a101d608f41e580e504e611dc33782870b8a3c9c45c88bd115a1ff42a384d7010e282413640eb83e6429c07e87e1263640ac11280f50dae17543cc81ed0d7a3082058c0b100721e642ea858e81cb2604073403d87d24a8c4a9800b007a012c67b81490de2001402a80c081c7083458540e19d9e37541338ede80cb019475240df8fa6178c64540af981606b43908bc280230e1429585fd015e00447b640c9a11647243e840b992f21e046588a7f070902be2ff8417090102a673481c51d7d026e2bd857d020d024615080bf04e502262d0823d08ee0aba01bc037050901ce36a80fb1fda2294057406b84461af438d40659b7a099c74f40599d5e3a7c12f8ea4806b001427f403181ce00ac0028273017a326c001801f01e2138c704401b87d20d9c64b82090b0e25ba002c005017100361398243003605ac08a82a92a5a0652002c4f109f213ec015800502160064018800d0ef205aa018c01909f213c427d802b000a01140b5401b813603aa006c0150056026c0274005821613ec27c802b09e2001400680350346326c06a80e1118e270c0168114801b001427d84f9005613c426e81030062044c07180d104e6003408a801b005a364c099400d801a0112018c10309f213ec64d8f011e7e00e2016c14304e5008e13180de800b13ec34784f90fa601cc0028023005a331c4a28c9a805b0a7c1f683672652541462682631985008e002807309f203b400a879f0fa613ec347810b2a224ff4016809900c2013c01180c90be602a435f82c705060b541808c9a805b001427d93fd2a2213e4085807301da00543c787d30d1e00ac278805900625454142811104e609d408a819502ba02249c0828f006e168423b952928f2094c12a8087045222843fe839f074a0ea414d829d10be230c196832b029a00b40b187f480b303b43e9811b01e900c6347806b2616008c06480a9058e09e43c4400589f203b4347810b09f600ac278811301ca088c002803100b20194147825111ee022613981750229019627d84f90216044c002868f01da13c401580e5044600c400a804f00b200dc26e8237064a144c08a811104e606ac0ca80870612368c36a81c90242048a02cc29f00b20fb4178405987da0982018c02b01ca005402780370fa60a4c14a8031021e4be437c86d9043900de0888381010d00c601581110356021c1c08e32800b13ec27c802b02161a3c0768113002a0394027846508be0014044809100e61e7c3e98fbf0f121e2c01b823704f60b5428b8059064a019437c92f91c1603e48ab88eb1e9600c40d58e348063)))) (q (q (ReplayFast.packedGroup 6 0x45428980252a920d6c19d83a10486076c0294043841a0a1201fc2a10b9e179401f8c110b920a840218a5b0092076c8e58bdb0b9e300423b8c8d0afa37fc60581790ea601cc5d483ed10e2081c07b819909a6228c027c7f900e100fe15080490086296c0e1866f2466302c2d4831f007d012680182a080874774150403f85421734086854113b60fc400180c9277205e4703403da9763db201ac0470291007e05c960e801b13f400f803d09ee003426e80350067090c11e81e7272a06cc3c78273037a065423b86a901121724041917f2242227408a87051042212414c81f10576146c019403589fa007c11e81e709ee00f49ca800d03661e3c01a84dd0f7202c404193ad0cde145c1218273037a04441538115050e11dc3548089126a0a642e2832522fe448444989092a1a18643828726803f00f427e84f7001a001426e824304e61684354803f003e0a8404891fb1126226445b892113ee021c0ca81ed0002032c1828563022215d4143401f807e13f427b827308ee001426e8083000207441988025003e0a1a01fc4fd0162429c034813918bd00f627e803c806b13f401a803d8002005201ac00d021a092427e8083006a13dc26e8273022a11dc2d086a92462246449089271132470c044849b032a02d481d81870c6500d604184fd001a0434058822d09ee001426e8273049200d491880bf007900d62d086a9006900f679c803e806b06cc8ff401f832a17240bc803b236d003627e800d01cd004e14f86f101da33f2006c00d0dd613dc0028013012648944178f731ece0302009c00d0dd6004c36f93ad064a0bdc4ca4013801a1bac37484f709fa004c00f81e9007a088c0008111006e00d201ec00d0dd61ba4009801f000a3d9c27b803d001a1ba4165931f02720364066820a803f04f43d44013801a1ba437586ed0026010c09d813d011a0b2c0c08283003e1a7c69b820a8087004c00686eb09ee00141478f730dd600140a990770181004e27e80010085003627e800d002604f404693230276000402185d3041208140c0847b086240e2021c00509fa13740418331004e06541438179007606fa009d323001a0014009868d018100d6041804880271a3400987d3001a13dc0028f73006a48941c880428093065404381151bda0a1a021c4f70df200147d1822322ee08fc4c18b650ba6142c4e940138d1a07a400684f7000a13f4021822301823dcc01a828f0722012400986f322ee378401381c91cc9004e165931f0272239c7ab85fd1ec6004c0378982809308fc06e9331039e107a021c68d244a00f67b980c0806b27540028f7311ce047c14a4027810600960ca86d502290036012800d000a3d9c34693cb051e08d437c92f9000a04fc33b8c8305cd00960068005027604f421c86072112410c7b3801f0506174c0778208803f18f4146400d800a1bcc006813b027a42240c09146801b1bd40028f6709fa13dc147938105263dcc00681390cee320c3bd82350fa654541c88223002a007c1eb956d22fa07dc0ea8cec803f0dfc00f90050a76083a006c13f000a3d9c37a938105260a3c11a84f71ee613f406e80cd001a54543ba877b044608bc00fcced130606440e08534801b45ac21b80ff002601fa000d3ad0001002e005808d12d900060008d03001a06941c9822b253a3c540f1805d03be160c2bd85851a620184015802f02b606541988115009e205c015823d003203542d288e5017a02ec1398243003e1b14494809e801b003464d806301aa00943e9808311aa018c000875b07d2009c27b894f006a11f4380945b061a05bc4c683dd22b900d63e9894f05021b1409589370cc6015c0738391095d009e0ca8083022a1b543e9815d0002340c143806304e611dc013803504860d74444817904da13447f48088806b1f4c00080630eb6098c33d87650f120e4468e402784e611dc0ca8083022a1b543e9815d0002340c1438285047a16941f482d700aa05e413684d11142206444a8089048646f4762808702be16941a688e4804b003411e8c9b00c603542d283cf0426020c0f380011a06065413a8285022a0a1c2e386d5238624ac497881912361ff49728f190d4a1c54311802504e61aa423b86a7048621e441985070a12021c0af80b6804b169446a800109ee262423e80fd00160c344a98087240a057c477400d81ca1de408a80e50002299c01587790d1a0e4468189630b66065401287d3004e07f47e881ab007a003401a837d28b500f601580e900ce090c09a8210804f0004533802b032a03943bc8d0312c60f5c1218135053206ac00686d524be019c0bd8852804b000453380430055000601280d101320a84043828500021f4c41b80268003034401e80250002026415080870e420a1400d823d03ce08043c792a3050e0ac494384770d4a09cc27b945b01cd009e9518286804b026401e823d040203441f4801b01064a8c1c6802503320e34058833100360c2c1508195050a045414385c902c21b5401387d300921f143a483768093140c495892d115a1fe4291854b1e4e1c540bc874903fd009e28181e7238624ac4968819115a246c44287f911ca148497284770a9602d420186a504e638f40bc402581a2012400d808300b60c2c01e83e9287a44540138b9f1ea2199ca1080072966009467280950ee21d0204ac0a708020aca02dc3e90371) (q (ReplayFast.packedGroup 5 0x1e2421e80c31ee60a52000c1a7001600dc00081e3001600dc1cc80350042010c034806703ba1d8c01e40119446289c3908a1c8013322401a801100ba00240038f6d00f617f420d852900b500460088f9a804b00cc012914080e73b940398ed48103038c52c401d803a3aba03fca3d041a2b9a03ec1a91cc101ce1338dda80e342340f2406f80fa096464f406b801600aa000c2a30001007e00f800080d30a5c0004067854a0002031c24d00010136026800080bf017c000406183c2000202ec26f0001016e1a8800080af0d9400040218042000202ac82d0001014e62c8000809f031c0004049abfa0002022d1990001010e8c880008077472c0004039a11e000201bd003000100d62e580008067169c00040318b9e0002016c4f5000100ae2f68000804f17a400040258b52000200ece9f001e36f200dc65b1ece404c17a4017818a283200ac0010b0e16042f4858d0b16001406f400b8fda00060168285003600ac0738017012e00540058001004e0444143819502f2066c01d8fed009e24b200bc01501ce006c015868d001a00040418149028e0404053868d1e9e045c149828f072e4be200ac01b0056039c000801d012e023400b80150ba603f4654822f289d005600d802b02a6174c00580e7001a000400a831b028a08140b681b1019e09cc1368032802f006c01580e7011a025c0a9800d042a46148758f6d0ed217f430380171952184c366401d8d1a003404180a71e9e0a4c1cb8025003900b6073801b0056003408c400b81ce006c0158001010601ac47b83f1214e03f400592950ad631bc38880fe8017006c01590a701fa40ac03483f10002020c47b80e7001a00c40d8821b010a00b41b8800b13922cb4070826d04e500c600d802b214e03f4815806907e201ac3cc80e7001a000410a81bb02aa143c0a780810fc20c9499182eb28b60b0431a9401078226e41ee4017801a32a400b402d808200d200ec68d001a051c0a4801d013a516a00ec1470eea1da40a0801d19510096346800d02e2025c6d481250eea0b9c0a3401d811a00d200dc0e700861f843468019021a006c01c8025072e1cf41ab804503064f948fc80011f0a3c1c4e0850d0e92501c46d801c804b010c3f08019021a00e43e9801b004a05dc11e80370ba6142c0f581a702ae00b412b80310a4e05a408a40378032010c3f08025021a00041ad803b021a00da012c0010222021c00c80d50fc20092021c10d0086000400a80450222021c38d8024808b0434190801a8087043400d868d07361e245ba832501421cf43a48019006f011400e402586b2010c11e8037021a006c3c78019050a0f241848045032a) (ReplayFast.packedGroup 4 0x1400686eb00621a143468013003500760028f6f08ba00e200dc001014654cc03280231d6500660028001001a258cb01868d01460ad2009c035000a1bac00d86850cf654cc03740078c1232140f740038de20072000c03700d60034000896300d6000c016800700a63e3a003c0030d1a004c0038019020a0004001960301d50066009800100d6000cb0186f1005a003400c4007800e000403580032c061bc4006802d00ca368409380188027000403580032c060034017802d038e01940478a1e800f01ac016800d000200bc00f80f100061bc4b01807500ca1bac03986f5025a001c53186d50d1a28f4487803b0025007e03580030002580c03a80650de2003401680d7003329640bc834e800f1bac37a80f4800700040058003000e1e243c591c900e2030a003c003000200640058399000e030c8e484350f0218242fe80490e8d001e1c9800100d6003400c835b001600bc0168c89007a001c00f841c800f1e047b9839b0732001c023804b206a05e401f8ee71cee395c747861d00a244ca01fce591cf2386c77583291686287405e8ac6807b01241fa40038116002c035802d0f16000c02091f0800701ac000800b001a00641ad804902f20004035800d007e42240168ecb017e29640018058802f00341108a59002e0922010c00b0d1a))) (q (ReplayFast.packedGroup 3 0x1c019800b004d001e15a82231a3e00a405280590102049c52d80bf02f23b2a001c013006200040168223000a00340058045008615f40018063000e347c014878d014a0164040812714b602fc8ba8a0c800f004c001800b0062010c022802d000a030c012823f002e3682001c00b0062010c0228001001a1c6c00a8055005a088c00280070032006c00485570df206dc82995511eda026c1778ce325960ce4051800300da01f4791807880370054018802d000a0004006803904fa3e6464184c127fa01342ae95df03690066018800522aa36e483b4013806200b400286f5004e017c0198f8f0032007403086590de2) (q (ReplayFast.packedGroup 2 0xe5c50f4007806201540038005000200b4111800300ee01d4006800b0086015c18a89fd036a00243be83f51cbe003c72a40098016398c008868d1cbe1e0413490531cad000e00180078016013a001c001005a088c002800d0006001c7b386210cee0064170807e800f0014000802d001a000c4b180130062) (ReplayFast.packedGroup 1 0x1600ac0068005005a000c0038001044601dc03a80090c2a008450f400980ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36494 : (runProg 6 (evenMask 217) (s36494,get4 s36494 0) p36494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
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
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [12] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h39 h44 h79 h80 h88 h96 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z767 79),(R (R Z4740 u32 32) u96 96),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5718 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6966,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3613,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1025,(R (R (R Z4941 u20 20) u32 32) u96 96),Z1025,Z1025⟩,⟨(R Z1920 u103 103),(R (R Z6076 u44 44) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2662 124),(R (R Z7547 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u79 Z331 79),Z3816,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5129,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2083,Z6432,Z2083,Z2083⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨Z500,(R Z4280 u20 20),Z500,Z500⟩,⟨Z1416,(R (R Z5454 u32 32) u96 96),Z1416,Z1416⟩,⟨(R u109 Z2316 109),(R (R Z6649 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4789 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,Z5760,Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R (R Z7009 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3682,Z191,Z191⟩,⟨(R u93 Z1076 93),(R (R Z5002 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1954,Z6164,Z1954,Z1954⟩,⟨(R u113 Z2720 113),(R Z7646 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3877,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1319,Z5160,Z1319,Z1319⟩,⟨(R Z2158 u44 44),(R Z6489 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2965⟩,⟨⟨Z542,(R (R Z4428 u32 32) u96 96),Z542,Z542⟩,⟨(R u29 Z1471 29),Z5527,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),(R (R Z6724 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z4824,Z927,Z927⟩,⟨Z1819,(R (R Z5926 u44 44) u108 108),Z1819,Z1819⟩,⟨Z2574,Z7151,Z2574,Z2574⟩⟩,⟨⟨Z265,Z3724,Z265,Z265⟩,⟨Z1138,Z5046,Z1138,Z1138⟩,⟨(R u39 Z1981 39),Z6224,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2774 120),Z7691,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z401 u80 80),Z3999,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1345,(R Z5342 u20 20),Z1345,Z1345⟩,⟨Z2189,Z6548,Z2189,Z2189⟩,Z2990⟩,⟨⟨Z567,(R (R Z4530 u32 32) u96 96),Z567,Z567⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5601 u32 32) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6828 u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z968,(R (R Z4857 u32 32) u96 96),Z968,Z968⟩,⟨Z1854,Z6008,Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R (R Z7274 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z289,Z3767,Z289,Z289⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨(R u39 Z2032 39),Z6368,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2831,(R (R Z7776 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z472,(R (R Z4078 u32 32) u96 96),Z472,Z472⟩,⟨Z1380,(R Z5381 u20 20),Z1380,Z1380⟩,⟨(R Z2240 u108 108),(R (R Z6601 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z615 u108 108),Z4599,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1564 29),(R (R Z5661 u32 32) u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,(R (R Z6868 u44 44) u108 108),Z2469,Z2469⟩,(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4755,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1730,(R (R Z5724 u32 32) u96 96),Z1730,Z1730⟩,⟨(R u113 Z2512 113),(R Z6974 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z177,Z3635,Z177,Z177⟩,⟨Z1035,(R (R Z4955 u32 32) u96 96),Z1035,Z1035⟩,⟨Z1934,Z6092,Z1934,Z1934⟩,⟨(R u120 Z2667 120),(R (R (R Z7571 u44 44) u88 88) u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3843,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1255 29),(R (R Z5138 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2096 45),Z6445,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z504,Z4318,Z504,Z504⟩,⟨Z1441,(R (R Z5459 u32 32) u96 96),Z1441,Z1441⟩,⟨(R u109 Z2322 109),Z6660,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,(R Z4798 u20 20),Z883,Z883⟩,⟨(R u39 Z1772 39),Z5800,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u49 Z2530 49),(R (R Z7020 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,(R (R Z5007 u32 32) u96 96),Z1091,Z1091⟩,⟨Z1963,Z6192,Z1963,Z1963⟩,⟨Z2754,(R Z7655 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u16 Z368 16),Z3881,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1327,Z5192,Z1327,Z1327⟩,⟨Z2170,(R (R Z6508 u44 44) u108 108),Z2170,Z2170⟩,(R u124 Z2973 124)⟩,⟨⟨Z546,(R (R Z4472 u32 32) u96 96),Z546,Z546⟩,⟨(R u29 Z1480 29),(R (R Z5535 u32 32) u96 96),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2357 109),Z6753,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3534,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z931,Z4831,Z931,Z931⟩,⟨Z1825,Z5960,Z1825,Z1825⟩,⟨(R u49 Z2578 49),(R (R Z7181 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z270,Z3738,Z270,Z270⟩,⟨(R Z1143 u88 88),(R Z5076 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1989 39),Z6256,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2778,Z7733,Z2778,Z2778⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4015,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1350,(R Z5354 u20 20),Z1350,Z1350⟩,⟨(R Z2210 u44 44),Z6564,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2999⟩,⟨⟨(R u16 Z576 16),(R (R Z4534 u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1507 29),(R (R Z5607 u32 32) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6833,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z972,Z4869,Z972,Z972⟩,⟨(R Z1865 u108 108),Z6024,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2617 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z293,Z3793,Z293,Z293⟩,⟨Z1186,Z5105,Z1186,Z1186⟩,⟨(R u39 Z2039 39),Z6384,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2869 120),(R (R Z7781 u44 44) u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z478,Z4095,Z478,Z478⟩,⟨Z1395,Z5419,Z1395,Z1395⟩,⟨(R u45 Z2300 45),Z6612,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3038⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4655,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5673,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6890,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z792 16),Z4759,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1750,(R (R Z5737 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u113 Z2516 113),(R Z6981 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z183,Z3656,Z183,Z183⟩,⟨Z1039,Z4972,Z1039,Z1039⟩,⟨Z1941,Z6128,Z1941,Z1941⟩,⟨(R u124 Z2674 124),(R (R Z7605 u44 44) u108 108),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u16 Z355 16),Z3856,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1292 93),(R (R Z5143 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z6464 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z508,Z4330,Z508,Z508⟩,⟨(R u124 Z1448 124),Z5468,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2329,Z6680,Z2329,Z2329⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z907 u20 20),(R (R Z4802 u32 32) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1799,Z5806,Z1799,Z1799⟩,⟨(R u113 Z2551 113),(R (R Z7100 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,Z5022,Z1108,Z1108⟩,⟨Z1969,Z6201,Z1969,Z1969⟩,⟨(R u120 Z2763 120),(R (R (R Z7668 u44 44) u88 88) u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z372,Z3885,Z372,Z372⟩,⟨Z1331,(R Z5317 u20 20),Z1331,Z1331⟩,⟨Z2181,Z6524,Z2181,Z2181⟩,Z2979⟩,⟨⟨(R u79 Z551 79),Z4507,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1486 93),(R (R Z5541 u32 32) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R (R Z6799 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,Z4840,Z936,Z936⟩,⟨Z1834,Z5980,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R (R Z7241 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,Z3758,Z281,Z281⟩,⟨(R Z1147 u88 88),(R Z5081 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1998 39),Z6276,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2802,(R (R Z7748 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z440 65),Z4027,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R (R (R Z5367 u20 20) u32 32) u96 96),Z1356,Z1356⟩,⟨(R Z2214 u44 44),Z6579,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3017⟩,⟨⟨(R Z589 u44 44),(R (R Z4547 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1531 93),Z5633,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3581,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z983,Z4887,Z983,Z983⟩,⟨(R Z1869 u108 108),Z6037,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z7505 u44 44) u88 88) u108 108),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z297,Z3799,Z297,Z297⟩,⟨(R Z1195 u88 88),Z5115,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 Z2068 120),(R Z6404 u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2878 120),(R (R Z7800 u44 44) u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z489,(R (R Z4148 u32 32) u96 96),Z489,Z489⟩,⟨Z1404,Z5430,Z1404,Z1404⟩,⟨(R u45 Z2305 45),(R (R Z6629 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 Z3080 124)⟩,⟨⟨Z696,Z4687,Z696,Z696⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5691,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2490 49),Z6909,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4767,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R (R Z5745 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2522,(R (R Z7002 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z187,Z3675,Z187,Z187⟩,⟨(R u29 Z1044 29),Z4986,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1947,(R (R Z6141 u44 44) u108 108),Z1947,Z1947⟩,⟨(R u113 Z2708 113),(R (R Z7617 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z3873,Z360,Z360⟩,⟨Z1307,Z5151,Z1307,Z1307⟩,⟨Z2144,(R Z6476 u88 88),Z2144,Z2144⟩,Z2953⟩,⟨⟨Z512,(R (R Z4379 u32 32) u96 96),Z512,Z512⟩,⟨(R u124 Z1455 124),Z5498,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2333 45),Z6707,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨Z61,Z3501,Z61,Z61⟩,⟨Z923,Z4812,Z923,Z923⟩,⟨(R Z1814 u103 103),Z5852,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),(R Z7112 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z257,Z3718,Z257,Z257⟩,⟨Z1119,Z5037,Z1119,Z1119⟩,⟨Z1974,Z6211,Z1974,Z1974⟩,⟨Z2770,(R (R (R Z7672 u44 44) u88 88) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z383,Z3892,Z383,Z383⟩,⟨Z1337,(R Z5331 u20 20),Z1337,Z1337⟩,⟨(R Z2185 u108 108),Z6540,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u79 Z557 79),(R (R Z4520 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1492 93),Z5576,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),(R Z6820 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z958 u20 20),(R (R Z4850 u32 32) u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1845,Z5996,Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z7259,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,Z3762,Z285,Z285⟩,⟨Z1154,Z5088,Z1154,Z1154⟩,⟨(R u39 Z2002 39),Z6352,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2817 120),(R (R Z7752 u44 44) u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4044,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1360,(R Z5373 u20 20),Z1360,Z1360⟩,⟨(R Z2236 u108 108),Z6592,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3028 124)⟩,⟨⟨Z605,(R (R Z4552 u32 32) u96 96),Z605,Z605⟩,⟨(R u93 Z1535 93),(R (R Z5654 u32 32) u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u16 Z2445 16),(R (R Z6864 u44 44) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,(R (R (R Z3289 u32 32) u56 56) u60 60)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3593,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1017,(R (R Z4910 u32 32) u96 96),Z1017,Z1017⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6060,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7533,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z303,Z3809,Z303,Z303⟩,⟨(R Z1199 u88 88),Z5122,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2073 120),Z6420,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7825 u44 44) u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z496,(R (R (R Z4272 u20 20) u32 32) u96 96),Z496,Z496⟩,⟨Z1409,Z5442,Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R (R Z6640 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3089 124)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4708,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5711 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2499 49),(R Z6959 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3351,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4741,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1712,(R (R Z5719 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R Z6971 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3620,Z172,Z172⟩,⟨Z1029,(R Z4942 u20 20),Z1029,Z1029⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨(R u124 Z2663 124),(R (R Z7549 u44 44) u108 108),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z332,Z3817,Z332,Z332⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),Z5132,(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨(R u45 Z2084 45),Z6436,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u49 Z2895 49)⟩,⟨⟨Z501,(R Z4288 u20 20),Z501,Z501⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5455 u32 32) u96 96),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),(R (R Z6651 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4792 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,Z5781,Z1763,Z1763⟩,⟨(R u49 Z2527 49),Z7014,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z192,Z3683,Z192,Z192⟩,⟨(R u93 Z1077 93),(R (R Z5003 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z6180,Z1957,Z1957⟩,⟨Z2731,(R Z7651 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z365,Z3878,Z365,Z365⟩,⟨Z1321,Z5164,Z1321,Z1321⟩,⟨(R Z2159 u44 44),Z6496,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2966⟩,⟨⟨(R u79 Z543 79),Z4451,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u29 Z1475 29),Z5531,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),(R Z6736 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3179⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,(R (R Z4827 u32 32) u96 96),Z928,Z928⟩,⟨Z1821,Z5938,Z1821,Z1821⟩,⟨Z2575,(R (R Z7152 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z266,Z3733,Z266,Z266⟩,⟨Z1139,Z5056,Z1139,Z1139⟩,⟨(R u39 Z1983 39),Z6228,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2775 120),(R (R Z7698 u44 44) u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4006 u32 32) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1347,(R Z5343 u20 20),Z1347,Z1347⟩,⟨Z2203,Z6552,Z2203,Z2203⟩,Z2991⟩,⟨⟨(R u16 Z570 16),(R (R Z4531 u32 32) u96 96),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1500,(R (R Z5602 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z6829,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3235⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,(R (R Z4858 u32 32) u96 96),Z969,Z969⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,Z3769,Z290,Z290⟩,⟨Z1172,Z5101,Z1172,Z1172⟩,⟨(R u39 Z2034 39),(R (R Z6373 u44 44) u108 108),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2839 u103 103),(R (R Z7777 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z473,(R (R Z4079 u32 32) u96 96),Z473,Z473⟩,⟨Z1383,(R Z5383 u20 20),Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R (R Z6603 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3033 124)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4603,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1566 29),(R (R Z5662 u32 32) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2475,Z6873,Z2475,Z2475⟩,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 (R Z776 u77 77) 79),Z4756,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1735,(R (R Z5732 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u113 Z2513 113),(R (R (R Z6975 u44 44) u88 88) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z3639,Z178,Z178⟩,⟨(R Z1036 u88 88),Z4959,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1936,Z6096,Z1936,Z1936⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7572 u88 88),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z349 u103 103),Z3847,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z5139 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R Z6452 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z505,(R (R Z4326 u32 32) u96 96),Z505,Z505⟩,⟨Z1442,(R (R Z5462 u32 32) u96 96),Z1442,Z1442⟩,⟨(R u109 Z2323 109),Z6664,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z900,Z4799,Z900,Z900⟩,⟨(R u39 Z1782 39),Z5801,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2531 49),(R (R Z7021 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R (R Z5010 u32 32) u96 96),Z1095,Z1095⟩,⟨Z1964,Z6196,Z1964,Z1964⟩,⟨(R Z2756 u56 56),(R Z7659 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z369,Z3882,Z369,Z369⟩,⟨Z1328,(R Z5313 u20 20),Z1328,Z1328⟩,⟨Z2171,Z6512,Z2171,Z2171⟩,(R u124 Z2975 124)⟩,⟨⟨Z547,Z4479,Z547,Z547⟩,⟨(R u29 Z1483 29),(R (R Z5536 u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),(R (R Z6757 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,Z4836,Z932,Z932⟩,⟨Z1828,Z5964,Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z7206,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z275,Z3739,Z275,Z275⟩,⟨(R Z1144 u88 88),(R (R (R Z5077 u20 20) u32 32) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1990 39),Z6260,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2780,(R (R Z7734 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z406,Z4016,Z406,Z406⟩,⟨Z1353,(R (R (R Z5363 u20 20) u32 32) u96 96),Z1353,Z1353⟩,⟨(R Z2211 u44 44),Z6572,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3011⟩,⟨⟨(R u16 Z577 16),(R (R Z4535 u32 32) u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1508 29),Z5618,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z6835,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,Z4871,Z979,Z979⟩,⟨(R Z1866 u108 108),Z6028,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2626,Z7356,Z2626,Z2626⟩⟩,⟨⟨Z294,Z3794,Z294,Z294⟩,⟨Z1190,Z5106,Z1190,Z1190⟩,⟨Z2041,Z6388,Z2041,Z2041⟩,⟨(R u120 Z2872 120),Z7784,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z479,(R (R Z4145 u32 32) u96 96),Z479,Z479⟩,⟨Z1396,(R (R Z5420 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u45 Z2301 45),Z6616,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3043⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4667,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1592 93),Z5674,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2485 u80 80),Z6892,(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 Z795 16),Z4761,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1751,(R (R Z5738 u32 32) u96 96),Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z6993,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z184,Z3671,Z184,Z184⟩,⟨(R Z1040 u88 88),Z4973,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1943,Z6132,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7611,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,Z3861,Z356,Z356⟩,⟨(R u93 Z1293 93),(R (R Z5146 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z6465 u44 44) u88 88) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2942⟩,⟨⟨Z509,Z4334,Z509,Z509⟩,⟨(R u124 Z1449 124),Z5472,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2330 45),Z6692,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,Z4803,Z920,Z920⟩,⟨Z1800,Z5809,Z1800,Z1800⟩,⟨(R u113 Z2552 113),(R Z7107 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3713,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1111,Z5027,Z1111,Z1111⟩,⟨Z1971,Z6203,Z1971,Z1971⟩,⟨(R u120 Z2764 120),(R (R (R Z7669 u44 44) u88 88) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u16 Z373 16),Z3886,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1332,(R Z5328 u20 20),Z1332,Z1332⟩,⟨Z2182,Z6533,Z2182,Z2182⟩,(R u124 Z2983 124)⟩,⟨⟨Z554,(R (R Z4515 u32 32) u96 96),Z554,Z554⟩,⟨(R u93 Z1488 93),Z5546,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z6807,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z953,Z4842,Z953,Z953⟩,⟨Z1837,(R Z5984 u88 88),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7249,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z282,Z3759,Z282,Z282⟩,⟨Z1148,(R Z5082 u20 20),Z1148,Z1148⟩,⟨(R u39 Z1999 39),Z6280,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2805,(R (R Z7749 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z441 65),Z4028,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,(R (R (R Z5368 u20 20) u32 32) u96 96),Z1357,Z1357⟩,⟨Z2215,Z6580,Z2215,Z2215⟩,Z3018⟩,⟨⟨Z593,(R (R Z4548 u32 32) u96 96),Z593,Z593⟩,⟨(R u93 Z1532 93),Z5636,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6855,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3585,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z985,Z4888,Z985,Z985⟩,⟨(R Z1870 u108 108),Z6048,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7511 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z298,Z3800,Z298,Z298⟩,⟨(R Z1196 u88 88),(R (R Z5116 u32 32) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2069,Z6408,Z2069,Z2069⟩,⟨(R u120 Z2880 120),(R (R Z7818 u44 44) u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z491,Z4167,Z491,Z491⟩,⟨Z1406,(R (R Z5432 u32 32) u96 96),Z1406,Z1406⟩,⟨(R u45 Z2306 45),(R (R Z6632 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3082 124)⟩,⟨⟨Z714,Z4703,Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5701,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),Z6950,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3454,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4785 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,(R (R Z5746 u32 32) u96 96),Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z7003,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z188,Z3677,Z188,Z188⟩,⟨(R u29 Z1056 29),(R (R Z4991 u32 32) u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1948,(R (R Z6144 u44 44) u108 108),Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R Z7635 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3874,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1315,Z5156,Z1315,Z1315⟩,⟨Z2146,(R Z6480 u88 88),Z2146,Z2146⟩,Z2956⟩,⟨⟨Z522,Z4403,Z522,Z522⟩,⟨(R u124 Z1459 124),(R (R Z5510 u32 32) u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2334 45),(R Z6719 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,Z4814,Z924,Z924⟩,⟨Z1815,Z5868,Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z7120,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z3719,Z261,Z261⟩,⟨Z1120,Z5040,Z1120,Z1120⟩,⟨Z1975,Z6213,Z1975,Z1975⟩,⟨(R u120 Z2771 120),(R Z7677 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z386,Z3980,Z386,Z386⟩,⟨Z1341,(R Z5339 u20 20),Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R (R Z6541 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z2987 124)⟩,⟨⟨Z562,(R (R Z4526 u32 32) u96 96),Z562,Z562⟩,⟨(R u93 Z1493 93),(R (R Z5587 u32 32) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2381,(R Z6821 u88 88),Z2381,Z2381⟩,Z3216⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3547,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z959 u20 20),(R (R Z4852 u32 32) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1848,Z6000,Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z7260,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z286,Z3763,Z286,Z286⟩,⟨Z1155,Z5090,Z1155,Z1155⟩,⟨(R u39 Z2003 39),(R Z6356 u88 88),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2818 120),(R (R Z7753 u44 44) u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z459,Z4063,Z459,Z459⟩,⟨Z1368,(R Z5375 u20 20),Z1368,Z1368⟩,⟨(R Z2237 u108 108),Z6596,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z612 u80 80),Z4554,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z5656 u32 32) u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u16 Z2451 16),(R (R Z6865 u44 44) u108 108),(R u16 Z2451 16),(R u16 Z2451 16)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3594,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1018,Z4912,Z1018,Z1018⟩,⟨(R u109 Z1905 109),Z6064,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7534,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u39 Z310 39),Z3810,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1200,Z5126,Z1200,Z1200⟩,⟨(R u120 Z2075 120),(R (R Z6421 u44 44) u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7829 u44 44) u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z497,(R Z4273 u20 20),Z497,Z497⟩,⟨Z1410,(R (R Z5443 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R (R Z6641 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3091 124)⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4731,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5712 u32 32) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6961,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4744,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1723,(R (R Z5720 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R Z6972 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z173,Z3632,Z173,Z173⟩,⟨Z1030,(R Z4943 u20 20),Z1030,Z1030⟩,⟨Z1925,Z6084,Z1925,Z1925⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7551 u44 44) u108 108),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u79 Z334 79),Z3823,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),Z5136,(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨(R u45 Z2090 45),Z6440,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u49 Z2901 49)⟩,⟨⟨Z502,(R Z4308 u20 20),Z502,Z502⟩,⟨(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R Z5457 u32 32) u96 96),(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R (R Z1438 u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2319 109),(R (R Z6652 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨⟨Z35,Z3471,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4794 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z5782,Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R (R Z7016 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,Z3684,Z193,Z193⟩,⟨(R u93 Z1082 93),(R (R Z5005 u32 32) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,Z6184,Z1960,Z1960⟩,⟨Z2734,(R (R (R Z7653 u44 44) u88 88) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z366,Z3879,Z366,Z366⟩,⟨Z1322,Z5173,Z1322,Z1322⟩,⟨(R Z2160 u44 44),Z6500,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R Z2968 u60 60)⟩,⟨⟨(R u79 Z544 79),(R (R Z4470 u32 32) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1477 29),(R (R Z5532 u32 32) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z6737,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,Z4828,Z929,Z929⟩,⟨Z1822,Z5942,Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R (R Z7154 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,Z3735,Z267,Z267⟩,⟨Z1140,(R Z5074 u20 20),Z1140,Z1140⟩,⟨(R u39 Z1984 39),Z6240,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2776 120),Z7699,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4007 u32 32) u96 96),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1348,(R (R (R Z5352 u20 20) u32 32) u96 96),Z1348,Z1348⟩,⟨Z2206,Z6556,Z2206,Z2206⟩,Z2992⟩,⟨⟨(R u16 Z571 16),(R (R Z4532 u32 32) u96 96),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1505 29),(R (R Z5603 u32 32) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6830,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z970,Z4859,Z970,Z970⟩,⟨Z1857,Z6016,Z1857,Z1857⟩,⟨(R u113 Z2615 113),Z7289,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z291,Z3773,Z291,Z291⟩,⟨Z1173,Z5103,Z1173,Z1173⟩,⟨(R u39 Z2035 39),(R (R Z6376 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2867 120),(R (R Z7778 u44 44) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z475,(R (R Z4080 u32 32) u96 96),Z475,Z475⟩,⟨Z1386,(R Z5389 u20 20),Z1386,Z1386⟩,⟨(R u45 Z2298 45),(R (R Z6604 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3034 124)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4619,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1568 29),Z5670,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2482 u108 108),Z6887,(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 Z788 16),(R (R Z4757 u32 32) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1736,(R (R Z5733 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u113 Z2514 113),(R Z6976 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z179,Z3642,Z179,Z179⟩,⟨(R Z1037 u88 88),Z4965,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1937,Z6116,Z1937,Z1937⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7590 u44 44) u108 108),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z353,Z3850,Z353,Z353⟩,⟨(R u93 Z1286 93),(R (R Z5141 u32 32) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R Z6456 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z506,(R (R Z4327 u32 32) u96 96),Z506,Z506⟩,⟨(R u124 Z1443 124),(R (R Z5463 u32 32) u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2325 109),Z6668,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z905 u20 20),Z4800,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u39 Z1783 39),Z5802,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2532 49),Z7031,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1099,(R (R Z5011 u32 32) u96 96),Z1099,Z1099⟩,⟨Z1966,Z6199,Z1966,Z1966⟩,⟨(R Z2757 u56 56),(R Z7666 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z370 16),Z3883,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1329,(R Z5314 u20 20),Z1329,Z1329⟩,⟨Z2179,Z6516,Z2179,Z2179⟩,(R u124 Z2976 124)⟩,⟨⟨Z548,Z4487,Z548,Z548⟩,⟨(R u93 Z1484 93),(R (R Z5537 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z6768,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z933,(R (R Z4838 u32 32) u96 96),Z933,Z933⟩,⟨Z1830,Z5968,Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z7219,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z3741,Z276,Z276⟩,⟨(R Z1145 u88 88),(R Z5078 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1993 39),(R (R Z6268 u44 44) u108 108),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2785,Z7740,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z415 1),Z4023,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1354,(R (R (R Z5364 u20 20) u32 32) u96 96),Z1354,Z1354⟩,⟨(R Z2212 u44 44),(R (R Z6573 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3012⟩,⟨⟨Z579,(R (R Z4536 u32 32) u96 96),Z579,Z579⟩,⟨(R u29 Z1509 29),Z5623,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,Z4874,Z980,Z980⟩,⟨Z1867,Z6029,Z1867,Z1867⟩,⟨Z2628,(R (R Z7382 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z295,Z3795,Z295,Z295⟩,⟨Z1192,Z5109,Z1192,Z1192⟩,⟨Z2043,Z6392,Z2043,Z2043⟩,⟨(R u120 Z2874 120),Z7786,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z486,(R (R Z4146 u32 32) u96 96),Z486,Z486⟩,⟨Z1401,Z5421,Z1401,Z1401⟩,⟨(R u45 Z2302 45),Z6620,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3051⟩,⟨⟨Z671,Z4671,Z671,Z671⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5675,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6894 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u16 (R Z798 u15 15) 16) u32 32),Z4763,(R (R u16 (R Z798 u15 15) 16) u32 32),(R (R u16 (R Z798 u15 15) 16) u32 32)⟩,⟨Z1753,(R (R Z5741 u32 32) u96 96),Z1753,Z1753⟩,⟨(R u113 Z2519 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z185,Z3672,Z185,Z185⟩,⟨(R Z1041 u88 88),Z4977,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1945,Z6136,Z1945,Z1945⟩,⟨(R u49 Z2687 49),(R (R Z7612 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3866,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1299 93),(R (R Z5147 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,(R (R (R Z6468 u44 44) u88 88) u108 108),Z2133,Z2133⟩,Z2946⟩,⟨⟨Z510,Z4351,Z510,Z510⟩,⟨Z1453,Z5476,Z1453,Z1453⟩,⟨(R u45 Z2331 45),Z6696,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,Z4804,Z921,Z921⟩,⟨(R Z1812 u103 103),Z5845,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),(R Z7108 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3715,Z247,Z247⟩,⟨Z1114,Z5028,Z1114,Z1114⟩,⟨Z1972,(R (R Z6205 u44 44) u108 108),Z1972,Z1972⟩,⟨Z2768,(R (R (R Z7670 u44 44) u88 88) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z376,Z3888,Z376,Z376⟩,⟨Z1333,(R (R (R Z5329 u20 20) u32 32) u96 96),Z1333,Z1333⟩,⟨(R Z2183 u108 108),Z6535,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u79 Z555 79),(R (R Z4516 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1489 93),Z5554,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z6818 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3543,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z954,Z4847,Z954,Z954⟩,⟨(R Z1839 u44 44),Z5988,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2591 49),(R (R Z7250 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z283,Z3760,Z283,Z283⟩,⟨Z1149,(R Z5086 u20 20),Z1149,Z1149⟩,⟨(R u39 Z2000 39),Z6288,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u39 Z2807 39),(R (R Z7750 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z446 65),Z4031,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,(R (R (R Z5371 u20 20) u32 32) u96 96),Z1358,Z1358⟩,⟨Z2231,Z6584,Z2231,Z2231⟩,(R Z3023 u60 60)⟩,⟨⟨Z594,(R (R Z4550 u32 32) u96 96),Z594,Z594⟩,⟨(R u93 Z1533 93),Z5652,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z6856 u44 44) u108 108),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3267⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z986,Z4903,Z986,Z986⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7524 u44 44) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z299,Z3803,Z299,Z299⟩,⟨(R Z1197 u88 88),Z5118,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2070 120),Z6412,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2883 120),(R (R Z7819 u44 44) u108 108),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z492,(R Z4259 u20 20),Z492,Z492⟩,⟨Z1407,Z5433,Z1407,Z1407⟩,⟨(R u45 Z2308 45),(R (R Z6633 u44 44) u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 Z3085 124)⟩,⟨⟨Z717,Z4704,Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5708 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2493 49),(R (R Z6952 u44 44) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3455,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4786 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1760,(R (R Z5752 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u49 Z2524 49),Z7004,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3679,Z189,Z189⟩,⟨(R u29 Z1057 29),Z4993,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1949,Z6148,Z1949,Z1949⟩,⟨(R u113 Z2714 113),(R Z7643 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3875,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1316,Z5158,Z1316,Z1316⟩,⟨Z2156,(R Z6484 u88 88),Z2156,Z2156⟩,Z2963⟩,⟨⟨(R u79 Z539 79),(R (R Z4426 u32 32) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1460 u96 96),(R (R Z5521 u32 32) u96 96),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2335 45),Z6720,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z925,(R (R Z4815 u32 32) u96 96),Z925,Z925⟩,⟨(R Z1817 u103 103),Z5874,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,Z3721,Z262,Z262⟩,⟨Z1128,Z5041,Z1128,Z1128⟩,⟨Z1976,Z6216,Z1976,Z1976⟩,⟨(R u120 Z2772 120),Z7688,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z392,Z3992,Z392,Z392⟩,⟨Z1342,(R Z5340 u20 20),Z1342,Z1342⟩,⟨Z2187,(R (R Z6543 u44 44) u108 108),Z2187,Z2187⟩,(R u124 Z2988 124)⟩,⟨⟨Z565,(R (R Z4527 u32 32) u96 96),Z565,Z565⟩,⟨(R u93 Z1495 93),(R (R Z5598 u32 32) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R (R (R Z6822 u44 44) u88 88) u108 108),Z2382,Z2382⟩,Z3220⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z960 u20 20),(R (R Z4853 u32 32) u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1850,(R (R Z6001 u44 44) u108 108),Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R (R Z7265 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z287,Z3764,Z287,Z287⟩,⟨Z1158,(R (R Z5091 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2030,Z6360,Z2030,Z2030⟩,⟨(R u120 Z2820 120),Z7758,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z466,Z4067,Z466,Z466⟩,⟨Z1369,(R Z5376 u20 20),Z1369,Z1369⟩,⟨(R Z2238 u108 108),Z6599,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4556,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1552 u96 96),(R (R Z5657 u32 32) u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u16 Z2455 16),(R (R Z6866 u44 44) u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3595,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1019,Z4916,Z1019,Z1019⟩,⟨(R u109 Z1906 109),Z6068,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2660 120),(R (R Z7539 u44 44) u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3811,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1204,(R (R Z5127 u32 32) u96 96),Z1204,Z1204⟩,⟨(R u120 Z2076 120),(R (R Z6424 u44 44) u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨Z498,(R Z4274 u20 20),Z498,Z498⟩,⟨Z1411,Z5447,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R (R Z6644 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3093 124)⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4733,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5715 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6962,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4754,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1729,(R (R Z5723 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u113 Z2511 113),(R Z6973 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z175,Z3633,Z175,Z175⟩,⟨Z1031,Z4954,Z1031,Z1031⟩,⟨Z1931,Z6088,Z1931,Z1931⟩,⟨(R u120 Z2666 120),(R Z7568 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3830,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1254,Z5137,Z1254,Z1254⟩,⟨(R u45 Z2095 45),Z6444,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u49 Z2908 49)⟩,⟨⟨Z503,Z4315,Z503,Z503⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R Z5458 u32 32) u96 96),(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2320 109),Z6656,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3473,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4797 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1770 39),Z5797,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2529 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3686,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R (R Z5006 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1962,(R Z6188 u88 88),Z1962,Z1962⟩,⟨Z2742,(R Z7654 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z367 16),Z3880,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1323,Z5182,Z1323,Z1323⟩,⟨(R Z2162 u44 44),(R (R Z6505 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u79 Z545 79),(R (R Z4471 u32 32) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1478 29),(R (R Z5533 u32 32) u96 96),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2356 109),(R (R Z6741 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3182⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z930,Z4829,Z930,Z930⟩,⟨Z1824,Z5956,Z1824,Z1824⟩,⟨(R u49 Z2577 49),Z7177,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z268,Z3737,Z268,Z268⟩,⟨(R Z1142 u88 88),(R Z5075 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1987 39),(R Z6248 u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2777,(R (R Z7712 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4008 u32 32) u96 96),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1349,(R Z5353 u20 20),Z1349,Z1349⟩,⟨Z2209,Z6560,Z2209,Z2209⟩,Z2997⟩,⟨⟨Z573,(R (R Z4533 u32 32) u96 96),Z573,Z573⟩,⟨(R u29 Z1506 29),(R (R Z5606 u32 32) u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),(R (R Z6832 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3254⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z971,Z4867,Z971,Z971⟩,⟨Z1860,Z6020,Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R (R Z7346 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z3774,Z292,Z292⟩,⟨Z1174,(R (R Z5104 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u39 Z2037 39),Z6380,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2868 120),(R (R Z7779 u44 44) u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,⟨Z1394,(R Z5417 u20 20),Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z6608,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4651,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),Z5671,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6888,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(R u124 (R u120 Z3301 120) 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 Z790 16),Z4758,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1749,(R (R Z5736 u32 32) u96 96),Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R Z6980 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z181,Z3649,Z181,Z181⟩,⟨(R Z1038 u88 88),(R (R Z4968 u32 32) u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1940,Z6120,Z1940,Z1940⟩,⟨(R u120 Z2673 120),(R (R Z7598 u44 44) u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z354,Z3854,Z354,Z354⟩,⟨(R u93 Z1287 93),(R (R Z5142 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z6460 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z507,(R (R Z4328 u32 32) u96 96),Z507,Z507⟩,⟨Z1447,Z5464,Z1447,Z1447⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6676,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),Z4801,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1789,Z5805,Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R Z7041 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,Z5015,Z1107,Z1107⟩,⟨Z1967,Z6200,Z1967,Z1967⟩,⟨(R u120 Z2762 120),(R (R (R Z7667 u44 44) u88 88) u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u16 Z371 16),Z3884,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1330,(R (R (R Z5316 u20 20) u32 32) u96 96),Z1330,Z1330⟩,⟨Z2180,Z6520,Z2180,Z2180⟩,Z2978⟩,⟨⟨(R u79 Z550 79),Z4495,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1485 93),(R (R Z5540 u32 32) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R (R Z6772 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3205⟩⟩,⟨⟨⟨Z87,Z3539,Z87,Z87⟩,⟨Z934,Z4839,Z934,Z934⟩,⟨Z1831,Z5976,Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R Z7227 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z3756,Z277,Z277⟩,⟨Z1146,(R Z5079 u20 20),Z1146,Z1146⟩,⟨(R u39 Z1996 39),Z6272,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2787,(R (R Z7741 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4024,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R (R (R Z5366 u20 20) u32 32) u96 96),Z1355,Z1355⟩,⟨(R Z2213 u44 44),(R (R Z6576 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3015⟩,⟨⟨(R u16 Z582 16),(R (R Z4546 u32 32) u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1510 29),Z5624,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6847,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z981,Z4875,Z981,Z981⟩,⟨(R Z1868 u108 108),Z6036,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7503 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z296,Z3797,Z296,Z296⟩,⟨Z1193,Z5113,Z1193,Z1193⟩,⟨Z2045,Z6396,Z2045,Z2045⟩,⟨(R u120 Z2877 120),(R (R Z7797 u44 44) u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z488,(R (R Z4147 u32 32) u96 96),Z488,Z488⟩,⟨Z1402,Z5422,Z1402,Z1402⟩,⟨(R u45 Z2303 45),Z6624,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u16 Z682 16),Z4676,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1594 93),Z5678,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6896,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u16 (R Z802 u15 15) 16) u32 32),Z4766,(R (R u16 (R Z802 u15 15) 16) u32 32),(R (R u16 (R Z802 u15 15) 16) u32 32)⟩,⟨Z1755,(R (R Z5742 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6996,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z186,Z3674,Z186,Z186⟩,⟨Z1042,(R (R Z4980 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1946,Z6140,Z1946,Z1946⟩,⟨Z2705,(R (R Z7614 u44 44) u108 108),Z2705,Z2705⟩⟩,⟨⟨Z359,Z3868,Z359,Z359⟩,⟨Z1304,Z5148,Z1304,Z1304⟩,⟨Z2136,(R Z6472 u88 88),Z2136,Z2136⟩,Z2952⟩,⟨⟨Z511,(R (R Z4378 u32 32) u96 96),Z511,Z511⟩,⟨(R u124 Z1454 124),Z5493,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2332 45),Z6704,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,Z4806,Z922,Z922⟩,⟨(R Z1813 u103 103),Z5846,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),(R (R (R Z7111 u44 44) u88 88) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z256,Z3716,Z256,Z256⟩,⟨Z1116,Z5036,Z1116,Z1116⟩,⟨Z1973,(R (R Z6208 u44 44) u108 108),Z1973,Z1973⟩,⟨Z2769,(R (R (R Z7671 u44 44) u88 88) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z380,Z3889,Z380,Z380⟩,⟨Z1335,(R Z5330 u20 20),Z1335,Z1335⟩,⟨(R Z2184 u108 108),Z6536,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u79 Z556 79),(R (R Z4519 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1490 93),Z5567,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z6819 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z957 u20 20),(R (R Z4849 u32 32) u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1840 u44 44),Z5992,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2602 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z284,Z3761,Z284,Z284⟩,⟨Z1153,(R Z5087 u20 20),Z1153,Z1153⟩,⟨(R u39 Z2001 39),Z6289,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2815 120),(R (R Z7751 u44 44) u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4043,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,(R (R (R Z5372 u20 20) u32 32) u96 96),Z1359,Z1359⟩,⟨Z2235,Z6588,Z2235,Z2235⟩,(R u124 Z3026 124)⟩,⟨⟨Z599,(R (R Z4551 u32 32) u96 96),Z599,Z599⟩,⟨(R u93 Z1534 93),(R (R Z5653 u32 32) u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R (R Z6863 u44 44) u108 108),Z2435,Z2435⟩,(R (R (R Z3286 u32 32) u56 56) u60 60)⟩⟩,⟨⟨⟨Z159,Z3591,Z159,Z159⟩,⟨Z988,(R Z4905 u20 20),Z988,Z988⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6056 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7532 u44 44) u108 108),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z300,Z3806,Z300,Z300⟩,⟨(R Z1198 u88 88),Z5121,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2072 120),Z6416,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2887 120),(R (R Z7822 u44 44) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z495,(R (R (R Z4270 u20 20) u32 32) u96 96),Z495,Z495⟩,⟨Z1408,Z5436,Z1408,Z1408⟩,⟨(R u45 Z2310 45),(R (R Z6636 u44 44) u108 108),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4707,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5710 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),Z6954,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3456,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4788 u20 20) u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,Z5756,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z7008,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z190,Z3680,Z190,Z190⟩,⟨(R u93 Z1070 93),Z5000,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1950,Z6156,Z1950,Z1950⟩,⟨(R u113 Z2719 113),(R (R (R Z7645 u44 44) u88 88) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,Z3876,Z363,Z363⟩,⟨Z1317,Z5159,Z1317,Z1317⟩,⟨(R Z2157 u44 44),(R Z6488 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2964⟩,⟨⟨Z541,(R (R Z4427 u32 32) u96 96),Z541,Z541⟩,⟨(R u29 Z1470 29),Z5522,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),Z6723,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z4817,Z926,Z926⟩,⟨Z1818,Z5886,Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,Z3722,Z263,Z263⟩,⟨Z1131,Z5045,Z1131,Z1131⟩,⟨(R u39 Z1978 39),Z6220,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2773 120),(R (R Z7690 u44 44) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3995,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1343,(R (R (R Z5341 u20 20) u32 32) u96 96),Z1343,Z1343⟩,⟨(R Z2188 u108 108),(R (R Z6544 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2989⟩,⟨⟨(R u16 Z566 16),(R (R Z4528 u32 32) u96 96),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1497 93),(R (R Z5599 u32 32) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R Z6823 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3232⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z967,(R (R Z4854 u32 32) u96 96),Z967,Z967⟩,⟨Z1851,(R (R Z6004 u44 44) u108 108),Z1851,Z1851⟩,⟨(R u113 Z2612 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z288,Z3765,Z288,Z288⟩,⟨Z1164,Z5092,Z1164,Z1164⟩,⟨(R u39 Z2031 39),Z6364,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2822 120),(R (R Z7769 u44 44) u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z471,(R (R Z4077 u32 32) u96 96),Z471,Z471⟩,⟨Z1374,(R Z5380 u20 20),Z1374,Z1374⟩,⟨(R Z2239 u108 108),Z6600,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3031 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4595,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1553,(R (R Z5658 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2456 u44 44),(R (R Z6867 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3293⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3596,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1023,Z4919,Z1023,Z1023⟩,⟨(R u109 Z1917 109),Z6072,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2661 120),(R (R Z7546 u44 44) u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z329,Z3813,Z329,Z329⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),Z5128,(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨(R Z2078 u103 103),Z6428,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨Z499,(R Z4276 u20 20),Z499,Z499⟩,⟨Z1413,Z5448,Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R (R Z6648 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z722 u77 77),Z4738,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5716 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6964 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36494 ok36494)
