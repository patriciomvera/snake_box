import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s33491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 9076861042636729712710) (lf 57349)) (node (lf 466953) (lf 107215269249088) (lf 466953) (lf 466953)) (node (lf 44535120453641) (lf 819750794927980590) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876163) (lf 1130531062973005892) (lf 1876163) (lf 1876163))) (node (node (lf 1122313) (lf 3260753) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 95669054717996) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 954875279242330188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 7674584199774221926408) (lf 15906726059) (lf 15906726059))) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 116561923440716) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 891797947766325260) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 7674593210272011567118) (lf 2007157) (lf 2007157))) (node (node (lf 103914386137229) (lf 16912449571) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 9297933719155262193694) (lf 12819292319) (lf 12819292319)) (node (lf 1827027) (lf 1130534358420930582) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 9002902910864219226148) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 7315234859) (lf 116561319460942) (lf 7315234859) (lf 7315234859)) (node (lf 110514274869385) (lf 8265096203806836424750) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 1071965573368102982) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 3277145) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 109962840309806) (lf 101716973740197) (lf 101716973740197)) (node (lf 100948774286038799349235726) (lf 1144037459111116896) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 7305793433487435923464) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525670547) (lf 10940022812) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564861) (lf 139652204838996) (lf 1564861) (lf 1564861)) (node (lf 65426780905495) (lf 738675560569667598) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 8560117993903508357140) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1581213) (lf 1144003926019784732) (lf 1581213) (lf 1581213)) (node (lf 680003) (lf 864777995108745246) (lf 680003) (lf 680003)) (node (lf 16980353229) (lf 1130531060825522212) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 7674674288259443916838) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 139651063988344) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 8265105215404137693238) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 1130538760359821392) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3228003) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 123157382692916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 828747552714588168) (lf 15101206729) (lf 15101206729)) (node (lf 69826438291503) (lf 6789077436038792790028) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47830836371463) (lf 12080144436) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548349) (lf 7527046286976412385308) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 1071941932995690510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113039213253971786519461942) (lf 7969930271034297679894) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 125906229502117) (lf 878307491996762156) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 7527055302971760164908) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321375) (lf 972868789379727398) (lf 15101321375) (lf 15101321375)) (node (lf 3187075) (lf 8560226100085774745656) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 2617368583) (lf 2617368583)) (node (lf 855780147877691534) (lf 138548935098396) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388872717) (lf 1144019866925072448) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 1130538761970434152) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 3285391) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 12885540928) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929188018558074372242) (lf 1098963530357309448) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958097) (lf 9076861010750892507148) (lf 1958097) (lf 1958097))) (node (node (lf 7896026205551422750854) (lf 639011) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 9298023790048298139676) (lf 12684992669) (lf 12684992669)) (node (lf 123709622509769) (lf 1130537656821645332) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440393817) (lf 7969822192339821985828) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 319525) (lf 107214061289518) (lf 319525) (lf 319525)) (node (lf 127008023060679) (lf 918828887218683948) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101272273) (lf 1130522266074546232) (lf 15101272273) (lf 15101272273)) (node (lf 3211529) (lf 8560226106682844512324) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 90119) (lf 3375389) (lf 9002983999846767853648) (lf 90119)) (node (lf 10920940896786177097736) (lf 109964249645128) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 48933703852101) (lf 9371765740242601426990) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892547) (lf 1130534361507938372) (lf 1892547) (lf 1892547))) (node (node (lf 109960357789828) (lf 3195219) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 109962706092076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806795) (lf 117655797940302) (lf 61028331806795) (lf 61028331806795)) (node (lf 68726792478797) (lf 6789149491433807593480) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (node (lf 8120705081) (lf 138552156323916) (lf 8120705081) (lf 8120705081)) (node (lf 8117540287063797563540) (lf 972862741059141644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867093) (lf 7969885230639977381902) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613777399822) (lf 17046683683) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 7084333437505344225310) (lf 17114325151) (lf 17114325151)) (node (lf 1728715) (lf 828752501791981604) (lf 1728715) (lf 1728715)) (node (lf 1711436586065756220) (lf 8707800041680603316260) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 7315234829) (lf 13087211598) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906183) (lf 9371810779537410097204) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 1130538759688732742) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537246859) (lf 3391835) (lf 10537246859) (lf 10537246859)) (node (lf 134702322573461) (lf 117659421818926) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412361) (lf 698134917183275016) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484301) (lf 7674737322161552801800) (lf 16980484301) (lf 16980484301))) (node (node (lf 117110136348821) (lf 10603749406) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056381) (lf 139652339056726) (lf 2056381) (lf 2056381)) (node (lf 135804250415303) (lf 1130504671069667342) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298262528114529304756) (lf 6125057705276382412822) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 303139) (lf 878300893987373086) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 9371810767442782191646) (lf 1728707) (lf 1728707)) (node (lf 6510338135) (lf 1130534359360454692) (lf 6510338135) (lf 6510338135)) (node (lf 9408965512754617893054) (lf 7674737338654227218470) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 3154436111) (lf 94568469331996) (lf 3154436111) (lf 3154436111)) (node (lf 8560262142083443769480) (lf 900825486644019264) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 1130533263338471512) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794827) (lf 3178857) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424767508531) (lf 105565330604086) (lf 65424767508531) (lf 65424767508531)) (node (lf 5839167571) (lf 891797947497889800) (lf 5839167571) (lf 5839167571)) (node (lf 17114718443) (lf 7305649320498383061004) (lf 17114718443) (lf 17114718443))) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 774704905868115996) (lf 8389140541) (lf 8389140541)) (node (lf 66526426882133) (lf 698140415546802196) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310421687) (lf 7231871364596804927524) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1026919682161262724) (lf 94568939372588) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 7527082324569524437036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144037465621446814) (lf 1062940781927301158) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3260675) (lf 8560262128882793775160) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 98966650126366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12248998395249496195084) (lf 918844283200045128) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15503777959) (lf 1130537662727225452) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171597) (lf 3195253) (lf 1171597) (lf 1171597)) (node (lf 135801968320663) (lf 12885884992) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610181) (lf 698136016963354636) (lf 64327403610181) (lf 64327403610181)) (node (lf 1908945) (lf 6051207674188580175886) (lf 1908945) (lf 1908945))) (node (node (lf 1286299) (lf 14227767363) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 85769960669212) (lf 4362592303) (lf 4362592303)) (node (lf 119311374647496) (lf 1130504671606538262) (lf 119311374647496) (lf 119311374647496)) (node (lf 66528440164409) (lf 7305793448880598712356) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 466983) (lf 107214061633582) (lf 466983) (lf 466983)) (node (lf 1035945575462789314) (lf 918828890037256236) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 876645) (lf 1130533261190987832) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 9002983993249698086980) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 9003056061838852423768) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 112161125417036) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 7822320302841473335342) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990851) (lf 936857584546742342) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232238784527) (lf 1008922872817385556) (lf 52232238784527) (lf 52232238784527)) (node (lf 68726792233005) (lf 7969741112153366380552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630964) (lf 15033172046) (lf 12416630964) (lf 12416630964)) (node (lf 9003002018649834291348) (lf 1062934733606715404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 112434676557187077582389332) (lf 9076861011850404134926) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14966579351) (lf 878296495806578716) (lf 14966579351) (lf 14966579351)) (node (lf 1581247) (lf 783713204634501150) (lf 1581247) (lf 1581247)) (node (lf 1663131) (lf 891802890870751259) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 8560262117887677497380) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3326257) (lf 872488965) (lf 872488965)) (node (lf 130304812884133) (lf 116561319755860) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 8265096207105371308084) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1130531063778312272) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 3318163) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 139649654702126) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513262256791076940) (lf 698139315229851656) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 130307497500845) (lf 8560226073697495678984) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087519248530) (lf 11543273516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2056383) (lf 16912449656) (lf 2056383) (lf 2056383)) (node (lf 118211661586583) (lf 1130512367651176462) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827109511271) (lf 7674584207470803320854) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1351843) (lf 954870333990141982) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 86869472296990) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6376054863) (lf 828753601303609382) (lf 6376054863) (lf 6376054863)) (node (lf 2089185) (lf 8560262118987189125158) (lf 2089185) (lf 2089185)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 105563585773596) (lf 61026049810471) (lf 61026049810471)) (node (lf 99740291179273090748661770) (lf 1135012667535769664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798663) (lf 1130538760896692312) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448981879698046982) (lf 3178861) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633159703) (lf 116560447045686) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 972862740790706184) (lf 5839151123) (lf 5839151123)) (node (lf 17114718383) (lf 8781388846397831544844) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171532423) (lf 13087801408) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094009373) (lf 7895990175650529263644) (lf 4094009373) (lf 4094009373)) (node (lf 53332287332425) (lf 1130504671472320532) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310192311) (lf 8560036937906308562980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059360903) (lf 1135014320024813612) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 7527136367765052981292) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457315920) (lf 1130537658029604902) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 9003056044246666379320) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (node (lf 532527) (lf 112160789856286) (lf 532527) (lf 532527)) (node (lf 130306155323589) (lf 9298113886230101524552) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 1130538762373087342) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155209) (lf 3211639) (lf 1155209) (lf 1155209)) (node (lf 9076626847213796245654) (lf 13422411848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308436063486623812) (lf 738667312957390860) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852679251) (lf 7305649321597894688782) (lf 7852679251) (lf 7852679251))) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 6420241643651337650206) (lf 4228309023) (lf 4228309023)) (node (lf 778315) (lf 1130512368188047382) (lf 778315) (lf 778315)) (node (lf 66527500640313) (lf 8781532974780047196196) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7046897703) (lf 878307492667850806) (lf 7046897703) (lf 7046897703)) (node (lf 1035945575395639430) (lf 1008900880974069804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942183) (lf 1130538758749208632) (lf 942183) (lf 942183)) (node (lf 3211535) (lf 7969930297422576746566) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 9076861061328427384936) (lf 1335429)) (node (lf 8633859947400709554314) (lf 112163273244748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 7822338317239982850094) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 139649520484396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028197556239) (lf 1008923972329013334) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484331) (lf 7674674271766769500168) (lf 16980484331) (lf 16980484331))) (node (node (lf 29139004465157) (lf 3506559) (lf 29139004465157) (lf 29139004465157)) (node (lf 516147) (lf 117661971955796) (lf 516147) (lf 516147)) (node (lf 48934106488855) (lf 1130537656284774412) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 7674584206371291693076) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302685) (lf 107212853329948) (lf 1302685) (lf 1302685)) (node (lf 1597507) (lf 7527091324072197799966) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 936838892849070116) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902529118) (lf 8781695104366632828964) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 1135024766928781398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 9372080995515052818484) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 1130534362313244752) (lf 15906676901) (lf 15906676901))) (node (node (lf 11611119757) (lf 3514795) (lf 11611119757) (lf 11611119757)) (node (lf 6936804533563976614036) (lf 112162266251316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 738675560167014408) (lf 14027432137) (lf 14027432137)) (node (lf 69826438324303) (lf 8781623031379431981064) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1237015) (lf 11677491246) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 6420178592157042720796) (lf 1400987) (lf 1400987)) (node (lf 8191327264458147414166) (lf 1044920335231418382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260759) (lf 7674674279463350894614) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351717) (lf 783720904101576748) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 1008893186003435550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6375989279) (lf 891803996086911014) (lf 6375989279) (lf 6375989279)) (node (lf 2072769) (lf 7674737348549831868472) (lf 2072769) (lf 2072769)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 116558702215196) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 1130534363923857512) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105864873598982) (lf 3342701) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101717107957927) (lf 138550679928886) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 1062934733338279944) (lf 14295916691) (lf 14295916691)) (node (lf 1958125) (lf 8707754992490189996044) (lf 1958125) (lf 1958125))) (node (node (lf 963857191810515078) (lf 13423370312) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559213) (lf 7084369465202851627036) (lf 12953559213) (lf 12953559213)) (node (lf 12691900403601495457864) (lf 1044920335634071572) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1144050111280234678) (lf 9076545771971115532324) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1035927981531652258) (lf 900815593925050414) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98530627489893313900199942) (lf 7527172396562072010796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843423) (lf 1130511270958104632) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 7674737355146901635140) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 123155906297886) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 1008916275747618888) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 6125057697579801018376) (lf 7315742795) (lf 7315742795))) (node (node (lf 114358739894408) (lf 3342711) (lf 114358739894408) (lf 114358739894408)) (node (lf 35737953558581) (lf 13422755912) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319253) (lf 828747552983023628) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 8707601871202370748430) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478020865789331144716) (lf 983075) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341855) (lf 7822194193255813709854) (lf 8523341855) (lf 8523341855)) (node (lf 1810643) (lf 1130531059885998102) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 7969885242734605287460) (lf 1040507) (lf 1040507))) (node (node (lf 860197) (lf 1144014371850010678) (lf 860197) (lf 860197)) (node (lf 57729259987013) (lf 1008900882584829996) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 1130517868833275972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 9002947965552190685254) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90117) (lf 3211543) (lf 8560262142076933308496) (lf 90117)) (node (lf 860217) (lf 963877535526600768) (lf 860217) (lf 860217)) (node (lf 57730333745223) (lf 7896026214343152943150) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 1062957274601717828) (lf 1876131) (lf 1876131))) (node (node (lf 1188989884648439812) (lf 3293521) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282388627) (lf 98967589650476) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 1144026463994839116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 7969732104954111623176) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422740499) (lf 3375485) (lf 3422740499) (lf 3422740499)) (node (lf 4362543157) (lf 117661435084876) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206549) (lf 1130512367516958732) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867123) (lf 7969741115451901263886) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 8117414155484147122316) (lf 16912769148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 9371720695450234617886) (lf 17114325175) (lf 17114325175)) (node (lf 1827019) (lf 1098963531296833558) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 9076689887159191650340) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 117653516173379) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013063) (lf 954858786567913518) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693637) (lf 1130534361642156102) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887652997285959254020) (lf 3293529) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644900102929465358) (lf 85221278965768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 7674728314962298044424) (lf 16980484325) (lf 16980484325))) (node (node (lf 117110136283283) (lf 10469531676) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 123159664394326) (lf 1548467) (lf 1548467)) (node (lf 103367511432038939215151174) (lf 1130493675953225742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980628) (lf 7674737328758622568468) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1843357) (lf 1144021518205829148) (lf 1843357) (lf 1843357)) (node (lf 1614019) (lf 7822284265248361283614) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 1062939682415673380) (lf 14832738461) (lf 14832738461)) (node (lf 17114783983) (lf 8560118003799113007142) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 1144052854756982908) (lf 3154468903) (lf 3154468903)) (node (lf 7969930299079227113608) (lf 1008906380142968886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 1044953871208480856) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980775231620) (lf 3260771) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 12080578612) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712329) (lf 1130504670667014152) (lf 1712329) (lf 1712329)) (node (lf 61029808201775) (lf 6125057699778824273932) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 47832447049751) (lf 13087703092) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 774704903049543708) (lf 4362575925) (lf 4362575925)) (node (lf 1777753) (lf 1130534357884059662) (lf 1777753) (lf 1777753)) (node (lf 113038991888536552793096246) (lf 8781587010278994346006) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 810742502000967812) (lf 918828887084204067) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 783720898397323308) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587351) (lf 1130522264866586662) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 8707800052675719594040) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 139648446742556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162573) (lf 918844280381472840) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 1071986464089030764) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745353871) (lf 3309935) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669463) (lf 116561118134336) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 1130537656016338952) (lf 1744981) (lf 1744981)) (node (lf 1941737) (lf 6051198666989325418510) (lf 1941737) (lf 1941737))) (node (node (lf 1269787) (lf 639043) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 7527172387765978988572) (lf 16980091053) (lf 16980091053)) (node (lf 123709622493385) (lf 738675561106538518) (lf 123709622493385) (lf 123709622493385)) (node (lf 66528440393785) (lf 8560118002699601379364) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3825524773) (lf 954858784151855150) (lf 3825524773) (lf 3825524773)) (node (lf 118210990497927) (lf 7822338316140471222316) (lf 118210990497927) (lf 118210990497927)) (node (lf 1843417) (lf 1044936279022436408) (lf 1843417) (lf 1843417)) (node (lf 3227913) (lf 9002947964452679057476) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548871) (lf 3391773) (lf 8781695128555888640080) (lf 548871)) (node (lf 1400875) (lf 109959216431139) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 864786794020339758) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 1130537660042870852) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3293523) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 44535523139599) (lf 123153356161102) (lf 44535523139599) (lf 44535523139599)) (node (lf 68726792478765) (lf 7231871349203642138632) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 139651667968076) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834406036) (lf 1130522263121756172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867061) (lf 8781541969884674048014) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572064459407374) (lf 17046683715) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 7379481342685233922078) (lf 1581121) (lf 1581121)) (node (lf 2056403) (lf 1130504672546062372) (lf 2056403) (lf 2056403)) (node (lf 1711436586065690684) (lf 8781587017975575740452) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 138546787237955) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 7527172400960118521908) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 972891879123910736) (lf 6778560549) (lf 6778560549))) (node (node (lf 11610988683) (lf 3440987) (lf 11610988683) (lf 11610988683)) (node (lf 103916265447573) (lf 123156980039726) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 1130480481410842632) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484269) (lf 7969885227341442498568) (lf 16980484269) (lf 16980484269))) (node (node (lf 117110136283269) (lf 13087522846) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 15033368672) (lf 1564851) (lf 1564851)) (node (lf 119311441649815) (lf 882790748645785614) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 6789140491931134230550) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 878307491057238046) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 7896107270340352737310) (lf 1613893) (lf 1613893)) (node (lf 6510338127) (lf 1130537657895387172) (lf 6510338127) (lf 6510338127)) (node (lf 2089213) (lf 7969885243834116915238) (lf 2089213) (lf 2089213)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 95667980976156) (lf 7449468967) (lf 7449468967)) (node (lf 8560262142083443753096) (lf 954868679756595264) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986864231) (lf 1130534362850115672) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750407) (lf 3211625) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424767508519) (lf 109963377180726) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718215763) (lf 1130512367248523272) (lf 7718215763) (lf 7718215763)) (node (lf 16040943791) (lf 7674584201973245181964) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532435) (lf 12885426211) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 9297933718055750565916) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348809) (lf 1130493676355878932) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 7305658340891777351716) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526040113556504708) (lf 107213927071788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 9297969755648862617644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 1130533259983028262) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 8781623057767711047736) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 100066161770526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124497688531386380) (lf 954873077803106376) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9076870068535266164902) (lf 1108015261108060268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171593) (lf 3277173) (lf 1171593) (lf 1171593)) (node (lf 7010591510958326464662) (lf 138551351017536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 1130484879725854732) (lf 48933972254741) (lf 48933972254741)) (node (lf 130857723298000) (lf 6125057700878335901710) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1302683) (lf 14228676692) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 1144000075715428380) (lf 4362592287) (lf 4362592287)) (node (lf 123159866687688) (lf 882790749182656534) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528306077785) (lf 7674728330355460833316) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 319497) (lf 1135002774548742190) (lf 319497) (lf 319497)) (node (lf 963880284776317062) (lf 9298077842039919706156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 942181) (lf 1071957876786708536) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 9003056050843736145988) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 9076843038133824847960) (lf 1106053)) (node (lf 15772000427) (lf 112155421147203) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 7896107279136445759534) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 1130517868967493702) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3539285) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 123156845821996) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028331806735) (lf 9298167936022699835476) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590604) (lf 8560036922513145774088) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 983118) (lf 12886417590) (lf 12886417590)) (node (lf 1761367) (lf 1130533258238197772) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 6125057704176870785044) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14966579343) (lf 783715955829489692) (lf 14966579343) (lf 14966579343)) (node (lf 12953559225) (lf 9297942726354516951070) (lf 12953559225) (lf 12953559225)) (node (lf 9224371956932425629850) (lf 891802896575283236) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 8707836070477622345764) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3195187) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 1135023667417153620) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 9371909858729212428340) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 1062963871671484496) (lf 15638241445) (lf 15638241445))) (node (node (lf 10537246853) (lf 3375457) (lf 10537246853) (lf 10537246853)) (node (lf 103915996881045) (lf 100067638165556) (lf 103915996881045) (lf 103915996881045)) (node (lf 1513262256791076936) (lf 1130484879457419272) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104127393965) (lf 8781587002582412951560) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087049461892) (lf 13087637548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466539) (lf 17046683768) (lf 1466539) (lf 1466539)) (node (lf 135804653068487) (lf 936833944174329870) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511255) (lf 7969732112650693017622) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1368227) (lf 107212987891742) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 1134993975838097438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523604055) (lf 1130504672680280102) (lf 8523604055) (lf 8523604055)) (node (lf 2089153) (lf 8781623047872106397734) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 109961632350236) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772262603) (lf 1144019866924728384) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 1062977065811017832) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961593097067773902854) (lf 3195245) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93694038668630720082395158) (lf 117659958689846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102158438002440724053245970) (lf 1130522262853320712) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203773452463) (lf 9076536751577721241612) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782210711) (lf 13422362659) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 783712105122873372) (lf 8389107757) (lf 8389107757)) (node (lf 66526963769429) (lf 936833944576983060) (lf 66526963769429) (lf 66526963769429)) (node (lf 135805189939383) (lf 8707610890496253411364) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127005875364007) (lf 1144021519279570988) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687948871) (lf 864785691690139692) (lf 56630687948871) (lf 56630687948871)) (node (lf 193520556818520) (lf 1107976778201088038) (lf 193520556818520) (lf 193520556818520)) (node (lf 3416479) (lf 9076843020541638803512) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 10134610055) (lf 10134610055)) (node (lf 532525) (lf 10603839518) (lf 532525) (lf 532525)) (node (lf 114912724033677) (lf 8265105225299742343240) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 1130538762775740532) (lf 15638241481) (lf 15638241481))) (node (node (lf 14026907785) (lf 3252619) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361651826838) (lf 116561655005256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308436063486623764) (lf 1130493675819008012) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852679219) (lf 7674584203072756809742) (lf 7852679219) (lf 7852679219))) (node (node (lf 33537050976269) (lf 15033172003) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341879) (lf 7084324430306089467934) (lf 8523341879) (lf 8523341879)) (node (lf 778267) (lf 1130517865746268182) (lf 778267) (lf 778267)) (node (lf 13872496543863466164280) (lf 9002893903664964468772) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7046750217) (lf 100060793167926) (lf 7046750217) (lf 7046750217)) (node (lf 1646665) (lf 1135001672419491884) (lf 1646665) (lf 1646665)) (node (lf 843811) (lf 891820488761327684) (lf 843811) (lf 843811)) (node (lf 3244303) (lf 8560226107782356140102) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 9076897090125446414440) (lf 1597573)) (node (lf 1417261) (lf 1135019264605519939) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 954858784151945262) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957888523) (lf 3490135) (lf 24740957888523) (lf 24740957888523)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232104501263) (lf 9371954913417183887446) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906726093) (lf 7969822176946659196936) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (node (lf 516123) (lf 123159530176596) (lf 516123) (lf 516123)) (node (lf 65426915254295) (lf 1130538755796418572) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461525) (lf 8781388850795878055956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12953313437) (lf 963877533110681628) (lf 12953313437) (lf 12953313437)) (node (lf 565315) (lf 819741998834958366) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 1130517866685792292) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902529086) (lf 9076843009546522525732) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483200005) (lf 3473717) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674252) (lf 1144031966183538774) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668971721) (lf 9371810780636921724982) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 1098992668690514000) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758603405) (lf 3539297) (lf 13758603405) (lf 13758603405)) (node (lf 9002857885867424759972) (lf 12080234548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 1130493675550572552) (lf 14027432137) (lf 14027432137)) (node (lf 69826438324271) (lf 9076861008551869251592) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 30238650327059) (lf 13087653934) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056363) (lf 7526983236581629083676) (lf 2056363) (lf 2056363)) (node (lf 9076798002144061571222) (lf 1130531059349127182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975162455) (lf 7969822184643240591382) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3557138469) (lf 878297596391964716) (lf 3557138469) (lf 3557138469)) (node (lf 117111747322053) (lf 1144001175227400222) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 1130512369261789222) (lf 8523603999) (lf 8523603999)) (node (lf 1843393) (lf 7969885253729721565240) (lf 1843393) (lf 1843393)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 117658213859356) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 963875881427320896) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 1099005862830047336) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480971) (lf 3162479) (lf 10671480971) (lf 10671480971)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309215443) (lf 1130533257969762312) (lf 16309215443) (lf 16309215443)) (node (lf 16040960209) (lf 7969930265536739541004) (lf 16040960209) (lf 16040960209))) (node (node (lf 963870386419851410) (lf 13690830883) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 9297978754052024352796) (lf 12685058221) (lf 12685058221)) (node (lf 12691900407449987498056) (lf 1130531059751780372) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1112522164304265398) (lf 7231952429390097743908) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1035923583015338118) (lf 918829992434565166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 900814488709169196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305049) (lf 1130512370469748792) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 7969885260326791331908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 10604183582) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132676) (lf 9298167929425630068808) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960523) (lf 6789140484234552836104) (lf 7449960523) (lf 7449960523))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 138551887888456) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704738771141) (lf 1130504670935449612) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 8781388847497343172622) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312397) (lf 1335416) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 7895981169550786134046) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 1062934734277804054) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 8560181053094384680996) (lf 2072827) (lf 2072827))) (node (node (lf 3825508361) (lf 1144021519950659638) (lf 3825508361) (lf 3825508361)) (node (lf 40136939708425) (lf 9298167914032467279916) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 972885282054144068) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 9076734941847163109446) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 8707836094666878156880) (lf 155653)) (node (lf 860169) (lf 918844280247222307) (lf 860169) (lf 860169)) (node (lf 48933166964745) (lf 8264961095818015064110) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 1130533261996294212) (lf 1925351) (lf 1925351))) (node (node (lf 13490004103) (lf 3342673) (lf 13490004103) (lf 13490004103)) (node (lf 16308953267) (lf 100067101294636) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 963886874261880910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 8560027915313891016712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570224147) (lf 3391869) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023605) (lf 123158993305676) (lf 66524816023605) (lf 66524816023605)) (node (lf 134704470204565) (lf 936833944040112140) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415253) (lf 7674674275065304383502) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 6641611579735509680158) (lf 12819226783) (lf 12819226783)) (node (lf 2056415) (lf 747687708499165220) (lf 2056415) (lf 2056415)) (node (lf 68727329366077) (lf 7969930278730879074340) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 3020201997) (lf 117660831105102) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035271) (lf 1008901982096457774) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 1130537660177088582) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797112474035109892) (lf 3342681) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702591025331) (lf 11677581358) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 108862054031430) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 7969876220142187741192) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516339626117) (lf 13087506460) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 14362280022) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215052822) (lf 747682759824424974) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980596) (lf 8781587009179482718228) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1843393) (lf 774708756708950046) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 7896071241543333707806) (lf 1630403) (lf 1630403)) (node (lf 16980353181) (lf 1130533259848810532) (lf 16980353181) (lf 16980353181)) (node (lf 17114783967) (lf 7674728331454972461094) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 11074084997) (lf 11074084997)) (node (lf 3154468879) (lf 1144052856904466556) (lf 3154468879) (lf 3154468879)) (node (lf 8560226109437932765320) (lf 9371954895824997842998) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986815079) (lf 1130531064315183192) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (node (lf 1843409) (lf 882790748243132424) (lf 1843409) (lf 1843409)) (node (lf 69826438094895) (lf 6789140486433576091660) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10256777031044682629126) (lf 12214255651) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575917) (lf 7895981168451274506268) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348821) (lf 1130537656418992142) (lf 53332287348821) (lf 53332287348821)) (node (lf 113039213253971785714155574) (lf 9076861016248450646038) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1026919682631049378) (lf 918828892922937388) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172896167502018) (lf 7895990184446622285868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967038111) (lf 1044926383417786406) (lf 14967038111) (lf 14967038111)) (node (lf 3219847) (lf 9002947957855609290808) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3227975) (lf 2617434119) (lf 2617434119)) (node (lf 1071952929991475342) (lf 94568603549726) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551661581) (lf 7822338331533634011208) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 1130534364192292972) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206178758790) (lf 3342703) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 117660629778496) (lf 100617327796375) (lf 100617327796375)) (node (lf 46734814781461) (lf 1107970729612066824) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906709713) (lf 6789068429939049660430) (lf 15906709713) (lf 15906709713))) (node (node (lf 237595) (lf 1597518) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 7896107269240841109532) (lf 16980091037) (lf 16980091037)) (node (lf 1008925627905638600) (lf 747682760361295894) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 66528440295513) (lf 8707691955289546227748) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2617548809) (lf 954870335063883822) (lf 2617548809) (lf 2617548809)) (node (lf 127007083520135) (lf 7896125292435443646508) (lf 127007083520135) (lf 127007083520135)) (node (lf 1843409) (lf 1130531062167699512) (lf 1843409) (lf 1843409)) (node (lf 3326217) (lf 8560262135479863541828) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 9003056057440805912656) (lf 155659)) (node (lf 3154485291) (lf 1135017065582231619) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 9371810776238875213870) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 1130538759554515012) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3342675) (lf 5033271307) (lf 5033271307)) (node (lf 31339638579221) (lf 11543363628) (lf 31339638579221) (lf 31339638579221)) (node (lf 61028331806791) (lf 139646433427534) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792429645) (lf 7305658325498614562824) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 14227767374) (lf 105565532897460) (lf 105565532897460)) (node (lf 9002984002601856041108) (lf 1044920335097200652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528305913909) (lf 7969930266636251168782) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671546511) (lf 17047249022) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702584) (lf 783713201815928862) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667)) (node (lf 16980549869) (lf 9002947946860493013028) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 138551552344142) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 7822320306140008218676) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1130522267685158992) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758472331) (lf 3490139) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 11677925422) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632502292552) (lf 698136016694919176) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906480301) (lf 8560181037701221892104) (lf 15906480301) (lf 15906480301))) (node (node (lf 810733704834072708) (lf 11543085091) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564843) (lf 138553498501216) (lf 1564843) (lf 1564843)) (node (lf 135804250415255) (lf 1130511268139532302) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827109511283) (lf 7231862349700968775702) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 352291) (lf 918841536971112478) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 9298077834343338311710) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523620447) (lf 1107975678689460260) (lf 8523620447) (lf 8523620447)) (node (lf 17114833121) (lf 7969930279830390702118) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 13221601413) (lf 13221601413)) (node (lf 7449468943) (lf 98966515908636) (lf 7449468943) (lf 7449468943)) (node (lf 1663051) (lf 963875879145553984) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 1130537661385048152) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794823) (lf 3260777) (lf 43432789794823) (lf 43432789794823)) (node (lf 65424767508503) (lf 112162400469046) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704933395) (lf 936833943771676680) (lf 5704933395) (lf 5704933395)) (node (lf 17114718439) (lf 7969732107153134878732) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782145171) (lf 12886237248) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 6641611578635998052380) (lf 4094074909) (lf 4094074909)) (node (lf 66526963769431) (lf 747682760227078164) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310323415) (lf 7674593222366639472676) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368103) (lf 1008913530458210348) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9371765739143089799212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690018385) (lf 1071947981182058534) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 9002983986652628320312) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 10134560903) (lf 10134560903)) (node (lf 385069) (lf 105563719991326) (lf 385069) (lf 385069)) (node (lf 130305886871749) (lf 963880277192065096) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 1130538762238869612) (lf 1908841) (lf 1908841))) (node (node (lf 14026924169) (lf 3309941) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361651925158) (lf 139650862661696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610133) (lf 738667307118845964) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 6789140487533087719438) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 14362001443) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 963856090218020892) (lf 8523358271) (lf 8523358271)) (node (lf 123159866671304) (lf 1130511268676403222) (lf 123159866671304) (lf 123159866671304)) (node (lf 66528306077753) (lf 7969876235535350530084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 860199) (lf 1135014320159031342) (lf 860199) (lf 860199)) (node (lf 1035937878814244998) (lf 9371864818334892130348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 827427) (lf 1130534360702631992) (lf 827427) (lf 827427)) (node (lf 3293453) (lf 9003074065242245660740) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 9076861052532334362712) (lf 1138821)) (node (lf 11745452171) (lf 112163272900684) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 9371846805035894243374) (lf 57730333810761) (lf 57730333810761)) (node (lf 8929278100447367282850) (lf 972886381565771846) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 11543707692) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028197556295) (lf 1144030862041350228) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590572) (lf 9002758780282980319240) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 29139004465171) (lf 3441023) (lf 29139004465171) (lf 29139004465171)) (node (lf 12886417588) (lf 16912449614) (lf 12886417588) (lf 12886417588)) (node (lf 48934106587207) (lf 1071941932861472780) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664576213) (lf 7231862348601457147924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14966841503) (lf 878307490923020316) (lf 14966841503) (lf 14966841503)) (node (lf 1581245) (lf 9371729702649489375262) (lf 1581245) (lf 1581245)) (node (lf 15101305045) (lf 891802894427799588) (lf 15101305045) (lf 15101305045)) (node (lf 69826975227999) (lf 8781623046772594769956) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 4630585349) (lf 4630585349)) (node (lf 846771849111306380) (lf 117660831383638) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 1008905280631341108) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 1130533262801600592) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988677) (lf 3408225) (lf 11610988677) (lf 11610988677)) (node (lf 134702859460757) (lf 105565196386356) (lf 134702859460757) (lf 134702859460757)) (node (lf 1513262256791060552) (lf 698140414741495816) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9298226494919463764140) (lf 8560262102494514708488) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7822230220957683957892) (lf 11677319203) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466523) (lf 139654889193596) (lf 1466523) (lf 1466523)) (node (lf 135804116066455) (lf 1130517865209397262) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511223) (lf 8560027923010472411158) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1400995) (lf 1135014319085289502) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 9298122870339612098590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376054815) (lf 882796796832153638) (lf 6376054815) (lf 6376054815)) (node (lf 17114603713) (lf 9076861025044543668262) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 112160655638556) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 7896161332227578953792) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 1130533264412213352) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593105863866925062) (lf 3244397) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93696104730989123407855654) (lf 123157516910646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 1044920334828765192) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 8707691942095406694412) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782145159) (lf 13423108168) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107741) (lf 9297942725255005323292) (lf 8389107741) (lf 8389107741)) (node (lf 66526426865737) (lf 1130517865612050452) (lf 66526426865737) (lf 66526426865737)) (node (lf 1144050111280365782) (lf 8781397866791225835556) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 127005338427527) (lf 864786796906020910) (lf 127005338427527) (lf 127005338427527)) (node (lf 47834057990151) (lf 7896071249239915102252) (lf 47834057990151) (lf 47834057990151)) (node (lf 193520556818512) (lf 1130538757541249062) (lf 193520556818512) (lf 193520556818512)) (node (lf 3449251) (lf 9076861034940148318264) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 11208351879) (lf 11208351879)) (node (lf 167130062766124) (lf 116558836432926) (lf 167130062766124) (lf 167130062766124)) (node (lf 130306960629957) (lf 963880279473832008) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542600) (lf 6124958618387998687240) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1712269) (lf 3277175) (lf 1712269) (lf 1712269)) (node (lf 9076653868811560468630) (lf 117661166649416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308436063486509076) (lf 747682759690207244) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986896979) (lf 7969732108252646506510) (lf 7986896979) (lf 7986896979))) (node (node (lf 1279055281468424212) (lf 15033172035) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4228243487) (lf 7527046288075924013086) (lf 4228243487) (lf 4228243487)) (node (lf 12765696389844098957338) (lf 1130522263792844822) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2056315) (lf 9076680879959936892964) (lf 2056315) (lf 2056315))) (node (node (lf 466981) (lf 963877534855512118) (lf 466981) (lf 466981)) (node (lf 44535120453701) (lf 8265096202707324796972) (lf 44535120453701) (lf 44535120453701)) (node (lf 942187) (lf 1130512371275055172) (lf 942187) (lf 942187)) (node (lf 3326223) (lf 8707800060372300988486) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 9076870070726705397868) (lf 1138823)) (node (lf 3020251173) (lf 1144026468625399884) (lf 3020251173) (lf 3020251173)) (node (lf 119310502125765) (lf 963865983540903982) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258181) (lf 1062958374113345606) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 3178841) (lf 42333143932939) (lf 42333143932939)) (node (lf 93091568007182266614972436) (lf 100067235512366) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 61028197523471) (lf 9372081014206750490710) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726061) (lf 8560117987306438590472) (lf 15906726061) (lf 15906726061))) (node (node (lf 10182981059645083369476) (lf 1597475) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417835) (lf 14228062292) (lf 417835) (lf 417835)) (node (lf 65426781003847) (lf 698140415144149006) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 7305739396888977145876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1581215) (lf 107212853674012) (lf 1581215) (lf 1581215)) (node (lf 581699) (lf 8264961087021922041886) (lf 581699) (lf 581699)) (node (lf 16980353237) (lf 1130522264732368932) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902398014) (lf 9076861023945032040484) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 138546787582019) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 1008906378532208694) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 1130537660848177232) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758734477) (lf 3162467) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759956) (lf 116560312827956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 747682759421771784) (lf 15101206733) (lf 15101206733)) (node (lf 61030076637231) (lf 6051171644292049518604) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 47830836371475) (lf 12080021539) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056347) (lf 711654508266242076) (lf 2056347) (lf 2056347)) (node (lf 9076770979996205891734) (lf 1062934733740933134) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975031351) (lf 9076626829067826954262) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414894044026257412) (lf 810742501865848876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 9372080983420424912926) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321431) (lf 936839992360697894) (lf 15101321431) (lf 15101321431)) (node (lf 139654889996480) (lf 9076689898154307928120) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 4764803079) (lf 4764803079)) (node (lf 131404458746023) (lf 123155772080156) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710733) (lf 9298122889031309770816) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 1130537662458789992) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222795) (lf 3211631) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091735) (lf 109964048269376) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 1071941932593037320) (lf 14430134419) (lf 14430134419)) (node (lf 1958121) (lf 8707800028486463782924) (lf 1958121) (lf 1958121))) (node (node (lf 963870385950048390) (lf 13690830915) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058205) (lf 9371765730346996776988) (lf 12685058205) (lf 12685058205)) (node (lf 123709622509781) (lf 1062934734143586324) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050110474928310) (lf 7305739405685070168100) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1035927981061849222) (lf 918841538044854318) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 7822320301741961707564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843421) (lf 936849887965347896) (lf 1843421) (lf 1843421)) (node (lf 3383707) (lf 8560181070686570725444) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 138549069316126) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 1135017065582624840) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 7231862342004387381256) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 139651399532616) (lf 4362543159) (lf 4362543159)) (node (lf 119311307415701) (lf 882790748511567884) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 9002749776382260445198) (lf 16577880243) (lf 16577880243))) (node (node (lf 12684861589) (lf 983107) (lf 12684861589) (lf 12684861589)) (node (lf 12953575599) (lf 8264916051025648255006) (lf 12953575599) (lf 12953575599)) (node (lf 2056413) (lf 1130533258909286422) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 8707755005684329529380) (lf 2089211) (lf 2089211))) (node (node (lf 7046897701) (lf 918841539252813888) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852103) (lf 810743598491795502) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925349) (lf 1130522266879852612) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 8560262136579375169606) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286725) (lf 3326231) (lf 8781623070961850581072) (lf 286725)) (node (lf 7046897673) (lf 918844288233209928) (lf 7046897673) (lf 7046897673)) (node (lf 57729259986953) (lf 819750797746552878) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 1071964473856475204) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3162451) (lf 13490004101) (lf 13490004101)) (node (lf 16308920467) (lf 105564659515436) (lf 16308920467) (lf 16308920467)) (node (lf 44535523139655) (lf 1008922871206674510) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941613) (lf 9002749773083725561864) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 13691191372) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 1130517865075179532) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329415221) (lf 8781478919489890746382) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960982613777399830) (lf 16913031292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 6715398556030482104350) (lf 17114325167) (lf 17114325167)) (node (lf 1826971) (lf 1130494776941264932) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347516) (lf 8560226089090658467876) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335435) (lf 3326247) (lf 1335435) (lf 1335435)) (node (lf 7315234853) (lf 8053702723) (lf 7315234853) (lf 7315234853)) (node (lf 114912455614601) (lf 9371765743541136310324) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 1107994370387132486) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797121270128132100) (lf 3359067) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 99517816152213) (lf 116559910174766) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412365) (lf 138002668584987) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 8560172030501967134728) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108525670533) (lf 10940039198) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548443) (lf 138552827412566) (lf 1548443) (lf 1548443)) (node (lf 122610110881943) (lf 1130494775464869902) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 9076861015148939018260) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 123158188507292) (lf 878296495940796446) (lf 123158188507292) (lf 123158188507292)) (node (lf 1663171) (lf 864777997927317534) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 1071946881670430756) (lf 1826911) (lf 1826911)) (node (lf 17114718431) (lf 8560172046994641551398) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 86871887822876) (lf 7449468971) (lf 7449468971)) (node (lf 8560262138234951729288) (lf 7896107289032050409536) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 1062968269717995608) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750411) (lf 3342691) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772796951) (lf 139650057355316) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 1130511267736879112) (lf 1728595) (lf 1728595)) (node (lf 13503516619794991923246) (lf 7231862344203410636812) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256777044238822162438) (lf 12214362166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575901) (lf 8264916049926136627228) (lf 4362575901) (lf 4362575901)) (node (lf 48934106603593) (lf 1130538755930636302) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421719) (lf 6789149506826970382372) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1026915284114751620) (lf 918841537910636588) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 8264925065921484406828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 1130531060959739942) (lf 17114587295) (lf 17114587295)) (node (lf 3227907) (lf 9076734934150581715000) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260750) (lf 95668115193886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12249124497688531386436) (lf 8265060189303468556360) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577781927) (lf 1099008061853302892) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722761) (lf 3482023) (lf 9597722761) (lf 9597722761)) (node (lf 135802505322647) (lf 123158187999296) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327135158293) (lf 1130538755527983112) (lf 64327135158293) (lf 64327135158293)) (node (lf 1941713) (lf 7674512145478718750734) (lf 1941713) (lf 1941713))) (node (node (lf 253979) (lf 14227767331) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 9298059818845317169180) (lf 4362592311) (lf 4362592311)) (node (lf 123159866687700) (lf 1130494776001740822) (lf 123159866687700) (lf 123159866687700)) (node (lf 66528440295481) (lf 8781478931584518651940) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7046750245) (lf 95668451344430) (lf 7046750245) (lf 7046750245)) (node (lf 127008023044231) (lf 8265060173910305767468) (lf 127008023044231) (lf 127008023044231)) (node (lf 843877) (lf 1062950677531951160) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 8707836088069808390212) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 9076861048134287851600) (lf 286739)) (node (lf 11745468587) (lf 1135017070347386952) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 900815588220796974) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 936857579513495579) (lf 1925315) (lf 1925315))) (node (node (lf 5033287691) (lf 3391829) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864371) (lf 116559775957036) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523106831) (lf 1144052852273938510) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792429613) (lf 7674593206973476683784) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897460) (lf 14362001486) (lf 105565532897460) (lf 105565532897460)) (node (lf 9003002017000365523092) (lf 1130531059214909452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 8781623034677966864398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12819095703) (lf 878288799225069596) (lf 12819095703) (lf 12819095703)) (node (lf 12953575609) (lf 8264925058224903012382) (lf 12953575609) (lf 12953575609)) (node (lf 2056395) (lf 1130511269615927332) (lf 2056395) (lf 2056395)) (node (lf 16980549853) (lf 9076734923155465437220) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1089541) (lf 3244337) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 139651063988302) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013061) (lf 1144013269854961716) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 1044949473161969744) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093899) (lf 3539291) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025317) (lf 138550143057966) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513254010252525640) (lf 1130481580922486792) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139104127590605) (lf 7969930263337716285448) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954848892909928580) (lf 11544059948) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564827) (lf 139653010145376) (lf 1564827) (lf 1564827)) (node (lf 135804116164807) (lf 891797947900542990) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440377431) (lf 7305649325995941199894) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 417827) (lf 107212987547678) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 1008893184392675358) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510338079) (lf 1130538757407031332) (lf 6510338079) (lf 6510338079)) (node (lf 17114833089) (lf 8560226090190170095654) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 25841409253391) (lf 100066027552796) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 105561169969216) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 1108004265991782488) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3309929) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258007) (lf 12214452278) (lf 65424633258007) (lf 65424633258007)) (node (lf 7718232147) (lf 1130517864806744072) (lf 7718232147) (lf 7718232147)) (node (lf 16040911023) (lf 8560027917512914272268) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488007) (lf 12885450816) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 783712102304301084) (lf 8389107765) (lf 8389107765)) (node (lf 66526426882121) (lf 1130494775867523092) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310323383) (lf 7969741127546529169444) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811120685952352403462) (lf 107213927415852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 7379562415175108132908) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 1130534359494672422) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326211) (lf 9076770962947600744504) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 11208302727) (lf 11208302727)) (node (lf 4362461229) (lf 109961766567966) (lf 4362461229) (lf 4362461229)) (node (lf 112713566560397) (lf 954873080219074632) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196222757368004680) (lf 1130537662861443182) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1712271) (lf 3162487) (lf 1712271) (lf 1712271)) (node (lf 9076653869361651925142) (lf 112163608428616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 738675560435449868) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 7231862345302922264590) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 14362001475) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 9372080982320913285148) (lf 4228309039) (lf 4228309039)) (node (lf 778323) (lf 891797948437413910) (lf 778323) (lf 778323)) (node (lf 66528305946681) (lf 8560172045895129923620) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3825524745) (lf 1144013272338382900) (lf 3825524745) (lf 3825524745)) (node (lf 8486466154191170060422) (lf 963864884029276204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876647) (lf 1130537659237564472) (lf 876647) (lf 876647)) (node (lf 3162383) (lf 9076861041537218084932) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 9076897081329353392216) (lf 1204357)) (node (lf 15772016811) (lf 963882483530252364) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 918829986730311726) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876069) (lf 1130522267014070342) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 138550008840236) (lf 64324987297813) (lf 64324987297813)) (node (lf 43435743043599) (lf 9372081013107238862932) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429720636300764741676) (lf 7305739390291907379208) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190509587) (lf 3473791) (lf 46731190509587) (lf 46731190509587)) (node (lf 516157) (lf 17046683726) (lf 516157) (lf 516157)) (node (lf 65426915254343) (lf 1130534357749841932) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 7305649324896429572116) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140077751713934) (lf 900827138327379996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581241) (lf 9371756724247253647390) (lf 1581241) (lf 1581241)) (node (lf 15101305037) (lf 1130512369127571492) (lf 15101305037) (lf 15101305037)) (node (lf 69826975227967) (lf 9076770951952484466724) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674276) (lf 1135024762163740739) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502109321) (lf 9298167918430513791028) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 1071971070926241872) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758472325) (lf 3490145) (lf 13758472325) (lf 13758472325)) (node (lf 134702322458773) (lf 109963242962996) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 1130485978969063432) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 8707836055084459556872) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519248516) (lf 11678277678) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056371) (lf 6346391615862070296604) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061571270) (lf 1130522263255973902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440148023) (lf 7305739397988488773654) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1466531) (lf 783720896249823267) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 9371909846634584522782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523604047) (lf 1130511269750145062) (lf 8523604047) (lf 8523604047)) (node (lf 2072801) (lf 7674728341350577111096) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 10469621788) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 954868682172563520) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040927463) (lf 1071984265065775208) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961593105864873598986) (lf 3309933) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93696104730989123407855638) (lf 12214796342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 1130531058946473992) (lf 16309199059) (lf 16309199059)) (node (lf 16040960233) (lf 7969876222341210996748) (lf 16040960233) (lf 16040960233))) (node (node (lf 819742003734659206) (lf 13422362691) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559221) (lf 810733700068573212) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769417) (lf 1130522263658627092) (lf 66526963769417) (lf 66526963769417)) (node (lf 1144050111280365750) (lf 9002758795676143108132) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 819750800901554310) (lf 878307492130979886) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768226848834) (lf 9298023798844391161900) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 193520556769360) (lf 882806692436803640) (lf 193520556769360) (lf 193520556769360)) (node (lf 3482023) (lf 9076897063737167347768) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 117658348077086) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 9298122893429356281928) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 7674485120582419595272) (lf 7449976939) (lf 7449976939))) (node (node (lf 1712265) (lf 3309943) (lf 1712265) (lf 1712265)) (node (lf 1515577) (lf 123158724870216) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 1130494775330652172) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 8560027918612425900046) (lf 16577896691) (lf 16577896691))) (node (node (lf 1279055281468424204) (lf 15033983072) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8523341871) (lf 774706002561171486) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 1044920335768289302) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 7674737337554715590692) (lf 1024123) (lf 1024123))) (node (node (lf 303113) (lf 107214598504502) (lf 303113) (lf 303113)) (node (lf 48933166964805) (lf 9371909854331165917228) (lf 48933166964805) (lf 48933166964805)) (node (lf 942115) (lf 936856485035114564) (lf 942115) (lf 942115)) (node (lf 3178773) (lf 8781587036667273412678) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 9076897092324469669996) (lf 1204359)) (node (lf 3020251149) (lf 116553870327875) (lf 3020251149) (lf 3020251149)) (node (lf 128106595147973) (lf 95665565319214) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 1130533262130511942) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932933) (lf 3211609) (lf 42333143932933) (lf 42333143932933)) (node (lf 93091568025198314593222676) (lf 105564793733166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644900102929465414) (lf 1135030259722158176) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639757) (lf 9076626821371245559816) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516339626131) (lf 116561319460899) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558540946620442) (lf 138552693194836) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 65426781003799) (lf 1130485979371716622) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664330421) (lf 7674674278363839266836) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1843359) (lf 1135014318951071772) (lf 1843359) (lf 1843359)) (node (lf 614467) (lf 9297978755151535980574) (lf 614467) (lf 614467)) (node (lf 14832803997) (lf 1044925283906158628) (lf 14832803997) (lf 14832803997)) (node (lf 14093884496544365527102) (lf 9076870031144286797860) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763625100) (lf 138551552344184) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 1144014369366589494) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 1107999867945271376) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 3195235) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1712333) (lf 1130494775062216712) (lf 1712333) (lf 1712333)) (node (lf 69826438291535) (lf 6051207673089068548108) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 30238650327047) (lf 12080930868) (lf 30238650327047) (lf 30238650327047)) (node (lf 9224227824150015983770) (lf 9371657643955939688476) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076798002144061472918) (lf 1130533258372415502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113039213253971786519593014) (lf 7674737329858134196246) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 99517413499013) (lf 878300894926897196) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 7379481350381815316524) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114603743) (lf 1130517866820010022) (lf 17114603743) (lf 17114603743)) (node (lf 3162371) (lf 7969930289725995352120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 10469965852) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 9371909865326282195008) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 1108013062084804712) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 3244399) (lf 10671480967) (lf 10671480967)) (node (lf 101717107859607) (lf 112163071557696) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309182611) (lf 1130534357481406472) (lf 16309182611) (lf 16309182611)) (node (lf 16040927441) (lf 8707836057283482812428) (lf 16040927441) (lf 16040927441))) (node (node (lf 963870386419851398) (lf 13691805772) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091061) (lf 7896071240443822080028) (lf 16980091061) (lf 16980091061)) (node (lf 119311441764553) (lf 1130533258775068692) (lf 119311441764553) (lf 119311441764553)) (node (lf 66528440393833) (lf 7674674287159932289060) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8486322024707295297670) (lf 95668451000366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 900814491527741484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101272273) (lf 1130517868027969592) (lf 15101272273) (lf 15101272273)) (node (lf 3178761) (lf 7969930296323065118788) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 139648580960286) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 1144024264971583560) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 7305649318299359805448) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 13690847308) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704738771093) (lf 1130511268005314572) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 9076536752677232869390) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14832345237) (lf 1597560) (lf 14832345237) (lf 14832345237)) (node (lf 12819292335) (lf 774706005379743774) (lf 12819292335) (lf 12819292335)) (node (lf 1810587) (lf 1071941933532561430) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 8781541981979301953572) (lf 2056435) (lf 2056435))) (node (node (lf 7046733833) (lf 105558351306816) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874311) (lf 7084369475098456277038) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 1044942876092203076) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 8781623065464292442182) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p33491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ee1709176a2f31d14041517784023d7a8b2d16522e145d643486c71162238a8b8cf7704023d7c8b8917383d63d32002c05d073a146400283dca2e301741ce81b30cba1ff40ee8f31058a0b847c7912f0a420016430886711fe23843ef8805010600140a3516f84961b1a8b6c2e103b945ae1cd8035076d45a60ce8312a2b30e8c8ac51678dee1e34391475d873600d41db913b09d61d747c682b11e31439e10b833e8e8b439c42c47418e8a17c43a0475d806a0edc89d84e31f1a18bc3ae478f8a061e3c39151658cb60e9421483eca2b301448ac51638cba1ff28b0c4e309fa0edc7b5515b805e00d4019915aa2bf17e48aec67722ad456e78c8f6b09fa0e8c3189159886a0f2a8abc6dd1f1545561ce86510a2e0f728a9c013003e454627e812ea29f178c2b5514da0e2218a8a5c84910d54526009801f09fe0ac40995147916220928a2c869227f44fc33751438b0611ea8a0c60d0da944fe45888cea27b4354464513b8736189c27483b6920b05f488a453f874a1084482453d8a7a160429f508780fa421a89cc4d50a7544de37b863b0c2944d627583b6a2630e6c03383f90a4244bc8988146a26718ec27d90da90a70e8c4295131a23a219a897c6510a420f72896c191221944ae036808885e7199403883ee85e30bc419582f2a25318bc33a512780be022c00851259046448e47987f2a243005c0098156a23f004c0ac43e9874a0fa288ec8e110090b0e03b83ec857f0b0c19182bea0df059c3bc85ad06f21e748168186979701f4837415f86920d0c1a28bca82b7057c00f815aa2370c0c88b473f8c8a186c377866f119223fc477873ea23306c402581c2a22f2b0c1848ab4a22b041c0965113896e165c24251118c7e072a887c6f70e49442e37b863b0e4944261bf82ea9f8b3f148859109200544360838158a2173f147e051098ede40327e2cfc520121db47df4fc58ee21dac7e2510782520af2882c77d0ef61ef23aec6f70e4d1d663ac86070eb9077e33381dea2070df443b51019236211e18f8855108d20fe47e883ea1ff1cdc3998adaa1fb1d5c3aa82e90a7143ee26b86fea1f3218c474c90111d143de0da8211005943d60108614a02f19541edc39d07b53f5e7eb876d0ed63f3a7ebcfd70ee2405a879c39d00d20f72475c8e111d543c613e833ea1df1d8c3b08fc8a1db014409750eb8366198c30a50e98cc601bc0ed50e792021f82417c8f3105d220e4588882a1cb435443d50e390c223fc3ef50e188320ffc66550df841e09826b0c11b0e12358286ec4f11212224647e8890a1b70e8c21b8905808e0f2a37dc6150efe1bec2c947d3920a1f4c45a85d291f70d1c1c647d58faa23ea86cc3490f0d435e1cd83b487af0e741eb50d591fe2182869c57f0b2211f23c3c7770f0d43462a085688df31dfc37c50cf8736187420583b48df31be42c950cd820e04ba865c44f08d143262cd83bb08f9431e0b38375019e062238dc71b0e2a1852862c3530d221e2a861c8b7117221420bac1650ba613b40ba41318262005c09b40a5801a001423080a4a18306c4022863d055e07223e2c0110f8a1f0a85fc5d50f3e42f648788b2a0cf002c0009066a1770e1c3d450b98c620f123fec1b305be07723e6c4ff0acd14063e687fc89ef13dc2808592a16f19740ee50b5850a0cfa859c59b090142c61d284250cb60fba857c27d05d942b601281588f531df43d443eb874a0faa855c3a30362014c01650a989aa164a46dc8ff11b523b63e688ec9a83350c6a08592a14f18fc02983c8a14b22c442f50a38dee1d6a1f5c52b08460faa850c425213f196c84b509d89d62bca3ffc109067d1f463e887fea13705bc04b50678ab2419c1db48a191c2228284cc3a507d5425e1d283eca12319a41315087874a42425f8c5af0b722fc2409d0871025425635b8266a1271df40ef86630cce1ea2848c66907d9423e33381dca11b06cc0ef508b821a055a844c10702ad421e48888b2a10b049c090802c90ef083c13347dd8b361422250c5ab09421f7443b43f1874a0fc2841c3a50cd20fc2840c597096e11f283fc20f0d5608ea83ec4d50a1d41ee42d907991e61faa83bc91110ed1fee47087fa91ab23cc46a50758dee1c8a839c59708f941c64808858a0df19a40ee48959222225243cc80b11691f5e3eb88788fbb1f7445985d4a0db40cc45a489b9172226a44cc7d51131207642f88b1103941ae1ac9054a0d31564833c8591202227a832c8591202232a3c4c70b069e1e22831c83911fa2422830c20f04c513e627c8592a0bf1f64485505d81321a1c82a505b921e240a826c34d2099416617a833304d5415e0da81b7067d4156107823aa0a711542c950518ef60d8c3598790a09f1ddc3c4504d8eee1c2c3c442d786ce0b5a825d03b07194126426880b920e202a823c84d106f241c41b5045874e0ea42c9504382261c04285504184fa40fa5b3c349068e2d9a81fc20f06b60cfa81ec16502e940ee819884ca0730c1455b48bd86b608ea16bc27905ad214e31d83ca903f23fc40f47db8fb6214a3e0c7c1117a17e281bc107005940d626a850aa067241c4825031909640be4888812a05b246440bc8b9102d243e488890ea057026411d502986b608da407c90f1222212a3ecc7d9101d409e0b2834702e940960b385af06d6061a811c45308f5408634283390b25) (ReplayFast.packedGroup 6 0x451e0e7914707bd456631384ef0e250a8e0c28158828b3ddc0a282a2a16f3dac414c04701111fbe47f87ee904323cc46f4145873a00141f98f87216e21640448f19005e011c0208f6b1d960514320865d0cae19647a68f8b1f1e092c41088291e61449e114862308ca461a414c0eb22fa3bcc162849d105120860d5839d00ce03f416881cf104224043e191272331051600283f31f0e19d430b862d1f1208a4232814510be22c446b915d0d2d42de7408f87216e452632e9172a16f3a04452cf87000a0fcc1fd81351ed521660218088908318c442041458c623dac30b8145007a0ee2151c2a3233d0afe36e826685473e1c32e8f5f000a0fcc8bb8e81232e19d48948f6b0c5a3e347c480890086010478c82bf1d96051414a8465157a0a8c55c484189fa4562412c5e30ad91fe64888841063d0a8e2cd848480b70fcc044400580b600140388e8100fa45ca002c05b1f0e3ddc452800500de3d340358ef3049201540368f310caa06ac1ce82a31f0a14641ee886310d2240445888590ff220940e782c505a20c447c7828b0cb246547b583b51e320ac47c6913b007203c476543b581fa13ac01e811c854701bc7a6806b1de6092402a806d1e6219540d5843f01e23b2c1518f1922923e3485b83b5039e452e1629125872e0c4a85bc6170c4e1f968b890db1ed50a8e07e803722bd00167c3805b1d0200148b941458c6218bc8bd8f6a800b3a0403c8f31216e3e1403a8ef3114a19747bb8055004214646cd8d990fca05140018f19000a0c4418981d905460aac1be8241067e096c7c5849d23422002002c2c505c200147c750b7914a456c03a8ef300f23cc432e8f7700aa00843f2c39d1b36366404187e5109221ac89788011f1e3e2c1708311062607641ab837d04b60cfc15182811e321d6c2898145806603f40a28082914b2294037919e914b45dc74048018c9a12741ed41458fbe23fc40087e5109221ac3f089010f860e741ee814507b217cc0648010812f0e6c2b4405b80b63a047c3809711470e9432d842d07d920ee0d98bca905306ac07880eb1d963bcc045824900c2073c3f9d12501a914460d990b68a1b14342bc85108ad313ac01e8559113e228c48088b110b223dc1db85eb0e850a7607e84eb0413051c2ac88071092229204bcf8700b63a047bb80970ad210e47b5843f1f0a03c476580390412458c7a6865500d206ac1ce80eb1de6022c1249161062606740ab815b01f6144c00883dd22961f3a104cf8700b63a047bb80970ad210e47b580f11d9600e421f8f85073a3cc40338519041219541ee886910ca22c447988250fe619540d5806701d63bcc8af808b0492034409d81ce84133ddc7c28f310a32019c7c3805b05ee0e747a681b30cba077416282e11f1e14f48978b2510ce08243b088e110523e3440288e7028e20ec08180fd053a3c641588abea2c319540d582c505c6073c7c78827229645522b4c5691e9a4584798808900823b2c0758ef304922a848be82dd04c209a410786d7151208a47c4517da2d244828b0c5691e9a03c47658089005e010c78c80fd01d63bcc8afc65500d206ac1ce808b0492449c3e787cb0f862124458890110d620943f883dd039e050c06843cb87460f2a2b4c39d036619743fe81dd0cea44a479882c505c2185c3168f8d00ce3e3c7c486ef0ca21484897886310ce240447088bf100a051c007915e876b1954034839d1042209c480884910b221ac1ee85130ad2458427e80391ed5025e04b8617076a10e48be51a587b6468606a878fa24621921dacf5f0cea19748d040979ebe3ddc078878f1e620ed48d0843f1f0a3ddc6cc81b30cba07740ed82e91f1e1da428b8087164a25fc0a6802d01ba085404b91a38b12160c29b43b5876a46860f48f4c876b0ed4765478f8f1e467e7a681e91ebd41a619982608f1f3ddc0788ecb036619740ee81db076a3ddc1ce91971ed60b14033843f1f0a14648c98f190cba06cc09c8f5f1f0a3b2c7b5803906fe03ac3c78b2512fe14f43a5919d0c5e3e3427490692275467630a82170d96099a3c7cf6b1d961dbc3b48f8d1f1e18bc37b878f0dba1b8c1338f89090a083c8cdc4650fd708a454543b5a32e3dac01c865d073a19d43168f8908ca0ed442d88f30fd608a4053808b233303ac77951978cba465621c8134a32700f427580fd076e051c42b919191fe20028c0c3a3009a46028c7c49d0d8d45c627e84ff22e23daa8c6c2ab0629462e1588314a3130b8c18951878cee1a5a8c2c0fd028d460e304860b0059451e8a38868a30311e41e4447788ee11bc2c9452f8a5e164a8bdc4ef1f19016e7c3805b22e6185c0d9865d03ba19d4162917b1f1e08047af87fd1e6246048becf6b0c4645f28c0c435083e3e140028f76a2f719748bd517d8dc63e228b8c6271f19016e02d8f86800b1944002405b8dc6016a8b2c901117e17e2476c1b303b91d76476885e812723fc477405ba2e645c48b2805b1f1e06047b58f850cb60e947c481b303ba076c10082c506fe3d7c3fe82d91e62146c049405b83023dac01a8f8522fa3d3402d81ef1ebe45e43ae517f8fc2020a8bec65b22f706cc8bd81dc8303196c20f81358c6219d2049c0591b3636641cd803501061f843ef890111fe2164400913b076a0edc0a38f8d08ca138c27580fb1d963c6402482b1005a04d40498181067d)) (q (ReplayFast.packedGroup 6 0x22bc2ba488b915615d2444c8a70ae9221e456857490df22a42ba44d3911a134a436c88909a5211644384d29087222c269445190da114241ac86f08a10c7e422831e9067210c18f427b906a09ea3e4c83304f500463e480108f8f1f1c00847bf8f7e00423e5c7cb00211f3e3e780109de71954034848f07b53b2e33083e89003018c40042c3874a0b0a740c1b12221366e0d990e89b331dfc87d4bcb80d2405a482c5b9218d0fae03d83ea91df0e8c85c411182da044237fc77f0dfd08660da821883b706cc0ed41d98366076222bc3a708ad060e0b48182839706c40e541c9836207220e2c1b10389071e0d881c683af06cc0eb43c787460f1a1e6c3a307991a163c0868487df0e941f74289836e0a22270c3a909c1070e0d881c2832f05ac0cb47918ef61e42430c355209d0f261d183c8878b0e8c1e2485f80f2423a29ac6650a69201603c91628bef0e8c85345698b424142281c06300d23baa179c47307910a96199832d05d900160028f77054a018c77980eb1d010b6e0d9815b01c6075a16cc4d50a6d0aa615a890482ff05fc28190cc853b1fbc42b423f88da1baa11cc18501b100164028f4d000a23c48af420985520cfa0bec861227e217a002c00522bd002e11c8325047d001674090b700de00147c2817d00160a920bece81000a3e1485b806f1e62019c7bb800b8cd210ac84b4005800a3cc40be805f1de642dc74081b300de019c7bb866903b6366c6cc8bcb05b20b6c12c833f058a002c1888f8f0a361d9484b83f3084208247b58f190c3a419c02184e3026d082600287650c8a3a041f984210ad23daa0bed0b71d0206cc03782a50cd2076c5e582db05b20b141d283111f1e3cc428d80050eca19146cc8d9b05e60fcc2108f6b0736187414e8f190086082477980f102fa3b2c19f808b00720854016866f01f617da104c2a5074a3a0485b806f03663cc400280dd005a03ec3378209028d1f0e210909684bb15d418f825d11590bce15282f31d0201c4002885901123c640238f6b07361874207919285e70e941798e808bef232c464890111fe1f0c47780110bee1d0a179c5130a360bcc7c74f8b808e10840444f5f80e2425a47bc08b01a9218601e9134904f198484b42e7a29a0f6a0c7c2e7031e055a412c63723011f961bf904084bb22e442241dd80de06cc874866304b609740ee439387264632293c10722f50a9674080050fca0a947c287710eca3d7c7c78311216d0a962938f77000a0a941f98824862301bc29942a5854a42da155c849104d0a9674085270fca010c7bb800500de0a9479882ab1ebe14cc42c8f8f086e1d7c7b58f8d09fe0ac41888133058a03ec89842a58fca00141528f5f0ece3e3c333852d05d242fa3f2c8051d023d3403780051eee1f947c284030c8e457c2998f8f0a2e45544348861116223fc46788f7113a1564271866f1d0201bc2998f8f000a17ac30b861b0e863e341628f8aa2f70ba40ae47e58a4e3ddc3f283f3000a20961fc8f6b09fa20928bbc04322c145ce08390cd005a02ec2d1917188aa12023f2d0b70fca3a040028647073a01bc1558f5f0a6645cc7c78f31228a44ba0eec1dd05b20cfa3f2ce81000a185c30e87e4a28f197c8a3516d808e10dc89545278a4e42de7a6880583da0012293d15f1e3200147bb8e8100de14cc7c785271f0a100c28b876522aa218443388ff11c22274402855909c613b42758f8d1ed618ec7c582c505be46147984f8b9d0201bc0d981dd0c0e1c8c3dc83128a4f3a040378f77000a149c1f983f9216d149e740915f00de14cc7c78f19000a3ddc8b8875f1f1a44cc7b582a51e6203f48a59130854b0014740806f0a663e3c3af8f8d03663ddc6cd8d9905be075c0ee83110626198c1ab82a506fa3e2c19f916d04b2149c77990bb093a2c5c39a8acea2e33a0403785331f1e0014323839d22e63cc48b8912ea2e73a0403781b3000a191c1ce82df03ae07743318f8b22da144c1ee917190d222c446791711f1a186c33751719d02001432391331ed61874337516d8482056c0c280e31de6200424e8865224603628b3c04722c301bc044508f83660ba4847515f9ebe0aae101800484134644464417d855605f409b812d09c603ec104515d83660b8433381d8826f0aac0be81368a6706cc299515b89e222d4447c907111d44d61cd861d2269455e37c8593021e13821dbc39b076d451e3d1875483bf01e40d982e903bd42fe002876d0eb61bdc7c64f898c6a459a740ce81040a00127c3c17b025923c60d988f091f306cc1708bca91e30b7c5e548bf872e4622299c66722d90fb61dd8566828b01f484140059f0e051432d83a5000a0fcc29983ed1d0114ce0f588be8a5f14cc29748e5904e17e442488c68a6b0e9403d853507dd22fe7c381450cb60e9400283f3117e3d3246fc59b0a150fb603883ec917f01f41f648a58b5a42fa403c5511639003e32586770e8623c447c8901109222fc40385f9001e051a0a2c14500aa3ddc1ce8f87114a3a04036806f00d63cc47a68ef30356195446f86570cb23e2c7c78257093a1484168914691bf22947408f87000a3ddc1f986750c5a3e240a2806b1de601bc7a6806d1e6201548ab82490caa06ac1ce849d22b6237c47288f31092219441187f507be073c0a180d8a2b712748a4c6770d8d22967c39149114a3dda469c90111a5) (ReplayFast.packedGroup 6 0x34e3f787bf01a603ec1514f8d9df62c3a7bac4371ed13d760bd813091eb0b3428d8ad287bf1bdc8a3417389260fc43308f54814b124c1f886611f31019605283df00ca01bc47a81731dd23bc47ae8af482e7019403788f507be00140b9808900823dd42479016853b035414e83b298eb3cbc7968ebf091e018c0458461049f093c06a417380ca01bc47a83df014a00140b98089005e011c0208043216e017c7bd8f691d923c5c1cd85db011603f442b89530f7d208e09181108bb700e47c6417380de23d40448047008243ea032c3df014a00140b98f7710463ba47758ef11eea3bec32b80f11d7a41440328ef50ad6465436b85db1df2002c242822917b1019632a80650a320f74432887f18ea429c25a4f5d8a323d72828c45908c223cc777482387be001485b882291fb189c1db4823800a0f7c0b98f77104605cc7bb8f4b04920294797805f000a0f7c0788ec9011623f47b5c0d50fde21ec2574823a17e03c47b54173904605ca7cbc1ed1ded208e1ef80a5000a3e14411848f2195208e89890cb00be2bd428c88231ea23e5c7a7482395ea017c4118ef321d221ac0a182ab0492073a7cbc64707b615ac43285cb211d3dd61ef8af08fe7195412487f29b2b0c8417a47c78f8e03523fac7f501a923f622c84611ed223ce02388858c620f221efd14f07bd208e32486551ef50f7e002882307be414477a8f7707fa3bc2411d16711e50f7e00288f3014a3e1447e8d950c62017c0788f75011644dc41183fd091e3d3c7cb86550492148406a878f07bd208e318913700be3d2c12488851f060b440e788232246035485f913f8cae19d289bc6590ce9221632086748feb12c43fa8884a26b3cac0f48f28a2633ca40f68f34a25f30740a18c009e333c647b181ed1e8d31962778c648f8f448c3e3511b8072191c7c6914d07b9444628490fd8b1211f287dcebf1e6a3cbc7968647091e018c01c82e71f1942e628c851b1f05241e43f885a91e7241c03888f321723db42058f90a1df3afc28c8ecca18f022c3e250bf8926123c7bf50598a0a214a7c2c07121313dde03888f29eeb3b241fe8ecc9e67171c0cb4d959e660ff47974bcf88aa426a2f3cd931b2e164a245d11d002103461bf9058814b0014036912b002e00bc0238041014a122c0ac815d030a0b14068819d0bce3af477784611eea140c7758d950caa3bec32b91291dfa189c86b8857103e073c1388bce9eeb217c77f8f771ebb453c77a4d959dd62f2c6c8c86510fe12ba2f3c48f00c643a4329885f0cba076c12080d90fe2448c838886507b6179c3288f751da6118486b465380c6123c7618f49218a022c069824f8fe2448c838886501af435c2f383da81a344ac00b806d02b206140ae848b014a23cc0218041008e00bc0028ef11d923da478b808b08c2067c068865d03b6090412783b310ae216c3f7907901ae029c24982291efe124636b8f7c849f138c27585651ef103467788ec901160b147a5824f00c2092417180d11f06448c32990c6891701b405288f32256011c002914f120d093e7a581e91eb90296895801700da001485f815902ba3e1405282df049e3bdc12ac2031dd9093e2478f4c814b06140218041008e00bc00280a502e73bdc0f68eea814b123c24584911ef636446ca8ec91ed23c5c7a5808b07363e340d5806110ae216c3df87ef20f2040407f80a501a205cc127825504b93e168958005008e3e145784f4d9e9a3d72874c0631de62194891824901b1432e7bd81ed1e953e160368f84a18f208c0e750c59d8611847a450bf80da42627adcf5b08c23b127c2d0991f0a3dec2058f68a17310542048f6ea16f123c57850a78a9a2bd2849c64707b5423e43f84b287df19841f750678c8e0f6c87284b2a0a33bd420a8ef6979f3af436b800b1df208a45e75041834a15aa810c6dd1df5405e2498f7f1ed71b5c7b54f8f843e0a344194f8d88c2433a7b5cf6b1d913e161ff83f51edd3dde28b8af49ed7002c7be822915113d361018f7a9e633bec77884931efd02a6054802c9df7123c2468efa91fb23f47bc83ff1f213c6610181e91ea1244633181da920f241c7bc83f51ed9241e20483fd1ed11fce3f981ce92030b140ad48ff8ff6004247ec41507fa3dea47ac66907dd23ce32d83ee91cf41148ab48e18cce43f216dc07905b5231e0359096918b19348c7473f8ebe1cfa461c1b3212523063c0902085e70e8c179452780f2149a45cc3a3226d22de1ce912e91630e2c88d48af8ebe43ba456c7772189215625390ca8313059c0c441bd835206f20bbc16502ed05e60b2817887630e6c1d843b387360eca1dcc39b07710b5e17c82d68317059c0c5418782ce061a0e7c1ab039d0f761ce83dc8f371de43cd47a18ef21e823cec7790f391e663bc87988f131ddc3c443d9873a0f621efc39d07bd1e2e3bb878a8f3f1de43cf481190aa2042443c8b9110d21d645c88b6909322e443a47cf90921f3a418c84910611fd642487f4908722c44214835916220d23e5c8b10f9521a645888688fdb22c43f6487391ce21ca41cc8fd107121be483886e9067241c4194871920e21c2444c911111120f6488883c9157238447a487f91e621fa436c90110d91f2648087c88fd324043f4484591fe2112228c8ff08a11efe47f87be8bf3231c2fc48a9918a17e2453c8c30bf1223646085f88aeb))) (q (q (ReplayFast.packedGroup 6 0x25e3b4809682e71bbc89d87431156217209bc00d014a217c77f82e71de2001403280d91dea145c0378ef70eca04dc77d8c88826f04dc77b40d980de0fcc21f84371dee3bbc06c8efb026f198c47682df04a903660788ebd08c24632006c0a5026e01bc078865d03b609040328439085a10fc1f980050472123c03180d902e60034766808b08c200e4127400d80de19740ed824101e2123c0b9806311da0b1414e90ef1d7e0f6443288672246447406a800d028d0a76031848f011600e406a8c752246146443283d882e7018c0b988f70f1e0f6206cc1370dba029409b806f0cba23b4172885f100a08e40318005091e03c40ed837f058a09040328439087e0fcc259817f01b23e542488ecc82ff01bc0d98043020e44b4886816b0332099c88a83250676085415d802d074e05fa06cc063053a33b46788ec51da61da406c9016853b018c247808b00720a7479484eb1e3512ce0318f711d8e1246400808b234108e6052813700de03c40328439085a0fcc0028f691d92118411c84911d8508e621c842d1ed203c4764800508c20fcc11c8491a2f6124211cc06f01e23b240028461011619740ed82411efe08e4797805f1ed508e60788ec90072118442f8f830c9612bc43e887b20e2236c7a490d682e73db428c8f2c826f029403283f3000a05cc24780631e2e0c4407881371f363b3c328808b07b6219489180d50482366c1268f98826f00140b9848f00c601941f9864707b62194410887f2246218c8388f17014a01bc07883cf047217ac21b90fb0966172c09b856709c617b46cd824111ee035400183b68bdb123c031864707b6218c83885ed1d8e3b441db80031e5117b624780630c8e0f6c43190710116176c7948f70826f191c078848f0bd217b430d861d0ca63dcc6c78d8d1e2a3dc40ee804309fe04da2f5c005091e018c1f9864707b6219443f912301e20c441e78441095e11642f58f5301163ca406a8f350482366a7a9cecd0eca3b4a79acf9f0eca3e522f5c04700c6191c1ed90d51192219c45588651042448c188806f0cde17a42f586170ca60f342718f350cc6366c4768241058a03540458ed321de1d0a79ac06307b6219c4508f9f1f2a145c2ac429d8116118414e4f17800a01941f981731e2e10dc79a8f6f00c6123c7a680f11d9d3d3601c846101ad3d2e2e9886f1169035e257887d10f641c486a80d69e6b018c247864707b6219443f8f35095d3d262f486529e6b080c0788f5a9e2f05cc0318005091e0294037806507e63c5c7c880f11d9e022c7948f990cc6076c476824101aa448c43283d922aa14647cd82e91e693ca60318801049a468278bc17300ca018c002848f014a01bc1f9864707b621948918f171e52198c07881db0482035404582031d893ca6002848f00c601941f9864707b6219443f84b31e5215345874f2980c6191c1ed90d511922194410866f0bd2080c3298f669e2f080c7b04ef984fa0ae2245c66703b505ce052806f00ca0fcc002848b0a8610ac7ba817301e23b242ed846110b621fc8bd84af1efa1b64761448b814a01bc03283f3000a3be418880f1010e0b9c6c98d971ef63de42208f831d9219143b2808b1e523b0c33181dd11da0b1416f8f2f00be42e42458f17026e14147c0861b0dde2336337874311562332245c03701fa46144b6896f09153ca605283111f061d941cb831305be3cbc85c8c889e270a146cc4ef985ce3d3247bcf2d1d8e017c47b48e784b60cfa27cc2170c2905fe0bf84f911cd3b0e84190be9203232c33748c58e662c3a11cc2df03ae056c12082388e8345141ed4653849a1b1a2e6c505079903662e68063091e19448aa851710ca219c89188211156036406a87430e82023c2fa86f506f221bc48988c50f3d0b9e052806f210505ce0b98f7b087e3de20b9c42b085a3e42052c0a51dd6001403281731de20fcc0f68ef708723bbc8108bcb10ca21fc257845f0dc63be20b9c42d1f2d034e0788ebc814b01941f98005014a123c031817301a63d3c21f84371ea2191c1ed886510fe03c486284ae81a701940528005091e05cc06990b71e51034e2a183f300da03c4761808b01a610e47a8890122be1d9445f8f5881a73b0c031848f1e92431401c8653030a443478984eb01a60ecc2f982e69203018c247864707b6219486a912311920354847824d1ea621ae36c8f5482e70294031806507e60014779886b0556195412481cf058a123c432912302e603644809125226924060a18b0e82e7240406c40a580ca0fcc00280a51e9610b4038842102e63d440788f49218a3b0c8c6c4af2303241c2ed517b8c46022c01c82292197029c83d90d6814b0014032917b014a42fc36e90caa2f7001403280a5219610e47b483f300c203c47644061849201848bd40a587e610b421080f1014945f60f68f90814b01c40f6824900c202947b78ecf22f7022c2308f6aa2cf06148b1c5cb034d24060c28901039d44c6271803d076d3c568388063073a3c5476380fd011644c43e2515f9ea2457c7a750cf88be433a7bad16308563dd28b1cf7908423db28afc7711e8d455e27583b2a29b0e0c19f51318bb600dc78a5017a2aa145c80b50e98c32451285bc519161d423e30c866ea0a3203c3cf501790ce22842ad42b18cc20fc207dc2b10a0d034e1cd808b08c2034c07d42a39112202207dc8570765) (ReplayFast.packedGroup 6 0x113c2334f97839a0b527aac34f1eaa413a7cac63b07913e36368838704c63e0e03a82669f03243c3cf4f7f89b20442449c81111253dee399879c9ef30d54343878a9eef135429c4f758e020af27b8c44f09453db603a802c9ed7242c43a85ce9ed31ab47b3c0bd04753d861bc879d1eb740b40c44f598d8a1e7a7aad06305353d4e48990330f1105e604c81789e931c248274f458e12218279ad05b209d3cbe4438918912322442784f2d86fa099a793c73d0f393c6e1b98f178e6a1e7278ac2790ff13c4682d879c9dff038c133489b9136246277ec6651ebd2126424890a9def18f40e24ef582721cac1774ef38c660712778c6331ddf01140e34eed885a3dda774c073206d0976264825c81a701d40694ee380ee209a47ec4ef11f93b8631f842f05e5029603a80a49da7012c0e34ebb8c7e3aea3f0c04f0fc13b4602580f89d9f18fc02984848ffb01e43fe4ec7809e18f415b81c88fe701341e343cd8c7e014c1e6406180c21fcc36e90189d8718342fe87269d7f041c15681329d77014c1e54e6d8bc21592735c63108620bca691c053092122ae028905885e701341794801828e144c1f847e18c66194e15681c88bd701ec84f443b8c56435a212c65b08490a762298684847309f417741378cb6107c8944061a03a018475d829d0fe6406440081371dc2012c11c41378fe64064017801300c23aec0f5820103ee3ed47ea8f9d0cba2014029804f0c6623b47a28fef1e4e0b1402c80fd01061f843ef90712322051c2898137201e42c48008519202a10ec33a413780c23aec11781372001109621282c28853196c2148674826f428484f900f0852118409b9014853b40740308ebb053a3b842f58653100320047ce863307e6018475d81eb1f6a219e32e8674900301840fb8eba8bd7018475d85eb2002194c0308ebb0472018475d8e6d1cd607ac7da807d09211fce03082051d7517b633481da8bd7018475d85eb1e2217b4329c205203117b60308ebb1cda39ac0f581f71f6a3e7403a84908bd700c402b422f8c9a0174018848d045e0f6a14ec0611d760a7411cc1f71f39015e02b8238853b018475d85eb1faa0a740f58fb48bd701841008eba853b407414e80f5201d0a760308ebb1cda39ac10290190c6612440e4805500fa01d415690011e223c9c200803304732004117d0e30105018607888ab1dc208bc11c8fd500c2011c21b808900aa01c4037806b20023ed4788848f0116452c3f940619dc20a747a28fef073600e423085eb01d63c44045805f0bda01c403790011f6a0fd424780608bdb0a747a28ee110b20224793804501fa3e740d482250f7e1f9c05345eb845e0fcc215843f2002406403381ed01ae3ed4246848f00de40740528f10853b3b8411c8fd5045e01b48b68fef053a0fcc215843d087e4004807901908c2176c42d887f03da12bc7da848d091e0b7c80e80d31e210a76895804510ce3e7211cc23903d23ed212ac63d039108e611c81f51f3908e67368e6b19da080c80c422f853a406432985ed1a4610847f7901504aa3e740228e6d045e39ac2f58fb5107601c433481db0fca071c31e901f09d20a7480c876b055a143458e422f8bd63ed414e90190bda348c213900f08423fbc03882551f3a01147368e6b0386086c37580a51e22080c7ea81dd045e08e477045eb853a17aa75ec5770a75366e2fd90969a4717b403882551f3a33c6022808898eb17ec0e348f786b6415214ec29d0bd9228e05e817e80b7011402d45ed91ee406445182551f3a01148b085ec91ef228c80082551f3a405447b83f707fa3fbc80784bf0bed23de47b88ab04aa3e7431988a3200203c463a4ced808a01bc2484c75891e3b840458f29227e4072473c633038d228e455900111ce021412a8f9d008a39b473584a5088212443198fb50392228c0f48fd49147239c7f783f304aa3e7480a90c1055a407c7938627007a228c42b90d51de623de0758f1091cf0fcc12a8f9d008a39b4735863f087210cc0e481c72032403c1ad80eb1e22123c0788ee1040607b40458fd51f6a3ca40ee901c84ab03c412a478f891e419a12ac0f703724054770800b044a095447384390f1d095680782551511239e7f7803f0c56405407580f701e23c448078ee108120894230808b219522ae07b900e914713ac1db486783f207840fa90191f6a20147ea478f83f24062329c2031fa917b60f68fb48bd707b480c44b38a320ff41ee44918cba18cc242c8ed03b607243f281c688ff18fc0e442e7865a08ea154c63f038d0a7603888a284ab10541fe90192002093e038909e847300e404584610bb641ec053417f88fe15ec2424137807a455a06cc6ad0dd5034e12f86632119029612f8910812f0e0417740658cce0ba4851400d801a029403283f3000a0b9c77880971dd2019c0698ef50a3203641888eff116e219c88e8f8d1a463484037866303ba23b4162918507263b8a06cc00d05ce3bc404b8ee901a63bd428c80051f1a3bb410186dd1ded034e0028065014a00341738ef1012e3ba403383f3087e10dc77b8eef01b23bb41888eff0a42446c06940d9801a019421f82031ded025e00682e71de2348c69080a500de01941f9800510be03c477f8ebd0ca2036477a8517026e197421c880503b623b47778eed058a0dfc17280390ed2021c0b98efd012e3b8c0bf82a911cd)) (q (ReplayFast.packedGroup 6 0xcbc2bf83350b1a23046e6826319ca07dc10282010dda04dc6d38e57084a37aa376c3350b1a33bc6868cf9084b18cc32e8533235904de2bf8591134a161c2c688c106720cbc6e6826319ca07dc1028201026e120c133802f0032006c193823b0dda471c3f68465139210946f947ed8cba161c2c687ed1b1a375c6f9863311e214cc84184290a751fb6114816b16ea05a45a081630c46449c46b88d90fda429441883b921ae02341f990971949471e07786ea8ddb1bb46ff8623224e11941fd8be591ae429486b46ed8c9a0e7411486770cba2f946c48dd70c66188c89384650c2a23444e186ed0f812f9632e83350b1a20142998be50c6646b630a8dad838a1bfa5f2c587079e16342a08d8d1ac636b4232852117c904de00c801b066a16340298cef1b3e362432e86310a66185437f9129026e0fcc2188d93045e0012672c339065e3734131857f0b0e16442c688c1134a006400d832704760cd48d691c7195208a48e683ab233607e40fa8cd51982197431888050a66185465a8ce50dfe44a409b8431086a332429c8ccd0a4212345f751cda38e32a41148ca3064e0ce411d89a5065e373413391ad005e16440b181690afe05ac2418cc50c46449c23288d711b22d045ba87ed214a20c41dc808d818a0904053827517c202341b583470b72062440a880b10de139481e51c786720cbc6e691c581d6099a8d6c5910afe345466e8229008e46b28cdd19b00a6011c65c519b998a01146c64dcda33637348e291c6a39716bc88d51c988c62a2a8e3ccb9236608140ed865d1b3d47166e6919b236607dc0fc81db0cba33528dcc16902d613140d34dcda336373467781f903c234348e18cf49b9b15fc2c889a5008e120c19383390476466c6e691a7008e47146c684651782092c8dc8d84a38b011c0fc81e1151611946ff91c31b6937366d381f903c237328d6c4831c0e1194545519b864e0ce411d859102da15fc0b790ab090646b4703919b1a2937366e68e57238719740ed51ad8afe16440b7816d2156120c4d28045064e0ce411d91ad195207ac67a81db0cba47061028d0ca35b05bc0b58229235a11945e091b901ca46f28dccbc10b0e0cbc0ed86670f522fb43628be0a35b33140f58db503b619744d3c2051bfd26961938339047646a44d28327067208ec0b6832f02de46b48d389c7134e099c13181b3005a0e8c8dc83a31a22368c70184611c6603b44ddc1f719b1269e8d3816d02de26ec4d38e63049637240d9802d0c12076a4d3c9bb02de05ac072816d02de46f40d9802d0746269a8d3d1bf234e34428d6c9a5064e0ce411d859102da0cbc2bf816f09060e8c01681b304c646ec8de89bb237e46b468851bf844a08a46d151bda37a09341248dcca37b16442c3857f0b1a34946a0c24b1a8146ee0b7816b01c946b667a8ce919de092411389baa35305b40b791a8a35733d40f081ed19de239c68649a5a3560c9c19c823b02da05bc4d28227045233bc8d4c1c70362180401649a5864e0ce411d91a9235646b42bf8591090626944e391b981de27228dbc36b0719271e0b6816f138a271c01649c99392118c22f8cfc939334142328df6934b0ce40b6832f02de05ac13089bb134e00b44e489a5236e27124d3c16b1396271c4d391b7819e34ac2328ce8a35b0c9c19c823b235205b40b790ab235a46d68d88439236746cc0f081f7197946ce6c281eb197146c68d881f903da36128d8cd9f03c237128d6c16f02da0e8c01686030b2215fc1e486e1090146ae1938339047646a40b6816f1b9246ac01681b1235946ae1938339047646a46e491ab235b07846d151ab8c02071a8d4c59102da15fc0b781b3005a0e8c3008483235234448d581c71b4546ae1d18e03044a271c2308e3303f21b7c72951a98afe16441d184832352089c4e391ab235a46be0fc8d0ca35b15fc2c883a30906089c4e391ab19fa117c36f8d04a3570e8c23284630dc237da8d4c601074646a411489c708ca071c6c651a9838e33ba4ddc16d02de26ec4dc802ca34f089c67741c5855e07128d0c0a102ed467e34d86a50c294666825878a85a70d9c169838d109f20fc427519782960544016471b89721aa42d084d50abe0eec89a850720461c6a8c9c5ad0ef20594437518f8a7a150426a856ca31b13542af8508a30b0854133516d87460e9c23d46998d461a6430a515f8e2e1c7430a51578b5a3c5c85e85d2a297181c2fd8726a28b112c221865b07e13c5e1b98f16a27f21e42e9513b830622ac0bf51358ce20f84220512d8b12160c29d511b8312440640985d2a16f3f8475883fb1fe509a61bc90b684cb09a41968264a1f73dac45650ef8d5211ea152c2a504c531c6385870d18e1438e26e81108f4316ec1bc873d0f41432e03a81d6a18b0de42dd879ea17f18e40e34f7582263dd285cc7790e6a09e4880879c8f43050c3d090b7a05a062a84ac0c5212942c631c81c4a143243c78d508d8aa6173a83dc63d0c721e4278bc5ad1e2d11ae227846aa0cf16fc3d4506383a2442282cc3af075a40de3e588a8a0431a9c34e8614a03f0db47bdc5b31ef540761b6879ca03324347a25015869e1c3c8274f118b6a0de43998f111e89400605a9000a01f083c1c38266a00302ac0164fef8b0612027eac63707953ed6395813905e13e7e2dd8f1a9f3b142c7cdc5890901212642484669f33) (q (ReplayFast.packedGroup 6 0x2006247824913c11fae075802e8fbf0e940178d011be6118407583a51b720ce419782611a5e09244ee47458362011401640a79b7a00bc0b6857f0b1a05bc05381ed03c207a471780051bba06c485580450fc243040168df71aa638ec28784ef13ca0924228c0eb1a65029e19c832f01d60982051c7451a0100261fa8039095e3d3443e80090fd2029a017c02f08a21fac60c80a28e8b123468a43b3891a12ba051c59102da05a42bf816f1a1a33547178e19006210041ce805d01461d141128d9f036242ac23e84451bfe2d8c5028a07013600b40278d5922fe41c43e2811707651d166868cd51c5e3864051805d080200c42c8816d02d215fc0b781f71b3e06c4855847d088a37fc5b18bd9140e00b402781bf1ab230ac08d80830e8a0eca051c16d02de11846eb8dfe805f11440b6816f183233546eb84510fd630647178cd502de05b41d280a3036600b401786691bfe10340fb8d9f009e356467c8d7700b20b1441d405980b203f404187df2322200267cc8f11e513066371808c97b705a40b581a68147028c65e87eb199a32a45ed808d0c5a164419c816d065e15fc2c6816f03d246cc66090ab0fc210a423e8cc519621424668846109d61b5c1318cdd04963062051c08d17b618b43f5859102da15fc2c6816f03d608048d98cf51b7a36c485587e1085211f46da85091a9a370423080a297e336f46da8d8508c208945ec4bdb88a236b23f5cdeb08a2373466a8cf906720cbc3f58bdb04ce07ac2f68dc48fd7161c2c6842303d608045f88dc51bc619a447887ea9bd711446e68deb1c313ca61008de29bd711446e68cd519f2395c6868deb1bfe0fec5ba80ef1a7137ae0b6816f1baf42ac6724dad9b5a33526e6c6e5011933e636d808c97e307ac1008dc50a66378a5f3ccc907f23312228c45102da05bc4dd8be721562fc420984191bed2fc6666840b19892f9e10289a497b70ce4197816f02d6039484882c288a3081422849bb8dce0232228c08d0dce26ec6628ca902d205ac66685db08c2216c101887f198212d42e5845096eb022c24e8f2893871b6404649bb82da05bc85589a583f232e2418c05d07b9206e33e90ea81f705b40b4857f0b1a04bc07d812c8fd714ec1f847e7837e08d2376c16d02d204ba312c637085e11c41e4460d8bc611461cb81a6826f05b40b7918281db10d433a40a389d62c02046c9a5064e0ce411d85910afe023468880a30906380c09b8cd9008a469c22880871c3a183469e80ed1c6611841fa8bd88c1b03dc70e8e3307ea123c5ed4451811a269409b8cd908a2021c4134451811a269409b8cd9008a368c19c832f03c207e46e48e530cba076c21688c704cd109607b8e32826f023419383390476269400c801b026e0ee61028e52826f07dc6d186330b220ce419781eb040237246f3865d03b6109430a8685014a4672051c053008e26ec6d1408d934a0c9c19c823b026e18343768327067208ec4d281370c1a20c4051808d08ca23648cd408d8c1a04dc4d28327067208ec418808d01460ee44138cc919a208a40178451233633140288cb10c4a206c83c8bf10cf3022c05344518b2215fc1d583f709062f621dcc9a5026e18341938339047620c405185910afe0ee41d58465090611421dcd19b198a10c41dc4451934a04dc3068327067208ec3f58830814708a41938339047616442bf848123923332046c327067208ec4d281370c1a20c4114802f0b2215fc37680a30902333423180f9011a466c662845117b23b8c66483ff0dba3352228c435077307e466a408d8452118c0b58b7502d22d04651816302de188c1dc83f321ae216c83c882f01ca0904046827517c60e2c2b181a687732f6477183f51991028e3068327067208ec4d281370dda328c2a18831045200bc2c881630afe05ac25280a307560e6c31184650906270c5ba85e101de2f9c65685af0ba2022c3f688b3014e0fcc3f39079104e216c66483b919f21efc26688890cf2125c22840a3864e0ce411d89a5026e18343768831045200bc8cd8cc5037206a4028842f19621894217882719920e7467c80ef195a022c0514cf980c62fc60778cac91b307e446bc6df19a9189631281b9045206f48d981f9052e198c66a912919c1028e6588327066a206440d87bf20f2028c08b8115151e2a0c27d82c08ddb20c42c8857f008e120c07b804704521bb2418c5910afe32a402380450906469c67781f911ae3432376c9c915151836418813711b2081468686571a1a269400c801b064e0ce411d832f03d607dc1008cf519de1bb40ed86330c1a467246cc16f02d6039412f81eb19e920c609b89a5106223645f88cf9040a34e48dd825f1b5b07ac6e24cf9840a32946ff805319cb07dc6cf4ca587f61fb25f8cbf1040a38625f8c6610986425a46cc831194a33942c8857f090220c40408137134a0c9c19c823b01f22364062822902d62dd4040816f1b5a2f6467c844b0a86178c5f38bf101ca446c368837917d936b61f984191dc6386267cc05302de05ac072825f236133962c8857f090220c41148081026e0c9c19c823b02d60f3c6528b7501f2031446c840117b211242f1854317ce16bc88d837506f22f043688bec994b118c46cc2051c5d235e54586df139120c636e81368fdb11948bd4425866a16342998dac826f269400c801b064e0ce411d85910b0e) (ReplayFast.packedGroup 6 0x15fc04c848106720c9c0b4832f047609841248b4f182e02845e149b78fea336404c806f01191fd606284a50132020407c478f83d63722216c42d0f1e0ce4193832f026e08ec009805501f22f6c03780710b9609842c8857f09021fd47198d051a6636f41148249178207844e482a900091fd68d58169136e34f46e48e1d0116092424787f5178602845a749b788c608a45e882711781269e2dd8188885b1e3c19c832708a208ec216445180d60232216c78f026e058c0098451085a469c47391c088a3058c09b8013085a46fc4738450885b058c21684509327013c8d448ff80ea039246bc66f20ca176a3c7c78f026e01d403588d702c523661aa878a91af1b8c24d482f920a20b6818838c8f1f46e43c747eb8926123c71045ed80fa17b23efc5330a751e3e09b878f00de03e23c7c0f9026e01c402a83390db20cbc1338bdb0b961b8c3768297852e36e40f68e188ddb34e40f68d24852f1bb4717848f052d1bb60f686df1b790a5e14b8aa48dbf0ffc3c7450382da05a48a8449b83d608146e24451826e004c0f581f7040a367c6e28d0d1ca60aa403a807d134e34e46528e18885b058c09b80130b220ce42c3832f0afe16340fb842d11ce01d403e80f91a42179c36f8da704ce093424e8bc282c704dc0098339064e058c656807508a2126c3718451826e058c656807508a232f20b1c13702c6332403e8cbd08a204dc0b18cc900fa01ec19780c50672098465e82490fbe06ac65a8ca90116015400983270a0618b421682350dda07223efccbd03d23302376c28b0afe163421487e1055e3344658850b19c213b407e803713c6178647f811c8a0704dc0b18cc900fa0ce40098327093708ec216c8e72365058e06280f902c6093466e842d19a20f3c65485e10935125e1018cc082c7125c19c80c5065e058c133842d19a2140c2f0c13700260ce4193862504760aa446c8cb88a0732a40b18339018a0cbc1338497079e126e66286db0dbe336466a8be70fd9125e06280f882c7031407c8aa5085a33442f0816b02d2069c1c58137079e0e74654808b00aa0ce4193849b092e127466e850319621b6c3ef823b19b220b411489b702c5140e00981690dda454c27f84e3198a338401c86270a06216c41787df8db609d41148cd88a0733141db8be711ad058e2528ca302c600dc3e2810111122aac45985d088a307b466a442d818a03e409b842d197a01e465a85190a86161c2c683cf0a7232a419c832702d611441268cdd0db608ec66c822916f6033c5f74451826e10b465e8079196a150c2c3858d079e14e422885030a3232a419c8327047633641148a908a070ce4062832f0db6099a228c13700f232d428c85430b0e16341e7853908a2337424e8c1c88a304dc03c8cb50a32150c2c3858d079e14e436f8cd50806130c609442d8a86031409b801306720cbc2bf858d039a092413091b303da07a466a8cc10c661f840e48cb1055e338428584ed154d04de4dd802e814704dc05183f9081e385209bcdf31bfe100c6fd40a381463862053c6010c0600b2051c3f71c8500be4e18993005e029c0d9816d02de028c7178137074a00b402283b383f2001209bc993014638bc71b802f014e06cc4de8df71a0a38441fc8b7508a1028e01780a706720cbc0518045026e1faa051c02f014e264c1d985910afe06cc4de847d011a0ce41938235085a028c3348087212d028e2c8857f08fa028c5f0850308c226e2281cdff03f23632051c0a30a0611840438bd907ea102c70c45039be61234703442d82da05bc01689c70c02183c35a89cb094e1edc4e643b3843610b41d987de885b01148d443b3836626f428183b3081634341128d9e876706cc2c3858d076610b433489b9044a367c1018d8911e214cc1f89097085614ea1d9c9bd0a060ecc4dcd1af19dd0ece11284611b3e369c8c083b2932700bc0538339065e19743f5d1c503b51f7e682860b844a0012281c9e519f900262308008814f1fac053442d8b22161c2bf858d1a0208942f340a78fbe023450280a6852f34e41248dc4814f0a5c197833904c2029c19387df046a00bc0b4842d0c1626e44c982250142364c4ed87c321a510b605387df005e26f421683f3236216442c3857f0b1a427c28149bd82da05bc1d18047005910b614b8339014e0c9c3ef8235005e16442c3857f0b1a11f48d889bd085a140e2818db8937b46c42c885870afe163484f8bf10a0707842f342978fbe0a5a053c7df014e0a5e67a81e119dd029e19783390fd609842c889dd064e1f7c11a80a7005e02342bf829713b211f44de846113be140c112808717b1140e6c285031a421954247808b049246924efc16d02de00b44e389df14212766197833904c20a5c0b6816f008e00b44ec86d92379277e112848f1a4127668da89d8852f05b40b783f5137a011c01682970dae46f44dc89df044a3bea4decd8d1a5636d4112848f04922f0a14bc327066a0fcc1ff83fd1faa367c72184fb09fa089472d8d5905820a5c4de49dd8fd627724f2c2251b19277619c87df011a16442bf83a308fa029c197826113ca2774502d1bd0dae46c23efc0a7005e02342c8833902da0cbc2bf816f036242ac022847d005a1f7c3f5826113ca27748de86d7140a37146928db507fe123c0318f4c940b09240f68d3893bb27744f08461091e34aa4f2ccf519d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8e1b58188969f0d84060823a94230e0419f4a05828616d40c349e58b1211ea11ec2a70479278e3829164812f09f404b49df86b607044eec20f046d276e36586cf0c2927662d1913a939b0fd47a648a58ef222924e4c4112139271e1a491989387190c847446b894e11aa4ddc5bb1ec108be200822e9373155c85348438742210a422c3a1108921b61d0886c89a70e84269427b835e09ea3e4c1af0f9120d61cf8834936f0d448d0478f8b761e3a3a2c3730e8926961aa8176887700fc21d41c58c7a071247ec03d11f90196296806491e718cc0e448b780ce22da415c49d0c9a09348a448019fae1d7c3b387651f990ee631d83b881db0e9407642a980a60aa23fac43911e51fc60298e808fd70de4817890f0b761e3c0c3872b027214ea3f4c38d209246823f1c5bb120640bc48781890f8b0934862478f86f21e723aec355101640cc81e8f7510c11d162d98f268ddb16ec817890f030e0b343ce46db8b5a174a36bc35b02d202e43f2857d030518362d485d28be7342c68485928bc30c8411b45cd811600dc2f045918ba6161e85e879c8acb430c2ea409184c6099c0488f6c8a3b0d247a445038d5a08ea259c51d10dd126e1c48f3288eb11b423a8592887f18d440d43b980a2173203fc16d02de01fa197c013212d058e03980e48147028c70a8e11081237ca051c0a31bf60ff46fb40a387ee0fd47154083804643d203fc1b1009600b202bc4710bed00c602b86e300fe126c0418297026e01f4371807f01060a5c09b8451093601d403c83390b0e0cbc2c682051c3235dc69c8163006210fc1338e570a82397c12680a282c7386424e848f1cae1b6c7174083840a339203fc6e300fe058c66a8297134900c633e86e3066a163424d866308a21ff410281f71c3234e46bb8d9f073a017431c8297026e343401180130062022c87581c9038e0ab4157821b1ab21bfc07e915d048203543f891230fd21f1443287e30cf217cc1dc808308b237fc1f985f688a30814794429780960a5a21fc339065e45747c185328853014428144258852109466a442d8eba4562214c4291b8a07946cf442983e607fc6c24425997a079c65c42978c7208cc0e3407f8dc601fa13ac659232901fe14b807f1bc609d40f48dc4852f01fc13a820303da36c213ac06f005d03ee12b849d225e2e3203fc339065e15fc2c6807f005e01ac037807100da09846b28d1d1ade07b40f082491aee358c36b8ef10fc243046bf82751a92360c287849d1ad6029e2778c1a80ff01fc0098041026d02360b6816f014d01fe03f80f70272161c19783350b1a0a5c017806b00de01c48d8862d011a10fc89b82f50a824104189408d8272161c2c6853901f602340f0800c805f03dc078802e852f01fc07b8297011226f40d991b4852f18dc09c83390b0e0cbc2c6806b00de01c413091b523621b5c89b8541001a07848de8dbd1a4a36e46e987eb0147148460e407f81ee18e486081c9038e0ab411980a3026e15fc2c680851faa01fc285427588721ab447940a3846604dc15690c10c7206c42bf858d0a1e028c0428274814704dc042813700e201bc035832f0672098409b80550dda028c2e5829681470cbc19c82610ada02340518249154109d62bf858d0a1e04dc038806f00d60154011821b0272161c19a86d7226e150437f842d0d3a0e2c0d286150aca190404691bd04ea20ac40f90d5039e0b4471f8e270966393a046c58d0afe14242c381390a7237046dc8db51a9a14642758b1880af015c719808d01ee3362046c2051ca61094701808d0026015c7198e6b06720c9c11d81f711ce368a212c08d00aa004c214842500de336410281f70402394c6d18de70c661fd40e444259b9210944db4429884a33641fd8e1d011a008c00980ed0f1d109602b8424811b023402b80f51c650ee61fd83da80af015c22880f11a21015e66c805703ee368a076c16d02de06cc03e802c80ff05a40b5860c80af114468880571b9201fc07389b680ff1144688816f009605b403f81b1005a0e9470e80571b920ce41978d3d04c2200203fc07f0b2235ea03fc4291c3a03b402b8dc902720ee403f8d3c877301ac1dc459180ae372403689b680ff0ce419780c5091e092403f8261010a303a214c0710773336402b878e81db03b466c84010832105c70e8e531c8e18cc21440ed81da0fcc2288d11009601c470e83ff07ea394c70188e7017a23ca076c4511a22012c0d8816d02de42ac1dc802c80af05b40b7805701da3364037874521560ee61d28e0307ea3872076c05702da05bc200840d1c3a380c03e90aa80af1144688804b0b2201d4037807d00f234f466c8e1d091e0ee431981c90cba015c07682011bcd03b63198d7b1c3a161c2bf858d0fc20abc0768d5d1cce142c72385390a3213b464240579a7a336470e8e03006a015c36e8e628feb00d43f082af1aba399c8bc88fc87730ee466c459188a2344402581b102da05bc01683a51c3a164469e848f141205bc0b681b108a23444025802d074a129470e8d3d091e42ac0788cd90402379c29980610fea201422247f5874a38742c3858d0a8235ec2908a248b2311440748d1088a302642c88d3d0fea11444dbc1eb19b11fd66e48075026d11462c88d3d013211423a2c16d02de1d122c8c0990fea33642c8848f1c3a01c40464591936e372406284a50b22) (ReplayFast.packedGroup 6 0x4928d8c8750bad3536487902f041e0dfc6a650b1855242c488c817ea33b0d544059033134a1e2c04c919c99cb416c3c5429b8e020a6a649cce515a930de31e87248ae715cc6498c368ae71c2c2b951af8c72072a8d6c59f0a110a260e4801f0bfe0a22660c3611981422e03c908aa357171489c4c3186fe441a2b9c7091861094648787790ae609428d4c3490f15469e26d85928df7199437d4b4f8d5a2d3a8a0c60722810a6e089829a81a3031406851a586c60cfa393c63b0e4d468604a845699271c34649519d8d0e002a78ac36f1e29466e089850ea1eb0df41ac90f4a33309e414c519586fe4182799c36d1e650b4e13c82d2a32345ec3cf42d385f20b4a8c1d02f121e35328c0c34322b145fe869905f202945ee1aa89131236457684a8b8ca2b30db485cc30507193e5e425890f1ef520fe39a883e8447088c3fc40d182721cac35b80d0907f0dcc17d827902ce16ec3c789bb21722454062820b107e3e5c1304d77870635da703c65b0c290e061c08e06a12b0d5484a5153822a04643e751518c72448a8a4c1d104c144ee141833ea25f012c4795123808a0722883d02f121e35741998d4ca1eb083c82e8913102a3532682c4b91a09439e7a685892191394e729904ca1a70d3408d903ca1532134853c367071941761aa880b206641726a6c3791a9928161b88a04a14b240c3c4505d934a41743c54f539ea63e7a850c80b20794276029847ea12b202c819903d052a2182848c62f0e491e1e1aa8787134932860258254993707e40fb8e9c99330ea41d18506988b012c02482b8892f326424b8c449933326465087371935326639a873d193120f641e884a829f053c24d5083802604ba832c35f1c661e42831d0cd1ccd41061af801b22be40c615e804f05751bb61b986ed101140662dd8379030d3fbe1af871f0b3a1e427ebc3790dd9269e1bc89a69f9b166c24185890a1d3e76023817e9f07399c02282b888770fcc21d4f7596562c6c2aa8af69a1334245734f6d87c21122057c215015e2f3a7b0c38d101e3c6a7adc6b7018a09927acc55f09aa3d361dd87dc9e6735943cf4f29836a06cc1314f2783a2418c03982649deb0d745ed81291c753a0686283790b763d6a733c2b91c6e071a731c78121cd397e26a855f0b360eec2834de3921e378c3bc837102ce40bc48789a7059e03143fc820b04cd396e25286ea9caf053c0a4802c859f0dcc2dd878f059e061a729c9030b6e4282651c77f194523b613382610cc623b2727c59b2151391e38187c09137226c2914e3f89ba164a6c4c27d0702362271dce371da60ae210cc219090135762dd8379205e243c6ae4e37857218f415e4a1184fa2842719c2bb0c723362713c3531e9138862d086a90f2120f6487878e84a30dbc487883d04a21fe270ec5c5032d386681d88609c2b166c23d4e078b8a054c0cb4d6f8fb224623c3c8110f0d07f67448e7903fa3a4a364c6c91add380e2c5857d0a1137fe35587909bf7171c8224dd38cae374a6f9d049071937ae33886ea8f4b01ac03782608f371e6c57342a186b60a843d24da786b606fc6d34de7840208140f58fa29bc71adc8624d638e6626ea621c355207931061bc85bb1ac6431224bcc430e663102228c451092e33526c9c3791b2536b613e82ea99730d5465c4d3d813236b25f8c3551a791e1e48687868f4b08b419f475b8eb61e945f84ddd9986080c66b4dd78e460aea6e9c6590f5137363b7904e9b93044c15c4dc58cb21d5a6e0c355207a204480c4dbd89c2164a6dcc5b506f21d140a18d629b6b0ddc7bd4db1854e0cfa6d6c7d91349369e02082349b27083c1309061018a1adc6c989a69b47099c13086631b3f01bc4764d93a05a43126c6c4ed209d277e35389de9b13054c1774bdb8b3e2f6a6c1c4630f1532e681e8861022632e26bfc59b1f39034e2e3838901a535ee1a4904e9aef1d443d4479b86122caa2b9c5730f390946128879a9adf1a6c14e46d38da642ea677c6ad0015034e67780d317c135ae2db8f589acb2e3448d4d63a05a061a6aec78f1dea061a6acc1b71991354e0e990609a5f0db46974d4da18a42544d34d4988ca3eda69ec78b20be269269cc5771fdd34ce3c08213067d34be481890d1a571bb45c64cc18182330218ec09921650b5613b87f884a30c7412882d49a4b05b413f903e9a430d5481e905f10c1347625c80d89a2b142c688c701209d3436377875f0859306e3538c1a9a1701e40ed41258e460af208fc11f024a00b2684cb2b05fe2b52682c3bb02fd34063808cfd86ba441a67cd03103112e3e1b4836b171d33d61ad8333054e08d2677c1df118601d424d40d381a6230c03c819698330ef460c4ce986660c9419c84f899cb2c8c0a18a7899c30ccc19282ba99bb0a0437f442d885a23f266cc2bb057a013c0e34cc984fe00b24f2c59b077627942834cc5a05e0622660c5a3030532f614b82c099731c041604bd18e9e2f4265ac263194a099a10cc45308aa086227cd05709f20cfa658c36b06ce2e72656c04b11cd32a603a8532994b01d44764ca385020cfa642c5ff0bf61d6a615c33f20ae084c30a4c1b8382002a60cc44b088201c41f841d780de075a60bc3bb08f52fc62af8f7697cf06fc0054be18b8e0e243d44bdb8252060a5e8c7490c292f0e109829c97830d9c8254b8d8fb60e325bdc5b50311)) (q (ReplayFast.packedGroup 6 0x72431c823a80ab015470382051c02300670381b10c7e278c93848e58ece1d7c6ec8c371c150fae738875f1cdd0f9e3738e0484d706c402a8cc70c7e095e4f18cbf1c0e07b466b4055874a1e0419d858f0efe0cf42c283310afa1df419b81b107360fac30e84131b36278c37d86150c821984678805500f601dc03883e7196e0bd41358caf197e339c66f82d104ae06ac6018c011812073c35c873911c933c61f584130362366c4f183f319e23b860f68cbe9b370fac207841307e60aae31e86390bf618741cd82c31b36015403d807d00e232dc65f8cd319b6338c65786491dc2337c33b82570556499467342ab83561bbc16885f90556073a1f5ce0707d6335c1f9926f80e233c2703c1b10c66381a1f5c411081a0fcc7188e4507d649bc41d927183d6371a937d26506620cdc84382f4a42343ac37549e38f021dfc1d292108d27234c4f18692a4db1a24003916484bf198c3c0877d091e1b5412f8caea4333aec27e9218a4d71dfc3be86670ea949a60278ebea4cb1dfc3be9264a4cf0fe447e52658cca14a43aa52639c161dac6fe52618c3a104c8b5525f9c4a1d7c714462580a60cec1948624986f1dfc3bd82af186d49761cb91049dc31e0419d83310efa198477182610da9189677086250475496e2f28e2ca4b310343748e1284d31e3c2dd82688a5b14b43aa4e078f021dfc1d28e06a4af18fc3bf877b09f61c8a603d2191d7527ee23290d693ef39142038cd285970cec19882630efa36ec71182cb0496301c6018733181127d64fd89f50e6627da27fc4ff0e4549563b287711be1494e92983ff081637d2929ce1307f237e2179c2f3047549462498c00a49f376c0348db2a49b36fc0348e12a4971e043bf81b1074618fc30a52498c4213a422f83b0a48f386c70083fb19ad491630e861b1c153b361138ecca48718ec81a524189d2189c389400187ea117c31183db0002435a87ec59b21fa143a915c36d245548fe2a986da8c53202c819887502eb05d443045b185fe429a251c8d90b62113c6c1809d0d12128c24f806307a640da0dec31505dd00ee01d8629037932861578ca0a47b02ec0bf523b88a61202879c65521e52f96232803917ca449a91cc03f037935966b2901ca40b16b4902901ca46f1654283457b8b1215ec28352358b7a3dda919c0f102fd161e2d68586a463166c2835083803e420a917c8790ba140d62ca855d206948b62e7906d10c148ae1a486db0b2222d445d90330fb648a66bd876307191a7e32d83e8853b1a7c14e522786f23dea85cc343217148962d4854d0ba5488e1a6903c9ad701d48e1418b86f2062a5ebc3770b211b7e03186de86730d1c5eb432786ee35aa02cc33900621a1c193823a806700cc02c40919e5202420b9c76102e5035e1fa80d697ff0dcc5ff4df3868e37ca7d7c1f903c23eba3f1c3690fc53e062d68f810ba548861b6836906ce3022865c3a50366432a7d9cea508163ad2403c557100d3c0e7d98f0304963c3a90fc353209d4876012812ea4370d440bb4bd786a22f5a6f9cdf302ed2ede2d685af0b522eda90cc4fb0579485e82f88aca42b202c4d2809906b608ec199875ca0571d744d28333205523ee1b588faa42722d42ea43b987723382908c6690c29483e1bc88a4a41b2ccc2ab8afca417217c29b5209a3da47be75291ef1d69478e8f18eb503da3a42903c5890af6142a902d1c91231161e2c385d49f033e0445952038b5a4072900c10b025d47fe0f081f71d1d47c60d891f0a3fb16943c851fb86da2292245c075091547e6199827d19692f5e1aa8bd697b70d745ed482389b2208a0b0c4d902c13f0e1408fc2a3ef104c7ef4a1182d628423f4c3510fd147d63558fee9bbb377410082051bc947ce1a38176a3db47b47f283fb1ff947c60da8236a3df0fe475551ed880e104c7ed51eb8c721ad28f4cebb02fd479e09c853ca19719a48cf448ba196122c11c4edd844e089476e4e9b9d3608041018eb49d373a6c1028fc89d3b080c74e51e58c5e18cc15d51e383d608147d851e18c620f2a5a4c347068a2d228efc3970f7947761af915f0f2116462d685909bcf379c74e81ed04063a2274ecde71d2607a474e51db8b4211ea741d1db1d22078474151db83ee07ac7a751d98b4611ea880c2ad2201475e62280c2988f311c2ab8c5aa3ab02dc01651d184fa0e0c17551018bee4402411c27f1045453631c8eeea2030abc2874fc38e3236627a8c2a90a120adc2834c2b86b630aa6a4cd491f8533e640589b697133fc480184071d5d2dc6195832105812d2e5b88b88840f0d1c1a28349169507fe2d79101030d07f61b58cf883f7154c52c41e7a3a215342a98b1883cb1df413e914c83c7078c0fd81e503ce07fc0fe41fb83c6081c0f881fc83cb39ec0f98f4683c73d440f281e303f607f20f2cfa303ca3a727a8cf631ea207bc74251d38c761c8a8e8cb250a8a2c728e7c333064a0b0262bcc5718b6154c62a51cd80e601d46d64cc9a0ae332419f51c990ea17527d9c24d04923eca8e3c6070bf61c8a6ebc1b1036e375a8e2ca7b0aa629d26ebc6130c06375a5c4cb8904da2dca8e0c51d0692412a8dfc5af06d6204e2ea8813031146f6416818898af15342a28c56a3772b8c2a98ae8a3732a542a68a9096e309c41398b70a23716bc1b5911aa36b26e4592854b15f1049615e86f71c6e) (ReplayFast.packedGroup 6 0x3dc0328543079e1dfc2c2877d0b1613043b5876501f6338c73981f311c23742260c0f70982177e1028cc689831ba4032854301ee1dfc3bd8ddd098218f476382af1c061ca2260c0650a86162c2be85070dd203dc1e7844700aa378424ac4e918dd120e1028cda887b07b41018db287cf07b46db42d184063762032c62505a2019437243dd892a2222032c065087a18943748ddc80cb0b4403284c1094a01543ba877b0efa177c1ee8c7918fe31f430d8647073a16b42e788b3116a243c819879d0f320c5c18d83770f1619dc4e188c911b61b1c24a88890de2282c3e043dd80ca0b4431286e90eda1d046ec42d18dd218941688e4480cb189426086e900aa1dfc198877b0efa0cdc0328e011c8a379472e8e610c7a3b1c6ad8723007a138c3738e550c460edc42b90d507ba371c0f790f319ae144c24143dd8ef618f43bf872300aa1e040d886670d790196032861d0c320f9a032c0651c9a03ee31e80fa80cb18943298ec70c7a191c31284c100aa1dfc3bd82031be237646a8803d0e46138c1db885721aa207c032926b1ad2144c03383dc903f191c1e7805506621df419b924f1b660f740f985131986120e3ac848305d51af693586150abe2562329c2031bdd189631285df24b9073e70086270ece371c034865503560e742be877b0efa162c08984ef11fa143c42b881f21aa194c8798bcb0cbe144c72c8759058a073c36286bd192a391c64b47678efe1df433382e10ead194e3bf877d0eaa1d5c28982e121e6371a312c4c10dd239447228767062207b46e144c18dd20f3c32989f7098239143128446898327dc32986510dd20e7402a8c37087a355c2608cd719c618743af866f1196232483890d524ce22dc6598cb7082649a427188e88983194c4fb8d570dd2130410284130c72185c156803500aa39544188d79116e218c838916b21ae138c232813102f6343a418c4130bf61ff493844c18ca627dc6ab8c370982194437480550afa162c28782051cba356c47e885721aa20c428985669aaf015461b86e91c02491432888e50cde232486a88b71ada10f466388310a2613042be858b1ace143c2b349f78ca6194437480550afa162c4fb8c371aae380447292450cde232486a88b71ada120c66388311aea143c6b3c4130bf61ff40f98db69aaf30dc02a8d570906359c6b884e324d2366c6f0c20519c5366e271861d0ca21d7c277866f1192435465988311aeb144c7364d719ace355c2418c370ca20e7402a857d0b1623a4209850f15e523a602a85fb0c721ff43888ce303e63742388c61d0dde1d7c33788cb20e223a493083b707621c449368cda9acf1ba46ab8483186e19441ce80550afa162c72e8cd70c4e1bbc6b388571ae22bcc28784130bf618e43fe8e551b8e06ac3e086770dc239626b8c4e309de49a46ad4d678c4e015447e916b1ab6138c9344d578b0a1cac2c583cf0a82453a4fbc6e91c8a194c3128767840a334a329c6e90ca63914372c2031bc1194e32986e905a337946ee81e905a2371a329c6e50dd2187432880550e821d9c0f8866f1192435445b86531bb91d0630e80550dce1b846f48ddd1bda2f940798cfa8ca7120c32946e59bb21ba41018e008ca70b446b34625808a37f430e865100aa15f42c590c10a0e39343af866f1196232483890d524ce22dc6ab8ebf1ae9140e69f8e0500c618743a04483808a10f48954413809e194a168c045087a45820e1ce4710ad03ee3bf877b1d8e380c391405b86760ca4168405587e6016c07d81c30bee015437482cd859a10041fd8df8859b333c1fa8cc680ab016c1f981c30bee015407d8ccb24b237d20e1c0fb07e6070c75d82cc8597163c2be84128387163c2be81c30596104e23e829708f50b2e37480fa8387070c07d804f0c66071c02d805507e60cec19488410596015c239823a8597120c6658e13082e385a0e1c0fb065215f43bd877d066e162c0e1912f082639ac165850b057a178c8ef42cb81f60fcc31986750cae196432e805b00aa161419883370b160abc27d82ed0a6e120c71482cb1bb5120e2418ccf07fa334a241c401080a38b2209c0fb059b070c14b858f0afa1ba423d41c38b1e15f40e182a908fa1b9424141c386760ca428140fb81f6016c02a924719ae386c202840113ee0b3471840fb80aa016c07d81c31996100c1fc8cd3059a331a0e1c05500b603ec2098407083637d41668e1681f7438466784071c25016e02a833b0652011402d88f3038642740e4863901f6386c92982d181e608ea07dc05b213a0114479805501f603cc60440fba4a649ca02dc05b00d6015407b806d00de008c1f9878106761dfc19883370362098493a925301f6384c6988dbb1ae2386c1248633226e185417a8e290cae0b449288e2281f7016c02a80f724ea494c135806d00de01ac01183f30f021dfc2c2857d0b1606c49398ef10c6618543128d9b220203ea6cdc5fb226e434207dc5fb24a60cc419d82610b0a065c1f983370b160bac6cd83f51c0235b489b86570a8203ea93ac3f318070aa42fb862586760ca47b442cd8c4a0aa207dc0fb1a4e07a469440fb81f636cc6ea8dcf0a420b341268c0281f703ec0f48deca4e738041fa8e309b37377c678c1e91b7d09ae1358cf11c2e0fd47164cf188120fdc709426b9bea37e41fe8dfc80ab0fcc02a926f04d5302619d83290386))) (q (q (ReplayFast.packedGroup 6 0x1d0c289851b07de38b42158205199d035e32286ef0c3a0e6c33b89c30e7e232c46487970f2a234c83891650126461c34a81ad000e06bc3a1845b0f0a09741db40a78002384c70381ed1c61018e0008e131c0e38c40d8863d13c630dc6df81f11bbd00260008e131c0e38c41658329066e06c40048d0700ca38d40318e3d0c7a3b1c0e28ef713c63e0c6df81f3199d01963c0877b23d5018e0018df908ca0faa004c0011c26381c7188df900aa012c88c81c7051618f471e800300c60ab40048d5480c700047098e0701aa38c2004c61d11fa10b483885f11201000e3af876b1c824994716400180ca0b6c00080031c62002471e80a700c503561018dde814f015414b8639040a080c0f68ccf1bbe36fc02283110826302472085e91aa9018e03280030dd6000403282db000638c40048e3d0c3a191c02a8205040607b46678ddf1b7e0c443318e410ffa1d7c6b9866f227a22da004c2050406333c8608dde80071b8c319800105b6019416580550f020cec3bf83310afa162c0d88e350dba38e432686770006185432c865d1c8236fc0048d0704c6092c0f581e9199e377c07390c10fc234d471e8d550a1e127405340098356188c1ce877d08ca125442b90d50f8243cc39787391905000e00d88e70002019471a86dd1c7219dc32682db0c460e7402a833b065215f43bd858b0476000c6ef87e1194235542878e3d09de23f4519891f038628c2001c02306760cc410081e9199e36fc07382672385000600486dd05b6000422f84610006395414b8d0e8007002436c800905b6000423083d90c8e117c02a8483039e080c0f6848f1bd2372c2818311218201843af8e688003002436c825f00120b6c02a83db1caa343c0008d3b014a371c0f580e719ad00063118063091e12bc06b887d10f6000c469907121aa1fbc00080d50bde09b434b43db8012097c02a83d9039e123c6c88652839f191c02a8d3f039e198c1028203195e34a418890c10ffa351c6a28d1f0ebe43a445b43d9814a0f5c0f6820501ce32fa1ebc1ed19ed097e1ed82db07ae02640048065059601541ec8625040a176c10181ed10b621fc25784b50b96441432880a50cc6097c6948d9f008a0c2c6044651872e36ca312c09906760ca411d877f0efa395469d8623092a08a4052885717da371c86a90f30a261ccc8a38e6087b3026419d832904760f6472a83eb84522fa21edc6d900110f66323861d11ad0f5e031848f1399073e69d81ed1a4d002616d8065059601543c0877b0362073c1eb8e65052e18e435a8d1704361184004848f1a860f6466f86e31cb2191c30e85db040607b48388ded1b9e232c860831107d619ba1ecc3cf0efe16142c58205040207ac72c8ded1b9e201432e8ca90a8236048108e710a42285a1ebc1cf05b60154311845f07ae337c02e803522f2435a1ebc2db08be1a1c0e7806505961bac02a878106761dfc19481b10c663bc4260848f1a86039c11d41cf80ca0b2c16d83cf07ae123402a87810efe15f43bd858b03620f6414b86390d6a086c31283db2042282450a844508c2080c67d84132182143c0e78d1909de28821edc2db091a0a5c03282cb0f021dec31c86b50436189402a860907b61184101820503da33ec6558cf7082643040228667039e34640e48d1b0bd30a2c68643db85b6123414b806505961e043bd86390d6a086c312861d00aa318c2f490d720e20f6a312c0091a1d17a631c8297007a00e467586250826080c67d43db891a015443e84ae87b3019416582db0dd60f5e246864d00aa1e0419d877f06621df40d8863307b218540418a2f142a117c3718a2907b6076c12082670bd20f5c289873324d601822f4ca2908be01543bf877b10c6219483888210d8e17a43288e691d8e1c8c89881ce8ca3117c2308d130ef628b402a870922d6039c66d43db86760cc46e58263049627821ecc48d0cba18cc02a878106761dfc19881b10ce2130422f86e31b96098c1258c0e85b70b6c70083d90dc638121ecc0651bf21ca4704848d0e523824326806507b20b6c70086331bf20b2c02a87810efe06c4260865108c6238c67f886907b6017435e472987b21a1c16d8e010c661e0419d877f065206c432b86150036071c11d80a51b6e07ac35ec0e7198d194616d8e010c66019416580550f021dfc0d884c10ca2190432b865d1c1236dc33b916e8ca31e043bf877b0c2a020c51686890dba382432686c70482092c8e18db68983318c50a84c087b30b6c70080651bf20154696848f07b21af443243d980c61dfc3be83db07b2190432885130eaa383235ec82110561b7470442db80ca37e402a864705b634b43298869119e0154101820503da37646638db7218201bc29992451c1a239433742db8d7a191c02a8203040a07b46ec8cc71b6e01ac8608533248a3834472866f119243541eb88b70a2635b416f82da8d7b01946fc848d091e382469680a507cd194e031848f212518963c0877f03620a5c31c8d0f098319c430a4495807227ea223c0f11a25073e22f84611abe0a5c675406580ca150c37483cf01ee111c2608e0119ae073c7638e031392356a0e7c1cf0dd2130470080f700ca150c1e7844700aa15f42c58507092a39720e7c6e9098238040328543079e03dc22380550afa1dec2c580fb0a0e3974638876f09d21d846168de51cc20ab40e78d5a8983) (ReplayFast.packedGroup 6 0xaa402a80d5218210f206ac0d50d5a39a206ac61b0ed619bc35688c91c3e372c03090d500d24552032c6ef22aa43e4389405b806a000c000863f055215f42c58065087210dc72a805b2182104c28586ad0799016e01a800100ca10e421b8e4500b6386c925863f07461e043bf85850b1637940f48dc721d6199c72c8e610a6e12343b4851719110196601800080b70004210926e806b000401a806501aa3004000924b1c36197402d40d5840a019600080350c7e06c412b8cca806b0f3c2528001249618fc1d187810efe00d432e90eb00ca112400082a9094a03642fb40658002492c01a865d1bba018e2f1925c806b0154000924b006a018c032865724e1019600181eb1b96373c14b822f19ed018e19d8331197e335c32b826319be12341258671181d00d61028ee08007000434383a30c7e000c01a806319ae12943c0877f03da484465f406380020aa4343833b065203c411d403580020aa4343833b065208ec001924b0c82015470386570cba00d405e87f4806b332c66f8cbf0cee123412591751795000e3438003094a000492580351c0e00e633086ea806b0004154833b065208ec92580390ce200d202dc1eb1b7500e600082a906760ca411d8081094a112401ac0bd0bed00ce20988de800f104c28540038bc60004003800307da000484e8329066e0f3427d84fd24ba0af2004c33b065208ea003c5e30ad6000e34384a500020aa42c7857d000602f424040038bee157c1e640018002002441d82c500fa19a470380070102000c252805506620cdc01a908707e2112c29585290abe35e417780331ab6013c1568f5d1811002600380011c0e081493840018002002470d8035840a001a004c007000237d401a800300aa1b8c70f862308be435c42d88d50012086c8c386dd1c4500260008df500061b8c70f845f000e00d402a862321ae215c319839b0f021dfc0d88ef311ce006c30a865d01ae36ec71281ef055e376a003c003094a0b2c00080550f020cec3bf83290362001c3198e071bea332c77886e31c3e08ec22f86dd1c461304073805a800f00040038ccb0002386c01c800880b7124c69840398002386c01c82031bb500e600180011bea00e470f845f094a0b2c61b83111c4a38a43af8b06807300046fa861d000612941658055052e0194681821b007211842ed885b20e241e446586791a6200240528e230c8619bc1018ddb186e0c4492f400983da36ea003c1b1000e002402d8cdb0c72278c770405b81f6071422380fb0386016c0e28e4903621dfc3c083a51cca198430a863d1cd213a406a80630c3a000c25282cb08c2176c83888cb03621dfc3c083a50cc2185431e8e6900e20154337864901e6372a0e2c3a50f021dfc0d8863913c6185433081ed1b9d070e1d287810efe06c47028e090c72198430a40fb836203ec702863913c60f9a07dc0550c86000c30e805b01aa19bc46590710bb606c422382970c72278c1eb40d5874a000c25282cb0efe06c407d80d50ed61d947348e7300ca199481040d5874a1e042c7833d0b0a15f40d88e491c9a18e43af86fb1ca1018e2be858b1c063b1c283405b80e2011402d4009800e0e9400184a505961e0419d877f066206c472a8e01052e18e468789e30c2a11846e386611cb2098c1258aa2800f0154004800700c638040758d3b01e21fb4687406380e201140318e0900b60f9c0d8877f0f020e9433086150c7a498c6fe8e0b0c3201c402a883b058a0b4447885331ada383432286ef0a362332031c04500c606c406a89e30c7a01540e18e6f014a35143f680f11a31070e0d880d513c618f42c5857d0a0e000c22f8687094a0b2c375807100aa163c2c2857d0b16029407984e91a6e1fb407885f281e719a41f881c301e61b920e1c5850b1623c43ef40d58006117c34383a5094a0b2c02a87810efe15f42c581b10dd6198430a863d03da374406a8dc30a0e13a4079c76b190103566e880710afa162c21588591a9e143c632406380e2016e2158088800f00241d2800300aa1e043bf81b119ae337c66386190cc20e6c22f86150c7a338c02d8063211e232c46490710126433c92483b1000e334c34985f51dc2198441d807d058a0fc428985290e86339a031ccd70c92191465f8ce700fa14cc6ee405b8ebe1dac673926519a5002634386b71cb6000e000800300c61a1c00480d5014e381c665805b1de103560048003000203543748e1a81af190432b86590cba388c7148dbb0cee1bbc0d587c081ab000c0048e07010237740f580d51b8d00260048003040a03dc3708cde8013000c07b80090bbd03562c2858b0cd220ec03e88f105c2425c1f884230a75002600180d50c86018c30c868700aa2f9406b82051956328467180f320e2232c33780090ebe1d9c67340f38736190c02a88fd1966104c07984e90e22339c0f688f9197d03ce66984230555035e3368ddc81ab000403180550c3237d45f28d03040a03cc66540638002018c3738e1e80c706c470380631caa18e44f18dc703d6029e07b8cd680c706c400489e30c72421c2138482801307b410280f7197d000e00081b11c26381c71880031c6a18e44f181ed1b7d000e0008e131c0e38c406a80011c26381c71880631c7a000c004821b1bf2187465380550eea029c6df883b00fa23c416282e11ae63904377864501ae38e433788c90126)) (q (ReplayFast.packedGroup 6 0xfec7f84009801200ec034c5e3074a0e8c03482d10bca028a034c3a507461794135405780ae0e941d181c4807700241f980230036022401d800900d206aa0e2c1c51d420ff475141c588120fdc75441ab87e6182430083a5074607147518ea907f206aa0e2c3f30c1218041d281c507ea102c33a8eac838b0fcc3048601074a0e8c75083ff0cea3a9a034c03b00120fcc3048601074a0e8c4bb8069116a015c2eb840d0802106433a8fdc80af104402b40698746202c81982cb00120fcc3048601074a0e8c0f880691fb2101c0d5c675216d05f60e28c42807700ec4bb405ba42e26da01dc4a5097e00ec4b2895f0b5601a4909403b897e03d402d84a506aa05943bb8399123a25944af85ab089e175401d88b3116a1a1c34686910d1241dc444880b206624cc62189a510c200dc08086f102fa250c08e88f70fee24ec3e088450d86128a0bec78912fd01960d681af1065016e252800912ee15442eb88b520660d547a4897e8077212446c4009807625dc2f1805b0bba002492d81c9035500260be800900ca25aa0e4c5e51c5506ae2ec904482fb25640d5856302f906ae4bb803b80b607cc01d895f12b20e8c45a880b2066269446c80990d0e03ce25c817e8077002401d88b500d3202c81989a508ca236201dc05b03e5002602d81cf06aa0e9c1d1897704ba00244d2880d1016204443988b5121a175446c85710b561a1c234895f1c2a28a47a48a208013026412e805b039e25dc4ac87830c020e9c30883a3001200ec0348a1521921c8c0798a2080d3016c0e7897704ba026400483a30b56175445a90330556236201dc3a3143228a40bf85ab0d0e175483688d88013026402d81cf12ee05943bb86010036027c050809d007628a44e785ab089e175445988b51112202c4389033233a310c233886103921a2427386f10516002201dc05b039e25dc0f9809d0142027c04c8355116622d4819886111b23d243c4870308ba1a24004d03311b21a1c43086211016310c02d825d039e25dc0b28777055a00244e5921511ee0e5c4f08271140100261d283a31fb237dc6fc860f0c1218041cc86110b562224080803b000a00247d281ab00d2195481b403b820206a401d88190f7e0f5442242ad8c02006c0e4919d137d097e1cb921484bb130c4ac41f384be17520e7c5e5074637e46fb82d081e71c247f1405b92b203cc0f8805b03e6097445a805b0bc6073a12ec56112ed07ce0f980f381e6129481988d90746202c15689a481e722d4079805b0a8625dc12f85d2839f016c2a1897704ba174a079c4a501e6257a02dc4a500b603cc17981cf12bd0bce25283a50746110402d86110f0618040be872301e61b8c3d887bb12fe0bcc4b5433d86da0e32179c3a30e123fb44af898d12a2118c1b682db861237ca02dc05b12ed03ce2cb80f285a317642ee904480b712941d1825f00b622d4405903303e20b2e4d288d9055b0264155c68702fe257a12fc5ab12c909762d585a91449095e4bf854d12e107be0f7896a83e30d5440590331b06269202dc4a503e225ac02d822f92be07ce253896483e3174c0f7c55312fd073e230845f17e1071682f88d882fb0e8c1d4859502fa14240e1c701022634820bec3a3075248da07dc77d0b7e4112079c3a7074645b423e868701ab02645f8406589d213ac690405b874e0e8c1d4859b0a0e385423e87010d0e02643c34057874a0e8c20b84051fb101563058eda806b1914207861d0eca05f2004c1b30c2a020c00d8484800f14247ca850a800707d47e04001800600240038ddf0002080c71840018012000c00080071bbe492c32e8cf0800f00d40038003001238b4000909d0516492c31f82a900aa15f42c582af082638f42858d55079a13b402b8e310c36036433086630cbe384c92680651c81015e0038001213a0abc31f84130afa162c2858ebb0ce2492a01ac0070006002471680012496427402b8ddf055e38f43b587610069015e3b48771006b390432c8e308013000431f82a906760ca401a8001086210cc84e8009055e3772004c0010552001c02b863f082615f42c5850b079a11cc238800880af000402b84310866377202bc001065218fc154833b006b015c179400780024274194833700c6001c2179218800f00d400180071c6100d60318001213a0ca419b84351082301a003c003006a001c71e4035a4ae0002003c0630006377c000924b213a0aa419483370e020af427e8ebb079a001c71c866303e236fa003c66d0d6e3472001c001213a0ca419b803501aa000c89984fd00c60af2001c05b0002492c00380030cce10f2001c0030002016c003924b0b0a162c3729255087a19a429b8b2481af0d5482588d88007001c02d80012496070c001800700b6000431f81b101ad000e07d851301e6000a06bc0d713c610f20e1c663087903ee02d86e5000f035401a80010c7e15f42c590c1000d03ce01a800108423e12001c05b006a000c02a80f301f60a5c0e18e290eca03ac35b833b0662099c698824d183d070e28b8d1b16ea03ac6a340fb9c3e145c03040f3806a123424980eb1a61035602d866d00020aa431f83a30f021dfc75d83cd01aa43ac68e40d79c4639c428b8e4a81ab00041e68ebb00b619b41548d1d00020f3431f803521b6000c15480d50d5a392206ac0010c7e00d429f924b0cbe0f3402d80030c82) (q (ReplayFast.packedGroup 6 0xac3bd90450b8a095c2e988b30cda008c00d816b00561dec82281950326067c35e85c5032225dc305819911761f6c45a880b1166243c00488770c1218443aa865509821664322826706da4074199857105de0bdc1c686c3068a264200dc023003606641f3406981c60e1443b4023804601a407d86bc80d3008c00d8655034e0bcc3d682ac8047006c32a80690046150c2af855d12ee069c4c680a10bae22cc487864712a224ac4bf8f171292353413989328143129423984aa80472634495865505e6069c4bb84fb004601a41d2895112b2028445986e5045d0286817890f204a0f6480e40698142006c0f789770ac601a44ac41ef8caa172c0d385c9085e1ca2050c01b0caa180430882f3034e172422384ef085e04a4392401b92ca006c2618959074e128a00dc01b00570e9c397401b8caa254426080a1074e25dc32a801b034e064c2e2802b094e257a015c97703de00241d2802b0ace3fc424e90068057159c786401b80360e9c4bb84c10b5607bc2e988b3075219540cc861907d618743bc802b223624aa015c3a50746126424e8e0f1fb21394444401b8982257c1d3897703de028432a8009074a00ac00d84a7073204bc0d38f251e46064c24e8ee6873325ac1d389770b56129c2ea819907d647ec35c88b3121e40743258779089e0e941cc83a3123a24ac0b3911b11120334064849d099a132c82c8fd887d70e9c307897681431cfc3a083eb0982194c05087411249194e1d389770b5608ba050c34709820e9c4bb83a9116622d4487880b0ca605dc4a18647013202841af907e8e830e9c217872e8e7f19544a844e589ca25aa30cc619094e0dac88d8a1d0e6f124c7c0472f92ee0ea4394c6550f791c461c28efe8df71f6c1bf91b705ee441a378d11b049a3e02117c22f0ba91b9625d84728d870d1c19e46bd875225da34bc1f719bd08e61bd82388d2b0c2c857469386fa418233cc0b9046919b648786468caf0f3c78b465583421ee41f54239861608e2329d0d312d5194678c81f503f207847d146498f1215347b54647931a2594193893a8c1716b43054645934628744db89d28c8700046ce8d8f09d236aa31fcda903f23962312c7d30f15140e19d85028ae315c44fa8a410e7a28d230dd1ff000917d682d88ac8be707dc0f081f91d2512ce7a381eb1cf500260048977074f178c17940098c36183c35b8009074e066430e43a78342002635b860f0c3617cc8fd83a7114a0de40ce8008874f0e9c30d860f0b5a1adc45285d506f20ddc2fa84b31356275c311c0e3070117ce3dc89510c3617cc307461da3f6483c4d544ab8c3a28542558a088c3b129c2548a068c370e9c1174619935e129c4d644ff89fe0ae2307c3a91319182e2d58a2e8beb0db41b989f089671de435b88b3116a243c83b879f0f320c6c1b689fd1406280422784b3093d17ce35b91fa87630dcc45243a7874e0e8c1d886e10db247621d8c3eb0dc20ec22f8c0c51d0117be67290c488e70e9c1d184728b4703a409b4599932a27044db89fc8ae327d439a87371475140e000823689fb0d44114817689e7000419d8329046d11ce2d1847289df167c64c448386c213ca1d4c7ab0a06120c1d4895e89470fcc25143a987522592234c38708d10ea627e850302d21df42b884ef208a1e9c2cc816909de129c2d584fd0baa22cc81783a9136a46fc48280c513da403c13989d0875316ac25385d5116a40cc1d183a9069214746bd87890e0217bc4d889a90252143a2f7c5ab0baa17a645d85df8fb6176e18491b68b33129c2d58a3f136646fc2ea80c5019e22d44f49033115a403c4e745718a06167c25385ab09fa175445a903312fe261c28e896a8aa3430c1c6453f894e1752281c7ab07d5000e0fc8002801300244c744fd8f66254227dc5ab0b5e26ba004c00913691216000848489e702e482a44ef8efa37ea260c4bf076316841d844afa1a6224c27944a38ada008a24ac3050e160d243c48f55121a0c645c64483874e0e8c2d184bf08e702ec23e447181762f6a234c6d104cd119e35589dc88bb40ec8db445b8b4602ec0c1443386da10ca223c3a3075246b221ec3650305109e1ab842688670d0c7cb915888633d5c0f58e86885f1dec0b485a5208910b6824903c87cf0f9c492442784fa0c2c15e43e78b3a0f9a203c27d06160dec17543ef894e43ea050c95f014224ca1f6c3771f010fae49283e78012261a156c0690ac60ab21edc36d0b210f6609c872b0a790f5e45a903320290f3e85e85ce85e7068c17981a512a10bce3d882f306da0f3c4ce8999061216dc1eb891b0fb60e341a487b7133d0f5e4ce836d074a0ea480e8f7b0e560b2c4cd43cf86da0e941d48009068e1edc5168a3f0b6e0c241c6884b121e40747bd872b059628e21d8c3a7074643ba179c9a300121edc52240fb82d2166407d42d1800236940fc8e54859716f429b42ad941e00244cb42aba0b6147212ec1f903c23ec20f9c5bd0a7100ee1be90de804700ec1f98023003602220e2c2251dbd00ee1d183a5038a0724374803a839f46c448541578336055a0e4d1ed080a106c2088fdc838b00ec37481c9074a0e8c0e2805787ee100c753403b80ae00ea0e4c3a5074647ba0e2cea10357103c75640a3856e002a01dc3a5074600ec7528eab07ea3aba01dc3a5074600ec200840d1fb500ee1d283a31fbe) (ReplayFast.packedGroup 6 0x269216cc5bd05b100260048ee888ff0024615447380124772230c0091ab1117e0048cc8823f002408f44478012395a21fc00909f110be0048ce887d700245e840918012024203fc00900fd0f9e004881a87bb002421f43d9801240821d4c00913b50e9e0049196874b002434c43a380121c6a198c009233d0bbe004915e85db002484242eb80124002171c00922e50b3600490f6857f0024875426b80121852016c0090059093e84b860508ad09261248f0f091e3ffa124c48d09263c220b9c0710f85055e2d68624807f011c1e34035807e00d4000820303f2362a053c1071f0d01ae17c90a6807f00fc01a800100d6330c0fa8cba80d700040fb82011b1500fe01f833b066201ac053865d1a1603ac15f40a7801201ac01a80a702ae0cdc19882ed0a6a196407887810b1e1dfc2be86dd0dc61ba424080eb0fea09ac4aa86150c5e01841ee41578b0a162c1d18157220a17ac29b819d02b5055e895819f2241029e03680f10002163c194857d0ef61df419b858b0dd2178c1d287bd0ada1b8c15d84810fea143c0219177020e44541d3815680d700d4078858f0b0a0cc42be83370b1601ac374914f0bc60e942b686e309021fd4287917705d60e8c127854080d700d42c28331066e162c03583a307520bac843853880d700d4198833705de01ac041c65d1b3d01ae075858b0b0a14ec01a800101ee0034030c1f503c236ca01fc035000236840fa8de4806b00fc01a806100d6029a02ec05d080a405a035c00103ee3682030c03501ee0b8a01ac03f006a05cc023806122c2000403180051b4210541f3406187b21e0401a80610c6e1b644128173008e00fc19d877f0b0a0cc43be916104c60fac217807100da01ac041866b032e0b34124872b17162efc60a8c0f137608942498d06849309341248d26859b00041668da087d7000431f43d9806a05cc1ec806101e20764544406383f2018a1ecc03f006a05cc21783d900e201bc0f083ea885f00d4414817287d7371c6dd83ff1b7d09262c785850afa162c1248d4087b3011c0008da1000207b48b08d8682e700fc0b942cd83da361a0b9c2e3000205cc6d041d9800207641ec8da483b3089c1128d1281cf0b4400085f31b410186000833b065208d44128502806b00fc00080351b420184073817383ee335a073c33b0652000411a8da1059a018e0f08dc680c300fc01a8e011c6205cc01f803500c2018c0008da103ee335c0f08dc722ee356c700833b066215f42c58e450a1213ac5ee822504da343c60886d901ce099a01ac1d905c600040fc81ed1b0e45dc1888d4b1b5e00d41f3c0631b390b8e102800103f232ea168c00103da07e46c342cd8012010419b858b036645dc037912b022240020ecc00103f2363a030c03f000201846c781f91c01018601f82d10afa163c23d806100020cec1948237007e3684718822708be2f640b9c40900c63912030c57d0b1e11ec000833b065208dc030840b0765018600081f9000a117c5ec822919e608140788cba807f002400087810676163c3bf83290afa0b8c0d9865d100a1d9c30a86e3225218c436e86e9046e11ec0b98ca5058a076416683e71cca369473480611afa192c0318e490a3600fa1f3c00107ce00146d58daf08be018c63487611b390f9e1138bd903ee117c2328ccf01ce341a166c0011c1a363c7028e0b044e018c5ef87611bf9076603a857d0b1e11ec1f38df91c0a0b3407381d908c633fa166c2cd210e37d21f3c0090afa163c23d877f0f0206cc30a86170ece0f9c71a8e3d1c821bbc71c8001000a06a41cd86770c961f0446891271a0e07dc0738cce87cf0fd4206840907ce336c4638e1e87cf01d422f81d900c6334a0ecc001065215f42c5885901ce143c0c181d9044e0f661148cf283b3000419b832905821dec5a08be317d62fa46b08bc882e70024171865d06761b74198826703b20b148e1806f0dd2421c3bf87810366185431891290ece018c13583e707b20f740fb8ccb19c6339c3268517198e00fe01f817287bb09ac2c5857d0a0e00042c785850bce00143218efb18d50f660008d9d03ee334a171c2e30dba1ba432d806322520604127833b0662098c1ee83e707b20fac716840d19a50fae2088409199d0f661ec858b0afa141c0008d870c86092c60843e780021a5c6d443dd9b6e07ac66342e380c60b8a1ecc1e103ee32fa171c2e307b2162c2c2853700020cec19483310dba1b8c3748263046e0f746df8dc31baa373c1fe848d0a2e31b21eec3dd000207841368d9d000a36bc28b83fd18250f7600081e11b3a36a46d7851704962f121ecc0011b2e07846dd42e38b0a162c1d183a905c6018c29c43a98efe1df432c8754874f1dfc198877d066e0bb417586590a590e96000877f06521dec19b862f09fe42421d1c77f0efa37121ccc3650b4a22ac2368790863700241bf820f04fa1f94692816f00b2311401691cd22910bce199832505710ab602982a911ee11fa059c009015a4752054c009016602a212bcc5715cd08be0048639103507be004807f026d065600b911e8327064c0ca8edb08be3b5a0cac46308ca3f7a0c9d0051dbe11847f34191864e40b448240fb85ee30c2050c3470b6100ae399901c804716cc3bc84c90b9e22cc48788950f3a1e64291831b07b9006e36d90c30d85002600d8023033e25dc35e860b02d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c01086451299009e0d981b10ca2009c37186dd1e5213941be892f04e62532013c03b005e086c013402f8c8a09b2010c02706b200848f886e3005d00861c780208ca700a42c48f4c8c8f07a40fa8e788c8b09cc01d426d93aa09b401d46438b7a0fc231fc5570b5612a47b587888c6f243c81785bb0c6e061a31ecf35244d18de7da878e8abb13542ae853a8c5f0e1414846259076482a242c06f008a18f424241db836200b410a82cd18ea076a30ec0fd00be1efa30cc05f01161f1a30bc28321c518561b291fc8c270abc12a4611802e004c0ae4033a18200ca307c16d05d60162305c36d0b5a4642304d09d02fd000e0018004845f0dfc107826103a21dec1b1822f05d605b489d422f86c61dec1bf820f00b242d41174605860a090a1a0c6b3068215a2301c6a9097e48f2014c59b005108b6000822c805716b40154057880a015a300c0011a451246000849085b3157416c44fb8b8a13ea07ac38701e9029e1bd86948093012405345f38c5648e20c5c5bb03150cee196833a8be3000467645e18c66448a2e6c6a11785163e3ad87568aa30cac8fc42d386860b4a00cc01920810a8600082a0887b492c767442f85ee3a7219dc33b085d0e5614286fe872315a435980c119820d06763800a852713642844247841e2d3a121c5510ba506de1b186b31ecd06d605e8cee807724bc0da81b700760d648f886870062090c1c8829084870d640da81b1046a02e41ac91f10d0e06d40d8823501320e5201dc03b125e06d40d8824723e2002c814834106c60d844a6893f0132248421e83691be6260c0b28099036606c43bb89a5101220444868861051e0a4c3fc8243048a03a4775443d924227ac4d28811121a1e244f34247807624bc123894c872b24845f8898285231dec8d24247926e1aac0d881b50bce260c1b48921068e059434381b303621ddc46c80d71206242c17b87d90b1e310c49f828d05221fe4121824710d500ee1ca892f036606d40d8894d06b2173401d4395925e06d40d885e712420d1c1ca843d124d17360748234887b06c40da85e7087a17340d885e1134246dc233884d233a290a2f3c3610cf117860d981b105fa07a40fa830313f2361c6c287e513dd17360d981b10b9a163419082f723e21b8c328458d8b1a46da2e6c1b3036a098c13086b70be117263e289a684a31cd412844b3896607840fb8e88887b06cc0da843c88cf0d8c23342d186860b422ccc37f05e910f61c3843c88631c04218458f86b606dc0d882bb03860ae22c6c84b205e243c230458b85f216161a48bc1209d15fe42685b088bb0d24182845d0f1115f683692248a0715340ff447b9c320e32230c9a71eb64312228c5ab0ba511162a985d2887b1b441314431822640d21cac1b3036a0e14222432986da41448ac42d1901e4562097c6dd17c102462d2843c80c7243c3fc82470f3d009e1c8802680c31b1406787a0805312e460b40278042009c3bd812f004e180c30980210ef61c940d981b11b5607846e8402780c600842c783290afa1dec0d98029036e06c4013839705760ae46eb86e30dd21414094809108f601840ec8cf3138a36942328d8e80c70084017c1b303620b440318da0804310c41ca81b5004206dc017833e886306d40db8395067e06c40d991b2866b0cd4218444581c60982214d17d1e9d0f9e7b282251da90cd60fb81e11d290a9e8ce90a884672134361412f92f624fc385898281eb1b443d440918092030c097847b0a0a0aa415d407f8a060df41ab820f1a4a03d4119833500b2311415c809100fe1b743d284508467140c1be8d25041e0d5c82b8ca3054e08cc81481c100960ea40484233854e0df4281820f1a4a08cc36c80911b4e1b8c102431b84ce0f9c13042a78a061f941be903f041e0d5c11a81bf054e118406e88ec854f23dc36c910300ea1a4a07ac20f0a060d5c1be80f519ea016419f40f5817a0df4107858520520d5c28182a7067e01fc3d282b70afe16348f8831b03820124692809102f603a40d280f504c204bc33184290a0e11142af867508a1111641d856b0dba1112214c83b085217dc36e84488b0b0df4281820f009234942c5457180ae3a82102c571040a080c1008e84840b15c47b182051cf515c60fa8c9a8a070d5c19b800105720aec1be80350f021dfc0d281a1033a15c42c2812b0a0a048c26185030b32172479486eb0ce209aa2e4c0010f021dfc15f86dd0ca116663c0833b0b1e15f43bd86b50db2024423e450380020cec28182350b171b64048458586fa0d5c0d281a1033a15c419b800105761dfc3bd87228ae30cdc00082b902260aec01a833b0b1e15f43bd877d0c76479439086350a06130c23d86eb0ae21adc0ec8a990b0a2cdc5a18b4716820de42c545858b0a460c1bc880918862fcc5fd8beb0b17129c452458596fe2e046e08b788ae3475c622921c8a6b20b40c3452d8b2a0eec84085630b12142214ec217053913fe317907489f713740a5853a89f31d343a3826a890f1de4243848d10de244c3cc422f841e21dc1309055045e08d2216c347085a1b0a257c80b2066310c821904e8463046c25741d785be075a116c22d04620cfa256c3ff095a439484944ef855245340bf44e5841e178483044cb80ee4262260c67d0cc209aa081c103058e1f2440181468957244c48c880b102e0624251cc430b9a) (ReplayFast.packedGroup 6 0x21d434387010132310c2eb8113094a360c5098fcd21660f041e1845308aa1ebe1ec87a68f0f1eac18b4785862e0a543a881530f4a287a151c77705a21e440b283a1073e3d2c2a182a28cff19fc3c8470d901222cc48189a51b061752151c2d106aa1ddc3c8816507420e7c44482a3101222cc4818113134a1754430878b0132129438086871afd19fe2d48786852b0a54494450d852a067449442958f220a5428685750f09143628687ae8aeb1ddc4c2450d8a1a1ddc33f450d85a205941cf83a10f2216bc443890b0aea143438088610cff0a544c245758f2216bc14a811305462612286c2d1052a1c342a1850d05a205941cf83a10f2216bc443890b052a15d434388d90cfe286c1dd88df141a13542a58a368cff0b440b2839f07421e442d7888712161a1c46c867f116a0a543e3457585a21e442d7839f074205942ba881102ee02642a192070cfe22d42ea84a5110e242c14a90b30f7e236450d87c78a7e28aa3dfc2d10f2216bc1cf83a102ca15d440881770cfe22d42ea846312b90c5e18b898a8f5f1ed43c84295830a0c5c1688171052a069c3d7898a8f2b1efc3c8470d86aa261218bc2d10f220e841cf877902ca16b47a585430f8e20448c988b50f6a25f4912855712de255c26a870d062e40f40898f4d12c614fc4ae470d85a21e441d0839f0ef205942d68f4b12fa464c45a922512de1ed42ea8543102a244c3cf87950e1a258a3e3c2d10f2205941d0839f0ef216b42ba407f861601fa151c2d102ca0e841cf82a28f4b2f8426a85c709361e9429d47c58ea203d23e1c761209d1f061b591c08edb16cc799476586c202e40c142d185a21e42392c5c505de065a168c9230eda0b443da457b8af611f2168c725130a25f43b687250f821e843b2854312821f0c494819b129e0db41688795925216b43ce8f170e56251c3ca91aa8f871db42ab89570b5a1de41d0839f02ce0bac4ae8889116614fc4b147c192fa1efe2a6896e8f6b25a42a9897c8e4b1c943b6472987c609aa392c7290b5e1ed4392897c8f6b06844a7476d92461db43c8877903321e1449447998b3e13543cc47ad897e198a3d0c4d50b3e1e8438f8fef02522f6c412850e8f4f170c26a838905de2f840cb91ab0f4b15042af8ee28edb248c3b687658eca26123d0c5a509aa1c7c09487998abe142a1f7c5ab07dd1e5e1b382428edb1e443b687288f2b054c4944791852a25d23c3c5ab14451e161d0839f02ce16bc7a5476d8b5e1db23bac3490b611dc606f80db00591db60b3839f07421ddc7a547658f56262a394c199125115f62be87888ad31acc2b485051145109e08984268e374314386c493134d0a563dd8295129d176e229805285470a8c62144318142251a1ced0331016310c2188860852b176c4ab819f1252258c394839d0f6225f42a187650eda262c2de84d503221fac14a439d8ee21c6c2dc836b12fa0e740c88295205e243c0c3878f02721cac4b789690abb16f42ae4295868e20244258903236e24e414a870c8ee325f41cd870c8edb15544b4429591b2310c4d288610d0e08a414a8099126223dc4a0451b8a361e3a3b3c3e9213217ec00983c8873b153c1ce476592de153c4be475f8cca0b0a386c7b71309176e0cf85da8cfb054c3a891aa84631c34118439d87420e742d9873311363dea06ac3bb0cfa1c044f2857b0d0e0354864475b85fe47023abc09921cd1d061b68349085a10c423d473f8e021e2c34389e48bb7176c494472fa046014a2edc7b70bb51ca60d189228d6b0d248db45db8d6a1ec44c285db0e5e262c394897c8e5f06944a747298eee059c1d0839f111221bc48189131af61d843c7472586921ddc0b383a1073e22244258903236e1b963b78d7a8d6b16e44b145db8dca25bc4c2897d0f76253c1cd85db12d10e6e1cd83a10e12437428e45db8b7a1ad426a871b130a253c1a4897d0fd6212c2ed46e592fa1b944c2471b8f62262a372c1670b6a1ddc1d0839d073e21bc443884d112e242c291873313161ed44a786bd86920dac91446b582ce150c2b0856312de25f44b485b50d6a1af44c246b58b6a0e841ce86b50a46226448a87ad244e262a35ac7330d691af61cd83a1073e1ddc384889111151ad63d6898a8d33205448246978b8a3dda214c35721e105ce332817284bb0974214422b97b604a41ae8ef504560ae234acfef0e3e32f2349c27d1da60b0211bc20f06460a0c11b9055009600b22e4d02f121e172233fc39f074221ba33ec59b1a422184089890b1a7a444233cc2ff05f62ad2336cac305f22ba22b9c573186a32443878c9e8cc702ec1b285a50d5238843018d39090227642c4912d083a150232ac36d069248ac1c687690ede3cd490146458d8a229231ac6ad20d5184e1cb807e8c1f146c28b8f3689f3038c13244e58e7a0f6a260cf371e7a145c79d44738dfe36642bc858909020f32117c6350cfe014a010c021045d111e010860e87d7008426043d9804213e2054c021015102ce01080b28013008400443a9804211ca08fc021023d0e9e0108446874b00841f543a380420f621c7c02107510cc601089bc85df00841d342ed80420e92175c02107450b8e010833084db0084177426b80420bb2116c02105d506ce01082e28363008445c4053804209aa016c021005900ee11681c6805f014c309402795922a141378a9c8043)) (q (ReplayFast.packedGroup 6 0x29ec53e851314e616ac29f87d1107a22d45238a75206602e43c48bdb14d124ee2d58a72919b0d6c18988048f5f2a7c0808ae114da1bb61ba88cc8c8b09bc54b44e795be2bac4068a86839f2ab454e87350b0d04060808aa304e21912080c6450dda06640e7851304e2292c49a8aa515622abc0b285ab089e1de48fd92050a7e1ae435f88b3116a222440590330dea409c8d48d7b02021a3427387ae92570d6c40241cf839e24ac5408a4b00b62aba495c513125209bc54b8a490fa22a520e7c92b14ae2c54589869d039e2c343d28acf05fe16143858213157524e617b88049257144c138878594962ab43e88aae8ddb06643d586450f0a2a8c57f86ed16151e163d5864512561e1455285ab0a7e24de45a880b12672a044db8a4a8f0b24a43c2893184de2a62495c645125624be1388aa492570d8c3d586450b5614fc45988b51176202c3ed86ab04e2292c5588165068e409c8f9877906da48141c680990e560bdc11d820b0ff20a341648a9b1b122a72494c26f15191ebe42187ec8d3b0e2405a80ab01d21c92109c35b0d3a249c11d81bf0382084410987ae8c8b06645708adf0a2629443228aeb15d21f463bb8165089e16ac0e7853f116622d4444880b20662694621878910c2027c080811d0e061f44269464595c22a7c3d58aed06ee1912493c69d001520f628e906d10790f3e1e783268caf16b432b492595921cd457449238e6a481244bc11f0121072e0e5804f009602420aec20f02b90a2614488ec8f4b054c3a887a4900b40cc402488d911a225a490c8012021247e7d78004900b3de4402491d8b563dc2142cacf16263c5c58b415d83a205740f7833e82bb0a140e9815c922b15dc8a149019bce17b422448fd89b611d21dcc3cd077123e65318b35158e413459946178c2e2d4a478c2112135142602380430a1123a603680711eed23965c98b850f122e42470cb970f122eea30bcb550f122d321cac4db0729077e0ef8538829b053430b43958e960e5244bc897040223822f5c5eb0a6d05d640a902f101640cc45981748fff05b43ff48e183d23a3a46fc23b0c7208d246bc5ad14fd23565fe8c2302362d4a469c34f069a2d82468c41b081e3a8a314c3550c51233606788128c53244c31489189197110402384489193084c36448c78612090a42dc72110b522e626a853700f644e22b7c56f088922de2d083a89123154c12145658b5a15948c041cf9e8a154c0e741c39cbe070c7ac47c58b861f1205fc3c3017e05fa294c529112118be107862e904322d445d87db104122a61a4834716dd229e1b6917b20390b360b68e3e81630b34058802c9137421c7d6489986d642e244bce9903d63e82449c0c5102716bc409489197c23b8c24d488b955a154c55346838d064682336c88b0cda2b22446c6e91bcd222e336888682ab05540a6802c910f2b5c1828ab290ff0d242d587868d4f0e242e18d770ea20e040a980a5814a21ca180c30115911a7634e86a707b21b645f0487d86da22cc69588ba8f3315e475e4679a31a442c3cc466d8cf219b211ec333047921ce13e82f48d431ac43508052859b0b34016486b800236c2434c5cb0f7921961b6837717fd218e56d82f9158d141e1b491c084ab427412a8506849f093c2c9485b878248c2166c2cd179d1bfe26d86fe80d70d0c03548579666154c59048499626154c58646bd8d7a243c3c7902f204a35ec8d486b50dde18847eb800e908b1aac30a48419746154c5d3483d8b56129c846470f8e161c3c58e4133803e004c09948319e2e2b4a416c1e7164516660e985988ffb12dc1dd8563088517e65928305157d051e3fe85f8821b04341304011828e4474008482b907a0282410c349212a46da40fcd2f23511876310861c90370d340bb4819877e05fa30ec61d230d1f2e3e587ec901b175483688ac900b202c8154803896e158c4f247df8b6e3cca389c71311d61f7a3f7c77f2169187646a87ee852b0a5430e4619852a1862255c2950955128e14a84a28ffb0a548a94011852a00423e7c2950f9d003e14a800e8fdf0a5444647ed852a22a23f2c29522c917e614a85f88fbf0a5445347cb852a1f2a3e9c191189913c61d584f08f931ab40608d048f8f1ab468247bf818233ba3dac5ab161d109e2138c428f2b0eec2b592068f2303548da473f8e7e413a2bac27d0eb908de185857482bb0e8c11b410d821a05723c3cf4920da11120aec07902b91e1625386ed8d8a47ea372d0c30ca919fe42588b312060e3437285d28cfb22b4836853e859f0de43bc8167205e243c16787f88aeb0d5c13e850d8eba0c5a27ec3491e36203c2d844f3841e0dfc3f28d93194613cc0e983a28863202448183a189fa23621cfc3791be61bb48f9439b852a1c2c02f904d1a42242c07e81190fb2051c4d290c710050c5e40a89130f1e4064168c72b027208e2151c59b01660f0c8884295873625f43ca839b0a860c5c14a839f0cfa1e444be850d05a2258c2d582a30baa22ec3ed8431129d0a8e3c889630b56129c1cf839b0f2225f42ab895d12ae0bac1518984873f1e443da839b87360c5c168879102ca0e841cf8a270b563d2c3bb87ab14790e6e3c382d10f2205941d0839f073615d47a5439b8f0e0c5c14a850d05a21e442d5867f145627fc1aa839b143e1e144f985b105fe0d9c4268851138e16146f9880b2066) (ReplayFast.packedGroup 6 0x2922496c92d06fa16bc1aa870d1bc640bc5429019134e30c41cd830b150525761be85af041e06848c188b30a7e295c87a8b1491bf0dfc87841d583aa09921d1c37f02d20d8410780b920aa237c3f783a3071e354a4acc21704c5048609085e781ba0384016415d86fe0d8410789591b26179c06e800102b9225e48188ac8d270bb41d4433f8ef605a41b2837f04fa0cfc10a8e630b4a074c0e883a904da225c08f86a30d2515465ed88230152075418985511de925661bf816906c2083c05c84830fde237c18d49438746120a3ccc37f04ca46140e8826a8daf1b5c15985e6884702e4497414d921e1e3c39590c50d6e40bc80c8139134e0314230837f0ffe30c40e89183230a0c54192811f029a02a40c185790aee1e642a0856d0856108c07c47ff86fe167c817890f23061184192821503a209ac4a1818281571dec1bf820f06c624bc01080b50156038401687ff0299255e29f8b168e1b0d54386494da3064292166c2cd005917d65468b150bea0a12493c5570b9d23e6253922e91c30d4c3c341f1834229520e7c35703420c2c13e875d167504060e78aa303e204040e787b3161507c6080819d039e07c23c2c6c5095222920f8c94114e1073e0f881cf05cb129c55241f1820225340e784a7162a07c425382e48bdb129c58941f18342067425385ed14e6129c52b83770b5a1e4c253851303e2244c40a879d1e2e40644d3828512c21cac09c839b0472258a2f6c4a716d207c440a89268aeb2a542a98a8e863f295c02d8b1484ef16ac43c853e849b22b454641cf839e25340808277049a255a13bc101129a073c12688f9033a1ecc53f424d849a144c0d08785154909362d785d5116640bc4828277049a0b963d98b16849b130c2d785d5116640bc1ba81870272204c0628543121e1e3c862872b049a17b429e42778f6609dc47081a10b5e1754459902f120a22d40c2857520660c7a13bc5af0baa22cc8178375030e04e44098905121e0b943c790c506f61cac12981a1072e08e413b4957833a299a47cc377114a1b140ce8a7291cb421c8f345d794fa22b453242e58f2623820e7c1010f660b940e7895f241a16b41bb85d5114a22cc3628616839f0b9408087b3039e175c472819d172923960ce8b870cae2e422ebc101034204044a682e511ca073c47c819d06ae175c45a880b0f662cfc5de8957072e201247cc5d7116a40cc3d988f891cb073c2eb88b3121e0c9c0ce8b9b0cae2ec20e7c7b311ca2ac44728379039d23963d988e18bae22cc81789050c2f243c14242e582021ecc0ce82e50a86257c90685ad06ee161c2ea872b1166185c31bca7b0aae29ba30bd02f06ee406409c853d210e0e5c31b42e582020684172431f991a30bc3c48c8e85cb0b942eb88b5101622cc4878101033a1ecc4a6831f11c20d5c18588e506160d5c30b48e18bae22d4819819d0f6629f4470819d0bae22cc49bc90f064e29ca18fc2e50bae22d481988b3020206743d9894d0aea23e40ce85d7116622d42ba8375102640bc482890f06f64314129839704ef1de40b388751166357413b831f162a0d541a78b568aeb40bc482837b0f660d5c185857491cb255c59f88051779185e405819d064e25745d98805167915d613e8d5d12b21d7464742e5820206743d981a102020e5c2eb88b5206625340808ab10aea16bc2eb88b52066202c459890f02020dec4a685cb06f21e3c6ae86370e5609f417285ed0c2e14f48c789370ada16042bb8aaf245a467462187010bee466a2bacb3911ca2e4c1ab8574849b09341258f0092c72aec4828a68926f24dc2eb495f9542155c556495d96ee26dc59e453796ba26dc5e641df83be14da4accb6b120a2cfa4abcb83136e2cfa4aac26d19b925461bb8a66929f2c5c558890514fd25363dc8100929316ac29f4807900e2be42a98af2924f2c4c53d891d920a2ab2435c69d124d1a561af8694807718e401d4205872e0812295c4a7123914a6295852885670acc435423d86b608f24a3c5450c1908ae199822a88530dec21442e585ca422a469c34311a524be1b1907e854f0d1c153425186de0942243c5b7090d11ee1a3847a8a6b0dac29a40238a8a008a437c3631bfd21561b4836d06d62e52051c34506860d1c54c8ac70146298a422c80f1e2d1ae61a482428203040435c87d184e22a8a3d7c3470485040608086b9094e24ba379c8ad150d1ae608084cd95be129c57043ad94c626dc54c41018202144c37987d10f5e0eb45578ab114ce0db42d691fb240a46fc2ea88b3116a22ec81790330fb6061c02f86bc875b251c3bc88550f5e1ae41b585af02ce1f445518935155a15942ea91bf23f6481454d88b3116a192c39687a1205e21c44478aa7030e154c02f8aa5089e0eb4266886e814702e442286ab0145251e3e886f31561215608091628d731f440808a6689eb269446c809f013a1a2434687ca875b032435c83ad1f32215434380990c2a0244380811309e90ebe05c8bda875b0ebc1d687ca8147028c0484943829a02a24a0c19115fd1f4613887ae8de71ebc3e887ab0de616bc2ea88bb0fb62abc55683090d691bce3d587af0fa246fc0678513162a0dac2d785d5116640bc0c388bb0fb622d481991bf0196059c3bb8349209e1ad412288470de60a3c081493f962a1dd458947d1820229c40808a670f5e04043d5826f14ca))) (q (q (ReplayFast.packedGroup 6 0x250e57380b90f562cbc0cc8a5d068e2aac58886c5125b16dc3cd8f32853f066452e40b995ce2aac1b48b2b14f224fc549829f165a117405c8ac08ecb2cac573834915aa34242d891c1109a2c6c46683af14b902e60d38b2b15ce02e45ed8b1b0f36470214fcb2b125a1aac57381a70b4a1d9405c86150226002c38081b9056e2b041a183052302411c14f493f95ce09bc555492d8f562cba492c19f148d248e17c8a4e90e30c1454a40fda032269c3c780fd01961cd4008485f833e29ea422ca9f1057064457047ff8e6a20aa3e5cfe12006104475847c389961e622b8d209039215c23d0ca5115c6046c55a47998cc2421c132477586122cca39bca9f06122ab2183c8b1222e0c1c57442c9959e0b2457046fb80260392376c05b0dcb068452e426b84d62af235ec1a314a11a5607e84a28d230bdc35a46838e160c1423d4655833e299a2fac19f14f917a60cf8a6c8bbf04e42ae4551964e0f5659a8db915b108ae5ed80e904ca074411580a905be208a1e9c3d307aa1f2a27ac27d014a0d6c0e044cf8b3a1c7c83244ab8b8e03d436880e309f20ba424d414d829a127a22fc6d100d10e961ea83d309e90e0e13e81290d2a2f6a0dfc0a5037d08b63be83871a4a083c1ad84691f1a0374223822d0fce117a11bc4a70dd90706819880b197106fe3be835b142208441c1827d02d634cc0df82c10e321c8423f83a50d9a2f820dfc12b02460e9c3b8849a814b1df41ad8a1104220e0c13e816b1a6607040df83a5074e2f84052849a83e3033c626414d87aa0f4c26784f4827f021407c41018e662f5a055c101029a0e1c2e180a301562b7c4ad87c50f561b442ef8b07159a2c2453884ab05fe0d242d7845d0a6a470412186b50cfe2ae409c813b027e2c042a18557109a40bc7bb8aef101606241f180c5094617a4132855114a905360518b0b020217d405180ab15be2c1c0f8842315160d1432a80a3020206645388b070bea02ac56f836d0b96053411b884b247e42e458087a1157107c60518b0701562b7c52a834703e219562668acc83e3040431181f08beb028c0558adf16121434583453f84e62b7a286c34906da16b491586550cfe213448790330f86480a0c1c215064a167c0c1879901c209aa266c8450b6112ae1b3836b173111ae0a6884a846f22cc37d88ba83e3458c055c0a30156067453840ab81462c1c05181f101462bfc05187b3161602ac0e78553046e1ee4584423786f216b4051895b0a2608dc5668f531f3e1cd44dd906f019a04ec255423792b60b141cd823715710ec613e830b0a190e6e8268903205e40641cd89a6839f0de439b91ca815706743dc87b301462c2c58380a314e20de42d78b09020217542c388b50e6a40cc5668789157222d4459830b1862073c5d640a38156129c0518101070a038c70e8151033206741c084cd159e295c1b385e9151a1fa4164c2ff162502ae0518101070a038c70e8151033206741c085df015617a41648345076216ac29f88b51176202c3ed89b708d50ec658b8acf12462c4a164ca49150a2a645468165068e0d9c1d887790b5a481429f86b7116a22ec13387db04160cf416488328bd3083c47640ab95da2b245288ae101560ec429f86b7116a21dc40589b7150d177e2e284e781ea1b4407184c784ca217c24d431f898e22220aec6d90751049e341895908ad02ae2d585ad18a5028e05580a3020229ec18f8a6d0f8a29ac17f83670f5629f40ae89c70d222992055c0a302020c7c09384e714fe16b453685d51166243c53d8f1714d602ac2b2c27314c9139e53f8a7d024e29b453d85ad0dca175218fc7b30f720404051812714fe16b453e85d5101a22d453281a106b241745234127894e29ca090c12702421e62051c0a302021eac3e287b30b5e057418f84a7162a2a34456890d0fb6139c49f8ace89cf1ecc266446b820629442d88a4e863f175427388bb0fb60c7c4068345166216c456c431f952e2a543ba8a8482bb04042e180f50e9a1d1c3d985cb1286069a081ca95136e297a051c7ff0b5e05740818aed12ae2ccc05185e88207057408087ff0b5e172c08184a712ba0c7c487814d05090c7e42588b30ba62c4c266884923021e8455d4103863e0de43bc85af02ce144c2e585d50b0e204c45988b5117640bc48788710fb6406402f81a7029a24941a291b710fa221c56b828b0e5a040c3fc82850442087c235431f863e15942538a8c8acb2a5454383790b9622942c388130aca1adc39a80c515062a14132833f034d0c7e0558423125e02642d78379063e129c52b8ae1073e2b3a18fc5d50b0e22d4492880b23e6297c39a8a4e82bb1ffc2d7815d15da255c5998b3511760d242ef415d82021ffc2d7815d04360c7c2fa85af0a26172c2ea892d029a22ca0aec7ff0d7a129c54684a70ffe04042d7895d02ba2c545898ae109fa2b3a4aec7ff22c51af61bc85af0202144c2ea88a50b0e204c45988b5117640bc81987db2032017c4968d4d09ce1af454b492d86f2204c2d785d5116640bc80c805f11761f6c45a90330b0e229449286bd16621cd456c47ff82021ee42d787ff12ae2cd445a9033115a2a641ac81a120ba298a3ffc5af125a068418f45f5894e2c542d7831f115a1a441a9890302ae17d43ff8848863f2574253831e92bb175440688b519f22982496c95d0a262a5c54a892d0342) (ReplayFast.packedGroup 6 0x35227dc4bb01be1dc40598818883b13d4466421386b63da410886ad0dca12fc45180bd183623240da85c70712084c1ec87251d7625643b8841d09f51ed62d487b48aeb09bc2ba47a78b8e1df40b58e4f08aa114c26a885b07b21e9c45c84fb02560a8a4acc72505de150426e877092af09bc524471f8e3e38824a8c54d0c1a22cc487802b15612536562850d158d250e3998590927f40cc39f48f991f226da49cc345152d1d3e25f80bd0d5a18240da42d585aa35723a4c74f0e9224b617185da84471ddc21880d7044637ca492c4bf216108861108832863b1a1c18e45db82fe42cc1e085da910f231444348d186463652462c8c511a21f2a462c409082a105c75348b780e642b40b1488f9d622e242018ea8910f3ecc757485f80a20f22422c07b02b11bee00a86fa9057021c042802c900b041c87643918722069a148c16b0522201410882ee900b04443b881968dcb02d45f346ab8cbe014a331c0130259094e1d38196814b094c1b186ab017202f43dc90550149152609c872b0cc6069a10cca11070203a4071821889e316cc2a484c91ef61b94489844d111e13c48ed47e981ba4612129c7b904a51e3605981168d5f1fc40bf411782fe12041e184550059004608b80108b4b1abc45b42f5a0d20bd20e5c3650b4a41ec0e54741822610b239ec78d1c651af618291bc835f06b40d787f88cab0de44a8463d8e160d3c31e45e9948e050c52745b78e7a2b5a0bcc11302f114fe1aa8353149113ce2d985b7161d13161a7835514990aae1b682ab1ef5119639a8ad281fb231458940b981fa1eec05c4463952a1ccc5484447955a1ccc55443cd94be1ccc52d40ff96621ccc59340fd817214fc07e80ff0f6e2bac3d88aed033e068c5368a5115d20f345648f9f1ea6244c4668ab4879b083c1bf894d1b262ad40e8835b088e13ca07fc7b101fe2c2c3db8b09033e29c42dd8b0709fa1fa45664303860629321cfc5bb02ce1de418f87ea85fb0bf444342a78b2a142a07fc7b10f6e13140cf81a30bd21af41538a7b01fe291a153c7b70f62067c0d185e90d7a0d2426285bb0fd20c4c32a80ff15ae36e469782fd073e0a9c59291a908ca118c3a083cd1f6d1fa61bf8d4d1b26212c0e886b5088e22c43e8c35b09e51af65998a7f14c60dac3418ac706b6417442687750d6917a659a8b3114fa29842f4836d068e353442583090719195652f84fd149d17a659a8b3114c21ffc56c40fd81fa1f4456f40fd817203f42f445f590562bb22f4c5e90f6212be4228aec858b0d54257427b85fa2b5a07ec0b90a7e068c26287b704f603f42fa885f0346249407fc30906da1b0c06b8df3109a1a1c04c8463233a03fc18a909d1a9103f616280fd155a064458940fd86da117428080fd0e6e2a6c6f9809901fd03f618485c9134a026422e836d01fa03fc49e450194960b6e0c88a56858b2abc598898114c20c2407e427b84f6217c3db827b0bea068c492865506d20b6c1b48683100a140407fc35b0d0605941a487772382035c23d8df3071a1a1c381809f109a08ec40588cd0416409c16280fe84f709ec3d88b3284f71edc0d186bd06d61fa413d82db81320b6a13dc45d04e21cdc54d86b504f62334426427b86b60b1413d85018f621dd213dc45d06921ddc1b581672382035c23d8df30d6a1a1c381809f109a08ec405820b204e03fe41980ff04f6140408e48058f622b1a3f4c27114951af61388aae8b93172440440fd86da37cc04f809d0d8610b4425902f121e36d407e453f81721af429f8a8a8d7b1fa454387b715d6016c35e47e9833e1ec41398a9914ca068c52487b7152e1fa454a47c38f860fa23f4c36d0612470435a8a8f109621341ce890f1ef62a423b2c309238103ee4db880906da03ec3f446eda30229ea372c77909923cbc7bd446b95d62a5c1378aae86b309bc54a4251a05e241457040b981721bb412887b9165a06840ce8a5d14f21ecc87a8b2e84a302e40ce8aab08d62cb405c86ed04a22cac53c8ac106b22b544b987b3165e3e7c39a8913123226ec4059033102e032c80c813b034229747a284a286b30d6418581a10f6629745978805062d09465558a79069e2cac3728ad504f20bec3d98b2f04a24292372cb2b0e160d3c4b982c50f662cbc31e839b0dc91bb605c8b0508d62a4c3768b2c88d71ee405c429f90960c0c8db425395ce09cc54941bf84a60b3a05ccb0515ce029405c829f165a0d240df806908be1adc597892d162106fe5738b2d14f20dac0df83a3034d0a7e05c80a516562b9c211892f14ba02648f98809101640bc426829f14f21eac0718b2f00423424361429f884629741a3829f0b622b5214fc0210f5603144d38b2e81732b9c54980b9165a016c4568a5d121a1f6c0cc8a790f361ad205ccae71526029405c87ab01c62cbc1b6846b1a121fa414f446b965606641c08a5d164626dc6b78f7a81732b9c5498345165629e41b580b915aa34243d58b2f0b763d8205cca79014a069c5738a93068a1eac59780b915820cfc3cd858c81732b9c5958433230211ac59140a596562b9c5558369017224fc5498943165a0d240df8199014a2974597868315820d6c58886c5064e16dc7998939122506fe5958ae715aa34243b285850e162b02052cb2b15ce0d240cc8a5d0d062b0427a835b04fa06fc052884d16360e346e082f71b91)) (q (ReplayFast.packedGroup 6 0x24fc278460d8f561f4c62f41f186ea11c462b81f1239515d658a8191166908f630682b705a202742e5868f0f7a027416882b70c1a1a3c11e857509aa166c238861d0d2a241449446958a8620541378a49058a2a5a347c5cb06820e442bac5750c3b446c06789288c1b0adc168860d10d20dd41a0861d07b62b842a986558322318230ecc4b03223162306c2b705a202743d5860d08e2166c26a861d0a862b84482881515d60b14528461d86ea0f6a306c7ab0c1a08f611e91628c1b0dd42d7860d019e46ec8e5460d989e314462588e117a5174619683211ed10ade04e82b705a111fe04e9162856f0adc1388ba4856f0adc2e5855e88e712e472f83bb0e3244d422842b7a2c629b42e885cb056e08f43de42b7a38a0adc1378b7e856f183453a423d8b861df41ae845b017612fc0b488c90d5a3da40da88a3183608f41ec832d056e11cc23f86cd0f511836306893b0ba5183645a90330a3a09bc5c045d18ba2172c1c8826f14c917463548fef0f562ea442083ed0f562ea43628ba08abf11c40d3454992ca2db21edd1cb019e2b82007c36b069216bc2e9911b03fe055c1ed8f81116a21f402f868f2066003c3828d7a890f017c34a903c813716bc817890f1fae40940c490c51be610b409d8493090d00461a8921b013640f401b801085a30b4454d4487806e186220ec27315010b4604e841d14ce2ab42d781a11496121c5588655074a2aa405587b9097e2abc1aa8787154e15248ab81ff0b220b4454e44878f66107604e8a9f090e02ac5548a67155a16a420e836b074a2ac43d585d1155d121e54f84bf090e299c557855f0b5e0dac2388a4b0a92174639b86b88a93150c06a895e890f172c25f8a9f06be1aa43d58fef10aa222c5338aad154e2ac40b384870b2207fc2a48aa88abf299c5568aaf154e16bc1a487868a53166c1dd84d51cbe44d442d871908a30b8c397441d8a261144556409d833a02720b8c35302f102760b8809d153d05c60ce8171013a2ad2117c3d11fe1084e45a894682e305c404e819d0332294457085ab045e084c57284fb0a522b7c25385d1116a1eac20e8aea8a530674570822f042616ac0cc8a510f5614a41aa8aea8427084c055422f8b5606740cc8a51150e08bc57284fb0abe23e456f455f950e0d442d5852995ca2ba42e587ab097e2bac3c3922515c6149617788b4845f06740cc8a51150e0d442d58ae90d4e034c05587ab045e2bac3c38ae28a1f19cc60c42ef8b36202c8198c43134a218446c811301321c0434384810b12143a117c59b097e171c1c4877d02d6393c3d3845508a6157c29482ef002e004c05b812b07861e3487e86a50e3208bc1ec8dd30d9a19aa177c2ef0936208c3b8452381ee3e72287c59b0f2a143a28acaeb15c62a1c7138ae889f7153457444f1988e15342a58c48890f1aa4710870109e1008e0b284c90a8a008c2438522874b15344a14171813a05c40ce83a4849b093457f43a5833229420bcc5ad0f0d05c604e8171074a05e227ac44f09e90e962d5819d15d22bb4193891910ea0e941a091bb0ba513d68c98515093d05e604e81710b5606745748aeb15da0d5419389131232202c81988751e8a1e2c8278ae30d0e1c042508add02f20e960558adf074a2b920bcc59b00520eec682858902f2143a250c5ab0952249a1d2c4a70a9a173a14acad71e8a2b42141ca8f1e922a520b8c09d033a2b820a7c7b915d905262d685d3116a40cc7c0877902ca0d540ab904f00ca187208ec5451641027e2a18790813b02740b88a9a813b05c427d871f09ea0da40b88165068e1b942d5893d029202ac55c8abf094e113c4a4854d116622d43d787ab112a202c8198ac502ee409c6bd8777107a027c04e87630e062224268811d074a1fdc25082950a4905263d584bf068e0da41c58ac50f0e2af42cd88cd157e257430687af116a09bc336880b1506053c81386ad0f1a044c14181491efd23361a38787157a0e2c0e187a5156e19b42ab87ae8e3f05c427d84f502e21c7c0558abf158e1dee2a681008e3f0d1c27a836902e21b942d5894d158e1b1479991fb1f0212a42a6855320722afc1758abc8dcb05c455d44fb8332293227ac1711585086605e86ad23d206d20b8c27112d225c410c8171015611445548aa30c1a22cc45a88bb121e202c3ed802b126602845588a9d09ea1eac557421983320864525434186be1c7a0a7c0df029d08661a087ab043111462a68aa88433086422881e712de22d48198aaf0a3a2a9a228c341097e08641a3896b12de22d44058177013211443a48be10d9a1b642ed87191e25114645d87db01422a721a0c21912a22aa210cc2190f562abc1a085530a3a40cc2284341843212fc5578aa707121df42e2816b0b361e9c72785430abe14a4229845508a2202c8199027022635ec380907d07860f044ac42198716172c25f821906b61ab405e8f690dca228c3de8333065a084417783411c4247d470e90e309f6214a10ccab1097e16b41b6850d155e1dec1af86a90b423fbc10c8aa70aa623324b8c199149525be2e9860d0b5630724b5c96f097625ac554496f8a862abc55480d512d7152c5504451916a1144552496984e22ab24acc3d912b125962a68a5a92c726dc548495d8a8615344dc81e712b7035459342c987160b22466c3470716090c17f8026917309bc23148198976) (q (ReplayFast.packedGroup 6 0x1cac0bc85150b6e1a3c057811f0b4617a458e8b31001e2a522f4d15707d916de2d785d3116640bc80c89a700be0de445a880b040e090c43e82f7186216da0bcc1a102f1175e5998b351532238459043ed95b22b444708a8482e305c453d41798f6615e400c81790b5e174c45a903307da15e400c828b01461ecc0bc85af0ba622d440588b3121e40bc1be85132032269c3c790c50272017c39582390bd2124c2db86571bc6297c1a88a948b6f293c568894500222a120bcca7b14fa291c53a8a7f06aa05e22cec01914da2b94353837915d915e614580a30af2167434745798f7215e22d2c019034d168e1bf81d110e508f62d685d3116a40cc00c85cb24562dcc1a98f490479167606e869501c2047a12fc6370972097a1dcc379077106fe05581bf160516063668ae48af300648b14577959a2a144568ad88ae3175c538437186d60dc4564453781562edc2e988b3116a40bc487880b0976149c01181bf140a1e3c29b452781562c0c4b18a5a897729c452389b714c904fe25d813e899f03842d140dd842a037422a80ad2135131e0ca8e66852b0e1c3d1874705290ee61b88ada875317ec2fe85a4839309f446f8001057506ae85088b480af48242b881c900ae06aa1d3c3bb097611021bdc0ab06f50c6e2008ffc85c315e47cd4295867632d2126c0f109dd064e5758c4314a1050607183851c3a05440a58725016605020aec333064a40c204bd1e519b101e61268b14804743fc2db8b328033066414580a3003206742e585270a2601e43de835f02d6441446f821501c6008c0ae82df074e099436c8fef0ace079c04b415d82d60e1413e835f1cc6038c0cb85810aee064c17082650d9e05720c9c87303a62554349409784ca1b8436e825d008a3b42011c28b014600640ce85cb0a4e144c03c87bd06be05ac88288df042a038c010827d0c2216a48eb873d099e159c0f385d31166225430b80f91f06010c1dc83a70326025c52a8b0b15fe2c04395802280330a2c05180e30032149c289828b01460e142e5819d062601e43de87591fde16748fa8fc30d461b9c3718703063507560818b068033066400c410d8b8e1b4426380f481871b3c0ea4019833a149c28981e70b96159c308828b01460e140b580e300f21ef41af8019041e277c034826119461b2c15f401986be038c1898385021a065c2bb80190c2e030c6d18333042e1c0c14a873d0752420c33888588e070d7c19982170e7a0ea436786ea818703e474d80c30dba1fa230bc6e90c2d00661af801311da0ccc10b873d00321b3c132865d0dd6185e07b8e9a8c230a2c05180e30a4e144c2e5828b01461a5403c819d0f790436189861120c60ccc0864527833a149a2f4c6171165149e14580a30a4e02ac581807915ca2ca42f484a7161d17a68fd86b700d214ce1398a908a4f0a2c05180e30b9612fc2f486950f7a01e607185c7095611a436880f509360ccc19282650a4e199c03c90a30a660af234ac4bf06be1aa4710871d0e2e0e3c14e82650dd6197413645e981c60e1470e838102a2052c059814101f21c94022804306260bcc47643db841e0d6c3f3437b96061a5452d42958626399a0a0c215179d04f60fd8a5e81470f6c05185a905a2027414a837b04fa0c2c38287b9034217a41ba870309c604f404f922516622ccc52f8b071aba1c3209ec8b3116a40bc6ae880b030e2dec4c48a63166a050409e84a28e071c0c45988b51aba40cc1f645e994f61dec53f450394fa1d74523429587b6028c168809d0e0a1ee4396837503420a5427185e91b72050c2818b328e5b29ec5358a7f06de0e9238fcad71b722cca382c7b307b517a64a28ad715b2293c2a6860c852b144c0f3870303fe22d42f4814320660a5456c409f8e0a12942d48513244a174c598809f14bd1c162d485d48e0716a428981e70ba50f6e168827105a2027453683db01451b966b7848687b70dd427d83da8d9b2b246dc8aec8d4f2ba41d287ab15d91a3e1ae845a847b157c5d141bf959a36e458540a38146027416881bf0b9629dc11e882d236a07c430ec61d160507c605e87c6837f0b4404e81f101461a3c53b87b90f661a9c0df8b030d2b1a5454841bf829206fa353c0a30d1e296a34ac05b164d1a3e0d081f08293172c2a1882d236a12ec4ad40a38292116405144f1a27e26da1f6cb351642298c7a28b3282930b440f88149015606843d987b907da13542cd81bf0a8615d42788a571626070c294c55715e113c60c8890514c60b1440a43ed8f7213c40dfc3750b5e472c2e980cf116622d42ba8b1714ae14a41f68355037e2b3a294c35706f609f41858d5d0eba2daa278c8490322215a213c0cf162905260f882d1013a052212fc0ab0a8647142948636829329ec3d981a101561ee453e8149238a18dc0e18a46829302ac3dc8a7d11ae174c45988b5121e109c12f837717ae0fb419387310e5a1aec0a48b3c84bf2e0c59f86ad04bd109e46b85d3116a40cc40588b3121e487c3808a7f22ae0c9c59e8427173505c65328a7d14ea05c453f41f189e20b4404e81f114ee187611b8b0e83e313c40f88b028c1b0d542d791cb03fe174c43c848689e307c405542b784de2a4211ec3752396033c587417586aa05d20f8c2d104e208f415b82d118b612fc2d781f116be183462e83550f0e31546268375019e24148e588150a86) (ReplayFast.packedGroup 6 0x202c8198d8d207903862e180f50da2038208fd06f13761b943c7411d8f1e4064230872b11c903863758673052903560a1853481a316bc46b40c38b8e03d2054c2b5041101e64a384c922b500663748e9a801f003c14580a30032172c03c807f034e0dfc10781690dad01e6007835b0516028c107801900f2030c7b4822d01562edc06883af09061a1c05483710b0215444e383490f16240c485902f121e21d481285d311ea1e3c07040a9815629dc53680d5015104165928465165103462e580790b49030e03c800f0516028c00c842322c502a653f84e514d501e6007828b0c26028a007c00f01521eac082800f01a202a43d580ab0516028c3da86d10032174c03c88b3116a22ec13e87b3205e202c81987db0ae2030c08e86b51af6409488d82f70e0204e406284691e4e47444118ce102ba076a08ec6f315bd030e3d586d1018605a41ae822b03c9041607d80ab0f6a46e42a68b07166219f458940fb8156041459340c396122a5c4db8a608153003c055801901a20a2c05180c3237202a407d811f0a9a29ec5838b331662016c456811d14bd047e07d80a901a2003c05580190516028c53b837b165204ec08ec149120503ee061801901f6153438f8a7a81f7003c05480ab003229dc1bd8b2516522c9c0d0850d0b0102a600780ab018646e406880190516028c3dc859d01520e0c08e854d14f62c1c59980fb14bd04760558a771606296c07d8b288153003c06887b90156006414580a30b961d640ad8fc3104602a40d340c3801e02ac00c8bb701a2138c14580a3018604742e988b3116a243c40590330ae205c408f813b027e052458588ad15310526487902f06fe460c230825b045504fe5989227166904ee5818b27115a2a4208fc1d506f6489c09d411d818603441c1811c8187003c0558019176e034414580a30a6e1d640ad8fc3104602a42e988b3116a40bc81985710aee0ee45028149165102a65ed8fef05da02a407480c2820b02ac3da8b03152219f4587407981561ed42e988b3116a40bc819857100f215dc502811e81a3003c05580d10f6a079c2e988b5206604143d58515027e0d241398282827f09cc54b411f81562c0c59383ef1521041600780ab03ce1ee40bc40d1801e02ac00c8bb70516028c12081e7020a047c2ce85d311761f6c0688a7f15320d143ba91b681a3003c14580a30482006405581e7020a047c2ce811d176e0db409f8149067e3e042c891cb01a207fa0a4c0ab0ba616444598023121e20c4592413f815629ec1d28a76823f003c05581e70516028c12080190f72041208ec00f015600645db85d3116a202c29384bb0f7216741b581d5074a0eb458540e1823a2ca206aca750a8a29da057c87d0db5003e0078543015e0d0423880e1236a12e408f8b3101aa297a08fc95d12c90386057800f0a860a2c05184d5023e216c070920d0da2170c85d87470e9a0f6419d86c881c3003c2a180af023e0d04070847102922ba45a4813e8293155c56e850d15f503863d980af0682003c2a1801901c229ec5988a9516660d4c09f91b5164a12e439f8db920660c5c56b413f86822cc400c8a7b0b36135409f9033058a413c52f87010252142a09fc5af1226205445a90c5134e17542498b1281c302bc1a0800f0a9a03840a481a114b5038600c800f0a9a03842ab828b01460df41ab80af0682166c2a184d5023e483457d8a8906a604fc565827d06160c5c7a88ef50382294a09fc95309c60a2c05182211bc6294c48181291a29047e26a885b0b3611ca070c25f14ed02be00780af0032201c14580a30b96069c06e868f0176047c070813e815f003c0578019238a16bc14580a30f66215c0d0884903f62c745988a5f02ea14fc3149019134e1e3c8628139018a1cac35b84931e5a08e42ea820b15ae0b3c45941fb8516028c1be83570b5e154c0fd8967163e08841d883ec84430d5439a8de320de26ec4048486815f201c25c828b01460d7c71086a907521c5c1c7829d1bd609b2007c5cb001e00642af87b30b96003c00c80af0abd04ee59a8aed1312298c1b5860c815f02bc007834102e20ee41a084e3051604ec59889790c1a068452f4171861609f414580a306ae16bc2e988b3116a30c48198b351532487c3ae870119fa298a09dc34109c60a2c0d085af0ba622d440583b903fe472c02f817122ae04ec59a89890946298a0b8c94515b2183452740af8b96003c1a0801914f602bc53f87b30abd02be00c8a6514fa0d4c2d69157047a174c5358357116a09f418590330a063404827400f8af2003c3da85d3116a40cc0bc8515015e09cc54a40af8af2003c14580a30482006408287b50ba622d4819817102f2145488d80c506d622ec3ed86d105fe088434780af023e07441324221840e231a0bcc0190516028c12087b3020905c653d8a7d14ca389c53a410582e22edc0b385d30bae22d43bc837920663e042c881ff2396192c07f846306a6055c82780650d16188437787ed0fca237436384991e96041428f88431e922c92007c57900320a2c051800f0f661f140bc81670b5e0dc42e981ff116a22ec81987db0a2a0bfc5988a9515ae1ddc1a486b523520b1c11042ff8b5e0fb417f85b10d6a24e20bcca7b14da29f453a887f14e5003e289857900320a2c05181710b5e174c45988b5205e243c81985d72032269c3c78139018a))))) (q (q (q (ReplayFast.packedGroup 6 0xeb403484f08057022c0078069158a2ae401085af01562afc1b5802b0a9a22c435c408b868601a4010836b01360c5c0458b06813702ac593845d1649022e1a1802106d60c5c015c02b01161b4403480210b5e2cc404d8a9509a6203204dc02b01160e1c010836b10ee134c449408b804202ac04d802106d6003c0458ab906860c5c583408b8042003c07d808b05a103ee010806906860dac18b8b310412134c122409b8c3a2aa2045c237157501a63d5802b80562bb401080ab1652003c563834306d60c5c599402b805600841bc83ad074a2ba2015c069001e0084055802b15722c0c0df834301fa0a7a015c14d00d2003c01080ab01162afc5628db906922acc01580fd112e2a0a045c14d00d202ac0458b2701f60084055809b14b60e8c2418ad30d0e0eba04dc241004216bc055809b02d61c32045c34300d200ac04540fd844630c417b82c681170d0c010808b01f900ae0a68069004200ac1d1848307aa1a1c13b91a8829b05340078ab901562c0c2198b0682d73534569414d80d2003c055802b084605ac55f8a83068a05320b5c42301560d0c299814d80420de41d284d301fb36e41bc87790b5e059c2ea8587116640bc1119025058e147c17b8f4b1862113c5674069804203f401084af004201a401082b504e200840558aa90ef216bc0b382e5154a17542c3844f11662224817851f204903f65858ab1046e2c5a034c941154500de115831e8057459c010c02b001e29a40558a77006e1ee4010402b833a0086015800f14d202ac53b802114fe1eac01bca7d0afa29ea010c02b006e299c0078a6914da02ac53b802103aa29ac1d18564806f00ac0558a77001e29a4536834307da29ea015c1990043172c0d3800f015603f40108ab5149a2ae455f80371506016c4db8ac510121eac4878ac700562b0a01bc00f00d2117c55d86b7158e129c8fd402181c6008401b86d109561eac24d84f9097604e40e682d3150a293c566805b15b100de01080370461012e0258a90806f00dc1d4808b161610cc269408b894e09cc5464037806e02ac3da85d5116a202c293804b136e0884585404b953210cc54a403784e62922010c00f015601a422f87b50d6e0084469803715be252c1d68a5115da2b8457584a71292113c38688b5232641dc405903309a2053201bc04b006e022c2538b0b0c162c22045cb170c162c5201bc0ab0f6a17548fd88b3116a2c2c5948989166a2c5c83b880b2066113c2958177207a1e2c430849f011600dc08a86890d1a1c1c1e9404b94c60f3c8fd4021870a038c233802102d624bc025828881fb03f41b744bb95be2a1c528805b15d508c656f8a8714a208c457040fd81fa12ea272caa9155e15f455644bb91a612ec27282e4897702ac3da85d5041213d457284bb14b513d605587b50baa234c25184f195d615f457444a389760fb452f40fd8f5603f41d484a309a62c2c2198ade81fb1eac07e44e58752134c2be83ed15d5134e2f68b06897722ec3ed836907de42e459844a3815611cc07e83cf094e0ea41a68ae107da2c4a07ec0ab0f6a175445d87db08e603f45728b2923022c9207ec0fd15da298c599834707d911ce5548a9f156210cc556420981561ed4172847281fb03f410484938a9a297a1d4c0ab161e129c1d442e585ca2a8a1e7ca55094e295a104c0fd01561ed42a68b0704122c4a07ec37701561ed42e788b3121e0f3c07e879c88e702ac5578aad0c922aa2104c6c5079e0824193436f8146027453442099226245c3eb8208851b2194606836f1875018e146806286a733141a944658caa313a1f7c34d116a457445d43ed86d20c5a1edc34d062d05c62d7836b0d79047e0b8884c8193032430c40cd86aa047a064c499019a032444487cf0a3e1bd426943d786d20ec21dcc2f705790ec685c903b0f11018e1bb877900c50ebe1a4881e851f1ab40da8383017a23da122c77706d616bc0b38343237e175412288b5117620cc81987db1af60a3c8db422f8a9608ba03cc54500f10eb60558ae4822f166c08b42a586fe0a92151c01305450ea60558b02808301042914219897e08621cdc54311890e0e3a7892486f7201c7ba42b586d60ad205ac0b507b505ae0b5862e81470a2c051435f86d21bc2144c33305110d762cf867886a70d2433f42a3802e0a8a1a0cf5307350cfe76e800482370d3408d81aa838b07141148ecc838b07147c941ab8b5e06ac2e9431f8b5e13c2163c5ad058d0a0e1b585af05050c5e2d4854d0c090bfe33d86c7106a238a176c3d7128d0b1e1b68242856b0de41ba8c0c83ff0d9c0ff429d86f21de40b288a50baa204c45988b509320c7c16242959012202c11e9212844305942ea88b51176202c3ed9027044247ca141c305112109de481822302ad09b613381d30675097e1bb8784847b40bc487871a845f12a4117423184ee26da116c375019e12a4409422b9012088e817890f0a36406204dc34700d6026c42541ff868e09e40ff40d585f20352110c34b0ef20db47c7833c841316a427a41ff85f2088a0fdc5fb0a1d0796869880b116a154c2b7823083ab1d14407806a838313ec57241ad8a962b920bcc33b0d0905a6481890b205e1f640b44171901605220b4c187029340bc3bb8167031206bc2434143973e2ef43a28bb4827f0de41d2409b8b5e21f42ea836b013606b4167413b86aa) (ReplayFast.packedGroup 6 0x1e2459940d5804e15d2061c02714fd022e5588027801e009c04585c709ce0272045c02714d2008404f87ab01aa022c061836b0b5e12fc01387b315862afc2e187c501ea19b43a687470d720b8c2ab80e1156d035601382d106de022c06a85af06d2009c561813f06a503563d580c3804e2b12045c7b3004e2ad2034cb5104de2d12025d17f14e900ae4058212804f1eac015802700d20d84010845b0332044c045849514f6027c5928b1300962c7438790150b16240c56b902f0f8a2472025c0211626066453d804b048e2ab2025c021045a012a045c02103320d3c3d98ae914da1e242d7890b0f0e21d45718ae10942022a034c02b004201a404f80c3164a297c8bf8b1d03862c4c57c85ab0952175441083ef14f60d9c3d28ad6818700ac034802700420d3c385878907620c14484831910720a640dc81b480d300843d980d514a100ae013802b155e0a3c010402b96621ecc575836921722134428880b10ea030c010809f03322c9c53081572446044c58a8f5909422bea013c7b3004e03ec01080bb00562ba454a8101097e01a459285c30f8a03d456b87470e9a162c17185db0e1d0406574826f155900ae07d80270f6615f4385810108ba162c0cc816b14ee00ac3e28a6a820303ec3c4890910722434481870b0afa009c1a7877705161ecc5438ae5020206643e28a6d0cda2b241b8816704f2466410e884682031ecc080819914d904061288a9e81f7009c0cc87b315d62cc41828343004e29f42d7836b113214d4428813910ea00840618aaf01ba2c545988445163e1ecc575830506860a2c18b824309422c9c2a18afb0b86135429d8f770e520d72061c7b302022baa013c7b3004e05c4528814d14be298407d8a5b0e160c1406187510b0a293a0b8c0270f66234c0b2817101861cac0c1917f0042027c06a81bf152a07340ff8ad6837f1c2c3c483050d06242418c88390faa0a640fc87728307009c3d9817101861cac4698aeb1662027c0718b2709360e0409c8ad905ae213c2d840d5a2fe2ba45718ae10afa18fc57281c315b9009e3d9802714a2292c52f83d714c1009e0b887b311a6027c0c181bf004e2ba4050c3591559009e3bb81650f12240c48687db004e035454340278142009a0dfd17f0f6606fc0e6868306d213943d28aa6839b2c743d28b24837f2b8c3d28ae483071ecc23541718f66458a06aca9f01aa2b2207dc0fb14a105ae5328a8708ba2a520abca611662079458f414d94c215f452f414785c612e424041039016206a06ac20d1e290036075800c80ab092402a40578bee015a065c0bd0d660d8c82a409f804212fc007806903421ee404f8a4d158a131400785a90a2600842e581031585027e03487b3004201a40d087b9097e027c03487b9166a01a43dc8b31074a0de40ce8a7c813f0bb42be85130042172c52f8b1d0a4a027a034c00f004212fc2d48069156a035456380cb01761eac0cc8ac514d20d240a380c5027e0b4406e86d108d203e41328ac3064a01bc3c3826b08b5051e007911b0a9a2b0a09fc0cf1575040e3c392250a4a2af206ac00f00d22ad401080cb01fa091c06a40fd801e0dbc16881911575032e034800f00422ad4065828f01ab09cc54140cb80d211fa063c4af14d901a606387ab09e2144c03480c70f56003c2d48021068603f405d810309ca0e1c368813f05da15f458e8a7b06d60354065818304ce031445891bc827f0d0c2d48b3114fa1534182836b0485040e0108069018e1eac07e810105da15f458e8a7b162608b41378af90f922a52080c343166229f4213817081fb008407d80fd05da15f458e8a7b1042027a07ecb3114fa0dac1ed40fb948e298422e8a5e818f172c3de8069001e144c01085cb0d520e4401b80c70176180c30a81cb01221f3428281e70389031e2e581a700d301a407180c70f561b44255849b09f204e40e680cb05a613c2065cad70afa2b62063c0210b96031c35487bc818f144c0108069051e00dc07180dd070a066425f85cb018e2ba45288aed09f62b840f2915715c62b2406587c30ad608bc56e40c781c6008406e8385097e144c2e580c701f62c5c599807903ca0d9c5908adb01961f0c2b5822f15f903ee2d4851300420db421981d504422c4c56b84a915f2032c0f38b1d0ba63e0426488b50912464a065c4bf1a0a0eec05b891504a5031e531843314bd01a60cc80690f56234c28984e509e200843d584a307da251c04f8b1c811707c456e40698332144c239808b00d209bc01b408b95d22bb427d810080d3172c1b4807900d21ef203cca6307b62cca034c0210d5a12fc45183ab0b4221bc380807908662c4c58e825f009707c457c403780962a1a015ca6704de29b2010c0210f6600aa010c02b004200dc03480ab16520684055800f157e2c9c4b68a5b06822c9201bc00f0042032c01581a10056031c034802106fa003c2d780370116026c1078379074a460c598870d14bd031e0078021018e032e5638379074a2b0a063c02b034201a4010800f0b5e02ac272808b06ea026c1d28b3112f2297c262870d205e243c11189a7218a1e3c0ab81ab0196031c36086bb0e721a340a3409b966a15f4599408b95722c2c584863d160d01a63dc802a806f022c0348b3314be2a5401b810281172c2c09f8b0680d3153491288b3121e489c531831f153100ae007802b156a)) (q (ReplayFast.packedGroup 6 0xac0108063003600dc2e5809f0d5203f42a191b50bf21d04329409d803600dc03185cb01fa079a028c01b013a13ec0108ae900a22b9204ec03700c6172c07e82568137006c04f808b8116008401b8a5b14be155c1758a52811700dc09e402b8036027c0138b290042009c42b82eb2419006e031802b014602743bc85ad013605941a685d3116622d481980af003603241b982791f021fe435b820b0e22022a00dc5ad0ba622d481980fb0f12425400d8ae8815f1ee405740c9833a29aa057c09b013a16b42e988bb0fb600ac057915700d62ba2057cac90cda006a04dc0a3013600ac051809d015e16b40658373006e29840648a50819716b401b8b5b16b20db4064c9230d7102be0108063019600dc527809b149229441a584cd14bd027601580a3013a0d340138adb14fe2c5c0ce85ab15da218c3cb40a38056028c06480af01920de42d7803700c6293c53085d31f02472c1a788b310fa1adc06282cf14a2082c79640c98b5e059c0318241069a046c0d585d30232045445988b50186040a057c0a30056008403180cb006e293c524834b015e29441be883f14bd02be01b80630042032c524834b015d028e2d7802b0146174c45a903301c1028e2d780270ba622ec56d87db00d6053a015c13300c6090401585ad014605941a685d3116622d4405881b21a6488c08c8115018640cc064819d011504ce3dc80c980c6090401585ad014605941a685d3116622d4405881b21a6488c08c8115018622ec3ed80c9013e188c57285f9003503263768a6c8187243c817877906f2269c80c90c50f1e06bc064409b806e026a051c02b0146030a07ec623034d034601b9162814700ac01b80a30f72294204dc19d148d00ae04e80d100560084013809b166900ae015809c81a3027c03180271652188c53f80d10ba622ec3ed8b331132053a015c0630056009c5908b290236188c53f40fb95d62b6417c801a818716b405585d3116a40cc3c4803714bd02ae01b8a6081470d0c01b8303058d00ae013802a813b00dc06a402b80562c82048c8371eb20a6c72f408b94fa1e2453d40518aae0bac56e4037806e06842e580270f7900de01b8021001e027c55f814d00a100de010814d0516018c01080cb039602ec0d080270b960144354803703ce159c0e2406380c6022c04e809f154a2aa405580910336292c3dc8aaf22fe2a9c0e18aa10c7e2ab2048c09f00c62aa40558027156216b4552808b013a2a7c0488a4b01862a0411084a91542028c55382eb03862aba051c0630122292c04580a30139030e031809f1552030c05540a383ca2ab203cd09f0dd5018e031819d0115018e048807901160274051802100c6030c4ab860b0d8a24a2061c08b013a02fe145874e80c7022c04e80790122028c01085ad0186027c07d80630db6175405f86450b5a0d0c07e86c504de21c479940fd961e2c4c1758528817f12940f885d1017e2c5412f8afa817f02f435690b30b1202fc69c81f10ad206dc8da8333052103ee1a18a570d8a0ca452f40c38116027403c80910146030c03c85ad0116027403186db01f6244c48d880b0fb6434c8c08b1c81f70c9c42440c3812201e41bb8a570d8a04f47c040a386ee0a2c5708a510d8a0c9c01088a51f02244c12f84a50a86202c56e92231036044c3ab87a080c705941a18377116622d445d880b0fb6488c031838c80f3009c03c80210122298c013808b013a45fc590809b8f060a2c04d80e116662ca448581c310ea2c5c2508afc80f302440138021166a028c0618aed06d2009c576808b013a2ccc03c90b916522c5c42882eb0b5621d490685d28187009c3dc8b348147009c0488a630116027459081e5166500ae01590d281230664045c08b14ce024404580a30042030c07d8a7d0266291c09f81c301f904fe04f8a768267022c04880a3018603ec53e81a114da143453d40fd94de097c53940fb8042027c53b8a7304be0bac53740c394d229d40618a7d202a24dc48140c394ea29a40618a4721a624dc40440c38042027c0288a768123030c045c091011603f407d4101847a472207ec2d1126a03f4525809f06822ab207ec0a30042068454f874f083903ee045809105a216bc01085cb155e03ec52580fd154a0a5440d87b90d520e4404c8a9f1a0a2a044af81cf044103f616885af154e434c14a8aa481f7008407d814d154d03ee16881a1153e0d0c1418aac8117022c048c09101fa03ec0c880a31576258404f8341162503ee07e809103221e0c051802714ae06842fa87e301f503f604880a3013e03f40108027158e2ca48bf8b2103862bf41168b1681fb0244051802714c62b1c0d08aed08ba2cca048c0fd0122027c0c88021004e15d458787b905d617d45898af10aae0d7a048c09101fa028c0c88b0d1576172486940fd804e2cd401080270b961ee408083911261024607e809105b503f604880d5804e298a048c0210122053406a409181fa04fa028c4bf01761aa4301836501223884099805122963b0c0d981b10f5903f60b5819101fa0d0c5868283162505ae0d080270be904fe0108027013e05ac09f414d897e02ec3548603012234140a6416b897e02ec59a8b290d52180c04882eb029b0e64859413f8342028c0808027158e2c841a18283166504060138aec8097012c53440fb804e2c4c55d87890ae903860138b35158e) (q (ReplayFast.packedGroup 6 0x7440008113034a02940d0830b06ae01fc1bf825b012e1c0476386f70dba0f74102838f01e2010c04680a903b2032c6908a48812f074413e82bb1326072202dc001033a0c2c13e835700fe0dfc6d6805b012e04941ef819505761e8c3aa85ff038d04961bf8dad0dba379c075804304c208540aa409784fa0c2c0ce80010032016e32f87531e4e4432000c19d06160d5c03f837f00b6025c1ab827d00b60c2c15e86f71c6e00040d280a506fe10fc19d8125099e452204bc27d0ea6199c2638dac80b70d5c1858ef90002029c11c81d103a607bc214825b00330694052827d06163c9c1ab807f06fe016c0008ef9057a38dc09281ef014e10a421f84851c76096438c80f909860dec2b6801880b70694052827d06163c9c0ce835706fe1fa48868155188a04ac818804f008604dc02d80a7040a1ba48f280f900be0964054405b85d213fc6f34037834a029413e830b1e4e06841ab807f06fe101c11c81d3031a0494070811300b605f469086870e020aec04b903103de0acc0ed86eb1046130c25f80f70ada421c01b412584fa0dfc0008ef9057a38dc09281ef0e3210fa0c6c1a50171060e1bf82f482bb41340684151974e1194605413d8d6204f20a5c12f07fe3ad209ec3bd222504be08b811b082a0ff4756411b8832105c18d4117911e2e2420d84051fe503be160827d0625037e3078fbc81b71ccc069c36d1ac902e605280d480030cdc00082b88167032c38480b88163046c067813c808b17140ce80b317c203d409786e101a6011405883130ca102c61898de701e213bc02b40458b8a02cc5f086e10712036c0cb814b02a221ac34e80f9008a02c402b40b3833a0e242e280db032e05440a587470e9a060c052805701aa045407e80d1016612fc1718367022e470409940db837e04bc8b48747071217146e980e301be230c0c680ef01d203ac06d80a50f461b8c0e681cb0c620f6433a858f086a13fc29c858909ba1a1401690ab02ba06b419a41cd8302072e0bf805683830c4c6f341bf8712171407180df118603ac8b48de6836f0bbc42641b3817a1ab425f817e835f10e402383ca801f003c5c740a5801e02920d6c00f0ae506ae00784ac80bb003c02e419b801e324a0c1c00f1a1105d6007879a82e3003c658416b801e1b7a0b2c00f14f1055e0078a92829f003c5e3414d801e2aaa0a0c00f0ab504fe00784b4827b003c6024133801e2c6a08fc00f184104760078c728237003c5ce4119801e2ee208ac00f15cd040e0078ac08203003c59140fd801e2b5207dc00f165d03860078a5c81ab003c59640d1801e2caa066c00f15ed032e0078bfa8193003c5be40c3801e2fd205cc00f17f102be00784b08157003c64340a3801e30f204fc00f184902760078b108137003c5d74093801e322a048c00f18f5023e1bc85bb073a244c40a878f030e1cac2ef408b8e9a1b4a035d09b1055018e19d826680bf1dfc3c0805280af003c05c405186420b9a025c3e7044e08a47624037801e015c633402b8b661de40b2843100b640bc4879019134e1e3c862873b0a3e2224047849905fd009e1b5834711f614d408f884a8043008449088011fa21da480d40218e0222bc40090130ede3f4a00dc8870736006c3e5840d1fc9006e20c91f68023125c007c00f004e067401585ad006e01441aa801b127a29a41bc801102d2033430688610ec22b0a008c01b14d200ac2d6803700c6008404f8abb052a009c0258a83127a01441aa837d0c5205d438d89a72032175402f88b31bc60042028c0270f72006c5624027804e014403180d101c6008425f809f00362ad455f836d0282188c05b80f905fa01aa013c05100c603440718021097e027c00d8027186630a40a08623016e309c43180f906ce01ae4e386870081014601380630036008404f80d100a200dc55a8abf068e188c56184cd1565014607184bf187230cc3548141016e010407c404b817a18d201bc01b006e2932015c027158e006e00d80510056012c04585ad0042150c40c859b00c6024426a82c51226205442688b50baa047404984a914de188c0ce8acb00d62b72049c06314e6188c0ce8acf00d62b82048c5ad0042150c40c859b013e0d3457a8b0f0952175414e88b5117629dc84a87db033a0cf40d6408b80560084028801b0a86012c40c80272419012e00d8807004e0144015917f164216b4031802100362c3404f877702ca0fcc0258ae306da1434305917b24060fbc2ac86bf0baa0a3c44e8489151e024c21881ff0e861bd4444404b804e0144015917f1642259c04f819d00960d0458e402b80a200ac00d8021097e027c1a681650a86018c1208027166a2c9c2d68b150116138c048881b2446044c08c81151eb20a8c57d8141095229f42ea80c3116502460138b350b5a018c4058295109a29f4311819d15b201ac575408b806e055a028c01b005602ac01b80210926152406a85ad069e018c52f805114ae1e2431189031216040452340518926152406a813d149e297c13c8f1705f6155c489809114a500ae3dc802b01360db41a180210b4201442d687790036009c336833d10962134428890f101621d4901809f097e1aa404581651be610b486985d5013204542408285089a12a444486f510da227c2ac84cd15a22b2c1758ad28137006c01091bb03820bac574855715b9014604e80510136) (ReplayFast.packedGroup 6 0x5d4022800f071a213402b82ef018203820a7c24501f6069c1258057048a03ec060c08d012611c4060814e8497170c0468093011603d43a38057017624b20d3c38b034d09161c5879301c505360a681910139090e02281648477004c44241a7808a069a11ac24301a1030635687bf01821822107c0fd1ca60342106c4dd03e5076e8068fe3045240220b8c21b037a39f40f08e8a8267086c0fd81bd1d41047e37581830da9046608c811f1c5e076c666411f8436075466a4119841e3342086c3670eb5009e2dc8026808b0114086406180c22962055cd6316622ba452f8a9504de00aa04fca7d14f629d41558a6c80c3144c0308a6114a20aac52f4093813e024c030409f817201140ba8115026603443e08164812702e43d9817502e20834022800f013e0d2411a8119105e024a04fc11f2382027a049c0ab2382024a11ac0450f6605c4106800f069205d41c6884d2066413a106c7b3022905c63d981150f661f14022813302e205d48e080d0823329d43848118808b029402241f18b2e45c20d5c6770496193c363408f811e3f7c751820d1fb1023e0d5808f03e23fc20d5cea903ce3aba00ec5fb0356007484b40ef81de0c52107ce2b03b2390a0fec5bd107618940f941b79f8e3a7c1028fbc835717f41e08456833b0d1c1a28a48830b07f447d4101814a069c022c101008a04cc066814d01a206740ba8507022901160808057033203841aa80cd029a12fc0ce8175022a0da402281b7071901163d2804482031ec406a40618f7606ac07e8101013a1ecc07d806101fa0404066818483571ee406a809d03560d5c185827d034200040ce80e1029a05943ae8698835706ac3d980b483571ee406a810301a202740d58327000205320d5c70b122640cc430803680c30534030819d02c906166dc8164816b02d453f819f01f502d60c48aed01f6015c0c2836b03562a640ae81a3017a2cd453186ad16661a0c56380b511ee253a0d5c18904e62bb20c4c7bb01f50586246848f1e0d0496092817e820b11e4371801a81bf40d40b082a6817f16f472740b1891a06aa02cc4c100b23eec2908fce80b3146406f403b80ae02fc0d18059020a068c02c8a4d00ae02f4058803b0a01016602b823b0162016455d8191051e2a6a02cc05706aa0de42dd80bd097a02d40c480c501f20164799879f05ee24ac489405980ae02f402c84bd0d6e06d435681b301b2306c17080510bc606bc13a85f1006642ba05ac815205e24ac4258690807709f41ad8059041e02d447b837f007608d211dc1a5030a1e4c02b80c7156a083c1ad8f68820b069452840b180ae02f40d180b1020a297c56183491a5e236434388610e020d6c11d820b06660b3c404884b18861ad408983b8820b015c559835b159e064454e820f1ed102c62dd838b09fa293c08e81168047008c08240a38162028a121c215020108de0a5823684731bdc35540b3808e02ca003c595000d07167f581bd202104be19f81c503f604ba11bc2491fe1036e2d980da846308bc0fc8f72845f3e9c0f08f6e845b0fcc337414187e6050209fc3f3027d08ae1f983b6811f10440474229881e023a111c555011d0886206808e843b102c047421b882e023a10ac54f011d084e2a3808e841b101404742098806023a102c401011d07fe1ff808e83f70ff404741f187f6023a0f7c3f9011d079e1fb808e83cb0fd404741db8836023a0ecc419011d075620a808e81ef12e40fd400d81ee00320e8d221051906be31881ae8117170c04541cf82ce0b520e6c355090d049e04a8126839709cc1388a8083933e1434f801a837f007c33141bd8812023a0a7c27304e2053a0d6d13909aa17aa025c21b0d5e012a0cbc5e5008506561ca874b0df244b422a815480fb19a403e8642831b00140fb8e9881cb009400f80e482bb1edc052401b8036112c04741538b121374478802c82970f440474079904e01e20a4c6a505c6017c8d3412f825e3b241138ed8825f08941148f7c825723f41714125855a002a08ec11d04f62ba208ec3090601046e371817e80871124021808e819b06740cf80a5019a1ef2086c19d01c702943de40cd81c60432065c59b06aa202c81982c502ee23642c4831c8123054c1c086970ebe46aa047c08f15ba1eec066408f819a1ec457e808f0f6e0332047c0cb0122033457d81a3019a015c529808f043209cc54440cb819a067c53740918f26024457c40c386460c840de409195fa0c240488c77023a032c5d580c3022f0d241b6838d109616ec29a884d1016470434181488197067c08e4091861216cc39980cb01220d2406940cb8e6616cc18480d303462d9a061c1a316c902ce1e49243078d02a616f9124808b067c02240a7870e419a04bc8530c7606c427b84530791023625f805680ff3a342658e7480b71e647af4043822e04bc08d814b1d55010607b80f1008205fc1dd808880030e5c000403783420382000c1a5034203843d981a501f606740d280a500020594618890302ba0352000c1a50002040a00cc1f71d2d00061bf807f06ae09f418581a1000200dc053823903a2006412d80971d8e1b7410280f1008604dc8668e630fde1c8415f4019806e029c0e98019047100de0008113034a02940d0830b04fa0d5c03f837f00b60744174808d0fd200dc0658a491a421c04818802d0166208c061408d80b6)))) (q (q (ReplayFast.packedGroup 6 0x17ec03b909f210e3b8c013809d014602ec1e586fb0116057406c80b50026088c54a8ae914be29ec1a8842f0b19004e0098ae2802f19640d84009802a02340218631004e027405180bb018a002402b801707961bec120815d043203d405a84f3007e084c53a8b1f151e00ac52c403f95ca29dc5938a5b16322d8c09d8814802f015c03986ad00e61a1c01880a3012a039405d809d0012005402b8017078603ec06280690efe135c7e18475025a169c071850b0e2a02d4063803f1172111a034c08d002a028c004805701760274021807f012e025431880c500a6197402282f702ba03d405a8b4b018e13cc055818500d1025e039869b00ad01fe00a83c3012d01ce051809501d2009c0468009002a015c1e180c5031223fc0398097011a186c10d81fb00fe078473f4097811a239c0214073814602540468015004e002402b80e9031223fc69c82e10176027402186dd002e01cc1e1800b00a21ea405c8873014e1f8404b40a781f6142c0178097823a02ba04ac0170176028c04e80e9004e02340218009002a015c36e80730786179c04a8109012e166441180a7011a02ec186866d015f008c0db4097811a02ec04e80e90086005405180270012015c1e185e70dba005c0398095021222ac6cc892c812b1364046804302220cac199828704c61974496407381f60054318807302b644340ac88b709b2142c4338701014e0a948ca82f7016a057404a8ae5042a2ba204ac19d06da1634523847b14f900fe4dd8a6d148e29f44538a68802f005404680430cb204d2004c015011a010c31880e90146040c01f80fb029a05d426a865900e6017c09b8593012a058c0048017078644840c782e9024d002608180fb09aa164c04a807302aa025c00480de807f005404680430c6203a405188ef0796032437182e1090202940b484530cb244840d8839500a5009e02b808d015e010c01f80e901461b7404680430dc611640468189004d02be03b9087213e478a01fc08d007e02bc0f5889a815f00fc26580e9007e07640838077002a02bc75d909f03ee3e42083c077026e3b8c26581030a62427c00a808d0dd6391423a8056815f1d7c0ab403f802a0234021803f040a016e71581f703d600147d680750c0100fe0468043002a18c40f588671f55009e0468eaf1d6e3ae475586770c9a1234057887b11b606ac3638e91048223fa00ec0fb01921fca00ac01d011a009c01f80f100ae06cc65690870029009e00e808d011e03c4013403f811a0074013c11b00ad00760468133003601c407580f1013a028c05d805701ea05740b2817f210e3d7c0e48efd104e016c2c4858308aa1a1c29d80c7004e471c00e819f1e062a9c5568709155d009e06487dd0a12041c016401d803604cc7af91c7033e004c11184ed14be05f45984013963a2c7c52c8a75004e2c32003c0070476427a003c03f0ece00d426a810301f604642c9801d0792217c0098006807f23bc1e2803f078e17ec19780428267068c0cd408f811e04cc04781a51d4a079475541a5811e08141108fda82f3014c1c78178834706940ea81a2834b06940fd81bd1fb906967f081e71fe5068e0cd820904523f620b8c13f120e10ea00ac61b02e23a0a003c0fb000e046400a824e834303240b79052833f076c0e281d5043a3fa20b9c17502e6055a0cdc19b1fbe3f6c0ff8fe48337066c7f881ef2005066e0f2821d1ff9003e106800e832f200c007418983e2003a0c0c1fd001d02ce059800e82eb48d4007416983e6003a003c007001d02fe05f800e81bf037c007403b8076003a03ec07d001d0596839800e827b04f400741578aba003a0a7c52d001d053616c800e824340d40074115a102003a081c5bd001d04062b1800e81fb158400740fb8b2a003a07ac7b1001d038e2df800e81c3170400740d5896e003a068c5dd001d03262cb800e804f0dac2dc83470d06009c0b48dcc814f029c00740c3877a18b400784bd2466110a060c5d9001d02ee0d2800e8173003c2ca8254814b0b2c00740a3833e003a04ec1a3001d026e2f1800e812720741154055832e003a027c7fd001d012e0758de6808b12cc1008646806f19448a88de6802338440088fb903d23ea2008cfb903ea080410180051d5217c47f9400f801e03ec121804b0172004401b80e10206083c04e40378342038a008c0e3006e012c07180b906aa013c0ab80551226205402290c50f1e269c230837d0d6e1cac00880c504ce082c199821701261a1c46c8903059e03f2049c0b906aa0d5c04686eb0106197407c8397013247944d2805310221bfc4868d1080ab202c81983a0808b16ec4898815134e011478d80d0808b0114051404f809602e402b80e3011a1ab405e81b305c234e41cb892b12262054862878f20321adc3958011027203640c085408097012c007c7b3001d012e0078189008a0594000814c801f045405280d500ae0e2c12280fb0202003c0a7808d0716091407d809302ea011405280bb08e2091c06080550e92056c1878c851d82443c0ab804b044a3cac8d787f1009e43f202ac38b048a03ec0a7800f01820234049824708e202ec2cd86d1069205d402280f50b06169c69c847d219214d437187f10ad608d43e1809b0192010c075805481830234049847101761b44022813903361d2409080c308b5003e0a78349011a0e2c12280fb0126) (ReplayFast.packedGroup 6 0xce0818169014a077c8c48650805b024c0a980a50cbe0362001c063000610dc04740038006018c05d8007077a0e3c18980eb00d1000e031828f0552037406680bb008e007c019808d08b21944001806f011200b421b83bb077a04fc1c7815d11021bac39188a105c6199c0e98021023a01c40ad806700b20502038c4dd030101a6132837f04d900de18a803680c7007c0468033011e026c220404b8a7e081c5754033811a00cc01cc439011d00ce019838f01d60994041865d06fe018a019c62d2465007e04b808f01aa007c20f811a803f025c0478033077a00941f08669003d0096064805308a6051a00fc08f006601c4025842507760ef404b80d5004a34e401c801e804b023c05d803300e2012c0f1831501ce10941dd83bd02ba1c8c1df82e30cca0f94045802509c211d4070884500d22dc404e90ec8117078c0738425005a022c060847481170c4c087810b11a203ba019c08f0176025c02580d501e60b8c865808b07c203cc354811508aa035422c842b0ca2247c18a825d0c8220ac006813f006605c444191c7045e233c118861f0ed608b204bc0f1012e012c04780d5019202b405b809b00360eec1de846f08f2017c375814501821984212801e812f023c20f865b01aa0256064867308a1022e04d801a80bf040c7b683e300be0b32025c04b055202f402582a9011e0ef406a809307c20f9404540938192014c350923a8117012c04780950562035437586ad0551012e04780950096035404985fb07c2104c0458687052e00c408a858908aa026c00d8eef10564544051827f02220a8416e815a811703540454093811e0354049809500a618e4045c0f30136022a049c0c90125025606a80c90cb6107c31980530127114c811829702c9012e04780d50136024c0258901084206ca049c2a9049a006a025c08f01aa02f4092813d0d420fac334804b04c9024602985cd038d023e04d800680e301c47c5403580be0ef401a408b81e2006a03fc443011d007e064805f07e2014c00f84531b7901ee589807b02ba03d4051809d161e29cc58a8b1700aa295a03dc09b000e022c03f84d500f6030404d80f502ba015c5398b15162e070c7a687eb14ae04a442591811575022e03f815d0332022c02b8a5703862c52045c08d01360664068807f09aa01ec07a815d01220b24045805714ae2c5406582328117323c4548b6b187e0b142bf407f814601ec07a815d013a29cc5868a57162a2c5c3ff851d022e2b3c48187e305ee30c4552407b81762b82033cf3b1f7e3f247dd8fcb00ce02c2035c0f101d601aa03ccf1d1e3e3c840b58ee480ef123424e8f0480e72ad40dd8a8680db0b8c0bc40658c56024c2f9405586aa1ddc2da81670e660de431e8f11244e26ec48989191016019440b81cd030d002e00588f711e500ce07d81230525009e18480da802b072c063400981460e0c00480bd024a22f4108816301f1002665682a901e5001e02b80c1000e005402380eb013a02ec05180c900123e14013808d006a00cc07a86eb01b21a1c2368fd50062164c26b82e3016a13cc02a82f722c202d4132866b018e1cac0ce80d280ab0054003804701d603d40518033011a00d401386eb0d0e00c423680091faa13dc06c80bb1f0a458413280c7014201547e28f0304922a92019c015000e20a435b800701e2027405d80a3019200247c28015008e0234036806f01ea1b640ae848108a600cc1898759023a016452d8077051e0ab419c812f00e501de35b86d503a217ec1e580c7068e0e34425884d121e032c0a190c5193900ce046800701e2032436c848108a60b8407a8015008e03ac05d80a30012009c03b811f03060bc42fd806907960144019805504b901de36c80f50d6e001c078809d017600247c28015011a451c37e9141051e0ab4884812f05ee292419c8073150e1db405a407397de2f543ef8bf680d30c544398312804f1b7400a80070146011c8b0800901ea03ac13280b5004e2aa4587804d832229da013c007002a03ac07a80b5008e458413280a300123bb40138215155a29ec58986c5019e052c7854027800e0054023916101d609940048eed011a3c0c11b8aa4802f03ac1324009800e005408180090fea06bc05188e909aa0cc401a80bf009a06b49038453002d002600a8007008e023401380b301e201a41e58fd50bf60b84895800880d3040c00a8007004e02cc01a80c9011a23a426a812107820cc42c9847508a601a403c80a480d3023411c86ea804f040c00a8007008e009c4748088809b040c4748047034205cc0aa9088804f001c00a8047013a00741e588050bf6002200ec4d5240100267af8168800f0054046800901f20074412804d000e11bc01383cb23c217ec2fe80430232425c84383e900f600d4297808d017603d408f81c0800f001c4428042804f009c00a808d001203e4412806900863b2c3754069802a002431886dd00d2219c1324069802a023400480f9009a221436e80bd004e18c404e80a310ce01a4781815d01ea02d45548a8114ce292c0158aae80d3023400480f9002a013444280bd014602ec02ac0f5018e028410a82b71551009e00a808d001203e408184d5004e18c489b81ac804f00d402a811908ee001a004c015011a03a40048ee300ee04dc003909f0996040c01a8027047e393a013c08d0012132c00a80070586)) (q (ReplayFast.packedGroup 6 0x2d45308a5f0b7613f486c8009149e240c3f1814f1496462c6184005811e0eec08080c9011a00242bd400380021aa407a80010d0e00c406480bb0146023c04680b501821b8c04d80070012001400580870006045489a858905c61fac0ca884b023a1b0a001c0010d0e00c4064846d0292181c001400b80021a1c018808f011a006c7b680350255002604d8001011a03c408240058136000437186d90d5a023c04680090776011c00d8145002e0012004c0a30136001c00086ad016a0d1c004807b0322009c598802b152900260008687016a0024051809b000e0db43bc86ad068e2c645928b271522043406b8431043e2b4c00282f706fe073a004c34702ee2fc44048b3100722c9a002c0a3004202d403d8191014200dc02a8aae80030274051808f011a03d405a80050dd6057404d800700f60644004800d077e10e420f8001047a003c07c82e1018a26ec39580a5088e0f3407f800b0075003e07a80b500f6028c0038001047a20241bc80bb013a026407480bd0492012c009817714a229843b28a5e801b028c04680050136023c07a86eb0176228c079802d01e203a405b807f003e099400a4009811e023400286eb0136030404e8d05006600a40cb83bb0ca6162401687190dee01240df853b22890016047808d000a040401983bb0dba006a002c6b7011e03d405a80c901760274051808d02ba1b7404d80071d0231042dd90c5018a04e4489880b2066001407c917101e60b8403d882b08420644007800322820a1c1568111001a00bc0984005811e03d405a80c901760274046809901e202f405680b70086006c025846f077a017c0bb806114b50006000808d00ae03d405d80b50032057403d8009060e0c543a78383000a01cc0af808d01d601dc3ef4009803a02740ae80f5016a026c0518007001200440008025093a1b144d389bb205e008c07f83cd088e1f4401dc43108c5009604d80a3000e03d405a8e81011e006404d80570146001c00e80f70176033c01280570066023c07a80b5218a244c819880b02ba021c2dd808d188204e40178005038e00ec05e88f7155d00be04e815d00ae06e401781b5009500ce0478085008100be04e808f02ba03d405a8057008a000c06e82811056137c0888113032607d47994025811e00640438057011a1ab437186d9217e0ecc805401d813a023c00c8087010a03d405a809b00ae028c00380c90002023407880eb00f6009424e8c41027205a429e800f0b120074170815300d611f415491cf02e63e22012c0570136028c00380f5016a26ec39580a509b6000a00cc09b00ae028c003808f01ea02d406480bb001200040468eaf0086013c04e815d0dc61b74759801900f612744dd8e770e5603a48d18480803316ec03d849d007e145c28c82688023023c046816f02da20ac666400980320044040808d0136010c37180251e8202a40048e82804b015c04680810136010c36e807b011e02ec04e80f5016a028c00385bb06f205740278011000200947a1849d0316205c48c879d0e560174399853d007d009604680810136010c37180190152186c004c08f00ae023400440198102023c0468057004a006437181f700120012012c011011a080479c4019811a020400c40118136015c0468081008601fc00881390dc607dc002909d055202f4147805101f2122c4464011813602340fb800501020004021807f055200bc051805701ea02ec05e8003051e0c4c07c807b072a00dc28c805a8003028c04680011d523844047805701ea032405a809b008601fc00380c3002219c41df80f9004a03144dd81eb1f520304371807523861244288819500160cfc2314011811a00047548057017a010c65681f70009000604d808d00023fcc0478441010a38440f681f91f52001421e86070006015a000c08d1fe2023c21c8fd90022016479180011f52014c026800510ba178415787fb11d60a2c7fc83b51e7e00cc45f8ffa80671bbc3b09240800302347f8808f08723f6402c8f2309d600f40088087010a38448e180830922000437180051fea089c0194059811e004404684391fb23fc40428e131c220e4c3f08005035218ac02981dd0622470c0418ff71ff60004371864b062a462c7fa828b1ff219dc27486ef0ec21c4a029c08d03c23ea2008c08d00210136046808f03c207a40028fb90bc21f841578f231ff200f42758627045501165538aaf1e922ab201cc90f203d00ce032828b0629008604d800782ba02ec5368a7d0042001c53a8a7b06da1d92003c09d000e015c40c8a46804303d405a401f819201f40a2883b01da065200cc09b0085000e04d80070006026c00f808d008619c403f8631004a11bc03683bf009e01ec05d815d0dba474c0488021062a0c1c022818d1ad63cc40b080188043014c17180c90dba030434280911182473c0bd92008007028c001801f011e03d4019804702ba008405d809d00f602d40638061013e06441a380271559008601080f5000600e2023c101074d00e603d8037816a01345544033811a00e40164021811a008401c809b000e00b633880948043026c00380bb003e023422088cb077a03c408180eb010a00b4154809d0776000c019858909ba0074170806b065a1a0402980370a7a011c0eb891105e61ea43938307004201e40a8827111a9011e36c866a806f199c7c491cf006d) (q (ReplayFast.packedGroup 2 0x3f446c8903205e002407a80b50bde0e7c4d3849900f5002600180bb014629b2003c6a90001001600180bb013a2942001c0010d0e000c07a86a9000a027405180b5148e298452f8a5906da16ec27e91a92382293c48187e305ee30c4525400580021aa404780f500061a1c05d809d0146040400380050e02) (ReplayFast.packedGroup 1 0x2b80030176028c5368001000602ec0038aeb000a2b9407a80b500aa2ba2000c005000602ec0038aeb06aa0004343808f0206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33491 : (runProg 6 (evenMask 217) (s33491,get4 s33491 0) p33491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h46 h64 h72 h76 h80 h88 h103 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,Z7789,(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R Z4524 u103 103),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1825,(R Z5524 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2509 113),Z6548,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z141,Z3692,Z141,Z141⟩,⟨(R u93 Z1287 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,(R Z5799 u124 124),Z1974,Z1974⟩,⟨(R u113 Z2714 113),Z6798,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1422 20),(R (R Z5022 u12 12) u76 76),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2179,Z6066,Z2179,Z2179⟩,⟨Z2946,Z7099,Z2946,Z2946⟩⟩,⟨⟨Z714,(R (R Z4113 u12 12) u76 76),Z714,Z714⟩,⟨(R u93 Z1591 93),Z5220,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2318 109),Z6280,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7536,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1099 24),(R Z4624 u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1848,Z5567,Z1848,Z1848⟩,⟨(R u49 Z2527 49),Z6586,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3729,Z267,Z267⟩,⟨Z1335,(R (R Z4969 u12 12) u76 76),Z1335,Z1335⟩,⟨Z1999,(R Z5867 u124 124),Z1999,Z1999⟩,⟨Z2770,Z6839,Z2770,Z2770⟩⟩,⟨⟨Z492,(R (R Z4050 u12 12) u76 76),Z492,Z492⟩,⟨(R u93 Z1484 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2209,Z6114,Z2209,Z2209⟩,⟨Z2992,Z7242,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4186,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5260 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2363 109),Z6380,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z7580,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R Z4728 u124 124),Z1148,Z1148⟩,⟨Z1865,Z5693,Z1865,Z1865⟩,⟨Z2575,Z6624,Z2575,Z2575⟩⟩,⟨⟨Z293,Z3769,Z293,Z293⟩,⟨Z1358,(R (R Z4986 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u120 Z2073 120),Z5986,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2805,Z6921,Z2805,Z2805⟩⟩,⟨⟨Z530,(R (R Z4071 u12 12) u76 76),Z530,Z530⟩,⟨Z1500,Z5093,Z1500,Z1500⟩,⟨Z2241,Z6154,Z2241,Z2241⟩,⟨Z3022,Z7370,Z3022,Z3022⟩⟩,⟨⟨Z927,Z4328,Z927,Z927⟩,⟨Z1755,Z5422,Z1755,Z1755⟩,⟨(R u109 Z2412 109),Z6422,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3318,Z7706,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),(R (R Z4919 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1937,(R Z5751 u124 124),Z1937,Z1937⟩,⟨(R u113 Z2613 113),Z6668,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3823,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1395,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1395,Z1395⟩,⟨Z2133,Z6018,Z2133,Z2133⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7029,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z564,(R (R (R Z4089 u12 12) u76 76) u103 103),Z564,Z564⟩,⟨(R u93 Z1534 93),Z5146,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2273,Z6224,Z2273,Z2273⟩,⟨Z3055,Z7515,Z3055,Z3055⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z4392 u103 103),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1799,(R Z5473 u103 103),Z1799,Z1799⟩,⟨(R u80 Z2479 80),Z6508,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3352,Z7742,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3451,Z7800,(R u1 Z8 1)⟩,⟨(R u20 Z1013 20),(R Z4560 u103 103),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1829,Z5531,Z1829,Z1829⟩,⟨(R u113 Z2513 113),Z6556,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3699,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1304,(R (R Z4956 u12 12) u76 76),Z1304,Z1304⟩,⟨Z1980,(R (R Z5825 u103 103) u124 124),Z1980,Z1980⟩,⟨Z2742,Z6807,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1431 20),(R (R Z5027 u12 12) u76 76),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2184,Z6074,Z2184,Z2184⟩,⟨Z2958,Z7138,Z2958,Z2958⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4117 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1595 93),Z5224,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2322 109),Z6358,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7541,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1111 24),(R (R Z4640 u103 103) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1852,Z5607,Z1852,Z1852⟩,⟨(R u49 Z2531 49),Z6596,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3735,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1343,(R (R Z4973 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2035,Z5954,Z2035,Z2035⟩,⟨(R u120 Z2774 120),Z6848,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z504,(R (R Z4055 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1488 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2223,Z6128,Z2223,Z2223⟩,⟨Z2997,Z7307,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4204,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5267,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2383 45),Z6388,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3263,Z7597,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1154 24),(R (R Z4906 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1869,(R Z5714 u124 124),Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6636,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z315,Z3793,Z315,Z315⟩,⟨Z1364,(R (R Z4991 u12 12) u76 76),Z1364,Z1364⟩,⟨(R u45 Z2084 45),Z5994,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2815 120),Z6950,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z550,(R (R Z4076 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1504 29),(R Z5099 u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2245,Z6170,Z2245,Z2245⟩,⟨Z3038,Z7491,Z3038,Z3038⟩⟩,⟨⟨(R Z933 u84 84),(R Z4338 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1761,Z5434,Z1761,Z1761⟩,⟨(R Z2433 u103 103),Z6430,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3323,Z7712,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),(R (R Z4924 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1946 u46 46),(R Z5758 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3843,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1406,(R (R (R Z5009 u12 12) u76 76) u124 124),Z1406,Z1406⟩,⟨Z2150,Z6030,Z2150,Z2150⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7054,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4095 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5169 u103 103) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6252,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3062,Z7522,Z3062,Z3062⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z4412 u124 124),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R Z1812 u103 103),(R Z5478 u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2491 49),Z6516,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3373,Z7751,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z7820,(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z4590 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,Z5544,Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z6570,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,(R (R Z4960 u12 12) u76 76),Z1321,Z1321⟩,⟨Z1986,(R Z5844 u124 124),Z1986,Z1986⟩,⟨Z2754,Z6811,Z2754,Z2754⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z5031 u12 12) u76 76) u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2188,Z6082,Z2188,Z2188⟩,⟨Z2967,Z7165,Z2967,Z2967⟩⟩,⟨⟨(R u80 Z757 80),Z4132,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5232 u124 124),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2326 109),Z6365,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,Z7546,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1139,(R Z4664 u124 124),Z1139,Z1139⟩,⟨Z1856,Z5633,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6608,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,Z3756,Z283,Z283⟩,⟨Z1349,(R (R Z4978 u12 12) u76 76),Z1349,Z1349⟩,⟨(R (R Z2054 u8 8) u56 56),Z5962,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2779,Z6857,Z2779,Z2779⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4063 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1492 93),(R (R (R Z5054 u12 12) u76 76) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2230,Z6136,Z2230,Z2230⟩,⟨Z3004,Z7312,Z3004,Z3004⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4228,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,(R (R Z5289 u103 103) u124 124),Z1733,Z1733⟩,⟨(R u45 Z2393 45),Z6406,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z7612,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,(R (R Z4910 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1894,(R Z5730 u103 103),Z1894,Z1894⟩,⟨(R u49 Z2589 49),Z6648,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3810,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1380,(R (R Z4995 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u45 Z2096 45),Z6002,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2822 120),Z6955,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z556,(R (R Z4080 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1508 29),Z5109,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2253,Z6192,Z2253,Z2253⟩,⟨Z3044,Z7495,Z3044,Z3044⟩⟩,⟨⟨Z979,Z4364,Z979,Z979⟩,⟨Z1770,Z5455,Z1770,Z1770⟩,⟨(R (R Z2457 u16 16) u46 46),Z6440,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3328,Z7720,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z4928 u12 12) u76 76),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1962,Z5772,Z1962,Z1962⟩,⟨(R u120 Z2660 120),Z6696,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3852,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1410,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1410,Z1410⟩,⟨(R Z2157 u46 46),Z6047,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u49 Z2901 49),Z7086,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z671,(R (R Z4100 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1565 29),Z5208,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2303 45),Z6260,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3072,Z7527,Z3072,Z3072⟩⟩,⟨⟨(R u20 Z998 20),Z4472,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1817 u103 103),(R Z5483 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2496 49),Z6528,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3384,Z7769,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z7835,(R u65 Z22 65)⟩,⟨Z1091,(R Z4612 u124 124),Z1091,Z1091⟩,⟨Z1837,Z5552,Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨Z1329,(R (R Z4965 u12 12) u76 76),Z1329,Z1329⟩,⟨Z1993,(R Z5854 u124 124),Z1993,Z1993⟩,⟨(R u120 Z2762 120),Z6831,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z476,Z3885,Z476,Z476⟩,⟨(R u29 Z1473 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2198,Z6092,Z2198,Z2198⟩,⟨Z2982,Z7207,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4160 u103 103),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1659,Z5249,Z1659,Z1659⟩,⟨(R u109 Z2359 109),Z6370,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3232 u64 64),Z7553,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),Z4688,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1860,Z5652,Z1860,Z1860⟩,⟨(R u113 Z2555 113),Z6616,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3763,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1354,(R (R Z4982 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u120 Z2068 120),Z5974,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2801,Z6865,Z2801,Z2801⟩⟩,⟨⟨Z512,(R (R Z4067 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1496 93),Z5059,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2237,Z6146,Z2237,Z2237⟩,⟨Z3011,Z7345,Z3011,Z3011⟩⟩,⟨⟨Z883,Z4314,Z883,Z883⟩,⟨Z1737,(R Z5304 u124 124),Z1737,Z1737⟩,⟨(R u45 Z2397 45),Z6414,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 (R u120 Z3305 120) 128),Z7697,(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1186,(R (R Z4914 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨(R u113 Z2603 113),Z6660,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3817,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1388,(R (R Z5000 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u109 Z2116 109),Z6010,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7004,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4084 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1528 93),Z5127,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2266 u12 12),Z6210,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3048 u124 124),Z7499,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z984 u84 84),Z4382,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1787,Z5464,Z1787,Z1787⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6496,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3337,Z7733,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R Z5780 u124 124),Z1969,Z1969⟩,⟨(R u49 Z2687 49),Z6793,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3857,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1414,(R (R (R Z5018 u12 12) u76 76) u124 124),Z1414,Z1414⟩,⟨Z2172,Z6058,Z2172,Z2172⟩,⟨(R u113 Z2927 113),Z7090,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z696 u46 46),(R (R (R Z4109 u12 12) u76 76) u124 124),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u29 Z1569 29),Z5215,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2314 109),Z6272,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7532,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z4510,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1821,(R Z5500 u124 124),Z1821,Z1821⟩,⟨(R u49 Z2505 49),Z6540,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3413,Z7773,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,Z7797,(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4532,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1826,Z5526,Z1826,Z1826⟩,⟨(R u113 Z2510 113),Z6550,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3694,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1292 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,(R Z5815 u124 124),Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6799,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3873,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u20 Z1424 20),(R (R Z5023 u12 12) u76 76),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2181,Z6068,Z2181,Z2181⟩,⟨Z2947,Z7100,Z2947,Z2947⟩⟩,⟨⟨Z722,(R (R Z4114 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1592 93),Z5221,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2319 109),Z6282,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z7537,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z4627 u103 103),Z1105,Z1105⟩,⟨Z1849,(R Z5569 u124 124),Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z6588,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3730,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1336,(R (R Z4970 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2001,Z5875,Z2001,Z2001⟩,⟨(R u120 Z2771 120),Z6840,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z495,(R (R Z4051 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1485 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2210,Z6116,Z2210,Z2210⟩,⟨(R Z2993 u124 124),Z7257,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4188,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5261,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2364 109),Z6382,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 Z3242 128),Z7582,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1149 24),Z4730,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1866,(R Z5699 u124 124),Z1866,Z1866⟩,⟨(R u49 Z2576 49),Z6630,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z298,Z3771,Z298,Z298⟩,⟨Z1359,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1359,Z1359⟩,⟨(R u120 (R u72 Z2075 72) 120),Z5988,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨Z2806,Z6946,Z2806,Z2806⟩⟩,⟨⟨Z531,(R (R Z4072 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1501 29),(R Z5094 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2242,Z6156,Z2242,Z2242⟩,⟨Z3023,Z7373,Z3023,Z3023⟩⟩,⟨⟨(R Z930 u84 84),Z4333,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1756,(R Z5423 u103 103),Z1756,Z1756⟩,⟨(R u109 Z2420 109),Z6424,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3319,Z7707,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),(R (R Z4920 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1940,(R Z5753 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3824,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1396,(R (R Z5005 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7039,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z618,(R (R (R Z4091 u12 12) u76 76) u103 103),Z618,Z618⟩,⟨(R u93 Z1535 93),Z5148,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2279,Z6238,Z2279,Z2279⟩,⟨Z3056,Z7516,Z3056,Z3056⟩⟩,⟨⟨(R u20 Z991 20),Z4395,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1800,Z5474,Z1800,Z1800⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6510,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3353,Z7745,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3452,Z7804,(R u1 Z11 1)⟩,⟨Z1042,(R Z4577 u124 124),Z1042,Z1042⟩,⟨Z1830,(R Z5539 u124 124),Z1830,Z1830⟩,⟨(R u113 Z2514 113),Z6560,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3704,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R (R Z4957 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1981,(R (R Z5829 u103 103) u124 124),Z1981,Z1981⟩,⟨Z2743,Z6808,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,(R (R Z5028 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2185,Z6076,Z2185,Z2185⟩,⟨Z2959,Z7141,Z2959,Z2959⟩⟩,⟨⟨Z750,(R (R Z4119 u12 12) u76 76),Z750,Z750⟩,⟨Z1606,Z5225,Z1606,Z1606⟩,⟨(R u109 Z2323 109),Z6360,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7542,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R Z4643 u103 103),Z1127,Z1127⟩,⟨Z1853,Z5608,Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6602,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3737,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1345,(R (R Z4974 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2041,Z5956,Z2041,Z2041⟩,⟨(R u120 Z2775 120),Z6849,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z505,(R (R Z4056 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1489 93),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2224,Z6130,Z2224,Z2224⟩,⟨Z2999,Z7309,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4212,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5271,Z1712,Z1712⟩,⟨(R u45 Z2384 45),Z6392,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7598,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1155 24),(R (R Z4907 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1870,(R Z5725 u103 103),Z1870,Z1870⟩,⟨(R u49 Z2586 49),Z6640,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z317,Z3794,Z317,Z317⟩,⟨Z1369,(R (R Z4992 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u45 Z2089 45),Z5996,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2817 120),Z6951,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z551,(R (R Z4077 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1505 29),Z5100,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2247,Z6180,Z2247,Z2247⟩,⟨Z3041,Z7492,Z3041,Z3041⟩⟩,⟨⟨Z934,(R Z4340 u103 103),Z934,Z934⟩,⟨Z1762,Z5441,Z1762,Z1762⟩,⟨Z2435,Z6432,Z2435,Z2435⟩,⟨Z3325,Z7714,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,(R (R Z4925 u12 12) u76 76),Z1200,Z1200⟩,⟨(R Z1948 u46 46),(R Z5761 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2626,Z6682,Z2626,Z2626⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3847,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1407,(R (R Z5010 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7082,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4096 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5171 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6254,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3066,Z7523,Z3066,Z3066⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z4414,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R Z1813 u103 103),Z5479,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2492 49),Z6518,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3375,Z7756,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z7821,(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z4591 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z5545,Z1834,Z1834⟩,⟨(R u113 Z2519 113),Z6572,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,(R (R Z4961 u12 12) u76 76),Z1322,Z1322⟩,⟨Z1987,Z5845,Z1987,Z1987⟩,⟨(R Z2755 u56 56),Z6812,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R (R Z5033 u12 12) u76 76) u103 103) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2189,Z6084,Z2189,Z2189⟩,⟨Z2970,Z7202,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z759 80),Z4134,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u128 Z1645 128),Z5233,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u109 Z2328 109),Z6366,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,Z7547,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,Z4668,Z1140,Z1140⟩,⟨Z1857,Z5642,Z1857,Z1857⟩,⟨(R u113 Z2552 113),Z6610,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3758,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1350,(R (R Z4979 u12 12) u76 76),Z1350,Z1350⟩,⟨(R (R Z2055 u8 8) u56 56),Z5964,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2780,Z6859,Z2780,Z2780⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4064 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1493 93),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2232,Z6138,Z2232,Z2232⟩,⟨Z3005,Z7313,Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4244 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R Z5290 u103 103),Z1734,Z1734⟩,⟨(R u45 Z2394 45),Z6408,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z7614,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,(R (R Z4911 u12 12) u76 76),Z1164,Z1164⟩,⟨(R u109 Z1905 109),(R Z5731 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z6654,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3811,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1381,(R (R Z4996 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2107,Z6004,Z2107,Z2107⟩,⟨Z2831,Z6957,Z2831,Z2831⟩⟩,⟨⟨Z557,(R (R Z4081 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1509 29),(R Z5112 u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2254,Z6202,Z2254,Z2254⟩,⟨Z3045,Z7496,Z3045,Z3045⟩⟩,⟨⟨Z980,Z4368,Z980,Z980⟩,⟨Z1782,(R Z5456 u103 103),Z1782,Z1782⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6442,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3331,Z7721,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1963,Z5774,Z1963,Z1963⟩,⟨(R u120 Z2666 120),Z6704,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u72 Z392 72),Z3854,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1411,(R (R Z5014 u12 12) u76 76),Z1411,Z1411⟩,⟨(R Z2159 u46 46),Z6048,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u49 Z2902 49),Z7087,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z688,(R (R Z4101 u12 12) u76 76),Z688,Z688⟩,⟨(R u29 Z1566 29),Z5211,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2305 45),Z6264,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3074 u64 64),Z7528,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u20 Z999 20),(R Z4483 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1818,(R Z5486 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2498 49),Z6534,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3385,Z7770,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z7840,(R u65 Z23 65)⟩,⟨Z1095,Z4615,Z1095,Z1095⟩,⟨Z1838,(R Z5559 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z255,Z3722,Z255,Z255⟩,⟨Z1330,(R (R Z4966 u12 12) u76 76),Z1330,Z1330⟩,⟨Z1995,Z5856,Z1995,Z1995⟩,⟨(R u120 Z2763 120),Z6832,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z478,Z3886,Z478,Z478⟩,⟨(R u29 Z1475 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2199,Z6096,Z2199,Z2199⟩,⟨Z2989,Z7211,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z806 80),Z4168,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5250 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2360 109),Z6372,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3233 u64 64),Z7555,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),Z4692,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1861,Z5662,Z1861,Z1861⟩,⟨(R u113 Z2556 113),Z6618,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3764,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1355,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1355,Z1355⟩,⟨(R u72 Z2069 72),Z5976,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2802,Z6876,Z2802,Z2802⟩⟩,⟨⟨Z524,(R (R Z4068 u12 12) u76 76),Z524,Z524⟩,⟨(R u93 Z1497 93),Z5064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2238,Z6148,Z2238,Z2238⟩,⟨Z3016,Z7346,Z3016,Z3016⟩⟩,⟨⟨(R u20 Z894 20),Z4316,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1749,(R Z5311 u124 124),Z1749,Z1749⟩,⟨(R u45 Z2398 45),Z6416,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R u120 Z3310 120) 128),Z7698,(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,(R (R Z4915 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1930,(R Z5740 u124 124),Z1930,Z1930⟩,⟨(R u113 Z2604 113),Z6662,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3818,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1391,(R (R Z5001 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u109 Z2121 109),Z6012,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2869 120),Z7009,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4085 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),Z5136,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2267 u12 12),Z6212,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3049 u124 124),Z7512,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z985 u84 84),Z4386,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1788,(R Z5465 u103 103),Z1788,Z1788⟩,⟨(R u80 Z2474 80),Z6500,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3339,Z7734,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1278,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1278,Z1278⟩,⟨Z1971,Z5781,Z1971,Z1971⟩,⟨(R u49 Z2693 49),Z6795,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨Z1417,(R (R Z5019 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2176,Z6060,Z2176,Z2176⟩,⟨(R u113 Z2933 113),Z7091,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4110 u12 12) u76 76) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),Z5216,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2315 109),Z6274,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7533,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u20 Z1003 20),Z4512,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨(R u113 Z2506 113),Z6542,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3417,Z7774,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,Z7798,(R u1 Z5 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4553,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1827,Z5527,Z1827,Z1827⟩,⟨(R u113 Z2511 113),Z6552,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3696,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1293 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,(R Z5817 u103 103),Z1976,Z1976⟩,⟨Z2731,Z6800,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z421 1),Z3874,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1426,(R (R Z5024 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2182,Z6070,Z2182,Z2182⟩,⟨Z2952,Z7120,Z2952,Z2952⟩⟩,⟨⟨Z724,(R (R Z4115 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1593 93),Z5222,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2320 109),Z6350,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3176,Z7539,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1107 24),(R Z4628 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1850,(R Z5578 u124 124),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6592,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3732,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1337,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1337,Z1337⟩,⟨Z2030,Z5919,Z2030,Z2030⟩,⟨(R u120 Z2772 120),Z6841,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z502,(R (R Z4052 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1486 93),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2214,Z6118,Z2214,Z2214⟩,⟨(R Z2994 u124 124),Z7268,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4194,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5262,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2365 109),Z6384,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3243 128),Z7589,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1151 24),Z4732,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1867,Z5701,Z1867,Z1867⟩,⟨(R u49 Z2577 49),Z6632,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨Z1360,(R (R Z4989 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u120 (R u72 Z2076 72) 120),Z5990,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨Z2807,Z6948,Z2807,Z2807⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4073 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1502 29),Z5096,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2243,Z6160,Z2243,Z2243⟩,⟨Z3024,Z7390,Z3024,Z3024⟩⟩,⟨⟨(R Z931 u84 84),Z4334,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1759,Z5425,Z1759,Z1759⟩,⟨(R u109 Z2421 109),Z6426,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3320,Z7709,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),(R (R Z4922 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,Z5754,Z1943,Z1943⟩,⟨(R u113 Z2615 113),Z6676,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3825,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1400,(R (R Z5006 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2145,Z6022,Z2145,Z2145⟩,⟨(R u120 Z2878 120),Z7042,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),Z5151,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2290 u76 76),Z6242,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3060,Z7517,Z3060,Z3060⟩⟩,⟨⟨(R u20 Z992 20),Z4396,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1801,Z5475,Z1801,Z1801⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6512,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3359,Z7748,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,Z7805,(R u1 Z12 1)⟩,⟨(R u29 Z1044 29),Z4583,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5541,Z1831,Z1831⟩,⟨(R u113 Z2515 113),Z6564,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3706,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1310,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1310,Z1310⟩,⟨Z1983,(R (R Z5836 u103 103) u124 124),Z1983,Z1983⟩,⟨Z2751,Z6809,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z5029 u12 12) u76 76) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2186,Z6078,Z2186,Z2186⟩,⟨Z2962,Z7145,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4120 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5227 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3195 128),Z7543,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R Z4644 u103 103),Z1128,Z1128⟩,⟨Z1854,Z5610,Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z6604,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3739,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1347,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1347,Z1347⟩,⟨(R Z2051 u56 56),Z5958,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2776 120),Z6850,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4061 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2225,Z6132,Z2225,Z2225⟩,⟨Z3000,Z7310,Z3000,Z3000⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4220,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,Z5283,Z1729,Z1729⟩,⟨(R u45 Z2385 45),Z6394,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3293 128),Z7605,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1158 24),(R (R Z4908 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1871,(R Z5726 u103 103),Z1871,Z1871⟩,⟨(R u49 Z2587 49),Z6644,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z318,Z3797,Z318,Z318⟩,⟨Z1370,(R (R Z4993 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u45 Z2090 45),Z5998,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2818 120),Z6952,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z554,(R (R Z4078 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1506 29),Z5102,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2248,Z6182,Z2248,Z2248⟩,⟨Z3042,Z7493,Z3042,Z3042⟩⟩,⟨⟨Z936,Z4352,Z936,Z936⟩,⟨Z1763,Z5453,Z1763,Z1763⟩,⟨Z2440,Z6434,Z2440,Z2440⟩,⟨Z3326,Z7715,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R Z4926 u12 12) u76 76),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1956,(R Z5762 u103 103),Z1956,Z1956⟩,⟨Z2628,Z6684,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z386 72),Z3848,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1408,(R (R Z5011 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2152,Z6045,Z2152,Z2152⟩,⟨Z2893,Z7084,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4097 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5180 u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6256,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3067,Z7524,Z3067,Z3067⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z4416,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z1814 u103 103),Z5480,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2494 49),Z6520,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3378,Z7760,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,Z7825,(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z4592 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z5550,Z1835,Z1835⟩,⟨(R u113 Z2521 113),Z6574,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1323,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1323,Z1323⟩,⟨Z1989,(R Z5851 u124 124),Z1989,Z1989⟩,⟨(R Z2756 u56 56),Z6815,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z465,Z3883,Z465,Z465⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z5034 u12 12) u76 76) u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2191,Z6086,Z2191,Z2191⟩,⟨Z2978,Z7205,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z760 80),Z4148,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5234,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2356 109),Z6367,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3228,Z7548,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),(R Z4684 u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,(R Z5644 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z6612,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3759,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1352,(R (R Z4980 u12 12) u76 76),Z1352,Z1352⟩,⟨(R (R Z2056 u8 8) u56 56),Z5966,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2785,Z6863,Z2785,Z2785⟩⟩,⟨⟨Z510,(R (R Z4065 u12 12) u76 76),Z510,Z510⟩,⟨(R u93 Z1494 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2235,Z6140,Z2235,Z2235⟩,⟨Z3006,Z7314,Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4248,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5301,Z1735,Z1735⟩,⟨(R u45 Z2395 45),Z6410,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3300 128),Z7625,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨Z1165,(R (R Z4912 u12 12) u76 76),Z1165,Z1165⟩,⟨(R u109 Z1906 109),Z5732,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z6656,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3813,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1382,(R (R Z4997 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z6006,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2839 u103 103),Z6987,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z558,(R (R Z4082 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1510 29),Z5113,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2256,Z6204,Z2256,Z2256⟩,⟨(R Z3046 u124 124),Z7497,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z981,Z4378,Z981,Z981⟩,⟨Z1783,Z5458,Z1783,Z1783⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6444,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3333,Z7725,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R Z4930 u12 12) u76 76),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z1967,(R Z5776 u124 124),Z1967,Z1967⟩,⟨(R (R Z2678 u84 84) u124 124),Z6735,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3855,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1412,(R (R Z5015 u12 12) u76 76),Z1412,Z1412⟩,⟨(R Z2162 u46 46),Z6050,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u49 Z2907 49),Z7088,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4103 u12 12) u76 76),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1567 29),Z5213,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6268,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3105,Z7529,Z3105,Z3105⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z4492,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1819,Z5489,Z1819,Z1819⟩,⟨(R u49 Z2499 49),Z6536,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3390,Z7771,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,Z7844,(R u65 Z24 65)⟩,⟨(R u24 Z1096 24),Z4620,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1846,(R Z5560 u103 103),Z1846,Z1846⟩,⟨(R u49 Z2525 49),Z6582,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z256,Z3725,Z256,Z256⟩,⟨Z1331,(R (R Z4967 u12 12) u76 76),Z1331,Z1331⟩,⟨Z1996,Z5862,Z1996,Z1996⟩,⟨(R u120 Z2764 120),Z6833,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z3898 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1477 29),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2203,Z6106,Z2203,Z2203⟩,⟨Z2990,Z7239,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4180 u124 124),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5253,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2361 109),Z6376,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3234 u64 64),Z7559,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,(R Z4723 u124 124),Z1146,Z1146⟩,⟨Z1862,(R Z5682 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z6620,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3765,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1356,(R (R Z4984 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u72 Z2071 72),Z5978,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2803,Z6887,Z2803,Z2803⟩⟩,⟨⟨Z525,(R (R Z4069 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1498 93),(R Z5065 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2239,Z6150,Z2239,Z2239⟩,⟨Z3018,Z7351,Z3018,Z3018⟩⟩,⟨⟨Z908,Z4318,Z908,Z908⟩,⟨Z1750,Z5312,Z1750,Z1750⟩,⟨(R u109 Z2409 109),Z6418,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7703,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1192,(R (R Z4916 u12 12) u76 76),Z1192,Z1192⟩,⟨Z1934,Z5741,Z1934,Z1934⟩,⟨(R u113 Z2605 113),Z6664,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3820,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1392,(R (R Z5002 u12 12) u76 76),Z1392,Z1392⟩,⟨(R u109 Z2122 109),Z6014,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7011,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4087 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),Z5137,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2269,Z6214,Z2269,Z2269⟩,⟨(R Z3050 u124 124),Z7513,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z986 u84 84),Z4388,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,Z5466,Z1789,Z1789⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6502,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3341,Z7735,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,(R Z5786 u124 124),Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z6796,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1418 20),(R (R Z5020 u12 12) u76 76),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2177,Z6062,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z7092,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4111 u12 12) u76 76) u124 124),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1581 93),Z5217,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2316 109),Z6276,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7534,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z1004 20),Z4520,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1823,(R Z5518 u124 124),Z1823,Z1823⟩,⟨(R u113 Z2507 113),Z6544,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3418,Z7776,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3430,Z7799,(R u1 Z6 1)⟩,⟨(R u20 Z1009 20),Z4556,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1828,(R Z5529 u124 124),Z1828,Z1828⟩,⟨(R u113 Z2512 113),Z6554,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3697,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1299 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1978,(R Z5818 u103 103),Z1978,Z1978⟩,⟨Z2734,Z6803,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1428 20),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2183,Z6072,Z2183,Z2183⟩,⟨Z2953,Z7124,Z2953,Z2953⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4116 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),Z5223,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2321 109),Z6352,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u64 64),Z7540,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1108 24),(R (R Z4639 u103 103) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1851,Z5597,Z1851,Z1851⟩,⟨(R u49 Z2530 49),Z6594,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3733,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1341,(R (R Z4972 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2032,Z5922,Z2032,Z2032⟩,⟨(R u120 Z2773 120),Z6842,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z503,(R (R Z4054 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1487 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2222,Z6120,Z2222,Z2222⟩,⟨(R Z2996 u124 124),Z7285,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4196,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5265 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2382,Z6386,Z2382,Z2382⟩,⟨(R u128 Z3245 128),Z7591,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1152 24),(R (R Z4904 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1868,Z5711,Z1868,Z1868⟩,⟨(R u49 Z2578 49),Z6634,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z314,Z3774,Z314,Z314⟩,⟨Z1363,(R (R Z4990 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨(R Z2810 u56 56),Z6949,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4075 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1503 29),Z5097,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2244,Z6164,Z2244,Z2244⟩,⟨Z3037,Z7490,Z3037,Z3037⟩⟩,⟨⟨(R Z932 u84 84),Z4336,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1760,Z5426,Z1760,Z1760⟩,⟨(R u109 Z2424 109),Z6428,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3321,Z7710,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),(R (R Z4923 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1945 u46 46),Z5756,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2616 113),Z6678,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3830,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1405,(R (R Z5007 u12 12) u76 76),Z1405,Z1405⟩,⟨Z2146,Z6024,Z2146,Z2146⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7045,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4093 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z5155,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6244,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3061,Z7518,Z3061,Z3061⟩⟩,⟨⟨(R u20 Z993 20),(R Z4410 u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1811,Z5476,Z1811,Z1811⟩,⟨(R u49 Z2490 49),Z6514,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3372,Z7749,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,Z7810,(R u1 Z15 1)⟩,⟨(R u93 Z1070 93),Z4584,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,(R Z5543 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2516 113),Z6569,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3708,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1311,(R (R Z4959 u12 12) u76 76),Z1311,Z1311⟩,⟨Z1984,(R Z5837 u103 103),Z1984,Z1984⟩,⟨Z2752,Z6810,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5030 u12 12) u76 76) u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2187,Z6080,Z2187,Z2187⟩,⟨Z2965,Z7154,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z756 80),Z4124,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u128 Z1639 128),Z5230,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2325 109),Z6364,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3196 128),Z7544,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z35,Z35⟩,⟨Z1138,(R Z4648 u103 103),Z1138,Z1138⟩,⟨Z1855,(R Z5631 u103 103),Z1855,Z1855⟩,⟨(R u113 Z2550 113),Z6606,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z282,Z3741,Z282,Z282⟩,⟨Z1348,(R (R Z4977 u12 12) u76 76),Z1348,Z1348⟩,⟨(R (R Z2053 u8 8) u56 56),Z5960,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2777,Z6856,Z2777,Z2777⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4062 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2229,Z6134,Z2229,Z2229⟩,⟨Z3002,Z7311,Z3002,Z3002⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4224 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,(R Z5287 u103 103),Z1730,Z1730⟩,⟨(R u45 Z2386 45),Z6396,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3294 128),Z7606,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1160,(R (R Z4909 u12 12) u76 76),Z1160,Z1160⟩,⟨(R u45 Z1873 45),(R (R Z5729 u103 103) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2588 49),Z6646,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3799,Z320,Z320⟩,⟨Z1376,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1376,Z1376⟩,⟨(R u45 Z2095 45),Z6000,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2820 120),Z6953,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z555,(R (R Z4079 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1507 29),(R Z5107 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2250,Z6184,Z2250,Z2250⟩,⟨Z3043,Z7494,Z3043,Z3043⟩⟩,⟨⟨Z962,(R Z4360 u124 124),Z962,Z962⟩,⟨Z1765,Z5454,Z1765,Z1765⟩,⟨(R (R Z2456 u46 46) u64 64),Z6436,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3327,Z7716,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1203 24),(R (R Z4927 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1957,(R Z5771 u124 124),Z1957,Z1957⟩,⟨(R Z2649 u56 56),Z6692,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3850,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1409,(R (R Z5012 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2156,Z6046,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z7085,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4099 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5192,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2302 45),Z6258,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3068,Z7525,Z3068,Z3068⟩⟩,⟨⟨(R u20 Z997 20),Z4466,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1815,(R Z5482 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2495 49),Z6524,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3382,Z7761,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z7830,(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z4600,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,(R Z5551 u103 103),Z1836,Z1836⟩,⟨Z2522,Z6576,Z2522,Z2522⟩⟩,⟨⟨Z244,Z3718,Z244,Z244⟩,⟨Z1327,(R (R Z4964 u12 12) u76 76),Z1327,Z1327⟩,⟨Z1990,Z5852,Z1990,Z1990⟩,⟨(R Z2757 u56 56),Z6830,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z466,Z3884,Z466,Z466⟩,⟨(R u29 Z1468 29),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2197,Z6088,Z2197,Z2197⟩,⟨Z2979,Z7206,Z2979,Z2979⟩⟩,⟨⟨Z776,Z4152,Z776,Z776⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5246,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2357 109),Z6368,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3229,Z7550,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),Z4687,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1859,Z5645,Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z6614,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3762,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1353,(R (R Z4981 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2067,Z5968,Z2067,Z2067⟩,⟨Z2787,Z6864,Z2787,Z2787⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4066 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1495 93),Z5058,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2236,Z6144,Z2236,Z2236⟩,⟨Z3009,Z7344,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4313,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5302,Z1736,Z1736⟩,⟨(R u45 Z2396 45),Z6412,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 (R u120 Z3304 120) 128),Z7689,(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1167,Z1167⟩,⟨(R Z1920 u103 103),(R Z5735 u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2602 113),Z6658,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3816,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1383,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z6008,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2867 120),Z6994,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4083 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1527 93),(R Z5119 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2259,Z6208,Z2259,Z2259⟩,⟨(R Z3047 u124 124),Z7498,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z983 u84 84),Z4380,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1786,Z5462,Z1786,Z1786⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6494,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3335,Z7730,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R (R Z4931 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1968,Z5777,Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z6740,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3856,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1413,(R (R Z5016 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2170,Z6052,Z2170,Z2170⟩,⟨(R u113 Z2921 113),Z7089,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4104 u12 12) u76 76),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1568 29),(R Z5214 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2313 109),Z6270,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7531,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R Z4504 u124 124),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1820,Z5498,Z1820,Z1820⟩,⟨(R u49 Z2503 49),Z6538,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3412,Z7772,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7846,(R u65 Z25 65)⟩,⟨(R u24 Z1098 24),(R Z4623 u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1847,(R (R Z5563 u103 103) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2526 49),Z6584,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z265,Z3726,Z265,Z265⟩,⟨Z1333,(R (R Z4968 u12 12) u76 76),Z1333,Z1333⟩,⟨Z1998,(R Z5866 u124 124),Z1998,Z1998⟩,⟨Z2768,Z6837,Z2768,Z2768⟩⟩,⟨⟨Z491,Z3946,Z491,Z491⟩,⟨(R u29 Z1483 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2205,Z6108,Z2205,Z2205⟩,⟨Z2991,Z7240,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4184,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5256,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2362 109),Z6378,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3235 u64 64),Z7562,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),(R Z4724 u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1864,(R Z5686 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z6622,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z3767,Z292,Z292⟩,⟨Z1357,(R (R Z4985 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u120 (R u72 Z2072 72) 120),Z5980,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨Z2804,Z6918,Z2804,Z2804⟩⟩,⟨⟨Z529,(R (R Z4070 u12 12) u76 76),Z529,Z529⟩,⟨(R u93 Z1499 93),Z5072,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2240,Z6152,Z2240,Z2240⟩,⟨Z3021,Z7362,Z3021,Z3021⟩⟩,⟨⟨Z926,Z4320,Z926,Z926⟩,⟨Z1751,Z5421,Z1751,Z1751⟩,⟨(R u109 Z2411 109),Z6420,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3317,Z7705,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,(R (R (R Z4918 u12 12) u76 76) u124 124),Z1193,Z1193⟩,⟨Z1936,Z5742,Z1936,Z1936⟩,⟨(R u113 Z2612 113),Z6666,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3821,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1394,(R (R Z5003 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u109 Z2128 109),Z6016,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2872 120),Z7017,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4088 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1533 93),Z5142,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2270,Z6216,Z2270,Z2270⟩,⟨Z3054,Z7514,Z3054,Z3054⟩⟩,⟨⟨Z988,(R Z4390 u103 103),Z988,Z988⟩,⟨Z1791,(R Z5470 u124 124),Z1791,Z1791⟩,⟨(R u128 Z2478 128),Z6504,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3351,Z7741,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3691,Z139,Z139⟩,⟨(R u93 Z1286 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,(R Z5787 u124 124),Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z6797,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1420,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1420,Z1420⟩,⟨Z2178,Z6064,Z2178,Z2178⟩,⟨Z2942,Z7093,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1590 93),(R Z5219 u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2317 109),Z6278,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7535,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4523 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1824,Z5521,Z1824,Z1824⟩,⟨(R u113 Z2508 113),Z6546,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3420,Z7778,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33491 ok33491)
