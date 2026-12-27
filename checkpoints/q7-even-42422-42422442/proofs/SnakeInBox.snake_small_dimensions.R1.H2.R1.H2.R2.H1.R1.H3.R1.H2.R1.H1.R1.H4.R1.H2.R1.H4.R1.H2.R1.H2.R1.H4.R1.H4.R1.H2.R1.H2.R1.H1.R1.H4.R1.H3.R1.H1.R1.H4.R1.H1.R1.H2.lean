import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s27370 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 819744752043212816) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 7527055295275178770462) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 891802894427799588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 101166076067876) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122371432581) (lf 11543273516) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957880799342247591950) (lf 9371810775139363586092) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 639585917098639368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880247) (lf 7969741127546529169444) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389090457605750796) (lf 17047249022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93696104730989123407855638) (lf 7896125296833490157620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287234073) (lf 9076770936559321677832) (lf 53332287234073) (lf 53332287234073)) (node (lf 3408145) (lf 8560262128882793775160) (lf 3408145) (lf 3408145))) (node (node (lf 31337759285257) (lf 86871619387416) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 1044920334828765192) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095056) (lf 8781478919489890746382) (lf 123709958095056) (lf 123709958095056)) (lf 3408207))) (node (node (node (lf 1597579) (lf 734173610880778264) (lf 1597579) (lf 1597579)) (node (lf 7046897701) (lf 100066161770526) (lf 7046897701) (lf 7046897701)) (node (lf 57729259986953) (lf 1071947981182058534) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941677) (lf 13288128560) (lf 1941677) (lf 1941677))) (node (node (lf 5167521805) (lf 819754099167117364) (lf 5167521805) (lf 5167521805)) (node (lf 35737416622125) (lf 7379508373079091216430) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436448785) (lf 91268592222216) (lf 5436448785) (lf 5436448785)) (node (lf 16577667257) (lf 8560181053094384680996) (lf 16577667257) (lf 16577667257))) (node (node (lf 14161207443) (lf 86871082516496) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 112162400469046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 675616913140924428) (lf 1810643) (lf 1810643)) (node (lf 3440927) (lf 8560226107782356140102) (lf 3440927) (lf 3440927))) (node (node (lf 972861642219094152) (lf 7527055291976643887128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8523341855) (lf 738675560569667598) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 107762072190996) (lf 1892515) (lf 1892515)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 1008895936929988632) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 117658348077086) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906183) (lf 1044936279022436408) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927441) (lf 108864805060676) (lf 16040927441) (lf 16040927441))) (node (node (lf 1171471) (lf 1144014371850010678) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 8265006131814288850990) (lf 16308953267) (lf 16308953267)) (node (lf 15101206673) (lf 738665114269679624) (lf 15101206673) (lf 15101206673)) (node (lf 16376365244) (lf 882796795020214310) (lf 16376365244) (lf 16376365244))) (node (node (lf 30238650343447) (lf 7084360451406527102992) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526455) (lf 8265060184905422045248) (lf 12953526455) (lf 12953526455)) (node (lf 1810637) (lf 891789696731316236) (lf 1810637) (lf 1810637)) (lf 3375413)) (node (node (lf 10551960982613777367054) (lf 8264961083723387158552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11806492703664705601584) (lf 891797948303196180) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15638241445) (lf 7674674278363839266836) (lf 15638241445) (lf 15638241445)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 7527082324569524437036) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 108860242092102) (lf 13758980235) (lf 13758980235)) (node (lf 1675403390463279156) (lf 127557845188696) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 783713206245908618) (lf 963880284506996808) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103916265447589) (lf 7527091336166825705524) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 7305739390291907379208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 936857579513495600) (lf 3162371) (lf 3162371))) (node (node (lf 100615985488007) (lf 7527172381168909221904) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 123158993305676) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 91268994875406) (lf 14967038111) (lf 14967038111)) (lf 3440961)) (node (node (lf 88255274414894044026257412) (lf 8265105198911463276568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 1007664) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 108861718052886) (lf 15638257831) (lf 15638257831)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900809545336029200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 9371729702649489375262) (lf 2617548809) (lf 2617548809)) (node (lf 8486466154191170060422) (lf 1071946881670430756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 127554355527716) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 810743601377476654) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403384971431) (lf 8265042159511796252716) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449747527) (lf 6789068426640514777096) (lf 7449747527) (lf 7449747527)) (node (lf 16577781975) (lf 828752495148138532) (lf 16577781975) (lf 16577781975))) (node (node (lf 114908697059465) (lf 6346364587667236257808) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669491) (lf 123157382692916) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384969) (lf 1071931486695702536) (lf 14564384969) (lf 14564384969)) (node (lf 3211543) (lf 8560181070686570725444) (lf 3211543) (lf 3211543))) (node (node (lf 10330428896601853558792) (lf 6420241640352802766872) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548469) (lf 698136016963354636) (lf 1548469) (lf 1548469)) (node (lf 942181) (lf 675621311187435540) (lf 942181) (lf 942181)) (lf 3359063))) (node (node (node (lf 872488965) (lf 783709901133471768) (lf 872488965) (lf 872488965)) (node (lf 7046832137) (lf 7379562407478526738462) (lf 7046832137) (lf 7046832137)) (node (lf 57730333745221) (lf 108862053597232) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906480301) (lf 15838576688) (lf 15906480301) (lf 15906480301))) (node (node (lf 95117487743115) (lf 918841538447507508) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416622097) (lf 8264952088618760306734) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395977) (lf 108860778528776) (lf 53331750395977) (lf 53331750395977)) (node (lf 15638143161) (lf 972867688056160292) (lf 15638143161) (lf 15638143161))) (node (node (lf 3556941843) (lf 7084324422609508073488) (lf 3556941843) (lf 3556941843)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 101164465455116) (lf 1827019) (lf 1827019)) (node (lf 3309861) (lf 8560262136579375169606) (lf 3309861) (lf 3309861))) (node (node (lf 1302683) (lf 6715425574329711493144) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 882790748645785614) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 127553281785876) (lf 1990819) (lf 1990819)) (lf 3473761))) (node (node (node (lf 13221666949) (lf 783715955963707422) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 9371909846634584522782) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 891820486613844036) (lf 128106595131529) (lf 128106595131529)) (node (lf 130857723298000) (lf 135253084520516) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 25840603750407) (lf 918841539252813888) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638579237) (lf 8265042160611307880494) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 7674593206973476683784) (lf 14430134419) (lf 14430134419)) (node (lf 70927023792239) (lf 972868787567788070) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 84023517546404981246148614) (lf 9371756716550672252944) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 139650862661696) (lf 12416622745) (lf 12416622745)) (node (lf 8523620447) (lf 1107962482066325516) (lf 8523620447) (lf 8523620447)) (lf 3359031)) (node (node (lf 999903581552459918) (lf 105563317338136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 10403102742) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 7969876226739257507860) (lf 16443547845) (lf 16443547845)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 963877533244899358) (lf 11208351879) (lf 11208351879)) (node (lf 1062944631225090188) (lf 9371756731943835041836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 1044953871208480856) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 135255500439656) (lf 2007269) (lf 2007269))) (node (node (lf 9346855575561) (lf 13691543628) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 9371765743541136310324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 7305793433487435923464) (lf 122610110881943) (lf 122610110881943)) (node (lf 3285391) (lf 972891874627551280) (lf 3285391) (lf 3285391))) (node (node (lf 7895918115861830975622) (lf 8265060158517142978576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 139652339056726) (lf 1564827) (lf 1564827)) (node (lf 70925010313297) (lf 114358739402766) (lf 70925010313297) (lf 70925010313297)) (lf 3547567)) (node (node (lf 810742502000967812) (lf 6715389548831227346974) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953832472922519257092) (lf 13959913552) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781959) (lf 135249997512726) (lf 16577781959) (lf 16577781959)) (lf 3244417)))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 1335429) (lf 1335429)) (node (lf 7046832167) (lf 7527082316872943042590) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964805) (lf 91267719888934) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639370194458083372) (lf 11140464678) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 900803498022609028) (lf 900815587818102830) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131403384938639) (lf 8265060173910305767468) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054918) (lf 8559955857719852957704) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 140204310323383) (lf 1071946878650023972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 936828446616682632) (lf 7526956208386795044880) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669463) (lf 9371954894725486215220) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564270233) (lf 81373255860236) (lf 14564270233) (lf 14564270233)) (node (lf 3375389) (lf 7969930296323065118788) (lf 3375389) (lf 3375389))) (node (node (lf 84122774184073) (lf 7379472332187444281368) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 85221546786828) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 8559964871516177481748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277145))) (node (node (node (lf 2483134469) (lf 878307490654584856) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 8265006123018195828766) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 127553751547952) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718443) (lf 1048624) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552868493) (lf 1144013272338382900) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477585) (lf 7527091332868290822190) (lf 4362477585) (lf 4362477585)) (node (lf 14027432137) (lf 134149546344456) (lf 14027432137) (lf 14027432137)) (node (lf 1108019664322756792) (lf 972868784883105830) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 99516071190661) (lf 8264916043329066860560) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 9371909859828724056118) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 130851279847436) (lf 1663131) (lf 1663131)) (node (lf 3457325) (lf 8707836094666878156880) (lf 3457325) (lf 3457325))) (node (node (lf 156136825651220) (lf 98966247473176) (lf 156136825651220) (lf 156136825651220)) (node (lf 12819226783) (lf 1044920335231418382) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 6789140490831622602772) (lf 7852630117) (lf 7852630117)) (lf 3195235))) (node (node (node (lf 1006706695) (lf 878300893987373086) (lf 1006706695) (lf 1006706695)) (node (lf 90671650296583557193433100) (lf 7084333445201925619756) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668906121) (lf 1071964473856475204) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990771) (lf 127556637229126) (lf 1990771) (lf 1990771))) (node (node (lf 87420906365063) (lf 963877535526600768) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 8265060175009817395246) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 828737101985349640) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204243271902) (lf 972878680487821360) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 87421443301511) (lf 100065222246416) (lf 87421443301511) (lf 87421443301511)) (node (lf 499763) (lf 9371864833728054919240) (lf 499763) (lf 499763)) (node (lf 6376054815) (lf 7969876222341210996748) (lf 6376054815) (lf 6376054815)) (lf 3391803)) (node (node (lf 352291) (lf 7896107267041817853976) (lf 352291) (lf 352291)) (node (lf 12953551032) (lf 85222217875478) (lf 12953551032) (lf 12953551032)) (node (lf 7449944167) (lf 8560181044298291658772) (lf 7449944167) (lf 7449944167)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 819749701120606252) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349415) (lf 7896026213243641315372) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 5460866824533992112136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023543) (lf 135255903092846) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898505) (lf 1144026468625399884) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 7896071253637961613364) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 882780302345797640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 118755846455344) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 139647641436176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855787295240175770) (lf 10402988040) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12987084341976450695256) (lf 135249460641806) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3260741)) (node (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 15973179502) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908967) (lf 7305793441184017317910) (lf 1908967) (lf 1908967)) (lf 734173610343907344)))) (node (node (node (node (lf 1335431) (lf 1008895936393117712) (lf 1335431) (lf 1335431)) (node (lf 3825606693) (lf 9371756724247253647390) (lf 3825606693) (lf 3825606693)) (node (lf 57729796874311) (lf 891803993939427366) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941733) (lf 130853024677926) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 11678277678) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 139649520484396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920488879004368910) (lf 7969669054559328321544) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577896665) (lf 7969876235535350530084) (lf 16577896665) (lf 16577896665))) (node (node (lf 1543675923) (lf 6420178585559972954128) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 8265006136212335362102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 7674512144379207122956) (lf 1007709) (lf 1007709)) (node (lf 3490077) (lf 8560262135479863541828) (lf 3490077) (lf 3490077))) (node (node (lf 101715094446217) (lf 9371720692151699734552) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309023) (lf 1044920335097200652) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 90169885884436) (lf 1876131) (lf 1876131)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 10939990040) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 7896107270340352737310) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 10402922544) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718383) (lf 118759604551736) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046280383705464964) (lf 12215148598) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 9371765740242601426990) (lf 12282405043) (lf 12282405043)) (node (lf 14027432081) (lf 738665108900970504) (lf 14027432081) (lf 14027432081)) (node (lf 16443613373) (lf 7674674288259443916838) (lf 16443613373) (lf 16443613373))) (node (node (lf 810731505810817156) (lf 7527055287578597376016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288719541) (lf 7896107289032050409536) (lf 106115288719541) (lf 106115288719541)) (node (lf 794717) (lf 8560027917512914272268) (lf 794717) (lf 794717)) (lf 3457327)) (node (node (lf 1288063580368977934) (lf 7379517368183718068248) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 70922862534705) (lf 9933119508) (lf 70922862534705) (lf 70922862534705)) (node (lf 6778560549) (lf 1071938082557001748) (lf 6778560549) (lf 6778560549)) (lf 3260781))) (node (node (node (lf 1543626759) (lf 878307491057238046) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307602444) (lf 8264925065921484406828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262142083443769480) (lf 1044943975603830854) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577880275) (lf 127557308317776) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911367) (lf 918844288233209928) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 139649654702126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 972852292208689160) (lf 65426915254295) (lf 65426915254295)) (node (lf 1148553160883421374) (lf 936856480001851440) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 118207768879239) (lf 7527136352371890192400) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 8265105225299742343240) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 936825696897597452) (lf 15101321431) (lf 15101321431)) (lf 3522875)) (node (node (lf 1400995) (lf 9371864807339775852568) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 1071941933532561430) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 972858891963138068) (lf 7986798663) (lf 7986798663)) (lf 3383707))) (node (node (node (lf 4899086345) (lf 900827139401121836) (lf 4899086345) (lf 4899086345)) (node (lf 61026184060943) (lf 7527136367765052981292) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629901) (lf 6789032397843495747592) (lf 130306960629901) (lf 130306960629901)) (node (lf 13798700558169410289718) (lf 16509829238) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 44533509398541) (lf 15033172035) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424767508503) (lf 109963242962996) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 891787501600555016) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 7969876246530466807864) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346069) (lf 6641539518842936737816) (lf 48929945346069) (lf 48929945346069)) (node (lf 532541) (lf 828747552714588168) (lf 532541) (lf 532541)) (node (lf 123710025179345) (lf 747675606690611214) (lf 123710025179345) (lf 123710025179345)) (lf 3211591)) (node (node (lf 127005875364007) (lf 6641611579735509680158) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 747687708499165220) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241481) (lf 8560181045397803286550) (lf 15638241481) (lf 15638241481)) (lf 783715955024183312))))) (node (node (node (node (node (lf 548871) (lf 864780748316999696) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 95668115193886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 972867689868099620) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943819) (lf 108862657576996) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187370117) (lf 13087637548) (lf 110511187370117) (lf 110511187370117)) (node (lf 91277957943850287122169870) (lf 7527172396562072010796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 81372987424776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783975) (lf 8560036937906308562980) (lf 17114783975) (lf 17114783975))) (node (node (lf 10035389090457605750792) (lf 1144031964036055126) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104730988573316399126) (lf 8265060178308352278580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549287205854838808) (lf 972852294893371400) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3457297) (lf 972878683172438072) (lf 3457297) (lf 3457297))) (node (node (lf 48929945329673) (lf 7895918115857467949080) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 1071941932593037320) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062288) (lf 972855593428254734) (lf 123709958062288) (lf 123709958062288)) (lf 3440975))) (node (node (node (lf 1335443) (lf 878288798956634136) (lf 1335443) (lf 1335443)) (node (lf 7046733833) (lf 7896026205547059920926) (lf 7046733833) (lf 7046733833)) (node (lf 48933703852101) (lf 1107976778201088038) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906480301) (lf 13959299120) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217707533) (lf 878301994975412276) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189365777) (lf 7527082325669036064814) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510223433) (lf 9127198728) (lf 6510223433) (lf 6510223433)) (node (lf 16443580633) (lf 891802894763343908) (lf 16443580633) (lf 16443580633))) (node (node (lf 7748434236364146507923) (lf 9371657637358869921808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 7896125297933001785398) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 90169349013516) (lf 1810635) (lf 1810635)) (node (lf 3473695) (lf 9002947965552190685254) (lf 3473695) (lf 3473695))) (node (node (lf 972878684850667668) (lf 95667712540696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575607) (lf 747682759824424974) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 108861583835156) (lf 1990891) (lf 1990891)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 1144021517937393688) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 123155906297886) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147913) (lf 1071957876786708536) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709713) (lf 114362363281476) (lf 15906709713) (lf 15906709713))) (node (node (lf 25840603766799) (lf 900825483422752832) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 9371810776238875213870) (lf 16308920467) (lf 16308920467)) (node (lf 1008921229187940496) (lf 747672308155727880) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15839494332) (lf 891803994274971686) (lf 15839494332) (lf 15839494332))) (node (node (lf 47830836387863) (lf 7527082309176361648144) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 9371864829330008408128) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 936825693676109836) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 855771350710796430) (lf 9371765728147973521432) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705568816) (lf 936833944576983060) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443613413) (lf 8560117993903508357140) (lf 16443613413) (lf 16443613413)) (lf 3277173))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 98967589650476) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 1044949473161969744) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2007283) (lf 130856380121176) (lf 2007283) (lf 2007283))) (node (node (lf 783713206245908614) (lf 1008916278633300040) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973625493) (lf 100067638165556) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215052822) (lf 7674674271766769500168) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195139) (lf 972886377069330480) (lf 3195139) (lf 3195139))) (node (node (lf 118208171532423) (lf 109960827043856) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 139651667968076) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 9529851918) (lf 17114587295) (lf 17114587295)) (lf 3473729)) (node (node (lf 99517413499013) (lf 9371909843336049639448) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 12349300792) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 114359276273686) (lf 16577847527) (lf 16577847527)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 900799095143686160) (lf 1106053) (lf 1106053)) (node (lf 7046750245) (lf 6715425577628246376478) (lf 7046750245) (lf 7046750245)) (node (lf 1035945575395639430) (lf 1107975678689460260) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639370194860933164) (lf 129753378816036) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 900799099506311300) (lf 819750800632234030) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384971407) (lf 9371846803936382615596) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436399631) (lf 7231790284410349322248) (lf 5436399631) (lf 5436399631)) (node (lf 16577781943) (lf 891802890870849572) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697043081) (lf 6420151563962208682000) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015777091751) (lf 139650057355316) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384921) (lf 1098953084459974664) (lf 14564384921) (lf 14564384921)) (node (lf 3277079) (lf 9002902928456405270596) (lf 3277079) (lf 3277079))) (node (node (lf 10330573011789929414664) (lf 6641602569237720039448) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548461) (lf 10403020812) (lf 1548461) (lf 1548461)) (node (lf 942183) (lf 7231799298206673846292) (lf 942183) (lf 942183)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 783715955561054232) (lf 2483101701) (lf 2483101701)) (node (lf 7046897673) (lf 7527136360068471586846) (lf 7046897673) (lf 7046897673)) (node (lf 48933166948361) (lf 108859906113584) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 15972810800) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 12080930868) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477613) (lf 9371756733043346669614) (lf 4362477613) (lf 4362477613)) (node (lf 44535388905489) (lf 114358336749576) (lf 44535388905489) (lf 44535388905489)) (node (lf 135256306680024) (lf 8781695104366632828964) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 3556974613) (lf 7379472327789397770256) (lf 3556974613) (lf 3556974613)) (node (lf 4362543159) (lf 123157516910646) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 114358605185036) (lf 1826971) (lf 1826971)) (node (lf 3457321) (lf 972886379753832518) (lf 3457321) (lf 3457321))) (node (node (lf 1269907) (lf 7084360455804573614104) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 891797947900542990) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 129752305074196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 783713201077731358) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 9371954882630858309662) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668971721) (lf 936856485035114564) (lf 128107668971721) (lf 128107668971721)) (node (lf 15973843152) (lf 13154385988) (lf 15973843152) (lf 15973843152))) (node (node (lf 3154370575) (lf 12886237248) (lf 3154370575) (lf 3154370575)) (node (lf 31339638579221) (lf 9371846805035894243374) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 7969741112153366380552) (lf 16309182611) (lf 16309182611)) (node (lf 115457138711704186634616894) (lf 1044926381605847078) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 87421443301523) (lf 7084369458605781860368) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526425) (lf 9371909865326282195008) (lf 12953526425) (lf 12953526425)) (node (lf 6510338079) (lf 7674674273965792755724) (lf 6510338079) (lf 6510338079)) (lf 3408183)) (node (node (lf 8191210140077751713934) (lf 7896071238244798824472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 10067337238) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 8560172037099036901396) (lf 16443547813) (lf 16443547813)) (lf 3309943))) (node (node (node (lf 13355835527) (lf 1144021518340046878) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674252) (lf 7084369473998944649260) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162573) (lf 118755846742104) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007221) (lf 15570305128) (lf 2007221) (lf 2007221))) (node (node (lf 26939175854093) (lf 13690830915) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759956) (lf 7379562419573154644020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 7674728314962298044424) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 1044949469739221040) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551489900690) (lf 9371864802941729341456) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 139653010145376) (lf 1466539) (lf 1466539)) (node (lf 70925010280529) (lf 118756785979406) (lf 70925010280529) (lf 70925010280529)) (lf 3178821)) (node (node (lf 1026919682631049378) (lf 7084324430306089467934) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 14496784472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 10067378198) (lf 16577781927) (lf 16577781927)) (lf 734170311808974864)))) (node (node (node (node (lf 1597573) (lf 9664225296) (lf 1597573) (lf 1597573)) (node (lf 3825524745) (lf 98966650126366) (lf 3825524745) (lf 3825524745)) (node (lf 57729259987013) (lf 828753601303609382) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941739) (lf 101166210285606) (lf 1941739) (lf 1941739))) (node (node (lf 1006739467) (lf 900827139535339566) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 9371864818334892130348) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322848423588385046542) (lf 82472499068936) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 140204310192311) (lf 90168543805476) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 114358941237388) (lf 83572547584016) (lf 114358941237388) (lf 114358941237388)) (node (lf 135801968418967) (lf 7527136373262611120182) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008925627905540248) (lf 6051198665889813790732) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3391773) (lf 8560226106682844512324) (lf 3391773) (lf 3391773))) (node (node (lf 119307280507029) (lf 7527046284777389129752) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592287) (lf 882790748511567884) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 8707538824106122330132) (lf 1892581) (lf 1892581)) (lf 3293529))) (node (node (node (lf 4630618117) (lf 900803493190197272) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 9371810767442782191646) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 130852286480432) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 107764488110136) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835717) (lf 1144021519816441908) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 100067235512366) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 135249057988616) (lf 114912724066449) (lf 114912724066449)) (node (lf 135255501242552) (lf 1044926379994775590) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 810731505810817156) (lf 9371720687753653223440) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542169) (lf 9371954895824997842998) (lf 35737953542169) (lf 35737953542169)) (node (lf 999920077649821850) (lf 135249326424076) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3506477) (lf 972891877311971408) (lf 3506477) (lf 3506477))) (node (node (lf 156136825651212) (lf 7896017195049270280216) (lf 156136825651212) (lf 156136825651212)) (node (lf 17114325167) (lf 1071941932995690510) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 882786895388868628) (lf 7315693637) (lf 7315693637)) (lf 3211625))) (node (node (node (lf 1543577607) (lf 819744752982736926) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307651620) (lf 7527055302971760164908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560262142083443769540) (lf 107760730464324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986913395) (lf 130855172161606) (lf 7986913395) (lf 7986913395))) (node (node (lf 96216999387271) (lf 1008911880586788928) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987297813) (lf 9371864819434403758126) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254355) (lf 882780298319101960) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204243271870) (lf 1044936275599491120) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 100615985504407) (lf 8264961079325340647440) (lf 100615985504407) (lf 100615985504407)) (node (lf 499755) (lf 117661166649416) (lf 499755) (lf 499755)) (node (lf 1040479) (lf 7969930265536739541004) (lf 1040479) (lf 1040479)) (lf 3440955)) (node (node (lf 417827) (lf 9371846792941266337816) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 891797948437413910) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 8560226080294565445652) (lf 7986815079) (lf 7986815079)) (lf 3219847))) (node (node (node (lf 1122313) (lf 864785697394393132) (lf 1122313) (lf 1122313)) (node (lf 61026184060971) (lf 8264961094718503436332) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947084) (lf 5534653800828964536328) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826975031351) (lf 15972958318) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 44533509398543) (lf 14362632278) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 8265006135112823734324) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 7674737322161552801800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 127551939608624) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 9371954874934276915216) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 738675560167014408) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695248) (lf 9530507278) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3293509)) (node (node (lf 1368103) (lf 7895981169550786134046) (lf 1368103) (lf 1368103)) (node (lf 1026932878649893058) (lf 16510050422) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257865) (lf 7674728322658879438870) (lf 15638257865) (lf 15638257865)) (lf 878288798419763216)))) (node (node (node (node (lf 1597575) (lf 1144003925214478352) (lf 1597575) (lf 1597575)) (node (lf 3288637449) (lf 7084369466302363254814) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453641) (lf 936839992360697894) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 135251071254566) (lf 15906676941) (lf 15906676941))) (node (node (lf 3020005387) (lf 11677491246) (lf 3020005387) (lf 3020005387)) (node (lf 1071961176664227982) (lf 9371909854331165917228) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 8559964864919107715080) (lf 1712209) (lf 1712209)) (node (lf 16577896633) (lf 8560172045895129923620) (lf 16577896633) (lf 16577896633))) (node (node (lf 3422740499) (lf 6641539514444890226704) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 9371810780636921724982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 7969660049559096819724) (lf 680011) (lf 680011)) (node (lf 3522845) (lf 8707836088069808390212) (lf 3522845) (lf 3522845))) (node (node (lf 119307280490633) (lf 6641611576436974796824) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341879) (lf 1071941932861472780) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 91269397528596) (lf 1925351) (lf 1925351)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 10201096216) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 112160789856286) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 882806692436803640) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712696983726) (lf 127555697705016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828891648401546) (lf 12214362166) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12148170899) (lf 7527136368864564609070) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 6789140484234552836104) (lf 15101206729) (lf 15101206729)) (node (lf 16443482301) (lf 8560118003799113007142) (lf 16443482301) (lf 16443482301))) (node (node (lf 98966046916740) (lf 95667175669776) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107974297) (lf 9371846814931498893376) (lf 101717107974297) (lf 101717107974297)) (node (lf 761933) (lf 747674507178983436) (lf 761933) (lf 761933)) (lf 3506479)) (node (node (lf 1288081172555022350) (lf 7527091320773662916632) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 11806208975238779568176) (lf 738675560972320788) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1107966880112836628) (lf 15906709733) (lf 15906709733)) (lf 3309933))) (node (node (node (lf 2617434119) (lf 900827138461597726) (lf 2617434119) (lf 2617434119)) (node (lf 95119232770189) (lf 9371729710346070769708) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 1044943973456347206) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577880243) (lf 130855843250256) (lf 16577880243) (lf 16577880243))) (node (node (lf 6420178585566483398790) (lf 13423108168) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593222676) (lf 9371909855430677545006) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1044909887320358920) (lf 65426780905495) (lf 65426780905495)) (node (lf 70927023611969) (lf 972885277557686320) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 118209782161559) (lf 105562780467216) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104751533025017898) (lf 9371909869724328706120) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17114603743) (lf 8707836057283482812428) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 1466531) (lf 117657945423896) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 11007123492) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 91269531746326) (lf 16040927463) (lf 16040927463)) (lf 3408255))) (node (node (node (lf 4899151881) (lf 918828892922937388) (lf 4899151881) (lf 4899151881)) (node (lf 61026049777679) (lf 105564659515436) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 7969624018563054534664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13798732086115580952630) (lf 747687701318516772) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 44533509398537) (lf 15033983072) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633159703) (lf 7896107282434980642868) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 8560226073697495678984) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 7674737348549831868472) (lf 3326217) (lf 3326217))) (node (node (lf 31337759301641) (lf 6715326495137909162008) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 891797947497889800) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 891790796242944014) (lf 123709890961617) (lf 123709890961617)) (lf 3260743)) (node (node (lf 819750800901554310) (lf 6715398556030482104350) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026932878448541828) (lf 90170355744804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908937) (lf 8560226081394077073430) (lf 1908937) (lf 1908937)) (lf 878297594512916496))))) (node (node (node (node (node (lf 286739) (lf 864770297789153296) (lf 286739) (lf 286739)) (node (lf 3288653861) (lf 7895990176750040891422) (lf 3288653861) (lf 3288653861)) (node (lf 963880284776317062) (lf 972867687720615972) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040943787) (lf 114360215797796) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187435657) (lf 1008900885470511148) (lf 110511187435657) (lf 110511187435657)) (node (lf 91277957943850287122137102) (lf 109962706092076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 6051198663690790535176) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114783959) (lf 8781397866791225835556) (lf 17114783959) (lf 17114783959))) (node (node (lf 10035389090457605734408) (lf 1144031966183538774) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101717107957927) (lf 9371864822732938641460) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346862616) (lf 1044909888931430408) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3522833) (lf 7674737355146901635140) (lf 3522833) (lf 3522833))) (node (node (lf 48932092846101) (lf 8264852997332330070040) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581245) (lf 1107970729612066824) (lf 1581245) (lf 1581245)) (node (lf 123709823844560) (lf 82473304375316) (lf 123709823844560) (lf 123709823844560)) (lf 3457359))) (node (node (node (lf 1597587) (lf 774708756306296856) (lf 1597587) (lf 1597587)) (node (lf 3825606665) (lf 8264961087021922041886) (lf 3825606665) (lf 3825606665)) (node (lf 57729796874309) (lf 91269868027942) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676941) (lf 14496235568) (lf 15906676941) (lf 15906676941))) (node (node (lf 5167751181) (lf 900818886352986164) (lf 5167751181) (lf 5167751181)) (node (lf 4362477615) (lf 98967723868206) (lf 4362477615) (lf 4362477615)) (node (lf 5436416017) (lf 101164197019656) (lf 5436416017) (lf 5436416017)) (node (lf 16443580601) (lf 8560262117887677497380) (lf 16443580601) (lf 16443580601))) (node (node (lf 1220629) (lf 6420241635954756255760) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 8265060179407863906358) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 91268860657676) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 9076734941847163109446) (lf 3490079) (lf 3490079))) (node (node (lf 7969822186296669536392) (lf 7895990173451506008088) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575599) (lf 85221681004558) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 114359142055956) (lf 1925315) (lf 1925315)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 774708756708950046) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416811) (lf 139648580960286) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 1107986673805738040) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857723298000) (lf 118760409858116) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 2080514063) (lf 900827140743299136) (lf 2080514063) (lf 2080514063)) (node (lf 8929043885775664726162) (lf 7527172397661583638574) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 6789149491433807593480) (lf 1728595) (lf 1728595)) (node (lf 134156258083004) (lf 7969930279830390702118) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 47832447000599) (lf 98965710602256) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 117660629778496) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338135) (lf 972854491231944716) (lf 6510338135) (lf 6510338135)) (lf 3424565)) (node (node (lf 999886538786652302) (lf 7379562404179991855128) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664571351088) (lf 1044920335634071572) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15906676933) (lf 7305793440084505690132) (lf 15906676933) (lf 15906676933)) (lf 3211639))) (node (node (node (lf 13355786375) (lf 13087522846) (lf 13355786375) (lf 13355786375)) (node (lf 846771849111306380) (lf 7896017206044386557996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 1071971070926241872) (lf 1679437) (lf 1679437)) (node (lf 16443662517) (lf 135254426697816) (lf 16443662517) (lf 16443662517))) (node (node (lf 783713206178758790) (lf 1144024269602144328) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 7896026217641687826484) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 7969822176946659196936) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3219847) (lf 1044943972181000240) (lf 3219847) (lf 3219847))) (node (node (lf 118209782210711) (lf 9371846788543219826704) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 9371909871923351961676) (lf 1564851) (lf 1564851)) (node (lf 1144037465621446814) (lf 107761669537806) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3506497)) (node (node (lf 125906229502117) (lf 6420241643651337650206) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 13154607172) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 118757322850326) (lf 16040911047) (lf 16040911047)) (lf 3178881)))) (node (node (node (node (lf 1138821) (lf 900827137522073616) (lf 1138821) (lf 1138821)) (node (lf 3825606695) (lf 7084360459103108497438) (lf 3825606695) (lf 3825606695)) (node (lf 1646665) (lf 90170356400164) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 135250937036836) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 900803497552822404) (lf 819750794189783086) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015105872015) (lf 112161729380396) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449747471) (lf 7674512142180183867400) (lf 7449747471) (lf 7449747471)) (node (lf 16577650871) (lf 972867685371478052) (lf 16577650871) (lf 16577650871))) (node (node (lf 79724123619464) (lf 6641512492847125954576) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107859607) (lf 8265105214304626065460) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 78074720927756) (lf 15101272265) (lf 15101272265)) (node (lf 3326231) (lf 9076689904751377694788) (lf 3326231) (lf 3326231))) (node (node (lf 10330573028832560988180) (lf 6715389545532692463640) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 738675560435449868) (lf 1564735) (lf 1564735)) (node (lf 876611) (lf 7305586274501646270484) (lf 876611) (lf 876611)) (lf 3473751))) (node (node (node (lf 4630585349) (lf 810737553325326360) (lf 4630585349) (lf 4630585349)) (node (lf 10920724719606016802824) (lf 105563719991326) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729259970569) (lf 114359611818032) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735087) (lf 16375513136) (lf 8523735087) (lf 8523735087))) (node (node (lf 95117487743109) (lf 12080144436) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 7084369475098456277038) (lf 3288702993) (lf 3288702993)) (node (lf 53331750395921) (lf 118756383326216) (lf 53331750395921) (lf 53331750395921)) (node (lf 135256306679992) (lf 828753594659766310) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3556941829) (lf 7527046280379342618640) (lf 3556941829) (lf 3556941829)) (node (lf 35737953558553) (lf 139650191573046) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 127552744914956) (lf 1728715) (lf 1728715)) (node (lf 3375405) (lf 9003056051943247773766) (lf 3375405) (lf 3375405))) (node (node (lf 1269899) (lf 7379508360984463310872) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 936833944174329870) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 135249863294996) (lf 7315726437) (lf 7315726437)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 878297595452440606) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 6641611587432091074604) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013001) (lf 972885282054144068) (lf 119311039013001) (lf 119311039013001)) (node (lf 15973810384) (lf 114362497499206) (lf 15973810384) (lf 15973810384))) (node (node (lf 87420906365067) (lf 12885450816) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 112161863598126) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771729391762) (lf 8560036922513145774088) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 115457138711704186097745982) (lf 882806686598234160) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 100615582834835) (lf 7379517363785671557136) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992472) (lf 9371954901322555981888) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778327) (lf 8560117989505461846028) (lf 778327) (lf 778327)) (lf 3424567)) (node (node (lf 303139) (lf 9371810764144247308312) (lf 303139) (lf 303139)) (node (lf 12953567420) (lf 738675561106538518) (lf 12953567420) (lf 12953567420)) (node (lf 15369543845) (lf 7674737328758622568468) (lf 15369543845) (lf 15369543845)) (lf 3342711))) (node (node (node (lf 11208417415) (lf 783720904101576748) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 7527091331768779194412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59929625468997) (lf 1071984265065775208) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443547829) (lf 135255768875116) (lf 16443547829) (lf 16443547829))) (node (node (lf 44531361898509) (lf 13691805772) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 7527136372163099492404) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 7969876220142187741192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 1044953867785797680) (lf 3482023) (lf 3482023))) (node (node (lf 7896026202252887867526) (lf 117657408552976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 9371954913417183887446) (lf 1466523) (lf 1466523)) (node (lf 106390194929471084095537232) (lf 129751902421006) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3195205)) (node (node (lf 1026915284114751620) (lf 7379472335485979164702) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940559313576148996) (lf 15570526312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 972859988790083606) (lf 15503777959) (lf 15503777959)) (lf 684626312694005776)))) (node (node (node (node (lf 1138823) (lf 13087408144) (lf 1138823) (lf 1138823)) (node (lf 7046897703) (lf 7896017198347805163550) (lf 7046897703) (lf 7046897703)) (node (lf 40136939708425) (lf 882796796832153638) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726093) (lf 114360350015526) (lf 15906726093) (lf 15906726093))) (node (node (lf 9597722763) (lf 918829992434565166) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 117659287601196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879407054862) (lf 7231799291609604079624) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9372058511608756486326) (lf 8560118002699601379364) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 114358941237384) (lf 9371630615761105649680) (lf 114358941237384) (lf 114358941237384)) (node (lf 135802505322647) (lf 105565330604086) (lf 135802505322647) (lf 135802505322647)) (node (lf 778333) (lf 666609713886167052) (lf 778333) (lf 778333)) (node (lf 3440925) (lf 9076734940747651481668) (lf 3440925) (lf 3440925))) (node (node (lf 101715094462601) (lf 94568200896536) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523358271) (lf 891797947766325260) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 8781325800401094754324) (lf 1990885) (lf 1990885)) (lf 3342681))) (node (node (node (lf 2483200005) (lf 900827138058944536) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 7527172388865490616350) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 134150821412912) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718439) (lf 108863999754296) (lf 17114718439) (lf 17114718439))) (node (node (lf 774698310208405636) (lf 900827140072210486) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 7896026214343152943150) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 9127854088) (lf 15101206733) (lf 15101206733)) (node (lf 134155989614776) (lf 91268055433254) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 83572884127876) (lf 6641611572038928285712) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825639449) (lf 7527172407557188288576) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 9396289548) (lf 1810525) (lf 1810525)) (node (lf 3359023) (lf 9076843033735778336848) (lf 3359023) (lf 3359023))) (node (node (lf 1279072875734794252) (lf 9371756720948718764056) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 17114325151) (lf 1107970730014720014) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 972858889278455828) (lf 7852564549) (lf 7852564549)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 819741998096760862) (lf 2617319431) (lf 2617319431)) (node (lf 90673421184014633310388236) (lf 95669054717996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8560226109437932765320) (lf 936857584546742342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577896691) (lf 135253218738246) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938927759) (lf 1144019869408149568) (lf 96217938927759) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 117659421818926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 891787497708060680) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204243140798) (lf 1062950674377408560) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 118208171548823) (lf 9371765723749927010320) (lf 118208171548823) (lf 118208171548823)) (node (lf 516139) (lf 123158724870216) (lf 516139) (lf 516139)) (node (lf 778271) (lf 8781587004781436207116) (lf 778271) (lf 778271)) (lf 3473723)) (node (node (lf 1351843) (lf 112160387203096) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 936833944711200790) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 8560262109091584475156) (lf 7047274535) (lf 7047274535)) (lf 3416479))) (node (node (node (lf 1677860873) (lf 900814494413422636) (lf 1677860873) (lf 1677860873)) (node (lf 26941189316623) (lf 9371765739143089799212) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 76974940848136) (lf 130306155323589) (lf 130306155323589)) (node (lf 13798732086116386390102) (lf 135256305746036) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 26939175837705) (lf 14362001475) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796951) (lf 9371810779537410097204) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 7969885227341442498568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 7305793459875714990136) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 6346391613663047041048) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 747682759421771784) (lf 4362575925) (lf 4362575925)) (node (lf 12987084341976450662480) (lf 738668407435853838) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3342661)) (node (node (lf 3691372583) (lf 8264916051025648255006) (lf 3691372583) (lf 3691372583)) (node (lf 918844288368394372) (lf 1269888) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257865) (lf 8560172038198548529174) (lf 15638257865) (lf 15638257865)) (lf 774708755769425936)))) (node (node (node (node (lf 1204363) (lf 1143993478645571600) (lf 1204363) (lf 1204363)) (node (lf 7046832165) (lf 7379517371482252951582) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745223) (lf 972868789379727398) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676909) (lf 12348489776) (lf 15906676909) (lf 15906676909))) (node (node (lf 5167489035) (lf 1008901984982138926) (lf 5167489035) (lf 5167489035)) (node (lf 8781505959233624260750) (lf 6715425586424339398702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448841) (lf 9076473698983914684424) (lf 5436448841) (lf 5436448841)) (node (lf 16577798361) (lf 882795695508586532) (lf 16577798361) (lf 16577798361))) (node (node (lf 10134659219) (lf 7084261372214724771856) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 7896107283534492270646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844770111562) (lf 8559955859918876213260) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3359007) (lf 972885280242204740) (lf 3359007) (lf 3359007))) (node (node (lf 119309428007049) (lf 6715398552731947221016) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 698140415144149006) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 9932505108) (lf 1990887) (lf 1990887)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 7896125284738862252062) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 891813891691561016) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960233) (lf 135252279214136) (lf 16040960233) (lf 16040960233))) (node (node (lf 918828891447050372) (lf 13087719478) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 105564793733166) (lf 16308936883) (lf 16308936883)) (node (lf 123709085524113) (lf 7969732104954111623176) (lf 123709085524113) (lf 123709085524113)) (node (lf 16376496348) (lf 828753599491670054) (lf 16376496348) (lf 16376496348))) (node (node (lf 98966248267908) (lf 8264925050528321617936) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416639157) (lf 112163071557696) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 828739301008605196) (lf 15101305037) (lf 15101305037)) (lf 3522863)) (node (node (lf 1288081174635470870) (lf 100065759117336) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 96718788228421268288241712) (lf 747682760227078164) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443580645) (lf 81372450783252) (lf 16443580645) (lf 16443580645)) (lf 3162479))) (node (node (node (lf 4764917767) (lf 918823944785068062) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125925) (lf 6715425585324827770924) (lf 130303739125925) (lf 130303739125925)) (node (lf 630859) (lf 1071965573368102982) (lf 630859) (lf 630859)) (node (lf 1108019665060905138) (lf 135253889826896) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 711647915559436422) (lf 13422362691) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740197) (lf 9371954891426951331886) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 74775381016584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 211114890608704) (lf 1044942872669356080) (lf 211114890608704) (lf 211114890608704))) (node (node (lf 100615985488019) (lf 8265006115321614434320) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 9371954905720602493000) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 82472901722126) (lf 15101321375) (lf 15101321375)) (lf 3375425)) (node (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 11141341222) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 10066722838) (lf 16577798375) (lf 16577798375)) (lf 3441023))) (node (node (node (lf 79791760533807327459983364) (lf 918841537910636588) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91276186993368266130636814) (lf 7896071249239915102252) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 630578723212591112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114783987) (lf 6789149506826970382372) (lf 17114783987) (lf 17114783987))) (node (node (lf 10035244958226898321416) (lf 17046986878) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93694038668630720082395158) (lf 8265042163909842763828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348761) (lf 936823497874341896) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 7969930289725995352120) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 7084261376612771282968) (lf 48929945346057) (lf 48929945346057)) (node (lf 499765) (lf 936833943771676680) (lf 499765) (lf 499765)) (node (lf 1013431976714764496) (lf 936826793187737614) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457357)) (node (node (lf 1035927981531652258) (lf 7084333437505344225310) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630279) (lf 828752501791981604) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 91270471270436) (lf 1925227) (lf 1925227)) (lf 810737552788455440))))) (node (node (node (node (node (lf 548883) (lf 878307490117713936) (lf 548883) (lf 548883)) (node (lf 3825524773) (lf 8264925058224903012382) (lf 3825524773) (lf 3825524773)) (node (lf 1035937878814244998) (lf 1044925283906158628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986469458493610) (lf 118758262374436) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 684626317392527492) (lf 1144008874291871788) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96218744414351) (lf 7896107278036934131756) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747531) (lf 666607514862911496) (lf 7449747531) (lf 7449747531)) (node (lf 17114783927) (lf 747687706687225892) (lf 17114783927) (lf 17114783927))) (node (node (lf 79724190736521) (lf 5829855753602429288464) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 117659824472116) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272279) (lf 1062924287440945160) (lf 15101272279) (lf 15101272279)) (node (lf 3162391) (lf 7969885260326791331908) (lf 3162391) (lf 3162391))) (node (node (lf 48932092846089) (lf 9371657641756916432920) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 85221279006728) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 6051207677487115059220) (lf 876645) (lf 876645)) (lf 3539279))) (node (node (node (lf 7158066364012550996100) (lf 878296495538143256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897713) (lf 9371765731446508404766) (lf 7046897713) (lf 7046897713)) (node (lf 44535120437257) (lf 101165472088112) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 15570108464) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 918833290969448500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719377) (lf 7896017207143898185774) (lf 3288719377) (lf 3288719377)) (node (lf 6510223377) (lf 107761266884616) (lf 6510223377) (lf 6510223377)) (node (lf 16443449529) (lf 8781623046772594769956) (lf 16443449529) (lf 16443449529))) (node (node (lf 1677893651) (lf 6715389541134645952528) (lf 1677893651) (lf 1677893651)) (node (lf 3825655861) (lf 9371864823832450269238) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 9395634188) (lf 1827027) (lf 1827027)) (node (lf 3522847) (lf 936857582734803014) (lf 3522847) (lf 3522847))) (node (node (lf 972878684850651272) (lf 9371729699350954491928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575583) (lf 828747553117241358) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 118757188632596) (lf 1925283) (lf 1925283)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 774706001822973982) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8265105202209998159902) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 891820488761327684) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973843176) (lf 127556503011396) (lf 15973843176) (lf 15973843176))) (node (node (lf 3154255887) (lf 918839888039215168) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 109962840309806) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 7231871349203642138632) (lf 16309215443) (lf 16309215443)) (node (lf 2089087) (lf 8560262118987189125158) (lf 2089087) (lf 2089087))) (node (node (lf 47832447049751) (lf 8264952072126085890064) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 123158187999296) (lf 12953526453) (lf 12953526453)) (node (lf 794719) (lf 1044912086343614476) (lf 794719) (lf 794719)) (lf 3506485)) (node (node (lf 999903581552459926) (lf 7527136356769936703512) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304824) (lf 1071941933398343700) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 7674728321559367811092) (lf 15906676901) (lf 15906676901)) (lf 3228023))) (node (node (node (lf 10134610055) (lf 963857187447791646) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674276) (lf 8264952087519248678956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162629) (lf 1107999867945271376) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662517) (lf 14496563288) (lf 16443662517) (lf 16443662517))) (node (node (lf 1187857) (lf 13690830883) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 8264961099116549947444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 8560117987306438590472) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 108860241657904) (lf 3260675) (lf 3260675))) (node (node (lf 6715326495144419672198) (lf 112159850332176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564843) (lf 123159664394326) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 108861181181966) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 125906229436549) (lf 6641602572536254922782) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940561512800755778) (lf 13288824902) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040911015) (lf 130851950936086) (lf 16040911015) (lf 16040911015)) (lf 3211649)))) (node (node (node (node (lf 1204357) (lf 918841536031588368) (lf 1204357) (lf 1204357)) (node (lf 3288653833) (lf 7379508364282998194206) (lf 3288653833) (lf 3288653833)) (node (lf 44535120453701) (lf 91269867372582) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639370194860736556) (lf 11006902308) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 900803498022609030) (lf 864786796906020910) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131404458746023) (lf 7896125292435443646508) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449665551) (lf 7969660047360073564168) (lf 7449665551) (lf 7449665551)) (node (lf 140204310421687) (lf 1044925280483147812) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 936828446616682632) (lf 7084234350616960499728) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669479) (lf 9371909858729212428340) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 5534689831825006821388) (lf 15101272217) (lf 15101272217)) (node (lf 3424537) (lf 891820486949388356) (lf 3424537) (lf 3424537))) (node (node (lf 10330573028832560988168) (lf 7084324427007554584600) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592311) (lf 747682759690207244) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 7674521155976508391444) (lf 942147) (lf 942147)) (lf 3211609))) (node (node (node (lf 1409392645) (lf 878301993096364056) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 7896071241543333707806) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 118757658394672) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503584176538450182190) (lf 16509747248) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 112709673787525) (lf 13087703092) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605713) (lf 7379517380278345973806) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 127552476479496) (lf 53331750363153) (lf 53331750363153)) (node (lf 135256306548920) (lf 936839987327270950) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 99516071190675) (lf 94567664025616) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655833) (lf 8265105215404137693238) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 129751768203276) (lf 1728667) (lf 1728667)) (node (lf 3391789) (lf 9076843028238220197958) (lf 3391789) (lf 3391789))) (node (node (lf 156134677839884) (lf 7527082313574408159256) (lf 156134677839884) (lf 156134677839884)) (node (lf 17114325175) (lf 972862741193359374) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 9933160468) (lf 7047258181) (lf 7047258181)) (lf 3539297))) (node (node (node (lf 1105927) (lf 810737553727979550) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 6715398563727063498796) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 1044942876092203076) (lf 128107132035209) (lf 128107132035209)) (node (lf 15839592656) (lf 118760544075846) (lf 15839592656) (lf 15839592656))) (node (node (lf 96216999387275) (lf 13087801408) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 7896125293534955274286) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 747672313524437000) (lf 1761367) (lf 1761367)) (node (lf 115457101795695841518534718) (lf 936849882931986480) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 118207768879251) (lf 7527091316375616405520) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 112163608428616) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 7674728317161321299980) (lf 8523604055) (lf 8523604055)) (lf 3359035)) (node (node (lf 319523) (lf 109961363914776) (lf 319523) (lf 319523)) (node (lf 12953567416) (lf 747682760361295894) (lf 12953567416) (lf 12953567416)) (node (lf 9003074085041038983332) (lf 7969885233938512265236) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 878297596391964716) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 100067101294636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 134149009530996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547829) (lf 15838740588) (lf 16443547829) (lf 16443547829))) (node (node (lf 26939175854089) (lf 963882483530252364) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857884217955877012) (lf 105565196386356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 8560172030501967134728) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 1062968266563715120) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551489900678) (lf 123154966773776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1400987) (lf 698140414741495816) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 130851414065166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227973)) (node (node (lf 1026919682161262724) (lf 7527046288075924013086) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940561512599404548) (lf 15838961772) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621353597059760200) (lf 7674674279463350894614) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 878285499884830736)))) (node (node (node (node (lf 1204359) (lf 963877532305375248) (lf 1204359) (lf 1204359)) (node (lf 7046750217) (lf 8264952079822667284510) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852103) (lf 891803996086911014) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726061) (lf 127554489745446) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476787339) (lf 918841538044854318) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 123156845821996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879407022094) (lf 7674521149379438624776) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577896681) (lf 7305793448880598712356) (lf 16577896681) (lf 16577896681))) (node (node (lf 114358941221000) (lf 6346391609265000529936) (lf 114358941221000) (lf 114358941221000)) (node (lf 7010591510958326464662) (lf 7896071254737473241142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 6789068428839538032652) (lf 761931) (lf 761931)) (node (lf 3473693) (lf 936856483223175236) (lf 3473693) (lf 3473693))) (node (node (lf 119307280507017) (lf 7895981166252251250712) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309039) (lf 936833944040112140) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 675621316556144660) (lf 1876163) (lf 1876163)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 918841536568459288) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 109961766567966) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 135250333057072) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 114361557975096) (lf 16040911023) (lf 16040911023))) (node (node (lf 918813498284261508) (lf 918841538581725238) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031301390908245950482) (lf 8264961095818015064110) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556881) (lf 6125057697579801018376) (lf 123709085556881) (lf 123709085556881)) (node (lf 1040507) (lf 7231952430489609371686) (lf 1040507) (lf 1040507))) (node (node (lf 98966248267922) (lf 7084333429808762830864) (lf 98966248267922) (lf 98966248267922)) (node (lf 4362543129) (lf 109964048269376) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 738667307924226060) (lf 6510321741) (lf 6510321741)) (lf 3408175)) (node (node (lf 1302559) (lf 7084369463003828371480) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 10403086356) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1044916484390125588) (lf 7852564517) (lf 7852564517)) (lf 3195245))) (node (node (node (lf 4764803079) (lf 878301993499017246) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 7895990184446622285868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262138234951729288) (lf 972886381565771846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443662547) (lf 13288603718) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911371) (lf 918844280247222339) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 123156980039726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 936823494652854280) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203706269886) (lf 891820483057057840) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 100615582834823) (lf 7379562399781945344016) (lf 100615582834823) (lf 100615582834823)) (node (lf 1007679) (lf 139651399532616) (lf 1007679) (lf 1007679)) (node (lf 8523603999) (lf 9076734909961325903884) (lf 8523603999) (lf 8523603999)) (lf 3506491)) (node (node (lf 1368227) (lf 7896125281440327368728) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 1044920335768289302) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 8707836061681529323540) (lf 7986864231) (lf 7986864231)) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 900814488306475052) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026184060967) (lf 7379562415175108132908) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724033677) (lf 630578717843881992) (lf 114912724033677) (lf 114912724033677)) (node (lf 13798732086116386258998) (lf 16375611508) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 44531361882121) (lf 14362894422) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508531) (lf 7527172400960118521908) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798001593970114710) (lf 8560181037701221892104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 7674728341350577111096) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301653) (lf 6420178589958019465240) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575917) (lf 85221278351368) (lf 4362575917) (lf 4362575917)) (node (lf 12987084341976316444752) (lf 7969732108252646506510) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3162439)) (node (node (lf 100617059360903) (lf 9371720695450234617886) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 1048699) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908965) (lf 7674737329858134196246) (lf 1908965) (lf 1908965)) (lf 878296495001272336)))) (node (node (node (node (lf 1335435) (lf 1144021517400522768) (lf 1335435) (lf 1335435)) (node (lf 3825508361) (lf 7527091324072197799966) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964745) (lf 1044926383417786406) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941709) (lf 13153894448) (lf 1941709) (lf 1941709))) (node (node (lf 3020038157) (lf 1144009973803499566) (lf 3020038157) (lf 3020038157)) (node (lf 3288719405) (lf 7084360467899201519662) (lf 3288719405) (lf 3288719405)) (node (lf 6510223437) (lf 90169080578056) (lf 6510223437) (lf 6510223437)) (node (lf 16577798329) (lf 7969885242734605287460) (lf 16577798329) (lf 16577798329))) (node (node (lf 12013723795) (lf 7526983229984559317008) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 9371846809433940754486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 82472767504396) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 9076843027138708570180) (lf 3408159) (lf 3408159))) (node (node (lf 828746454143238280) (lf 7084333434206809341976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341871) (lf 10403037198) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 101165002326036) (lf 1892547) (lf 1892547)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 963877532842246168) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 9371864810638310735902) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 936849887965347896) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960209) (lf 12349079608) (lf 16040960209) (lf 16040960209))) (node (node (lf 918828891648401540) (lf 963877534855512118) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282388627) (lf 7896071250339426730030) (lf 12282388627) (lf 12282388627)) (node (lf 14027399313) (lf 8560027915313891016712) (lf 14027399313) (lf 14027399313)) (node (lf 16376496316) (lf 7969876236634862157862) (lf 16376496316) (lf 16376496316))) (node (node (lf 1237015) (lf 9371729694952907980816) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 7896125303430559924288) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843421) (lf 882782497342357516) (lf 1843421) (lf 1843421)) (lf 3195187)) (node (node (lf 1288081174635470862) (lf 7896026202248525037592) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11806492703664705601592) (lf 85222083657748) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241477) (lf 7231952420594004721684) (lf 15638241477) (lf 15638241477)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 918841536971112478) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 7084360466799689891884) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 1107994370387132486) (lf 15772262603) (lf 15772262603)) (node (lf 2007157) (lf 13959692368) (lf 2007157) (lf 2007157))) (node (node (lf 783705509597364358) (lf 13423370312) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322573477) (lf 7084369478396991160372) (lf 134702322573477) (lf 134702322573477)) (node (lf 103366625961301253300994070) (lf 7231952413996934955016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 211114890362944) (lf 107760730013744) (lf 211114890362944) (lf 211114890362944))) (node (node (lf 118208171532435) (lf 9371810759746200797200) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 117661435084876) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 90169483231246) (lf 17114587351) (lf 17114587351)) (lf 3408193)) (node (node (lf 3557138469) (lf 139648178307096) (lf 3557138469) (lf 3557138469)) (node (lf 1630403) (lf 1269808) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 101165136543766) (lf 15638257863) (lf 15638257863)) (lf 3473791))) (node (node (node (lf 110510650499207) (lf 11544059948) (lf 110510650499207) (lf 110510650499207)) (node (lf 91277957943850287122169894) (lf 8265006130714777223212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 78074452492296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880279) (lf 7305658340891777351716) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389073414974177288) (lf 17046683715) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407855654) (lf 112162266251316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106505241) (lf 8560262102494514708488) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293453) (lf 8560226100085774745656) (lf 3293453) (lf 3293453))) (node (node (lf 48932092846103) (lf 7526983234382605828120) (lf 48932092846103) (lf 48932092846103)) (node (lf 499757) (lf 972862740790706184) (lf 499757) (lf 499757)) (node (lf 123709958095064) (lf 1044913185855242254) (lf 123709958095064) (lf 123709958095064)) (lf 3359055)) (node (node (lf 1035923583015338118) (lf 7379481342685233922078) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839069255) (lf 891802896575283236) (lf 5839069255) (lf 5839069255)) (node (lf 7449976939) (lf 11006246948) (lf 7449976939) (lf 7449976939)) (lf 878300893047848976))))))
set_option maxRecDepth 524288 in
private def p27370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ea1fac3dd07e90fee1ee83fa88130f7c20442c583b60b12266c3e3099907a60ea81e8838b06a40e241cb8352072a0e1c1a903850fde1ee83f687e70f741f94fff80da3ffa349c3af0d253e0e0388f829ed315047b4447788ee0fda808c36b06ce0c623b9c0270b3e07fa2d7c14b004d09be2d7877307d909a6134836104dd400e21d8f949fef14147e34f5f80ca3e1a1f6c03707d91dde03287198bca3e52147c3ab1ebd0a2638c835b0f5a1d5a100c06303ae1ddc2f38289051e08023dac7a50add1186230848084030804182c30506e11dce3da87729f4f05b400e80de8f9b15247d34779810e003406f46e38dc61de23e2c2f91fed0c3e0eb830f0bd607f23d8c1d70f610fb61ea85af07d9195e7b283ba88030f5c20041218cae14cc09084cc8f7f01c47c2440189ae10023d8c5eb20051c3608c8179029119e60cc87be8b23177c203c3df00ca101a002c5d70bfe19e43e287cd0fa61d6c3d8870d0b2200140a447b78fa61eda805c24d0b6611bc805419b83361efe01e808c8e9f156c2c0470b8fb21d3c1ad46f98e161efc37c4f7b87520f322c4c3d5030a16223e5c3df0bbe110c203479383ae3dea3c7c68d06391db60c8808c8b1300dc281878f0f261f4c3d0876d0f960fb42c486788f2b04640a485030e1a1d6c3ca500f8d1a13ca1fcc3dd07f140361d1831706be0f1a383c03702320fb40a4876b0fa21c1a282c76d0fa61e3c282500b8bfe1832804c59f0b42009a803c67d0b5540160eb82008c5f1b243175003861e080233dc7130e3d19de11d83708b1719ec2c58676a00300b47e34fff8bc23e8a7fec3d70bb213542004ffb876a158c0e347b58f6a17ba7fcc52908f513a62d1863a89cf13a427385328f6b1e843da4fc787aa16d41f644f587be10ec7e344f389e6149c27a419f8092067a7c7c0711f1d3fde1ea805d0826136c7fa8ff70291038e1ee80e29fef3fb43bd4ff58bb2136c200431f832e0184046431d863a0d9418f4ff38daa18ea7f8c00f0016059a7f7c00b02d1100e1ef84029fdb1efc3854feb88a2023a178c06b080d0bb6178835f05d93dee0388f7a9fd305542b084f08ceb164433a87b10fa61f127f3c51f030f0ebc36a416f82de367c0c18e3882df06040c38da682d705bc00b816a9f3f1a1c7cf4cb1990632c41698c9e9fcb075402181e89fc70e4c2a58fae9fc33f846d38e3902ee37927f0cfe11b3e05fc6c24fe1830a05e46ef4fdf897614342c147318f821cc20f8c5cd03e13f7604a80b486130c241b84fdb92fa25e4192897a9ec70eac18b458583523d8c29945838b0a147c2c14fd98fc61d661ad87690eb11f7618087dd0e9b1f3c3a64fd7835a02da7eac09501b93f4e1d283c69fa300642d547c38f7e1f0a7e7c2b906e13f360eb85e70b553f2e09084e709991dde2f3806303fd1bd63bb87d10de93f2611982929f8f01041fc43bd87220ef27e2c379077d0fae1ea83ea9f873f0c7e28e17040a38227e2c21d042237f27e1cdff1c4e082c7084fc18a4a14c423e4fbf80c2022232bc6570a6503ce07980f901d635a2079cd0d01e634aa08ec11d02693ef60aa8561039502fe2b183b50dad02ee05d800d017d3eee25681009ea70eb47a94faf9f5e15c2349c55f0d261b527dcc399028206f27dbc39d019606fa7dac5fb0962193a7d9c3a90cfa1b527d8c5731f5f0f047d6c7ab0f5a1d920e3c1a9038d3eae1d486d68dcb1bac39043d18a821b0a09ec6c10d8619542e185aa826f04dc007813c879f075401f85cb05ca07ba048c3d106ba0f3a047c0910016023a371c0090dca1b8a205c06f08153ea633e86d50a4e19727d3c5730d9a1c3e3eb87a289d71f3c387440b87be13ac2f4840a9f4b16fc1f94fa383ae0c341004fa186861aca7cfc3af0da51e4616083708dd31ba43c885029f3b0f740ea804b004d10e621c8f988f7b1f443de4bb3976614ca7cdc7a10ee53e662ef8f949f2f1efc3c8440587be10127cac3df080d3e3e1ef8f8e8de31c9c2b986f10f5d3e2e1b082988e3b3e2c38e4f938c560a627c8c4931ea31bb439147859ea21e12101c2030bce17ac36c4f8f8bda101a7c6c1d704051dfe3bf8f8b8fb21e8a7c4c23305313e1e1ef840a9f0b0f7c2f6840a9f07075c2f682028f931dbc37ec7c90df93e061c283cc9eff1f643bf47e98f921fa27bec7d30ed93dee2f682008f131f643c4478b8e261e92376c6ed0f091cbe3ea872e8de71bcc3bf84968dd71bac3c54f798e8a1f3c38a4f77835206b406e4f7584660a527b9c383078d3dc61a28f409edf0c841b5829c9edb07640ed83709ed708cc1354f69871618a43624f55871e3d527b3c6ed0e0604027b2c75f0e271f543894f638242071a3a1c7d50e853d861f083e30a653d7e15c8f5d84660e1c1b84f5b87220e3c5574f5985060d641804f5783ea38427aac2b506013d4e0d48153038d038e2e483f881c3038400a80e28ecf1bc43b3473d8de21cf27a8c7c10fbd3d3e1418f4d8fbe1ce63e087388e6b1f6439a41c9835207227a5c75d1e931f6438e4f478fc21c963d687248faf1f643eb4f4586be0c627a1c51709293d061c083c69e7f0f0479ec7d70fb21d72377c6ef0e313cee04f81b31e730404380c7130faa1c021e2c5470ae50f0e1e2834f078515de29c8379036115d62a58393037914562bb85150ae93cde196838f0785) (q (ReplayFast.packedGroup 6 0x16aa883c2ad00ea0412882c3ad0ac205940e351038a8a15245a55101875a054c0e150ff8ac205540e250fd8ac205540e350fb875a05840e144838c3e120a87cc53921d943de3c58570a1eb129c2a3853921da43ce3c585728e0b1c143d750f1855a43be03c810486a706fc12cc71d0ae1095612c835304a943b61bf809f036543ae2a4854b146533ee7898cfb082a3c82873c3770542439a874c3b305371a142af86d4852f0a6c1b38296a1cf08c412b50e58c3e11ea871c63907661b5a870c62d0505437e82d8e88a1bb14fc3614f4f8c5a3d3c36750db8bd607f2091c4c9024542661c2853f21321b0286cc03d0115435e1c283c6a1ab0d2c1e550d3870a1b0a863c557074219cc86350d180d207ea867c3a10aae1b32866c74505ad432e1d483caa0c30a0c8308494a1930e947b846598cb21332863c1470d9e3d1c0e04f9381823e4a392c725050543161a383caa187171c0f5473b8d0e1b52392c7250e7543060fa827ca17f187c1e850bd870a3dea85dc6391f3d11ce22e8472a17313042c050b783ee3d8a85ac61d0c2f185c2d550b3872a1b2a056c3fd09d902a605680a8a14b0e2c85250b18a1e424a054c0a9004d42be3768494a15b14a424050ab8b8a0fe2854c55b0afd429e3a68720a14b14fc84450a38bce07f2850c63907660a5484fc069053142763eb86cca137082475950998752156c1e5869b0da9425e1c18f7aa12b07d417f50938982160a848c53f20d5423e22e8494a11b01a4013508b86960242844c6210d854176089811704ca017c82e50878c4602c41354f519ea2125239fc2b503ea1cfc39c827e9fb31adc33982b51fb142161d183410795420e1c29068a0c70ec483150819e8e06fa83fc5e9080541f62a9845d20e941ee31686cca0f315540a383ff1f22070283bc12b036141d63668785092941ce0658494a0e30d9c133506f868e0242836c66b0d8141ae2ac85070afd3f667ec86cea0d30e941e650678ce61b2a832d05f08e1418e06a87cea0c31cf43c3505f8efa1c5a82ec03f0119416e2e581eaa0b30c340e34f4187460ce47a050578682024282ac13f0ce20c6a829c6ed092541462e081eaa09f01bc20243c787460f1a7ddc0a301860a8c0df8fbb209b1c0c391504b9216032c48350498b82411e01f81ec8f3f110c3cf504585061ce439f47ad80d21eb2396c70b0e5a095a821c04303d916fe2e685bea073011c81c5041801607ba81fc5cd0096406a7d1c06d1f4540f62e6804b07f508f6302823c8b7f012c1fc44778b7e111423b503b8096407223bc04508ed40e62e082e385c607ba21cc071087140de0378f98a063177c8184ea18b723a8281ac45f0c0d40ce15c831aa06310f4178502f8bda07fa37ac6f500f9097e170825e9f7f065c7df502d8b9607ba815c2b907560c6a814c51f09e1409e1c38f6aa04b02c423f414f829e048a811c061032a0232810c03f00c6407280fc5c103d9097e12f81e8a03b17842e0901ba00a07fc0f7828f03d93e162e681ee9d230a84484477b8b9a07b2200c40109ae1ba6374877a8dc70464049802f0dc53a2e0308195010d1b8e1eb86e308013a1601f81e88bb30194221808a890b0104224808a88ff11fc29184848b13135c2ec82f90b111eb614887ac9cff0eb418d440180ba10021e3c33f078d1f563ea8d5e9c071cc439f4a398ae21d4c3d247d59472380c3ea80631f092c761d383cc8fab357c51c87d48f9316cc0498033049a029c3e483ea8fab38143ea8e7f00ca3a123eac7d5203638147458065091a2c747c382110bca3a4280dc4431c0517be29f86bc8b5b1c4c2bb45058b5a17ba183c30702d90fb628283eca03317947c35017876a3aae2b181c89d0b12347c385e51d092c762468f870bca3aaa51cc48b1c09287650e8a3902822c7250ec1450286287280ac35d06413fd6031808a8f831f0474a8e7d04223a223eacd5f1ede1f547024f6f80ca10123cfc0650f3d3d562b181ca9e8b2ffc2994f3b87563dba750c46907d53a2e7508e7f04223a2a74bcd5f01da348a3e9c7d31d42109474b4e9f9e8a0f2274dc24305961b9a3ecc6b50caa1aca3eac48b1c051f4e20c840f1d351f461d583188f9f15740e447c18f823a3c1068e828f8308541138e7a8f5b179c0ff47ab8f563a7c2078e988f57108c20b8e968f4317b4204479f8bbe1022383c1790e0d04867b081208f2b05e43ca479d80be3e523cdc37f1e75080e0eb820288ef0f7423b479987ae3fd20f0c1cd03c10f9e1ea83e687d30f541f443ef87aa0fba3b4c3251ea91b3e35b86ce8d971adc36546cd8d6e1b321f6c42907d91c9e3b487268e371da438d47058ed21c123aac7ad0ea91d6e3d687aa8df71d6c37d46ff8f421bfa3bec7c10ef91cae3e0872a8e071f0438147458f9e1d123a9c7d50ea51b9e3ea86e68eaf1f643ab47498fb21d2215bc7d3056d1b863e886e08a3b1e7c28e47978f3614723abc7970a391d563ce851c8ea71e6428e435b8eae0d6a3a8c75306b51cfe3aa835a8dcf1d441ad42b78e7e0ada004c6e700111b863708008a02717942014feb833a3faa178c3df05e107c60ea81f09f970f8c7e54fbd83523ef27dbc5551f6d3dce1d28f729f4b0f747d241238356048a11ec1d9047907fe0eb81fe83fb075c0fe446387c2118a0f7c1d503dd07ae0ea81ea83db07540f641fb83ae) (ReplayFast.packedGroup 6 0xb431e8c62805b00a4016812700aa179c5ef911f200a14c42e3803f03de089c19e8c3e8a63049c5ef821d1c09049e44a802d00aa18ac01481d712c207cc2988c470916049a298c1ad035600b40eb876b004e2f7c02a87ad171603e429885250052258423e84690226203a3b5c89517be1dac016802900aa1eb401f821d1742122c5ff489597be1dac016802903ae06ac0d683df004e00fc3cec21d17b51dae88f802d0a62149401481d712c211f402a863d0f5a2f7c5c5836f03560d8c0d68c4f08d21dac1ef8027007e0994603824915191dae5d886f58916316202ac0550c990fa601f911c80ab0dbc1b4802d0bc200a40ff829900aa2fa45f3848917e1078e5ed821917c50156221879c805b01540168bdf223e078c5ef83e906d20dbc14986f506c600b413280290ed616844368249014a2ffc44a90031f811dae5ef86f5005a00a44b088e7081a4464298852b0a4a14bc7cc876a92c306ac0d683dd0082009a473cbdf07d20dbc37a8363005a099401485310a561494297847d2232239c221876b8ed6305a473d1190a6214ac292852f1f32306c3b5c2051e890fa601683e917bd1bd602a8be909162e7a22ac961014a24aa1f4cb8f040a2e3202ac36f005a447c5ef83692242015414a41e3a246015631e9118805b2fa40d681ab1f3a14c4292847d00522e2c0d681ab03aa00fc0138f9d17ca11a4476402b83aa00fc013402986de0da40d681a9228a45340148c5511ce3194015829501ca123c5d6402ba28a00a45be914d18aa00ac5ef8b97227e078c02b81ab035a086c1128e05187e3e7481c8fff0f62312c5e18bd518ce105437a4029950600a45ef913f228a45340f1911f07d201542348b9508aa00b21f4ca8317be451489f914d03c6447c29881ab0a56149429781ad1f3a18f41f4848904363022016c76b172900ae0d581ad00563e74016402980522a0e8a68b7b11ce12245c148e797be447c89f9145229a18f40f1402997be453429881ab0a56149429781ad0052106c2138c471f3a0fa610d8f4480532f7c8a2913f229a078c01483e917291dae2448b9a88ab122c8958b8887d3447c244914680532f7c10d802880ab311c31e83e880532f7c8a2913f229a078c88f85310a56149429780291e8a1224473402997be45145cb913f229a078c02a81ad03563e746238029041e089460b8c3d1ffe40e45e991551781049e6288455175101568a2805517be2e5c89f914d03c6447c112812688ab1eb460a4127824e1154244848b0c7a14c41b7852b06d2149429781ad03520a545d94455835a06ac7ce80291ffe18f41f4848908aa45545ec43e989123142093c029041e304c1f4876f0dfa049a1f4c1ad03563e741f48c3a824f024c5d387ad0912310a02ac0550dee2f7c1248029228a447c89f914d03c6049c244876b11cf18f4604476b891200a40d581ad1f3a18f48a88c50824f09240d581ad17fe3e748a88c4680ab2f7c8a2913f229a078c093805700aa014c60b8bd31ffe1b861128c3c824f2f7c1248029228a2e5c89f914d03c601f41078225024e305c5ff8c3d1ffe40e45e981751781049e1eb8bdf044a083c12481ab035a122424581271f3a2fe4604912705222e82093cbdf049244fc8a2914d03c6447c298852508fa18f4628812708ab30246219039178d049e014809b024e0fa43b588e70dc1078e29881ab0a4a06b40d48b991702318c62c8029172e106c02b915903c6092460381d51f3a11f422a8c4f11b2009c0238bc522a21bdc03e820f044a05cc0ba8c1f1fe231020f1cb991702318c62c8b9722b2015c20d80290a6206ac29281ad0436301c0ea8f9d08fa11546278a8311b2009c02381e3178a2bdc0959152a2b306ac0d68469189e3e748abc21b180d4556029817522a701f437b91519efa0fa28a6d13f229a2fb28a7c6630cb945362fd8f98a2971a7c27851498b760db429786010b561a9434f865ca28f18f45cd4c1b983630545fc846904922a0a8a2d13f225e2fb27f8cff117ad2e4e6108c17091e2e8a016c029005a2e4a5fec21b044a2ff28a1d143083e10546265143988e10ac62b402b805600a45c644758b8a11d41f95141814a249289fcbdf04522dc25cbc0fb01ea2e5a89ec6011f9944ee1058bfaa2730f741ef8456a26f06ac0d69133177e05e441e8839004d44ce0d581348f33171489946f58f3205d437a513583c60992899c47507ed44c661783df185214ac297869f186e13b426a88f6a01306ac0d69008a25b44b4614512f8c86447a896cc2d09162e9237cc6f90291029e49580a11505024e04980eb014d44ae0d681a901ca0a441078b8e8f9311bc3e443eb8f763e6c1f54ff1861a3fc2894c54b06a5449e5b98b75045207fc2f08c06976703945d951258bc207fa891d12304f209d461051238a6214ac292852f174609dc5d95121835a06a4072511d835606b488e511f86c61494361511d83da07542cb8026a2370e4c1df4b75a236081410d8b74a2372fe41078b72a233446410e821117f144666038205183d3ff60a181ba8dd313543748ffca07f17b4038903ea22f0b940f55115814a06ca889c6371f29443630a861b0b55417e24f8537014a06cc82f910c8ec31d343b0511183b2075c14941638a7241da0afc15f02c6009a887c5490d6e14e43a9510d8a6e11ca885c6190c2616aa884c6670cde))) (q (q (ReplayFast.packedGroup 6 0x1e5636d85490ae11bd60a085748dd30eb415c815306761a1c18d46e38a8a14e42b846e18c7202fa36cc1bf209a040a33ac551028606f230bc4fd0a2917f62b885f58e1e1b2a2efc563076a1b5218bc153075a0c5a2eac66b0d7d16ee1c283a721a9025614a8299012a42321e8c62907a1164605081b28a5f0ecc31c86d28883155436a86d1071a18ac7a881be87d31a0c803436d876a158c05f86d50c6a401a1b4c3b51ea90c462aa8f91037509862e3826103d90b96224859084c735d46bc82091901078e03380e4839f188c05b41cd80363f42016c4450f3100ae5f781cd00562b2c0e7802d005201c40e6802b039e00b40148acb00d2078c1148bb118b2123c2458c6d0c7e318a0f1c1cd00562b2c0e7802d005201a46148ba5091e122c619863f1859073e0e78c3104462fea0e7c22922ad00ae0158b70839b18f40158b71039e073461982251885073601581cd005a2dc40e7802903c601c41728069091e098a172c6e11851098e5d382251749073e34f8263039a00b4014800b0b7607bc0158b71039e30dc112820f188a308c3ce85e1067a0c42131c02b039a00b45b8802900da01bc03381e30f3a2e3c131848f1852083c60b4263974a083c5d141cf839e0db41b485e1064214ac2ed86d9039a16ec0168029001607bc0158b710bc2078c2ed8b8f06de0da414a85df0d5217d41a390ab172a450c3648a82839f073401680290016407c2dd81ef003607541b6852f04c60b940e7431186de0da4034829903f9098e2dd81cd005a00a400581ef003600ac5b881d506de0da41b6852f0636078c03481fd053218042d586650cb9078e0f18895181d078e1078213184d073e32e8616805b010c01641cd8056073c0e68b7716e608645bc8fff005608645bc8b8716de14ac1b485250a5e1aa434f84f116fe2e1436a84d90c8618f45be857d170615ac3648b6c839b00ac0e7852b0a5e07345fd8bfd1ffe2f34354869f09e2300c60584d91806303429585250c8617ec702857d086215ac5ac41cd843e086c6138263039a0dbc1b4830f213e1ec20e6c3690a56098c36b8c3918663ffc5e881cd0bc2075c2dd836d0a5e30dc22086a50bae1b2461484f7186a19741eb84db0ca616dc0f142638bc2075c8a486a92261078e33a89050bfa16aa0e7cb75181e2fec1048b7680ab056c0d1402d8b8e098c0f6402b805a2f74031802b17be00a41f481e2805b00ac5f1820d17bd00ae295852f005a05cc0ce8195039e00ac0eb87b112c213c418885d50f4201545e48be717d62fcc02e86e88bab075c0ca819d033206ac0d6840d01064024013900507be0bcc5e48be7176e01745f584d70f290c462f0804f86864012015c02d032a0674295852f009e00ac8a5879e8057073c02783df00561752027c1cf009e3ddc0838028809f00b457b81950a5614bc0ce84ef06de0da41b6869f064218f4149804e839f00b40ca819d00be018c0328af70a5614bc277836f06d20db43ce869f053a0c84027c04f1726073c5d58c5f18ba315c13d82fb09b22ad20e7c3690a561b645f8848f175e2ed426b82fb156a18b4598404f973a073c5e9402d805a013c02f806300ca01845e78bd1173a2f4c10886e2809f00b40d581a9005200ec046900907d21bd45e4816902ce0c4402746f58baa3e8c5e68bd1043a2f5a1f4c26307d11b8e5eb879d039f123c5ec404f8a5614bc221845109d900b6016800b007600a2016c1cf009e00b402f806300ca175437186a9027e14ac29784ef22662eb410287d48dc71e74032805f0dc500b60e7804f027e14ac297808d010e00b408386f50baa110c22884ef22662eb43ea8205226e30ba37ad009027e0dbc0d5852b06d214bc0d681d70f6207fc013829907be13dc3ea912d043a18f437a46e3985a2cec5d245d5a23230c489d8c0e839f013c2e381ed04c600a402f836906de018c14985310baa1b8c3ce81cf224601fc49d46e38052018c57b45d58052017c032912c839f0dbc1b1905d011d013e027810b0052018c3218af6809f04fc295852f011e021c206844d089e10fc027805f00c613bc8998bad1766171c0f68263039e2f1462c8ba918d1073e0e785d504222e945c88c2f18521b8c5df4bb38a5e14ac09f84ef17662eec5d48c03041631a25ddcc5904162ffa5d9cbc504162eea5d6c52f0a5604fc2778c1d182e2ef45d4c4d702f2276a5d0c36f06c606b405b80bb0086099a5cdc10b0076022a5ccc1ab035a075c0388026805706ac0d6802a88833ffc2f0852b0a5e01c43d88f951f0e11042784b978aae06fa5cacc39041e30925c7cc33041e30825c6cf4b077d2e2625f80e0970301c48174b7b8ebe0eea59dc48d0916317237acbb10dea318a57bcbdf17da08445ee4acb9596303c1148c1e9597083c10b8c3095072b2c59d82a5181e07d458f48e78d4e1b0244ac22518251e7600c801b0bb645223b5c68509d914c60148bdf171603ac07a8b9f00be2dc2093c8c5055e21e202ac12700aa104c2148c56824f311c627841d189901562988c58805301545ef802903aa075c88c402980521dac01f81270f3a2f7a3b5c12700522f7c0d581ad004e089c10e8211112a021c2cb876a912b049c5ef81ad0356009c2cb802d005212fc108821d044e02343b5d00917b62f745f181ef06764012298c41118d1049e5f68055a25e00b688f8055024e) (ReplayFast.packedGroup 6 0x11e41c48c450d8a08f46938c4520f6296486dc3a521ab0e2486250b785d6011c1744fd585320a540348fd4a157008400980b48f330e6c3cc8710a13f155c1d081bca1370e843cc4b9787422e5a846c51108b542061c783baa0f70ac41568a7e948f05140a08a46a0f318ac06082969f3b17c47ce47e38fc61b3283bc1d903ae0a5283ad0a705f9419e86783a10aae420282fc0dd2221058633986ce82bb05840ae8026a0bb41540368292a0ab0a6414985e7200941361c4906ca087002c06f4a598712311452c866b08f2349c362823c88f33114073866b071217543608479017508f604f80a11521025e04b823c97f704fc5fd4c5d85720eb462e502f86ee0f02804c72118bf13ac0c645cb875a317a173c5cb20860b9a614c55707423d243eb8c288e770ebc39d45cb85ce172c1755003873e031c3168553094211748304ba785722e9a5e9cbd320062b027a7c5531e9d062639084eb0311401e0518d268d8b1504362500385520a8c53f46c58c3e1b12800cbfd04ad146e118825089c315347bf8789092a146c2704ffd8a223fc62fd86b49fa30e7c06390e09f8f15840b281ca9f8312843cd4fbb8dde1f827b8cbfd04a13ace1d38f709d0f088475945c39d0e0c6a2dec5c30b7a191265bccc5196e08846664fa98c6a1b4a7d3c6310c2932066408ca51c26085c71d4a59854e0ab452c4fa389423e4a7cec5eb0d593e667b283be9f27031c0804e8f8c1211ca65cccb91d1e426c66d4cb99972085c1118e7a9ecf154c83a4f5f8416384a0abc157216d0b7e1b582df04cd38ae15882a71581330e66e8eb504123a4a16ec38705ba38aa65cccb90416330a7aec013004a04d27acc3870cde189c35f43cb86ca0f2a7aac01503f53d163108646998f08346634ebd8c5a35ba332c4c70cfe19945f14c2d8742155c61690ce9d57142c2794cf3882633ca682cccf19ba08446824e2b84ba0dc20e7c1cf04c9019e0e38067039109ee7088d6304f638aa750c03b010d3a1e2f5806903fd39fe2a883a1112a051c6164c9f993e087c1098dfc993f32841038c9e9903320410a8213195d320670b822b19411de602f877898db3af4667821f1d0d31a6030816c98cf428c86d86d298cb018c8024c638d0e177a5c8c61d1721317e3468c5d82ca0c6a62cc1410601315e2ab8fb898ab002c0fd4c51a1b63e0c0fd806d09e5313e1c7832d077d313613e835905f9080e2b183b50405312e2b180bf0bbe071c0e4862b0ce204fc0608f5897bf0e2433585d50c2318645ef460f871242fa2c3c6110b0e183a30ac6152069311e2f18694988b18842ea4c438c4609a21b6c0bf0c620db2620cbaf187f03146044c3d895643c261dcbef0b2130e633d8590986f027c6934c358cae1642619cbeb077530c61bc85909757154c83d47e397561f8a617c393175d30b67a381bc9853258482a81bc984f0ec47de4c258e260abc611c75f078130860ed8bda983f08cc1d986390a5e2f442f58f74983b433c7c98b969837147c8564c17846e0dc260ac38703ca19b41744bc18aae2f02358c5fb0d6116be0a885ae9827017c0454c0f87fe3932606c3b501823aaa605c66d05d930267b3872297f31d2439a81f506562fe2603c39d037d300e0d582bb1eb90c0e13e835906052cbe06c8b2e97ff439c5fec7310e2d2fee060836897f342541ac827c97bb01b40ff47258ac63d4a0e6c3af057217ec5ee8f9f0d0e1c9435986930c6218d42ef8319063614440e68fcd004a05a25f7cf6507812fb630082668407080c0348eaa97d71d745f2cf491f6d2ede0fa832b1d5927862ef8687176d0fc61f88bb2930b27840a38984965f035c0134585838e16140b649c193822cbc0a18a2497c70af432e4bdf85d20bac02381ec97bb0af43328fa88d6314443584bdb8576009a392c66d0d591a467db839d0e491a3e348868e97b32ecc00580411f0e11625e8c29517a20a625ebce591c0a082c70a4bd587260e3c5124bd385520abc52c4bc987222f225e8c06920092f3e7b283c281e703cc6938e2301da358a5e6c5fb0c992f261c78ab6978f03dc6934bc5857a0dc25e1c3dd07be114a5e0c0c3037d2e665cc82ee977f08dc2d54bbd838e072403380de97773d2c1dd4bb78ac60ed42ef81c703921a140338fa6803b00740b64bb581ee32d25d9c45b1ebe114a5d8c06303f52ebe0628555037d2eb616e83708d1f1a3c2d54473894211ca5d5c767077d2ea631c8646974f0eb41b84ba5827e068a5d1c1470aa206f25cec5ab0d1607e418c4b9986d609b2345c6810d1616aa141c2830e6a1d725cac2b91cfd2e461c38b90972712845c34b9183ca2e3e1198266970f028c88346338c6618dc2d54b85873241e25c1c39d1f751f3635b87cc96ff0dfc82f4589882216221f6c42907d92df61c290d496f315447fe47c981d61f22241c54109052dde1be9076806300c47504307823e0c1a15bc1d3056d2dd61bf8af692c3155c4b04895873622522eac3890ba92dce2e5911696e30e148654b6f885640025b6c0371f8d097e021825e96b30f7c5cc477b80961dea3d0c38521b901c603887a083e3012c0f84b3b874e43f257bc53b22292b2e29d865722292a0e29d83bf1eca44524b0c3a10d9522562a79066830f156c0c347d58a7a12d42be479d86ee0abc1dd47998aae3d243eb81bd05f21b2a2c8c53b0b21)) (q (ReplayFast.packedGroup 6 0x39fc42d4f9989f623da3b9c1d70ee53ade5ba8a6a9d5f3e640d9414f825e053a66bccd704123aba663ccc71d6e083c66f4cc7844a331a7e2c5490a9615145244ed1872619d267fc3931f8933d65568ac31cfe2afa603c0c3180d33963d2857298ff32fc2b940eba2f203ac63f80f51a1933861d087cc92cb25944b145cf99be104c67043f59dba1054772422b99ca3bb466c822b1da1079633681e4809301241fa41e583ca173a66acf0719a933b62a48fb099b70de47d84cd599da33d467f4cd399b6334c2098cd48fc346043f045f58bea15ca84ed09d0f453326102821b199146ce0ea91b2a373144422c51b7872a1f328dac36b05722f4210bcca31c4e085c7084ba783522e9a541c37f15053ca602283f89e330de40d94f079e0e3c6420a8f28a36707641334cf5882633d2783c421085a3c1a8cbc537159946168c282b1232d3c062df847e92cb140448944c992d612a44b2414f8992053a672cce5044a089c67f4ce599ca08a47804e199c3225628d8cf4b205d46be5a180a112bd46b64e484fd168946ae44a8b14927f24cc49f82a112bd01260258048a3530e7455c42df870e0b7a8d3c53711d946461bf82ab159517f62a485fc978f46445e34e8d9d1a3ac41048cd89d03150423d4cbd9d02332c1028cbc9d03086c1078e80a34b029469551a3995639641118e04a343245c5ba891ea33f46743fc82a10fe9467615782a910d9466e5ba89ea815f02bc01342bb8b8e411a0a7c2bb029d46661c983c0a32f245c15591849c7738ec700400d801a002c06d5195895a2cd2752c0bd02253a5605e81169d071c4c5ba4bad8b8a0fca075c0ef01d631d2074cbad1d0634ac0748caa9d0703b40788c74997f1c740de4bad9ad2343407b8c7e84b3152c12c81bc85c30b845d64cb7997e3a54741820b044632da74accbf0456085465b4e839976085c73e4cbf997e3a0c103821f196d3a0e75d820919cd32fe74a8e83042632fa5cccb991d4a082c1118cca9d4b32f410b8e8097333a9467f82091d8d01261c3804500922e628c9c1431bc946468c88d2b01ea32aa8c8c0f901f631d25e3ce23178e328a8c7c2071bfd386649c82a1125924de1518abe924b249449b4bdb9eda2f6c1b8427584f209d470c51818eb615ca49bd18114a20ab449b4925856224928c6d18f056246328c7c919054a24728c6c2a713f9462e7778d45049e3a328c4c54b0726461e2b9871d037d46164f582ad123944a61ce9128a12b12bc2568ac49bdb0e5c84a43538a960e4c1a94db59bda33640ba8db4924b0a941558924a3070aa4157898889bb151426e401d802a00728c0c2a7053e24a28bfc67b1745005e00b800b027507062a88147038145f65ba8f65205d292e1ca83931495439e14f823104fd3f963bd90c3148f3f9423f4189856a04ac8738a4704120622873c2b506fa04ac62b90e705a9291e1d0814120ea315a4e0c2b522b926164c289c0823f047c1b84985948e26128bdc3b518c60a6c0b6411f8626047a3b0c38f0ec145e66938ca301d2358a8bbd02d03de171c35f5043801a410a8bac00d001603728b9c1ef002e1654162517183b6008c00c81690641189e313916f8cd21afa63bcd3b18ee085c6a3411f823e196c162515b856a429e1cc90a68aa7154c063915a9c07051c3ee435986b2380c0da516d8cbe1af275ac2171d6905861cd816097830e7c5e0516b87064212142c3ab050945a682d90c30d7d06261cd8557028206240de516783be37fa8b2c37506ee299a8b1c37507810bf666c8cdb083a3352138c27105f945862558104a00708c41519002a2bf0e641d08b32a2bb08c41bd86e698b30ad41948c58a2b718b48a144e98b3a13a2166c32905b1094e39786e7059a094a1e8c38b07a130e661c8bae97770c945dd505f803e006482f515987160dc23b0c3250ec1441e04c9106a2af007c00c80daa2ab19ec5bb515386520c028a8c71316ed1d1e38b87031f451d061be87410e8e1c2c377851916ed4486095837d21e20b5428c91209ef33de45bb50f186fa04ac8788b76a29b188486e86bea2970b0418c42d7856a0b5a3f1c3950fc5132e265865ca2930ca416a41618a9e058261dc3791875451e1998f9916ed4516285868d0d65450e22e84a1092944fe06f81caa27700ec05b5137874e44ce1c183cca263187c35e50cd871e0e5459941018e2e1c0c08050aba19a1d42241c3dd07c242ac24146258a821892897c0c516f144b629d8472a2573de40d746258c4a449e33486bca2470d7c18d4fc7875a3f1a701c2cf0596380c128435986f60d62080cc0d02013f060638fc095ef0ad41448af6a2431d143a84e9f87461a1c74f428b98be1c5213ec231072209f437381f305660c5a04bc28b012d0d6638887170e161cc4164c35905920942806c15320191f761cd86730fba225288fc24106b5170e88081530b860c5a88ec3a1175d446615f8370a22f010c60ec5c103dd0a167a487d718520dac60e4281850a0d5414047698d1a056c3c78b811d551d863b48761077544561c783be983b0e8460e4ba387322e8a883c22f04d53e160258f84a1e31c543a282d4a14f051c2a88301214e06f2873c7450e4143868708ae706622c62870c32706562bca86ec26b04ce010c8164f5f803e004405b4e3b9ebe38ea83dcc4514b30ae419e8bde88f319ec5ba423d8cd6) (ReplayFast.packedGroup 6 0x35946b6871f09a211b43a941278a7e0f841f18126999f006c0098fd70051049e0d48d088173013c6678583214a12ec260880d096a23640098021017221e40939006999f02441a3859f0b2e006c00981ef068240147e1404f809e333c206908b19a7006c009808c809f013c467441782aa13ba1fbc3a51f91013e02783f71a16334c20b4d399c660ee470f4d0b9a72342a669c40d199e006c00990230116013c1ef869f098213cc6694d39885210441ef8e509a170f7c1ee8e47083a390220bc417009e0f7c72b83dd1d85105e02783df082e38d41ee84111c65105e1dc8416885f3b942148ed6882f0f7420b84111c3d105e1ef8e2087ef013c1fb83df0822108c72643f787be0f741fb804f085e105c0098ccf081a013c1ef90230d3e13cc2c18cd2882f342c1dc8ed7082e3b62217c3df07ba34e4784842f1e0934e620e84171e25342e1ef83dd1e2e105c77a4d098aba14ca683c3b121f9013e0098597009e07bc62281ec8f57341c771404f87be393c1ee804f0f56341e77684131db51eae02783dd1a121eac20680130036333c04583dd1736190c25c82691a8a3b6c6838eee9a131034027801b199e34245cd8643231534261ee87ab9dd2103c76d404f8f563424321804e9a130f74681ce61082639123d5c3dd0f56340c73047ab9a121904027c0130036333c206808d0b3e0f7c1ee804f081e1eac68582050686401475f404f8b3e006c702820504323b140278efc9a13333c206801b0c962e6c1348d089a173a6410c8ef89a131034009801b199e022c0848d091d4e123c6bb4d099106092c1248d5a9a0f11bc43e4d038826087474c4cfd828205144344cf99e0e107c21a842b1e1133ce208841d19dd33c61c090ca99a73e6447d476b8abe1daa667c3dd199e334c20f8411194d33762148cf699a7333c66983df07ba10ac7204cd387be32a2667c3df07ba391472784151959331e1ef83dd0bf61444042845698ff142c7f446538a960e6463f45b5876207221e9c4891ce10c2e18583df1cae31f420885d31ccd00161ef8e57061610341e9801b002610542088e5f1cce32d401686a30d5239e473b8e3f0b6a194c32086430116023418f8e731cde04240b98deb1ae6016417c84db000933061ef83dd1982390420c8e469983103c2128e5098fb0f7c1ee8e4b081e395a63ac42d19e5174e2e98e5e98db0f7c1ee85b7897e16da3b5c3df07c61daa5e1c0a120c92efe1da90d496e7151c2b84b59872a0efa3e1c49b0b611ee62ad8f608ba72fd42bc857b1ec10c2e1ee8e4a84df174c214826e860b0c2c18247b382163a8233cc0630cf11db62ae857e87eb0fd466946618cc2378426c8e548cc3135c26a8de88ca3122c6b8460d8a7e11da282c04b16b240fa0cec19d01190f9e1f38f7d0f6614122dbc5fb08a516c62fd8bc28aa73dfc2a942e3808e0b8a1f3c5b108ce0f9a23bc3850d8110c63208431098212d423b44318862130425a80bb18ea16dc26084b50176349c26084b50176084469245b78976130425a80bb1a4e16dc10e8d228b6f018c01f808a88ef02ec6964431896a130431f8641017610c46a3821b044a34e46a68b730bdd10c61148d26880f1b6c85943eb818a129c8c44213871214fc836420d87521b520f0c1411f720ca48044035806a16dc0f0406180c200f43b6402d881a17dc2ee869d005a004c0058011041a010410991d303fe4014203868b0c86190411d90351f49084e1f5802d041a010434f804b0425101e20384311e56106c7994431883e10c479344079a0633f420b8cf8842731b4109820719810fde7608f271e1e108c795420d805a10341f5869d041a00fc1fb91d31d3a086420343f7805a0834206803f0d3a002c1f583f71d623a72203cef11dce104476f43f78bba3e52106c5dd081a00b4005869d19e208347ca83f6805b17dc2ee840d0d3a101c8ec869707d600b434f820d07ee474c23b8cc71dbd11de2158ec9041e3bc21fbcf0f08563caa106c3eb19f233747c7820d199d00b62068cf107ba0fdc2328f1d082e107c6858cfd08ee00b43208c7d1a0e3374684824d0b6217fc30687b90f86086466081d5183a07b416383870cc209ac3288bbe9e3b340c1128ef099e333c468184151e3933c6208841f19e1101e34e91d9080e399c761c4111c953b067608f1d081e3cca760c3fd082e3b0a74ece9d1d513ac610382191d823ac2203c5dd081a101c72b51d98bee10341fc51d780be02221f5c69f1c7d00ce237803307d6402a78bcefb08223bda761cf1708223c9a5f7cbef0aed1f863f090b29d833b0c2088ec0a1b3005c86c51d58ad638122fac5490be9474e038868d0f253a8e3c5856e9d3b3a8c2088e9c8c5f0e1435f45d78bae18ba8e8c141073209628e7cb770cf619d28e6c385217d472e1d986d2a393032c7a851c786fa06c28e2c0692249470e1cf85fc87eb0fd421684211dad41060fe81fb0b264102806c1e903d6002c2c9900497570cfc80641cd867a0732313c38b0c4d07061cc81c089970e7c5d5416386fa058a161c2c309950dbe1b7802b0c120d8c135473f872e1cfa04ad07701293f661cd8fd88e0f0f543834acb86fe2b2a8e0cb370a0227228dfc39b15593abe1bc8eaea37b32f4746509d8a9242742b851bb872a0e441c78ab8a3030dfc0d94fbb9f7615da8bccf9911bd22d647088b511ca)))) (q (q (q (ReplayFast.packedGroup 6 0x7fc315883116fa14e446785bb107d2df6459849b0c5614e48db884d83fe2402418c8b3093607fc31588310a7246dc4804831906222ba421cd4d02c520c631f85391166126c0ff85a50b3e18ec421883102c61c6c3d7884d0ae520c68418830908713e442185491e2620c43178385074a1a9c1e448b383fe23445be4843908622cc2a38f1296fb233c477c6db120123460ff85a50b3e420c31d48bf855a077c69b48a98182419a2dac0d50b69225e04c811290d7026408843f787062fa41fb485b87220f0242bc0a11a550fde1fb82011ee5213605c88fb0a92240241fc90119c22192417c5490a9621aa411c0d5202d205629c8f128f8b33041ef83dd1c8639342098e588ee70ea45be476b859e3aa22dbc5b711a100161ee80051c9516de1ff88c4882f1084675420d87be0f747268e43082a32aa0ffc5b70ed607fc10688f683ff07fc20b420d8b6e07fc10687730f8a10342b383df09460ffc726883509851f161c985450f8a13e4288880d175e129c29c8f068f8b0f7c1ee88df0bf6114c76d849b00e620541c98545018a0ac436c477383fe1fcc010801b01ba08342db876b004a1f143b98f9f02e11dce10681ff0042006c06e87f30f8a16dc1ef8773104637846ae848f1bcd208e42b820d03fe008400d80dd0fe61f142db83b707be208c871852f0a3e20bc41f904d10a20c9471a869b1dea4614710483f89ae0ffc247885b0a22398a417c3df1ace135c1ff8d6b0a22216a411c8570b3e006c4268f8d018e07d46b047c58c72225a3b9c0250036004c0108f9f0d0e0d0c31c8773063916de0ff820d004a006c0108ed71e3a05a406e85b70f8a20bc3f98823107e225e4268869818e0aa46b1483f8c7214bc7cf86a110ae0cb467e8dde905f3c74010801b01ba3b5c012816907be209c0a181470fde20bc06286871ace136c6b8482787be37846ae848f018a032c6f386390ff51f162db84f903fe3c74010801b01ba151c1068ed7004a05a441f881710d2129c06283931aba06fc67e87231e9222fc37687a31f3e15bc3158f428b6f3b5c0ff8f1d004a006c0b48865107a23dc27e919283ff0f7c1ee81ff009e16dc46f41ff8ace331c3e28ed70a2612fc009802103fe3b7c77a8837017a209c24f91a483ff08342b38cc70f8a3b5c28985fb0b3e165c00d80131dea07b40ff86870d42401419b8e3a83ff004c6638ed70ace144c2cb87c51dea07b476f84bf0bf6167c00d852f03fe23b424f8bd68f8b331c76b85670a2612fc2fd8f5d041a009400d86a70d32177c29781690f8a127c44b8edf106d225e76f866b0a7223bc44b885f11520e448e747c587be0f747268de31c6e39647218e5d1b4a04640bb87c49aeb197c77a4cc7998e1dac46f91790a72151c251856f0f461e9438988f71efe013c76f83ff11da11745ba8491110618ac77a86210d46191a3b5c50b0ed533c61ff849099a70ecc7534cbd9f5a0efa41acedf07a2120a184c49f0ae50836106908b119d098e3158490841b098c10684bf0ace0c2441a804f1dae144a636c3b5053520d625f809111890c26131820d097e159c2cf8597004a006c0098309009e1dac462883522f2334c1a0834702da04ec0f79005197a36d2184c6a10a26177c762420d84c60c2446783a921160a6c1c2905721960d1c63686a70d4208343604c6d8026165c0f7859f00364014636808d22f232f4774420d8a3e0832437c013004244cc75247b19e0e3eda131c3090b3e165c00d801300423c5c20b80dd119e21bc3d881ff109a0a9c0638d7d1af207d442b8cf103de35d4131820b0116113c6bf4f278a721e6a437c01b00420374062801b0f620ea4899886f1ac51ec61d486390a5e3a9c14b87b106c2432a437c2ad054e21ba78ec025003600842b186e1076a45ec89f44178042105a78bd0bd100d3c4e2b7878b02c53c1e38e856e9df30ebc1a086872246421274ac39d239d0c2618491cd094e3b7c403438187020ea486243098936165c0098ef90752127c25184a711b2203c74a88370a720c2443e81ed1e0e22dc78790d511513c3e19781df056a43c2783c837004a004c6788133115204ac77ec1df1b3133c619c8cf086130ea424d84a7101e128c46c8e95106e151c1c191370792217c77e88a902c61c447a48fb91f6e22dc44b90e3046614bc29583089dfb0ea41c190c4831b04ac0c64e958026008404291331d293be624f88c89cc33edc22e80cb093e3d4220bc5631cc10f8e1ef83e30a16158420b4ef58716188435f4eef87164222773c1df05563a2276fc4b907c315041f04edb8bf644e276bc29b076a3b161ef802500360f8c349855f0d0a059c27b4ec385421a4611880cb0d213b0615c8e989d6318848694ea78c720a625c7c621171d35de1c08d769d431a8c3538ce69d3b0ed487e4e998cd639de1c482ea8b9f173c210842d1de939ae20a8cae868b0d140484e618dc20ed45de4e45810a069a719cf65036135de1d390c49acb17ec327400587be395c00284131cd535363c5851490f3236405288789a17450c7bf87109a131fcc7db87fa999f15c42b987c322f11ee625685728e1f1524203446d8e1e15b21f0c3e107ba439205cc46d0bf602e2236c5830a7e02e402783df00360f740108643098212d4667857f101a23643dc85430ab2157422e88e511c2037442d86b7018a0e845d78d6b1ace) (ReplayFast.packedGroup 6 0xa447d81ff0009049e2658f471f6d008619d902a80370c8c142401385620f0a002c005005223ec00991a709620f82009c01b000a144409387a3005223ec01089010db6004c41787c2800b049c3d1875d0e2200140108901072a00a447d86db002620bc29c8379036615cc1e080f9101a3b7c5f44127800a00844808395005223ec36d8013105e006c1ef8f490fae1c3c3668671024e06fc2ba813f1d5614e41bc83dd11c222d426c83431f5e09e4142889287bb006c288802911f6008429c8f49024e15d448087d70e1e1b6c009882f07be0f742d8849b0ae61e943d787130ece399c72b8e4b0aee16243f9412780262192002c02911f6008448086db0009036e157902e81730de429c8025894e3ec2009c025004200a447d88ef005223ec00d83e30fee14e441a87a30fae00843d287130f5e1d9c48084070ce20e5435b83790fe606cc1e0832301321fec1d68153063640cc159835f06d61d64121801304ca220a009c597002607ba027c0d522010096012801a8053201c00d402583fe205a010c029119d006e0148025003623ec01086db119d008600d884d11f5006e05c804f0036008409380db0af2120a06dc53f009e036c1ef801b1ec22f9c5f88f77091e2e7a241c0dd0915009601288fb0172174c3f7802511f602e428684828fdf009447d804f10a1120e01288fb009e129425088d9214a120a09ac5390f2a3eb43f940258052233c0128013026a07fc3f7881f120220f41ca854906f214e48a3880f0f5e1d9c41887f2901f13e43e1c7c30ae51fbe0ff890106f2009400981350a72013c2a483950f2a3ebc3d287af0e261d9c40787f310620ac43f7483186460cb44578ec1117916b62d687a48f8b03541d88f8886170dd419983be841b0d4c7f182792139013e01488cf009e23ec0ff88ef000a20c2027c029119e20c4027840d061614fc85c85790f8a1aa41ef801b00260f740468d39041a109c2078ca8906b15c427c8cce9063237c06d8826800b31f400247f386f22d62245c48b01b61fca13ac0c104e90ce62b18faa84f70e8c19c427584ea09ea014c0290b2e004c048834703de188441f4827897e2f323dcc1410ca51c162a487b88b3f1c142b74029805223ec8e6908b1062167c24d801b0026021c41a85470a72209a41ac4f91db6207a418c02911f6167c2a384b90a72126c41888278ade1e943898827110520c62cf84bf103d209e5ba88ec903f13e402788de86730ce4819480f82c620f23e0c3a10ce90c1e183837082cf1f040b38219043a081475d416782ce081c74347ff8bf61aca3fdc90111ee225445e47f78a92151448246d387521b4a3f9c7f71cb6123c6b4448b81b61fdc244848b1add167e8e6802911f61fcc5f4859e8b4b11e45cb459f805223ec3f985a50ff6167c02747fb8026008405e81ff01b6165c47288791a8635546ac86c91aae1a7c6a581ed04323812019c5b300651fce2fd85a581b619322bdc39f0c5a031c7b34029805202e42bd87f2886710642198ce8805302e42d285790982008400984b5016e00a23fbc0db07be39346b3848d1ca5169606d85a501711fce06d85a58c9a167e354809087ef38146648cd681b720d406d42918436081410e8ccc81b7036c2d2859f070a41a47bd863a81b723b429d88cf0522036a014c01b00523d82148c3f710620a4447d84c10036004c01090a5017a023408b43f785221fda1e5ce7d1d12083c65d41679d5a082c76940db852223ec315801b0026008405b83f701b60f2c3ff863901be405c0b3880f0ff634243f9845d0e46032c2aa90ae82cf0a4447d8021003618e406f90170ab602e401280a110be1cec2878167116e20dc0a088268fff23c4050881e81b70fdc3ff849b0042004c05b829111f602e400d8831094223c431c850d1e3a036c04480e890630a4440bc8fb100f143c05c47ff852223ec05c880f093a20c21fbc29111f602e41ca83f7100e049c287850704261fcc3f78817239e1ffa428c0b9061620c6286880c900f0a4447684ab11be1fde47d850d01710fde0108013016e0a4447d83cb07ee203c05290a50fed0fde14888fb0142027c852887c879702e4695857b0af22e2c7b042918c5620d4418884d19560a4446883cb0042004c05b8539198e215c46443cb901e201c29b8cc685232134418883503fe16942cf83f70db6233c14883a70c7603544374291906221342a48cab05220fdc36d88cf0a720e148428f5d10b221441a383cb1d31216627c804f0b62237a428c56f0f461e947a48713107a058c4288fb9114516de1d38f8087ef32ac4594291995621343158539198e167c2d281ff0c760fdc14880d5018232ac4268831106a18ac42c90c90b2e004c71188c50b6d21662a4885911922e5c22e8f50918b081410c834b1d7116de0f78e0487ef167c2d281ff0c7632ac426862b07ee0e9429c8cc7119d0fde41a859f0b4a07fc31d8831022632ac426862b002600841fb80bd022a021400d82330a7241542db8cc7118a142c02743f7906a20c40898115010a14e41fb8cc08b6f0cfc7b943f78b3e16940ff863b10620454655884d0c560f7c72683f70b6e331e36d91b69983004c01080bc97d3127c5f44cab906a127c4764be9894623625ebceff1dee104c77d4b7d9dd63b642098ee09167397c418c8310c7e175241fc38320e244ca418c8b30936)) (q (ReplayFast.packedGroup 6 0x1fc41c685570e3e06fc1d283a90b4e16840eb863b04e920e631680cb218d20860ef829f1d25207e2a58c069023197c3f8835d0d82150429a83a507460ea41d3838d10fe23f4408884f1142229c05291810e223d248458c57105920461bd86b7113222e4474823115ed1fc60ec81db070a0dc4292885100551f4606a82928b530f2c295ccd104123ab2266c4b9022d12f616988aa896f0e2c8d941cf870600440ec81d5003e073c8d9440983ae076c3e84189974a427a09cc673214d04ce25d8bcc81bb19cc468408981ba16a40118507099a004428781390a1a14fc00c81d5107222ac46d813310c206a42ae85b70a66232c19981890112204403b8cb10d4e32920c4c5a7003e207c231413391b623cc4558839003216842048011004604e40db814302d204ac1ff8d8c81bb22ac29f80110046037409987f106fa20e409588210312232c25b8099035e1c447a48ed120d623ca0c4c53f070a42a484288fd11720cd40c444b7907204ac2d085990022006429584b7097a0fec46d8f951b42368c2088da68a570e4c29f857d0ab223cc8e7853b0a5623a2410c8d51022344404f80a110fe0f4447447f1904214fc2bf855d21261fc2410c0230022037409988ab0a7e21743b6882090bb23b429f88ef01421db442e48ef8256039c46a8d1091db039c46a853f07a21db441088450256027c68848d58022007c3eac0b507a23d7a295c53f0faa12d430f90ac81bb14fc3b688ed03b2076c854857f0a5623c447b834321ae037446a83ab21620dc4401838b00b5235646a85a70b42006400f888f0c76039431680cb1b010376478839311560dd429f876d11da23dc1a188ef003241ac2d0857f1f0e150c29581d903b6007c71c8e3509ae13546ef81bd1c7a3d2418a875d21620dc41dd80dd071644448cf48ef8a7e41ac85488ee91ef23c429f90a920d622ac47b88ef92060df42c183a1216212d447748f78a7e41ac3b690a90b4216a434a8023003205c47c386611c9e399426d8de491e314fc3b6886091db0c8c47690b10a7e07640ed906b0afe14ac1b8838b11e2016c40848f18022006401181710276068a476c3230a7e004400c802306ba1b0c09d90910b0623b40d148ef91d230e4408478f82b61e3a476c171062a190c35948df8dce2dea18bc37d228d016e073831711be23b4179834110e60ac402d48ed91da23ba472c2af1a4d237e47282ad11b3237c46c48ef83ae07546918d25040e34a2472c0e705e62392476c011003e02d2472c2ad00b5238631c8294890b093470582491c510936127824d1bfd0c5e18b80e705e61214156805b11b1121604c80e703ae00440ec801903aa0bcc7e188d900b60ac415388e110e621b41d68bab052a021c3208bc680b7075c70881d51bfe075c7e18011003208246518e8b1fd6022c04385d9090a3774712840d0332388470f805b09ae36742dc870691c3039c15882a710e621b41d2905e91b3075c0ea8e011c26081470e431781ce075c008801903b607541918c9f010e0c5c0738011003207540eb8c9f0116026400f88d901ce004400c81d503ae327c045801f040e088470b844f1c2a03b406e8d6091bf075c0ea918f1c2123666fe82151c12113c70280dd1d2d234615a9152919f0c948ad46d78c26233c36b851f0a521b0c1b08606919f0d741b386c30a46181a464c8c9192e37bc0c08d8e91932324646817b1b8123260bb817519c5231624f891e917b33cc67448b78b560adc2ed8452816f0a6483b880c802b005400580b6916b2e340de481f8aba207a459c391054245f23e7c3b10f9d22be6858590894b153425283ff092d18565f28710847708ec30a4493975e129c61f4471895e14521f2c14309fa09620e1c2a91f2503fe1d880d5038501ce22e84a10e061df437680ff08e2124c03983e507fa115a451c62b18591c7688e871d08d5224e27e85708e131c2436a488389fa1b8a43ecc69001e3efa43cc09f200243e2437c379013e30948c048658db60c2a2fec6db0bf90f861198f8905263dac1f0826490bf0de471987f290b318b43e648579e9215d2428c60921a5213680481bc907f47247db45fd872a17f241ec5dd0cb616aa41bc6c10a3e149436a8f6d07d120d62b58e068fef1a340ad8eaa8b37166c19e82b90b3a164c3fb4831855e2f3c87647098bc61b0c300813c830f1a1c0c342f580d6101215bc6010bca16aa07ec0fd0e0206ca08dc11b05ea0adc3848148905f1a1c7d0481f8a7a12dc2c048178a9632fc2b74005800a3082407c00517b50576002815c8b5f00142d7480d800a2cba1b6c00506d91a3e002868e812b001404a43e9800a0fa2403c00522791fee00290b48fef00145ce4633800a18ca345c0050d15057e002815e8fdf001488547d3800a44323e1c005221102a600280a88eb300147e6413d800a04f22d5c0050b55009e00280268ba7157c34286d0821304246094047808e40722d8c03f03dd165e3b38589864a4452245ca63014a2bfa0cdc0630335120e8ae875e88d7129c1e242558fa63812057c1df04a902ae00280ab015d101e6ef8ca502ea367a1f1d1ad168d0f8600285c722790f7e0078fee87bb190c35f43c387860f746a984671aa10f76235846f1e210f0e7988d5b08d23c6a10bc217078632bc1078e16878708a41088ca083ff366c1088da880530cc415583c2800b) (ReplayFast.packedGroup 6 0xfba01ec489032100ee0258e4917e6408470685b900c644942f08c6507560bcc01c8dad0076018401e87ad050e041c04a85d91fea021c72a840d08a205347328de900ba011a030c44f173500f66b8803b00c6397401e806103231f2c72a40619bd201640258e4917e6408470685b90bc231941798063007236b41fe840f008e3994228819d09e9011e3308706807b2fcc8108e0d1ffe111201cc3d3099e00e4659819b007a1e7c73286610322047201cc03907a601846598047089610f42818e64808f018465983d3099e2fcc0388e550a0a39943288e0d008e01a45c18d708ca3087c5ac450580c232cc1e984cf00e2140e3308fff086d01861e984cf0336113c3cf8e6500c219821e9c50507a6140c659844f0cf1140e0258e491ffe37a422187711f2e1aa4732842b02fa140a221c04b1c921aa43528e6516de39d21e9ce5d0a0a00e46598679088639541e9865097171a9473a40398a0a40e47068e5d0096392421380391ffe37a43548e790d4a39942b58e7502fa3fda282c4f5086e32ca27acbf320423834222ce3d043238ba21cc21d1c5d10de71e82251c5d0b961148e2e840b0814706404b809638ba084c4371f1d017e7c78e1a8097017c734804b1ae20b9421c8e550212111c72e82111c360f4e3d683d28437089c10d4109821216fc706443985ca04242228e0c85cb10e4659410980be0874734404b80be39a4025821d1c19012e2e6804b17e610e465982e500c61414084901a85cb017c1728e68888b173427a443980be08a473442e58422386a084ce550bce042202fce2f00be39541728cb30872111202fc05f1ae22e2c5c18e5c9717017c3284b838c8204262478e7080bf042402f80691966112670d820f1c5d086e0ce8e3c821338bc0848e0d043632cc5f9903b088b083c70d421b889216fa084ce2f17063974222821b196601040844b83840a386c717821b19660b943d683d31ca92dee10d8cb2965f2cbc71e4205840a38ba5acc6a91c792cbe3548e6495ef1a04160831a805b1abc01686b485f3003c005816c8293046417c8177029106ae0d580a906dd07de1d5911103ed22ae4558162920b08cc66943e19f0a11fa149c125036907de1d58233052607dc1c583e1015206ac88c43e187160eac119836f0f220f82481c3791f5d24061a48e9891fb0de43ae875f1e921c4c2ba8179036123c61cb88f091c3129c47043ef806e0fba47dc41f19e523de2128c74907b152c5c1478f83b620f22e0c3430f1d066e228819a806b0b4c01a45b18b8216c23bbc43f0eed09f6150827c91e70e5c625425386f6094a1acc37f06b11616033858486070e5c18148f1854a2fe2477c54f1fb101265d680488ec30d948da435186ea1d82164c351059123560518c3c91a70e7c7a748d187323162463c343228922e61a08e9e91631e8c7a4912e8e131c247d548a9850a1d72450c3a90535227e5c0831c913b32f42b8485d83b6075c458484597ca1e8a079c38b01e512de0588c4283b3076425b862103b10dc61d9837083b3075c13a887311a20a943fa886d0fa21214422888706f2076442e83ab065621c242ec85d223507660eb81d9052a0a4c31588a8911f2e5c13c90ce911718b4739487b856a380a3eac53b1d5d09b60eb81d50796081410d8cc4839f0e4c5dd8ba281e718848d940b58e261e94235405b839e0224073801103aa007c02d808b016a03cc13688a11a4e07540738011003e02d44508d23090a1f54157824b16fe231a3eac87b10e6221c29d84ad18621b6c2a490f284db073c02d81d501162344136448583ae076445c426d83aa016c045861f0112073c07981d703b209b424288730a720de425388db1172221a136c0e70022007c0ea805b011602d469340f381ce004400f80b511a6221405cc2af186d022e1c58b8e80b7039c46a808b039e0224136805b01e6030480b87d50a8e031c447888b113e46741c786db01711f56063889c840f0c9456540f384da022c0738019003e03cc45080df1a1903ce13680e70b4e168400c81d5003e187c06f8d6d202e357c686824f0c76221c75e886c8117039c008801f0faa039c8ab81cf0112004400c820704da228407980eb0962022a136c1d903aa0e2c310826c840f039c8ab81d703aa34946868d2311de030c103889c91df463469342078186223c1c9853906f20ac410386570365073e07381cf04e9230605088c091db0de45f748e985522302470c2a3018e3c9a46dc39511b516461be859091b71b6c67648d185620ab4439408984260222460c81f018630223b4c3430ed122e61d988e0916345c41a1831891571c4c3d28882914f13ec37148a1813e028443d48998eba1d7c3858713048e4602444c55b21c521763ae8f490fae2172126c4851a5e0934691824b1a4d21fe2a58fb890c30a841dd485d972e41e486748538a8244c2427c2a115951f460eb81d907621f42424c5490d9920ae377911e8fe31d943ad846a84eb41bc13a42738fae1c2c13986cc84eb1fc41d283a3074e09d4422884f10a6204442442758fe20e941d183a904ea22c444388c1113e20460eb81d5053e07d40ef8e7a84eb20443f883a504ea21b484583a3074a222c444882b0282217438f909e90bb0e8c1d2888b06520ad41bd874302560b6213ac2750fe20e8c45c86b70fe20e3443f89c11155214614f873e84eb))) (q (q (ReplayFast.packedGroup 6 0x19d21e5c2011199089e1ce825e840b0f6c1eb83d9044e03142aa835704090db686782f1891a2e5a172c14717461b9426f42dd8c960aee33180688403080447582b79fbe038e25a853d0c3e18942c0852918363ca47404045808a038a126c4d912c1092641d84ff11e908061008fdf212609341248812849b0934405428d8a7e15fa13acfe909de1a241784227818a089a100c20111fe156c871850f042609d40288812850f0e441c9884a84eb14ec7ef8249106609d444888a5054209b61c88260849312ac1244201840209b414385070d6e0f6c1ec853b16ea204c38880530eae153c433428790264294029884684db09b412442759fbe429443b426d9fbe12ac46e420189f20804287883a8403080428388f48403154410086e51da109861bc83330cae2dda12fc0cb044d097628690a8849b1284124c3d507b230c429d8bc2844f0f5c1ec85551f2206fa112c7210dd6080210dc2a91875086609281a684230de461c40ed87b60f6428e87270e3606fc07681b2840b414c3cb420187b60f5c0a184de83b7151c3ae87651efe1d6c24a85170add07661ca86b704620ddc46f41d79e921f5c44741d5857239da0c8c1910a2e15ea0e7c17103571e2c2c8419d846643720cdc3d907b61d4a0ccca5b0db629420c8c39f094e21620bac2a91f6105c629b870482bf0ddc46d415d8a761e6a0a6c6210c9503ee1d483850a8203ea09ec347026d04ee287876c820f2be409589ce802300440d540fb80221c2207ac011056d03ce00888b681df00442cd40ab802202aa05ec01102b902a600885ae812b0044406409380220db2046c0110d1d022600883e8810f00443fd4069802218ca032c0110d15018e008815e80c300443f7405f80221f4a02ec0110f85016e00880a880af004409e4047802216aa013c011004d00de1af86b90cb9008e0ef84a31c09007e28f81c6803318b4348401181e609d4465801101e6022400c88d8802303cc0448019003e075c0ed81d5002206640258fc31bfe367435284bd1c590046008801e80330aac03040118032004404685fb00b9007e079827500b6075c0ea8023003e200c3f5805f066e32e401b80890bf61aa440c88090a02018a00fc0f304ea232c07980230112011c0eb81d5055632e42fd8057003e2104471807b1945015e0ed8bdf006e0cdc198882c803f07540eb8cb9198603cc0118089008e004400f86a900c615ac1fb84b90c8602f402b406383ae0754746404784ea075c0ea8873110a01844128cb9066e17ec01b88750d5201ec2808cd8804703cc13a81d703aa018c6618089004621cc44286db110e1214023886d1eae21c2011c1d703aa018c66180f304ea016c0ed80231006206436d881b090a011c02587f9100220443fe402383aa075c0318cb900460194321805680cb045c011c01103aa075c0318cb90bf616641fc81db01e6012c2d385a10032008c00f80bd0276150430f90bf097211ec35e864b06ba14b429486a30d2e1a947ca8ff309da10240d287d102e1018e079808900c20aac07982751195018613a887303b2221415286db10da1214443405f84ea200c15587f480bb075c0ea8fc280af075412640538aba0142023c3af008d014629f90b880970d245ef40478d261a1c631885c807f0dd40e7403d8662464201dc0a517fe2dd201cc3b122b100de0eb81d5079609b429540338c9a180432740319c5e00c4734804b1c9200cc2168cb30826395403284291cca103401d4033806e00cc659403780620b947344033806239a401e80331cda00dc70d8063007239c40188e6917e6171c01f82bb1c5e07bc80d826104ba089c2f68e3d1caa0b74182848f17620a346b840399c5e00c47348bf30452084410e82271966386c7068e3d007e09841004033806239a40258e491c5e08a4108821d044e32cc70d8e0d1c7a00e469987c9006635c43d68e7080730f3c73a8063007200c4734804b1c922fcc12f82011ce217440238e55087e0f9c72e4047806239a42e880390912397422687b31cca05cc0ca84011bd100e60188e6900720b946594039806239a401c803d8872383201cc039006e386c03180311cd200fc7178227043638f473290230cc213cc5a9403b843a086c01f8e0c8073017c01bc0311cd208447174035832e21f2018c0311c36081401a8cb30b6231148244035889200c671780351c1a00c45bd4035806a00c46598bf31c5e03d40778d331ae2010c034901c806b00d40188cb30096392401c8dad006e38bc01d8d7100a200f43ba86fb00fa08942158b2e807b00f4717403b807600d40188cb30096392401c8dad006e40c472a841500ae01f437b8f7d007b00c46598443044a38f201dc0311966397401e803b086d00f672e8cb301f638ba01dc03119663ffc6f48053009639242138035007236b401b807d0dee3df45b68b8a806b00c465980391b5a06040ba8e3d1ffe37a2018c04b1c9200e46d6803717e64084706803b1a6600f46b880351c5e35c46998e5d0096392423482490126044c37e82190ede38f40188feb0846399201ac04b1c9200dc3218e6d08de093c7178093006a1bfc72a87bb0eee402c7384035849e012c724846f006e1f2404984110dfe399439486a3006a39d201ec03b1a66012c7248bf3204238342dc8063007236b43d68e2f1ce200f472e86431cda11bc80587bb1f36) (ReplayFast.packedGroup 6 0xa0c3ce416d98060a3c0b64437856a37b2206cadb11c22a6a1f3c4a703210f6e157893687b3281447089f287af188c7da43d581860e7403a82a70db10f4e15382ad14ad0da61af85c286af143c854431d8a7e04ea178c62d093e41f214cc609007509c638f87210dce1d34138405f80be193a13dc2a10031097e2a4849f044f11747db80cb0c5a3d42112c39506ee132c1508f3e840b01a414c4201893e079e3168cc683772dd419187110e261f5c3d290b30d9a15cc2b886710c56126c27c8436833708cc1d986390a5e3dd47ea865b0bd6021c7b5418987260a848d88fb6823703846b9410f8a6e0c22084cf4901f71f5c17840f18a760e843ea87991e3103b63a48735071e0a940fa8c4c80fb17a41b440078182309a000c00104f5000e0f38c0a800300047fd80030bbd000600088628007089c1eb822480030804113853900022fdc21c4001844e0f5c72b822707aa392c100854b044e14e412f819b0f4a15cc24d83d907b61474393810901f610ec000834f06f206fc0608cb501e204540c4400181f610ec100854b044e14e412f819b0f4a15cc24d83d907b6147438d87670e4e06cc0d8809900020e4c076811a8003080429c854b07b20f6c12f851d0e3606cc04c81b101f610ec206822703361e942b9849b0e4e042426780010402152c113853904be066c3d2857302122ed40c4400181ce043c100854b044e001c0018001018206fc0dd8cb5073205e437c807c8313081445088048237049427c82010a96089c1c983bf0aea06fc1918185027e03040d281110fd903ee10085390a960f641ed825f0a3a1c6c3b387270eaa042426782270b1e000c172888106fe2dd40d880fb23020e4c1df8575063a0614121835b0596046a07dc4cf031203ec47f431d844e4662172c38b07a20fcc5d685c90d7d08160c48205103904261138bf7063a0424100854b044e14e41ed83d90a3a1d9c1728393077e0cc424442e58402042413d82e508910c76084820104f611241bc82e58ee6233213dc18911fd097e1138bf68213080429c82270872152c2b8835704b204fc3d1878907b60f5c47a83e505ca1374338883b11760d0c1f38c6118d6042418e4205840214e425382048313089c1ed83d90402443c3ed854904be1c6c29c8189024a06c41a786cb0ce2471c221827b06961adc51c84f90d5e19ac4564189888609ec1a582010a92089c29c83db07b2443c35b8a3909f21c7c2dd818910c509ee41d82010a720f6c1ec82270d6e152451c825f0e362ddc22183d307420e6c4318449115a22ec0b2868d04f50f4e22583db07b2080411385490a721adc51c850108860edc1e983db07b2080488787db044e1524366862b0a721e942b9849b1799112e1008549044e14e41ed83d9221e1e941844443919a08042a482270a720f6c1ec910f0f4a15cc24d86b7147213e43af87db06f20e5438783bf0d9a19c4191862b086f1abc359864b0cc609262f88060811b02347f34227844e092438d88ff04bf080429c83db07b21adc2a4851c849309241008539239a23ac5ba8881188a22b45bb84428493097c46642278402151c113825f11422332113c25f0d8e121417982490dba1f943de88f510c608042c682e51746112c2b58723044e1bb42eb84368493080429c83d707b231b42ef80bf0dc2024c341862b040617dc1b4849503361e04124449587aa0f5c6248c5b0b9a30641058c0086d33e1c205806b06d1112e100854507b60f5c225448591761056343873b0a4e0a1c7f38f9f0c6a18c40309127008d0a1e160914e84bf080436d825f11fe0e3c1c88393050e2154370888c850f318c343852f050d097e10086db082a097a23dc50b0cca1754335834900c21a24357425f84021b6c47f847b090a15ac47a8485040213ec46e88810bf618843138ba90126226c12f8862890b23d4100854511023bbc313851f01261cec43182e5117511ee242847a891b41342ea83890cd6148428f86190c2620dc04483650cba1b4431a806088f7122447a847b115a1c448268b750a8223aa244c201089223d445684fb069219ac7fe88dc890b23d41bc8201090a13e422484fb11ba17ec41788bb064a122438887131e921d7c5d183bb10c60a84370889a891317ec10090f916ea204c47584b3010a42fc42986250c3e46e41b086630c8a17947d38046890b08042a2853908f61c443d181b316ea15bc04c88eb093642fc312861f06ba0d8460d8fa701121b5223dc20107b60f5c7a4878909ba19c42ef852f10c63edc44d4415840223fc14d8c6d06ba0ecc431889b217e105447544698d1219fc02344518972044a103c2a1040d080610088f8889f0e3c103421b8c621b5a0e5c3910435018e2b080630395112e0a38ba30dca1392224c83b09fa23d2222c0a9038d0bc617886cc8887422c41d443f8972044221ec38f113910e61ed83d90a9628e221bc3d707b2151c24840fb91d623d4466855f01f5108e31a85d2882b127c11344098ce20d2c28887fe87ef127c2b740d181a20fda200d10107de0fde066802685cb0f6c1eb82e487df034487d43e986be42121f3c3d507b60f646298a3887a7230c8e688d683ab0cf40ea43cb8db60efa124cc0d093108962058e56840308044668225213223fa112c22521160f2a112c3cb21223f7c47a88dd1076092411285b710c508962a783a1044a)) (q (ReplayFast.packedGroup 6 0x1ad2278c237008d068e4a684a9129d01261f985c9009106461ca838f144d02d605a8f1880ab31140c8895b09e2068c0c885090caa1e943d787130ece15dc21d81250b4601544a846558322151c29c830907a2259a278c19109e2246c29c86551292049c33c465587a20a6c4a183b3093e24d42e0c0cb231113c60c8853918da25240ce83d1126a08044a14191832213c429c846b0f4a1c4c1e8865489e3064457743eb8552216a0c8c4a7034614240c884f10a720fac23587a50f5e1c4c3b3857702c610ec092898100aa2882278c1910a7211ac3d287af0e261d9c8828c3108760f44590430b871e0c5a0c8c1910a720fac23587a50e2630c41e88a10832314e423587a50e2630c463683d1160a06440ce8656834713c44ad84f10346128c4b141a389e2170429c854b0ae61e8c7a48575027e1ebc3b387a50e260e4c34183750616446c1918577024a1a2c0d189128d0704fc1bc857722360494345832302ee068c48645c189e214e434185470ae61e943d787130ece15dc21d868b0b82248202ac34300a91a2e28585a28b83168c4a881550b82403a341c5391236151c2b987a30fae31b44a484cb0cf3067449a44f1894e159c1e885d882b313c427681590e3119862a487e084eb05542b08274807308cc01c465b8ce23fa232bcc31154519562c88b3c8ca304dc2d18dae820312b40804633855209822f6c9d90b2226d22f4c5e90bda104c73545ed9ca210b465445e99c82391c2108ca68b47244c095894486e308cc1b8459d8a96461a162c59d058a3fca2cec59d0b463fca2ecc4c31cbd175e3fb85c19f1e17022e8c3950f461ebc84d87670795173624f89668b8f127c48845af8a4240a22d2c607008d163e1ca8864809b023c026441799f623dc20b8f048b130e541cf91be8a7b13944e18325136912be25784ad16a113d62808b5689cb0cb41998ae8858b0b1460b448589862322221c4af2329056e263865c8043056c010417586ea05d221dc3750b1110e63108f6a88570afc8ac43db8a6e28ea1ecc53716c50f0e24f896a85e30e7406582f0860b0e7c17842b79dea00243108385188a0f34108c36721b904ee1be8c388203152c378881e81070c143c880690529002608082b7020242944b685af0276020c1e182af00122a3c10889f2878728bc06285a4810704ec2d7896d0202429427780bb07b600242c783d916be429427785c7159630c438b877d0e060c8c85284ef0a1e10e41e185fb090a1acc334843b07f62f6404185e923710f0e29f912d0c121af433483f3078612840828d4f08562d4a21ccc310e2e1df429d90a509de14fc24d843102ba030427a8e8f0d860d747c543d9827616bc4b68101214a13bc1ed843907b2160a1edcb3f145e110c5a5413b820225b409d90a50a7904ee080855d0b5e25b4852853f07b604ec4b690a50a7e10e42be83d98a1a0f6221cc96d214a12ec1ecc21316be13bc1ec8c310a761c5c3818439072a23544e8826115f510e621c89e287b32a6c4cb8a65072a0f621edcb3f14fa0f6c29d84a109ca1e6a2d2cb3f14fa28bc2d28b4a8b5f25b408090a509de02ec44485af0202429429f80bf08621d3a1edc3db167e29f455f853b1f81171e547844313e5163e5b28a491536028c2508c4088732d942248b5a881b0cb41998ae487b314ec130410182022d9a0cec38b0c42067477a410192da163c08083d1217e0e2420683d908721b6c2c68a9b0012292404f859b855e124a21cca7d145e14e425380c50a7a1e6a1ecc3d907b613d421c83930a9606fc36d871f0b2e166a206c40d0dc22d14229c6db16d110361e884390db61894049840c887329f44708abe8203163c4b68b450db610e405d84ef020216bc229858d8c721b5c871851f0a5e1a0c33e858d0b73018489345af92da038426fc4f51a1904062c78b450db604043708b68820325b425384390b1e2d1436d83db02022d9454d8adb018e0572080c96d168a10e41ed84a709de14e40808f188873163c5a286db12da3bbc28f84df0872438c229cb6500120844524443992da137c5af83790912129c0508c3108721c5c15488e90e06114a296c6270111137e77a8eef0a4a18841c584df04660ec48ac82df0339137e2d78b650a5a137c56d45b18e8e30c22d7c5df017e195431a86310cd2011a2d5c0c7115d169e1bf8c388b43028c249459b89122a6c52b89f314ca10547db8375177629c22c7c58f1689166629c83ea8b2f1c4c87c458f92da0ac471840b39ed2022c1c5861f1ed6010c059902c8b1b02248e5457b817613bc69a455b818e0df445740019fda00022a9c3931871154619e902a8a9f1ebc1ba85968a7b0ac41568a7c8a5717ac34a43db87b614aa296cb4b05522b6a295ca57055229f2282c5530e21140e1be81b289ff12b4460449586461ad221cc495159d0c0e1c88438850307d414083030c5619c436944f5818a031c50244ef8142027c54744e581821f3a26fcc3101421d1a221c4a1018a110a26ec0bb1a4d12f60478cb689330e541c78b3080130e541c98a4880030004004449598722812244c39307222812242c50d1fe1114e7d18a04889704ac583428f9f6e2afa059c3b10352188c1c382331722409c5e280b3051d112603b9160888730245cb443b88a617a45d94095857e025221cc38f15690a3e0348c03016d0a0e15483910462) (ReplayFast.packedGroup 6 0x3ce30080f28abf0e4c45a40dd828a037205bc3b1016d145e1bf887885ef14e42b7409d87220e541c98a08805f027401782f709462d3a17bc2f70a2e1b6c0178569013a14242fd80590cda157c4ec8ad31f6e1c9c38f466d813a1dc42af8a3e8a2f02743b882f70a1217ec02c855f0e0e28ec3b685171341157e2fd85090abe1a1436886ab0d661a4c21186310cda0d323bbc6db0787129c1e14771813a0bdc63687710eeb1b6c5b147718ee227523b9c5fb00b11dc663687070a1217ec02c876d8a720c5c57f470787220e5456946538a7213de1bc889c88830cb438343db893e128c59a42f7967a027624f802e80b319ac33285d50d561a240304055893e271a017c02f00b21b6c02a8ad900aa0bdc34991971346280c2a5848d156611045524059957a015601782f7013a1b6c02c8a450db60f6c5b186db00aa1db21edc6db13b23edc38f87130db601540decb75133101662af80590d0a06f4246853907b511068aa8fb887b73edc22083d98e3e454457f41e78a961ec20dec6850abe11044ea405993021a140de84f90a0228dc2fd80590d5506f6246854707b63c4c50941198a8e15ba04ecb3d013a046412f8b4882932dd45404119813a2cf4342855f0881027617b8a2c80b319a43ba402f87b2194c1c9854b03ce13dc26785390ae61e8c3d287af1e921c4c3b381bd00b2170401740598b82269a017c3930a96268441485370cc215cc8c487a30f4a1ebc7a487130ece06f42bb8f190fe6046402c8149005e0274000465387b2079c27b82f7140225dc50485370a9215cc3d787671412174e19b87f287b32af40f3c4f705ee079c1ec812707b517061bc857702ee446a0f3c5d309ee0bdc2e081e71489174e27b82f70ca6174a37ac791188a466a329c5371456049c5a145d389ee174c17b90eb108a15ca2e9c2f709ee43ac2b987a30fae132c5194517824e2762100c537040113de3b984f70a2e26843498ab10282465c329451789ee1dcc3b887770d26174c31586f50a2e062453645178a963ee40a087230ca61bb428b90728deb3b0c4c944f78ee21dcc2a585370ae61e8c7a484f70dea1e643498ab289ef1e643b887730726152c29b85730f463d240de813f0f5e1d9c7bf855f0d0a1a4c2e9899d0c5610ec22e899b092241341fe84f68f331dcc29b85c10ee11dce17b877314051e5e3b383088ee71dc417b87771c620a844f8477185ee1dc455d89fd0a96267c29b85730f463d247dc869315591dc63bb869305ee1dc43b98a2b1626050429c86528ee70bdc3b885470a6e15cc3d187a51e921c4c3b98fb923351e465bb8a0c8eef3bd431387758cc61aba3b9cfb714351dc64e3897d0a6e1a2e1ce868a8edf14dc4ea475382562bba37dcb7516ee297a17bc6fb18da0bdc36d8ad90df60bdc36d8c6d16c61bec17b8c6d0db601543a9876d8a6e0e4454c8b7f0542182413085d516151d4e1c8899916fe0a843048acb0baa441429e40558db601542a3874f8a6e277c3108c450dee13d42b787478f4a1c9e389870996ee2c2a184c3910e4d0bde63682f7159a14e42a385730f461f5c2658b6285ef31b437d82f70a6e1c242a383090f4a1c4c39dcb7514a91ca65ba89888e1314dc10087088e4f0a84817470991662a6217bc38b0a6e31b437d854706121e8c3d287af0e261d9c310870905ee311438ccb7715490bde4d383790aee3c6435b83950cc20f2c04c8671064609ac117870b05960bdc4cd8c5d13391c2629b854707220de41528fb08e0f0de488a46cf81460a8c7d140ad873e18b436784910ce202b237dcb3d157a272437d86330e0b256c4708a7a8df71bec6368b490d6e0e7c8828a7b162a0dfc5bf823116ea182438885d50e160ad457746ff8e261bf65ba8a7a8df7311431086f72382151c29b86f99e262bba37bc4bf1ac911b623684ca8de3127c4ac466d8cca19b402346eb9b3a387c713826f1c491b968b990548a63193c32585f1183a14c431d46d9922a248c8e8895489e744cc1b383832299018e8688062861f04dc6d7422997020c3c18684f280c73f1c7aa8062841f08a41078eca83fb07f485185e10c8d1b5e2a3908e8a6308dc5f6402b805614c43048ba085c32d8c2c88b0a84cb0b8413246cd8a3e3fe227bc52109ed018e7e38c5500c518ce02a80910c661a9c77a463380aa0244313805507060d1c0438eb10c423bd4290851f21ba198c35284ed046e011c2f28646810f19fc344869b010e1afa2d5c0c711a5156e81b84ec82f705ec641416f82de320c6528185195913fe6818e4e80ab13fc4ad805509fe189c77a86630d5e154e36d897089ff0f4427f8553188a06742a48b3d157a2bbc316855a8a0b14142c845538c4e3bd433186af09fe2d22291c8c70bf6175a166c2b502560b3227fc0550db631141e886271dea067433186af0a46038427f837510d22b4c2a98a0889ff2c1450c84ff1555148e02a86271dea198c3578eef0a461484622819d0c420f4436d863318fe11a411b86070c561b341ba854716c616ac56c46cd960a2aac2a380c706f222ba319c539220a46ec58589df0c662b62357c4230436011a348c5fb00e51a3e280881688831174065844089ff0aa427f468b8196167233cc66b0cf1010602084588d07191c2f8804680430ae434683ab067a0084819867985d642dc08e46578eb2404232ac66d0bee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c27a428582fe1b6c2a58021005e0674142898f00aa14dc5ba87130f4a15bc8e0848f8f9e1bda142c49f005e14dc2a582850ade13e44ca8479070a3f4c84f813f0f9e434c317869b0b5d0a163d2871316ea26520dec4c7229d05fe01087e502fe18cc2e3854b0a6e15cc3d2871316ea24242cc898e82ff152c0108537005e05fc24f85730f4a1c4c0ce81bc82ff127c01783a10a6e1f342ce862b104e030414b8f8f091e395a010c02f21d200843f28a45050a1b6c5164021805e43a40bf87e500420a143198637014602ec69382af0b4e0e845a4459b8726166a31bc63315320f0e31986db14f50086142817f0fca18cc01780bb0ff21ff4332866b0712175403080210d1200c43ff86371a621b241e147ff8baa1994030868900620e24335854b0a6e34ac1ee863f00b234c427c86c90f5a15ba3fec5a30ff704dc68847f9814a1fd649486db12651fbe1d58fce8fdb1f2469a80a5122d0fee31b83fa82ff00bc14290e90fca05fc51686fd8db629120bfc02f0fea1bf436d83930a9643a43f687eb0e223d242ba849f0a6e15bc54c817f23211fb63d287130fd51bf601790e9169200bc3fa87ed0a961bf43888f491f72427c09f8b150d1a154409b87530a6e127c2b78da5097e47023f6c54b21d214dc3d187a51e921c4c7dc8eb702921a3484f813f0aa21bea142c02f0fca1fd414286f10b831e943898b7513e10a162a5810f0f461e943d78f490e261d9c2e0854b0f463d247dc87a50e2643a40a48eb7050a0cf43f6466d86f21fbc336911b0e2205fc42b47f78a92043a3fac19d005d1fbe2bb83790cda061488d47ed8f5e1d9c3d287130f463d2429b86fb0b8317042ba47eb96ea2a623f2d083005d1f8624f88168f6b1e8c3d28f490e263ee45bb8b7514b91ece389869283cf1e9474181e68f63127c3da47ad8f461e947a487131f7217ca349cb7716ea279a2adcb7716ea29a213cc7a30f4a3d243898fb904cb2ddc57442279146209a0f3c7a30f4a3d243898fb916ee29a43d98a5c81e702641324063872e07d487340418936193a017c02f1142018c566806315b2018c02089a300c6127c319802f20de0e1405d916901e604dc319853700c600bc2b3822714aa2acc7878aa481e704dc3b690851a22348c0f380f30b4617ec39184ad00ea34b4381821d02090106017906f00c6010404385b720ae268c0f3c79b0a9214dc0f3856f095227fc557810703c22a820f3c7a30f4a3d2438987ad18ae09e2056cb7509523a8a031c539005e22840318b6303ce018c05688e10ab502b6017806303ce156c1c28633014a02ec83789490b4604dc8b480ac8ab718cc54c43e987d2172a0f3c69300c62d8c01790bd005e16dc0318041148a13d42ad81e70952274a2adc39d0f6205042ad8b568f63415c3d847d58cf63ee23e9cb75014a40023ddc29f22cd1ec62a5849f1f6e0a247a4862b0f46209c2b78501163d1de630a8b768e37127c751468f893e2052144c54b1cc1018e01780630d1e41bc38d877904620e7c35b87b1122226ec4d782b506f60a223d8c7b115fe08c41bd8b21056a0a223d8c9431e1e253a3bcc63315191c6e82b802e85130a24876468f80c600bc2db905720de021c347899312fe26ec4d7851d0e3e3eda347c5b71476021c8379057151a2c8457f8c570a3a1c7a2cfc29f0031156e254868e889314042cf8448842312a4256892a815b077c68940638422156c2b080ad00c512162b384c314c604ac40a8d1901422592113c1651f8e0d043dd87790a121212031c02f074e18cc05d905700c6089a056cb750e221c4c38d87d71efe1e940564227925e028453782a703ea34ea108c55b0c6600bc1c28549210a41bc10882270b8f12b42e34211805e156c31982110bf614243198385012208a48b48fc28ab700bc2a486c70b6e415c043906f0082084424f8227873e1adc2ad823116ea0dfc3888f490e161ec415a822712f5156e113897480831424020421189da127c10844ed8a02097c51b42118a9215bc40a87a50e262dd422e862d107e279a043c3851dea188462286f704223bd43318eb10a3e14843138c45070a0f248a680870d4e08dc276855b0bca011a3e8c67b18ad14761cf86b7138102b62a486b708ba127c28e856f098a13e405647cf8c122dfa3e5c62d09461f323e4c0a11a691f0e2a3878b021d1ef63d18f7f08711eee3468341113e403a3d9c3a3068242141af8c288f331e644c347b19f6e25e23d6cb75149d1e7e1b286108ab73ac47a285210a3e156c2d7427784ee311450c479b9346140456344f589ea277a3ccc843143117ce5ba8a7487f717cc326427996ea279213bcb7513ed03d6778827904ee360c8e28ec881e7280c62b8ab2808317ec25f86f7104e186427480f301ea01041fd47718e4e34d23b6c0a122811c9e05080a512651bc62a3810e8daf2ae48e88a088d27228401746858a022d3a340c1b102ee096451d45ad82ee16b2264c4a70de1021e1c58086895f12bc26446618db61982076c32b01d90f2e1ca83ca82bb0abc0ae466d8a7223f2114c22918a110e624f86d6859b0df4166413d869604f206ec39b01b904d636d813483230e4c0c8436f871610e20cecc4503390ade31982b6850f1a0414340ef875603ba015c0e7005509967b98233074a0dbc1c1826484fb0ddc13e4601876a23ca2b4c37f1131) (ReplayFast.packedGroup 6 0x13f42b887a50e26063c2ad40f58a6e03d462284e50376151427e85710f4a1c4c27b838f04c906ee24c81ba81eb14dc174834f0a8a13f407a8570869f166c52482b9075a06a48ac8235070e305c1a742e98a6e0ba4284854509fa15c43d187a51e921c4c76885af0ba618dc06a81f68c6f2ddc50c45d382c625222d7c1631555142629b8b0f0f862dda174c537072206ec2a284fd0e8e15c20ddc317161d004e19b801281eb14243d240f381e6007c07a81bb0a6e13f43ca87a50e2617f433982e916ea29ba174c2b90a6e13f42fe867107120cf433590b705d2407c35641bb81ea007c01085af03761d943ad87f683770e542a485370b8e0ddc0dd83ca8b8f110453845af81e6007c2e9875f0a131c4c0c7c577024a075207acc4501e7007c2e3801f004203cc0c786510a6e13f43ca87a50e260e5484e856701ea14dc27e87950f4a1c4c5ba8a6281eb18ac310819d0dee191c28980f50e31063e58380f38a92163c077c7650eb6043a00fc537004203bc079800909fa440c00f895f095a15bc3d28713031e052200fc18f0a6e008407780f3001212a427e91030ae21e8c3d287d70e26225475b919b075a142415c833d0cd607541c4904d216e047400f457b96ea24a2284c53700420024226c4fd0ae21e941d3c7130df5075633581d4831f008407780f3001213f42b3895b095a0e2c6228621026e399c72f86bf1b5e144c22686a7196a060471f40f381de142407980bb0ee103ce29b857b056e13f425685450ade1e9c27587a50e2603cc1d3916b21aa02441918075031e05142c88ae881e715ec15b84fd0a8a12b48b5906f01e61e622bdc537004225b444187a50e262ddc4a484fd1aee3d0436c450981de16dc29b802107ca12a428480bb0fd9142601083e5070614dc2a484fd0ae21e8c3eb88950952421451043e592da0adc2bd43a5945e1ee458b434f867a19ac60a90b700ca02f481942798f4a1c4c5bb8279143103ce29b84fd0ae21e9438983e507d21eb413c834f0dae03cc0d94277902a2a9a113cb771429079e06a905d01fd03be01082770a6e079c881819d044e220c3d187a50fae1c4c37d8149112a3adc077904d0baa14841438060844f169c53e41e7874a079c06a905701fe41a41b0905c83cf436c29b8fc5033a089c44187a503ce16b43898508844f2da47e29057044d16b63d287b50f6512a61d083e484ef14dc01082770b6e12a45a588830f4a1c4c5bb85ad029112a613b85b70a6e12a444184fd0f461e943eb8713112a2ddc5ba85ad14d6294437d91c3067a0e2415c86710cf22e522d6cc4515dd12a613b85b7168909de29b8fc5095216b482b8b69110613f43d286d70e260fa45bb82768b5b28cc56183e9169512a629b85ad0952220c3d187a51e921f5c38987c1112a2ddc5ba8a0b188a27a2254c5ad044f290429b85af0ae62ca42548141044e2d4a2d7c7a30f4a3d243898c5716ee2dd45728c4514e116b629b90570b5a220c3d187a51e921c4c3e086f48b5b415c5a24509a2d63d0434943fb8d660c6c18c85f117b90fa61ce83e4805f1bdc1fd80330c32018423486630d550086017802113a90f0e19983e882bb1d747a48c2e805f00841e186330b5a02ec017815d0db643a44b580b91525057601083c30c6616b42cd85af0a1231b40ae896a8a130f0c01085ad0b3616bc88285390a1116be319891f21ea27ba1e1c021005e0f0c87487750b5b00843f28b3c8b370de429c854b072619b42b8889d0b5a09621e1c02f00421f9429c90e9078603547e38b3d16c614261ca8317090a1e5427c86850ee62bfa242c7af0ece1fcc1968b20878714e401087e5167a0de401790e900420f0c5b143e9865a2b821e1c3e907861e521f4c3950f4a1ebc38987670aee1fcc0c28680878719b451d415da1ea2a4a09ecb77142100863f280210b5e00bc874859b00b31ddc26440218b3618cc01790e9004215841d880590fca04f44cc89cd02ba245209ec0590fca16bc36d8021005e166c3198549076214dc2b3890f131e028c2b080bb039234ac5ba80c109861c5c284869080b300bc2cd813d07860164242863321d20fa20aec1c901820572242d0e912e101661e1802f004216bc2cd813d090a028c2a486db0c6615841d885370ace02ec0e48d2b0182130c28485fb00b201cc577871702c5121636d895a878704f42cd8633005e43a454c859b078616ba1f4c0a3017623945a4413d8b360084017813d07d2436c29b8b750e2e1c0c5c389511e1e251209ec02f0b3618cc8748a990b3618cc010802f01760ec42a483850792436c09e9169090a24bc2fd80a114c604ac6898d1d043a34522e4c5470b4f169c08745c782e217163d28713186116d62a387bd021d16be24f859b0c6602ec3e4859b0ace397c32884c30bf6142402c45a79d061e921f4c34107d1166e01085610b6a00ba249c32d150505fe02d836e804300bc010817f0fca25f424986db21d2261a2a7c37722fa0d543e944c78a9e043a249c02f21d200840bf802f093e261c2a485370ae61e94389819d091f2dd44ba42858b8a1724317417f805e43a4010828502fe245431989990146123c2cd89cc891f0084142817f122a18cc4cc80a320ae270c1568399092505fe1d0817f0db60a1431980210fca263c2d3890e850b0084142854b005e06744cc849f0a6e2dd438987a50ade)) (q (ReplayFast.packedGroup 6 0x89c2b7408d865202345bb4049861606ec00f82e9074e413429a80490f5e1d9c2208b3c874f0dc400f8b20874b00845af430b83760e0406e41bb86e2037400f8021074a06ec18584fd0a8a22ac5708aed0a720de41e1843c86172c8c29c8b0106162cfa1d2c371004205ac00f8b5f1bd60e1e0a28143143d0dc620a80dc867b04ac57f430f8a7212a206ec53901ba007c3ba8021003e03745af804916c61e943898577024a2ddc57f81d50909037606e801f0b6e2cf20f0c94f013e29b209ec239004d037629c80dd003e41bc59e40dd85d2007c0f08a2b147e04f450887110e92415c06e8a1e83c3007c17484fd00423f141878b43160a415c09581e1164d0c3e1ec87c085d3008400f8b5e85130ccc1ba83ba803f007c02d8021091a0a242a284fd060e14dc24f856f102a1e94389828b89163c62144c48d026e10541db844b081a03be1a68d9e803f127c02d801f0db6008422984fd0a6e15142b787a50e261fac010801f00b6114c27e85450db61d3c62280ee84f30ddc1c88860831b0ccc0c6422789c21e8a0ddd137044d0236095828a80b7023402d85b70bbe02fc31885370042123429691ad0376151418741bb8a8e09e2046c05b091a0084046805b0a6e42f40dd854509fa163414441cd828a050c50d41bb945e2c5c0dd854b0fa9023602d80210ace023415c83af0d0e073419e852f0a260fea067c29f0a35023629b80cf0a8e1a1c7cf852f0c56023427e828987ee1e8c3d28f490e261e4433a839d16ee2a7a046ca2f05122afa02dc05b004202342db910305d213f429b86ff0f610c3e38d86fa85d3008402d808d0b6e29f45ba87130f4a440c174416d83be0cd46d8408d80b614dc0108fc5011a0c3c5a5816d02910c3e187837102d628b427e81430f82379438f87131d6e19cc01886a1065e377a1b8ca2d14b214dc3e083a70e3d0c3e53e8b750e261e94174c537235a0fda0b6c4fd0e3502360108fc5011a415c837816d16d102361c28021011a420c842816b061e0ba486a866b068e0ce63cf85d4861f02ec29b896d095a13bc1e98d1f1a56112450e8b8909bd023600f802120ae41bc04682e985d214dc34987110e92284c06e8a2085d31f0438f871316ea0e8429b91cf14c5023682b816b026e29042259057011a0ba42b5850116a62ca425f81411b1d0ba629b83f685c3077c691405b80b614dc0108c45226e440c8d6849f0df10b16389816284f31a3c57840ef8a6e03bc256897081df15142b787a50e260b842e9405b804203bc02d427786ce4532077c19d188a14dc0778a2d04ee2bd474a8ac284ef13f429b827881df13f40ce8c451f8a45ac007849b0ade1e8c3d28f490e921c4c13b80ef0c6d09de3e082e901ba284a007d16b1dea198c0ce8c451dde149428f838b0c4205343278c47229a14c42ed8367001e0b1202dc621188a04dc0ce8fc50a6e159c15b844b0dee0b9428983391bae3724187846700b609da19cc79b09da13d2187c5371bae3724233856e84f3050c1d087e082db13f429b849f04f215ba077cfb9235219d2024c5451125007e1878049003e00841bc816d18c603bc44187a50f5e1c4c3b38b75189e29ba077c5c90b8e151c077416d8b3605b42e0888282db1f0c0b6430f803e0c1e10d8eef1dea147c313852d0cc61b4431a8046833718e47cf8c1e8093007c024819b01ce099637089e08337012425680e70a6e0ce42a284fd0ade1e9438982650336466c02480e70a6e0c3c19c419b8092039c13285370672007c1c580e717ea066c622849284cb0994183433980420f92187c4fd095a1514458856e860f039c05d87c88337066c1b840498092123400f41e596ea24ba0b6cb7513e501260248537004205b40f284990a8a11320f2c1e5003d089e2b183b500ce3fec80b81a9070a0ce45b88097060d079680b80c10ac63eac31585b482db007c010816d0a6e07942c6849283cb2bc4095830e82db42f400f40cf91721a1c7cf8ef90bce14bc5ee408d8a6e16b202dc7a30f4a3d243898226809302342728509003e14dc01080490012252c27e91d1123a06a41da85631ff6019c00e816d1779012600f805b012617dc30e81e50dee012202dc01f00420e941d98c0304660e1c66990a1019e004402d9135101d0e960b58537074a0fa40a28dea8a130e0400f44f7893e1a2a272c08d003e008413284e487d32ab41f48a1a874b14dc24f83a489cb14dc284849909ee151427e85710f4a1c4c27291d10f2218e43e24509801222ac4a044f7893214dc2a284fd0ae21e9438984e50f461e24249814509fa151404985df0c3a19c437b84e302c60ffc57544e582c62b7a174cb771415099684b801e844f3edc113408d84ca007c10d8f59011a3bba132c265003e14dc010916b0932151427e85710f4a1c4c174853709fa15142b887a50e261e8c7a48905018203545bc8790893314dc3e181ba84cb007c29b826522d6318c249c54509fa15c43d2871302c6124a132c02104c9124e50683e9153d043e2a58845021d0d3e065912885d32ddc4a042658de214dc3d2871322d606ee5bb8af0831f08e43f740f586ee0dd453440f393ee0c24504401f803e0edc01080f301ce12b400485c50c2d03ce079801f004203d40c783790376220c3d287af0e261d9c62785f28377126459884931535063e079801f004203d45b485370a8a) (ReplayFast.packedGroup 6 0xe2c199812b04f6018c352914d0c8e08dc31d85e703fd018e0b982931611012e00c83d100320e2c051804b068a09dc1e6404b968e00640ce804b16c100460fb80d302fe00441b84027a1fe053c06840198032183c54b801920de2d84013806304820e6c5a3832d2321090600c8a591655009e5b0801901460d140138b4680c700642468b6a80af015c2f5829680332a5c120908b048e2bcc16a82dd217e0224554835f06ba2c44155862d0032285c87e8253161a018c57342d58482422c5798173004e2c0a14ac37b04620f4a129c3430b85091e1bd82412116094c35b82470a82187c16e86bd0cbe0a542c490e105aa2c6456082b50462077c85542d58d6e2b5c1ec8b2a852b091c30f824121162d1c1a184b903e20cc47734253848e2dac044c5410c3e1af433190bf06ba189410d80891f52011a123c24121162d1c120908b02e6009c5b041f183e2291a120ca970482473405185b7048e42f414a8a1716221f441294295848216dc12390bd239a028c1c28b6b052a094c3888f4918ae41a45034295856a0dec1cd86b704620d6c3778252848f09048e68295164a16dc5128b750e22420c7a48fb7156d090654b8b09168e0a544ee833306f604dc0958b2b071e0ad412382a115ae0b7412987110e2a1d1416a824117721c2a19cc6130c32018423481bc852b415c5a38295152d0b762a0861f0972189416e86bc852b0a5458442b38a82187c8b6429593ba0aac13d4293825604dc6cf427b826e04ac6ce4219843206d213ac347070a4354335833884af2b740fa8b3284a72dd45b04247871e0ddc1dd875f02560ad43a18713036206bc16a82d90a32093c12382528097009c31080a30dee0c1c77785210a3e012c12b8b6b14862cac56b8b550c5a058413a8b6682c305843c2818c84eb142c13a90fe84af3d4c521404b8aaa2dac56b8b550c5a117413d40278146009c12b8b09069219ac2ea804b0c320d941b582bd00c201a47ce829484af2a5c01382570b1a433401e4057843614bc871851f00ad095e01380a314b22c2454b90bb009e292c01e423391520efa013cad7152e028c1de83790a76009c5b586b707220a8411880a504660d242ea860904ae1cb439982b30dde0a4c74c423385420e44119406380c63d340b043f7856a1adc39f87510d921d346f643d38c5a23ba1dec3bd14b22c221deca97072200f2013cad7152e10545e482a104620ef41d9848d142e158c74e90171ff60ed42ef80bf00ce024c22e8b0d018203340a5840b0c56009c2fb854d0102418424d849d23722bf21dec2a1058e08ce8708aca83cf08cc02783b103cd04be0978131004d074e8bf8b7483a307440e9870a874f031c062897686b30ef43ae87350e9218020c6c54d08ba127467840af843614b42ef40a393ba429405189dd21060f4c057899313420e9c48840af87a6063410987a10c120d644c487291216266c1568bfd015d0d661ac899487a7424c04886a70c190e9e05d82a3186d0d66118837f053e1f4a051c9dd214a028a164c32b066226a2141c8f10eba09761c882a504b909ee24e883e84bb0cac1dd41d7872a1c4438981d71845028e4ee80a304f6271c4c9825d12220abc1d3427b8506263c12e890f055a09ea141c25d050624240c68fdf1862264438b84ab0e060ac48774283855609ee13d825d93aa09744e44227844e100a12ec99504ba084c1ca803d1361006e5ba8711072a006c5414139856a04e212ec88916ea1c447a49063130e0e4c260853f0aaa06fc060825d007a26d212ec3890d821b0c337866700d2018432685e1052d028e4ee825d06b2264c48889c71342028c4ec8707013e1adc15083770462031c3168fd10506411439b872f04260b244d743599346028c1ac898f139a400c487435987ee063405183590146084c80183d30bd90d6615082310722245429f853b00762b2c35b860906b21b0c1c4890c8147028c4d089c713260a8448883a7817630da051c3a7131e267c48780a3054613721d3c3a71312242c8c180a309b90e9e13283a687ef063448482a90b610f4e38086ce874f0e9c4ba89090186038405d818d1a190e9e150827b81760634693425d93ba014c4ee825d074e271c4c989a112fe09ec4ec43a784260e9c4be8975130e25dc4bc809d04620a841e943a784260e9c4cf898913360ebe1c9803c874f084c1d389b5135609ec4c543a787ee0a941ba839d066230ca12ec2130a7e061c12e906b074e271c4c989a112fe26bc4dd83af13ad0e9e1d3897d12ea25dc4bd8979071e0a8420643a7934610f41d389c8887b26a44d689b308ba032c24e8b84874f0e9c215c2a113290e9e1ce83a7081b2b2c19289bc87a71adc1e943f78766263a1f4c37d0462077c1f2c0a51ee22dd21ecc391064a0ad4241827887a714ec0528359159507661508325056a07621e1c71f0e2616421d9c61516e90ebe150803e874f263401f899685eb14ec78c422785ea089a1b8c233075610aa19ec46302410c2e66a8cf91179089e2f28f8f052d063605080a51211023617480dd003e00841138371091a177c33886e10a720c1c7fd813f031a13f40468afe831b2cfc5918acf16022a3c1508350811b2ddc38a84eb011a063458942278a72037400f802106e205ac1138387091a04dc19e8d84844f12342c6822685d342f406e4227947a2b3c3bc8b008377))) (q (q (ReplayFast.packedGroup 6 0x2ad4078c0a501e103e64fe81090db603e2084c66b07122794362847b14b212345008a0514122dd4389834481f31234504405b8a960422013c027239a03e2013c0f9076e009c4cd805b154505fe8e682e881f3009c4cd8a9f01f21b6c5558089011903e6001802713f22a7c2cd899a804f41bc013811f133e017e36d817e804f000c07c899f0a720de424689a7004e183c0108298804f25dc2a585710ba241ec4ce40038006009c02f824121162a7a120cd77157907fe3c590f880bf009c0ff8563050609045df80911336023402f85de84830a0c0ff8027000609044cf428384ca07fe01381ff1aee266c8e680dc83ff009c0018a9f03fe267a02fc4b91f5618d47d9869f00bd07c61b483c6804f16dc013800315dd065e82191d682cf059c7428c80804f009c0f883490dd2024c10185f70caa3fec0cb8c8083e3009c00181f107022724120c241011908462fc83f083e30994013c00303e20844759802682c3117414f9060804f2d241488027069218b4335860f1ffa2c5459e8161166d009e0138b44842335dc0018211188a257c4708a80842307c40018c4508f600241a482110c5a183c3358a5912b23ff44a5816112ad08461a4862d11c20e2433590bf14b23ff453c8a6b02c229da100c4fb166d07fe30780dc83e3000c6bb904d0a8203744e440df88ba037a07cc60f0091037e88784d1092102be27e89de800702bc0018aa4815f000c06f80af01f23fec80b80cd015202040608725072214e41bc80bf0bbe18ac33880890a8e07c424f84390f021e1c37687130ece1ea42bb856f024a13e40d38323054a0eea0f8c28315c1019e7fd9017019a02a4040814b076a158c03380ab099903e607c86db00062c2a07cc0f900060a942a383790a720e441e08cdb0eba127c3eb84cb160903e600181ff0c3e037c00180af022e12e41c8853906f242fc73781f106be0d74707825301f20c241df832b14b903e63ae875f0fae1c4c26581b3049e29a2057c00301f2080404689af18c60e44057898b05420b24565420181f2090406f40f9800603e406e89b5040226ba07cc3790a720e4400180f90db626d41e8870914d21c4c150875f066e0eea07cc00316160de41c882250c5a03e41e8898a833302c43118f01096d000e10880df0c1e0b541968003076e0d1c36d85d515a631143048b7f03310d1e1488c4515aa0d1c389834515b10d1e39d8acc868b1f6c44a8ab2865b0b5404689a1065a12344d3432d8db6269414c86e30f4a1c4c622872885ab009c0104003876a158c0014299934613f456a429396ea265a148c3ad05720cec2e14211891a0842001d0171ff6019c066812f0152024c1a48002848312e404985f70c36193a108cc4504220e2485f86db0baa182454c803b16c50846108860f153222cc5b14211872219ac2ea888b06f214e42a4862b0c7a42743f184f90929009e28580270262009c0aa8081034106164c98201133103e629c8549213a1f8c42481851f75037e06f80f90422311449a421181be03e462283d1060e250c100894881f3037c07c8c45154903e662283d1060e03e40ffc6db161503e60e58afe81bf03e449d80f901be251429c83790cd60d241db8a59091a183c23d8ffd0baa002430481ff0db61fd401d896a83ff0e441db81ff054224fc70c8927042219cc2fa40f981be090407c8aa484ef14e436d839510dd03e61db847b001219ac1a48a59091a183c7fe909501f2096e36d8ad881f346ec2a283790a7221bc7d88a9901f2293a120c24111c2298a120c2410baa182436d82a904b6123454c425b8462145a123c5352099090629c83790fe20faa07cc8950ce61f6c330871301f23c620ffc3c10eba1f5c4b8889512a1046608c877f0949053e2568b6281bf037c0a786db02fe09944da417f891a311430785d5134e266414c89d8829f05fc485890d188a183c2ea8909029e2444304854e82ff05fc4cd82a9072207fc61d89ae83ff0f440ff898a82ff31148c18e3081bf037c0bf8c63011a090436d860f12910906046860f0ca105fe0bf80de838314e4481417f876e159c631808d07a2187c3079105001213f40bf86db15562384534417f9cce3ed428940df81be0234307817f0db6194206fc1c101be023408f8a9d07a20e3c52681ff8a7221ba06fc0df03831b6c08f817f811a0224585411f8c1e023208cc4a70231037e154808d0c1e037c3d787671e6e0c241e88a5c81bf023430783b7023e037c253861681bf002415b85610c3e150409b90bf1b5e0d7408381c900ce12c406f90431fba11820a7c2a91d21047e2808470822f12e4058862307c212da03fc1a9076a02fc2ef901700fe3fea089c4bf2371042e25c8fe481cb430c828864681a7051c83a81c0812f338c673842519bd021e1af901480ff025c08f406393ea077c50b4019871602c43148f6b096e421c25c8235204a045c08985bf00fe0392007c019188a018c841800e809714ec878400f8032018c1db804b02e6415c09b91370c420c1c04386f7001e05ac4c282e501a604ac2258aa915ce285c41c8b1081a718841c5823f1b12365c6c98d8b0dbe16cc3f387b70c16161c2ff846f1b2a343c8a681fd0c82096c08582911b0d018e00c819d1612018c02580190716188436186bf0a6a197c5bb87150e8a0b345954063968e2c2400c804b02e604dc77a84150c42) (ReplayFast.packedGroup 6 0x2b32027c04f00ba0eb4055833f03e102ae02e9105009e03440558a9515aa08945a240ab8a7202ac07f8151167902ae7a9854300060df40918a550156169c56641239ea6150c31683310fc502ae1a184b9025e3d4c294851f02a60fbc20080ab0102067c23e40d180ba3d4c2a18539009e2b6454c8b4905420e4466d81c111da128c27c812516ae0d0c722405d809e422c001805d03aa000c0e980d1064a052a068c54921fa0e341b2815521fe14e442f8653024a13e409180d10341074e56c8a99165a0a845f083d880bb000c02e8b49157a091c53d405d80ba2da45948a9503b22b5202ec05d022a052e53782251565045644a8f3d0875017656c8a99165a2fdc1ec404f805a341c0e980d5009e151c29c805d02960454086849b013215cc3c58502836b0e3c1928a8282972b8c5858b0715fe0e6c339849f0be9034604080d080ff094c7fd814b0e4a16ec001837d1ff604fc80b80c10ac606a40168a7b157a2c5405282b5072e086c03f80bf0bbe118c31586710cb210e429987810f061aec389915d0e9a06d463782d10601094e2dd8b3c84330a84192835881ff00b45778a7b014a094c27c84fb166e021407f8abd060a0a540609101162903fe1be80ff009e04fc58a82b5112a1f743ed83230e260862129c545093e11b42b68abd0f46013c3eb91aa8493422c4ad40cf83be033a123cb45052a2c520a8c4b90c3e091c7a983ef02a2306a123c00303ab2af45a484cb0fb629ec28e8b1482a302ac097c2bf075a094a02ec1d301fe03540a8814b015610fa016c24700ba0b1c0028349005a00ec001866b025e13ec7fe8a36825f0b1c09781d500ba00b401d85450006009c2b887a50f5e1c4c3b383092336183c51541d5858e00b402e800313e104be845800480bb091c13a866b058e00b40138005069200ec0ea848d0c1e29647fe84cf025e229c124805c825f1ebc3cb812e849322cc5a7405d80ba2c520eac66b058e00141a4802d0076075427d8ffd15090756163802d069e009a0d3cba31e960c22097c7a30f4a1f5c3898b7505d22cfa02ece7f169100b602e81a713e21234002812f0cd60d240ea84f9034e11ec54c802d1ffa2a1c73f8a6e83ab152c0d38005069211ec52c848d034614e433885710f463d243eb896115362e8c53a41ad8e4e2a4a0d3c05d034e14e41c48005035a075427c83490cd6068c35f86b50bba18f43b0861083ab0174002834908f6183c24681a31f8a19c42b885fd0f4a3a0c51f41ad800a432451641a7871200140d383490cd611ec52c860f091a068c35f867106d2184c0d684f90d6a1e3c30841ad8b3214e42a5857106a617f43d187a501823d243898b75035a2e8c5b241ad92aa0a5c59340578c72015c8e541a7800a43242468b4908f629645a28e7f1629068e1c4866b0d82148435f86ad17c60922097c349071204bc0ea41938a9614e42e885730726016a0c7c549072a07020abc71d150104f6050809f13dd04c60a3855e825f0ae40ab812f035a063a02ec00500ba074c1a480ff02a2052c02783b101aa064c0d381310279064e002805d03a60d2407f804f076203540c9905d06c2068a0e9c0ff02a2052c02780d50762020409e41a3a0ba0b9c086405d800a0e240d182b902a60cec0ab8ba71ec608e40fc812f00b9068e0e9860f0cd600141a482ef09923ff471f84a70656068a177c66b000a0d242b38ffd0bb10ba65a18895162507960f28966829305245a141e18af625620e9d0c9000903c605081e0800b3114163805f0b1a03c4307808d00420014163805f21b6296417482ef068a1b6c4ec899903a6270a177c9e30db6272a174c9870db625f2078c2c700be1634307808d0ede008400282c700be436c0788987139a278c164839304b2051c52c89c281e30014307808d00421dbc17782c700be436c2b383e314b200844c081ff05d2265c07889be85df183c01080051f8a15c43d287130f461f5c04682c700be07b40e483a104b2258409f86710aa207fc5ba8380859302bc5b44293813211420ffc04900420cb414c41ed80420a4c16441c9891e25fa002c2c700be0674002411d83fe0bda06cc5f70c9d00163078021058e017c0e480d901ae0ec41c4866b14b21b042ea851f0c32071c17c811d000a07b417743b5858e436c02f41c9858e017c1d881c90a3e4132185ccd5061633e447d8cdc874f116422d87930ef646f21b8c4fd06e1083e682820f1d6a3bca0bdc17702f50e064c6889513310dc627d89ce827b04f482a42e786d60b9a175c37f0a7206c202ec3b1035219dc02e82ea852f12e41c4861f0d8a19bc333806904760a5c32485e100b90da62ca85930d290d1e1d3904a85d30ba44c0405fa0de047c1a3805f023e00ec1b4848d188a29641744369823e0d6e0018980868f047c01d8003068b183c6228a59138e263c23c897d174626da196c9bb1cfe2762174c9bd1cfe277a16ad0f716e90a4681a8046807741bc07c8291168a0b541c4866b188a1afc304803b15290b56307829116bd0b2604689d6853301244eb42918c1e11ec010428384620a7c86040f3899603ca12dc049139503e65528027804e422c07c41098732051c40b40f9988a009c001810901f1044e2fd811282130424246824184b62af2084c66b07121b1423d8a59091a33d40848ad91cfe0d145278e83156104265678adb14ae)) (q (ReplayFast.packedGroup 6 0x9406d875f0e2643b449040db804a034400080c1005a00a41bc85391236027c87680db055e20c407e871706aa1cc410f825081a3000406881230a9603041c981bf1e921d7429c9189005a04bc0a5854b072606fc7a4875d066233fa0a5c49f14c104be1c9812986f20aac1e041238a9603041c981bf1e921d7467f837905ba0cc41c98f490eba0f0415280f881a3055c012812901a2048c0978415034a0e3c1928a83147504be012812901a2052c4598192824700b44f38a11116603e2068c025024604bc4f786f10f5e1d9c21d80d1217627a20d2c5c9143d04be012812300521d7c3898b751475048e01681230f1604ba094c0890252055e01289f08253009416e8a45044a280a068c02513ee00b44f3837906620f2a05ac4ad01a1000600081ab016a13242a385390ae61e9438981e121da01fc2c88a78816b04a40d58001004a02d42cc81570de224b40c4858d1271055e2cc87a50e26079205ac539016a151c46290f3234104a60d58025000204a426485470a7206942b987a50e26055c0f04129804a00040d581290b32152c29c80bb1a6a019c0aa81e4825314e409480b5827a02d2094c5470a7200b448d8917118a04a203fc02d00fd06ae0448025000206ac0d2895b02af14e487a815682ab1c44389815519c906ae01280010a720de40d581b30b3224ba0d9c9f7122e129c8c288da835706ac00081b2815714e42b987a50f5e1c4c3b3857701563c620d9c1890b32150430f90bf0c4a1af41ae83610cc6081449d41aba1ea00940008920834b27ac87a891c829305243e18b42833f0e7c3e541938b9227920a5ca0113de089451f412f8de22842094c5730f4a1ebc3b38128825b128c51a41298e263c642bb8b75015628fa091c9e716ea284207fc4a3181d03ee50784fb142900060008539013629ec07d8b3d0f86052a07dca7b09720b7455e80fb166e02147db871f0e26067a07dc39d0196128c2ce40c99f6e1bc455d409b804a28b202dc71100af3d243eb824d213d000607f81230002016c02b809b024e295204dc379032629bc1c980c880af015c54c8a550a72022427b8a8c80af015c54c405d824e03e202dc02d14c500061c9805b025e026c02e800101f600f456640fb83260de429c83930a9604a45ba87110e263d243d280fa82530e4c59080c986860cc4119405d819204a40c4841500b904a65b188b315b1032602b8393007a2d8a04dc12f034a06ac000c1930d6e0de429c83930a960c2415081d70eba23b40d98f490fae07440968129013615d40df86cb09b20324000870c835706940c9812f05ba2acc0d5875d005106ae1c9854b1e921f5c2ba86cb09b21da456a40fb81f615ca0c9c3790876064c3ae41a585ba06240448ad8825f0de429c83930a9600b40e0865304b215c4191813f0f461e9438981b10366049416582cf048606943858e851809016e29c83930a9600b4097848b15fe0bd445987110e2603e43d280570ae6016c585412f831204ba098c325026104be16e80f8824700940d5812f02461bc451d41ab811204bc1ba84b9004a14e452289f105560e5446d83c109461d7c51b8713010a067e4359180825f00940168a1281ff009427c80ff0a7204bc516854b0ae21e94389818f94f6052e5ba8b3c825f03fc0a5812e82bf2dd4566414b82960e4c29c854b09f20dd4198889c829713e429c854b0ae21e94389802d051504be07f853909f20094097814a8247048c4f8414b805a279c508814b116603e402bccd306c2015a0a8c71306ea06cc0d88b7501562d8a07fc08901fd04be4f884f916e6048e3d78767005103fe27c8025024603fc29c90eb0ae21e8c7a487d716920db451640ff8246126c27c80ff02a2152c09741559e921f5c1b64151804a2914198813481ff13e4012814b0a9614e407f414b805a279c50c82ab031d04be29c85710f4a1c4c09740ff8ae21e9438980fe8247048c27c85150f4a1c4c25c8539025f225c281412389f200b428a87a50e2612e4091853914be0a4c8c0412389f214543d287130a7203fe44b8f1881bf3adc58940d1835615ca055c37b0d6e0e540af8e9b0795019e393896a809f151406f4025804a013c2dd8a7a809f013c01290f5049100960558c6d01a2000c1ba80ab009e019c2a280ff125e295429c83910552009207fd0f50a8a14e449d8391054222cc0e08cdb12ce13e427d849b12c6024c2c9821081db1b8400140d18dc202ae0558b3b01fe034409785490a7203b207fc0ab1676013c016892f12e225144ad80ff12a22cec4ad8945125e175c34683430d62077c19882ab21bd03fe1ca86b706fe14e415a843b064a1d7c2b48a830e860b5c1598966815702ac09180d121ea03fa055c0ab024604bc1d88f80825f43d453d41238156013c12440ab809e0edc055800881ff0f9c52a40ab8a8a14e405580d101db0e5425382b119b5034687a8a98815715141bc8539009e00b44978971128a1adc1ca802906620aac3ae87650ca61f8c66d87d7090e1c3c269875480ff43d452f40678b760022027c04f00fe0edc29c9017019a3a74411806680ff013c411800306fa3a74392807f16522a5456a8219168901fe29c804f202e03344118e9d0156019e033807e81573fec09f90170182208c001872500ce01742a280ab151a131c53740ab861222cc3ae80ed1641017652a8ab3036a) (ReplayFast.packedGroup 6 0x2cf453d83b3157900a60448415060e1634246802900ba28ec51089f11426015c501405d81121054183858d099e024c2ef80bf0006405c7fd805d0c3217dc338862b0182033409f80a90102044c04e8539008201f204ec4fb1eb62d3c01e8a8480fb15140dd40298112133c0148085022628b402ec07d0bbd00a61ed8a2d0bbe02fc80b8ffb0ce218ac060813f0051016e3d187a51e921c4c5d180de80af0a84227404f811a133c0d5856707c626dc084849f011a271a014c54500521e343768439092e0ffc59a40298402151427183ff166d009602a804f02fe013c0148057023e0094506830f15e90096027802900ae047c27e80111106166c3d187af14321f5c3b3813500320b74079802480af004401482dd0005013e0358029000a013c4da805581120042027c01105ba01ac014805d06b500a6035800500220f4400884b9099e01ac2b3861f0a82006c09b86bd0c9e144c1b890510d4a37643b58f028037187c7da4011802200a40358049210642f402f801b01f226bc17889b4803700440359083217a00a40108049003626940da82f113c5006e008809106463e041d1836700d6420c02f90bd070a00a4024812f22d2006c43d899d1042263200dc9a710422662008c06b003601240278011133d013e03580490036271c08780288037006c008c58d0021006e03580290042012400d89a5021e06d200dc01b00d6001400880290092105402780f91316069c4d4404f80d600a400884150a9601241ba804f026226ea027c0290a960dd4098801b002201240358415133a22cc4c6401b860e0046027801100d601240ce899900d6008402489d900520b240644011802201ac0248029138e0704027819d00a90046024806b003600a40ff804f0022264c1558e308037013c014806b000a00840248057136639fc4d4819d0036262a02bc06b033a127c055404f805201ac024804f13b2043c4d3404f80d60084024804f134a272c0da88b3025a265a027c06b00520124096804f138e01564c78b7500b60322027c02900d614e40968049009e001407c8057131500a60358049130216dc035804900aa25f404e897700d601240108983000a25e406a81c912ea1c4c3af802881ab01ac06a819b130d0356035800512f20454008897a813b01ac024897f116604b44ba405580d60014024805513621b8406a806b0092027403580490156127c4ea40ab8092151c29c85730f4a1c4c4ca8b750156276206ac06b000a0ec406a808b03ee00e41b7804302ad0156035804906b604b4024806b009e015404ec9c70b92263a02ac0550a72027424d80930c32036204ec39106ea01242a3842b1f61015602489a10b922622027c06b009202740278149030a01520a4c0490eba1f5c24f84cb13b1013e02485470a7215cc3d287af0e261d9c0f68185138e013c0a4418580920c240c2409d8092151c4cf8989134e0274055412d8c4201ac00280210092159c09b86f71b5e144c0838e6709f6276a086c4630b09027624f89a0809f18b4236804f099501ae8458001033a0274000810d096601aa086c12d013b043404e81990222074a0ccc19900021b1c25f81288333043404e854b0a720f6c2b987a31e923edc55e410d822204320a6c3d1000101ae035819882230c1c000410d821a02c60ce800080d7021405886230bf6044c088864900d64064267803b022d0436086809c825b0664000410d8002043424d812987163114310814d1dea189c32784e921ba17c4278410d8a72152c2b987a50e263c6404c91890182000462286210c4e043204ec001033a0272027c7db0fbe1bb4027409d80020c1c04e8c45000102760008117013903ee2c48ac3072e2c6a04ec0fb013a28b40008eef0a3e04b40008ef50cc61884313812f03fa08dc02385f1041d027600086210dee14e404e812901f228640cf8a0e813b000431086f705ca3bbc28f809d03aa04b6040812f06ce08d4222409d8a8e04b404e41d58a7238c47378e4b196a07541e28467084e0a9456241d58a721e943d787130ece3c6421d846f164103ee29c80010c423bbc37b851f0bae3d4c2a3812d01f6027451640fb8a8e03e450c80fb08d904b624f812c813b02741bc85390ae6336c3d187a50f5e1c4c3b38577077e280c52281d1859607420e9cac3021e2d0a054c0a903c504360868269010207ba0e8c39f0d6e09ca078c0e701e1034e1cc80d28383008412d41bf86fe0f920dec4a70b9905fe0b9817e836b008414c41b3872e0a0a0ccc4b90331042e08b810a82470e4c09141ab8ede028a01cc1a90071069633f81bc832703e4554411f82e6047a02fc2c700bd00ee163803a804f0b1c01340dd82e60372024c1730091007e232801e811b05cc046415786d61b92041c3ab0105052e1cb8270825f0e2c8a6412983ce000a080c4ad21e5036e0ef8b0a81a3473414283f28003422c00040c98a9614dc16a409b810a12fc06d405787260ddc184820d00ae1d72012c33101f1000601280d10002030404d818f0e221c4c7a487a5172e05242c680c8804b04a4000802522ea3f7406881011a6904a609480d105ba02245a48127157904a6068809a82470e841ce8ac28203256c04f8a7a81fb14dc08040db8bf614441158343074d034607e80db0b32034449740fd81b6152c00080c1072606fc7a4875d0251036e0ab80d10a72)))) (q (q (q (ReplayFast.packedGroup 6 0xec04e806f0042045c04286db015229a41508539013102a604283910db601bc03e82a5015102ae162875e815314e413089de810b008c01d809d00de008408b808501f229444cf8853025604dc82d8efc810b0274054868d05e6008c01d806f0042045c85f8853015e00c406480ab00de02740548021217e214c011803b022e02bc29c80ad238e1c447a480851f6e27aa042c023007601bc04e8021022e02a4429905b0a7202b48e387110e6a04dc6cc861f1b561a3401882f301921b241cf8231010a07cc125827e810b01bc04e80a9004242fc42980230076045c82d835d06be1a3418c86a7010903262c586dd0fd21f1a057c35f0d1a05942e580870d4e08a2054cabd004600ec04e806f0042045c05780a91356283456f8a5f10fe02b433d82ea815301bc057807d01f6008c01d809d0042045c85f885306e6197c5a486b70152286c2cf8a6a815f01f407d8023007602740378021022e000c85f8853026e0dcc32f905b069a2d2435b80a9136e29ac095816c815314e415a80ad238e1c4438a870b0e8a08c4166898e80df008c01d809d00de142c054406f80de1b6c03e809d0ed2008c01d80f5015e032407c8a1915d22fac12e40c980fa01bc36d8ad900fa01bc36d8a9900fa01bc36d809d0ed202bc19882790eba3d247db8a44815f1b6c8dd80230076000c87e835d015e296c55c90bf064a464456940af8db62a648b487ba80df02742858023007601bc054cef50c423bbc31386f70cc6148428f812f046e011c23485f102b2191a037c07d013a008c01d806f217e0d7487e80a901f22bd4055ca0d0b3e297a054c02300760274037850b021629ec042c4b903be20d4702406f80fa008c01d80a900de03e457a8a0d04be2bb2037cabd14f601f404e876901f608c41bd808516862c4c14f806e815301f404e876901f6142c0018abd21fe03040548a8114d629e431682b508ba07d419384390f021e0c887874d098a196c17f40a984620dec0548b4316261adc3168850815308c4060854701522c6c316849f02c102a65ba87110e6a06ca04ec02300fa114c04dc023168901f62c68023007601f41838089082a020400f8303074a02344df8997134a213c19289b2803f272c00f8b3e80fb008c01d807d01f2000c18380890102299458083b3142901f6011807d060e022420a85390102026c04e80a90e223d247db8ad48153140c54a80a516bd02762448a23147a281410389f2813728bc147867b031d0206211829b06ca0d740d2833922de1aba03ec09318c6405c7fd85f7040603340548081042d00de293803680df0c9c1fb40238046422c1da8023211615148e685b720ae023429c806f21060c1c310804f0dee126c1b8856f0f463d2403e898080df008c8418023211616dc82b90bd239a02344d8898100de26344dd899d010b077c14f8231037d01be193813900de269a03ecba31f6e2672037c2b5019607d40694029a07a3a14185402380460014014802300de1b6c2ea8609188a19ac307854506923ff4100807d14f602ac59e407d813a2cd2037c5d50c321824622866b20f6183c29c83890a8a133c5a4800506923ff40d1806f09360f7435a84f90ade1e943898577024a240417682bd0a56411c640406f80de133c83f80fe80df2a2c5bf8b508047008c36d802900de01f400d80848133277c585826d15b1021604689de80fb02bc2a28b5713be2c2c251881480df008c36d802900de12fc06a806f097212fc24d802900461b6c29c854500fa15bc313838b1dea188417287a50cc61c4c5ab8f19013209a41358237008e17c432385e503de02042f4406f8052008c36d84cf009e026c2a0861f0c4a1af40f58663019217ec04285112372191480c801700de0682064c0d516ae128c29c85450ade1e943898f19013211fc24083f908be020402385f12345026e014804f00461b6c06485fb010a423481e809b0ad62a6406d8e048193032406ac4fb16ad0326027854500fa128c24f8b5080fb14e42b787a50f5e1d9c5ab807d160a02ac534407d8a72054454c402380fa00a429c8023097e013c02e8541217e187c1b986bd0cbe02b40d887150e8a2bbc4e4833505b6077c53d40ad8ea62722011c07d004612e402e40238052013c056862503d6008a056c07d099e159c1f18545011a271c4e2898f015714e4056409d96fe29da03ec07d07a212e431281eb013a008e5778a7b00462cda03ec02900fa12fc2fd8085009e423481e809d897e2bbc53d81df23aa026a03ec53900521514100807d033a0f6c2b787a31efe2d2459b8abd0c5a063459e407d840215140c787130f4a0f6c2b7404f833a04a2014c02900fa06dc00284cf0b1a0c1c0448415011a013c0b589a3137a051c5d18bcb0e3e1c4c04e89af16ea262a04ecba3028e0dd401f8325056a052a03ec02900fa12342c6830701121054046835b013a25ec7ed897512fe25dc1c7884e813b1054183858d0bbe19c47fd813f137a268c215835080fb00a4044805d811a272202bc36117a100a6246858d060e022420a802900ae01742b5807d01f2298c1d98afe80fb01f45378a55151a051c46780cb08ba1354188407d80fa2c841d98ab280fb2e8c01f871f05421c4c0af405d8726017424d849f09462d3c2fd80850a2242348dc903d1f062e6202ec5390a8a15bc40b87a3028e3d247db8ab280af) (ReplayFast.packedGroup 6 0x8401c805f073e0f9c0028539120e246c0bf8317123900e6002800107a200840028001005e0e7c490803b188a001400084f3007228440e58a0c807700140b88a3a80731ebc3b38a2d0552458a017c021005b001c522402782aa058a010c005004247340208027005a0152013c007239a048c002853907a2000401380f9134e0c5c5614027800e00ec54c4021800a0124010802f122600e4002804901f2073c4d04021800a00040208021004e13cc02ac5991579008600280010a72152c40f8f490f46166462284f30041010649d8005024e00f600389708073001402480fd13a900be0028049000e27644d380fd122900b600283e6805331140164007800a001c0448048800f001c002802900aa0992014c0050221001e00280550b1a001408880068043001426485728017001401086330001001e0028347023500160148059000e00f401c805b0db62a64005802900b61b6c02c860f0082001433583491ffa12bc017847b0012151406a811c80b70164003803d007200bc53d80590cd6183c0208029005e002c002834908f63ff400491030886021201ccef50c420b7c01c403d805200f437e805a800f00a401e800700061bf4003800300b700f40178a2c80b300a4003806e80830164014c48d000e00f40148a12807b00f4253805c807b01042a5802f00160174039860f000a311483d866b0baa11ec1a480bb0a7200247fe808d007a34a469586431a4e1ad41dc84f900b615ba046c02f011a1b6c06a854b023902362a5808584020472039c007008201be0178b0b0db62bba02ec04100b300bc0374041891a010400383070b1a022407c881f0e461c0c57f86cf14c50106246800700162512017d06f217a473406e8007211626c2014c0ed000f00a40178041000e016402e809d01b901760ce808480b3002c0208007047e00a402c809d01ba02ec05c809880b3001c020805d0082151c003802f0c3e214c312866300d208ec02385f10c8a126c25891c1023a023201ec00b0fea00f436d81ac807b028453c40078052001c017819d008229ec36d8a98800f02bc2a486db013a14e4014804100b202a4017811d09f203242fd8b3d007a43e43888f490e2e027c2a4911d00e6001c516403da1f21c447bf8549023a1adc005800908ba2dfc3ab86090079032605480290082027402c809f001600bc0ce80bb0ace130c69540af8052010404e8b49003e2d8a054c029008201ba02cc00b00b10276017861f10a61894331806904761a0a03ec5450a92278a020d083005d00f632384d104c500be014802f048200f403e8029013a1b6c77783d10a6a0aa40208b62813b00f4017807d00520f445a48505167900f601e809d0db600a456c409d805e00f455e4085931e1b6c4cc4041895a010201ec02f010a1b6c01e8a7a810b00f404240418142031c020408580522a6201ec8e100f900ee40f85970e3d00be16384f3005e00a48e680dd134616ec01791cd001602ec1c2807d00520b1c8b4803b0eda16443888f4905c2296c88e89e48077294c04f82e0805f0e1401491cd01ba01f4163800b005e3bd431082b7025e0d9c1e4834b22d61a940fe8f450c5645ac1be803b007a19cc4ef402f8052473403e802f01ba02a438b8731010a265415183e8810b0df40428992805f473429c807d0b76415c057813d054e0df428187110e2e1c0c398809d095a1d2408283e913d201e4017840913d902be8e6807d103e1c7c38980a98b2243e4546409d819e27ba042c09f019d01f6014807d010a01bc01480dd001616ec489409b8686019435940858052021403740998016243c36d8914811b00a40374085805201f406e800b2116242c483891104be245203ec029239a01be005855312b5010679c8502807f0e6409d403b86fa14e41c1803d072e0ad41be82a7005e07d43a58c11007500f629c8545018e22bc01e89bb07ae26e201dc7130dce441c2814029a17a00ec370802900160c1c3828abc807700a4005858d060e022455e895b145a29ec41e8b3c8053002c01f8081060e1054049861900de00242fb803b017e18ac2ef8671008200a44a8406f8dc2249201fc03b001602042c68307082a002449d8951007e0a84497403f807e248201dc00b010200240448415060e163403785df017e19c4315803b094e2494559802986a22fec014403b8a8a0dd415484a7018e00a447088af14d900a62a28325007600a2037c00b010200240448415060e1634037807d13f6293c5588393055e168203eca03007e0abc52a406f8016163407080810012022420a8307094e031c03780bb01e23432037c2a9064a00fc01487630e0604f40e1403b86a21d7401d81da807b13ec08c403b89ae1bca017c327086d00a61ba908080473b1c75f842d1995002e00580232116473401040238052002c011908b239a03744ed4029811200a400588a1004602344ed4029a116002e03e803b00161b6c16e8029013a008423d8b0a805300ec0ce82dd00161b6c03e8b631532007e155803d03be0d540df400b8076008c00582dd003e2d1423d8aee801700ec01182dd003e00ec0ce82dd00fa026c285802f14f6148c28582c700de41440f480e50016444c0148b36805f12fc2fd802e80df0dec5a48b15167a1adc15a839b03be2dd45bf87110e1609146ff401f8042007a01dc07d010a1b6c56c807d0046)) (q (ReplayFast.packedGroup 6 0x30c00280c8818702540b98137065204ac077405580b2030c02a414d819e06dc072800501aa0ccc079815d05121e7415480bf0297067406b4149873603fc35b882b035d04f63518644827304e4051403b80762f5a08ac117093a045208bc117084a10646f84115822a0e1c5914139826e05ba09ac15b058605a2098c12d026202348c88393072a0e4405780850dc2064a098c01f017104b605c8331000a0252094c0852006064a052c09f014a0362093c23f013e1152092c125030605e463941259a1e05f4638411f823e37146e884291b9d047e08f8dd50822372a08fc41d023d048e0be84350306364208fc4131b91047608e811f1e6a103c78f411f8832104c78a411d9e4a3c342128f2e82133cb479184251e1500ee084803b1b8e05dc6f9403b8826109401d81771bed0136861804c8237064c154808c81b703d406d82a501bd017e055805f176e034a01cc5590a0e00e208cc3df063d0446088841711ee10ca08bcdfb1bf2103c6fa4115870e050451e4113866e0cbc5894111882e0444213840f19ed0446677841b1e11043e17e810f1dc610d4772410f883e108477640bf817e018c4f8812b058e05cc09b810f14de05046c2909102d5043e0c38a990742043c8498583125e12d409d8a8c821f061c54c8557074204ac27c8507152a050c426833320ae29ea085ca8b0f822a1a05fc0630aba02fc27c828c817f02fc08580630aba14fc2db8581021e044c19981108227130449441118b6e14fc2ae812b058e05cc6cf86a90d4e239c6d485ef06ba0d3486181c71b320c341058d9a821f16dc286812b058e05cc0738a7b0666367c35385ef011e430c03a8cb082170b1c0b98136817f04ac1638173026e369a049c5df0cfa02fc2f185b9012503fe095912b01fd04266fd8eff02ee374a080c407192606046c240ff856a04ac8a4400d9946039c7088217041237fc88b8c1d001a03aa000c00104ad028e00080a281fb00044c240fb8002438207cc00122bd03de00090cc81eb000471540f380022f52076c00107d90396000895281bf000449e40dd8002281a06dc00112b90366000896881af000455b40d580022b9a069c0011649033e0008b18819b000459940cb80022d52064c00112dd02f600089dc817300045a340b580022b5a058c00116d502be0008a16815b000451840ab80022d02054c00114cd02760008b02813300044a3409580022c22046c00115e502160008b1080ff0004498407d800229ca039c00113e901be0008a9080d7000453f406380022a5a02fc00115a101760008ac080b700045a64059800225ca02ac00115b9013e0008b5c80930004564404580022a22020c0d7017900f66e3803b9ba6104c6e640398a7e15f2017c337065e252a016c0011655003e000800e802f413c2028f6f002e0682014c61f10a61b340228c1a804f334476780f71a7900860008a7f03be2bca003c007003300045e940138002018a008c00122c9002e0008a7f055a2572003c00112ba24c4150893c800b000411e4003846216aa000c001000a00a2000c0050042009c00380010032000c005827714c5002e00c80030002001403f400380060014328400780060004003800512922bd44da853908d61ebc3b380128003009c01c80010006002c29c8005072a0c5c00c891304ee2652005c003000a04dc0568dae800300040028011000a00bc29c800b02c61c4c3af87a508d600b2005c02f0a72001c0028003139a245429e800b10622662017c007000a00bc4558009220a291400380050b362d22017c007000a000c48a800b005d00e60008005002100b6003800512be10ec4aa400b8002001c00282b71156245400589cd0b3202cc4c34027870a41a40004025876202f40fc8f3b012a0c82010c00100230b740084019833a0002001c001000a02c2000c00302fe0002001c0010032000c01680210156163a010c021157900060128027000a000403582b6804b0014013802500020f4401680210032000c00281cf159900b6010800715b1009e01089a2804b008400280251275008601380210032000c00284cb058a1f6a013c0190b6e008400283e7004200b40138005007208944ca40398a72001401085490032000c01c85730936001c02740278032000c0108027000a01ac29c8549007206f42b9402d805a272201cc375073e1e8c3d287af0e261d9c8e383c103a20efa016c00500d6256a010c02102e6006400182c7026e04ac016402fa1ea2662010c0070042009c4ef402d800a36ba013c0050299008600c8003000a00440058001056e009c2a28539000a001c008803d029e0082013c0190006009c005c539000a001c008800b13b2245403e80b4804f001400880190006000415b8545004e00b42dd8018805b00140038011235e2d0c29c81010a05009e00385bb12bd0086002839102e9006600c8a03005a009c00c8005004201ac02f80110a72284c1cf8005062e4734516402d80320084002806b1301009e0168019805e006407c854b000a00e429c802680730064010800500d6268a017c005004201ac00c8007134e166c0bf8ac2803300140938021000a00440358007239a00bc00c859b03122662017c007169100860108007005e282448c8005007200044f2897702fe09dc4fe4039804200bc48c8007141203e400283d1039e2802017c02f000a) (ReplayFast.packedGroup 6 0x41c0158053003e2d3c09f816b0a7601940d886ad0e2a0c8c62f402b803602ec0478c711a3a088c689401f8a1e028c28684f9214a084c0298b4f0a7606c438887151e9213ac00f8d911b0e088c0c5401f803e287420a814302162ce41d78afa803f283c514801f13d90056286800510a617bc5d6850f000600e4088808f00a60464287850d000a214c2f78bad0006044404780530426429486182550c26186409b80a3007200c400a844b0056050c08a8065023a136c08482d3093a2842018c02b16fa00ec350811d007a112c10e84db1e41005600a8dd1081e372a00ac419002900ae08b8dfb1be6104c6fb4015884a3712002c0030cc619a435390a5042600cc3ac81668007190400a86690006000425a84c1214a12ec21883f300360014283850f2026023c2f440058c7e000c00084b50982429425d8431003614fc00a866907e61e8400c8641005600c2001c0150cc619a400c863f0c82415c001853f096a130485284bb0d8610c41f9835f06ba0d8c00d802b000a00c64928010800b141c002402ba0d6404a00dc127014d0046008842f0f5500360478138800b15e434c86a706320c6c3ac86030241000e20a9057002a198c33480190c7e1754320862b001e00141e8801b217e1504003835f06ba0d8c00680030d320c6418d87591f96180c29984e70aca054c2894003800e032435986710d1a41fc001810f0056031c05a402b8192002400383ff094a30ac6bd87810f0e018c07081970e7a02d413e80b8800701240228003009d00361a186a7026e023c7128d9d1c4e328c21a8106800b003c31f80c920ae005433186690032175432084c3000a04dc01f8eef0a3e00ac34d86a701ea04bc01883670c0a08d43758759177a111c006402b8c7e175482b8005001e00fc1c581370146032401580150cc619a432080430d3204bc302865680871acc7f0806506260c5460b4005801e005433484c30c7e032482b80190baa19041a188c70a22026c302812f0176010c0a98b890009010e00480c9000e012c05d8d471a7a34846a2821509ae34ec3df8d40802b18fc2ea862f1dea214c2f7800f000200fc1a18ffd002900fe05d80c90096028c09b8d1100fe04ac04240198cd20aea00ac8530bde004e00784c280230ff43d58411083a3b72002c05500963432000c001017a422c00c80e700260044002819d01b5001600c8013000a03ec07380110c420054134836f007e3e1482080431daa3b34237805e808718841c5826b046e09a47c2836f01ce189c77a917720860f3c35286630d4e03a432380470986179422b401581f618841c580150086022c13381fb046a44ec65c8ef50d4a16a2021c38b008645da01fc62104d234f47c28d3f0c4e3bd417186a50d361a9c68a8d471a9209bc6a24011800a039c01f80fb0016004401680bb0096016445f8e8520a2403463b405980d601f4037838f186900fe002805900de02a403e8385163a00fc039405981ce0ab403f402d813a04c4054401381120f4400c91cd00ba001400880e7001603ec30f90bf0c4a214c02c835d06c207ac33180f307761d743b18f490e061cac058805b00d208ec02385f10c8a126c258802d019601e408180c1053a07cc3c985eb045a00c40098673213e002409f8eaa80bb187c8e680e70c1e03ec02c83d1217e1894044885300160d741b081eb01ee198c058805b00d208ec02385f10c8a126c25880e700220eec3b1872b0e061d743a4802d019601e4081810501823ef414e800903e617ac339822d1cda0bfc12782b50151016e07d80b5005a07d40fe8fc30d4a3ab202cd1cd01710046008837d0119015606280c701b9012e07380588003000400cc00f019100060008005012a00140b9827a80030154000801900960aa402e805b02950176002819d0235016e1c78621071601740ee805a80bb0ad41c7862107160202025c6210716001406780ad011a0ca415a804b00ba0e5c02d81dd0103099c11787411aea0b3202dc2b506520df4890910701fd012e059808b015607740254019800a00640408085056a0264056806b0dc20dec04f812b0292016a04cc005055e02fa042c08d055e02a2040c0cf055e01f2005c2b1001501fe05d8d2700b30284052806e80ab41bc00080551dea3ac432f8535005a44dc0578f790599015600791cd017601540b9805901a6035403e80f10b2214ec095837d0e2e1c543be874508e6182431780910cbe0c8c09b82db0496345202cc055239a0164054806f0b22028429d87170e2a1df43a282cd0cbe3a3c3174059a39a015402c809d16ea1c5c3818b9280b3003c8e680a5017605cc09587fa80ab473400780e501b2026415a832902560df429d91c70e2a1d1416c865f1dea3c3c03f40018186003c0008557239a420c83780551f721c7c279805900fe037c28e809880b313cc36391cd00b2027409480a880b313cc05a85571f721c7c38991cd0a3a1644037405581ca034c06b80d507862f02000d083036e05cc000814101fa02040664001836e05cc00080e500b2037c1d4829b03ea319c0b58dda800347340028001018a015406980d7094215541ea4055873200140dc87230e421ce43a6805503260a9c14040558752234433886d30daa18d428f90d308ee198c030400181f2033402a8085000206e415a832920e9030e00780c3029902fe05f80a88187))) (q (q (ReplayFast.packedGroup 5 0x14000800b0a1a00e400390a504261e8430691cd21861a8c0478015022201c425e4015826e02ec051816b143a041c00d8d0e801700142c18000800f001400084c10b06001400084c10a7e000c00386c10d461932003c00500021304001864d000a00041af85f10d461a742f780610cba149c0284005800a18643098065000e14fc00c800b2162005401085f10d461aa403086c105820d7418c831b00da04d2010c00b000e1304001864c802b002c84980068017001430c8613000e0084015861f0c4202ec00c806520f61054001800b002a0d040128fdf01c2023c07540158d66143428390570029002e00286190c26001c010800b0057143c04d400b800a187c0108621000e14fc83d80030c9a3f7c8358475011e089c0054021800e14fc00286430be2018414385270b010066003853f000a186430980650c42187c83d80030aba0c7402983ad026e02ec00c85fb0c8617c47d2857d00c2013435186a90586452c57b86c117ba0d8405b4019800a187c003831d20f604dc02985b70c42000c8618021124a19340998475011e006408383f5170232e200cc0bb1b6e34546d98019190d009609b85a300550086010800700a6001430f8621017641ec18e8137075a157429f86190c260194001864d026611d402680250d82416401640258352001430c861300ca000c33186b900c2020c11c8024805b0d841d6808700820a72015c0bb124a36f46dc8dbb1a2a1b240334021800e014c002861f0c420c7483d85b70c32184c03286b30a1a141c00acbad0d5a1acc05181372186023c00a85a3003e008403d8962804332141108c90803f02ec68b8c891b8636fc00cc42d0035005604780a3001e02ec0518075097a3a8463c80710b9e006a007c337066a2bba003d05720f60014310800f0c3e001a005c137017617a4083801b1a21001683d800320ae192c32385fb000a002c009800f000d004e2f885f70006214c85f866306c20a42005c0030c8e17c42fb853f0bde1b0c33186a306c2011c30385290afd001e05d80c90016012c01f8343025a34f2002d0a507a2004a001c005001e000420a907b000617c482b8015000e067409786050c75005600180050002214c85f86a500321a8c34b835f06ba0fea003c0c90016414405d804b007e00b469b834300420cc469e4003800e000c3274007802a001400090570c32184c03286210c3e003c1a186ad0cc6006406480bb0096201c0038d471a76085469e4015800a000482b86210c3e41ec007803e800b000c2c180050c7a1a8c2f740058a1e143427c800300724294109853f000a214c2f7860d0d82028c09b86190c260dcc8619013002a) (ReplayFast.packedGroup 4 0x48c64884291915004e6ea8c8f085a3722007c0bb0146168c03b800f0046340463d8c9905f603c2007c179193632541378c9c801b02ec0518137020e006c0928d1a8017002c0028001096a028c25d8007042614fc09b8091001e003428385790026184c00e808f003100760b5801d07620432009c00b0122003c00980030c8d004e00280010a7e000c32185f10d860d7402b400d801600140008213000e12d425d800c801f003c0028001042604dc00280010aba06a400584b5014612ec003853f20d615fc0098019003a2ef41ae86c30d82184c19e4019880e05ec0804013806a065c0e2400f800a000400584b5014612ec00382130a7e41ac004816b026e023c2038101039a05140a183331415002e00980a3000e001400090a50426002c286808f003216dc0108025001e04dc051801f0b46041c03b8096804b001c00280010032429400980bb001600842868213026e00a4026853f012616dc04780a3000617c4351869d00c21b041618361016e2494012800f004d00a60028001000604f42f740138006187c009864480430014000850d0006008200cc0050002002c286853f000600642c0802900430fcc5d685bd0bdd006600c8005000200e40b580070016143404790a5042614fc2c081370052028c00a88c9080e044c255802e8033)) (q (ReplayFast.packedGroup 3 0xd5c8358009002e191c00090a50176160c23a90c30016006c6968d23043a349a005c1730616004486c8195230a047c00584fe801b0014000853f000e143c852821306ae41ac00687d90d6614ac0b3400d800a0004003850f0a7e15fc2948583000617dc2f886430a7e0032007c013000a038c000400d8bde1b0c33183610b49002e0058147162a2b8c4a88b21032204ea005c00b1bea10446fc400b81da10746f84007800a00047ef8005000214fc005800f0c1a1a9c00390a5239a1a6c35285b704260344835808f02d6005400687930615004e0028fdf0001003e002800104260d34005400d814604dc006800f0026) (ReplayFast.packedGroup 1 0x5000214fc003850f001a000c2f8869f0d4a17bc360864300c200dc2be4003800e00341a5800f00260014000853f0a1e42c418e82130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27370 : (runProg 6 (evenMask 217) (s27370,get4 s27370 0) p27370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h42 h62 h80 h88 h103 h106 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27370 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4002,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z986 u84 84),Z5226,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,Z6367,Z1789,Z1789⟩,⟨(R u113 Z2708 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z178,(R (R Z4343 u42 42) u106 106),Z178,Z178⟩,⟨Z1171,Z5463,Z1171,Z1171⟩,⟨Z1974,(R Z6736 u88 88),Z1974,Z1974⟩,⟨(R u124 Z3029 124),Z7494,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4672 u42 42) u106 106),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1383,Z5619,Z1383,Z1383⟩,⟨Z2260,Z6867,Z2260,Z2260⟩,⟨Z3393,Z7712,Z3393,Z3393⟩⟩,⟨⟨Z579,(R (R Z4930 u42 42) u106 106),Z579,Z579⟩,⟨(R u93 Z1527 93),Z6006,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7124,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4054,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1004 20),(R (R Z5251 u42 42) u106 106),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1828,Z6434,Z1828,Z1828⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u14 Z262 14),Z4422,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1203,Z5511,Z1203,Z1203⟩,⟨(R u39 Z2034 39),(R (R Z6780 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z3088 124),Z7533,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4777 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R (R Z5673 u42 42) u106 106),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z6920 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3463,Z7770,Z3463,Z3463⟩⟩,⟨⟨(R Z613 u80 80),Z4970,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1569 29),Z6114,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R (R Z5292 u42 42) u106 106),Z1096,Z1096⟩,⟨Z1852,Z6510,Z1852,Z1852⟩,⟨(R u120 Z2872 120),(R (R Z7444 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z300,Z4510,Z300,Z300⟩,⟨(R u93 Z1293 93),Z5537,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2076 120),(R Z6805 u128 128),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7596 u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨Z518,Z4827,Z518,Z518⟩,⟨(R u124 Z1446 124),Z5720,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6973 u88 88),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3563⟩,⟨⟨(R Z750 u13 13),Z4997,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1630 u16 16),Z6198,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2552 113),Z7240,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4226 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,Z5434,Z1139,Z1139⟩,⟨(R u109 Z1906 109),(R Z6599 u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7468 u16 16) u80 80),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R Z350 u103 103),Z4568,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1344,Z5589,Z1344,Z1344⟩,⟨Z2212,Z6830,Z2212,Z2212⟩,⟨Z3317,(R Z7652 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z555,Z4859,Z555,Z555⟩,⟨(R u93 Z1486 93),(R (R Z5797 u42 42) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3616⟩,⟨⟨Z908,Z5042,Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4010,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z992 20),Z5234,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1815,Z6386,Z1815,Z1815⟩,⟨Z2734,(R (R Z7405 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z189,Z4370,Z189,Z189⟩,⟨Z1187,Z5468,Z1187,Z1187⟩,⟨(R u39 Z1983 39),Z6753,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z3033 124),(R Z7501 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z386,Z4736,Z386,Z386⟩,⟨Z1390,(R (R Z5633 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u124 Z2276 124),(R Z6880 u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3424,Z7735,Z3424,Z3424⟩⟩,⟨⟨(R Z586 u16 16),Z4952,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6030,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2492 49),(R Z7176 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4065,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1008 20),Z5258,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1832,(R Z6458 u88 88),Z1832,Z1832⟩,⟨(R u126 Z2780 126),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z276,Z4436,Z276,Z276⟩,⟨Z1209,Z5516,Z1209,Z1209⟩,⟨Z2041,(R (R Z6784 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u124 Z3098 124),(R Z7551 u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u14 Z465 14),Z4802,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1416,(R (R Z5687 u42 42) u106 106),Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3495,Z7776,Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4979,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),Z6130,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4198,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,Z5302,Z1107,Z1107⟩,⟨Z1860,Z6535,Z1860,Z1860⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7451 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z317,Z4520,Z317,Z317⟩,⟨Z1309,Z5546,Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z6810,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3216,(R Z7617 u128 128),Z3216,Z3216⟩⟩,⟨⟨Z536,Z4837,Z536,Z536⟩,⟨(R u124 Z1455 124),(R (R Z5737 u42 42) u106 106),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2385 45),(R Z6980 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3572⟩,⟨⟨(R Z774 u80 80),(R (R Z5005 u42 42) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6234 u16 16) u80 80),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2556 113),Z7250,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4232,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),Z5442,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1937,Z6630,Z1937,Z1937⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7477 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z354,(R (R Z4594 u42 42) u106 106),Z354,Z354⟩,⟨Z1355,Z5597,Z1355,Z1355⟩,⟨Z2222,Z6839,Z2222,Z2222⟩,⟨Z3324,(R Z7660 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z560,Z4871,Z560,Z560⟩,⟨(R u93 Z1491 93),(R (R Z5842 u42 42) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2449,(R (R Z7074 u16 16) u80 80),Z2449,Z2449⟩,Z3620⟩,⟨⟨(R Z930 u84 84),Z5210,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1734 u42 42),(R (R Z6318 u16 16) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2615 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4022 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z996 20),Z5238,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1820,(R Z6403 u88 88),Z1820,Z1820⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z193 u84 84),Z4383,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1193,Z5476,Z1193,Z1193⟩,⟨(R u39 Z1998 39),Z6758,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z3043,(R Z7508 u88 88),Z3043,Z3043⟩⟩,⟨⟨(R Z402 u88 88),Z4742,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1396,Z5646,Z1396,Z1396⟩,⟨(R u124 Z2288 124),(R (R Z6902 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3451,Z7741,Z3451,Z3451⟩⟩,⟨⟨Z593,Z4956,Z593,Z593⟩,⟨(R u29 Z1555 29),(R Z6054 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z7182,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4080,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z5263,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,(R Z6470 u88 88),Z1836,Z1836⟩,⟨(R u120 Z2815 120),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z289,Z4466,Z289,Z289⟩,⟨(R u20 Z1218 20),Z5523,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u120 Z2068 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 Z3102 124),(R Z7571 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z499,Z4808,Z499,Z499⟩,⟨(R u20 Z1424 20),Z5697,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2326 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3531,Z7798,Z3531,Z3531⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4984 u42 42) u106 106),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),Z6146,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),Z7204,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4204,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1116,Z5420,Z1116,Z1116⟩,⟨Z1864,Z6554,Z1864,Z1864⟩,⟨Z2893,(R (R Z7455 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z331,Z4532,Z331,Z331⟩,⟨Z1323,Z5554,Z1323,Z1323⟩,⟨Z2191,(R Z6818 u88 88),Z2191,Z2191⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7636 u88 88),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z543,(R (R Z4842 u42 42) u106 106),Z543,Z543⟩,⟨(R u29 Z1469 29),Z5760,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2395 45),Z6994,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5015,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6246 u88 88),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2576 49),Z7259,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4322,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1149,Z5448,Z1149,Z1149⟩,⟨Z1946,Z6714,Z1946,Z1946⟩,⟨Z2999,(R (R Z7484 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z360,Z4620,Z360,Z360⟩,⟨Z1359,Z5602,Z1359,Z1359⟩,⟨Z2238,(R Z6847 u128 128),Z2238,Z2238⟩,⟨Z3339,(R (R Z7672 u88 88) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z564,(R (R Z4888 u42 42) u106 106),Z564,Z564⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5970 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2458 u16 16),(R (R Z7080 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3637⟩,⟨⟨Z934,(R (R Z5215 u42 42) u106 106),Z934,Z934⟩,⟨Z1750,(R (R Z6334 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7353,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1000 20),Z5246,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1824,Z6415,Z1824,Z1824⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R Z7419 u16 16) u80 80),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z247,(R (R Z4394 u42 42) u106 106),Z247,Z247⟩,⟨(R Z1198 u88 88),(R (R Z5493 u42 42) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2003 39),Z6772,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z3081 124),Z7524,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4770,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,Z5658,Z1408,Z1408⟩,⟨(R u45 Z2300 45),Z6909,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3456,Z7748,Z3456,Z3456⟩⟩,⟨⟨Z605,Z4965,Z605,Z605⟩,⟨(R u29 Z1565 29),Z6078,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4094 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z5271,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R (R Z6490 u88 88) u128 128),Z1847,Z1847⟩,⟨(R u120 Z2822 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z296,(R (R Z4486 u42 42) u106 106),Z296,Z296⟩,⟨(R u93 Z1281 93),Z5531,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 Z2072 120),(R Z6794 u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3202 126),Z7580,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z509 u106 106),Z4817,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1440,Z5711,Z1440,Z1440⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6953,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3540⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4992,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1624,(R (R Z6175 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u49 Z2532 49),(R Z7234 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4212,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1121,Z5426,Z1121,Z1121⟩,⟨Z1869,Z6578,Z1869,Z1869⟩,⟨(R u113 Z2933 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z343,Z4556,Z343,Z343⟩,⟨Z1330,(R (R Z5571 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2199,(R Z6822 u88 88),Z2199,Z2199⟩,⟨(R Z3263 u125 125),(R Z7644 u88 88),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z547,Z4850,Z547,Z547⟩,⟨(R u29 Z1477 29),Z5774,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R Z7015 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5028,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6278,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7277 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4332,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1158,Z5455,Z1158,Z1158⟩,⟨Z1970,Z6720,Z1970,Z1970⟩,⟨(R Z3023 u60 60),(R (R (R Z7488 u16 16) u80 80) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z369,(R (R Z4655 u42 42) u106 106),Z369,Z369⟩,⟨Z1370,(R (R Z5610 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2242,(R Z6855 u128 128),Z2242,Z2242⟩,⟨Z3355,Z7690,Z3355,Z3355⟩⟩,⟨⟨Z569,Z4924,Z569,Z569⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5986,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2466,(R Z7095 u88 88),Z2466,Z2466⟩,Z3644⟩,⟨⟨Z980,Z5222,Z980,Z980⟩,⟨(R Z1762 u106 106),Z6350,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 Z2666 120),Z7364,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4006,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z988,(R (R Z5228 u42 42) u106 106),Z988,Z988⟩,⟨(R Z1812 u103 103),Z6374,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z182,(R (R Z4344 u42 42) u106 106),Z182,Z182⟩,⟨Z1172,Z5464,Z1172,Z1172⟩,⟨Z1975,(R (R Z6749 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u124 Z3030 124),Z7495,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4690,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1386,Z5620,Z1386,Z1386⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6868 u128 128),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3395,(R Z7717 u128 128),Z3395,Z3395⟩⟩,⟨⟨Z580,Z4931,Z580,Z580⟩,⟨(R u93 Z1528 93),Z6014,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7157 u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1005 20),Z5252,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1829,Z6442,Z1829,Z1829⟩,⟨(R u120 Z2776 120),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z263,Z4424,Z263,Z263⟩,⟨Z1204,Z5512,Z1204,Z1204⟩,⟨(R u39 Z2035 39),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3092 124),(R Z7538 u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z455,Z4783,Z455,Z455⟩,⟨Z1413,Z5674,Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3464,Z7773,Z3464,Z3464⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4972 u42 42) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1580 93),Z6118,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,(R (R Z5293 u42 42) u106 106),Z1098,Z1098⟩,⟨Z1854,Z6518,Z1854,Z1854⟩,⟨(R u120 Z2878 120),(R (R Z7445 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z308,Z4515,Z308,Z308⟩,⟨(R u93 Z1299 93),Z5541,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2078 u103 103),(R Z6806 u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7604 u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨Z519,Z4829,Z519,Z519⟩,⟨(R u124 Z1449 124),Z5724,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2382,(R Z6974 u88 88),Z2382,Z2382⟩,Z3564⟩,⟨⟨(R Z771 u80 80),Z5001,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1631 u16 16),Z6202,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2553 113),Z7242,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4227 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R (R Z5436 u42 42) u106 106),Z1140,Z1140⟩,⟨(R Z1920 u103 103),Z6606,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7470 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z351 u103 103),Z4570,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1347,(R (R Z5591 u42 42) u106 106),Z1347,Z1347⟩,⟨Z2214,Z6831,Z2214,Z2214⟩,⟨Z3319,(R Z7653 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z556,(R (R Z4861 u42 42) u106 106),Z556,Z556⟩,⟨(R u93 Z1487 93),(R (R Z5801 u42 42) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3617⟩,⟨⟨Z926,Z5046,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6306 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z993 20),Z5235,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1817 u103 103),Z6394,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7406 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z190 u84 84),Z4374,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1190,Z5472,Z1190,Z1190⟩,⟨(R u39 Z1984 39),Z6754,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3034 124),(R Z7503 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z392,Z4737,Z392,Z392⟩,⟨Z1391,(R (R Z5637 u42 42) u106 106),Z1391,Z1391⟩,⟨(R u124 Z2278 124),(R Z6882 u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3427,Z7738,Z3427,Z3427⟩⟩,⟨⟨(R Z587 u16 16),Z4953,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6042 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2496 49),Z7178,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4066,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1009 20),Z5259,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1833,(R Z6459 u88 88),Z1833,Z1833⟩,⟨Z2787,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z277,(R (R Z4442 u42 42) u106 106),Z277,Z277⟩,⟨(R u20 Z1212 20),Z5520,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2043,(R (R Z6785 u16 16) u80 80),Z2043,Z2043⟩,⟨(R (R u124 Z3099 124) u128 128),Z7553,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u14 Z471 14),Z4803,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u20 Z1418 20),(R (R Z5688 u42 42) u106 106),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2321 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3512,(R Z7781 u128 128),Z3512,Z3512⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4980,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6134,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4199,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5306,Z1108,Z1108⟩,⟨Z1861,Z6538,Z1861,Z1861⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R (R Z7452 u16 16) u80 80) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4526 u42 42) u106 106),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1310,Z5550,Z1310,Z1310⟩,⟨(R u109 Z2128 109),Z6811,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3234,(R Z7622 u128 128),Z3234,Z3234⟩⟩,⟨⟨Z539,Z4838,Z539,Z539⟩,⟨(R u124 Z1458 124),Z5742,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2386 45),Z6984,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3574⟩,⟨⟨Z776,Z5006,Z776,Z776⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6235 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2557 113),Z7251,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4252,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),Z5443,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1940,(R Z6651 u128 128),Z1940,Z1940⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z356,(R (R Z4595 u42 42) u106 106),Z356,Z356⟩,⟨Z1356,Z5598,Z1356,Z1356⟩,⟨Z2235,Z6840,Z2235,Z2235⟩,⟨Z3333,(R Z7661 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z561,Z4875,Z561,Z561⟩,⟨(R u93 Z1493 93),(R (R Z5846 u42 42) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2452,(R (R Z7075 u16 16) u80 80),Z2452,Z2452⟩,Z3632⟩,⟨⟨(R Z931 u84 84),Z5211,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,(R (R Z6322 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2616 113),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4023 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z997 20),(R (R Z5240 u42 42) u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1821,Z6406,Z1821,Z1821⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7412 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u1 Z195 1),Z4384,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z5480,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1999 39),(R (R Z6764 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z3044,(R (R Z7511 u88 88) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4744 u42 42) u106 106),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1402,Z5654,Z1402,Z1402⟩,⟨(R Z2290 u106 106),Z6903,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3452,Z7742,Z3452,Z3452⟩⟩,⟨⟨Z595,Z4957,Z595,Z595⟩,⟨(R u29 Z1556 29),Z6062,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z7183,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4083,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z5267,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R Z6478 u88 88),Z1837,Z1837⟩,⟨(R u120 Z2817 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z292,Z4468,Z292,Z292⟩,⟨Z1254,(R (R Z5525 u42 42) u106 106),Z1254,Z1254⟩,⟨Z2069,(R (R Z6791 u16 16) u80 80),Z2069,Z2069⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7572 u88 88),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),Z4812,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1425,Z5701,Z1425,Z1425⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6944 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3533,(R Z7802 u128 128),Z3533,Z3533⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4985,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),Z6154,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R Z7228 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4206,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1117,Z5422,Z1117,Z1117⟩,⟨Z1865,(R Z6567 u128 128),Z1865,Z1865⟩,⟨(R u49 Z2895 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z332,Z4534,Z332,Z332⟩,⟨Z1327,Z5558,Z1327,Z1327⟩,⟨Z2192,(R Z6819 u88 88),Z2192,Z2192⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7637 u88 88),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z544,Z4844,Z544,Z544⟩,⟨(R u29 Z1470 29),(R (R Z5768 u42 42) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7009,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5020,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,Z6258,Z1659,Z1659⟩,⟨(R u49 Z2577 49),Z7266,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3868⟩⟩,⟨⟨⟨Z141,Z4326,Z141,Z141⟩,⟨Z1152,Z5449,Z1152,Z1152⟩,⟨Z1948,Z6715,Z1948,Z1948⟩,⟨Z3018,(R (R (R Z7485 u16 16) u80 80) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z363,(R (R Z4650 u42 42) u106 106),Z363,Z363⟩,⟨Z1360,Z5603,Z1360,Z1360⟩,⟨Z2239,Z6848,Z2239,Z2239⟩,⟨Z3341,(R (R Z7677 u88 88) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z565,Z4897,Z565,Z565⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨(R Z2459 u16 16),(R (R (R Z7081 u16 16) u80 80) u128 128),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3639⟩,⟨⟨Z936,Z5216,Z936,Z936⟩,⟨(R Z1759 u106 106),(R (R Z6342 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u120 Z2660 120),Z7354,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1001 20),Z5247,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1825,Z6418,Z1825,Z1825⟩,⟨(R u120 Z2772 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4395 u42 42) u106 106),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1199 u88 88),Z5498,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2030,Z6773,Z2030,Z2030⟩,⟨(R u124 Z3082 124),Z7525,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4771,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1409,Z5662,Z1409,Z1409⟩,⟨(R u45 Z2306 45),Z6910,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3458,Z7749,Z3458,Z3458⟩⟩,⟨⟨Z606,Z4966,Z606,Z606⟩,⟨(R u29 Z1566 29),Z6086,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4095 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R (R Z5278 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z6494,Z1848,Z1848⟩,⟨(R Z2839 u103 103),(R (R Z7438 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4487 u42 42) u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1286 93),Z5533,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2073 120),Z6795,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3203 126),Z7582,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4819 u42 42) u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1442,Z5716,Z1442,Z1442⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6959 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3542⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4993,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1627 u16 16),Z6178,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),(R Z7236 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4216,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1127,Z5430,Z1127,Z1127⟩,⟨Z1870,Z6579,Z1870,Z1870⟩,⟨(R u113 Z2934 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z347,(R (R Z4562 u42 42) u106 106),Z347,Z347⟩,⟨Z1333,Z5576,Z1333,Z1333⟩,⟨Z2209,(R Z6823 u88 88),Z2209,Z2209⟩,⟨Z3274,(R Z7645 u88 88),Z3274,Z3274⟩⟩,⟨⟨Z548,(R (R Z4852 u42 42) u106 106),Z548,Z548⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5778,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2411 109),Z7017,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5036 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6294 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4334,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1167,(R (R Z5457 u42 42) u106 106),Z1167,Z1167⟩,⟨Z1971,Z6724,Z1971,Z1971⟩,⟨(R Z3024 u60 60),(R Z7489 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z372,(R (R Z4656 u42 42) u106 106),Z372,Z372⟩,⟨Z1380,Z5611,Z1380,Z1380⟩,⟨Z2247,Z6857,Z2247,Z2247⟩,⟨Z3359,Z7697,Z3359,Z3359⟩⟩,⟨⟨Z573,Z4925,Z573,Z573⟩,⟨(R u29 Z1505 29),Z5994,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2472,(R Z7109 u88 88),Z2472,Z2472⟩,Z3647⟩,⟨⟨(R Z983 u84 84),Z5223,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1763 u106 106),(R Z6354 u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7371,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4007,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z990 20),Z5229,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1813 u103 103),Z6375,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z185,Z4350,Z185,Z185⟩,⟨Z1173,(R (R Z5466 u42 42) u106 106),Z1173,Z1173⟩,⟨Z1976,Z6750,Z1976,Z1976⟩,⟨(R u124 Z3031 124),Z7497,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4692,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1388,Z5624,Z1388,Z1388⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6873 u128 128),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3399,Z7733,Z3399,Z3399⟩⟩,⟨⟨Z581,Z4932,Z581,Z581⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6022,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7173 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4062,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1006 20),Z5253,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1830,(R Z6446 u128 128),Z1830,Z1830⟩,⟨(R u126 Z2777 126),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u14 Z267 14),Z4431,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u20 Z1206 20),(R (R Z5514 u42 42) u106 106),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z2037 39),(R (R Z6782 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3093 124),Z7546,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z459,Z4799,Z459,Z459⟩,⟨Z1414,Z5675,Z1414,Z1414⟩,⟨(R u109 Z2317 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,Z7774,Z3465,Z3465⟩⟩,⟨⟨Z615,Z4973,Z615,Z615⟩,⟨(R u93 Z1581 93),(R Z6122 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4194,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1099,(R (R Z5297 u42 42) u106 106),Z1099,Z1099⟩,⟨Z1856,Z6526,Z1856,Z1856⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7446 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u39 Z309 39),Z4516,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1304,Z5542,Z1304,Z1304⟩,⟨Z2083,Z6807,Z2083,Z2083⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7605,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z522,(R (R Z4831 u42 42) u106 106),Z522,Z522⟩,⟨Z1451,(R (R Z5732 u42 42) u106 106),Z1451,Z1451⟩,⟨(R u45 Z2383 45),(R Z6975 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3566⟩,⟨⟨(R Z772 u80 80),Z5002,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1632 u16 16),Z6210,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2554 113),Z7248,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4228 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),Z5437,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,Z6614,Z1924,Z1924⟩,⟨(R u124 Z2976 124),(R (R Z7472 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4588,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1348,Z5592,Z1348,Z1348⟩,⟨Z2215,Z6832,Z2215,Z2215⟩,⟨Z3320,(R Z7654 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z557,Z4867,Z557,Z557⟩,⟨(R u93 Z1489 93),Z5806,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2433 u103 103),(R (R Z7072 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3618⟩,⟨⟨Z927,Z5208,Z927,Z927⟩,⟨Z1712,(R (R Z6310 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4012,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z994 20),Z5236,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1818,(R Z6398 u128 128),Z1818,Z1818⟩,⟨(R Z2757 u56 56),(R (R Z7409 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z191 u84 84),Z4375,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1191,(R (R Z5474 u42 42) u106 106),Z1191,Z1191⟩,⟨(R u39 Z1987 39),Z6756,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3035 124),(R Z7505 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4738,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1394,Z5638,Z1394,Z1394⟩,⟨(R u124 Z2285 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3430,Z7739,Z3430,Z3430⟩⟩,⟨⟨(R Z588 u16 16),Z4954,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1553,Z6046,Z1553,Z1553⟩,⟨(R u49 Z2500 49),Z7179,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4070,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1010 20),(R (R Z5261 u42 42) u106 106),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1834,(R Z6462 u88 88),Z1834,Z1834⟩,⟨(R u39 Z2807 39),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z285,(R (R Z4443 u42 42) u106 106),Z285,Z285⟩,⟨(R u20 Z1213 20),Z5521,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2045,(R (R Z6786 u16 16) u80 80),Z2045,Z2045⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7567 u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u14 Z476 14),Z4804,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1419,(R (R Z5692 u42 42) u106 106),Z1419,Z1419⟩,⟨(R u109 Z2322 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3527,Z7784,Z3527,Z3527⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4981,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z6138,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩⟩,⟨⟨⟨Z87,Z4200,Z87,Z87⟩,⟨Z1111,Z5418,Z1111,Z1111⟩,⟨Z1862,Z6542,Z1862,Z1862⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7453 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z328,(R (R Z4527 u42 42) u106 106),Z328,Z328⟩,⟨Z1316,(R (R Z5552 u42 42) u106 106),Z1316,Z1316⟩,⟨(R Z2133 u106 106),Z6812,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3235,(R Z7633 u88 88),Z3235,Z3235⟩⟩,⟨⟨Z541,Z4839,Z541,Z541⟩,⟨(R Z1460 u84 84),Z5746,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6986,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5011,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6238,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2558 113),Z7257,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4314,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z5445,Z1146,Z1146⟩,⟨Z1941,Z6658,Z1941,Z1941⟩,⟨(R u124 Z2987 124),(R (R Z7481 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z357,(R (R Z4596 u42 42) u106 106),Z357,Z357⟩,⟨Z1357,Z5599,Z1357,Z1357⟩,⟨Z2236,Z6841,Z2236,Z2236⟩,⟨Z3335,(R Z7667 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z562,(R (R Z4883 u42 42) u106 106),Z562,Z562⟩,⟨(R u93 Z1494 93),Z5856,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2456,(R (R Z7077 u16 16) u80 80),Z2456,Z2456⟩,Z3633⟩,⟨⟨(R Z932 u84 84),Z5212,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1736 u42 42),(R (R Z6326 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2617 113),(R Z7336 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4024 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z998 20),Z5241,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1822,Z6410,Z1822,Z1822⟩,⟨(R u120 Z2763 120),(R (R Z7415 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4386,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R (R Z5488 u42 42) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2001 39),Z6769,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3051,Z7516,Z3051,Z3051⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4750,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1405,(R (R Z5656 u42 42) u106 106),Z1405,Z1405⟩,⟨(R u45 Z2297 45),(R Z6905 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3454,Z7746,Z3454,Z3454⟩⟩,⟨⟨Z599,(R (R Z4959 u42 42) u106 106),Z599,Z599⟩,⟨(R u29 Z1557 29),Z6066,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z7184,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4084,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z5268,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,(R Z6482 u88 88),Z1838,Z1838⟩,⟨(R u120 Z2818 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4476,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1255 29),Z5526,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2070 120),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7577 u88 88) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4813,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u20 Z1427 20),Z5708,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2329,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2329,Z2329⟩,⟨Z3536,Z7806,Z3536,Z3536⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4990,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1595 93),Z6162,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),(R Z7231 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4207,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1118,(R (R Z5424 u42 42) u106 106),Z1118,Z1118⟩,⟨Z1867,Z6570,Z1867,Z1867⟩,⟨(R u113 Z2921 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z334,Z4550,Z334,Z334⟩,⟨Z1328,(R (R Z5566 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2197,(R Z6820 u88 88),Z2197,Z2197⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7638 u88 88),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z545,Z4848,Z545,Z545⟩,⟨(R u29 Z1474 29),(R (R Z5769 u42 42) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7012,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3594⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5022 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6262,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z7272,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4330,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1154,Z5453,Z1154,Z1154⟩,⟨Z1962,(R (R Z6716 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z3020 u60 60),(R (R Z7486 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z365,(R (R Z4651 u42 42) u106 106),Z365,Z365⟩,⟨Z1363,Z5607,Z1363,Z1363⟩,⟨Z2240,Z6849,Z2240,Z2240⟩,⟨Z3351,Z7688,Z3351,Z3351⟩⟩,⟨⟨Z567,Z4922,Z567,Z567⟩,⟨(R u29 Z1501 29),Z5978,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2460 u16 16),(R Z7083 u88 88),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3641⟩,⟨⟨(R u20 Z941 20),Z5217,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1760 u106 106),(R (R (R Z6346 u16 16) u80 80) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2662 124),Z7356,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4047,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1002 20),Z5248,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1826,Z6422,Z1826,Z1826⟩,⟨(R u120 Z2773 120),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u14 Z256 14),Z4402,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1200,Z5509,Z1200,Z1200⟩,⟨(R u39 Z2031 39),Z6777,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z3086 124),(R Z7530 u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4773,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,Z5666,Z1410,Z1410⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6911,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3460,(R Z7753 u128 128),Z3460,Z3460⟩⟩,⟨⟨Z611,Z4967,Z611,Z611⟩,⟨(R u29 Z1567 29),Z6106,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4096 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,Z5279,Z1091,Z1091⟩,⟨Z1850,Z6498,Z1850,Z1850⟩,⟨(R u120 Z2867 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4488 u42 42) u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5535 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2074,Z6799,Z2074,Z2074⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7587 u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4821,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u124 Z1443 124),(R (R Z5718 u42 42) u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2357 109),(R Z6971 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3543⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4995 u42 42) u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1628,Z6182,Z1628,Z1628⟩,⟨(R u113 Z2550 113),(R (R Z7237 u88 88) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4218,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1128,Z5431,Z1128,Z1128⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6586,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2942 u125 125),(R (R Z7466 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4563 u42 42) u106 106),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1335,Z5580,Z1335,Z1335⟩,⟨Z2210,(R (R Z6828 u88 88) u128 128),Z2210,Z2210⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R Z7646 u88 88),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z550,Z4854,Z550,Z550⟩,⟨(R u93 Z1484 93),Z5782,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3614⟩,⟨⟨Z883,(R (R Z5037 u42 42) u106 106),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6298 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3883⟩⟩,⟨⟨⟨Z163,Z4336,Z163,Z163⟩,⟨Z1169,Z5458,Z1169,Z1169⟩,⟨Z1972,(R Z6730 u128 128),Z1972,Z1972⟩,⟨(R u124 Z3026 124),Z7490,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4670 u42 42) u106 106),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1381,Z5612,Z1381,Z1381⟩,⟨Z2249,(R Z6862 u128 128),Z2249,Z2249⟩,⟨Z3375,Z7705,Z3375,Z3375⟩⟩,⟨⟨Z574,Z4926,Z574,Z574⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5998,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2482 u128 128),(R Z7110 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3675⟩,⟨⟨(R Z984 u84 84),Z5224,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1765,Z6358,Z1765,Z1765⟩,⟨Z2681,(R (R Z7398 u16 16) u80 80),Z2681,Z2681⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4008,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z991 20),Z5230,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1814 u103 103),Z6378,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2731 u125 125),(R (R Z7404 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z188 u84 84),Z4366,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1186,Z5467,Z1186,Z1186⟩,⟨(R u39 Z1980 39),(R Z6752 u88 88),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u124 Z3032 124),(R Z7500 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z380,Z4734,Z380,Z380⟩,⟨Z1389,(R (R Z5632 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u124 Z2274 124),(R Z6877 u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3422,Z7734,Z3422,Z3422⟩⟩,⟨⟨Z585,Z4936,Z585,Z585⟩,⟨(R u93 Z1531 93),(R Z6026 u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z7174,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1007 20),Z5257,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1831,(R Z6450 u88 88),Z1831,Z1831⟩,⟨(R u126 Z2778 126),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z270,Z4434,Z270,Z270⟩,⟨(R u20 Z1207 20),Z5515,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u39 Z2039 39),(R (R Z6783 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3094 124),Z7548,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u14 Z460 14),Z4801,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u20 Z1415 20),Z5679,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2318 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3467,(R Z7775 u128 128),Z3467,Z3467⟩⟩,⟨⟨(R Z617 u80 80),Z4978,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1582 93),Z6126,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4195,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,Z5298,Z1101,Z1101⟩,⟨Z1857,Z6534,Z1857,Z1857⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7447 u16 16) u80 80),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u39 Z310 39),Z4518,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1307,(R (R Z5544 u42 42) u106 106),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6808,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3211,Z7612,Z3211,Z3211⟩⟩,⟨⟨Z531,Z4833,Z531,Z531⟩,⟨(R u124 Z1452 124),(R (R Z5733 u42 42) u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6976 u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3569⟩,⟨⟨(R Z773 u80 80),Z5003,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6218,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z7249,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3853⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4231,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),Z5438,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1936,Z6622,Z1936,Z1936⟩,⟨(R u126 Z2979 126),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z353,(R (R Z4593 u42 42) u106 106),Z353,Z353⟩,⟨Z1354,Z5593,Z1354,Z1354⟩,⟨Z2219,Z6833,Z2219,Z2219⟩,⟨Z3323,(R (R Z7659 u88 88) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z559,(R (R Z4869 u42 42) u106 106),Z559,Z559⟩,⟨(R u93 Z1490 93),(R (R Z5838 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R (R Z7073 u16 16) u80 80),Z2435,Z2435⟩,Z3619⟩,⟨⟨Z929,Z5209,Z929,Z929⟩,⟨(R Z1733 u42 42),(R (R Z6314 u16 16) u80 80),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2614 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4016,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z995 20),Z5237,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1819,(R Z6402 u88 88),Z1819,Z1819⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R (R Z7410 u16 16) u80 80) u128 128),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R Z192 u84 84),Z4378,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1192,Z5475,Z1192,Z1192⟩,⟨(R u39 Z1996 39),Z6757,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z3038,(R Z7506 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R Z401 u80 80),Z4740,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1395,Z5642,Z1395,Z1395⟩,⟨(R u124 Z2287 124),Z6901,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3434,(R Z7740 u128 128),Z3434,Z3434⟩⟩,⟨⟨(R Z590 u16 16),Z4955,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1554 29),Z6050,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),Z7180,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4076,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,Z5262,Z1042,Z1042⟩,⟨Z1835,(R Z6466 u88 88),Z1835,Z1835⟩,⟨(R Z2809 u56 56),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z286,(R (R Z4444 u42 42) u106 106),Z286,Z286⟩,⟨Z1215,Z5522,Z1215,Z1215⟩,⟨Z2048,(R (R Z6787 u16 16) u80 80),Z2048,Z2048⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7570 u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z488,(R (R Z4806 u42 42) u106 106),Z488,Z488⟩,⟨(R u20 Z1421 20),Z5693,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2324 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3528,Z7785,Z3528,Z3528⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4982,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1592 93),Z6142,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3764⟩⟩,⟨⟨⟨Z88,Z4202,Z88,Z88⟩,⟨Z1114,Z5419,Z1114,Z1114⟩,⟨Z1863,Z6546,Z1863,Z1863⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7454 u16 16) u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z329,(R (R Z4528 u42 42) u106 106),Z329,Z329⟩,⟨Z1321,Z5553,Z1321,Z1321⟩,⟨Z2189,(R Z6817 u128 128),Z2189,Z2189⟩,⟨Z3237,(R Z7635 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z542,Z4840,Z542,Z542⟩,⟨(R u29 Z1468 29),(R (R Z5754 u42 42) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),Z6993,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5014 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6242,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2574,Z7258,Z2574,Z2574⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4316,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),(R (R Z5447 u42 42) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,(R Z6707 u128 128),Z1943,Z1943⟩,⟨(R u126 Z2990 126),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z359,Z4600,Z359,Z359⟩,⟨Z1358,(R (R Z5601 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2237,Z6842,Z2237,Z2237⟩,⟨Z3337,(R Z7668 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z563,(R (R Z4884 u42 42) u106 106),Z563,Z563⟩,⟨(R u93 Z1496 93),Z5966,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2457 u16 16),(R (R Z7078 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3635⟩,⟨⟨(R Z933 u84 84),Z5213,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1737 u42 42),(R (R Z6330 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7345,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z999 20),Z5242,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1823,Z6414,Z1823,Z1823⟩,⟨(R u120 Z2764 120),(R (R Z7417 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4388,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),(R (R Z5489 u42 42) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2002 39),Z6771,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z3080 124),Z7522,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4769,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1407,Z5657,Z1407,Z1407⟩,⟨(R u45 Z2299 45),Z6906,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3455,(R Z7747 u128 128),Z3455,Z3455⟩⟩,⟨⟨Z600,Z4960,Z600,Z600⟩,⟨(R u29 Z1564 29),Z6070,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R Z7187 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R (R Z5270 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,(R Z6486 u88 88),Z1846,Z1846⟩,⟨(R u120 Z2820 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4480,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1278,Z5527,Z1278,Z1278⟩,⟨Z2071,Z6793,Z2071,Z2071⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7578,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4815,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u20 Z1430 20),(R (R Z5710 u42 42) u106 106),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2331 45),(R Z6947 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3538⟩,⟨⟨Z724,Z4991,Z724,Z724⟩,⟨Z1606,(R (R Z6174 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z7232 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4208,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1119,Z5425,Z1119,Z1119⟩,⟨Z1868,Z6574,Z1868,Z1868⟩,⟨(R u113 Z2927 113),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z340,Z4555,Z340,Z340⟩,⟨Z1329,(R (R Z5567 u42 42) u106 106),Z1329,Z1329⟩,⟨Z2198,(R Z6821 u88 88),Z2198,Z2198⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7643 u88 88),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z546,Z4849,Z546,Z546⟩,⟨(R u29 Z1476 29),(R (R Z5773 u42 42) u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2398 45),Z7014,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5023,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6270,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),Z7273,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3880⟩⟩,⟨⟨⟨Z159,Z4331,Z159,Z159⟩,⟨Z1155,Z5454,Z1155,Z1155⟩,⟨Z1963,(R Z6719 u88 88),Z1963,Z1963⟩,⟨(R Z3022 u60 60),(R (R (R Z7487 u16 16) u80 80) u128 128),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z366,(R (R Z4652 u42 42) u106 106),Z366,Z366⟩,⟨Z1364,Z5608,Z1364,Z1364⟩,⟨Z2241,Z6850,Z2241,Z2241⟩,⟨Z3352,Z7689,Z3352,Z3352⟩⟩,⟨⟨Z568,Z4923,Z568,Z568⟩,⟨(R u29 Z1502 29),(R Z5982 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2461 u16 16),Z7088,(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3642⟩,⟨⟨Z979,Z5221,Z979,Z979⟩,⟨Z1761,(R (R (R Z6347 u16 16) u80 80) u128 128),Z1761,Z1761⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7362,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4048,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1003 20),Z5249,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1827,Z6426,Z1827,Z1827⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨(R u14 Z261 14),Z4418,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u20 Z1202 20),Z5510,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z2032 39),(R (R Z6779 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z3087 124),Z7532,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4775,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z5671,Z1411,Z1411⟩,⟨(R u109 Z2313 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3462,Z7757,Z3462,Z3462⟩⟩,⟨⟨(R Z612 u80 80),Z4968,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5284,Z1095,Z1095⟩,⟨Z1851,Z6502,Z1851,Z1851⟩,⟨(R u120 Z2869 120),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4492,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1292 93),Z5536,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2075 120),Z6800,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7590,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨Z512,Z4825,Z512,Z512⟩,⟨Z1445,Z5719,Z1445,Z1445⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6972 u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3555⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4996,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1629 u16 16),(R Z6186 u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2551 113),Z7238,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4220,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,Z5432,Z1138,Z1138⟩,⟨(R u109 Z1905 109),Z6594,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2946,(R (R (R Z7467 u16 16) u80 80) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4564 u42 42) u106 106),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1342,Z5587,Z1342,Z1342⟩,⟨Z2211,Z6829,Z2211,Z2211⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R Z7651 u88 88) u128 128),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z551,Z4858,Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z5796 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3615⟩,⟨⟨(R u20 Z894 20),(R (R Z5041 u42 42) u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3884⟩⟩,⟨⟨⟨Z174,(R (R Z4342 u42 42) u106 106),Z174,Z174⟩,⟨Z1170,Z5459,Z1170,Z1170⟩,⟨Z1973,(R (R Z6733 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u124 Z3028 124),Z7492,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4671 u42 42) u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1382,(R (R Z5618 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2251,Z6863,Z2251,Z2251⟩,⟨Z3378,Z7706,Z3378,Z3378⟩⟩,⟨⟨Z575,Z4928,Z575,Z575⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6002,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7112 u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3680⟩,⟨⟨(R Z985 u84 84),Z5225,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u39 Z1770 39),Z6366,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2682 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27370 ok27370)
