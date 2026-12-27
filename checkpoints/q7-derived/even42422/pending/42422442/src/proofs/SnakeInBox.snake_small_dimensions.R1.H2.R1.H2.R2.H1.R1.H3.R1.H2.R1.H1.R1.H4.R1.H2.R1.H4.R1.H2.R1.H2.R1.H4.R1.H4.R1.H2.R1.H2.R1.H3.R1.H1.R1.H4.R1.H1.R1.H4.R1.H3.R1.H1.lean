import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s31980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144000075715338268) (lf 127550328537102) (lf 57349)) (node (lf 104465350082726) (lf 7084306414808068325404) (lf 104465350082726) (lf 104465350082726)) (node (lf 122610110881991) (lf 9371756733043346669614) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956299993) (lf 129752774836238) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 25840603750407) (lf 783720904101576748) (lf 1044936279626416164) (lf 25840603750407)) (node (lf 135801968320663) (lf 1134992876326617116) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 1135006070466002996) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 1130531060959739942) (lf 3293443) (lf 3293443))) (node (node (lf 1279055281468424204) (lf 963869282075574307) (lf 1153030369411907652) (lf 1279055281468424204)) (node (lf 12685058205) (lf 5100863518) (lf 12685058205) (lf 12685058205)) (node (lf 16712016101) (lf 9371909865326282195008) (lf 16712016101) (lf 16712016101)) (node (lf 3424567) (lf 1044943975603830854) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241189) (lf 139648916504648) (lf 57727112241189) (lf 57727112241189)) (node (lf 126457193447558) (lf 9150548923247225389096) (lf 126457193447558) (lf 126457193447558)) (node (lf 68727329300533) (lf 90170355646472) (lf 68727329300533) (lf 68727329300533)) (node (lf 3211631) (lf 140748628738056) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1089541) (lf 107215269134366) (lf 747678905225494548) (lf 1089541)) (node (lf 7717953587) (lf 783712101901647900) (lf 7717953587) (lf 7717953587)) (node (lf 1777753) (lf 9371810776238875213870) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 1130534358286712852) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1946329093) (lf 963877534184423468) (lf 1098969576328527910) (lf 1946329093)) (node (lf 136902151184553) (lf 810742494416699422) (lf 136902151184553) (lf 136902151184553)) (node (lf 7852564549) (lf 864791190456238134) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 138003205521456) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 878307492667850806) (lf 9076861052532334362712) (lf 1466531)) (node (lf 12953575607) (lf 1117010363385823262) (lf 12953575607) (lf 12953575607)) (node (lf 13429788191944845590572) (lf 1144031961552699464) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227973) (lf 1130537661385048152) (lf 3227973) (lf 3227973))) (node (node (lf 1044936279962468516) (lf 13087014990) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128656485138570) (lf 7084360466799689891884) (lf 128656485138570) (lf 128656485138570)) (node (lf 139104664461493) (lf 129752774836232) (lf 139104664461493) (lf 139104664461493)) (node (lf 3391869) (lf 17181376520) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1006706695) (lf 138551552344094) (lf 8781397859094644441110) (lf 1006706695)) (node (lf 11363716799950764670996) (lf 819740899323330588) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1810635) (lf 9371909855430677545006) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131228) (lf 1130534358420930582) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5838725143) (lf 819750800632234030) (lf 129754720993328) (lf 5838725143)) (node (lf 1564861) (lf 95662746484766) (lf 1564861) (lf 1564861)) (node (lf 7986815079) (lf 100062001217590) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 108864000450630) (lf 3473695) (lf 3473695))) (node (node (lf 6641602578041397330052) (lf 107215269199936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 9371720700947792756776) (lf 12953559225) (lf 12953559225)) (node (lf 13503516619794991923246) (lf 139646433230924) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3293523) (lf 1099008061853302892) (lf 3293523) (lf 3293523))) (node (node (lf 59926672416805) (lf 136352529055840) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761491) (lf 864785692898099244) (lf 1761491) (lf 1761491)) (node (lf 140204444672231) (lf 137999715434508) (lf 140204444672231) (lf 140204444672231)) (node (lf 89620666892316) (lf 140753326931976) (lf 89620666892316) (lf 89620666892316)))) (node (node (node (lf 4899282953) (lf 92363808899107) (lf 1153040261929697302) (lf 4899282953)) (node (lf 65424633258007) (lf 85767142080540) (lf 65424633258007) (lf 65424633258007)) (node (lf 17114587351) (lf 864790089736650804) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002361) (lf 1130533259848810532) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 5972860937) (lf 1116999921649516590) (lf 1108019656671526960) (lf 5972860937)) (node (lf 1548349) (lf 864791188308672542) (lf 1548349) (lf 1548349)) (node (lf 16577781959) (lf 105559559307328) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 1130512371275055172) (lf 3457325) (lf 3457325))) (node (node (lf 100617059377319) (lf 1135014321366990912) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 864783492264230952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2105577) (lf 9298276023513268551766) (lf 2105577) (lf 2105577)) (node (lf 3490145) (lf 91262015356936) (lf 3490145) (lf 3490145))) (node (node (lf 26941189349391) (lf 756690501989810204) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269854691476) (lf 9298122878036193493036) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9150697582724241866934) (lf 138005084798988) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 85766739353628) (lf 1062958370958917644) (lf 85766739353628) (lf 85766739353628))))) (node (node (node (node (lf 1204357) (lf 94568939094046) (lf 1071975465952673806) (lf 1204357)) (node (lf 130854635823270) (lf 9371702679952213475356) (lf 130854635823270) (lf 130854635823270)) (node (lf 119311441649815) (lf 819750794927980590) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 698140415546802196) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9961593105863866925062) (lf 810742501865848876) (lf 140749837729828) (lf 9961593105863866925062)) (node (lf 9076626847213796245654) (lf 9372080982320913285148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925315) (lf 9298122882434240004148) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 1130537658029604902) (lf 3449251) (lf 3449251))) (node (node (lf 1288063580369010702) (lf 107214464090164) (lf 1153049061109858372) (lf 1288063580369010702)) (node (lf 16980091037) (lf 139646433034270) (lf 16980091037) (lf 16980091037)) (node (lf 7449976939) (lf 9372062987713613070400) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 1071965573368102982) (lf 3440955) (lf 3440955))) (node (node (lf 26940786647049) (lf 13086867532) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 1134999473396383784) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712114419) (lf 10402267144) (lf 16712114419) (lf 16712114419)) (node (lf 3178869) (lf 118753161773064) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4630585349) (lf 10939383838) (lf 1098959680723877908) (lf 4630585349)) (node (lf 12148170899) (lf 783712103512260636) (lf 12148170899) (lf 12148170899)) (node (lf 5973401673) (lf 95663954657326) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 85222217875478) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 107213927219244) (lf 1107986674543935526) (lf 10537312403)) (node (lf 1116998273120780456) (lf 94563100622878) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16443580645) (lf 100060793208886) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 138004547862576) (lf 3375385) (lf 3375385))) (node (node (lf 55528894341157) (lf 107214598160438) (lf 1153052362060709992) (lf 55528894341157)) (node (lf 17114325175) (lf 138546787385374) (lf 17114325175) (lf 17114325175)) (node (lf 16980484325) (lf 1144050653250650184) (lf 16980484325) (lf 16980484325)) (node (lf 3211591) (lf 1062977065811017832) (lf 3211591) (lf 3211591))) (node (node (lf 3154485291) (lf 138546787237955) (lf 3154485291) (lf 3154485291)) (node (lf 1495237412451287052) (lf 810742497369554988) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023543) (lf 134150821412872) (lf 2023543) (lf 2023543)) (node (lf 3506557) (lf 140750642249736) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1543626759) (lf 774711505823563816) (lf 882787994900496406) (lf 1543626759)) (node (lf 134702591025301) (lf 9371765730346996776988) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827019) (lf 9372062977818008420398) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 1130494776941264932) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 47832447049751) (lf 878307492130979886) (lf 891820483057057840) (lf 47832447049751)) (node (lf 2056381) (lf 1135002771930857502) (lf 2056381) (lf 2056381)) (node (lf 7449927751) (lf 963870382258569270) (lf 7449927751) (lf 7449927751)) (node (lf 3195173) (lf 138004280049768) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 107215269249088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 783718698971414568) (lf 1597507) (lf 1597507)) (node (lf 16040911023) (lf 117654187327566) (lf 16040911023) (lf 16040911023)) (node (lf 3424599) (lf 1130537662861443182) (lf 3424599) (lf 3424599))) (node (node (lf 90673421238059478307651620) (lf 139648916504672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16443449555) (lf 94563235102764) (lf 16443449555) (lf 16443449555)) (node (lf 136905775440055) (lf 12349300748) (lf 136905775440055) (lf 136905775440055)) (node (lf 878294296783290396) (lf 101166075904012) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 13624500363) (lf 92369916100648) (lf 1153056754604359702) (lf 13624500363)) (node (lf 11437512784544503578646) (lf 1134992876326453276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 23623114840) (lf 9371810779537410097204) (lf 23623114840) (lf 23623114840)) (node (lf 141304358969537) (lf 140748495478820) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 153937533648904) (lf 1144009973803499566) (lf 1044942878038360132) (lf 153937533648904)) (node (lf 8389140541) (lf 963870381587218462) (lf 8389140541) (lf 8389140541)) (node (lf 1908841) (lf 105559559340096) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 1130531062973005892) (lf 3178801) (lf 3178801))) (node (node (lf 127005875314855) (lf 5100863523) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 92364211814440) (lf 1630279) (lf 1630279)) (node (lf 7852679251) (lf 1144050653250650208) (lf 7852679251) (lf 7852679251)) (node (lf 3195235) (lf 130849265795080) (lf 3195235) (lf 3195235))) (node (node (lf 34637904994319) (lf 819740897712521244) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 1144008871808598060) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 90170355646478) (lf 66528440393833) (lf 66528440393833)) (node (lf 107212853329948) (lf 747680004065902606) (lf 107212853329948) (lf 107212853329948))))) (node (node (node (node (lf 1204359) (lf 107214061027358) (lf 140753461166094) (lf 1204359)) (node (lf 35737416622121) (lf 7895981168451274506268) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804653068439) (lf 9297978763947629002798) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905641238745) (lf 81372115238932) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5570224147) (lf 878307491996762156) (lf 1153049058962374692) (lf 5570224147)) (node (lf 101717107974313) (lf 819747494782369822) (lf 101717107974313) (lf 101717107974313)) (node (lf 1876069) (lf 1144013269855109172) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 12349300784) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1135006070465912884) (lf 1153040265150922822) (lf 1335331)) (node (lf 4362592287) (lf 136347495530526) (lf 4362592287) (lf 4362592287)) (node (lf 15772246187) (lf 6443073608) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 1107994370387132486) (lf 3375425) (lf 3375425))) (node (node (lf 10920688686960707141640) (lf 13087014988) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 57729259986953) (lf 7084333445201925619756) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443662517) (lf 107762541953032) (lf 16443662517) (lf 16443662517)) (node (lf 3252619) (lf 135247849455624) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 10939531294) (lf 1153029266679037972) (lf 2483200005)) (node (lf 1482805) (lf 810733699934355484) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 1116988373153185838) (lf 8120967257) (lf 8120967257)) (node (lf 2089211) (lf 882790749182656534) (lf 2089211) (lf 2089211))) (node (node (lf 12147990677) (lf 1135001675037114412) (lf 8781623047872106397734) (lf 12147990677)) (node (lf 499755) (lf 1116987273641295902) (lf 499755) (lf 499755)) (node (lf 15906676933) (lf 1144014369366540342) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 138005084799024) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414894044026257412) (lf 107214598307894) (lf 1153056760375722092) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 1144052852273938462) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1135037413930598572) (lf 138546787237964) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3457353) (lf 1099005862830047336) (lf 3457353) (lf 3457353))) (node (node (lf 11745468587) (lf 1117010363385823299) (lf 11745468587) (lf 11745468587)) (node (lf 1504262753983479878) (lf 819749695282135084) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 69827109511223) (lf 17181138952) (lf 69827109511223) (lf 69827109511223)) (node (lf 3408255) (lf 140750776483848) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4764917767) (lf 783718698635870248) (lf 140747555078166) (lf 4764917767)) (node (lf 9002857885867424759972) (lf 7896071240443822080028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 819754093462863924) (lf 2056403) (lf 2056403)) (node (lf 1720444884832075838) (lf 138001058660388) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 117657878806662) (lf 107214061273134) (lf 1062958370958917680) (lf 117657878806662)) (node (lf 2056383) (lf 98960878764062) (lf 2056383) (lf 2056383)) (node (lf 6912794663) (lf 1116992771199860790) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 138004682702958) (lf 3162407) (lf 3162407))) (node (node (lf 56627600613383) (lf 105564055797824) (lf 56627600613383) (lf 56627600613383)) (node (lf 680003) (lf 9297942731852075089960) (lf 680003) (lf 680003)) (node (lf 17248936173) (lf 138546787385422) (lf 17248936173) (lf 17248936173)) (node (lf 3391835) (lf 140753998102555) (lf 3391835) (lf 3391835))) (node (node (lf 103365704237220) (lf 1135043453861691459) (lf 103365704237220) (lf 103365704237220)) (node (lf 14832836757) (lf 1135001672419475500) (lf 14832836757) (lf 14832836757)) (node (lf 135805995245751) (lf 138001997414412) (lf 135805995245751) (lf 135805995245751)) (node (lf 783715955829489692) (lf 91262686642188) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 24740957888517) (lf 963862690173468712) (lf 101166076002340) (lf 24740957888517)) (node (lf 101717107957927) (lf 1116978477548552220) (lf 101717107957927) (lf 101717107957927)) (node (lf 843843) (lf 98961281613876) (lf 843843) (lf 843843)) (node (lf 17249050817) (lf 101166211096614) (lf 17249050817) (lf 17249050817))) (node (node (lf 253979) (lf 864790095440904244) (lf 1062977067757174888) (lf 253979)) (node (lf 4094009373) (lf 1144014369366392862) (lf 4094009373) (lf 4094009373)) (node (lf 13282196222757368004680) (lf 963875879145553984) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326259) (lf 1130534361507938372) (lf 3326259) (lf 3326259))) (node (node (lf 6715398561535624495238) (lf 6443040803) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821735768226848834) (lf 1134999473396187176) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224480056519836713138) (lf 10401972232) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178857) (lf 82466593488904) (lf 3178857) (lf 3178857))) (node (node (lf 61026049810447) (lf 85767141703708) (lf 61026049810447) (lf 61026049810447)) (node (lf 47834326425623) (lf 7084360467899201519662) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988264583272) (lf 16844718094) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 85768349966364) (lf 1071939182068416526) (lf 85768349966364) (lf 85768349966364))))) (node (node (node (node (lf 1597579) (lf 100066497314846) (lf 828744804740546580) (lf 1597579)) (node (lf 1369129474381430824) (lf 9371720694350722990108) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9076798002144061571222) (lf 7896071250339426730030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 891797948303196180) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1220629) (lf 94568939372588) (lf 1153055656032239652) (lf 1220629)) (node (lf 136901614297257) (lf 1116985074618007582) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258149) (lf 864791188845625398) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 138001863180336) (lf 3326217) (lf 3326217))) (node (node (lf 417827) (lf 1144021519816441908) (lf 9076861042636729712710) (lf 417827)) (node (lf 8523341879) (lf 136347495546910) (lf 8523341879) (lf 8523341879)) (node (lf 68726792478765) (lf 139646433083464) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522881) (lf 1130531064315183192) (lf 3522881) (lf 3522881))) (node (node (lf 128105521160357) (lf 139651063988300) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745161) (lf 7895990184446622285868) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712114405) (lf 118757658394632) (lf 16712114405) (lf 16712114405)) (node (lf 3539321) (lf 118759604551688) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221666949) (lf 136347495456798) (lf 828752501456273430) (lf 13221666949)) (node (lf 64324987297813) (lf 9297969746852769595420) (lf 64324987297813) (lf 64324987297813)) (node (lf 680011) (lf 95663954706478) (lf 680011) (lf 680011)) (node (lf 1711436586065756268) (lf 1044920335768289302) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2080563219) (lf 810743593928343587) (lf 1153052357631524902) (lf 2080563219)) (node (lf 516123) (lf 819750793317302302) (lf 516123) (lf 516123)) (node (lf 15369543845) (lf 1116992771199696950) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 17181138992) (lf 3522845) (lf 3522845))) (node (node (lf 99517145063557) (lf 1135014320695902262) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223011888) (lf 774711499985092648) (lf 175926223011888) (lf 175926223011888)) (node (lf 69826438291535) (lf 1135024762163740748) (lf 69826438291535) (lf 69826438291535)) (node (lf 3457359) (lf 140753058881640) (lf 3457359) (lf 3457359))) (node (node (lf 15772016811) (lf 1144031961552699459) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 9297978762848117375020) (lf 1728595) (lf 1728595)) (node (lf 113038991888536552793096246) (lf 85222083428364) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 3539327) (lf 1062977062656868360) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13356032135) (lf 819747502097350696) (lf 1107986673470193686) (lf 13356032135)) (node (lf 9002857885867424645268) (lf 85767007830044) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 9297978767246163886132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106302) (lf 972867689868099620) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 963870385950048390) (lf 95668451147822) (lf 140751984590896) (lf 963870385950048390)) (node (lf 1400987) (lf 98962489376798) (lf 1400987) (lf 1400987)) (node (lf 15638257831) (lf 9372062982216054931510) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 138005219573878) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120685952419553314) (lf 1116998268757762112) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728707) (lf 819747495990444072) (lf 1728707) (lf 1728707)) (node (lf 2105583) (lf 1144052852273938510) (lf 2105583) (lf 2105583)) (node (lf 3375457) (lf 107756703023112) (lf 3375457) (lf 3375457))) (node (node (lf 1062952877763674276) (lf 1144050657881211000) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832672917) (lf 1116987273641574444) (lf 14832672917) (lf 14832672917)) (node (lf 135805189939383) (lf 129752774836236) (lf 135805189939383) (lf 135805189939383)) (node (lf 819744752848519196) (lf 134148203610124) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 9887797121270128132100) (lf 1134999476013858856) (lf 1044925280483147812) (lf 9887797121270128132100)) (node (lf 135802102669463) (lf 9150548916650155622428) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 1135006070465986612) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 891803996086911014) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 98966985867316) (lf 1108019661100728436) (lf 1269899)) (node (lf 12953559213) (lf 105559559241758) (lf 12953559213) (lf 12953559213)) (node (lf 13282196222757367775272) (lf 1144019866924728384) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3473717) (lf 140750642700356) (lf 3473717) (lf 3473717))) (node (node (lf 8486322024707295297670) (lf 136347495497795) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 92365419823144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727329415221) (lf 85222083428360) (lf 68727329415221) (lf 68727329415221)) (node (lf 3342697) (lf 140748494503944) (lf 3342697) (lf 3342697))) (node (node (lf 91277957943850287122169894) (lf 1134992876326076444) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12618104419557713788950) (lf 7896017207143898185774) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956300021) (lf 108862053597198) (lf 141303956300021) (lf 141303956300021)) (node (lf 1134992876326117404) (lf 1044926379994693646) (lf 1134992876326117404) (lf 1134992876326117404)))))) (node (node (node (node (node (lf 286725) (lf 1144021518205829148) (lf 17180262414) (lf 286725)) (node (lf 1071961176664260774) (lf 7895963154052764991516) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804653084887) (lf 7084369475098456277038) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956299961) (lf 130852286480398) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 43432789794823) (lf 783720897659125804) (lf 1062950678135930916) (lf 43432789794823)) (node (lf 7010591510958326464662) (lf 1144000075715575836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 1144013269854961716) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 1062940781927301158) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873428) (lf 963869282075697204) (lf 8560262135479863541828) (lf 990895282651873428)) (node (lf 16980091061) (lf 5235081246) (lf 16980091061) (lf 16980091061)) (node (lf 15638241449) (lf 1116998268757999680) (lf 15638241449) (lf 15638241449)) (node (lf 3506487) (lf 1130531063107223622) (lf 3506487) (lf 3506487))) (node (node (lf 26940786663433) (lf 139646433034307) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 9298122875837170237480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13724936103172250681444) (lf 137999715434504) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3244399) (lf 12348424200) (lf 3244399) (lf 3244399)))) (node (node (node (lf 872488965) (lf 4832124958) (lf 828753600833699860) (lf 872488965)) (node (lf 3691405331) (lf 783712102170083356) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769431) (lf 95662612480046) (lf 66526963769431) (lf 66526963769431)) (node (lf 9187586568371679461560) (lf 1107970730417373204) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3557007381) (lf 94564442800163) (lf 1107976775717486630) (lf 3557007381)) (node (lf 864792845495992488) (lf 819749693805658142) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 7852564517) (lf 9150449851752004452406) (lf 7852564517) (lf 7852564517)) (node (lf 3162383) (lf 127553751547952) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 107214598111286) (lf 1153051261475323992) (lf 1351717)) (node (lf 12953575599) (lf 1135024762163740702) (lf 12953575599) (lf 12953575599)) (node (lf 13429720636300764741676) (lf 136347495694408) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3293509) (lf 1130538760896692312) (lf 3293509) (lf 3293509))) (node (node (lf 127555698237606) (lf 136350381572174) (lf 127555698237606) (lf 127555698237606)) (node (lf 59928551710733) (lf 810742496027377708) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980549813) (lf 138004547862536) (lf 16980549813) (lf 16980549813)) (node (lf 3416479) (lf 891820483057057800) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 139648916504606) (lf 9076545764274534137878) (lf 1543577607)) (node (lf 99517816152213) (lf 7896026204447548293148) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 1116988373153349678) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 140747891458070) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838921751) (lf 878301994572759086) (lf 134152767569968) (lf 5838921751)) (node (lf 1548467) (lf 963865983540641822) (lf 1548467) (lf 1548467)) (node (lf 7047274567) (lf 1116992771199713334) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 138001998348358) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113757855906) (lf 107215269232704) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559293) (lf 6641611585233067819048) (lf 17248559293) (lf 17248559293)) (node (lf 17114718443) (lf 1135043453861691468) (lf 17114718443) (lf 17114718443)) (node (lf 3342675) (lf 1130537662727225452) (lf 3342675) (lf 3342675))) (node (node (lf 59926672416781) (lf 138549404860512) (lf 59926672416781) (lf 59926672416781)) (node (lf 1990867) (lf 9371810775139363586092) (lf 1990867) (lf 1990867)) (node (lf 140204444672215) (lf 91269867290636) (lf 140204444672215) (lf 140204444672215)) (node (lf 85766403506204) (lf 738671705165299724) (lf 85766403506204) (lf 85766403506204)))) (node (node (node (lf 9740205152082650513412) (lf 92369916067880) (lf 1153049058022850582) (lf 9740205152082650513412)) (node (lf 65424633159703) (lf 963856087936237596) (lf 65424633159703) (lf 65424633159703)) (node (lf 17047478486) (lf 7896071253637961613364) (lf 17047478486) (lf 17047478486)) (node (lf 17249067261) (lf 1071946881670430756) (lf 17249067261) (lf 17249067261))) (node (node (lf 153933104447496) (lf 1135002774548742190) (lf 140753863868464) (lf 153933104447496)) (node (lf 4362575925) (lf 100060390408222) (lf 4362575925) (lf 4362575925)) (node (lf 16577781927) (lf 1144019866924679232) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 972885277557686299) (lf 3359023) (lf 3359023))) (node (node (lf 96218610196615) (lf 1144019869408149568) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940559313576148996) (lf 864783493874843688) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140753462198504) (lf 9372062999808240975958) (lf 140753462198504) (lf 140753462198504)) (node (lf 3514795) (lf 3221340168) (lf 3514795) (lf 3514795))) (node (node (lf 61026184060971) (lf 774704900767727644) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098997070428668052) (lf 9371909854331165917228) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9372063017957162926262) (lf 17181925388) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 107212853280796) (lf 140751984590860) (lf 107212853280796) (lf 107212853280796))))) (node (node (node (node (lf 1335429) (lf 107213926793246) (lf 140751984590862) (lf 1335429)) (node (lf 1071961176664260774) (lf 6641602571436743295004) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 7896026214343152943150) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956283625) (lf 738675560972320788) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1543675923) (lf 878300894926897196) (lf 8707755005684329529380) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 774711497837576222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990851) (lf 9371909858729212428340) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 1130538757541249062) (lf 3482023) (lf 3482023))) (node (node (lf 10551816850382935736334) (lf 1116991674574110772) (lf 9076861041537218084932) (lf 10551816850382935736334)) (node (lf 1564735) (lf 5235114014) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 9372081002112122585152) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 1130534361642156102) (lf 3506491) (lf 3506491))) (node (node (lf 57727649128485) (lf 117660831105100) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 1144006672785342504) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905641320629) (lf 16844718088) (lf 136905641320629) (lf 136905641320629)) (node (lf 3195253) (lf 127550328537096) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1409392645) (lf 13086867486) (lf 140747420860436) (lf 1409392645)) (node (lf 16308936883) (lf 9150368772665060474908) (lf 16308936883) (lf 16308936883)) (node (lf 8120901719) (lf 1116988373153153070) (lf 8120901719) (lf 8120901719)) (node (lf 1024123) (lf 101165472858134) (lf 1024123) (lf 1024123))) (node (node (lf 12147925139) (lf 1116987276527599660) (lf 140749837746214) (lf 12147925139)) (node (lf 1116998273120764072) (lf 94563234840606) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15638241477) (lf 963870381587365942) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 130852286480432) (lf 3424537) (lf 3424537))) (node (node (lf 88253503491431971867082756) (lf 100062001020963) (lf 1153056760107286632) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 139646433230878) (lf 17114325167) (lf 17114325167)) (node (lf 15906676909) (lf 1144052852273938504) (lf 15906676909) (lf 15906676909)) (node (lf 3227975) (lf 1130533264412213352) (lf 3227975) (lf 3227975))) (node (node (lf 3020251147) (lf 138551552344142) (lf 3020251147) (lf 3020251147)) (node (lf 1495254455082893324) (lf 9297969755648862617644) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 69827109511283) (lf 138005084798984) (lf 69827109511283) (lf 69827109511283)) (node (lf 3539325) (lf 972886377069330440) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2617368583) (lf 774711499381112872) (lf 1071939182068629526) (lf 2617368583)) (node (lf 103915996881045) (lf 864776895194464284) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056415) (lf 9372080992216517935150) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 90170355744804) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145171) (lf 95662343831587) (lf 1044942872669356080) (lf 118209782145171)) (node (lf 1564851) (lf 1144009971319816222) (lf 1564851) (lf 1564851)) (node (lf 7449927719) (lf 9150548930943806783542) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 129754721378412) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 963875879145439267) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 783718699239850024) (lf 565315) (lf 565315)) (node (lf 17114718383) (lf 1135024762163740750) (lf 17114718383) (lf 17114718383)) (node (lf 3490135) (lf 1130538762373087342) (lf 3490135) (lf 3490135))) (node (node (lf 90673421238057828838834188) (lf 139646433230915) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564352149) (lf 963864884029259820) (lf 14564352149) (lf 14564352149)) (node (lf 136905775308983) (lf 16845832204) (lf 136905775308983) (lf 136905775308983)) (node (lf 774708756574732316) (lf 891802890870751244) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 111062084173963) (lf 107213658619944) (lf 747687701318516772) (lf 111062084173963)) (node (lf 11437512780695877238806) (lf 1144000075715411996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2883681) (lf 98962489540660) (lf 2883681) (lf 2883681)) (node (lf 17249067201) (lf 140754334023716) (lf 17249067201) (lf 17249067201))) (node (node (lf 153937533632520) (lf 1144021519413788718) (lf 140750643200068) (lf 153937533632520)) (node (lf 4094074925) (lf 100062001020958) (lf 4094074925) (lf 4094074925)) (node (lf 66527500738633) (lf 1116998268757835840) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211569) (lf 1062957274601717828) (lf 3211569) (lf 3211569))) (node (node (lf 127004935774343) (lf 13086851144) (lf 127004935774343) (lf 127004935774343)) (node (lf 47834058006599) (lf 963862685005971496) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986896979) (lf 1144052852273938528) (lf 7986896979) (lf 7986896979)) (node (lf 3260771) (lf 747678904554258440) (lf 3260771) (lf 3260771))) (node (node (lf 61026184060943) (lf 864776894657314844) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254343) (lf 9372062976718496792620) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393817) (lf 91269867290638) (lf 66528440393817) (lf 66528440393817)) (node (lf 963859940924637212) (lf 82466593488910) (lf 963859940924637212) (lf 963859940924637212))))) (node (node (node (node (lf 1335431) (lf 98966985670686) (lf 6051207677487115059220) (lf 1335431)) (node (lf 35737416605737) (lf 774704904257503260) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804116066455) (lf 9371765740242601426990) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 101165472841748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10134659219) (lf 107213927022636) (lf 9076861023945032040484) (lf 10134659219)) (node (lf 136901614297269) (lf 92363808899102) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315726437) (lf 9298276004821570879540) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 12349038640) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 1135014320561684532) (lf 8707908146763358076998) (lf 303139)) (node (lf 8523358271) (lf 138546787221534) (lf 8523358271) (lf 8523358271)) (node (lf 9224444023324234301610) (lf 139646433067080) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 1130538759688732742) (lf 3408193) (lf 3408193))) (node (node (lf 101716168335525) (lf 136350381572172) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 783720897994670124) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104933028069) (lf 138001863180296) (lf 139104933028069) (lf 139104933028069)) (node (lf 3277175) (lf 17180262408) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4630683653) (lf 6442999838) (lf 1153030366190682132) (lf 4630683653)) (node (lf 64324987412517) (lf 810733700068573212) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901705) (lf 1135002771931103278) (lf 8120901705) (lf 8120901705)) (node (lf 2056435) (lf 1130511268676403222) (lf 2056435) (lf 2056435))) (node (node (lf 12147925125) (lf 1135014320024813612) (lf 1153040263003439142) (lf 12147925125)) (node (lf 499739) (lf 1135001672419213342) (lf 499739) (lf 499739)) (node (lf 15906676901) (lf 100060793241654) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 135250333057072) (lf 3440925) (lf 3440925))) (node (node (lf 99517413531813) (lf 1116992774085738550) (lf 9076897093423981297774) (lf 99517413531813)) (node (lf 175926223028284) (lf 6420241649148895789096) (lf 175926223028284) (lf 175926223028284)) (node (lf 1957999) (lf 139646433083468) (lf 1957999) (lf 1957999)) (node (lf 3391821) (lf 1130537662458789992) (lf 3391821) (lf 3391821))) (node (node (lf 11611234443) (lf 1117010368419266646) (lf 11611234443) (lf 11611234443)) (node (lf 1504245711217672206) (lf 819749695416352812) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 66528440148023) (lf 17181925384) (lf 66528440148023) (lf 66528440148023)) (node (lf 3441023) (lf 1044953867785797640) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4765048839) (lf 810740302842593320) (lf 891813891356016662) (lf 4765048839)) (node (lf 9002857885867424759956) (lf 864776896805077020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 7896026217641687826484) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529086) (lf 882795697320525860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117659959222418) (lf 107214061289518) (lf 140750776483888) (lf 117659959222418)) (node (lf 1466539) (lf 98961147199518) (lf 1466539) (lf 1466539)) (node (lf 16040927463) (lf 1135007169977778230) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 134152767889524) (lf 3211559) (lf 3211559))) (node (node (lf 30239724199943) (lf 105559559266368) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 9371729708147047514152) (lf 1614019) (lf 1614019)) (node (lf 1958125) (lf 139646433230926) (lf 1958125) (lf 1958125)) (node (lf 3440987) (lf 140754334695542) (lf 3440987) (lf 3440987))) (node (node (lf 1062952877763674276) (lf 1135043458626453624) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16443449541) (lf 1144008871808434220) (lf 16443449541) (lf 16443449541)) (node (lf 140204310323415) (lf 118757658394636) (lf 140204310323415) (lf 140204310323415)) (node (lf 783712101566103580) (lf 101166210138124) (lf 783712101566103580) (lf 783712101566103580)))) (node (node (node (lf 42333143932933) (lf 963877533915988008) (lf 882795691481890852) (lf 42333143932933)) (node (lf 105015777091751) (lf 1134992876326469660) (lf 105015777091751) (lf 105015777091751)) (node (lf 843811) (lf 963869282075770932) (lf 843811) (lf 843811)) (node (lf 17249018049) (lf 138001058676774) (lf 17249018049) (lf 17249018049))) (node (node (lf 221195) (lf 878307492533633076) (lf 140753059119208) (lf 221195)) (node (lf 8389107757) (lf 105558217064478) (lf 8389107757) (lf 8389107757)) (node (lf 13282196222757368004648) (lf 105559559356480) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375413) (lf 1130537660042870852) (lf 3375413) (lf 3375413))) (node (node (lf 8486322024707362447522) (lf 6443040835) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98530627489893313900199942) (lf 1144006672785145896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007157) (lf 16844423176) (lf 2007157) (lf 2007157)) (node (lf 3211625) (lf 101165136265224) (lf 3211625) (lf 3211625))) (node (node (lf 34637770711055) (lf 963856087935860764) (lf 34637770711055) (lf 34637770711055)) (node (lf 65426780905495) (lf 810743595270570030) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693419988264583256) (lf 16845832206) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 107212853477404) (lf 140748494503950) (lf 107212853477404) (lf 107212853477404))))) (node (node (node (node (lf 1335443) (lf 107214597963806) (lf 7305586274501646270484) (lf 1335443)) (node (lf 1369129474381414440) (lf 6641611578635998052380) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9076770979996205891734) (lf 864786792409727022) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136904835801273) (lf 1044920335634071572) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1946329107) (lf 107213927071788) (lf 101166210220070) (lf 1946329107)) (node (lf 106115288703145) (lf 1134999473395925022) (lf 106115288703145) (lf 106115288703145)) (node (lf 7852630117) (lf 864791189114060854) (lf 7852630117) (lf 7852630117)) (node (lf 3457291) (lf 108862053597232) (lf 3457291) (lf 3457291))) (node (node (lf 1351843) (lf 864791188308672547) (lf 8707908156658962727000) (lf 1351843)) (node (lf 4228243487) (lf 138546787237918) (lf 4228243487) (lf 4228243487)) (node (lf 68726792429645) (lf 117654187327560) (lf 68726792429645) (lf 68726792429645)) (node (lf 3547567) (lf 1062968269717995608) (lf 3547567) (lf 3547567))) (node (node (lf 101166412513444) (lf 117660831105102) (lf 101166412513444) (lf 101166412513444)) (node (lf 12101532535098123517960) (lf 783720899605282860) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136905641205941) (lf 138003205521416) (lf 136905641205941) (lf 136905641205941)) (node (lf 3187075) (lf 127555697704968) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 136352529055774) (lf 9076536757075279380502) (lf 13221798021)) (node (lf 11363464594523139899412) (lf 9371756723147742019612) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1558312546783019034) (lf 963865984212058158) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 14020088513050675347516) (lf 1130531059885998102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3691175955) (lf 810743601377476654) (lf 9076897053841562697766) (lf 3691175955)) (node (lf 1007679) (lf 864786790262095902) (lf 1007679) (lf 1007679)) (node (lf 9003074085041038983332) (lf 1135007169977614390) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359007) (lf 17181925424) (lf 3359007) (lf 3359007))) (node (node (lf 99517413499013) (lf 1144014371850010678) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 774711500119310376) (lf 12953575609) (lf 12953575609)) (node (lf 69826438291503) (lf 1144031961552699468) (lf 69826438291503) (lf 69826438291503)) (node (lf 3162451) (lf 140754334580840) (lf 3162451) (lf 3162451))) (node (node (lf 1417261) (lf 1144031966183538774) (lf 1417261) (lf 1417261)) (node (lf 7718232147) (lf 9371765739143089799212) (lf 7718232147) (lf 7718232147)) (node (lf 140204444672243) (lf 137998641561612) (lf 140204444672243) (lf 140204444672243)) (node (lf 100066497421366) (lf 1071984262045827080) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 108862792450183) (lf 878301994170105896) (lf 140749837615126) (lf 108862792450183)) (node (lf 1499191) (lf 85768350007324) (lf 1499191) (lf 1499191)) (node (lf 2072797) (lf 9371765743541136310324) (lf 2072797) (lf 2072797)) (node (lf 9445881521099733975230) (lf 1044925283906158628) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1543675913) (lf 95663954616366) (lf 140753058463792) (lf 1543675913)) (node (lf 2056363) (lf 1116991671687872542) (lf 2056363) (lf 2056363)) (node (lf 16577847527) (lf 9372080996614564446262) (lf 16577847527) (lf 16577847527)) (node (lf 3457321) (lf 17181376667) (lf 3457321) (lf 3457321))) (node (node (lf 88859811084653856798556166) (lf 1116999922857476160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 819747496393097256) (lf 1613893) (lf 1613893)) (node (lf 17248919785) (lf 1117010363385905238) (lf 17248919785) (lf 17248919785)) (node (lf 3408225) (lf 108856348868616) (lf 3408225) (lf 3408225))) (node (node (lf 129754989961380) (lf 1144052854756982908) (lf 129754989961380) (lf 129754989961380)) (node (lf 16443285653) (lf 1144008871808450604) (lf 16443285653) (lf 16443285653)) (node (lf 9372063017957968363734) (lf 138004547862540) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 878301993364799516) (lf 17180262412) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 25840603750411) (lf 1135014319756378152) (lf 1098968476816900132) (lf 25840603750411)) (node (lf 100617327796375) (lf 9298122869240100470812) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 1144013269854945332) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 1130512369261789222) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 98961147322420) (lf 140753998643318) (lf 1286173)) (node (lf 12953559197) (lf 1116998268757737502) (lf 12953559197) (lf 12953559197)) (node (lf 13282196222757233557544) (lf 963875879816708160) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3506485) (lf 140754334285892) (lf 3506485) (lf 3506485))) (node (node (lf 1384489) (lf 136352529055816) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 1134999473396236328) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727597867109) (lf 137998641561608) (lf 68727597867109) (lf 68727597867109)) (node (lf 3195245) (lf 91262686642184) (lf 3195245) (lf 3195245))) (node (node (lf 91277957943850287122169870) (lf 1144000075715035164) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104419557713690646) (lf 810743596881182766) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775554793) (lf 118757658394638) (lf 136905775554793) (lf 136905775554793)) (node (lf 1134992876326379548) (lf 140748628738062) (lf 1134992876326379548) (lf 1134992876326379548)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 92369915805726) (lf 135252279214094) (lf 77978150488493595035746308)) (node (lf 130853629149350) (lf 756690505747988508) (lf 130853629149350) (lf 130853629149350)) (node (lf 122610110881943) (lf 819750794525327406) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775456473) (lf 138004682096654) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 43433863667727) (lf 878297596391964716) (lf 1098979475154960420) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 9298275991627431346204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 963869282746941492) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 1071947981182058534) (lf 3350935) (lf 3350935))) (node (node (lf 1288046537603203086) (lf 98966986031156) (lf 8707836088069808390212) (lf 1288046537603203086)) (node (lf 12684992669) (lf 6443040798) (lf 12684992669) (lf 12684992669)) (node (lf 16712016041) (lf 1135012667535917120) (lf 16712016041) (lf 16712016041)) (node (lf 3359035) (lf 1062958374113345606) (lf 3359035) (lf 3359035))) (node (node (lf 57727649128487) (lf 139651063988296) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035945575395639430) (lf 9371909852132142661672) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13724918087124272316468) (lf 91269867290632) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3285391) (lf 107756703318024) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 13086818334) (lf 9002758786880050085908) (lf 1409359877)) (node (lf 92487031301390908245950482) (lf 783712102304301084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288983) (lf 95662746697774) (lf 6510288983) (lf 6510288983)) (node (lf 9445854497302006923448) (lf 140754333892628) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3556941829) (lf 94568939520044) (lf 140748628820006) (lf 3556941829)) (node (lf 1116998273120780468) (lf 864785690750451742) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6778560549) (lf 9298023804341949300790) (lf 6778560549) (lf 6778560549)) (node (lf 3244303) (lf 138004279394352) (lf 3244303) (lf 3244303))) (node (node (lf 29140078370853) (lf 100060658843683) (lf 1153052360986968152) (lf 29140078370853)) (node (lf 17114341567) (lf 1144031961552699422) (lf 17114341567) (lf 17114341567)) (node (lf 16980484331) (lf 138546787385416) (lf 16980484331) (lf 16980484331)) (node (lf 3342661) (lf 140751984877656) (lf 3342661) (lf 3342661))) (node (node (lf 127555698237604) (lf 136352529055822) (lf 127555698237604) (lf 127555698237604)) (node (lf 59928551661581) (lf 810742496161595436) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547829) (lf 130852286480392) (lf 16443547829) (lf 16443547829)) (node (lf 3441021) (lf 972885277557686280) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2617319431) (lf 139646432993310) (lf 1153012774138593302) (lf 2617319431)) (node (lf 101716973625493) (lf 819740900531290140) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 1135002771931267118) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345000124) (lf 140754333909014) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30238650327059) (lf 864786790262095907) (lf 135252279214128) (lf 30238650327059)) (node (lf 1548459) (lf 95663954444318) (lf 1548459) (lf 1548459)) (node (lf 7047274535) (lf 1135007169977630774) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 138003206307928) (lf 3522847) (lf 3522847))) (node (node (lf 8412490009117514285188) (lf 105558351282211) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559289) (lf 6715398561528040243240) (lf 17248559289) (lf 17248559289)) (node (lf 16040943791) (lf 1144050653250650188) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 140754334613612) (lf 3359063) (lf 3359063))) (node (node (lf 59926403915789) (lf 138546787385411) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728659) (lf 94563100852268) (lf 1728659) (lf 1728659)) (node (lf 140204444672183) (lf 10402267148) (lf 140204444672183) (lf 140204444672183)) (node (lf 107212852936732) (lf 101165002031116) (lf 107212852936732) (lf 107212852936732)))) (node (node (node (lf 1006739467) (lf 92363809120296) (lf 9076861016248450646038) (lf 1006739467)) (node (lf 11437260579116744491030) (lf 85768350040092) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 23623114840) (lf 864790090944610356) (lf 23623114840) (lf 23623114840)) (node (lf 141304359002305) (lf 1130537657895387172) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1261056275651919880) (lf 1135002771931029550) (lf 140753998102576) (lf 1261056275651919880)) (node (lf 4362575917) (lf 100060658843678) (lf 4362575917) (lf 4362575917)) (node (lf 15503777959) (lf 105558351380544) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 1130522266879852612) (lf 3457327) (lf 3457327))) (node (node (lf 127005338443943) (lf 1144019866924638272) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940561512599404548) (lf 9150449844055423057960) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990771) (lf 9372081014206750490710) (lf 1990771) (lf 1990771)) (node (lf 3539297) (lf 107756703039496) (lf 3539297) (lf 3539297))) (node (node (lf 26941189316623) (lf 783712100156686364) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269451923604) (lf 1116987273641721900) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9372058511608756486326) (lf 85222083428366) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 107212853313564) (lf 1108015258624950284) (lf 107212853313564) (lf 107212853313564))))) (node (node (node (node (lf 1597573) (lf 95668450738206) (lf 140753058463758) (lf 1597573)) (node (lf 26941189365801) (lf 6715389547731715719196) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804116164807) (lf 819750796135940142) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 738671711003901972) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3422724115) (lf 819749701120606252) (lf 1153030367264423972) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 783718697226534942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 1116991671688233012) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 140748628738075) (lf 3514795) (lf 3514795))) (node (node (lf 1581213) (lf 1116999922052169780) (lf 8560262136579375169606) (lf 1581213)) (node (lf 4362592311) (lf 117653516156958) (lf 4362592311) (lf 4362592311)) (node (lf 15906726091) (lf 5235114056) (lf 15906726091) (lf 15906726091)) (node (lf 3522875) (lf 1098987171132375110) (lf 3522875) (lf 3522875))) (node (node (lf 57727112224777) (lf 10939531340) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 6641611587432091074604) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980549875) (lf 12349300744) (lf 16980549875) (lf 16980549875)) (node (lf 3162487) (lf 129749620228104) (lf 3162487) (lf 3162487)))) (node (node (node (lf 2483134469) (lf 117653516083230) (lf 972878684514615316) (lf 2483134469)) (node (lf 16308953267) (lf 9297942725255005323292) (lf 16308953267) (lf 16308953267)) (node (lf 66526963769417) (lf 1135002771931070510) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040507) (lf 101165137092630) (lf 1040507) (lf 1040507))) (node (node (lf 99516339626117) (lf 1116987273641484332) (lf 1153029267886997542) (lf 99516339626117)) (node (lf 516157) (lf 963864884028997662) (lf 516157) (lf 516157)) (node (lf 15638241445) (lf 100062001168438) (lf 15638241445) (lf 15638241445)) (node (lf 3522841) (lf 138004682096688) (lf 3522841) (lf 3522841))) (node (node (lf 88255274378863047984037892) (lf 100066497658934) (lf 9076870070726705397868) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 1135043453861691422) (lf 1581121) (lf 1581121)) (node (lf 16980484269) (lf 6443089996) (lf 16980484269) (lf 16980484269)) (node (lf 3293511) (lf 1071984265065775208) (lf 3293511) (lf 3293511))) (node (node (lf 7181017131) (lf 117654187327555) (lf 7181017131) (lf 7181017131)) (node (lf 61028197556239) (lf 9371756731943835041836) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827109511271) (lf 135250333057032) (lf 69827109511271) (lf 69827109511271)) (node (lf 3359103) (lf 1044943972181000200) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4764852231) (lf 783718697226534947) (lf 1098960780235505686) (lf 4764852231)) (node (lf 134702322458773) (lf 864776895462899740) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 7084369478396991160372) (lf 1826971) (lf 1826971)) (node (lf 1720444884832141422) (lf 137999715532836) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 118209782145159) (lf 95668450951214) (lf 140750642249776) (lf 118209782145159)) (node (lf 1564843) (lf 819754091852234782) (lf 1564843) (lf 1564843)) (node (lf 7986798663) (lf 9298122883533751631926) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 138004548485228) (lf 3309861) (lf 3309861))) (node (node (lf 30239724216359) (lf 963875879145463872) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 783718700582027304) (lf 581699) (lf 581699)) (node (lf 1144045712696983726) (lf 1144031961552699470) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3539287) (lf 140754334629998) (lf 3539287) (lf 3539287))) (node (node (lf 130303739125925) (lf 139651063988320) (lf 130303739125925) (lf 130303739125925)) (node (lf 14161584277) (lf 94564443062316) (lf 14161584277) (lf 14161584277)) (node (lf 140204310421719) (lf 107762541953036) (lf 140204310421719) (lf 140204310421719)) (node (lf 878296495806578716) (lf 1098968476816801804) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 24740957888523) (lf 92369916117032) (lf 828753601907441700) (lf 24740957888523)) (node (lf 11437512784544503480342) (lf 963856087936253980) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 23623114840) (lf 1116991671688036404) (lf 23623114840) (lf 23623114840)) (node (lf 17249050873) (lf 91269867372582) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269787) (lf 819754099167117364) (lf 1044943977549987910) (lf 1269787)) (node (lf 4094074909) (lf 1116992771199516702) (lf 4094074909) (lf 4094074909)) (node (lf 66527500738601) (lf 1135012667535753280) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244337) (lf 1130533261996294212) (lf 3244337) (lf 3244337))) (node (node (lf 100617059360903) (lf 13086867528) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687948871) (lf 92365419773992) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577896691) (lf 9372081032898448162936) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 101165002031112) (lf 3309923) (lf 3309923))) (node (node (lf 25841409253391) (lf 85766739050524) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106488855) (lf 9372080991117006307372) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440295513) (lf 137999849668622) (lf 66528440295513) (lf 66528440295513)) (node (lf 963856087936163868) (lf 101165136265230) (lf 963856087936163868) (lf 963856087936163868))))) (node (node (node (node (lf 1597575) (lf 98960543219742) (lf 6124994653782087483412) (lf 1597575)) (node (lf 1369121227842879528) (lf 9150359765465805717532) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9076798002144061571270) (lf 864786791067549742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 138001058529300) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013723795) (lf 94568939356204) (lf 1153052357497307172) (lf 12013723795)) (node (lf 106115288719529) (lf 92364211552286) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852597349) (lf 9372062981116543303732) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 16845832240) (lf 3227913) (lf 3227913))) (node (node (lf 319523) (lf 1144013272338382900) (lf 8781695123058330501190) (lf 319523)) (node (lf 4228309039) (lf 139646433067038) (lf 4228309039) (lf 4228309039)) (node (lf 1941613) (lf 6443089992) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 140754334302278) (lf 3440961) (lf 3440961))) (node (node (lf 128104447402149) (lf 136352529055820) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166948361) (lf 783720898263105580) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980582645) (lf 108862053597192) (lf 16980582645) (lf 16980582645)) (node (lf 3424633) (lf 107764488110088) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630814725) (lf 13087014942) (lf 9076861015148939018260) (lf 4630814725)) (node (lf 64324987412501) (lf 7896017197248293535772) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885015) (lf 1144009971320061998) (lf 16711885015) (lf 16711885015)) (node (lf 2056427) (lf 891797948437413910) (lf 2056427) (lf 2056427))) (node (node (lf 810733704834072708) (lf 1144008874291871788) (lf 1153049059096592422) (lf 810733704834072708)) (node (lf 1007677) (lf 1144008871808172062) (lf 1007677) (lf 1007677)) (node (lf 16443547845) (lf 963870381587398710) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 138005219033136) (lf 3473693) (lf 3473693))) (node (node (lf 95119098552453) (lf 1135007172595253302) (lf 1153056760912593012) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 6641602578033813061672) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 69826438324303) (lf 117654187327564) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457357) (lf 1108013062084804712) (lf 3457357) (lf 3457357))) (node (node (lf 15772000427) (lf 1135024762163740739) (lf 15772000427) (lf 15772000427)) (node (lf 1504262753983479822) (lf 7896026213243641315372) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 69826975031351) (lf 10401988620) (lf 69826975031351) (lf 69826975031351)) (node (lf 3473791) (lf 1062968266563715080) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11208417415) (lf 878300894658461736) (lf 972878684648833046) (lf 11208417415)) (node (lf 9002839869819446395028) (lf 9150449837458353291292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 819754094670823476) (lf 2056395) (lf 2056395)) (node (lf 141304358953199) (lf 891802896575283236) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963870385950048390) (lf 963877534318641198) (lf 1044953867785797680) (lf 963870385950048390)) (node (lf 1466523) (lf 98961281417246) (lf 1466523) (lf 1466523)) (node (lf 16577798375) (lf 1144014369366736950) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 138005085356148) (lf 3227943) (lf 3227943))) (node (node (lf 56628540203047) (lf 107215269396544) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 810740298346299432) (lf 1630403) (lf 1630403)) (node (lf 17248936169) (lf 1135043453861691470) (lf 17248936169) (lf 17248936169)) (node (lf 3539291) (lf 90162369495048) (lf 3539291) (lf 3539291))) (node (node (lf 129753983303844) (lf 1144050655733727352) (lf 129753983303844) (lf 129753983303844)) (node (lf 14564237461) (lf 963864884029276204) (lf 14564237461) (lf 14564237461)) (node (lf 140204310323383) (lf 127553751547916) (lf 140204310323383) (lf 140204310323383)) (node (lf 878297595318222876) (lf 12348424204) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 42334217805837) (lf 107213658783784) (lf 891802890870849572) (lf 42334217805837)) (node (lf 101717107859607) (lf 1144000075715428380) (lf 101717107859607) (lf 101717107859607)) (node (lf 106994141370981130044981282) (lf 98962489573428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124410560) (lf 882796796832153638) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1286299) (lf 98966985834548) (lf 1099008063799459948) (lf 1286299)) (node (lf 8389107741) (lf 105558351282206) (lf 8389107741) (lf 8389107741)) (node (lf 13282128667113555558440) (lf 1116998268757852224) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391797) (lf 1130538759554515012) (lf 3391797) (lf 3391797))) (node (node (lf 8486285992611741450374) (lf 13087014984) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 92365419806760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727597867123) (lf 10401988616) (lf 68727597867123) (lf 68727597867123)) (node (lf 3260777) (lf 90163174998024) (lf 3260777) (lf 3260777))) (node (node (lf 61026049777679) (lf 85768349663260) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104419557713788998) (lf 810743595539005486) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1693419988264484952) (lf 107762541953038) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 1116982328255512604) (lf 91262686642190) (lf 1116982328255512604) (lf 1116982328255512604))))) (node (node (node (node (lf 1597587) (lf 105564055535646) (lf 738671705970737172) (lf 1597587)) (node (lf 1466419) (lf 6715398554930970476572) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 9150449847353957941294) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360920) (lf 1062934734143586324) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3556941843) (lf 963864884028997667) (lf 972868784883105830) (lf 3556941843)) (node (lf 136902151184565) (lf 1144006672784883742) (lf 136902151184565) (lf 136902151184565)) (node (lf 7315693637) (lf 864791189248278582) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 138001997414448) (lf 3178765) (lf 3178765))) (node (node (lf 1368227) (lf 864791194952532022) (lf 8781695132953935151192) (lf 1368227)) (node (lf 8523341871) (lf 139646433083422) (lf 8523341871) (lf 8523341871)) (node (lf 68726792429613) (lf 1117010363385823304) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178821) (lf 1071975468972752984) (lf 3178821) (lf 3178821))) (node (node (lf 1044936279962468516) (lf 10939531342) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302231115) (lf 9371729710346070769708) (lf 5302231115) (lf 5302231115)) (node (lf 16712114357) (lf 127553751547912) (lf 16712114357) (lf 16712114357)) (node (lf 3219847) (lf 129754720993288) (lf 3219847) (lf 3219847)))) (node (node (node (lf 107763146588293) (lf 138549404860446) (lf 747680004737122326) (lf 107763146588293)) (node (lf 11363716799950764785700) (lf 7084369465202851627036) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1827037) (lf 9150548926545760272430) (lf 1827037) (lf 1827037)) (node (lf 1711436586065756220) (lf 1062934734277804054) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2080563207) (lf 878300895061114926) (lf 1153055656166457382) (lf 2080563207)) (node (lf 417835) (lf 95662343831582) (lf 417835) (lf 417835)) (node (lf 1892455) (lf 1144014369366573110) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 107764488822852) (lf 3408159) (lf 3408159))) (node (node (lf 125906229502117) (lf 1144014369366499382) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 774711501327269928) (lf 141300197744825) (lf 141300197744825)) (node (lf 69826438094895) (lf 136347495694412) (lf 69826438094895) (lf 69826438094895)) (node (lf 3227987) (lf 1071986464089030764) (lf 3227987) (lf 3227987))) (node (node (lf 26941055131685) (lf 136350381572192) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151123) (lf 864785691690139692) (lf 5839151123) (lf 5839151123)) (node (lf 136905775538391) (lf 85222217662476) (lf 136905775538391) (lf 136905775538391)) (node (lf 13086818339) (lf 140753058463752) (lf 13086818339) (lf 13086818339)))) (node (node (node (lf 2751537159) (lf 864783498371137576) (lf 8560172038198548529174) (lf 2751537159)) (node (lf 30239992635415) (lf 1134992876326420508) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810589) (lf 864790089333997620) (lf 1810589) (lf 1810589)) (node (lf 9445881521099197104318) (lf 1130531060825522212) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5972877333) (lf 107214061436974) (lf 1108015258624950320) (lf 5972877333)) (node (lf 2056347) (lf 1135006070465789982) (lf 2056347) (lf 2056347)) (node (lf 16040911047) (lf 105558351347776) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 17181925560) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120682653817520134) (lf 1135012670153392192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505150469) (lf 7896026211044618059816) (lf 55530505150469) (lf 55530505150469)) (node (lf 1941737) (lf 1135024762163822678) (lf 1941737) (lf 1941737)) (node (lf 3440993) (lf 127550328242184) (lf 3440993) (lf 3440993))) (node (node (lf 1433647) (lf 1144052852273938499) (lf 1433647) (lf 1433647)) (node (lf 1098999269854691524) (lf 963864884700430380) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9372063017957968363702) (lf 130852286480396) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 864780749122306076) (lf 129754720993292) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 43432789794827) (lf 1144006675268616232) (lf 140748494602276) (lf 43432789794827)) (node (lf 135801968418983) (lf 9371909845535072895004) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 963869282075787316) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 1130522264866586662) (lf 3219847) (lf 3219847))) (node (node (lf 10478020865789331144716) (lf 107214463926324) (lf 7969885260326791331908) (lf 10478020865789331144716)) (node (lf 16980123837) (lf 1135012667535654942) (lf 16980123837) (lf 16980123837)) (node (lf 16712016103) (lf 9150548936441364922432) (lf 16712016103) (lf 16712016103)) (node (lf 3359031) (lf 972886381565771846) (lf 3359031) (lf 3359031))) (node (node (lf 26940786663461) (lf 138546787188803) (lf 26940786663461) (lf 26940786663461)) (node (lf 126458200121538) (lf 1144006672785195048) (lf 126458200121538) (lf 126458200121538)) (node (lf 68727597867061) (lf 85222217662472) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309933) (lf 101166210138120) (lf 3309933) (lf 3309933))) (node (node (lf 91277957943849737030778894) (lf 6346436651858344083484) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104419007622332438) (lf 9150395804158429397038) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775554777) (lf 127553751547918) (lf 136905775554777) (lf 136905775554777)) (node (lf 1135014318951071772) (lf 12348424206) (lf 1135014318951071772) (lf 1135014318951071772)))))) (node (node (node (node (node (lf 1106053) (lf 107213658325022) (lf 1044943972181000206) (lf 1106053)) (node (lf 130854635823274) (lf 9297915703657241051164) (lf 130854635823274) (lf 130854635823274)) (node (lf 135804250415303) (lf 819750794793762862) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 138005219033102) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9961448981879698046982) (lf 810742494416699427) (lf 1107986674409717796) (lf 9961448981879698046982)) (node (lf 9076653869361651925142) (lf 9372062967922403770396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 9150548929844295155764) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 1130534359494672422) (lf 3416479) (lf 3416479))) (node (node (lf 1288063580369010710) (lf 98962489499700) (lf 1153040265016705092) (lf 1288063580369010710)) (node (lf 16980091053) (lf 136347495497758) (lf 16980091053) (lf 16980091053)) (node (lf 1117020816129425576) (lf 1144019866924875840) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391803) (lf 1130533262130511942) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241161) (lf 5235114019) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 1116985074618466344) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104933028083) (lf 137999849668616) (lf 139104933028083) (lf 139104933028083)) (node (lf 3482023) (lf 108856349163528) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 13086851102) (lf 101165002260500) (lf 2483101701)) (node (lf 12282405043) (lf 7895990175650529263644) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882121) (lf 963865983540854830) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854496202495295672) (lf 738675561106538518) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 99516339626131) (lf 94564442988588) (lf 1044936279760633894) (lf 99516339626131)) (node (lf 1116994424628740264) (lf 94562832187422) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 15906709733) (lf 9371810780636921724982) (lf 15906709733) (lf 15906709733)) (node (lf 3293455) (lf 129752774836272) (lf 3293455) (lf 3293455))) (node (node (lf 29140078338053) (lf 100060793061411) (lf 9076861061328427384936) (lf 29140078338053)) (node (lf 12819292335) (lf 136347495694366) (lf 12819292335) (lf 12819292335)) (node (lf 15906726061) (lf 139646433230920) (lf 15906726061) (lf 15906726061)) (node (lf 3162439) (lf 140754334449752) (lf 3162439) (lf 3162439))) (node (node (lf 1400875) (lf 138549404860494) (lf 1400875) (lf 1400875)) (node (lf 1495254455082893380) (lf 7896017206044386557996) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 9298276040563618513076) (lf 138004682096648) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3473789) (lf 1044942872669356040) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4764803079) (lf 139651063988254) (lf 101165136478230) (lf 4764803079)) (node (lf 134702591025317) (lf 9297978754052024352796) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 1144009971320225838) (lf 1827027) (lf 1827027)) (node (lf 9445872513899808129212) (lf 747687708499165220) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 47830836371475) (lf 864786796906020910) (lf 17181376560) (lf 47830836371475)) (node (lf 1548443) (lf 1116988373152940062) (lf 1548443) (lf 1548443)) (node (lf 7986864231) (lf 1144014369366589494) (lf 7986864231) (lf 7986864231)) (node (lf 3178789) (lf 127555698122856) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 105564055650368) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151800) (lf 7084333443002902364200) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114718439) (lf 1144052852273938508) (lf 17114718439) (lf 17114718439)) (node (lf 3408215) (lf 1099009161364930670) (lf 3408215) (lf 3408215))) (node (node (lf 90671650296583557193433100) (lf 138551552344160) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16309215443) (lf 94564443029548) (lf 16309215443) (lf 16309215443)) (node (lf 136905775440087) (lf 16844718092) (lf 136905775440087) (lf 136905775440087)) (node (lf 756694358065217564) (lf 90163174998028) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 80396297311661228071944203) (lf 107213658587176) (lf 1153052356557783062) (lf 80396297311661228071944203)) (node (lf 11437512784544503578662) (lf 1116978477548535836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 23623114840) (lf 9298023803242437673012) (lf 23623114840) (lf 23623114840)) (node (lf 17249067257) (lf 140748494503963) (lf 17249067257) (lf 17249067257))) (node (node (lf 153937533648916) (lf 1135014320159031342) (lf 891820490707484740) (lf 153937533648916)) (node (lf 4362575901) (lf 100060793061406) (lf 4362575901) (lf 4362575901)) (node (lf 9076870068535266164902) (lf 963875879145537600) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 1044942876092203076) (lf 3506479) (lf 3506479))) (node (node (lf 100616656707719) (lf 1144021520621748288) (lf 100616656707719) (lf 100616656707719)) (node (lf 125357547602052) (lf 92364077596712) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986913395) (lf 1135043453861691488) (lf 7986913395) (lf 7986913395)) (node (lf 3162467) (lf 127550328258568) (lf 3162467) (lf 3162467))) (node (node (lf 61026184060967) (lf 810733698323562524) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269854576788) (lf 1135001672419639340) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2039929) (lf 85222217662478) (lf 2039929) (lf 2039929)) (node (lf 85767142006812) (lf 140753326931980) (lf 85767142006812) (lf 85767142006812))))) (node (node (node (node (lf 1138823) (lf 95662008287262) (lf 1108015258624950286) (lf 1138823)) (node (lf 35737416622125) (lf 774704902915325980) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068487) (lf 9150404811357684154414) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956283577) (lf 85222083657748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570207763) (lf 864785697394393132) (lf 1153040262869221412) (lf 5570207763)) (node (lf 106115288719541) (lf 810740295393411102) (lf 106115288719541) (lf 106115288719541)) (node (lf 8929278100447367282850) (lf 1135006070466150452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 140754334040102) (lf 3547567) (lf 3547567))) (node (node (lf 1573020) (lf 1135006073083625524) (lf 8707836089169320017990) (lf 1573020)) (node (lf 4362592303) (lf 6443073566) (lf 4362592303) (lf 4362592303)) (node (lf 16040943819) (lf 117653516157000) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 1130537660177088582) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128457) (lf 6443073603) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964745) (lf 6715398563727063498796) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104664576181) (lf 16845832200) (lf 139104664576181) (lf 139104664576181)) (node (lf 3211639) (lf 130849266073608) (lf 3211639) (lf 3211639)))) (node (node (node (lf 4630618117) (lf 117660831105054) (lf 140749837598740) (lf 4630618117)) (node (lf 8929043885775664726162) (lf 9371729701549977747484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288969) (lf 95663954690094) (lf 6510288969) (lf 6510288969)) (node (lf 2072827) (lf 138001058545686) (lf 2072827) (lf 2072827))) (node (node (lf 10537312389) (lf 1116999921515298860) (lf 8560262118987189125158) (lf 10537312389)) (node (lf 499763) (lf 94564442800158) (lf 499763) (lf 499763)) (node (lf 16443613413) (lf 1116992771199664182) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 134150821412912) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414891845003001860) (lf 100062001127478) (lf 9076897092324469669996) (lf 88255274414891845003001860)) (node (lf 1441187619047702576) (lf 1144050653250650142) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 139104127590573) (lf 136347495546956) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342663) (lf 1130534363923857512) (lf 3342663) (lf 3342663))) (node (node (lf 90068884478223274941366282) (lf 117660831187030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197523471) (lf 7084369473998944649260) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511255) (lf 138005219033096) (lf 69827109511255) (lf 69827109511255)) (node (lf 3383707) (lf 1062958370958917640) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617434119) (lf 783718705078321192) (lf 1107967979624464406) (lf 2617434119)) (node (lf 6936804533563976614036) (lf 864776895597117468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 819754093328646196) (lf 1728715) (lf 1728715)) (node (lf 1720444884832141374) (lf 101166076878884) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 100065692762246) (lf 107214061240366) (lf 1044943972181000240) (lf 100065692762246)) (node (lf 1564827) (lf 864790088797028382) (lf 1564827) (lf 1564827)) (node (lf 7986798631) (lf 9371909859828724056118) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 130854233006190) (lf 3326245) (lf 3326245))) (node (node (lf 30239321546759) (lf 963877535526600768) (lf 30239321546759) (lf 30239321546759)) (node (lf 614467) (lf 9150368779262130241576) (lf 614467) (lf 614467)) (node (lf 16040960233) (lf 136347495694414) (lf 16040960233) (lf 16040960233)) (node (lf 3359067) (lf 140754334679156) (lf 3359067) (lf 3359067))) (node (node (lf 130304812884133) (lf 1135043456478969976) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443482329) (lf 1116987273641558060) (lf 16443482329) (lf 16443482329)) (node (lf 140204310421687) (lf 108862053597196) (lf 140204310421687) (lf 140204310421687)) (node (lf 783712100156727324) (lf 140748494503948) (lf 783712100156727324) (lf 783712100156727324)))) (node (node (node (lf 42333143932939) (lf 107213658636328) (lf 1153012775078117412) (lf 42333143932939)) (node (lf 93696104730988573316399126) (lf 85768350056476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 843877) (lf 1144013269854912564) (lf 843877) (lf 843877)) (node (lf 141304224751809) (lf 137999849750566) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 237595) (lf 878301994975412276) (lf 140750777417798) (lf 237595)) (node (lf 8389107765) (lf 1135007169977434142) (lf 8389107765) (lf 8389107765)) (node (lf 66527500509225) (lf 1144019866924712000) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309873) (lf 1071964473856475204) (lf 3309873) (lf 3309873))) (node (node (lf 127005875364007) (lf 117660831105096) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834057990151) (lf 1116985074618269736) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577880275) (lf 138003205521435) (lf 16577880275) (lf 16577880275)) (node (lf 3342691) (lf 140747420631048) (lf 3342691) (lf 3342691))) (node (node (lf 61026049810471) (lf 85767007485980) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254295) (lf 6715425586424339398702) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528306077785) (lf 10402267150) (lf 66528306077785) (lf 66528306077785)) (node (lf 85768349704220) (lf 891795194289242126) (lf 85768349704220) (lf 85768349704220))))) (node (node (node (node (lf 1335435) (lf 107214463729694) (lf 675621311187435540) (lf 1335435)) (node (lf 1369129474381430828) (lf 9297933718055750565916) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8191327264458147414166) (lf 864786791201767470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185273) (lf 882790749048438804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 107213927055404) (lf 9076897052742051069988) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 92365419511838) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047258181) (lf 9372080995515052818484) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 107762541953072) (lf 3293449) (lf 3293449))) (node (node (lf 352291) (lf 1144013269854871604) (lf 1153049061244076102) (lf 352291)) (node (lf 4228309023) (lf 6443089950) (lf 4228309023) (lf 4228309023)) (node (lf 68726792478797) (lf 136347495546952) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506497) (lf 1044953871208480856) (lf 3506497) (lf 3506497))) (node (node (lf 128105521160359) (lf 138551552344140) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 783720898397323308) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104933028021) (lf 138001997414408) (lf 139104933028021) (lf 139104933028021)) (node (lf 3449251) (lf 108863999754248) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 136350381572126) (lf 738672805482364950) (lf 11074183301)) (node (lf 33538661720085) (lf 810733701276532764) (lf 33538661720085) (lf 33538661720085)) (node (lf 16644776150) (lf 963865983540903982) (lf 16644776150) (lf 16644776150)) (node (lf 2072701) (lf 1130522263792844822) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1144021519279570988) (lf 9076861025044543668262) (lf 1237015)) (node (lf 516147) (lf 810743593928343582) (lf 516147) (lf 516147)) (node (lf 16443547813) (lf 100062001201206) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 17180262427) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 1135007169977540662) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028272) (lf 774711499716657192) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438324271) (lf 1117010363385823308) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359055) (lf 1130538761970434152) (lf 3359055) (lf 3359055))) (node (node (lf 11745452171) (lf 1135024766928781398) (lf 11745452171) (lf 11745452171)) (node (lf 12322920480632667160590) (lf 819749696624312364) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 113039213253971786519593046) (lf 16844439564) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (node (lf 3506559) (lf 140751984590856) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13355901063) (lf 819747494782369827) (lf 1044936278686892054) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 9371810766343270563868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 9150404814656219037748) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106334) (lf 1130512369127571492) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117659959222406) (lf 95663954444323) (lf 1071975465952673840) (lf 117659959222406)) (node (lf 2056371) (lf 963869282075574302) (lf 2056371) (lf 2056371)) (node (lf 15638257863) (lf 9298276005921082507318) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 135252279517302) (lf 3309863) (lf 3309863))) (node (node (lf 88858040197222780681601030) (lf 1116998271643877440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 9371756729744811786280) (lf 1663171) (lf 1663171)) (node (lf 1958121) (lf 1144050653250650190) (lf 1958121) (lf 1958121)) (node (lf 3318163) (lf 3221323784) (lf 3318163) (lf 3318163))) (node (node (lf 129754989961386) (lf 1144050653250650179) (lf 129754989961386) (lf 129754989961386)) (node (lf 16443449493) (lf 94564443078700) (lf 16443449493) (lf 16443449493)) (node (lf 140204310192311) (lf 138004279394316) (lf 140204310192311) (lf 140204310192311)) (node (lf 878300893853155356) (lf 108856349163532) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 9887652997285959254020) (lf 1116985077504344104) (lf 972867685371478052) (lf 9887652997285959254020)) (node (lf 135802102669479) (lf 963856088607408156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 1116991671688069172) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1130511269750145062) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 107214463893556) (lf 1108015263054217324) (lf 1269907)) (node (lf 12953559221) (lf 963875879145439262) (lf 12953559221) (lf 12953559221)) (node (lf 108807751456828358694338600) (lf 1135012667535769664) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 140750642962500) (lf 3424565) (lf 3424565))) (node (node (lf 8486322021408760414342) (lf 136350381572168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 1116985074618302504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528306159669) (lf 16844439560) (lf 66528306159669) (lf 66528306159669)) (node (lf 3309929) (lf 101166075904008) (lf 3309929) (lf 3309929))) (node (node (lf 91276186993368266130636814) (lf 1116978477548159004) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12617969311018801217558) (lf 810743595673223214) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1693419988130267224) (lf 138001863180302) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 1116999920441557020) (lf 972868784883023886) (lf 1116999920441557020) (lf 1116999920441557020))))) (node (node (node (node (lf 7158066364012550996100) (lf 105557613084702) (lf 9002749779680795328532) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 7084333436405832597532) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 9298023799943902789678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 1071941933398343700) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29139004465171) (lf 963864889196724268) (lf 1044926379994775590) (lf 29139004465171)) (node (lf 136901614280873) (lf 783720896249823262) (lf 136901614280873) (lf 136901614280873)) (node (lf 7315693605) (lf 7896071254737473241142) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 118757658394672) (lf 3195149) (lf 3195149))) (node (node (lf 1400995) (lf 864791188510081078) (lf 1153049062452035672) (lf 1400995)) (node (lf 8523341855) (lf 117654187327518) (lf 8523341855) (lf 8523341855)) (node (lf 68726792233005) (lf 1135024762163740744) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195205) (lf 1130534362850115672) (lf 3195205) (lf 3195205))) (node (node (lf 127554691580068) (lf 6443089987) (lf 127554691580068) (lf 127554691580068)) (node (lf 7181295691) (lf 6715425585324827770924) (lf 7181295691) (lf 7181295691)) (node (lf 16980549861) (lf 138004279394312) (lf 16980549861) (lf 16980549861)) (node (lf 3375485) (lf 130854232637448) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1105927) (lf 138546787147806) (lf 828753600967917590) (lf 1105927)) (node (lf 11363716799950764785684) (lf 819740899189112860) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1810643) (lf 9298122879135705120814) (lf 1810643) (lf 1810643)) (node (lf 1711436586065690684) (lf 1071941933532561430) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3691241495) (lf 819750793317302307) (lf 127555697705008) (lf 3691241495)) (node (lf 94905178124558540946620442) (lf 95662612267038) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7449944167) (lf 963870381587415094) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 138001864130628) (lf 3440927) (lf 3440927))) (node (node (lf 125906229436549) (lf 1144021519950659638) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559295) (lf 9150359772062875484200) (lf 17248559295) (lf 17248559295)) (node (lf 13503584176538450182190) (lf 138546787385420) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3277139) (lf 1130534364192292972) (lf 3277139) (lf 3277139))) (node (node (lf 26941055082509) (lf 136347495694403) (lf 26941055082509) (lf 26941055082509)) (node (lf 12470512451469747699730) (lf 7896071249239915102252) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775538359) (lf 90170355646476) (lf 136905775538359) (lf 136905775538359)) (node (lf 136350381572163) (lf 1108015258624950280) (lf 136350381572163) (lf 136350381572163)))) (node (node (node (lf 4899020805) (lf 878307491728326696) (lf 8560181045397803286550) (lf 4899020805)) (node (lf 65424633258023) (lf 1144000075715379228) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353181) (lf 864790089602433076) (lf 16980353181) (lf 16980353181)) (node (lf 9408965512754617893054) (lf 1062939682415673380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5972877321) (lf 1116988376039227438) (lf 140753461166128) (lf 5972877321)) (node (lf 9224227824150015983770) (lf 1144013269854748702) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040911015) (lf 963875879145504832) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 891820488761327684) (lf 3391789) (lf 3391789))) (node (node (lf 88859811120685952352403462) (lf 1135012667535679552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940561512800755778) (lf 819747497601056808) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 2105581) (lf 1144031961552781398) (lf 2105581) (lf 2105581)) (node (lf 3473761) (lf 17179967496) (lf 3473761) (lf 3473761))) (node (node (lf 26941189349415) (lf 1144052856904466556) (lf 26941189349415) (lf 26941189349415)) (node (lf 990910679371776148) (lf 9150548925446248644652) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9372063017957968232630) (lf 138004682096652) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 878307490923020316) (lf 1044943972181000204) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 43433863536651) (lf 783720896249823267) (lf 891813892295540772) (lf 43433863536651)) (node (lf 135802505322663) (lf 1116978477548699676) (lf 135802505322663) (lf 135802505322663)) (node (lf 1925351) (lf 98962489589812) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 1044926383417786406) (lf 3260675) (lf 3260675))) (node (node (lf 1279055281468424212) (lf 107214463942708) (lf 8560181070686570725444) (lf 1279055281468424212)) (node (lf 12685058221) (lf 1144019866924613662) (lf 12685058221) (lf 12685058221)) (node (lf 15638257833) (lf 9298122889031309770816) (lf 15638257833) (lf 15638257833)) (node (lf 3408183) (lf 1130522267014070342) (lf 3408183) (lf 3408183))) (node (node (lf 22542605918217) (lf 138551552344136) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661100425350) (lf 963862685677174824) (lf 117661100425350) (lf 117661100425350)) (node (lf 66528306044981) (lf 137998775795720) (lf 66528306044981) (lf 66528306044981)) (node (lf 3162479) (lf 882796790993436680) (lf 3162479) (lf 3162479))) (node (node (lf 131403384971431) (lf 6420223628153316507676) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748119) (lf 9297969756748374245422) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554745) (lf 138004279394318) (lf 136905775554745) (lf 136905775554745)) (node (lf 1144003926019784732) (lf 118753161773070) (lf 1144003926019784732) (lf 1144003926019784732)))))))
set_option maxRecDepth 524288 in
private def p31980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c68f884f4a36f11848db5279a3e213da8d0c5fd2341493608e924ca4ef186421b4c6789c2319a1b1c34b092e0d8a91bd15b065d0f661a69236879b0f641e6527586960d8a939c11502b949c632a85da82f3015408e828102f149be24a85ef243d48de1f683768ea7045491b474988761d243cb8752a4db131491f526b892e12fc27a524d89c64932934c7770d2f1d5c34b8062a4231a6490884f4a4cf484434c440d881e1032932c6d908ea1c3c3b7525780ae495a3c0c3cb08b11da62a084750f021e743b4477b8f3a1dea351c79b0d451e0e3c887828a47070c24e83a50a45498e36882148433045410c47058f5e1c1415f523f822a060c91f437589920ebc1ba5261810a47b28bfc11d22fd0f9e914808887c70f8c21f83e6a4bf0be40e8525d86ea496e04486a50e55113e2278449082949661698200a3df123c0dc8545040d08660ad82190da347bc36845238a12148a92bc4d7070549562418485003d494e1a68263245e490491dd23b0e5910362068458a4a316ec247427f808e48f213ec27d04fe0b7a927c79d0ed211d20bbc11d02ed1e363cd878ca49b09dc0bb524b869600a41b152498d621af2923c1b905bd4916014841ca4870454267826302b9490608a84d102b946d626c91b48a7f142429f523f83ca056a91ec34d099a0fac1bb47798ef21b6291dc7570dad121e243854c87ff10141ff8458a47313dc8ef8770a46f079c0ad441d869612841b1441b8836111c20e523580b2464a919c3c1083148c62b684b5091d488e13192228ef31c3c3bc84f2a45f13341f9837685171d5c34b428985120b2c145522d89521844283522b8952184c2835223822a488a914c6d50d4b1e4435252278012001c0675225800e0342911c4c5009e05721bec56d0bfe178212cc35506f9095612c82c304a945fe02c917e98cf101c1be4ba181ae319c1798ba081af0ba417182e51755034e221843d0652196a008c0d70022034a910c5c523611b863c386e0a43f130c27b521d897205221e6c3cd08b1486e2b685a6a43315b490bc4b50b4d48561938282a427024c06852118e1e1de2096c113005a0714096520f8162094a2f1c6310c5e19d22efc5df0902178a906c11d02f3138c0bc520b8646463a904c7b90e1b0afc38d870ca40f09a4902c7b30e031e5c38052038bba176c140841687870f0c2b8478b8f3a1e2a900c11f0366007a8f6c04723d947fe009848e86eb0d341ba51fd869a014c1bb51fb844e0b7a8fcc2c705b207428fbc11d09be123a8fac7190d211b2603186c90f3a1a4a376c7910dd947ce27a815b23e31c643b851ef8f361ba28f6c34d06ea1c9e03187270f361a428f5c1b1040147a624786330ade11628f3c2bf0e221ebc38247a1861e0cc2343c7a10d0e1d6c23451e5861e0cca8f1c2e706651e563d285f30d131a243ca436186960d828f0c34d06e1477e3cd8726a3bb044c096463b8c5618ea8edc62b05de18ea8ecc497072613da8ebc5a30c890ea61ce83a8a3ab18c423085d70cb5474e32c8277041147460788317017e041a8e7c0f10636021408451ab861e46aa8e6c59f0b1a123a8e5c62d0b5e19328e4c2f30a3e18fa8e3c46b066a47163b087630e2d470e192865ca3830fe433ec74b0d7d191e31786450c8e15b4257848e8cf7001433e867aa37f143c1d0438580ae0e128dec6310b76196c2238570a37711ac32891b98f5a1d62355c7970d550e161aa841309c20e128dbc32b0cbd46d608e8275032e05da8d9c49902590e0e1aa8382a3630ca432c51af845a0b7a8d6c227050946ae17483348cbf18c432f437f86aa0dfa8d4c353023600ec00f51a7836207423bfc79b0efd38167028e0308b1469625c803b06cd1c8e3ab8722a3471e7436451a18ada17821bfc40906fd1b3e26b8380870710241c146858d0a1b3a035c0f900d546661aa837e87030d541c0519386aa466235dd1930d75467e2998206a33b0ecc3dac68b0d8118e631586388e731ed439c519b8c6205e426f84e30cbd46662728380a32f04740bc4095812a033a8cac093019d464e3d78758a32302bc054801ea31f06c4103518d86aa0e128c5d17b08d5462608e84e502f1461e0d8852d03ad46161e083e4a3071c84350c7910d411cde3d78736a30318bc323471f8f3a1c7a8bfc4e502ed1d163d78744a2fb1ac43ad468b8d161ce236fc7a30dbd45ee8a5875a8e971a243a447038e961d8c38151798e461d5c366517785f245928bac6f70f2e1aca32cc6310cb145ce38f879d0ee518f62be82ef0c7945c637b87970f4945be0d88202a2db0ce43d4516b8a2a45928b4c7ad0f3d457e176915e84170a34169820aa2cf047c09082dea2cb06c40eb5163858a080a8b0c62b0c79457e315857d0c7945768a78332a2b71c4c358c7a30d61456609982ff03a1455e38986f58f461bd28aac35706b211628a9c35509ba015c1c05151844e06c417f82de81ff03bc07f514fa2961c4a3b3c21f04d11c663cd86d08d1f1a3c38c46798cf21d9c23a47b58f0e1ed2372c7870dc91b8e3d786e2a29b0f041f0514b8f461e828a4c711228f1ebc35d51458f6e1b0e3b186c28f5b1ebc3d6514385860a128a0c2ff03a544fe23a87710f361d9a346c3350f5a1ebc38843398d1a1ada19bc339055a0cda89ec0ef05ce03fa89dc0f10622041a89cc30d066d44de28982d908b1) (ReplayFast.packedGroup 6 0x4b0a96ad12d09be01641c052c589324a6a8a1d1430d254b0e9619092a53b44c489650f7a01e437489690f72263449c2aa9130a1ef3efc0c7912d09be43dc8bf81772232001c94e50f7a1ee3efc0c7912d09be010413a9065258a05b496b802125aa424c01d80371fca442c81a806506960e5c24b808b00c61a4c145867b0eee11cc27a52d59f7e063c95392d4a5af3efc0c7929d25ab0e0488c52cd8e260cca953c4c307224a9a962d12d09be05d40038059253a4462953c02709324b1a94ecfe509863efc1c892d105161ddc93f84f5221612441b3512da25a4a7495391271fca4b14966909321ba4b4e24c84bf251a4a6a968c0230082018a966d2cd0d221c64896929d1f7e4b4485b80450ea64372968d2cd05161ddc962912d254e449c25f929d24fe13d48858491092a00ec89790f7048e064c0a352cd9f7e4b34020900ea59f10243cb52cda58a3efc7f28023253a018a965c247028d4b2601184bf258f484403152c5a58e4b1483252c7a54e449c7df839122320e641bf9120a58b4a9c8938fbf073244841cb910b01b60f5481a52c3832643da960c24501694afe251929aa57712ac1b3475389961d4a953d0dd225a3efc807804103d64a9c38c86a3256a42dc95d808900ca3f9295dc3af2232016436752a7a1ee4aec7df90dd00824a7489686910d8e018c7f28065257e40d495380db2232419426483af236a1e6c85b52bf9fca3efc95e910b07160e5488c912107ae44bc250929b0d9e424c00392b8a57b12ac01c8366a5773efc0108027004a424c81a92b9833212b495bc245028d4ad62658762a567015c36752af8996008c95752b1844e0a1a957c1f500c64a8e8fa815aa53b4a7c95191271f7e43740c18189216e43dc84991b5006e4a7483252ad81c24482955c4d72553186c28352a79f7e036c070906524ae4482952c0db20c94a8e7df818f21b94a862728174a53f3efc94f90930312437294fcfbf21ee4a7c85b818321b94a7e0bd8fbf21ba063c89384ad236a051c8328245253b036c81a529b805a06fc8ee529987d20de294bc227064e0a1a94ac43d08314a4e23b8380a5230bfc8b2528f895a0512946d1a30ee613d2945c04b03ca131410c5179894a47748bc9274a51305dc0ba814722a20512943c4b9028d4a1616681d6a50712e40a2527d806a49d2938c4c5030e056a3c0c3d10f010f6602883d8a343138c14091a0a4df0c841a3526d88d21c2c3ad525b809a0dd40f5925a8eeb16e43a08774a4a708b41e1523f8372123a91dd17309f1460e24e8065005e070c03c918306c148c619482de8ec315b42fc92708157142c3b040978156025a917c4970f0d48a60f2815a87cf13440f283e68f3707943cd520389aa181c28351f381820de227dd06d030a41c227cc4fb08de13e28ebce551cae1162105c3270415474e169828ca3931a0436b51b38e220cca8cdd27f092e00cc3b991438e3e49d289bc04b03ca13140ad47afa47649023d1d143068d1e7625883668f370224914815a87cf0f9c0af479789ca46323c9c4e324051e4619491d28f0f13148f94785823a466a3b7c635226d024e02a80928edb0e34937476b808249b23b1c045247d1d861a992308eaf014c9294755869a48ba3a8c11323651d3e31591c88e8718bc8eb410981e20422098c113026104ae089812a825f044c097410181de040207ec0ef01f90d7e1a5835e86cb0d2c1b2410b81e2042a083c0f1020d0416078810482bf04540af4157822a055a1bbc34d06ed056e08a815a82b304540ac46538c5a194a327c62d0c9d1936316864c8c7b18ac31e4373869a0dca1bcc34d06f118fe315863e8ca318b4328471b872649f2362c71b0d891ae638d86b88d5b1c6c356470f8ec61d82112c70f04491a0e38786828d331c3c34c46f18eae1bc2340c7570d011cb63ab872c8d4f1d5c35340678f0e019a39ac7870e691cc63c387308db71e1c36d46f78f2e1bda385c7a30e1519fe3d1867e8e671e8c399473b8f5e1cea37ec7af0df91b763c286dc8e831e143c941af8f2206ba34fc79d0d3d1c1e3cd87068cef1e6c33b44758ede11d239fc76d08e91cf63b5847488771d5421d473b8e9e10ea385c75108750efe3a183be8e131cf41df47078e760efa378c741077d1b7639f83be857f1c2c15f469b8e120afa33fc707057d08963788224835f1b740d740678d36019a002c67f000919de33b80048d031a0400246838d060012940c4dd04b10dd60268374a483014c920427f871e09fa90ec11b24390f0e31983c2825b127c09651bf86ae46fa8e1c63123850dfe02b837e8707015c1c1409781ee025a2b8c6330ae1195e31886568cb718c432d465d8c6219720bac11d02e905ce08e817287430d5c1d0410381ea040a0a4c11b0291051e08d81468287046c0a14145823605120b8c11d02e1144e31a85128c8b18bc32246438c5e190a320c62f0c8108be090822e8283046c0a046498c5e192293cc2f522c10d9e1a98366a36b01548da51d5865247528c4c059231146961a991a4a4730b4c166828486e3007c241817483b7130c1a6923906e10576262811524f205720eac1d5058a076a93fc49709e949f60198362a3e706148f9527b89ba0e028a8c32722a11ade35b82bf0ec61c2a049c09324f51b6638786d8a4f70a0406a427184e20b7a938c4db24e147ce08a81e723e5)) (q (ReplayFast.packedGroup 6 0x3c149c382031d06079c46880750fa94e1e264802f02f606546d08f290716011c9bbc06324ce49fa442c2c705b2075c44a937911320b3c9bb8f3d270e081c442538783d638029bbc2c705b2075c07c80f7112a046c00f937902462264167937304064e1a44ac899058e0b640eb82cf112a081c9b880f701f222149c593871e7a397c0f38e83023a007c241817502f64dda9c3c88501ee03e49c0811d003e0d4c9c3538b910a37749c4c1eb1b694dc69c493711bb14e260df81c31cbd4e069c081eb03ca3a129c0c457089a11142298deb26fb079c7024895858e0b640eb8ea7112a371244cc2c705b2075c44c8ea71b8a4de444ace4b038a03dc07c8895074a4df474b53799b8a3a9c07b80f9023646a400f8e9706aa0e9474d896b071636229bac0f701f24e0244cd379058e0b640eb937501ee03e444c81c1038636fc08d801f0386370c16c82cf040236d49c481e50a3e23429c4cdc305b20b1c1678445040236d40f285592302239a9c0c145023611ec00f4899858e0b640eb937526f24e0444c538586220cca44ac0f701f2225444b801e91330b6407b82cf01f208044429387003e2264404938511294e1e44d889710164e160428df5074a36d29c1d38302fa06246c253839c8e060c6c0538181f203dc9bec353003e11f41b35379858e0b640eb937501ee03e49be801f08fa4de41b38eeaa6f33a0c08d8e5f02fa37642428fe50d8e1c649bc83811e094de6268805326f14df616382d903ae4dd47418dd906a60d547758f05005e134402993811cbe06fc252817d23ba4df436353819d060d54782805309a20d4c775802f08f605140bd8da107164dfe031869126fb1c649bcd2291c014dd607b80f9023a007c23d93751bb24de472f814503263b2a9bcc1bf26f24dee2ab8f28a6ef0d4c77584a5005e0d547828da107164dda9bcc3551e0a0d4c775838911254dd61a9835526e6070424f889726ea37346e780350aae37542618389251b062c9468750a6eb0e949ba5377808e1c0a9bac3530ab23bda9b9c47b06aa0d4c9b981c3112e0e947298edf028a06546c88ee70722224a9b9cdbf028a064c6e4488581ee03e44428881003d4dc60e08dbea33703e407b91a91b9a00dc6b88db9072e466a9b7c0c102091d0e22d83030e854db61238142a6d701d4080512d80ea44b40805369896212bc1ee5367a2ba18fa98ac66d26294d96336830908be4d1c8c0858726a54d8e186826506661c0438a53618c6a143e2878458a6bf047c08e8200a6bb16741f1535b8c5a03bc38553598782107a9abc169033d4d0e1269342a6ab06dc10353538a521494247458f8b1e16842475351a33246e4234534fa2fa11aa9a6c10926971aec234534982c208129a3c3090c894d1622f9314a68712dc0a453418b860826230865a840b08241668204a67f1a1c3a7512d873a44b299ec54b26714cee91c8202a6730cac32e41fb810a14f40fd533789c605ca99ac2fd23014c9e18f85b5264d4cce18f8650a66311848e1532f85d60494120532d89660512975c09925d5482631685b1043e4824327532b84ea01548ca53298f2a49e2993c0c9264b194c8a2810a8dcf1b9c0fd532380aa05c2990c4b302854c7e2e2865aa63b19fc37f82648dcf1b0c373531b829a07da8b8d17104794c6610f823ca62f12dc2598648a62b0c248c041bd857a06f411e53138cce4c462a59220a61f0adc11f43ab873a0eaa986c6810e7d4c2e2958527091d4c26189864ea5f706c497d53078266066a144c5a9016e0a22982c331229e18fa902d2050c9d4c0e1ce83a684cf052c13352dd85de4b748b053018e021afa97fc4df02e54bf62a592fb8656081a97cc7ad0ca1427e0bf909ea5ef05b410047998d1e1e6297ac5af0c9d4bce0e884b3028d4bc617a85150c7d4bbe0998250a5db0f0420b52eb8ae6094a974c52d23014b9e3da83b4a5cb108c23652e389c20962970c53d0ca14b7e05180fea5bb45c411f47398ca21ce41da52db84ae4b6616981d2a57b0c8c10343c987921162956c36b07f54a962da864ea53f030c1345199863216c43275131843e1c120e5c233039544be26c8172a25b0eac39a86b4a24f12dc0a1512187c20f7488cc0390f39442e01b8140a1ef02dc2d48286a1bb058410050b780ea147c7ee5093895a050a832c143028211dc0038174a06b015c8cc500f89de3ef27f2c4a525353efe268815a8e071b2494d4697804e1b2496243f9893213d20f9c6970dad01fe7df90f7216e01fc0f9817f253e00dc84941f387f23efc807804103e6442c01480630d221c6487b90b70e060fe47df900f008207cc885802900c61a4c38f846f24e91c0e91490dc87f307cc8858fbf225a0e5c89841f39fca01fc87b90b7201e3efc0f99127030e13141ed912f092a0fe489083990bde4b4493384f687f30f5403f41f3a57a01fa046c025072a49d203fd0351f7e4ab47df80db201e4b648938fbf004a010487b90b7030e4a9403186910e3249c408a84c5084249cc0f9807f223244b426e838320c901fe012804100c61a448ef8693069a47b41bb807f0cf6022c047808d04d21c0c1fc52a59f7e44b41c8911909ba0e0c95252d98aae44b295cc03725714b5e252927ca5ab001c0a352c380aa09d40bb529d806e12dc126814687eb1d1c1fa50f79f7e403c02090f702f64a7496a9119254e) (ReplayFast.packedGroup 6 0xe440314565870604fa24fcea31c9604b48d187730d8e1c640e2849f1b12113416784bd0aca0e4474d927b09ca1384736819f1d66197c0229273168216c427945659c9607146c480f7166e036c9ab80cf1c510d8601d8e4b1d4e371409686c70e3200e47078d89001600341b085651d361364736924101b6096c9138e288acb12ac7258ea7025a1b1c24f81131c1e0d8474d8557069a3a9c22b844d088a114c3b78eab091e1424264856486c3495c09fc0db1c5104c66c48039027e383a046c0791b8a3a9c44282c705b2075c24e83a5011a071472580371b12383c098813f81c23a7a098c0371b120d6c010844508a604fc09883610e3a1c643428143096e0f92342c0371c1e362407b817b01b638a4748922701a2064c12d84091cda490474d4131872e0e2c0988ea2827f362401b82c705aa04e409f8685072e0e2c7518e9b09ae4aac35082528d0b04e401b8e0f1b120d2c01080f506c21c744b48b6714b201740369378811b01e46e28ea7074a221416382d903ae023401b86851d211a861ca922d1d3d1a163428e0f048e283c5d1468586b64b22046c0791b8a3a9c4428021058e0b640eb8e4b011a3622098c6cf1d3502361d2849d06ca1c94342812d00c22f1203cc0791b4201e416382d903ae22140468eeb001a002c0108dd90262397c01b86a11e520e5c0c784971c02450c96846a19dd604c472f884b0d420e2c3678f04909712b4167817b03063a0c76584d902ea3b3c8f746a19dd604c472f84ad1c3a1a8434986910e3e1c6420e8f4110963c1459c8e83032a4db47654b3989a21d8c700484b895a135c8cd86110a0e066476546a181c2036c0318f1b1c7a011c92b8f04826306247f286cd051604c479486cf1e0a011c1c58062826306247f286cd05160e5c9688e00811b008401d803926e2397c6d08e1d0312038478d80db1c7a023479487510d8e1c6407b922701a23b2c12d840904ea3c149208e82811b036c71e80f524ae3c149138ecb04b646d4741810f24820cb436a86ed043501e642588851ae2070c010808d093a0e946ba806500f21a843908364811b2214046884b1ae2070c0108b391b22044c01c8d79026249ec6ca834d271635d40329210a71701346ba5389831648ae2ab8d9c8263127c09181c3025a04c40bd9383031608e46c684df1b3a48ac6d45211a71235e28cdc44508a60f7a425c08d1096466c93d8dcea337212c046888500424e1c2ab8dd4909702344428021058e0b640eb919b109648446fe9387808e124c0c7839109864b1a908c047069a070c010806524224e1c773803b0072396c70d8113031204b49c4c6c70d9619dc350809b00ed4e1e1c59182a423124c0c7839109864844968484b804249ec0e18f01031e4e1c36986eb042a07749c480391c3237e489b8e7901b6137c8cb884b1c694e2676f83a5072e2f129c3c49308ae03dc226844508a603e438f91a3025a475c8d48edf074a0e5c1b051f5a3ea4b429bcc09b0ced283e07a80a3141d4dce0518e12a593111422983e4a337155c0465183874a460a767c2d508a64934767477d8efa1c8c1b045658aca19e2767d36d0ae13af68d186ea9673364401d8d80811b0b641678207011927f613a9226909709d4760408d910a0b1c16c81d7011a4dc442589fd1b022ce475e86d11c8d3af604689fd1672360416382d903ae2214425937100423af476791972336065c727519b804236040d28e5b04ea389c021919b00c60e5c06d8e530072382a8cdc6950dda22646f44ecf897a139426c8e551cb6011c2498391258d3af659981eb1bd12ce66c0817b2706063c0ba84d91cb527f604689fd02f64e0c0c4818b02ea13646ce49fd93fa02349b8812d0d961bb410d832d01ea043a4fec2c705b2075c442808d10964dc40108dbf1ae2127c0c491dd0d8e1c644fe8b391b8601143a94b399b7e127c010818923ba468c3b98b391baa065c6e44b39897e13d41cb8391073237346e78dd300724b3c6dc80db1b7927f616382d903ae4e24599489983d60852425d3711cc6369444c81131bba008407a8189025a212c59989fd15161b3475e8e1f00723bbc1d28b389d7b377470180650102026c3404899893e37740bd812d0d9a1c8c44c80391b4a387c71fc0f701ea036c7678e3f019e0a5408748999bba008477783a506c9023644282c705b2075c07b80f501f246a401b808d1dde37746d28e1f074a070c50788990272028c5d148999672060c0c78e851e5a1e0e26c8174811b03e407b91a9110a00dc16382d903ae14243c188991b9a35c46dc849d011a370c0ba84bd09b237540c7919a811b060c0464899838622641d28b9527022e5422682cf02ea138c32f8bd30a7a2f2244cc1c31b22225473a817509ca136476f8ee7008e0e44249818f259122560f3818316651e0e07c80f7235200840bd8783038622546c888991cea1b460f384cb008a0854368815a913303e407b91a903263af244ac3a5093a148c3be872306c91e0e0bd8509006e03e407b91a91b9a35c46dc849d011a370c0ca8dd5097e466a046c1e7099601140ad86d30daa1c7c3c1808d0a82374c6da83af1b9e036c1bf8dbc910b0b1c16c81d701ee0b3c07c8899112a046c09191a926ea4de400f8355110a4e1c0e193731bba37346e78dc30406079c6b8838b119d4e1e1aa82d901ea0b3c6ec8f3d1dd6))) (q (q (ReplayFast.packedGroup 6 0x3d46c2805b09a20794087832d07ce0ebc3b68da48f371a7c015867b013601dc0e185531b411db62ab8219030a36721f3c1e509a20f9c044825b0d4a0044395929887db00843b68d8500aa35f41f68421089a114c1b484171ae2362416c82c70f3607ac6d2855303ae36840e18aad010a2f523cdc0210eda361402a8d7d084211342298369082e1e6c0b6884b07da35c46c482d9058e075c6d081c3176a02fc5564895837e4cb46c0484b85b20b3c2a982068f37008402a8d7d07da1084226845306d2105c3cd8da5075e30da3cdc02100aa35f41f68421089a114c1b484170aae36741c68c268edb10846c48021000e1114229814b0eda05ec9c181851b3a363425692b9028e091c1f0476d804236242688d7100ca00fc914879b0dae1c641d7872d0ee236944258377247a0fa46d685571b3a1db46d487611b61212e1c6922a8b0f03dc07a80250e4e4b046dc45659baa06fc72d407980f2373224fc5cb050d04c622b844d088a114c6e781bf23ad027e330864480f306fc729404181b638e201cc5870ae1008604f802100f204c46ea8f2d1b3a225402091931cfe060c02287530da6468c1c0849f007200dc77385651cb5010644a809f026236740108dd500f23cb416c80f7058e0b3c07c82071bfa07ac52c80412352074472d81bf10962cca020c021013e04c46ce889505b201e4167820714b237546fe8f2d1c363b9c02091931cfd01061a580650082008c08a92af0ea60e543698f170cf60dfc0458e3894b305ec0c192a11cfd225604f813100f20b641678f01040e2252507c0f701ea00dc9604895813e04c46ce80791e5a37540108895023a283c773838b14b1283e0108dd505b203dc16380f906a646a400f81d10072283c1e98f17071e296613c8dfc941f386c72d81bf0312044c023834d00460b1c07a82d51e62095c251823925362e8c505809b0d8e01bc33b489580f2027c0988f2d0992367402380211baa008c16c80f7058e03e473f818303ce056c36b828b00c60e2c77391a903a2396c0cf81bf112927f66e18e851cf209e46f54969804600a46e64899832e3632441c29304a501e62a980788e4f009c0118dbe8acb06247f24361806e4d0a09cc0470e4e09fa04fc0790aa6027a06ccd950712364204fc139004201e416c82c706c207442b28399072e0e4404f8dd31b9a373c88c80d8813f063c16382d502f2027c7318f1d1dde06fc88c8e1f07a63d1c12b8e3f0d9708e459a409f831e220c04f8e590d9637ea441ce530d9637d204fc18f058e0b543ce803907a6095c04f8e0b1bca1b2e0df92c51d7a226204fc2d9059e081c0c784e901ea027c0df8de903d61b2c03a80a317e91b2e42589fe813f008c0c786cb0d3e468c0468de900ca01040f5807710fe220c5c6809f0cf51b2e37580db113208546f392cf270105e60c78457089a111422991d71dbe3c2477e81bf09324b143ce8039097e1b2c8d18e1907a61bb43b98f0d042a036c27985e903ba079c71a8f1102f239e21b0c13900f20d8407c80f7235201e41cb855f1ded221693583751be9212e8c9819e81b336e406d80d91b791a1601493768273159409c80790abe154c010818f08ae113422284530d0a1c9442591d725a63c22425c18f0d4239a2392cdbf1b9e1a8602392a68d0b01e42a98021031e03dc07c91a90d0a37346ee8dcf005249ac02392688d0b03e407b91a9031e1a847778f0909861a12350c0f901ee46a40c784bf0d0a3b7c13c8df48d0b008c93f877705164b4403180471bf104e60108565031e13a403c85530042145416c80f5059e0e0424f84e504064e045108b49184630940cf8139026a2fcc5c982ed2259159603c83618abe36c213cc065075e496a0aec04d24b902360c592c4807b142c8fb40219d2200840468ea300f203dc01e80d1019e096c13a82791cda3acc350856506c21a142f6815c8d43114c210844d082a0d5475985ed01ee03e4350801f0236392c24c818102bb05740228d888d430e4c3ce8e96807b00f40104565873236221b0c1871b1100f601e8e28827f13042f684f6807b037c6c44021811a3a8c35080211b1206340c38e4b1d2239b401b8e0f13fa04fa010c08d1d461a8401e8e9f00f20b641638445004236241cb83911d2e3a6c01d803903a2383c1e9856508fe14c42af864481b303dc20480d08043023475186a10d0a008474f8d8901b20d840314685892e126474b803b1c950d8634991a30e3e008493a8e9700761a1472540d981ee011c02280431d3639b4714840901b209d4748403d8d4200840468ea300f2124425884b31d2e212c6c4803d072e49d439286991d22018c022804306c1212e725818d1b111a8607b80f90d42007c23d80f901ee1a8400f83551d36023475180790f3a3a5c1c48d89008e125c6e2802f088a114c93a87250d32018c0bd818d0ede3a4472592cb07c91dbe0bd818d1d224adc72546a180f21e7474b808d1d461a841cb8d888d433a8c08d8e4b023a39b40c0819f10c51a1609783d507a6383c11c8eae893f03dc07c925486c338a49958e6c8263157403c408d80f2156c75c4079910a01e40468e970076392c6c4813106c205ec0c6817f1d463a4473684ab0c3613642834361858e0b640eb888500f23a9c6e2808d1d2e04c401d80391c1e00841b08ea31c9604b4366828b1b12127c2b28e9b008e) (ReplayFast.packedGroup 6 0xfc0208727017601e40bc80630d22477c34991a300263a8c72d8dd51bfa38e47f2870304f21d5477384a31e5a3cd40558f3082f30084003872503e63c046e783970732154c0bc40d98e4e47e403c8021000e010405d80f701b207640f981311bf21b2c59941f387220e2c3ce8ee683b3010403c872701ee115c2268021007e111422980630d22477c5a481d902ba475a0ecc72701b247e4010803f07da1a5c0df86cb1bf905766f483751cc503663928e9b1bde3a8c75584bf075e47b203cc02100b203640cf82cf05b2080401f8007008202ec2a9879d00f239fc7238e6d1b86057473a4079804200fc03c8eab1e5a398c6ee8eef02bb0e5c34b40798e4e47e4010803f02ba1b5c145806303b207d459981f300f20e5c2b241f39d460e5c74b415d89961d4c0ad81f51bdd0366010805900ae00fc0038041017603640d18553234a05747558e971cda37bc7518dc5072e4aba0aec04102ba07cc7018dfd1bd648bc6fa41f382ae1a4414587190eee07cc3b592b51e5907ce73f8e8524d639d20aed1a502ba0e5c7188a0f01b6385a0eccdfd072e37d20aece39141e036c70d415780c64b442c340d981b23a8c6e280211bde0164736803f0082055c95780f71d55055e1cb91a51d2d03660108007017612cc0a281bb0082036207bc5530175010605d817b0aba00b40ae84b30042001c07b8147048a1b5402a8157031e010470d41578aba00b436a802100aa055a0aec15d1d460634725415d831e062472d41578aba38a4751818d1c9612cc01080070ede036c70740f79d8e063c74840c5875e057205dce01018a3a0c05d80f71dd6008400382d9058e0b3c16a81571c7a015c6d08f0507220e3c7948f1b07aa0f4c70e8f4103e6397c0ec825704723a9c10081e526e22e320f9c3d505b20b1c0f981d7250507ce16c82c705aa06640eb82532439055e6d080f71dd6036c06f8e1d07aa3c6a062c0bb01ee3bac010805900aa3c146d08e3d071e11c478d40bb81ee3bac010803f000e0b6416381f31b42055c02c80551c023c1471e834d1d4e075c6ec802325a20194349869123be0dcc0b380c510462b8c05d867a86e72cdc9419370818b0d3401f816702c6031433d847324c2232a062c0c5018e3014042837282af38047418da103e600840ab8e3d00ae3c142688ea71bb247d43b141579d0636840f98021007e3a9c6ec81e500464b4403281570d2107ce6d0885103e63ca2428c18f1d4d07ce010800702f60b641638ea703ae06249478e5e81ef008475381f300aa368471e80f7031e062479488511cbd03de01081f31b4200a470080591e0a03dc01f80630d22477c1ba8f3d10fe130c9bd487f804207cc02c8f051c0203dc6d08029007e018c34891df06ea3cf414587770aae49fc79441f39d4e03dc010803f1d063684014818303e63c14268937e83e73a9c7418da1030600a407b8021007e015c7008e3d03ca018c348815700ca376207cc1f30ec503de6d08397071600a41ca8f291e0a3c6c07c8e5f094a008400a800701ee3a0c72f817f00ae38f4700803f1d4e07946ec80652536055c36340f9895a3b2c0cc92aa81ef03dc07c811d00b2007a364c4a5006a1b248ee447187aa11c2428cecb257211c606d8e1c82af0454351871902b6055c0438471018a19da426c03726e9212e249818709e91e6e17a863e8edb473c395d14906651c9675183911d351c8630a84368ddf016495046d58daa39b40c78e7e8dab060c0c38ea28d4f4664352d14523a1036616382d903ae0b3c01080590402015c01f80f50aa6157c06c93810046085454689ff109a21445a586eb00de19ec05c8e4287db1c946ea43e780464e1a06cc021007e370c0448ddc805b00b46ba408983ce498c3a9402d9ae236240108007005a365402c8d8503ca03641f38d9d030a44dc36a86ed01123684352821487cf3624010802d1b2a016402b82cf05b208046c281e501b236346be8d71000e0b1c1f686a5094e0f9c0e892ab2572366406e8d7887cf4a3c1f343ed81b23624010802d1b2a01646c281e5059e0b641008d71000e0b1c0eb8da1251e070c1f3d3831665036606c85611b6103660bd8021005a36546c480591b0a079401f80f51b3a131410c808d865a043a044c1c3042900b635383e71b1202240f58da507da36641b4834d1ae20194010800705b20b1c16a802d03261bbc25c879d07a6075c1ea8253029100b601080551afa35c46c4803f1b0206fc016808d1af236340bd81971b3a0f5406c91791b2102360168113011619dc363808d11323672365ca8b010a2cea353cd89011207ac6d283ed1b320da46b886cb0d4d022616c82cf0112081c01083e702c60fb46cc87210d9735c46c48021000e0b6416382d50f3a0f541e981d71b4235e46d481c32506360412b93890d951c866c48d7101120b6416782070ddf0da4353cd910aa6155c6d08d9d01b2460a352c1bb1129022601083e700aa35f46b88065007e03d4087832d0e420224352872b0d4e369426491f315811a9e010803f1ae2019404486a70dde212c6c4472187da366407a810f065a00841b4834d1ae201946c4803f05b20b1c1d78da50e4235e42a9884b03ae368437581c310fe1e6a390c3d507ae36446d4802f09421db439086ed1097154c10b81c31b411db66c8927501b248aa1f3c3691ae201946c48021007e)) (q (ReplayFast.packedGroup 6 0x7a79ac59d08ba3cd27a3c79f0c7d390e18f91470f5a390a7a0c329263d3cf612784b704a53ce602b80d49e6b02c47944de984a212cc6f440e38d7e1aac0714f318f6e194a796c7b70d861a820aac7ad0edd054e0aa815326193ca621a914c9e3b14cc7134f1b862a0c7466a4f1786721eda70dc3250cd60d1a0e3ce1b038d3ace35c8eb29e23151c32c4f0d887a0f7a784c45108860f7a782d15b06653bde77b9079213e3e2a77bcef7030e06348354f0185fe075412681029dfb3e4c852817f20f93bde7ba81811ef514be17f85a10a5e190a725c5a9016e392a777c6710a5a158a775c18f0306429a773c533266537666ec86be9dbf0bd407f45f18f661a242f84ecf89fa1892723c31f1c8e4cca765cfbd03163de2763cf811f2606147de4e3585ea38d2760c2270505104602d865d0cb2104400842098b52082275ecf932056036c8284eb9a28e4742759c7ab0c753abe05f8f729d5713fc2474e839d063e02753c31f169603247234ea3863a4bd2121c24305bd3a7e37e86ae9d3705347be4e97a5fe4cdc32c4e91817e09a26d2c45d1b493a1699b918902e2015420d4e839ef206047de4d79844e166c8a886331af139fe18683329cab39546694e7985a6095a73ac2e922c139b62eb865e9cd3165c731c66d1129397e296866d08dd35e61139151064e18d46bc4e5b8266075272cd1550c8d39565c4814d1889394e6cc87b89c971dbc723d145020d390e3b790f7020d38fe0d892fc9c7b152c1034e39a33e4cca71ad14b0c7e14549484e318c6a06d416f459b85fe04f42cd825084bb03c48a386e304ba1c12714c4e90345389e33392209c3f069c0e94e1d85ea03fc8b692789c371b8435a4e198aea493a70bc4491b09383e3b586bc815b01540ba40a7814e02b400f4e0b86221cac3504e038ae63806180920e9bfb0c3c1888ac49bf7030c0734df98186416a6fac2d3058a0b646ea4def999203045754deb845615c26f4c25104a600dc0a24de7914a22a42474de58b8646da6eec229003d1b9e8e7831b0dcd09760fb825d0215376635580e89b4317546d04dd5a2ce48fc16f4dd386220c345754dc5861e37126e7d15b066d37361548dc98266067a6e2c30d1819370e11582de9b7f03240854dbd88f211dc2f04db985be459c0da848e9b6b04f40ea4db18e5647423a6d149065d15be2b7848e8d5b1ab43a64dad827607526d4c7890b09369605881029b43173c2474d9d861a45726ccc68f0665365693c80990ae60f8a6c8c311021136360b4819c9b0b06d42894d818192041a22bc2ff0266115c12b4d7d836e11ca6bcc48f1aea05bc1424d758b7e17242474d7182660692633c1b103a530de2a28549091d301631691ba90a31174428469586461a52425c4c510952f16174936697270bc48964139871e04e20dec2eb03791e1e0c2928a894716743c3415b892a056a0abc4a302ad1c2625592a88e0f0bb496f404b809648a2378c3510de11b761a88708877f0d44383422586a21b72079c351077d019e0798066835f04641124117822e06ba5b3c2f126d52d2e18c92a488df0c0c2374b4185ea040259dc0531f7d2ce622f931495c712dc9b64a59872a4912507c033083927f620591a092d3061489b48cb86aa319a3aac0510ea9226601d9282912b117c9a3479780b21e5a442c03b2439220e199915b26d521fe176843108d245f496f4857a34a0742428c4b3028e208e05781028f0f089c05888828edf0c7c327476b85ea1ac48a580ff25d649e2393c16124291c960b2854922dd108e21180c9269644ea381c66b23851bb617f80f522a2110c08146d58a0a09b2365c0bf22751a8e8e081068d4303040834697884a11b234ad163068d161e2348565a372193a239c32721b911c68e2846a88df165c321445785a60b0c09981d288a70bfc96c825087db0bfc14f813325b24bba1bac32b0a9619621b9c5c124a109b6099829f034909ae13682b704d504168ce810486c7011493842d58e3e4b5a0f9c4d50c0a141a0ecc1d903e6063c0c38ff483e740040c18ff883b33d847b181851ecd05e621984310856346a0aec4070bbd056e26085e909ed055e11c812e826347c40ad40f78b2a191203cc49707261e1a016c0790059036601a84a523b902ee00a91fe80f302ec2ae8078818f065c95540ab892e021e26284f480f301e404380ab1e023a6c05d8021007e001c2a98dcf1bf2010478480d9255e031c4fe40d9872e469476f40c783d602ec259804125a21a543768215037605140c98ec0815702ec010803f000e010405583910986031c011806323da1a4414591df0eee03dc06c8e030f3a221206cc53301b103de01083af01b3036400380bb0f3a154c77740d98986010493f40c78722010405d8db5018e1a4c38f879d12d20d8c6e640c782ae3722055c0bb1d4637f46ea8021000e07cc13c8f2d0aa23ce2043c079004200fc02080bb05b20b3c8fc872702f2018c34986912346477c06c834d01560774100816d00aa058c0438ea31cb637546fe8e3902261c0c0df80650cf611bc54580c706ed021e1a68021007e010439380630d221a8c8ef84c306ee03dc6f48dbf1c4e019404380c70192215c33b40f780821a8206ccf011d3604c43a88e548157008406c803f00821c9c05d807902f2018c34891df015603dc350815c815700840cf816b00aa) (q (ReplayFast.packedGroup 6 0x3ae675c8758a13b10c42128bdea01310c45584fff84a20f6c1274ff7a13a3fdc80481e71ffd427685890d721394fde1799160a7eb0f1408753f385e204029f8cae116962bfa1b8c11d06e14fbe8b6874ea7db0c4435053eb8ed60b4c0eb53e98622478a9f3c4e5091d4f9618f8c04a7c710c42178d28a1db3e541c48f96a197432c1c590ce9f6743a41c590ec9f5743f47d2cfa51f563eca9f0cf8b1f0a0e247c353a9a7521eda2b2c56508d54be697c8758a7bf0b2c1608250a7bb0c4c8e353db88da4f668e28336a7a3046c9e853d788be19229eac1871cdd44361898c049b4b443474a43c58602369204bc3c5012d4f4e03080e891070bc444153af8a5a464a886cd8f031e3b22881c76b0eb53bae77593ae8433079c10c50fda1fa440c1c5910ca7a3047c0e94fab87123eaa87ec391072e43f29e7c74f15914f362598530a7971d042dc53c9816e106a9e3c51500594f1618f934ca78712a425682508433132c10c520585ca2aca137d20504dd4f068a48ff4a77f45ec8b053bd8606163c3244eeb9dd64ef40c28f7ca77b3bac7cd53bb863648c29dbc11b276d08a65528b6713d5025e1148096879f46941e753ab848a4eaa1e7c3df049a0f721e4c3cf079136e617f8db8a7731d3c67f53b7823a066a9dac6b116cd4b6e17f92daa7670ba41994a1785ce0b941748a16a4634d2c08350a78c62089c91844fba14e13ec0c0818d1ef9429e84090a702fe3e6a9d8c431085e2dba9d7d09b1f06061c85f53ad85ca0ba445853aba34a091c1f14ddd860203d48b38ddd05bd4ea6387846aa16307ac0f290b0a1af07d486b4c2d885e30b29d3d14b0e9d4e9618886bb88d61aec08453a386224d329d0c70f08d917d621885f49c7310942188cfc8bc3122c24185e08b331eb40d883271c7116262c48598a2b72d9c8ad8ff4a4a3116c928539f86260c44595539d86361a829cdc055082d4e662b99270a72f45a48af538f88b647343225363843e028c8ee938f02fe4d8a8eec21f05da028c8e891dd04754e3e18f80bf271d4b5e17a914b25ae18fa9cac42b272703047f286a0a7231abc383538fa23247429c6d1690c7d4e2e10f8f2c9bdf03d49c54b1f963e37ba9c5c45f1cb14e2618b8e90a70712dc2d3538188ba0f7a9bfc4610cb915be8aa856f08b14dee090801b002603441464269862e09a29bcc45b23014dde07780f113e94dd622d83dca6e3453c3d0522f817e48ba9b6c1872149208e22e83051045025602a8094a6d70c9c8ff5127a24e4c843215363863202fc071c0e3020d4d5e2e580d0a5370c8494d529f85fa0c8494f534785fa03da99cc1f5214949962b984212671056608a926502b14d0e174863ea6771eb48cc53398b521872996c5730c394cae2de85c726154c7e0ef8264a3d313848f453158b5217ca986d1d10b623a4635f87011d214bbe18b831f19a93cb60d482eb0cfd3a4610f8e90890f12042434e4b863e3cb497a4727864e058418f87271c960a12975cc91191a1a9c62a42338dbe19fc11981c89b9f373c38352df828e075296cc13703a93aae2818eaaa467170c91952d78a2a0752898c31522614b4e04c83e4a5a313a40cf52cf885637ea965d1750e0d4b2638383150d6f087c35b51ed85da028c8f68706a4c30c943349260a3f30c8c17c91f8a58b0c4c78252c18b62055295cc09904754ad618f8db0a55f058419391eaa557154c0ea4e538626394a954c21f26c54a9e3d68e38a54b0b8c945524581fe49e404c92449e0b3c1438352a1823604740ce529f8cde4a6e14b834681ef116c07b52998ce64982903c0c3240d48ce21a9232a41f483c388528b86260cca133c5b104cd2cee1a68b3aa50f0c341898cd48f67030407342678632087c078876f24121ecc0d3870104ce0802941c56d0bb949c622d8644a4c30a841a345938b261902736c3291cd949761908295068d15de2bb857f08e9496e26b848ea4ab0b0c14352518b2a19028e4c6f70d352cee02991c9167548b61938161052a48b436187b70ede4ccc2d48533267548b614a831f020e02dc9168472a48f19a432d52458ae63ca23d1c3210cd217143d1523fa39e2f5a917c3170dfa09940a58200a45b0b4c3934fbf9f7e1aca8f9d1f30e0d481e18c85b5240e2d2a915c311065d48a62b9861ea43b12b40a35215845a48462c483c2a41f451c8bc51ff8f5a390c1698e38a3f306c48b587b11c7147d625681d4a3e71ae43d5915ea2d70bd48a5916a9b030c5c6c051f18f3e18f28b5d16b0c7d47be01d9286a3db1acc37b823a84d303241349301020d477637b86bea3af049484451c1834e1c128ddc323068d46e63d483390e0d16662cc848e9d670bd47598b40a36f062c0c48f9aa3530d641a983dca34347449248b6682ab0554388519f85ca07228cdc31f020d464e18185a308b619228bcc31f0211458e8a491d0963f030c05f8b1ea2bb14cc102514da672196423084e30bc1450e02a8204a26f138c0d14e539ca61942896c16d04093f568609071038a3f5288cd30104c943760c68f82a13f1a9c498502b82ca0812773c635248d09863d68ee70c5a0c5c07891470f5a098438281a7040d098618c876f04c2041a78bcf172665370e3198dc2813f0c0c2cb809ea003165c33088949ff316cc94f4ff585ca0cd2700c5a31c013f9635f8fbf8d56039a4c6c98d1322) (ReplayFast.packedGroup 6 0x18cc31884e1286500ee025923500751a162ac8f14807700ec02581931d85132e31a863306aa4f9a0cac5591b6500ee02581930076363a001c5170006493a01dc04b032a00ec0c98ec887cf156479d403b8096132c01d81931d2a1e746e583e71d99132e1c884c3008e012c0c9817b0d0a3afa043c6330c62138c2ed404b82f6233c02580871b0e469473b839702ba39ec93f87730e3e021c0258d87234a37fc73b415d872e132c73e86931d121b5c745815d02b51b5e31986310c1213e2265c355072e18d422a82dd0896110c08d84cb1d1647a425b8e8914b217bc91d44cb872e125c09f815d8ee61c7c6ff40878096021c6c5815d0ee21c644b48d7681f318cc31780f882bb021c0ae8199a34a364a0aec087009613140bd849702ba36ac279817b0332366c31986310bce17a46d784cb0712365c27cc4e1080e176a265c17b24fd06662f791d882bb021c02584c5119e05ec319862f048e4e0c3499434810f012c46780870da61c7c0cc8f390096021c38c877102ba0e440bd8199098a508427a4199809605741c880870e321dc426288cf02f637dc0cc87571d61066602580870dae0a2c38c877102ba0e44396877d07d201143a4884b09f251042f3942706d2012c46781990c620a4426585df0bd2139c2a9807e89f3012c0bd84f89bef18cc317824727061a4c1ed860f24ce3c9a0aec0870e321dc4369871f0096233c0bd815d1bed499e0708e249bef469479c942124ce37dc77985ef1dc9499e26284f29e7318cc31782472706183c77d8dff892e37da0aed1a5119e1a4c04387190ee21b4c38f804b098a50840ae8df7872e492a0aed42102f618bc3188ee11de613cc2f385e91df63bd40ae82950ce9021e022804b02f6021c1cb8391234a3a64770875307063bc2349c6330c5e091c30a9382810f012c467817b0c6618bc8d28087048e4e0c3078efb00521d8a043c17b119e012c8d28c09010e1ddc145869302f6233c02591a5181225a46fb4087a84205ec0434c09898a011474c80290ec63ac43ab802924d11d8e24b86330c5e091c9c185e724ea45cca0e4757892a13d2348c4f524ce47f2265c2471bc103e612393828097233c0cc8ea51b3e3a0402580f9284e12f426586d70ec637fa265c045099503e6348804b119e06646cf8e81008a3a940bd863505b60b443188ee9005208046ff854d097a03e234cc72f0d3247f2348c04b119e06646cf817b0d211a4e01491fc8d233a040228ea51e5e1d4c36b84cb85161d246eb4159868a178a025c04b119e06646cf8e811d4a05ec16d82d1234a3ba4a1183951e320e0c1018f2f03ce3a04265834b05a218c416b837f119638ec1468f3704c6303c6098c090b5614d479d8159093a157c79543838c6a0b6c168863109ba08042a6404b919e066474082db05920a7c0258e3b07061a44774803b28762212348d4431b3d0e0e14f81991b3e0114752817b0c6a18cc08d83831dd200a403186930d221c7c38c87531e5e1d5c78183551e711d5e3ab80df1e6e182478c4383910a50e47818757287e3cda025c8cf05320a7c0cc8e811b3e3a940bd94411dd200a40259445070647f41aa8d9f008a05ec31a863302361a4c348871f0e321d4c7978f3989ba123c248924a87070e5478c840907063ce423b8009029151160bd88cf0332367c14f944100960d5477480291d02011475286350c66046c09b848f09ba3cbc3a986d7051647f4a21c3951e76186478c404b9b3e3ba40148e811d4a3c0ca1184d11bfe012c36b828b23f95106a1e8884a87f180c79d543d80760b6c164943b8f3a075aa1cd42709ba3cbc0dd804501123a923d7c6330c62176c2ee83e904b61ebaa1bc5af1ea51ebe3d7877ca4b715846d94e298c6a18cc1aa925a919f233c75f94271c5213fc76448cf8346363ca1b8ec30716046c25684ff1d2a39cc31a82db0c660b44247943904063b440f388cea873155476e54378c6a18cc08d83551c523b24256925aa86b179c8ec8d9aa867101c2f2543187220e5c770542f892613caa16cefb071636caa15c5ed1db150a62f68ec4a84f18d4319811b06a612e424740ab9ce602ac75f54259e7e49ac7764e7b8986131473d54239e063ba41c58d9ea843125c24a8ef2a83f19cc14e91baa83b131427b437980a20fcc1bc541b8bf6486a098c4c502613cc618e91cf0a7a1b0c798541988d2471473f541786265002a0ac311238d491e1929246a82702fc7f291d0a22300a424e9274a20f441c8888fb0881f103c9715111a2020e548885107a8263edc1c59106a8270e1c1c78fa88e93008c3a451fd808a1d260c1806287fb1d241fe477d89a247f2291c3a5005e1df429153a9a7524c22a08c12520e14f7e17b93df068d503e05f83172461503627780610735502e232917b24f1502676f9249020d501e38392490d41481e10f9206a41f483c19b50fb833a135487d540585d20c4ca01d3ff08d5500617493a0a7ff36643b247958f2a39d29d0c33327421c5a9a3c66f268d4ff61958658a7f7135c12c53f988da471494553d98cda494297cd3d925c94b861718332a5ab021497350cb8cca4752864c31d0b0d05de8658397072243220a1c17302e211dc96a41418282050c003847702ed36fe18b8dbea4130c7497044a38602128a0abc03102ad0b6616c802d0a2a0b1c0eb50d786324822858d2f908d1))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc42ac8efa8053057c01481951b4d00a60af800300521a14785402982be00a4249803f00760e0c02c81311e92124c0ae8e8710961dcc38f911082bb45fc12d82771e9613042f4856709e21dc43c685b907d21e5a098c6350c6213742a681dd246a04c40c793d4826300fc0ae804502610e0e0af80ab1da109e676285ef1da9057e0af8e95070609e202cc03b253a01621c1c03f1b1648d47378187181109e60018e9c82bf057c25f8029092600fc13c8d93031e13d43b887190eae0b760f3836284f300a4249803f0a4609e46b9803f0926148c28a818f24d61dcc38f803f00760b6c16481d715c637845078dbb048a442a13cc03f09d2369493587710efe1dcc38f815f097e00a4284803b05b60b4488882dd0a8209e429f42dd83ba079c3778d8684f314cc29e923504062d220afc0290926000c01f8ee10a463742014c00300523c1c2af8f14805300fc31a863302360d543a480291dd23cac2598dd70996123c752802f1d0212f426e8f2f03ce367c0adc183008a4a8c8fe402986aa18d4319811b0052137424784b30ab23d12055d235070500a60149235006639bc0c38d8a806706140c78d868053056c055802900663cfa014c03f24d61dcc38f803302be00a46d1415f892e00fc93a415b807e00ec16d82d102363bb47788e990966132c73b80c58406057a055c355007e18d422a82dd0896110c08d80c5284a49ac2598ddf099647a40178e8701563d2c3b1815b1e9103160628ea90abe3aea062c7710e321dcc38f8355007e00ec31a845505ba112c221811b018a3cfc2598ddf099647a40178e871e96488c720837f1e3e1c6c20e8278818b48d416d82c905a2080c062855f03ad031601f803b02be3a3a02cc6931e1100ce31a862f2799000e00184210076138400184210ee9000e318862f007600fc1a680030066128426184b70b0601640628da48b0712544308b7116e62db423287590eb61eb48a593090c9e19345b082ad0c7e142427a86730ee638645b744b780b23b72250c0c500b23b22019c059018a3b240198497092612da019c05909421dcc38f8ed500b23afc01d929d007e49d46ff80331af5128639684c300b200fc76a84f500764a742618059000600fc76c8ebf1c2a17f401992750e3a477c07c89fd010e38bc1f4805106ed03e673981871b1d016602c800301f23d4c1afc61902b103e607c805884eb18cc31884e304ee177207cc60902b21a4c221845107ca1824062803f007629641228477054e09dc07c8d9f1d021ebc0c18ea481f336cc74781870f5d0166001844308a23c8c1ee85ff01f1000e59d84cd018a00fc01d844308a209d434980031dd20164a1084f10ee2477c3aa8e331b260f9452c8477258639dc0c38efb0c322dba001c4a1018a233c01d8693099a0d342218451000629641f24003892e00fc01d847709664b0c0018dab1e863a2492591731095000e24b85670bd213c43b9871f0f1637fc93a835f0b06000c6d144a1818a233c01d8693099a0d3422184511e66367c2508567184a1c741f28a5908ee12cc9618f2b1d02045433c850907ce3cba612c4a1007e492a467c5a906d2112c228841f119e49dc79d48cf889600fc2d4845106d2107c2668497119e13c43b987710e3e477c3aa8dff1afd233e93b88ce84eb16a40628369007e00ec22584511e3210546cd82751c6e0fcc6128b6a84eb3b940628f191676366c01f803b184a112c1b485a908a21054266863124fe2dcc5b587710b6a1c649208b5904ea39f2612c18f1d412cee59d80c51d912cee75f80c51b4a133401f927f0ee61c7c6ff8d8e919f233c44c4a59806e4ada467c6931db91cb63968f2091333cec2f48f4e8eeb114422183dc8e5b00ec270d29d1e1109e67a4929d1c4103162ab82d105b6081c01f80c51b8e377c6db81eb075e3092062c03b095a155c16882db040e496c01f863508aa18cc164844b0886114408d855d03ae4a3c0068007091e1e0c25e80c51d5a381477891831e7d031613c8e6f1be201940fa80c484f309e46f6818302bf079c5a4403f82be469401f8561285900fe01f815f080f158478a415f82be00fc27c9422833350c46cb83891b25057e0af8391071206620afc03f1b2e0e5c27c8ee08097045459d403f82be00fc3a4804b1dd21d2408d84b909963a0401d88991d4a060ca1c404b807e0e6427084070096063c0c3872d0eaf48d473b472d823612e42658e6e880f101c27cc03b287a2262203c5e70c6618c4772805909f23bd202cc5e70bd23afc07c8ef28097469401d8ee50e5a3bcc0258e7722fe01643cb825b24f60fa42038ef11dea12fc27985670ee9012e262804509e61dc438c927304b60dfc0258e3304c63bd2396c6931d7d138601f8493234a12de776855f1df5057e0cc803f89c20e5c08d803f09960e4c6c386330c6a0d5424784dd0896110c22a82dd23d236bc6cd803b05a20b5c1bf8d7f051a098c6d38d8705b60b441018d8b030a1cb201fc4e107260e5c25b84b3092e0d2c16882d7252600fc02b80591afe361c6cd8da31b5635dc26283831b4e14240fa815f1b5e1b5c141804a82bf04542b3826308ea1b640af44e18e9213846cf4749823612b471444e1872a00ec16d82d11e323b2436b8f3706fe38ec270917f1d02098c1c18f2f1d4a080c0c1872d83ce2d12270c6d705a20b5c91a828c8097) (ReplayFast.packedGroup 6 0x1e66020887505360bdc192834707ff19942c243578646212c1a3404186a60d640ae89c70c5e4d1c22d87432326168c33289c107ba145402089cd106a0d5c1ac84590d4e392c49889af044e0a3c19083ff08060a1a390c6710e85095604c898908ba0952202d14f2709095604c840509d20d4c1ac8a0f07ca1c8430a860d04aa25d2390c0990c220d641a983e508f6122c3904611813227f2202c099131202641ac835308ba0f9450784050c222b8c21b461181320f14507843513820d641a9845d07ca15cc210847b091624242d387bd021a11844aa939f05c60ccc3cc85f6880b03d404c847b09160d4c1ac80db167611741f28975080a18444fe8721878a169a202c35506ae0d4ca118fb307921c84202905d0716417a604c2e31c152cee04c8a0e95c7184430a8f9a941f0d4c1ac938093131fcc0518989121127f622f8309020526ce22f8102933b0cac8b74995851e49ba4c4c89b0b09248e08687f28f5f0bdc3d748d382ba1fca468c30304a5233e8768391072e439a44dc35306b2168c44bc45b07c921be2b9931490d7087c2d9826890cf16c40a690a890c34e5c3b7484b8cde16123dec62f01ea117c8aa47af844e0a3c129478b8fca1ff499f87cc8f130ba4a0c478785d239fa3bfc227051e1dd619082828ec705744cb875f91661d545b34757938e147c4544755a2fa11b23a4c3130b0d1cc60c68db28e5b02dc2d4841a8e3b147c5c9471b9cfe0ccc189893e8d2705743ef405d80ba11743ef405d89e2017422d89608d2326643a788b68d0b25fc0ae87e28cf310bc21989c08bff434483a81c51fad17f616681d08bdf0c8c8f5438786a617bc1c3838d221117be1aa835322020e4c88b458582ba271a0afc35506a6057c4d740d983820362278c35306aa13c42c284f886f313341bc45858ac2441a27cd0fd071e0e641ca90fe89e316142b084f109f116161a98355220d160e230845889e30d541a984f10a830e1c1c68fa689eb165427a453f85ee386a291c47b001a0d2493082f7029113e61aa83531f4913d61a9835926e913c67d1849387263eb21b8c24d03a909561aa835306e1086e2a58841239e239a0bbc42108d1057602e821b04aa21d4030800d003a006400a898d0912120c23d848b06a6124c03a8de7134205742b0855d1f520e947e0415d802a008443a8489090611ec1aa848b06a60574270819909de062c0c289c121da13c47bc81771f0113c623d83530abe183c30c81d514b20f8a270cfbd1f5a3d9c2ac83af1f75124e1aa83531eb63d7c7ac83890ac23d7212ac21b04aa27048f98909092615cc93c87a906723b7c04c89910912120c23d801509162d9c6f382ff0266456472d82d3036215741278dc90522465a249c489090611ec00e8015001a122c00c898d09261ea419c8edf16ce02646f382ff026639e48ac44938912120c23d848b0f361d3c28a8e5b1bcd05460a88ede84ab086c244848308f6122c12a8edf0d721eac93c879b0ae61454249890907da379c25fc74f1321124e02e82f501f60d5400e800d06a608c405a84931ede40cc1c590308927199c33989cd258a255212ac21b04aa1674051890884ab0264244848308f6007400a800d091600644c680a312120a7c12a81331bce0e6e9f78b6686e343bc875838921e50d2617c92608437017410d842f08da1d6c358914b06e22d043cd81c306910dc61aa835302ba1584869838b1f250d2602e842f08da1d643ad91470d62452c24987070f3623f44c488970a2a4a4446891cf104d086e02e842f08da1d6c3af86b122961cc45a087070f36145427881c30436007400a800d06a6006444d88ff1cb64a441b8886f11a60184108839b1eca1e1c7bf421b86a60174217846d0eb60d243588b4122961e6c0e1851524f2126c76f809b0e0e1d7c398875905ea03bc31584bf09c2086c47e8995112e503472d886a843710bc23687650d1e1d7c39887590c560e7499f873b0ad20efc37487890b0a503410d44f186aa0d4c866856102b9086e10d91e5042913862f3843513160e7439d8569077e36a225fc35506a60fa41b584372202186487344b785ee507a250d147239e20d224bc2f7044e0a3c3b544938d62452c5a083a50f35107618d8834880f10c421289b280bb25d402e846a877710c44bd405d80ba0d4c3ad83498d62452c6ca8ede82a345b43cd405d82a20fa4210896b01de18ac4ba84690eb61ac48a58edf16822d9c93c879b013200ac1d1806f112614541d2851b0a2e1c2c1de83bb0ae61ef41a4801d002a00341a98019086e1c1c2f388f70b0a115c948878910ce0dc433c805d0ced0546210896b0f7a03bc3158349003a00540068353003225d4234875b0d62452c76f8b4116ce49e43cd809900560e8c03788930ae614541d2851b0a2e1c2c2b4808f044a1cf4002870711ee115c948886706e2017602e81511efd0f9e212896e870720948e8892284e7184c2d342718aba07520cac27304e105de08e848f01760034944415f87823c34976415d82ee4f82098c1c3011101664ce8831010a2362001c4f9000500fea14942b1e4500ee0228183011100a60c384c50d21000e00180290076367c3a48d96807700a4001803b080e3c0a01dc02902621d2475280591e5e00fc01d82db05a248d40628e8082631d247528183246a3a0202cc0290e920f9a014c15f0052)) (q (ReplayFast.packedGroup 6 0x115e3e2883b10fe205a1ddc05d021a12242c2817508ae451c3ac84670cf20eea22bc05d02ea12842f0854b0912043443991d108ae1f6a244c72100bb05d431889491282256c216882100ba1a4c1ee896080bb05d4410805d12b6250421684f1086e47542338eb9124105d61aa801d002a199c0ba8949128213c421a894f06d61224304837501a2208446480c1010a3fba244c94f06aa007400a80d11042030482941758cce120c00e8015064a4d040868523091213c442a8e1b05ee034444b883502ea201c77585570c0a196242ac01d001a0d4c1ac829d0c2a182405a885489130c94333810d268225bc24487e3084a0a74449c84b11ed1226244847b128225ac70d810d05f20bf43f188930a6242dc4bf4873934a20ec8e788e090b70bdc14e8e1a90ab0f9421e9246900f201c3e4885b10e60c5ca038854912323f44458b670fad115e0ae8457127116162c287c4891711ec00e800d09160d4c05a85a707c6108423387590eb6451c358914b112222a48e8831b239e24a435091d5133522a63ea8707117922463e2883b1082457c40b469388ca1d648a3869301ea250c99f8891281e473c490915111910f76331874280bb23cc23d848b06a60d64333866312b6169c4b0857d05de45843d4870f08ca108402e83dc912f19ac192854b06ea38f4102924d10eb0b1470d45e18cd60c94381865908c21782425c46722fa1c1a291c2a10a0a148c0d2483586520a5c2e2925525351fce18d94068f3310c4a074757853a0d1a2c2c15d108114fe10f91ec89430a3c29f44578862503c00c42558a5a2ce206ac3070a5a190a020c30725d1006600c87f304aa01044aa82e701fe1ac438985850665006600c83091366006406a889507ae13c44ba40fd824a084c83840d5803209541aa86710cda198c4aa89c1139a0c4c06a84570e221c548a387ad01fa1aac98492f50b5216c44d78931052220d443a8107016e106c21080eb00c225d222bc01901aa19c44aa8663139a0c4c184845f0912120c23d848b06660b946f3852d1e02192207ec7ad261216c44988227134220d472184a1064e237206ac0190ce2255433189cd062619b448482e32516268438884a1228e1eb441a88dd0ca2041c05f853312624d2419382ab23fd00664e388d3138e003400e8019002a263422e80d512aa03f42c282e908f60d4c1ac83330e26452c73a863f0ae614543ab83e501624b7a07ec9c701fa24240ae87f3016203544aa80fd138e003400e8019002a263448482e9106a4e14389914b1cea18fc2b9851508ae1d5a373c0eb0d561c5419944bf919e3ecc7cd449f86aa007400a83590cce475423085c3019e107a07ec9c711a6127c4e080d512aa095407e8515097e15cc22e91a9084210d44d788350d6f4fb40608fe48b0b0c4441a44bf938e03544aa82e904aa476c3d287ab0dee1a3c98789c701aa4ecc4aa40fd81fa0c1406a895503aa459446e830f106a117406a8955024603f4182849f138214144e382e904aa0d5400a8353020612fc120823b0ae6087c8d48931086a0a644ba89af242603044679056897f271c06a895505d21bd4966449f81aa25544e382550afa0ba431e92dd0f560adc6cc40fd915203f441a4357835208be04286e681fb271c06a895505d24e14389914b097d03564918041808203ec00e800d016a03f411780d50082242424f8931043e0d5a24fc90904aa120c23d8015001a0a5414b8875028e05d44e0849f0b0a40a4812817d203d161623d848b07fe169a20ec6710a5a4cd21abc22f01aa2374020890905da0954241801506ae08fc11d849f13820a8414b887502ea24c40a6902103123daa1abc6fb06720104383890881fb08bc06a88dd0082242417680fb01de095423d801d001a22a40a481a906ae0a8414a80b5138224c410f8315083a127c11f86f30df61c1419c8e11037e03f224fc35306b215cc2be8897138d107670691c904750d5e23d800d029222a446e890904aa007443a8125041a02d480e422f845e271c1ab83ff8ce214b422d933486af22a406a88dd035208bc4e382fd0082242417680ef0ce2386c1a38991139a0c2c1908b670c5a1adc498422f8c6e16120afd1692665035611789cd07fe08bc4e68323008203ec12a801d002a003441a80d5068e0bf44e38edf0d5e451c05a91d1126247544d780d10182406206ac0fb00820d5c1a0822f139a20d4318890904aa11ec00e8015001a035414a91d510ea051c4d780d10182382480b901302fa049480a88a90362065206ac0d5138203ec0208357121224c412a801d002a20d4067886b02be1084a0940d581f601041ab822f139a0c8c484825506aa007400a9341052e26bc06a8931018620d410f941320360fac134422f86460104484884b045e20d418f841d05420a5c43a936312611076020890904aa0d1c16182fd138e5024a0380b7017e26bc24f8930845f16144e0884b0c9618b4191804112120bb407d80ef04aa120c00e848b0c5e0bf420e887524ba24c411785dd06ae087c18c85b11c460b7c8e09390883b0bf4020890901f6095423d801d001a05ec0a38991083a22a40928075016a3f0a20ec52d18cd0d5e00e800d0169010617b804110ea0a6c3cc89cd083a0d5c4e08835245a427a20ec04110ea0bdc12a88dd083a212c92e8931106a02fca048743138d212e0ae8671138d) (ReplayFast.packedGroup 6 0x11b43b2868f06660ba417189df123202c444d401d89e2261400e815d021e13c400a8941063e283c05884f106aa034438892e111ed03468a387ad22761cb4984401d89e2209200ac15d003a20bc06880150032043c23180ed084a11746b7915481a300640ae801d1042211c2108313021e118c3de9401108100760ae800d01e200744cd801508420064087846301ea11748aa874d05a20b6c042820711a9007600c80f1002a10842348759228e4fb43f44015803a0054068815d021e118c07a845d22aa18a400c84f106aa0f9c77f84071c6d1fa60ae896710421f7c4a747e5a2ca1f8e160918e8fb70b949c247d586264eca3e6c2e725151f26194865c80bb017400c426f843e09ba3afc43121911c6e190880a8d0b0a3c8d64585864a20aa1c1d0032672437a178c32322dd05d689990bb03ce43820aec17505e20574339801905f24a6c2ae846b0eb2451c1c184f10c360eee942834682eb0034178815d0ce6006402e83bb05f24a6c777846b0eb2451c3d6810d10f616140ba91d12412230a1ddc2f1001a482a0aec10d00321a1402e83bb10f610c4234875902ea0bc43d6919924121d7c0ae89390e36239a3afc2f10fb61f5438dc5990b091a161ff82f0891719948e142f1821a006438d82f10d0a13c4210815d0ebd0bc638d8019021a122c233875b0d620bc442587211115122e00c810d084213c49a3872109150bc617880ff0132028c44d88908e37006402e810d090611ec3e687e90fc6200c3f2842f08ce1d643ad91470d62452c38d91d1239e1f6c3ea922d0f9201843a787fd0ce24a7c3fb8507201d202e14792b08fbf0c7c35047d79d0605fc0c690b48f8b0d1485f478b868a06923abc3250cb11d369e289ba8e37209c3e28b6710151a467a281c11d751a1e343863e89eb0b6c3c5400d801a006222bd06d20e2060c7bb4353862619443db870f08da108421884f506a50e1e3a693ec801b01741c3800d12ce15642a9853308d61d9434784570622211a22bc96708ae4d149d9887288af478c40143878a664f940068533221a2082006c00d0ab201742998147070e301418f831910350e1e4238147127e0d6675c846a828f0bdc4ca400d8ab2154c02e814706b2276448c800d13be462c31e4359828e14cc602831f107615642a9846b0eb6452c2998c05063e0d649a288410c7a205a1acc533180a0c7c0a38456801b266423d800d268a17844018149116e01d47ed8fe703823f3a1a9c95b221a27620c2d07d2122061483741478aa615641a99251065a154c02e853308f6003443982e9221a21ec1ac83330e360c3c475846b0eb6452c3488305036211cc0a343598e261c5c8a5870f1cea11b42b984210ead0d4e45485570ab20d4c210838706b2155c2ac805d0a662614602846b055a1d643ad87ad229619348b085a926590d6602e853313be4f94420435391520d4c425815d12250d4e1a987d706b223ca1a9c8a90ab20174299801d001a0d4c05a835912ce11943ac87ad266620821acc55900ba14cc17d929b08da1d643d68359281e211c3b1c31918090d6649f933310350d4e1a988030fbe1d8c60282f906324a6c3ed435386a60d6422e83e50ae604344b082ef0d0e4582454c5530ab249423afc9970ebe1ff20a3c14703a5225e7d488971f6122869c69332912f0e247de478b8006074a3b1c7630f15224e0cc942282030bc40e1810090f7277c0ae880290e7258488689de90570bf433283468eaf11748d44679a69e1c1a302c2f70ead127e334929a84370c148b2405d80ba086c046440792d625bc4b6839d07e249b210dc21b093e101c18283090c0a209c41788411016109499f460580ba0c44302899b0cf221ca203c05d080e20ac4cd8679062221ce2129230880f086c333805d080e15cc44a8605104e20bc420839d084a119c3ac87650e6e1a3c3c3881b1c4e2094299881186d60ec2302c05d0c0a017410d8667102226dc9d2846b010a1d643ad88d5228e452c2a592fb0d961d3c9108bb4902310949a593ec8c0b0c444c58489884a03049184407880e11ac3ac875b228e452c73a80f727da26da203c82f084a119c3ad914b01ee39d4420421b80ba007400a84890436198c3de8895268a11842b9852d01a2101c302883b101620bc97c846d041e1d744088689262a0dd2302c309112a117c9a2852d0c0a040a33cc0c113351816203836107ae3f8c84790610c0a03044504605837e4362211c54b2691086e244821b132e209c02e845d05d203d4318915508c2382c4c5421b80ba122407a863108ba4554230842308d6086c3ac8679228e152c439421b80ba086c235442380ba26ac4d2882b13360c4440392e484371d643028423228e086a42ac807106b10c4234480785d24ffa211c63101ea4554230805d08d61d643b291470d1e181442089b70622473c21188e71272081497d8161116621ec349c2131fe91816235875b22960d4c1ac82e91cea18f42b98605102e02c41f246058c0a11aa33cc9d310764e9423580850eb623848a5874f25f622ba302c31127fd178618385238a5a4de2244c08d00b90eee3fb815d13a505d63f4815d13550176318801502ea017408683bb0912008424584f1086e116c2309154891725ec3f1887f11ed12261dd805d021a05d42448461080e10dc27888930fc512261dd805d0cd604340ba933d0915))) (q (q (ReplayFast.packedGroup 6 0x48d41aa8d831b5e365c089849909820d340cc81590bce183c30c921f1b56366c3b987710ace0fac8ef878d249e16e42db837723c20c640268535073e1ce20cccd97069a13040018d830932044c0cc838d1b360f4c2ac855f1b56369c6d185e90ace50bc284913e86ab00c409f923504fe09d4001835503320e641c880891dfe395c789861907a6044c24c84c10ab2157c7878f0b1e0e17a42b381c1285e1424456913e86ab0d540a5835f0062000c16d82c90c5e18c41a281590abe0a6414f81d306ca34ac6588ce318de0ba406192a886cb0d9418980d706661c4438b87ad0e1e2d2c34b8cac86cb31749038c9886bf00c413a844b0c5e18c4228835f082a348468f834519be501468d43558c6204fc018827f04ea48d41aa82d516e618bc5b88363868a2db4a028b6086ab09fc00182db0592365c1af855f1b36074c063838d166d0b5613f800307320e440cc8e571dfe3c4c044861907a6157c7878f070bd2070459f427f8006062c0c78d82827f010c01883551cde362c13a835305aa06341af8eb51d420e6409f877123be09fc91a8e9c84eb180c13a435586a6044c16a80030c62052c26281811b16067c0ac85e70c1e180c30c8eb11d6a3a842b3839910ca2dcc27b87730ee2493c38c855906c614dc75643538006393216ac00309323932145d1e7066109ce796871282b7000c24c84951cc9055ea0e84f709823a2a098d3a70e2504be0c5817d1d0104ae402880d041a202206cc4550896110c22881e526f9031e0018d830382368a031c003018e018c73040c7838206fc6ed40c58046056a044c00305b60b240e84029804e00a2043c35f1e3100d624e803503824a32031c1c31b81015e5498b73169201745b4405182fa06246c34047800639bc726817f1b15010e2b0803186a6011c0188f1500a23b740218f3b00c6065c02b406380863cec76e80311e2a011ca16870909b2018c747405780ae3a3a031c0530e12134c7a6855d1d763d140988de280af00c478a8053008e010c79d8edd000639ac6d9942d1d76009c25583d51c4a378c0df80570d8e1c643a985571e99015e0018e6b0c6618bc0ab812b1e9e08c413940519e4e0e3c6d9404780863cec0188f151dba18c402383e9011201447478197010e2dcca1b8b6e80a3003476e80311e2a010c79d8047011218d4319863100a23d3426980570a06123c03189808113181c30d8f5307d63c9a031c3e90c6618c42ed943712ed015e00680431e7601447a684d3008e0fa40188f15000639ac31a86330c62218c5b9848f092212ac77d80630da6490412d85b50bca3d4a028c0510a66052c16d82d1018a3aea028c00d0a66052c0218f3b0c6a0b6c31982d11d76080c0f388cd1d55011e0218f3b00623c5476e8057008e3d3426480510e5e1b640448e8f00a61d4c75d4089889611448da841f082e182413a40518efa0ddc7478051236a3912023c00d00ae010c79d80311e2a3b740018e6b0c6a18cc225845109a6011c431848f092212ac77d80630e521df474791b5083e140413a40478006011c735405780863cec0188f151dba000c7358b6b008f065c7478db31d761df40138698808700c478a8db30722000c735804309860fe41c880031cd6011c01392688087000c3988e6a80630d4c02b8f27008600c479d925707aa391471280db1b6500c676e80571e4e010c0018e6b09320224712803123461dcc1c28f530982000c735849909d20f4c44c84f28063000c73580310c6618bc097815704623d3c30a92168113010c02b83d51e4d018e38f927c808736cc06c80031cd63bec02b8f271d76018c79d92571c8a010c36481c11e8a015c7938edd0c6a18bc25380c70a9e14c47478f4d03760222031cdb31d7603640018e6b1df6129401a80571e4e0e147a984c1005249fc74787770f2e0a2c20480630086391206ccefb01b23cec1cb8db281b3000c7358efb094a00d42ae8f451d760364366872306ca0e946f14057870a3d4c22582d105ae114421080571df60b54722841907de1e5c747828d04c632ac1ca8db285ab015c1c28f5305aa4acc79d42d5800639ac77d84c10bda0e4c8ec80bb85aa1dca02bc0bb09ae3cec1f383850176139426b835500ae3a3c23d8db286ab3d4c79d85ed1d1e108422582d105ae11447228419051a0fbc1318ccb01ba0d5430e40bb88420e147a980031cd6112c22880bb1e761264203813f0ee21c642418e450832488c3cb8e8e89070e147a980bb1e76000c7358499080e04fc3b991a300ae36cc013875108f63a3c08e84cb09621a4223dc0031cd63d4c79d8499027e1dc438c84c1008a03849398e2504b64652203c0bb1e760f9e1cc8db2817718d431984ab01760e021c2cdb3070a391476e86d701be3c9a1aac3db1c490d4e75d80031cd606246d9415d85a60b1412740ed801a12cc01e400980124892068c213066d01769049145239d00761738e7e803311a400ad1c50f99003602e8015003a006421a815d084211b43ac9147001a120c23d835501a22524410894112b6473c8e888c912424d2442f850700c213bc27040d1802a007400c843502ba1084087846d0eca1a3c068831301da0ccc17183c5102d03b6210846d0eca1a3c9c2815d05d20b8c17283c511fe244c486888b0d4e11b447783530eb214f42cc88bc81a300740ae8019021e10844b388470622) (ReplayFast.packedGroup 6 0xc6474891d0846f0c44189884283bf38743ec41a1821e123c0d0801b0472047c009812103be0b7c0678813017e0cfc82d41df8026006c0678813017e38ba0d0c01b0016123c05a82390342126424e87dd03be3b748b341df843e0474009801b02360c2c1918325019e1f043e887ff01e202fc8e8862d203240fc81c86bd046e19fc0ef9046893b12640d0801b0472047408f801302423b7416f849d0ffe0cac06787c10fa202fc81f814d0f8e129628292a0893b0b8c95a87c08933028c00d800b091e02d481781a18036002c24780b50472047c090800105be0c2c0d082d527220cfc8a391d11039068624c81a10ffd1266192810e8343481c3f5847d001610d40d0836707c50686305811d023613ec0d087c6892b1eac34792e08507118491942398016004c00d80f5091e02d414180cf092a08e440980bf1c5508e600d80130506033c08e811b1ce2393c7158e1304c608e476b8ed30bf23b6a24ac01b0506002c07a848f016a1f649b988ec85070b3c08e801300360484141448f8242046c2ce8250890703d4317830922cd11ee45588890afa22c222ac88901461f2a141c28308a34d5c142444b8b8216ec03193d88833149420c865d087a11248c082c50a25106616082cd23021104289441781f246c2204c5d305b9101e2a5865e87f305848d640ed85b203b201ec207007a0802076c2f703620c8c6e180ed24150fbe2a08fa287d70fac3e290dd20e10fae8db9081031e3dda1f3c72b020d0f66187820f22b50e7e16886ae872745248e74385841e1e821bbc26f0cb50dce2e985cd00610d96174930486c714cc3ab40ed836203b21afc1b1231e03b6100916501da07421aac6b12296491216ec4610cad0b561718f0485a3451c8e7427fa5aa473a13cc2e3270909d62be8794839b07340e782de84df136c8c0850b0069076e28584dd0061067607b93d905860b048de86590a8e018a006c00d1b71066600693bc831700346ee415b801a4e3a053c00d014d0566006858882af0034995413f801a3752096c00d1be9044e0068d7881f300346d040d9801a0dca01ec00d007902ee006930a8157003461b4089801a35d203cc00d26c9018e006935280af00342c7404d801a4642022c00d2401010e00691f6807f00348e64035801a191a018c00d091d007e006801e80531b3c00392ba804f11842e18656800300fc01a8001008613a4013803100060b6c168819d0402015c01480451cde37b40f585591d0d01160268df103ea156475640298b52009c021803501f200042108003059218bc31882d716a62d445a78029008a09445a1857d00f100a6013804300c600a203ccb4d0b0e11a415693be80c73afc1cb8d8e80af0b6c1688201000613a40ce80f9084218c416b82851ce63a540268b4d16a62d3c9a88b44809b156406c403f804e010c01a80f900021084274803100060b6c16482d10c5e0b5c300860d050a09440ce82010ce639cc6f98e9503ca2d445a68b43168a2d1c1779418805300d402184e9004e000c0ce8027008600d407c8028806b010c2748027000606946d28035005300a43188056806b009c021923509d2000c6d281a5112602240188001004e000c16482d707a6157c12883d50156018c59a402980521564018402985b60b4410340018002010c013800302263942000c029246a009c026800d008612640138029007e00d43198635023a01e409684b5091e12f427b877123be1dcc8d1862f08a2112c27184150ae602ec3188ed91d8648f41f5800116d6348468f81db0ea205949fb8c270f3e04e63d69208825b00340218499004e00a401f80bb00f200d408e814b09d2000c31a86330592112c31882d708a2094409684b1091e12f427184f7082a188c3b88d1d16de34a463691df02d23b0c1ec8caf07d60c64137412d804e3b340138043093200a401f80351d86487c3b991a3025a372a05dc0271d8901e601a80290086009c03c804d1d7e00fc76180bb0227062c74a40bb893202ec90f403f8c66112c31884510bce1e4c01f4079a46a00a201ac027006a010a014c043004e00a401acec50732363a014c043004e00d40ad8e95000639446c780291ce500d6013804301f213a400181a1006a2dbc3178b7100620b4416b85730bf20a145ac867316c20ba46ce8e74806b010c01380030c5e00c416482d70bce00fc13c8035008b0f6c1279218806b000c7628e511d2a363c7398ebf098a011403c80351da2154476640c78f721a3c73f404d80063942021c043009902ae0018e511daa08e470a40638006018c7268dc7038a3aa2043c01b019d013676480278062010c0268d9f1d4a02ac13a8f37246a3c0c04380031cba06240138138815705643078f330ab2000c72e8e81008a062479787530da6468c95f8dd6809b00c40ac804d027e000c02180c7033e00cc01885e70c1e180c30c815b02260e6416a8f231cfa02ac2608f1f0ef20b72089c031009a04fc0018043033e00cc317863116e20d8c5b940c7809a04fc0218031022602ac16d82d1040600cc00182c91b0e067c6d381e70abe074c0638b32822704fc02680330062044c0ab8603033236ba0abc1590061044e09f804d008600c40ac80330bce183c301861902b6055c3b8871902263a2c4b48e068227114422584150006067c13f8d971b360fac5b5404d827e00c4001827504fe)) (q (ReplayFast.packedGroup 6 0x2c40ba89cf1c3a1fd20bac5b10be2193a0afc07f023600b416081210b46094205ac07f005a0c8416081210236223405a88590536094412785a3013215cc49a80b103bd02d619083231182083408e811b067e3bf203fc02d06460c8423e848d023601fc05a863702be05d42d381bd111a23b44608859041a049483d41bd82be00b41918325037a245422a88b4837b11f424680b50c6e05d42d3802d064a0c8424285dd02be01fc191811b037a220445d88df109e04942d89096837b11f424686370b4e06f4402884910ee214c07882f3099106f608e814d214242ec10685b1115505d60af80b50c5601fc0168323064a0c2c0ba81bd116a2224404888110920bbc10f80f1029a458419d879f0f5a1c140f18650837b05d40af802d06460c940de891508ab23a4260887c837b02d4179817502be01fc0168323037a22ec427821f024a45c49fb41bd82ea06f40a6820d0677047433990a4837b05d40af88050676214a0bac15f00fe00b41918321023a046c44688ed11822164106812520fa41ec19e860b09f5057e23d802d06420c8c0ba88c1064a24ec44681bd016a18dc03f847d091a169c0af833d2542057c08d855b210a430c0e090f482bf0bcc08e811b21c642f426281e702be18ea0bac0b50c6e01fc016832306420c94242847d091a11ec2ee85a7094a05d446f85b121f20cf489a4175837a129423e848d016a18dc23d85a708aa18ac03f802d061605d448588ab043e03c479686bd0dfe02fc13281e5021505d624683250642121423d85dd023a16c489a8175067a155495044a5837a03c405a862b00fe00b419183250616245445a88e905de087c0d4869b0dee08fc051810d0ffd115605a863700fe00b4190832508f6121423e848d0bba169c22a90e088f70a842524455823a4284009801b04c6033c826433b805a0c2c23d41bd89c202d6016833b005a06f4191880d101201fc409832110321304402801b00260c9442180cf08aa121424692a10a0a04342ee8837016a16c4802445586422064192811d0676426c24292a1208e430c13190c50bf64a0a0dec1bd08a9130608e811b041a0534092906a88ab00b422a8325064623a4190893b017e006c00980cf0676043405a8fec88ab0c94190893b017e006c00980cf098106f603f802d0646115444083210646230445d862d01e2004c00d80cf017e06f435e919a837b0c8419188c1043e0bac18586f50cfe06f4260c33b208d1156016832108aa130426588ed12660434496887f0fb1132e00d83210026033c2468325090a177418584cb121616c405f833b20b1132e31680f1043e3cb498688aa8983115431680f1005a0c8418584c1268e22c49c5890e89834d1c49a4455823a00b43d884c0816b006c00580b5023a046c0f2902308aa41b40df8fd289830c2c328833f09e5114629e8085264d01fe016832306420c9418584c100fe22c44ed890f107a24d423d88e280ff00b41918321064a0c2c31584e101e201fc48a88b5127623a417781a9043e19fc228407f89c2134c016807f06420c8c46080130036033c05f833b20b501fe26584e109a601fc2f3802d06420c2c08880130036139432793330ace131c29b84f10b02033c27b87bb0e7a12249e544f7823a13dc852826320a113de08e81e7017e4112279c533070607ac0f38ffa89e31384265802d064223b447a842f281d1396270802d06421edc36184e523a223b2272c7b10d6200b419086a5021a1c1c3ec44e189a618ac016832306420c94185811d02362024409884310322034179821f035213843cf863f09ca19443d88f2d1cce070475b44e58a7a20a2270c7ad0e0a194475b81e71d19134e19f802c899700b41918321064a0c2c45289c9106224b446c847b120913069a3807e88f7087c078862d1e5a114635e91d080ff01fc0168573058219c4938407f805a0c8c190832508f6132c03f8515064a0c8419182f309a611442be8915271a4662228c4c101e2134c179890b08a2275203fc32506420c8c185807e89a724cc2be88ec898320dc2be881288a3237c0d4862b061615f410f870d0f7248244d1407f891a12142ee84cb0c560bcc228851f00fe134c48588371266237c078821f03521302269c57d122a16c4476445188a223e2265c9db139e243c41e893511c60bac07884c98352435a016c001005913063828f46896b0a6c9db419b816238743e3412f85364a82019c11d023600cc7528e4d030239ba019c11d023600cc0978e5c805b00b4009811f02420bf40cd44518afa264a0bfc17f038a070c83d417f9f9a07047ec402d805a13041a093b705ee05fc42484b5111105fe9db845102fe047408d81c508ad05fe08e811b02fe070422b417f823a046c7e88f5702fe3f1a262d0e303824262261cf79030641ba260c11f002604840cdc02105bd00b6016819b22cd12ae84190c1037e3f720cdc2f703360d0c25584b586820bec17b811d023612d422b84bd9f0605fc84d44b5823a046c22b801b001602d408e812502fa062422a8f6a8957046c08e88891dfa047408f820d040222ea24ed1b90f35066e08e811b0336114643c82fb0f8e0bdc4298341100a1c1c35786b9228e1eac8e8915f10b2114443b419b8682066a24cc11f02420be49e893c705bd123e4de89050afa270a228c11d0026006c090832108a2047409087748473) (q (ReplayFast.packedGroup 6 0x451c27a866103c6429442c913b04c6360487285c310e113d61b2866309e905d605a820f02ea213a27bc11f02360b94173884902421f1a27ac365065a20140aa81751092213c172820f1c16431c43891d50551078e19481e286cb201443c84f110ba0c4427a884906ca147c4344365862213d4424811d26860d943cf820f0f5a213c067817510f913d6174811b037602d41b283350a2a1c4c9e892d7060a1f1a278c11f0236497c00d44e585ca4ad225ec3932355115e8e891492271078e8ea85c503c51136167844d0cb9060687990ab030242220c2c7d703090a263d69147020e0a243b74233823a046c22b823309791386339869489a711740268f288997064c52c44c98b3a1882262c5bf045a0a1a1e1c45b0b2a19b49ec85290a4a191430e82c309fa0f0c01844c1873a10ea25ac5951cc512a618493d6889712a4253864083372d5c5048b8b170a066c383435f860e18bc19381b105b246bc1af419d8cc2112c2ca819c894b0b9c3888713228e1ac489d80dd01fd127681680db1f31126619382d3045a00f20e6c0030399123e1c785408833198c20c448d85f246ea203c32b080d122e1908684890b12a4a0d412d859a04b2164c2c909e9120e0018e4882a7000c6c14115822a054a12ec31504b911f63178e5888f718bc6f744758656453222ac3172619044e1498112880b0a5c3d1412d85b604b21fcc46106e6196a1bbc461067f0bf4192866506ee122a19dc66101ed0c069b58710846f0c94334934083c704749bd40b5816a08dc0f1425789e640440f290b8846f0be408f811b03a1078e05a811b03aa02d40f1811b023e048404641e38a2a02d408f811b03a20c1c18282ff12ba1f7424e88f082ab047c08d830703a1048618281d0816b006c447800b1092084405a8880822304449c240b58036223c0ba8237116a202408e811f024222ac05a832704010486180889f023a04840aa92b507ce223405b85cb03c505569d682571cd20552180ce0b1c964eb412b81551cd222aa13ad17903d64cca12bc2e505ce1f2a119c11d0236115c0be81891ef9088624c801a83c70c9c14641df8aa608120dec5810af211d20cdc6b10eb61a5a0c5d2d70eb504ae14883f882231c443d680ce810f0ba49c2405985d2101431e4013a2f64b92005c11d02364edc00580130c26067a009c19b00164edc00d847d091a004c2d382a509060ca4193812b022220c44e4808700b2483a088c0130036066c005847d091a169c9db82a509060c2c1948327025605542b98111031620da088c01b0336004c005847d091a169c9db82a509060c2c19483270256055419987110f5a451c389825b023a044408d80f12276042402481bd11561efc48589d511be382c05c862d261219441078f2d00f6131c0fa82210b7241ac3c781270cf506f600d819b0026002c23e848d0b4e4edc152848306160ca4193812b02aa005a0c5c3330e2a1a2408e811b08624b442fb417f88624fe2009d3b700360a440098957123a25443cc881c80274edc00582910ae6062c9d6801306661c443899147229639d40bf883c8317168c005417fa3a224d20afc43126a104be2188018819f457499940b5911a202435388b4810f229410788d8802f0ccc38b870f1069004e188830d1031002e067808710120b940978837276e006c08e800b023e004c00b810f106210c40de85e303be19d40bf818b016a083c0af880c82ff0b04194817f0549077e418848306164e820dec8370862225441e94171086068441b811d054a204c19491d504ea16a49bd4087819e04bc9db801b010e22ac188810f037a273c5e2851f132506f6172831101e20474241830908be192428a938507ce1c4438980bf228e1eb4499810905220ca4193890b13aa237c3169333041e06a40fa82332141021e09793b70036047408d819b037a0a9422e8087112a0c24324855b033d021e0678155025e047c9c287110e261c5c8a3914b0e1e021c23988e3239e269a043c11b106a2414452848f010d06f60cd81a1860205fa0cdc01b021d033e09793b70036254440e89570862043c067895d281e11a448e875b0522452c31e88f0819f0c24241817f054a0ca419380ce82ff048408d80b104ad05d608e811f0656057e2a5820282ab0b8c1728888825f047408d8505033d04ae40e80cf92c6231c02e8946816b120c08d8809102620f42be83370e26452c043c17f23b501fe6ec919a805b05543e6401b805a0c8403f801b05820a7405a810d0341006e05a807f005a0c8c1908325090a004c00d848d0bba021c45a884311d204ac067811d02be0a6c0cd887c8257083425a887c810f12340168325064212142ee80b500fe0c8c185811d0026006c043829b019e04bc0958175109e21dc2d880bf208607940f3932482eb047408d81750b6202fc81d817d208505d6455820d11bd04be08e812f02ea16c441b88df0337053405f903c82eb0474851904f029a02fc406412f900a21dc2d880bf209d021e246802d064a0c8424285dd016a0474097808702bf431482382632135021e0098086825f046c01682c100fe04841278251091a0c9419084850bba02d4191811d025e05d40af88ab10ce21220bac11d0236237c42785b1215205f4843415f841a168c04c8573033621e2097c11b005a0b0403f8121049e02641288573016a0c2c09784e902be) (ReplayFast.packedGroup 6 0x14942e385bd006109e60588279139618b40778351069e17c413c89cb01620b3c3e68952859f09e44e5862d016203bc1a8834f133e263c167843b0d5e1b1441991cf0e0e2d9c46d890701da229a167c27913961504419427984f22714167819d137d0d3617e86650c890b3e13c89c5059e26b40588351069a11344a986650e8620cc48380c10856028c1fb86ad01cd113616789ad09ea20ca167c279138a198c27d84610cb60b3c16082dd04f22714318834b069a0f0422d8645230211642cf858d02b616dc22740b58c62197422682c1016a1164286918089f717342e98279138a116c331804f0c8200d41fac54308310e9e2eb840684f320cc2fc80b10c5603bc1a8834f04f226fc11b8669135a20cc38586bd133e36048e7892f2622236a13cc0b10c5603bc1a8834f04f226b421584fb125e1cec1d383f50d5e02dc2d4871b0e0e241a27dc62b016209e44d6842b01de16cc1fa43a781620d3c1a8862b01de1cec3cf82f5074e13ec1fec5eb22c10e9e058862b01de0d441a6834f07f909e623083a70d8a09e21d3c62b01620d3c1a880ef087509e6335933d133e236c8e78832816302c413c89bf074e10cc4b9454181e20d441a7862d0e7509e60588833016209e44cf44f7860a040a13cc0b109ee27141a880f10c56263c260868f0d8a1fc48e8892f021a128c4a98279120d125624a934289ef02c425a87f0804f199c01340b181620e9c21787e0876f0edc2a040b189ee02c41d384b5085e25f2300c43113a113de1d384f7085e25e227bc431074d13c621289b089a710944164465a38a1e1a15cc237107102c61d38425016218ac1a8834f105a03c439d82b38eb211aa058c3a7084218ac1a8834f08d61d643ad87650e76452c34782b9056603c48b0857308ba0f041f080b1021a2054970881e874f13dc26984f1074e0434316855b282e207a1d3c4f7021a13c430084d309e213dc310861d062618b41a58351069e188c23287590eb61cec39983a70a2a12a41ed83d71dc5188e23687650c261a3c97088fa8c3b134c278862d0c3918864fe84f68c3b156c40f44f189a613c427b46158ce2051a2d3c515043513c63168833021a254c2d384f11389169e0868953106603c43168351069e17c42d345bf8952157c44a45a7a70a4a941728907275e229a269c4f709a6169c2df89c5135a18344e54613816227f2306c663268a225429280350c17151c20445bf89ee169c2df810d0c03163c4af45bf89ee04342df858f12ca207ca07891f0bf7198c8ea45bf89a616fc2c7894c8b7f043427b45a78bf616fc2fd810d0b4e207a2fdc833021a17e64a9831101e20ba43158351069e0ccc2f8c73b0e2115064da823712bd0ede230834d069e199c99e8027135223942a08533107e02141db87b5021117a62e18461080e203a2f2c74f041e4dc22adc351069e156a2f1c66f0cc225922eec547004d13de3f884f70c5a0d441a7855b0f8513de3f888010f86134c3f684610b7e1fec331933d0fa613dc3f345bf81e20d3c1a8862b24d916de1e991008ab703c493644d38ab6030426987c28b1f0d441a784690b1e1d6415a82b30e75169e174858e8027004c31e44d389a6156c08680c1103e0f1440a82e30b1f0d441a793a105720aec936455b89a60d341a883f70e961d7423441db88b6076a269c7f11066134c2ad45898c2a186432243c385260f0a2b7c14d04d5156e086895287eb0d441a683f489ef0c6c27b454f81ba3b7a27dc351069a13ea2a0c30f0622203a1fac33d07e913c60788351069e13c204fc9b91206027c4d844d389a619f49f6451385ce48dc38344f7810a13da281c2af1ff113ee19e874707ed13de1a6834f233a042227ad3ed08561afc3a584d289e31cec3888086832304940c840c98b660c5c06486a289a70d441a680c107ed130e17b91fa88fb039c87b85f288f710c467a441788624f6a145c3130c5a06a4172828a87f30fe4884838b222d0fe61cb8391220109d68a387ad04e90f0e11388d086ef14b41b9c66326890d9617c9298867f1c1c74f8766867b0d3c1a8870a866b116c0d0426f8a7a3012110d1b1044108ce01b921c84430b74008400b8016134a0f1c00b07850676005819c83b7002c19f41a180160dda0ccc00b07f105d6005841682b7002c0ed415980160dca0abc00b04dd05560058198823f002c2b7411d8016056a053c00b014d046e005847a8227002c0ac40f98016055a06cc00b022502ee00580f8816b002c23e40ab80160362044c00b017501e600580aa80c7002c0444057801601e2027c00b00c501360058056807f002c0264035801600fa019c00b006900c60058030803f002c00f401b809e490a005c1750ac2006c08d800a8037047405a801b023e00ca08ec00b02f602d400d82a902ea183c0aa82a28237047408d8ef682ab068408740b58466002a019c0b502a9006e0ba800b00360be40f193d10ab600ca0f1c175067a08820bec53d06ad05d6005811d02363bf4005811d02ea05f40c48f8082eb002c08e811b098502d600582130169055600588c7041a02d208fc32726bd002e278810f02aa002c08f811b024105561b2817510ba055400d4175900a047427b817510fa078c05a820f0222213a0f1c80502ea21f427b8311023a0cd438887ad019e213c02e886c82eb0d9427b8805062204740ba83350e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc96b87b50ed110262408abb08d61d648a391d10bf6300a08dc4090582046c087452f8caa14bc0ac44818f7617ec2408af30e1b0d6464d448187ea198c23587590eb6451c35887b923a22a945b389eb268a2254294870d090200d23dec9eb0e0e2b3a3ddc377021d1ee657091cf19391b6618d86d88f6b04cc15447a388e21e1a3d0ca8717d60e6c6a2479785ca005a3cac2e5041e471a3c9c42f1a311e3e17f87688f1b2f646aa839b14e11e1618794028efb0b949454015802a11aa3bcc2e51cfd1a468a5879b0a2a4b5c17f813b0d211dde37885948b430c0c2d08642859f10d416793d8870b0b941c245e585d217920f7c1ef04c91dd65c882b918291dce20b8d548293029c4fe4037829200dc4fe4769a2961da23b8d0c72156060c7d0418d831a41f23b4d2f127d51d9e0c78183216906260c7818921210e0e2a1874682e705cc97f84d90ac5095e12b83828ea713bc2fa4751992a212c543474d885e10c46154747864a0662318cca91a2e2c0c3538d188b0718c42c14741951a47445a244a7894e47d239fc4611cd91cf658a8739a81e32f2395c72b14551cc65648ab70c7a2b1a396cadf0c7a2cba395ca2d0c7a286a393c2d3036a0a1c2e880308e47335ca078b2c826f04dc0cf471f88c21e148c4939a8e3313cc6024715a1b23edc0c190b28967075c25981d080d701ac00f470d87ea0564018854705b908fe10f80a3047d1c262188d088db3021435d46d788c24cf2305c0d507ea182c02646d388623512367c313061a2bc2366c47125490e9e23083a68d932b743ea8ade8b8710d41e084610b860a0c33382dd22a61052363c52d27b11b162b08eea8d7302149d146ad83ae075401b80448d4b15648ea46a3959e2bf431e8afa8d370334065801e8d3304cc8a0469583aa075c0c991d28d2301140eb468d84220cda342c30501ea0b7c71881b10a991a0e21f92948b370a44958400d8b360032121c00304851a066348d090c7a342a1fcc3f9112d0dee1bd816b09cd15c61e385708cfb33d48cc8c9c8cf735548cc8cc48cef4b84640466fa5c23252326d2e115b5191e29684a88c830ba49ee463b829a099231cc54b1bc918a63838c86832b06542f180790405188e05d83748c4310c45904593860e461a20cc54b08324cf421e83750b8216ec310804f0b25188605593fc825302fc65a4127824e04a42f841bd837a289a30ec0890ac518068a391cf19e1142e189850a8bf319ac99e45f18ab616522f5cbdf0b622ed22f4c5050c3d178e31991ae8b8f0c4c1888b248b7b159c2dcc5b90e82163a21dc311087506f653e920914d9027e04f81bc8aef027c2bb4115813e0452002c09f000916de04f86828b47027c33b4595813e1cfa2c7c09f0e79156e04f86808a830c441878ac28a1f0be4058450da3a232fa285c30f1881133629c864d099a0ec2278cbdf073634da1fbc3f714f1134e339860488770c34574442d813e0bcc3ac875b0f5a452c999876f27ee18fc2b384c7093614643b443f78c7a28d21f0c2270ed50f4e33982a10a0a158c30f85150ae618e21dbc45f08390d4635e86bf0cfe1c0498f434f873a473c042853d25cd0d369c491d0869714f4729433d86260b94904820f0d190b1e29e910c85770a3c88142b9a3161d3a15ac311041e4f048e74279844e0a4439340c7818e46620adc1b1064e45448f58dc3059205bc04441578d7a1ec43b7919b016b16a405b871a816319cc94d409f813e09e40ab84d302ae027c13c80b1086220e2058c15b0a1a027c42280b1016a207c17391e50bd1056e238827882af027c05a881f0b1e09e205ac15b016a027c13c84d308620ae205ac27901620d441a78157016a18ac077926c82af02c413c80ef06a20d3c0ab815b069649b20adc09f0a1a21120abc50d04f24d1c216845b013e09e40d084d2816b20fc04fc0b104f2027c0ab80b50ab611a431582bb0eb21d6c91891470d6202dc1f0895f01821c1c8e889b5122224dc2eb871a816b027c13c80b50c56056c300809f136a0edc0ab415b884a09e205ac0b104f203bc05a4157813e09e428680b101de277431580b5867a13ea04fc2790a1a02c405a855b08d20ad43ac875b228e1ac407f8099013e1c1c8e88917127a163c2d187af12c9027e04f80b108b606841e940b5813e0f0422d8421069a0fdc230843b26d20b1c322858d02ae0b7420480b482af055c0ad8414858f118416082c70cba4d840cc443b88c20f0422d862f0c8246042cf82c1058e0664287865c87ef0d3413c850d07ee10b64eb842d13050fde286809f0c6e0fda1a6c34d07c30cb405883d381f6043a1a6c50d0bc60d344ac866513ad027e04f83d304f213c404f84210a1a02c40778351069e4d1c2a0843b0d8a1ae41f0896527da26e21f0c59508b602c4330833b24a20b0417080ff01320f8c1f084b1088e196c32e850b0155150613c82bb091214340ce89b8813f0f4c13c850d016211a43ad86b108b61504383809e8a8309e42ad82bb09110f4e28680b104f203ec1a6855b057648c4087834b018226e21a6c43104f10d2e22d834b0cca0d3477c83d31e49143613c80b106a20d3c9ad84fb8eb611aa27ac2fd0239113e22d80350c811136089861f0a02485401840398b8a3d04223803901a648842a38543009e164c0184039845a00e21fbc9dd24a210d4167c1e30a52) (ReplayFast.packedGroup 6 0x156e187831306222b2a290c12f05aa220c56f93af156913ae21883112801120661a86d3010a4d3221fc66307ea0c0c194804d087e190c294804f02b237aa23ec2e905ce29a223dc2e727410f6e55d8afb0ebe2bfa1d4cafd281e32920f7c31b01e2474405f821f0d7a1afc723867f0e0207ba1b8c0a328110da621890b086530c0c0268644849b48c423380bf0eb20b44661424996ce2f0a10ac5170a3616f200ac32906d20dc410a801504920934188846b0eca1a3c97083c50faa2ffa126c46b0eca1a3c0438c4a84932b2ca028ac8802b0924565801513c9092623587650d1e4fa40438a2c842b0b3c124810f06e20934188863706d211ac886875d0eca1aac344868f25c20ea45fe84170862005c1728b8d0c8e27f42b983db013217dc075818f042a14b43758bf717e60f5c3bd853509d60e5c29091048753184c0874249821e0c241b8824d06220da41948c490862005c236940f05ca0b8c3ae8c13173a30043558689049109361b8836906522b2c189846b0eca1a3c9708ab70752184c4f24249844e191c4fe85730132092412685fd08f90ea63e68aca86e30da419483e9184230544628abb063e30142b2846b098e1d643ad91470d62452c8e88107017a02e41b88c1f0752179c20a8a1f1e6a2fc4177863f22c2145c2bc4415a4f2159c03943a9983e23146108c1d0b5618f45f887c100e72d043cd807300de145c28d85f086e30b3c1b48abb0652308418f8c1508d61d648a38107017202f43ae86ab0eb6159460284c70d7623141f48c1d086216ac1b88bf1182e0d7639980f10c5a0e7403e85350e1603cc11285b70b1e02941ae80eb00460ea21b8c369182a0dc43098a1e86e33074235875b0d622d9c43f8b9106e22fc21b4c415061e0da423d910d08d614f43ac87650d1e156c23587650d1e4b8456a8f3508d61d9434787cd13e111ee20a830f06d20ca423d93a508d602143b2868f070a1a349708c8317b61b545be447b861e043c79a8adf08a711c4970441586d2179c1f4846b0eb21d6c8a387ad229611ec18e8c050aca482429b853b082a47442298481128a33946308cf705de18fc8b085798a3615e42dc448186d2114c23d846b0eb2451c20a919b016e474418e85650b521eb4904875b0f7233dc149822725620b043b58f35149d114e167836887731d643d683b886d3114c1b4910d08d614f43ac84810b3609d432087728b3711ac3b2868f0faa2c6a240c453061e0da423587650d1e1a341c28759221a14f42ad846b0eca1a3c9708ad51556120454a455b84ea0cda1b4c45306520c3c1b4855b274a11ac04287651ab21a3c043455b965e215459843698ab60c3c58e8d57082e10c400b8211041e503c91882e316fa2f6c66380b706d2320a2adc30f08d61d643b291470d1e473c1c2868d25c22ad456f8a9d090314b472d445388d61d648a38415239e114c235875b229633dc67a863d27ea318223dc329082a11ac3ac9147239e33e2229c41506360ca42358759228e473c35d808119f21594602853b0a6e041c05c807b0eba1a24355875b0d62251423d8cf50b56114c630887f149e27f466e809901d6017c2ad85b70b2a15dc27585f688a733941b88bbd16ce184c52743718a5a043c323837113f91056194846b0eb21eb457f83b9a4122bd21b4c52d044e1a640998291059a06d422982870bb20132194c3b906d21054194846b0eb21d948a3868f0d96021c23085fb182111968ea8cb286530ee41b4831108d61d648a38107016e1d9434793a5010a105434684650bae0ca424082e90f0912ee3b2868f23c9120633b859b16f511962358759228e1b2c3b2868f274a02140438cc4883f1e5c5d8441587720da4188846b0eb2451c08380b70d96105414186630f7647545c78797181d10561b4846b0eb2451c1dc86cb0eca1a3c9d28085070a198c3dd91d517650da61dc8369157e0c3c20a8b1305d2005c588866723aa1e8c5724415882a083c3dd8aa8882b105c2408b1086d30ee420f877915920da433391d508d6119455c436995920ba42308ac70862005c236830d0eb21d6c55c87372296475473685d70e621d3c8b085550a66151c2a1855115820f041138a9f0ae60e742b883b100620da409e84bb082a0f5496d477989022b1c218846d0cc61eec3b291d5153e1a3c3bc8ab8890319849a082c10675107e1dc841f0b8612021f6c2e90eb61d948a5868f2686458497087870a2a15cc56683ed15211e5636a8adc89030c3c24085dd05ca1794348c01716591776559885515611206187848108e21a32240c481100e11aa240c461165a2a6c00b82e305ce2b744fc813303aa04842958527059a056432f85510cb5107e1dc87bb0cc6107c2ee8057021d107e1fa8663061e046c2a3841f0f2a2ac220fc30f082e005c10782e305ce2a844f1804d1129046e1fa866308c20b7408d937e881306cc0da83a0877311842048481182a307c55d862b01e211ac15c87590eb62e448a387372296474460191d51cda175c2998667182e30741ce863d0e760ec45f883b906d2107c06680cb0d221f061e28a1e8f6b11ac3ac91470f6a1d6c8a591d10f7f32943a78bae8f6b474464d469d8d3a01da240c461090217ee8ea85591cd91206204846b0eb2451c3ad87b923a22bcc57e82b9154a170c2404027804e120657e914b0d4612041e289ea8903)) (q (ReplayFast.packedGroup 6 0x9360f8846d0eb61ac436786e90c1611848e1838306860cd20f8c24d03e21f02126c46d0eb6452c23091c3021a0e0c395821703d107c620d85bc80ef008c236875d0d121d6c8a586b1012a005400280770e5a07c417b824d08c20c948e1810d1c36196c1c1829b0b520d0c1bc874f16ce27e21bcca8b154e1d4c55843438a5636d2126c46d0eb6452c5988af1165e1d3c55a8225021a27ea112d14b0d621e6c76f8b4124f24b5c04d85150a2e146c01583a500de15d48d28133022a05cc85641f180ee1cb4236875b229607c423091c3021a0e0c10b821d8ee61d3c377421785f214ac70d92d9054d07c6236875b22961de203bc07705ee07c423083251c36196c14d85a908da1d648a391cf06361d74344940f049a32a43a98b5a83e30a242368759228e1d7a03bc10d0f09008e236875b22961ac404a8015000a0cb41f48147021a008c3e0872b01e22d9c3e181e90f363b7c5a0927925ae18ac1d183a5234a1c2c10b90cc8047051c8ea846d0eb6452c3ac87ad00461de4904821c80474754086814704b611b43ac9147239e089418d86bb00f611b43ac9147239e4eec078875b22961eb431690c90e3209d499981f10e2a48d47c98fdb0e9e434c01183790e521cbc34f808b00ed025600a866b012a0d0c3a693e3063a301429e8631885e18c21a1c095002a19ac00283430ea22b2c3e2cab926a22b1a3e0c46d0eb6452c3984751802a04343a84779965e1f045984751802a001404a877906861d4417b846d0eb61ac433589fb1662190c1a287688ea311b43ad914b0cd61d443b987c18c7a2b7a3bcc3430e5b11b43ac87ad24122b9c9a88b18868719ac1a185bd06861b3c08686e988da1d648a3919b22f2012418f90b10b0e131c3ad914b0d62503c05c88bf082a287220dc10d08351b3ea078c10883711b43ac9147233645e4024831f2162161c263875b22961ac439586cf017210543e1434388da1d6c8a5866b051204341a1834508361ba4a078cda8dd319ec3588769281e1a6233dd40f1491159e3d08769150d106ea07875119b618f462d428986361aec040846d0eb2451c8e793bb0eb6452c35887ad219242c4263867b281e093405c89270b5601cc0868a40812b0054335809508421d349f1831d0aca11ac2d4875905120efe218842f160d0a268a3831d233602dc20d9235068a0a2204ac015021a025210ecad5163618f458c4095812a11b43ad86b10eb21eb400a866b000a08741df82f7051e1ba414782f70c910efe236875b229619ac3b9872d045b11b43ac87ad241208b211ac2f50ef108b656a884b13e1087604a846d0eb61d648a380150cd600148e7822d077e11b43ac875b045a0c6c35d9147239e1eb4190933303e20d1410e408b88da1d6c358875905ea3b7ca0587050116159c11a81ae857f1d3c3c6863d1749087631680f10e1e1d64721821d057e1c5417a82ef14651c565398d5510fe3202116d147239e0c8433582f7051e08b2377c9e3154221fc55846e98c8627ec3b48b308c931ac4904871516361da44f843bf8ea2192443f8c82845b089c72186490ed6356204ac0150cd60014116810d002a0d1404a4217842e15a404783bf0dd10256236875b2296001400a86ef012a1f02377c46d0eb628bc3d1884b05ee300204ac46d0eb6452c35887590f5a00541908005063e1dbc72182890b52089c04a86ef0e564d640f48447087a1f0ca0592d71dbe15cc8d292d28f87212c5ff422d821a0a54236875b229608b43e0c9e50e622b2417b83e0845b0a54236875b22961d64190866b06861e8c18f8e4305120b4c113822d02d21cac0f4808903ad07a6236875b0d6207a23d1d14b18963124517874f0c7a2e743b48c00866b503c19a45118a220e823c2c46d0eb2451c8e7831b281e09345208c5123e633123bdd27922c21de617789e68ee72b7442589f88bf74f3c54f4335943a2d9c5c741e990962d9c5c64005802a4d1c002833527c61d3418e8c050a7a10bc2188d16800b00540868005002a0cd4236875b0d621d648a3867105fa07a422d83ff0c8a0f5c2fd86430ebf473c11245fb88da1d6c35887590f5a48242fd871595562d9c4f845fba28e09d48cd80b71d7907a623687590e6e43648058fe31f6e07a40f58023224a42c42a98557044a448c88f839d270e0ec2002c015021a005419a86710c1611b43ad87330d621d643d6867105fa0fa4316845b0e420ffc8c085fb0a2a0e741d59303005e1b3c37580f1063e1dbc35d923124da15ac032808301720012375c9e510962ada266c46d0eb21cdc3d684cd0c5a03c418f93330ede48c493685350ad602e43bb46cf8f9e212c45c4219a1b21c5410c90b28d9727ec4258ade8d3329245b38bba8cef02cc00f464994ea473c4fd4643956a2d9c4fd4641809a37aa112cd57163a10c4a078469198e1d6c0a386b1021a320c3838a74800b0894002460b8b7a28bc0a3884b180117f658e8a75281e212c6638147190517ee5128b67172d144628882de8b7b304ca078aca866b0cd400a45b99a8e21546a244c385ca0ba45e8406b808a01aa260c62b09810fae1a283ea870719ac1c1424b8cc6182a11fc2ed047d090e125824284f70c84261409584f602522cdc3110d9d106633084188073198c01c412b864e04aa1aac2f506a90f9e18883e68b1f0c1c29686488af32c444f7812f1629) (ReplayFast.packedGroup 6 0x19cc11b846b0eb21d6c8a3914b23a21d3c506818514310efe28783bf13f627a43b1853324150efe19181b10a1e0acc8a392a723a229221dbc4b707360aec1db867915410ede1cd8673096e08dc23583a38eb21d6c8a386b123a21c1c5d68185173d0aee17c916b09f5022e002808b022f11842fc408b800a0fa40458431077e045a0d7c431106a503c3ac875b22961d3c31e81af1431092e218839b23e603cc55a8aa126a211a415d8aa281e747cc1cd883501e61d643ad8bad110e451c3d686b12296466c999876f017a02e42638414822f10c431b81dd022e088c9a884690eb21d6c8a5874f0c7a278c0d7ca0d14160a3c9b5411788620e6c17a91f3076e0bdc0798ab50496089c147910308d503ce8f982f5073603bc218862b106a503c3ac875b0d62452c5a080ff24f21e6c03783a30132026c2b985750a2e49b436e80f30f5e045c0d78bbb063e1c121dfc2f908da1d643ad914b22d618f413780ed13cd09be0d88323254e03b451d408b8c6e001419183e904de1e84045878c876f2eb45d2888715421a1c1ce851b0999024695391f0811718ac1ce846b05721d643ad8a151562451c3d686b122964d6c07782f504c20c7c953919b0ede03fc93c8569012203cc0d380dd011509be17c832308d606c43ac875b22d62a1c95389f6832b06c48d382d90966000c0ca424b956240249a88aa284472a2499f8a1883970bcc28f862b16ce01d435786b51d661c1437081ca842f18f4518418b9a8a1b4c39e84690eb6062c0fc8147021a31ec43f8a6a8317452c31e8c7b05ee043414782270ed629aa04ac87f13dd01b665d8a690e36085a00ac2f7021a0a3c113876b13dd0016002801500da0254619818b186a08dc230810d0e06151c6188a23087e21fc5fa418b957e19c40c593471861062e3538c07028e04345fa887f144502560368015000a0254125818a842f21fc63c41f98ce219ac6a3418b802a00140368095076e1204230810d0e06151c3188b13162227bc21f887f15a502560368015000a1a7c0368005002a0c7434186710bfa34bc58586a71966051c086846480db001400a806d0c92025455f818b04de301a0c5c673030a051c08686af00e32fd43838a2280db0054002821700da08dc3188b1480db085c0c581a905e618ac00a8005076e12042308325021a19ac381838307a6196c29984910b5218c458889ef15ca10c4077831508d24ca43ac875b0aea1b8c38286b12296088c9f9863f00da01c428c81c3022a07e21dbc3bf1615085e00a800508360c7410b805d0a7a42c42178b00842f2c2c10b8cb3281e10bc68642178ce606140a3810d0d5e31c43838a6083170054002818b042e30cc1ff8b94842f062c00a8005076e085c125c237268e351a10bc015000a062c1db824b09021184192866b0e06150c1c183d30cb618c45898aa90a5e085a240cb1506361202125cd331a622f2423090cb0e060e0c1258216876f0edc34fd3470d0734c402e8b12876f0c741db85fd80ba17f21dbcd2f1a622f243058671076e051c232ca6110fe31c20c5c005002a062c5ca84650c9330d411b866b186247542188c07281e2afa232c0950a1e301c55f826fa81e10bc61140958c6e30c4218846926a21d643ad8c07228e1eb48a5809523361dbc31e80b70b521c6c5fa418b802a0014137818b046e2f4c287873d085e344a0c5c26f002a00140c543bf9a5e34cc21883be831718c40c543bf8cd6503c232418b962a2aa41df8461021a19ac381838308d227bc8ea8217027a062a318c31b0d7611ac04287591a66451c33591d108c9182e697815f196509be00a800508360c74305826f1615182e02e8d0d179210bc287940f1965106e18e841b161617f6588853d06d1106e18e805d1a5e10c43538835219248c4659875b0b5202dc8a5871b0c7a31c21e9c66b23a90de62188b2c86ab2cc43a78ab4866b312c3a78b9c849b503c6624095a2961cc417b828f044e0434564876b13c901262188b2e804711ac3ad914b1896312415c85bd0c7a2e7460082f9051e04343d14005802a00140118095009209343ad833508d90936024824d066b10bc55e424d821a1ac44f28ac916ce1bac54f822d85ee086614e8768809308dc23587590eb6451c8a5804918961d3c8e88b9d0a1e304a024c46b0eb61d648a38673063e15948cd85a9016e061402484210d0630b41aa822c809319cc2358759030a451c8bc919b00920c7c60285330aca16a43ad914b065a1b3c1e98435043108b608691d1143908667428218830b0c8414b929b0586390a04ac0150046025411b8673030a08b42178b08845b08dc3398185063a301429e842f160507c656a870713e10616210831b0d7602140f88792812b11b43ad8015004608dc0028673012a061417b8605053a0b2c086822d16621dac4fd422d88da1d643d686490eb506160868237045a1b2a04ac015021a11b43ac9147239e00540118673046e17f4236875904ea10d486c402380460efc00a809500461d3412683c10842001418d846b0d761d6c042914b0c62118419291c30e3e0e0c2ab833505ee0d1c14d93ab030a4ec219ac10d0e2a085c15f424d884247549f183bf03e30c742b2846b0b521d648a38719233601de91a93c88047025400a800508da1d6c358802300ee07c4086824d13ca1f145b385bd153e11848e183430705))) (q (q (ReplayFast.packedGroup 6 0x1d643d6919915fe1d6c8a586d70a96198c013824315f9046e08d846a82ab2acc80494171569046e08d87650d1e1d6c8a580d70dc600140aa824d0757015c2a4816f04090aa655a8e690551093612681bb05ca0e9c9458354849b0e9c0ad8ab30faa0d520aac11b0eca1a3c3ad914b0e661bd406b86e3000a09340aa82e5074e184c19b8333056e0f1c9458adf163a0eac0df92b913f90f1e28a84a90ae60b941e3801725160adc56f823d03820cda1e3c64d06262cba0aac35f074e055455a82a9a54a2a82126c15b074e0d5418985dd05ca1d3c348411b81ae1b8c045811b0009090e3a78aa482371d6c8a5811b01b312d419380f515fa1d3c55283050362086c06c81210bc60224392885082ab0c2422f832701ea089c0a48ee7039a055402783c70ba219020e6c5490409046e3ad914b02362a943a786ed15f9046e19380f50362086c2c98121039a089c351402f80fa0eac981802f0b461a7206bc6e30116001406b811b096a090c23586390eb21d6c8a3914b23a2093466d874f2686169c5dd424d8eb2451c18887650d1e4b848e88f35280a3162121c5cb08d60c443ac8765228e1a3c89d92e1016e1b740ad8ba12709046e25a846b0eb21d6c8a3914b23a2046c3df8ca50436145431f82ef1e6a313208dc75b22961d6431c80f502360364149936b1a161d3c5e1411b8eb6452c31c811b1a1631a43a782ef1786169c31f411b8e3e1d6206bc6e30116001412180d7049a152c08d424d8b26093423583110eb21d948a3868f23a24b8430987db173d093623583270b260c2422f80f50eb21d948a3871f0d1e44ec05b824d044e3b9c0a48205051a15242e8804f02a9052631780f506120c9c11382df036e05b40a4424d86224b8433787971759035e12186e3000a09341d3846b0a960c443ac8765228e1a3c8e892e125f6035a126c24306221b8c0028715049a11ac3ac914723a2336442a8cda849b001404586e3048611ac38a867506221d643b291470d1e4744970824d01af0f1418880d7002e315a126c3110eca1a3c9708759228e1eb4067933322f247443ad914b0362086c28a934309da335c8ac8431055245fc12683af21dd1c56188870908d61d6c8a5815b0e2a005c42a82e517d91c566b6874f17d51c2638f82b282b703d418281b104364abc0ad88510241090e371808b000a090c23086d7080e0e9c33185cd0ba611ac3ac875b228e452c8e887bf0ddf022410d435d878a1bba121c0050dc6022c1ae846b0e121d6ca07914b194e090c376c30913fa19f42a485450d03156408e467d864e08149aa816d007d090e19380f51a161a043a78bc303621bb4121812086bb0014371808b08d61d643ad875d228e1eb48a586ab23a245e48cd93330ede02f405c84c70e3e328c2d58715194610c448d83e90c2631341ae867c8e2b1c543df471f864e11743d692a7019e0b140db816d0e3300fc0814715800a06c4090821b060a0f1442892af08d61bbe3ac875b228e452c8e88ca5194618f462646e9807e167c2c6816d00f20812371c08b021d1b7614992968d9f164c3ad87650d9e1a3c2cd833305d20b9c4fc46cf8d622bf44f58e350f791aee3ac875b0eca451c34791d10d764fa40438a468d7706c46538ca5147a4a9c160916a894b0b9c25293848d3f1ac452b8d0b0e0e45ac17f8c688d332a644f0887f151d0de61bc874f20111a1e33186d68a432bc459789fb15fe0c34290468395fa4cfc55242498492295a045c10d01151926391933f156118c63ac875b228e1ac48e8870716ce2e7a2fbc7590eb6451c35891d10e0e3162232c70716ce2eaa11bc6b10965022e232808b000a08dc2fb85fda68e27e22fbc4b70bee164c9a784b28bef19e456e423788ca08dc04580050bee17f49a38a888bfb12dc9a38237192e1c1c358875b08d210bc69545f788ca001404585f7268e17f4523940f085e29722fec673030a0aca2fbc673096e08dc2bf81b108d60e8e3ad93b5074515fe191852fa54e0aca233c7590eb6451c35891d10d3110fe21f84668a332b7443f8b2c89db324c3cc8c5888cb001408b808b08ca13b44fd89f713f210c49a882fd0ce227a40a3835f24ba279c4f189e1224e13ee09284fb13d913b62328005022e022c2768a87151210c417e86710cf6051c1af925d147628645049127024a297c27dc0611ef113b6232808b08d600141918759228e1eb495391d1019e0b140dc84ed148e19c48dd8721054e059408e44ed800a0c8c3ac92a70f5a033c0dc82c5245a4dac147816f07d213b4338811c89db1d743448a39140e2a143fc8a7308620e74266857f09da17da232c005022e022c23284fb166201241ff87550c8513ee236846b0eb61ac45b384b315662ac4804867126a2051c55144b38e0e2d9c550446d88d61d643ad87ad0d621c1c23680ed09232b348cc8ada88db0d7c0768adc88cb001408b808b08ca11b423587590eb6451c35891d10d3212065b3841b0c2a2fb2236c0050116045c23282b3228e11b48e8846b0eb61ac43838b67173e1c845dc446d800a045c23283230f5a4a9c9b580cf03720a3c0b7846b0eb61ac43838b67175619c427a4465864606c42358759254e10fe3ad86b10e0e1d648a391d1087e164c66d443f86be03b464b441b8e0e2d9c5d643b7817e0c5c1b8408b8116001411b83b7077e106c15c89e28837) (ReplayFast.packedGroup 6 0x2e9c3908bbe85130ffc0874191875a064434b87590eb6451c35887df0e0e2bec30a8ada83232c8461e8cfd0ce20bf40a3925d190e18a45c086af0d6a1ac48a387ad04ea1b6c3ad919b22f24ccc23480df03ea0ffc0c8909c804700140118289066a10c423487590f5a107c261c67b13f5107e9a88a1d1d46290a19aca2b14f205944fb4289800a008c19a85df00220a241d6843110fe11a42de875b080e05945788adf16622bfc06185b305fe1da41a29068880f333ca078b24875b0eb45974289880e10c49a884690eb21eb414484159c963a8c55c4289993e302c1448ae8880f009c1fec6970eb2451c3d68b4b0fbe2bb2013cccb06b22c82011c00500460cd401343f79aca0e6c5f1433587ee169c21884690eb21d6c8a386b12296190c5b38335273a2f8a1fbc3f7086211a43ac875b0f5a1ac48a58b6707fa392c7518a9e87fb2d9c2188aad17c22e6444e831f269a48c43b78081017216b420a43f787c61a5c3ac875b228e1ac43ef8b6715610f8e2788d60878f10dc1f14023800a008c013c027059f29f4024ca2f02ca27ea013c02713e627944fb842b0b5e4322013c31f091229ec53c8a51144e20d421890c927761d6c2d480b722961c6c1fb4023800a009c0118b31165e012457f887f08d20be456f82cf0eb50eb66248d6302cb0c6c2444023800a009c23587590eb6451c358870702ca10c40118d01273a3082011c46b0eb61ac438382f900460c6c2448c8b059e35920b2cc951ada342417f828f0acd009e013816508d21a5c31041658eb21d6c3d686b122961c1c1d683c71d462aec56481650e610f1e57b8b2302ca2b5a1d6cafb165a059456d42cf851e1da2013c31f091211ac2b28c050eb21d6c2d484c7228e1ac48a5919b0e0e02dc05c80bd059e16ac013871b1296105467f42cf8d6218a467e8d6102cb0a3c3c7402799122404039401585d20c4ca0b87d523661c4c3d6914b07fa4c22002c015000a18e400a82cf004e14741d6802702ca14742619402875b0c4c1888b1484f30b1422e867d0205059600280150c7200140b280150a3a009c0d8830503ae14540ad85930c162f1413c82e31e6a31e213cccbb16264ad46a34015802a009c28e82790c1605940028593075a1a1c5e98b1505ca36c43068cbc875b009c28e83c70c16101c55483ad15c9101e013851d0d4e107a1e3cbcf05ca16e200ac0270a3a09e40b28015000a15ac1e384610c16101c2e685d30dde130c00b85b88c170c341888ae48b732c4465c8579862236c22b5c3130ad60ba442a82171b6232e22b5cd4319761a9c5894279800a09e4376816484f314740b28015004e00140ad83a709860f1c189856b02fe14741898165004e0014588871f0e224a947fa8c77042609e45bb456b979e21545e8451d802a009c5798005004e005428e81650e1a18e43848cee8a3b00540138af3002a009c6758431099a001400a802719d605941d38cef0e3e1d6441a44cda81e326a252c2e7062212949d0442d8d761b3a1f4cb150da61ce21e3ccef162a0c442dc43ad85ca031a0c5c57915e505960878015821a005400280270ce612dc08b816514d619e463d416588d61d643ad91470d62046c0c291d102bf313c3838a3e823727bc3838ad280db4cd42928164802b005400280270646045c0c5806d05fa46ec23587590f5a057c08d821682bf009c0028117002a0c8c086818b08d61d643d6806d05fa46ec0a3809502374a9c06781b9023501b630581dd07d211ac3ac875b228e1eb48a5806d042e057c8e89179266632ec4928cb9085a4fdc218857b075a1332036c46b0eb6452c3ac87ad228e0c8c086860b0c5a07741f4825b028e18bc1e3809501e20c7c953919b22f24ccc3b781a7016e02e429c8535075a16a4385851d00da350a28ec56b05e618fc382851d02321dda305c323021a06c42358759254e184c10b415f979e057c5d84015821a00521e3cd31161634bc4c38bc9085a20d200ac027000a045c0c5867107d211ac3ac875b228e1eb48a5860b002a085c8e89179266632ec4928a3f19720eb493c84310af6133210bcb1102be2b9200ac67108d61d6c8a586b10eb2085c3ad8759051e4dac00a8b12842f0f1c534821714cd0f1e38383c715a518be3ad914b0eb22f445548bcf0c7a4dac1478ba28c2703b42cc809595a60254588460b804e0014698860b161634bc31e936b051e31c22d1c2e70b45178e3e68a148b4f1e846b645a3861a005a27ac6e9112a12a42a8867c89db0a6c8dd44918a9240aa1e3c34526d50aa65588ab30c7a2a82126ca9b05722a2a0e6c32723f5059633884f5039a046e338872109ea05bc0b282a6804f009c23540d79cfe022e1728aa0804f009c08d80d70dc6001404586390eca1a3c2cd92e1049a0de41548e6905ca4a2c56f437986f21e1c9028e7e86f32a8c15c8aee849b1d6c8a5830504aa459428a93431e6a2b72045c7650d1e1d6c8a5808b08c2101c36b85cd0ba6198c3778379048705541868e7f05ca17720aacaa3267e2bba045c7590f5a1d94347859b25c2090c3ad914b0116184c0aa424389222b7a0aac59b06f205543cb864881171d94347859b25c2164c1e286c8804f11ac013808b01ae1b8c0028243096a2bf2121c75b22961d3c552830522ca145431f82ef1e6a2b3a013c0050116035c08d8027106a2bea013cae115f6)) (q (ReplayFast.packedGroup 6 0x427404c8222842b11c410a4275973230fc1cd8a2684df0e145ea424b84964ebc045424b8116008c002824b04de10943a485b507fa0c4ca008aee84df092c21284690eca1a3c18987490b5e0ff4137815b28022cb436a8ac9058e1a345bd426f88d21d9434783130f9a0ccc17489f8849711c41e28214849308f43c38ccb0daa2d7211ecd610daa2e0a10ac3130f9a0ccc1748a7a8117008c00282150d9a08f421287490b5e0ff456d86c701164fe211ec6cd062608f425a86c7146a220c5d3423d990e10c40bf846905ca1d643b28ba70d1e164c19b8ad704ea2fe210ac023000a085421284690eca1a3c95283fd282e2b7211bc2e3042604948cf82bd0475085618993a908d64434263875b0eca452c34792a51202322417488550f0e18fc10a91608453004c60f42238b2e0f0a10cca9f05722b220decb9916ce289a0cdc4250f65064660591d1158505265fc884b144d03ce4f9870715ad03662d9856e8047001401180f30292064421284690eb21d6c3d6914b084a04340cd80d915fe2f0ca07874f194e0eac68540d9821a0ff45a580d915c1066e212810d02b6164c10d83a90a2a18fc156848927e106460868af7021a06445df819b193e474435e84b522964ee20cdc10d07560ae467f419182b60b3a0a4c023000a04341ac81bd084a0ff423483b9157503ce00280230322043471c846901e605240cd8aff08d21d6c8a58bc30e9e342c060875d0d561844073419b800a38e41fe8afb07fa11a43ad914b154a1d3c57e85af0eba1a242f985730b7d05263ac87ad02b6164c1ae93f081e711a43ad914b0eb21eb46808cfd15ee03cc9a880cf0e9e327c0b08cff26d605241554191800a064471c84690eb21eb41ac819b037b2bdc60c834f19e1066e1fe8abb1d462bea0c8c10d004501263a78bdf0c7a2e9a011c005004601240c8841f000a0efc0cd842508d21d643ad87ad229606f431b929f0bfa13c433d41bd884a1054111419b877e4d1c1ed41918322066c0de86970eb21d6c8a386b104521f7c12441bd9a022bdc5df8b6707361abc3588cff0f5a1d6c3b784690b5210840f1419b8b26066c34b87590eb610b40de85990d3d066e6808af70566451c2cc91d1193d064633984b70336064434b875b074606bc35883ac832306449a383f683234d1c25b819108d606be3ad8631046d066e25b81b10a1e164c15d819b0d2e10942fb8772833735942bf8b228093008c0028049033638e452b8a5114aa11a42d793510eb21d7451e87ad0d12472c2999349140217d42778a4a8337086453e89fb150e109424492e50cf60ab415b875b0dea092c50c81af15120bf4338814724ba28ec0cd8125273208f2125d2e50eb219ec1af826f00262a2210cc219049610941fe846913ee278c3ad9351229627a43a789f905fa19c40a3925d224e279c27d89e084970c8c4f98a79035e1a9c18f8a7b14860da417e86710a660814103816f0372047210cc3230362086421283fd13ee4d444f480ed06be279c0098772843314bc4f940498046012408740f399fa2bdc5df93510b32327a024c0490d2e10943ad86b116ce03cc10c86370b262ad4240846684331d6c3588b67229608641aa841b17da125c233421985f245ac21f8b3081e71a5c3ad86b116ce1d643d683fd169603cc55184b3044e0bdc14781470ed619c455940f385f245ac2364049800a07740248d63086221fc234840719161d6c11380ed05ee1ac412584808093001402482fd0ce2164c8dd934f0e0e2d9c84e8bdf174e4d441478bb48093077402483e3086211a43ad86b116ce2ab40798be080930c8c0d88049004e10c423493510eb24a9c574404985f203b423587590eb616648b585188047001401182190091130e52382b914190f6e53d82b91421012620f83db0092109494f84690eb21eb426184f187fa2d2c4f4441f94ae29441fe89ea80930f6c21284690eb21d6c3d6914b009210565a583fd13f227a43a7850f13c50ff618f848887b727cc53e8a27069e29b210cc023000a08b410c435995fe30840b28d00845b4d1c087421984320f6c1ac8697084a1d6c2de86b1229605943838b3106aa2bfc1168ade86b3333c1ac8b2487b70f6c34b875b0d6206f4383848902ca0c2c61084d318010f6e680850f07ed086610c86970eb21d6c8a387ad0d621f7c5a5870716ce06f45778acd154608b457041bd8d622d9c1d68afd154a06f43de43ad8ce6143c0a384b28433064410c833595ee0b3e1ac8c9e84330b3c235875b0d621c1c5b382190eb61ac43ac914723a2466c2a78ccc859f11a43ad86b10e0e2d9c167821984322ab2167c4690eb2451c8e882cf1815086617c8b2304322b5a167c4690eb21eb490491470a1906460c8846a8513189414382850a0a13f405641918eb21d6c358870716ce064467f8bbf18c606f6149878e832319cc28781851559008e0028023066a0b3c21884690eb21eb40c88e4b1d4627920c8c4690eb21eb40de4023804600140c88289086221fc23487590eb61ac41d685bd080e059429083ff0c850eb63d6843126a2105464f872118a50a261d683fd19962c8467e91d10d7a1ac439086288323064421884690eb61ac45b3828907b6107c610816515fd107e31b83ff09010f6e68083ff17c50a260c8843108d21d643d6887f0512392c2d78ea307b6185455b42898512) (q (ReplayFast.packedGroup 6 0x8a204dc15d0a9609e497e406f80460124086801d000a2efc15c8cff08be0c2433183f5112a46042578cf115ee11ac19a87590c46451c8e78c188093043c011801d000a19ac024842508d21d6c3ae86b10d5601bc06880110276026c0619061268e10da09dc425018206448308419086d03462c282fd084a11a43ad86b10cd64a7c92e91270292034409d41498966278c34c84fb13cd04ee21284690eba1aac060816501d207a44ff8061144101be21284690eb6452c03781af0986503c4f1874f13f101be335806f052e10142e28e2709be150c226406f884a11a43ad914b0d621d643a2914700de152c1ba85a902760874060936f07f60ebc102828120cd04ee15f846514e501be21284690eb6452c10e816503d21caa024c04908d61d640d7914713e6474452140498cd601242c2846b0eb601bc35881bd01a3152c3c840498cd60c940248297093e1714161837504ea0a240378176809311ac3ad86b1229601242328a7a80df1d643ad91470d620342011c06f078a008a013c3150c75008e011806f004e043a06ac6c50ee1009e086801d1c7e009c00e832505fe134c3358e1b05363a5c09d80c30e42035209dc0050022109408ac43720c103560028011084a11a43ae86ab0eb2451c06a8741157203048289045030603a206ac005084a11a43ad914b02ca27a4577927925ae15cc09e813b048a0d9c1e34027803a38fc00e8005004d022e3328742809b10849ae4027864a134c335802701aa10741fa804d087a151c3814027811610c4013408b811611a4a07875b13e62b0c59082251645022e6058cbf0db22ba2037c023003a0014037808b066a38fc21284690eba1aac3ac9147060a117408180991bf603ce3dc8c028117022c21284690eb61ac4079940f0f7903ce6268707147901be0a4810d0046001400e806f01e5026e4f48707159901be21284690eba1aac3ad86b105f20c943358e1b032207c40378773083a035421e87030cb6151c1be406f884a11a43ae86ab03221bac1ce866b0eb6452c35887590dfa1cdc19282350ef618fc28b851b00de088c1a48e9709e60ec41b589ed0e0e2b42037c0130aea2b344f380c30b664b3c0508b4104d6026c0378114832310940b2940f033628740518bee81e7043423587590eb6451c358819101a303448e780f28047008c1e281e3021d08a660f816515f9078e01184a10039008e01181499c7e0072045d34f0115039e0da80ba804700740028023021a052418281e30676171421284690eba1aac3ac87371c4e199c29980d3020602640cd80e715fa2bd4315839d07620fcc1f88f510e75078e1bb815d884a11a43ad914b0d4605945f882291839052660c8af708d618043ac4023803a001401181e3029205720f1c42508d21d74355875b0d621ef40b2819b17e2028c50f415d83c61094234875b0d62088c17c84690eb619ac92e815d0a461dca0aed14b0d6208d43bd80130ae6279c07f92d701320572111c9f70e0e2b6a0f1c42508d21d74355819b02ca026417c866b24ba0ffc21284690eb6452c39587c324f24b5c2b9815da3de0f1a011c02308d5052617c849e80471d643ad91470d62022c07982f9093e008c2188149239e0346536870718f9022e528870718c5008e3148a78803b022c00e8023000a03441e2859b02ba109424493a105c62b7a0aec45319150346045801d004600140ae80d103c6109423487590eb61d948a3914b0d1e4fb455a8355044e0cdc1098a9d052238020f1cbe305ca171c00b84a31ac503460028023003a022c0ae81e3084a11a43ac875b0eca451c8a5868f27da088c55a835501a22a744fe8d7d09e9088e55a83851595078e0ae8be31916171c0f182e525c2005c3898d6322961d3c1d58d6483c70b94620850b0bca005c6b284b51ac505760ae842508d21d643b291470d1e4fb40f180a702b62b2c3468a9c83c7056c0ae842508d21d648a393ed0eca1a3c56f855b25c105760f18453078a322a053c291026645640ae81b3014e059c98341e382b6142a045c005004600740f1808b084a11a43ac875b228e1ac49f68642811729f45f183f701162d9c358875b08d210c43a1866d1ac5022e53e8b670d661bdc1738c8b0116373c05182b7047607045c98d4c842b12ec23441e383c608549d7842508d21d648a393ed13f61094234875b0eb2451c9f6822305fe2cc48b58aca84470c3c23d89fa842b29f42528b2483c7078c21284690eb2451c9f686ca83c7322c33c8a7c8117322c16a8a7c803b008c00e842508d21d6c8a587490b6a16bc1fe824b0116078c10a82230e9e2bbc7348aec844710943a485b507fa2a8a10ac023003a109423487650d1e1df40458023049600740f184250e9216bc1fe82151cd22ac210ac4a3062617720f1c42508d21d94347877d03c60aec21284690eca1a3c3a485af0bc5078e21284690eca1a3c50b928a803b092c0458023000a078c00e84710efa2ed43c38be11cd217ac84e8748803b11c43be8bb5003a28420f1c08b004600141e28313042a09bc15987110e261c5c3d686b10e1e4c2423485a9084210c40f1888304450ace15984310f9a29e415dc66d0e850ace189874908d216a43ad86b1037a04ac3e68a110d26280a137c215058e09bc38887130e2e1eb4358870f261211a42d4842108620acc0f1c1e314f10ace1ec8223a27a) (ReplayFast.packedGroup 6 0x35c087415d96264fb46764155a7da059460a413b99d64fb4588412f98be4fb408d40d7800a007400a80d7025e0a3c11382f70d2e1d6c09d876b13de19ac8dd814982ca288a09dcb130cd646ec0b28c32825f001400e801501ae1a5c3ad86b102360594038806f8cd6152c03740d79a72298c00c8c7305ee0a3c113876b0eb620d42348d37084219a42e284c88033035c3834015800a007400a8d3b0d2e1d648a38019029233ba00cc10d0031005600c8015003a04bc09d8e6902aa10941fe87490b5e2c420aac015003204ec734812f003a001469b817f05ca4ebc5e5413b825e007400284b50276109434b87490eca16bc34792a518ed04ee6398d3705c605fa00ac01d000a04ec00a8d3b0d2e1d648a38149a7da2c5200ac13b00320074002801502920c4c00e800502aa10941fe9401162505561898d39161a0ba46d884a319690526002801d02920ff434b8ad30eca1a3c95241498d9a31ca00ac313002a10943a485af2802350a00acd39002a34da09dc01d027633bc6a3801d029231ec00c8005003a34ec34b875b2296109458a873d0912089c14782ad1c0645820a4c005003a34ec0a480131a890526339801905f6001400e8d3b084a2c5439e8165052e46ec61a413b803204be00e800500460ff40868af2816b2c4c0098b10804704346734019816a0074002813b0032298c53584250d2e0c4c3a487650b5e16d43478a67147e4b843368a311cbe008a00cc005003a02d409d84a5003234ec189812f05aa34dc15d8c72827711f409d8a6314d610949fc413b894a04a400ccb15084a0062094c4a51619035e358875b08d203462178d0e816b02d400e80d1027619b434b80d70eb21d6c8a386b10e0e1d0c094413b8d2e035c3ac875b228e1eb43588707025204ec5798b1516260bdc0a48b4b15c9052614983e082771a5c3ac91470fbe059467784b7186904a608d87df18f5034609480b5003a034409d8671028e0522094c0b5003a04ec094814987d20ff410b4129803a034406b8129028d04ee67783fd031504a611386970eb619d417b828f0ed607e41fe8b1281af29ac1fe89ee81a31a5c3ad86b10eb2451c04a87df14d61c1c63d40b5800a007469d8a6319ce001400e8b0d016a34dc06893471a71034633980d118e6051c17b829d0c0a32d41658e0f23a1034618f870701461abca048185025102d618f843126a221fc2c39231196a02d463940a785c60cba04dc0a31f7d023617c8e1a810f087c013408387ea152c99e8623087a14a4225856280e70bf42fc843d010501be97e879110e900be0d4820d0391008e181859708de0a4c11385290a4a37a403185e8803b001400e802300e600bc0378471010e109434b87590eb6451c8a593ed011a029c04d854b1c4e0de2053c66700ae400401c85c10a8e196418592e101ae2b3204dcab3070a17ea046c6670c6e0ba43c381550b8a0dd48f28218810f021c04684190a962f8471382e51cfe3332046c54125c202348008ba7070a2fe2046cbe1070a30fa043c787010e152c71382b91769021e1748541066501be01780730046007400284711c7e199c1bb806f010e10942348759228e1cdc9f68ac115920e743c38ab9244214cc4088abc810f30fc0438ac280df0ddc187868d25c201bc212816508d202341f6879515350236970837727662a6c0538adc80df0c3c970868d06ee179c9d9823d191100be039806f0612117c011801d000a00bc21284690eb21d743b291470dfa1a2434793ed01360344046813b15460e143318ab90c8a21bc1ba413b803a01cc0378115861203ce22f83f50cc6460429481750a8e0472068c30908be2ac417283851cfe2b1c0418aec81370074039837700dd00be184845f06ee026c01782e5002e150421d808387ea198c3118529230100be21884690eb61ccc07d8bd5113a2ab418893a32462020c05c802f0a2a0dca04dcbdf16420b941888db1282a332c1078213187a108c5c0406f80460074002806f0136034421284690eb21d6c3b2914722961a3c9f6874f070a090c5968ac9082e084c211824c81a30b940688431002e0c4499f8b2281a30ae46b0409b80de01cc0118005213a026c23487590eb6451c8a593ed078a0aa204dcbe117be13ac556406f8136008c039801d084a11a43ac914727da1d6c8a5806f1c7e0f14398406f884a11a43ac914727da1d9434786fd061e1a34970806f002e21541578a9b15ba029c7fc8aee80df10942348759228e4fb40378b2c813701cc011801d000a11c404d8e3f187e150442a8c3c81370c3c34692e101a2321c04d824881a30c3c218885516461ae46a5409b9702029c643408d861a140c73f408b8cc61782039c08d004501be2128469061e201a024c36f06da01ca011c02327ea0122011c01d0092008c037808b003a00143358425064a12843028011022a030c060815480df0124011801d01160074002810d094211ac3ac875b228e1ac48a5806f23a233343a78bb480df27cc5b38aac809301bc0118049021a0074002809b0612117c33191810a5200dc0ce86630612117c3228573230214a41fa842508d21d7434480d10a960dd431185a90ada00cc26a82a508ea43ec2f9818116c903461fa8663084a11a43ac9147006a151c0ba8011054a37e4079409b80de008c024810d084a007434187b502ca026c713854b0eea))))) (q (q (q (ReplayFast.packedGroup 6 0xbe00e802f112a4d142cf858d0a4a00c427f815c805f0bac00e8663007218b40178c43164e07bc66840399a0e311c107815e805f0bac00e802f15d604a457c402f803a11540c581551941007601c801d0ce20bf41908347253e116c036401d8072043400e8ba917362abc50980bb0e0d0076086802f17f628dc56c801d18e900f68a391cf18fd00be33882fd021a0bac01e812508b6013c99a86450a2a15cc02980a304821be437d86e106722d9c0178c2e80a728a454189f5041a034201ec67105fa49740868b4d152e061c3579147239e2de201cc10f007a2f04632805716c6049401c83ab006e0aaca08830913fa19f47e485450a92070c08e8551095500f601c805300be2fa402b803d06262ea417182ab01ae2aba01ec66d064e4f6407b85250a5212641628063242200f202fc10f05ca00e40298057075600dc155939f0276017c07e80d71921017e06b8b8a807300e4632805f14a62f0402b8b63024a306c10681a905d60254674405f80722f0402b8c1b022a341c5b1820d15f205f4679403980ae017c01c80c302fe2e6c5f4831d02ed05fe061805f00ae04bc01c81bd035e05fa0decc91146e0c4c8ad8c7482ff029c1c2817e835f1c4c37a86df0d6204bc0c3812527b2145411b919f014606a4514417797522e6c59e8a130422144a097c213041e2d32061c4b500bd02065fd80fd1699017e02f810e809f198c1fa8019009d017e02b82ab006e045402f808117522e6c55782e3025d020609d82e501860204388413b952e03f456c4081a28e45e404080fd023304ec5fd4081969a02145bc405f988e2fa40d78b2a80af015c0b08205092211cc2a282c50d01015e087803700be0a642828d8d00ad017e0de805f18362be403dc05d19e5017e0de805f158a2abc19e8b1680bf06f4189807b1736235c5fd8c4305ca4a9438887131ca60f9c8a387ad0dea02f405c8c3922f21dbc29a853902ee16ac09389fd1852026421982410dce15dc02f85b680f7071c01b805d17ae03c432581a9041e0b941c2828b241e394c1f387110e260464040807b03ea14ec29b80b90f5a1b7c3b785ab0276049c8cf907120d614540cb84a920f227f41eb85ed20ed071e5f2820f02fa353a0dec1c7037a2caa0e3c115021d06f60878115188e2fa40d7cd07056a354a0cec31d03f5066e21392ac832342fc8499070831730345fd84551885061e5ba8b67140904be0978bd6830b10a42158d228303049454b4083865a0a940418c8482ff0c4c623417780fa01ec61c4165a50e2cac6d88cd482bf4a1c5958cd51922458c053415d854a00dc0d2415586220b8c1998711228e04bc8e88cc0810730ec6648bdd00222c7c71680828293496414640378612117c98b803680e301c456c413b9922017463f412f8726030a094d33b0e22030a08dc2cb05a608ac01e40f38cc60dd401984d5226d00ce1fa8375267a10f401940d786020cca069d209198103460be8a6e81771abc8a3923e809f0fd4331844f006a14a405d804e803b007463f407187ea198c03880d30baa035a061d38506660c3c56240bb8176494a05ac2bd03f90286108833081373a4c041409580ea071c5b34083861e087c139838480e74b0495240538cc6020a011d157048100761cf8b66802f3eac27c83ee802b0af42d4836303f9004e04d8706800b008c00283dd0029001600280170026007434b87590eca451c347842501e6030c0ae913b0f0e2b92002c017002600740028d3919ce03443c48cb4802f005c011885b0029005e009801d000a014c00b807280a7043400e801300a6001404a80178d2e1d648a3842502ba04ec07982e90c16005a04accb514c634dc2d18ce680a7001400e8015002601cc34b875d0d121aac3ad914b0d621d643a286fd084a00440618095281e2c4c4f78b1105ea3b7c8b085b3014215ec13583fb0bea03a426880530722061c963409581861a5c3ad914b0d6232ec5728a3f0f3605945a08515180e45dc5d881c30cd64142039ccb51a6e10c4a078b0c8047008c0098015003a001400880730612117c08680b50cc2025421280c320c2162482d40b5803a004c0028095084a04a405a860b18124b845728b110e22087c37e8ff8816b2bcc64d886b19d5025665a8b0d18e6339c05f82e307cd01ce0098005003a08b40398425012a046c05a9413147e21fc65c411ba81e313a05ac0a3147e21ac533407380e6298a011c0b50026001400e8023084a04a408680f30c16046a061c0c301822b92094cc4f281e2b4a08dc42505c64e82079c4cd15e5008e69c8cb5161a31cc17780bf07ce008a05ac013003a001405a84250d2e1d6c358811b281e057a05acd39196a298c58683b718e501c633183f50652006623b80708027004c1e280188027004c00c830901e60052009c015003a0014094812f084a1a5c3ac914702ba004c2e2866706ea05545698abf15e60bbc10a401382ba04ec05a801327da317a097cd3919ce2c34174831101a24e82094c10d003102d605a8ad281af173c05d804f0b4101ce639887f1a6d006606b8019021e005433281468033035c00a801d000a006453189ef146230245268073029101c62a3817480330074002801900e21a5c3ac875b228e1ac4383812e80e304a4673401981ae005400e800500e64a7c04a80190d2e05943ad86b100e1006600c8c7281af) (ReplayFast.packedGroup 6 0xc12743bf843e028c11d43b9831247cc15643b1831a0ae404280d2875b0aec042835083df005c0d18eeb03dd0eae15a81e28753067c8e781cc800b00146fe4023800a008a00ec00500390e8e0028b1e872700149bb4387800a3c6a1bec0051ba50de60028e5486ef00146644373800a228a1b7c00517350da60028ac486c700146224361800a235a1afc0051acd0d760028d3e86b300145404357800a34b21aac0051a790d460028c0c86930014522433d800a315219dc005196d0cde0028cac866b00146504331800a3342194c00519a50c760028cd4861300145ee4307800a3522181c0051a350c060028a7685ff001469a42fb800a33ea175c0051ab90b560028d5e859f001458242c7800a27d215fc005161d0aee0028aea8573001456c42b3800a2be2156c005164d0aa60028ce885230014670428d800a2ea2145c00518e90a260028c8484eb00146324273800a3232137c005191d097e0028c9084bb00145db4255800a2f9a126c005155d092e0028bd6849300145e64245800a2f02121c00517c909060028b7e847b00145aa4237800a2d3211ac005167908ce0028a96845b00145b1422b800a2e22114c005142508960028a5284470014541421d800a296a10cc0050fdd085e0028a64842b001451b420f800a29fa0fdc005171507e60028a0483e300145ba41ef800a2db20f4c005170d078e0028d5083c3001453741db800a33020e6c00519e507260028b78838f001461741bd800a28a20d7c005187506860028c38833f001460d4199800a310a0c8c005162d06360028c7e831700146a74189800a2ca20c3c0051a4906160028d0683030014595417f800a35020bec0051ad505e60028d6882ef00146234165800a2fa20afc0051a4d05760028d1482ab00144b8413b800a344209cc0051a4504be0028c6a825300146144127800a2f1a08ec311017e4ad48e882af2231046629592d8822b001468241138c6618d4018411185824a12085c4ab0382070c7e44033800a00ca022c305008a0742080cd85006103fe0028d5281fb4c3c32740f7887a111c8f7823307bd03ce2e08f1081af15746b84081862a020200cc47f0031034e0028bfa81a30b3439340cf85d6049498c40c7841e12f2061c667267901de3b7919b019e16a403b40bb9b7a480a050c227039a000c12840179f56005c27c848f0925026e04d81891d95026e86d818d1f250256763876726da436a045c2f709d901c617b80708107097c0fe40818352083498d407ba39e1af4358810106ad01ce3b582cb0c0901c614d8e1a80db03c405f8351021607940f0931c80c70c441c3405f8cce1714713861f0a86151c0894057890a486c257856280834c848498562807b064483884e920ca3baa01ac2b723d900ce557818115b1008e0c281791ab5007600e93af004500be16681b50331008e00e83ff003a164c011802f18363194650803314a60074296821f062a0c1c01a8d070c5a028c17680ef23da03fc09186af2382074a01ac7bb003900ce00e825506ee340c01a8af8805f008c00e802f0a5a4f6462a8c8d00be32443538ad8805f0074363801d08b6163c2b980410cc6008c6e2802f007a4b8438887130f5a1bd4019823f14fe4cec541403381a63352017c52d13fa12a40ea809900ad008e0118af9004600cc0178313007a018c51b87cd0e2204e463f4063862600f418992e10e221eb490482d514dd00be0118ac5061e00bc0388c90805f008c019802f00bf022c00e4033803a14b44fe83770c8e2b640ea8099273e015a011c0231836043c00e83770065008e02f810f0c960c4400e852d13fa191c0ea80990ae6048c011811880bf0c44087801d0a5a27f41bb864703aa026464880578ae6048c011c2e300460cca01eca2905aa2fea017c2d51505007600e8721005d00d63538d06806701ec683402fa7ea00760179347005e00cc557801d176e2ea45f2803508aa2fa2019c02f268e00ca01cd249233500ce01c802f05fa19c400e810d08b619142b98035006628dc56c91a118e900ce019803d047e1bcc37d9147067247445b38b0e80672a0c0199175047d00d6338845b266a149417e8645006a16140ed81a10a8e0a9c223875709fe138c21b819f110a0d841ef403d93ea115453f4039805e007462a8cb715d60bf4338810d148a028c5b386af0d66451c37b845b266a19142928573006a4cbc5af8cc1239e124460640378d621c1a017c02f021d00ce5418b671a8100be25a8309005e00dc5f2801d176e2ea45e08aaf00e600cc5f44037805e00745f28bb717522f0455780f100e621ac5f4860d010500be00e82a5006e0c24017803d00ae00cc9758309054a00e4019c6630a9600cc1ba805389c6081201ec02f003a0a9401b803d00ae03c40298c1b16c60834a08405782762be2029c0fd025e020404d8b5e807b00bc00e8c6516aa2fec56c8dc505ca028401e8710809f004482d402f803a0c24017804f00a632446328c5509ca2b62029c01d061200dc152802f009e00e6175805300720bac029805715d6031c57c405785d611549778ca11256394c1f38333022202f405c87111982451c3d685350a7245e43b7807d075e16ac093923520fd014e0b28d06809f0a9407940399a062c9c95a8cd0805f0074152802f18ca31545fd8ad905ca06a41c2820f0e223a4c12e808518fd)) (q (ReplayFast.packedGroup 6 0xe411582f7017e0c5c1a391bb1c360b2c1b18379225e05f49e1903f23a2489c35f87010ade16c4025835e80730074194829b011601c41b1810d02fa0d648e886bd0d6200e41af85b11e62078a01cc01d0a0a00e46b882548073007409640258066007408a8329017e01bc0128041009a0a7c03183630daa00e2031c01d0c72030c1ba81e305d60044207818706d6414a026c30d003a08ac02682eb0d421afc8a387010e22018c108821306c638fc12a4063817e0c3400e8063065e0d8c1578026809b007411586d706c601d40f14041803a0ca408a804102f9012e0c3836700c2038c03f80990099010605f801d08ae0474723814b0a66079c1028362804b0074194835f004a1a9c0be4025803a0d7c19480bf022a0c3402081dd1c7e1b5c1ba806304aa0bac2d481e3042647442159395019209a436086bf08720ef415e86ab0e021d2c074826b07f6066c012836d0096031403e80668083007408a804105ce0f141ac40758422029a020c01d022a00741b18329061a0102037c01d022a09bc1718579065100d612f86a704e500ce019801d022a0ca401a835f0cce05f495a8ea705ce0b8c17583591e6a09ba01ac033006900e61d58254806b007408a83290bce19d401a8363061a00e4020c76d03c500e600e82e705c60d641e2826e806b15e41728e3f05ad00ce33586710ce605f419486a706bd008618b80f10e0a069c9174009a40e0cd2001c075001201bc08680fd0b96143c00182b905120a340608038800703f403a85cb0b9202c416280b3231a0a5c287810d072601bc01080030012010401a824d006647b415e82b703960afa01ac5cb014207ec0b282d5024a00d2050c5cb0b520c7c0518707280e1abc1208309060e451c3d680a1024a45e432983af20fd010633982970a1e172c2d48223058e08a40fc8301063e049406087df0d861edc329853309c20104140903881fb0434037800300ea16a400480fd042a0ae412f876f0f62452c8fc809081fb0434037800300ea16a407e8217057e05fc430835481fb0434001806f01fa04ac31e820f02f247e415640fd80060bbc086806f00ea16a43cf87a50f521eb437b8339027e060415682c70afa028c07e413f8ede1c1c111412b8e9e18f41214091851a1d3c145402180420a541918347058a11ca010c29502c24d242aa81a280070074001822b02c204341ac800904de01d40c4922d02fa10142eb835f05d610ac0608012800700740868359001209bc03a80a302560244001816d04ee0084050825505f206c413e40a182f606ec9909093221602847e281c3204d04ae004801d04de01d40958277027e09540928f7700c2061a09fc2f9234d04ae00e8091812217bc12a4091803a04341ac8189040a01bc299813f02f901e624183530306054a03ac079003a024414a8009021a0d140c4835906ea05f4095825500ea14cc09fcf17025b2d9c1ae4075803a08ac1378255024a01041ae818700ea01847aa412b86820c8c0ca40fb80c201fa048c12d012203ec31b8009027e04ac15c413f80f20a5c048812d0c6e0ee48f9817923f2090c1cd8354825b01e41a28374806b00d4a03409180f204b40868375044600240868215052a07e41938297041e0244114812505de0b1c0f082170a3e22842998148812304340d88091058d04b61a28079803a043403c86730cd604b409f8359058e088c10782ef26d615f43cf9160827f01e4339866b025a007409f817d23e605e209fc01d00f219cc335812d07724dac9c8412d803a0434004826f05720854095c25f23f2014a03cc079064e0d1c16292bc80730ae410a828b04be00e45b3407980120c9c0868559091a0d1c17e82c3050e02dc03c80b3050a0584095854b027e04b48eb8052827f0954114824d051a059418f83708217042c7ea412d910a4c84849927b014212fc0c381270a3e04ea095c0b703f208f411987070d5e451c8cd806f03f502ce19392f681434304878818f1f39025e115823503f20e6c0f8407983fe48e2029c26f051a08541cd828a801303b417b828f021a051c00e805301320024245812b00f20024245816f01661c6a004c0090502025c004816100a6026400e8147021a0a3c17b80ed00f307fc03c8573253a15541f5819c80f305840b6822704a22134050400980a6051c147822705ee03b41938ec1025a04fc03c87610012094432a86730aaa176c0d18479028901e61938ec1044e1744209840b00f215540f784b91ffd04fe02980b3025b136c2ec912d2425014e09f812d09b6014a096c2f7044e04fc14782530ada3cf4193812d25ee056a09fc2f7051e093c245871b02da05bc010827b03fe02ce113828f225a0bdc193813f225a0c9c9aa921301661a6a0cec22b1c3a07e204bc28f225a0bdc19393550efe05bc0ad80970ced056e1138327027f093c1298f3d0042164409f4149840a010484a8ff3075e48d484640e7864e0522031c6d706ea0bac2d48063055e0b9c172826906b209540ad8328814f0c441b18085239e0ad4360914704aa1b9438880a7245609bc15882e105ce067411781f706b205f4299837901ea46c4853834301cd0f6627e850102250c660af812706321c1417c8e1e82630b940988332878f067c1b1836906a20ba42bc437d86fa067c18d82b2878710cc9e942d7803a0952070cf7320aa038480c424f85ae) (ReplayFast.packedGroup 6 0x6a40138349062a00741ac81130c560c9411191d10d7a1b0433f86e503c2021429e80831e6100562f3801480a3009c1a48051041e0b1c353822300be38fc0de405f80a200560138015058d0146032802700a20b1c1c9801d06b218ac1a48215043e0bbc02f81bd062a018c03691d103f21af435f82a10cfe1c0413281ed1ff9018e1a482c700a24744980808680bf009c1a482c7062e01441918215043e474435f870104ca052c8f54027803a009c1ac403da39e0782013c003037a0b1c013820f00f20782013c3210ce6181410a850f04520a5c00182c7037a078401e802703f100f618d8085239e1b043728505045206a40d1814b03fa017c29e8222804f0494106803c802b0c6c107834900a21a9c11183250cd6078404291cf0d821afc3728701002a07e4038821501160d341048300802b0d240ee80630ade00540134079a39e1afc38086c10dca1af48a5805d0446021418d81dd0c7a085408780790cd612840388301069201440fc9331004e018c29980b480f3030408784a100e20d2406c81f880a30d2405f82c6808f01e4028804682030224080412985f24972093c45d0e31039e33587568187196406185bb0c39037e01286730069036e729818081730e8405c40a18fc6469a019c0a1033100a601993fb01de00cc2ae80db256600a401580df2091036e91a92b31f1a036c3038f631b16362426b8381001e48d4073840d08b6062c156835506be021428f81990072090a073cf7b1ec646fc7c7820503ea066206dcf7b1ee23d8c7c882630252062c1568331010a039c0cc40338aba00cc07080ef01b63e340ea81270253185c7c9412781c23d5c0e28242806703bc2ae81d50066434c30b824281b7036c83b8f75018a049c83c40db824e41e47ba80e320ea04a409390791eea03cc06d412986fe40da06dc0db20e60f5480e41278ac241f208fc22105ba46c407dc3a301c903e633a825681cb039407c81eb03ca410207ccfe903ce3fc2072d03d209607d47f5407385f20eea032c29d0ce6181417c82cd00ca143c08882cb0daa01cc0e8929d0aba189a032c4210ce60be43028067021a0c2c165829d011a143c25b859d086a019412983a3013203e476f86af0d66451c35580fb01ca466c016823281f30b1c9c9830080e7094c039858b002203e47678088823b0afc12685e506d1044e17a82f3045103f60b2839b02fd03ee16a8181273a05da037c2cd058201ba015c395005503ce1cb802a81df10cc01540e3872200aa070c38f005503761c6802a819b0e2c01540c9871200aa062c3990055019614d80648187199c079406d862a01b205ec1110d2900f60bd803c8173044c08f40b7819a05b4073404187520aca01ac041006a0ab415d8181057218f499d879e806b00d419891f3067900d61db803480830d241638215008208e411140b383620be419182de8137144422c407b9b9a0a9203bc30503ad01ce070849d01ba037c7b6406986d600aa019c5ff00663f2c0e08fe0806706fc0e1908a8027004c0199265067d018601583f9234a026a016c0610055002613a82fb0012061200bc017005700ac016829080cb04cc9ef402d80ca01a435e802d028e0cdc8e882ce805b01dc10e812f014600b4315870723e6054435786b30272145437b8073073604ea039c077043a0bb407781270a1e0be419b821f077e048c18c81d31c7e069c898812880d301dc10e86b100d21c1c0974069a2961ac40328077043a0bdc0a380251dbe1e6c04c806902720a74039406980ee01940a38337059e02fc10e85e70d4e02cc0af8117266204a4299838302ba01ec034812680cb01dc10e86730cd619c409c815f030e47cc09780650d62452c76f9279013215cc3d783370d4e0b3a032c671030e01dc10e8673027247cc097866b02be0b3c35380648167004421b802320c101de015810d052101960ab8336805700740c382e9059e0194167831100ee00ac0af801d030e0ba41d381290eda057203bc337003a061c1748579059d00ae00e818705d20b3c01580659c160c0a015c02b059e00740c3815d00ba04a4174831306661c448a387ad086a01da015c01d030e0ba416792b5066e0c4c0aa813900560ccc10e87110e3e04a402e815c805b00740c3402b85d20c4c19987110f5a4ccc8a38d9107ce1c4c8a586b11dbe1e6c93c8b41093615d4015802d017a02e403285ad0a1217c2058c39d04fd029e189813080eb0da40788005014206641778361181206bc9c287110e261a3c8a387ad2296068408380b701720a0c0bb86510a7214d40e384c11cea15a403a40a1814204341b48059033d02868f981bc811708541a482c710d6083a03fd1cf03b501f60c883692412060203ac6f10b021652037d2f3022101a6295813d0b4a4b6a033c50f0049018e1a4814d0379013617482f30489012e025827505ce0852025c2e305da0892020c349041e16c411140398362077c0888200806f01a416f4025804a00740c44033a59608fa012c033004a00741948039003a09bc086835923a200dc35e4039803a0ca405f82f7007208ac020804d02fa386c14e804b06bd013600e80bf062e474435f86c30e021edc02685a90b620d7c14e8625084203ec0c3404d803a15bc135865306c6052c8ae4041803a010414e835f065200e411580bf0097474435f86ab0786061a020c01d0652))) (q (q (ReplayFast.packedGroup 6 0x155c0f38f9e803f08c41518e9b1f06084419a401380720044009801f005a00ac0118f7c805700b40a6833b03b60e7415d83ad04fe079c7b14023802200b408783451f01007e00c801b021e051c14786c480370a2c0c683b105720e7418d810904fe1b0429e868b04be0ecc08783d300d20a2200cc021005a043c28780a30e0e1abc35991470d5603ac077818b239e0ab2009c0210072007400980330032143c08740198072034c00e836306a20edc1b4401380720044016810f00ca066407780d5051e0d441b480bf1bb24742008c00903e207241ce8039046e00442ae85570ac2003c08881d5094e047c32e81f3088e10f41e780f6802300240f881c9073a00e411b8011001e0074115866b0cce08b40f4810f078a08f402c8232802300240f881c9073a00e411b800f001207c40e4839d007208dc119827f010a473c29986c10ac6047c345852b0a4e05641d980690481003e0fd853d04fe08ca006c061246a0252005c22705b2157426c83d9022202b4262800c801300242a981d5234a044408c8559001e0c140eb82d3036a002c2a3802f08ba00c494084f7013a0f5c8de8436801700242a9800f060a075c0da81b305a6086c00581d5026a469408881190592155c299848700da1a1402184dd09b6068c04e8011053202f434d84368023009417480db0af20d440ed805d0639003e087800b8012154c0ea91a50222396c08c855905f204a4086836503ae06d400f8747250210dc04e4009801e1414008800b04da00242e18e271c7e199c061837d0ac60b2c166852b0a4e02ac90880890746139c00d80130676076c15d8377073a0eb400c401b8516063414483b105720e7400cc0690209004e0a5801d0116087c13286ff0dea0064090801300410066091819324524c62004c00f0a0a09b4008800b0012005c1ad91a500320a64012801b0042012c0ea85150c7e05443d380a30e6a0a2c981818c8037208c08c83668013004400785050012006c14c8619004a166c2b182e90a2a4d9a00dc00f0a0a002c00c808700363e5c0648f9a8013008c21a800880474abc0364019a34a09c40d2400f8022043c08c8011003a003c33a800b078a208c22e836709ee02a400c8023054a064c0b38044804743bc02790ea8033007401c802a801f0044005801901ea0c141e2882308ba04641b384f7001e157c2b081d7002e102421b83cb0b05003e08c800f02ea1f242938e16801f02a418282a5001e068c2ae811108221ab2007d2fb0232117441180f500ae003c02a816b00d611841d1843700464152035c65d0cae044429380b880af01ac90684490cad006608780118016007400c829505360a8408680731c7e1c0c073866b0066111c21e846100ae00441d184372242039403dc1970ac501ce005801905420a6c14a801f806a009200cc2f9011a007c00c92990a0a04342878067059a0c2c1918021034a215c091801700e600ec06991dd06a101ce15d853f057100ee010803b1dbe502435780bf228e076c18e83ad22f100ee01080a3086a063412f833d08a20a2200fc01f01ae01ca00fc55f1cb5006600c85610abe023417c810d0f1604640eb81a301be469409a81b302d2059c00b801f086e032c0684019811a04a401d80248017007491a800b00324c1c0d18505040a00ae12b80328033002c0158019053248d401c9235003a095c1e3406d833e06140e682a9069e0aca00cd235003237240998270803300ac0059235003a01b4957803300f6006407c407ba46a096402880f880db0a94015c00b052a0a6c1508025005600ee086803480574cc49718756801748d42b08dc9034600ec2af801d040a002c81a802b053203ec1e3402b804600aa005c1a3003a002c33a873f00f5002e0d181370c06183c087830503ae0b4c0d984090ae204041bd800a807748d400e82a105e200cc1a28256805748d400e8675133a00cc91a855f1fee232c088865f080249da00dc1bb02f60334079802b00360cb400e809f0abe19d401d9235222a444c86787e51fbe01b41d281eb038d00ee0d1861921aa42bc01d911c813f44a486d91170da248d485a401b8ab2155c88f90db222e0dfc465923520c644ac85a900d00360794931403386c600cc069409d8aae005a04dd1a51ffd00de01b809a80533bdc7c1861b00523e22045c2e305de0452043cf9521ce038c87440839f0a3e1c0648f8a80c7005c3ce806280f34b8c9409035041501b67b380cd200d018e031806d01ba038c7da406d9f5e031488740639f72446c0709112806f00dc22c405f888a110c220843d07920f443d740518d4a1cfa027c0cd1f4100f61b1839b06dd009e1b18211045500860878015804e0d2400a81bd058e008410a80bf007a083c3538223009e1aa408b8071060207e4215802d01d1013e18b9147020d00f600a81bd004212dc10a40218042009c1a48231002a06f41638323003a0d640288113041e022c1808267022e088a010c0270692087c00a81bd058e0c5c1c98323003a0d640288113045218ac10c80bf069a474401086bd0d7e1b0c379867f0e021edc0d381ad035609940a584cf040600f429981f926660a8411186690b86013a01ec21f024a033c0a7823b013e029404e85b6802b009c1a48015042a087c0288229062a00741ac862b07260b1c79686bd0079005600a820f09a60b1c1c980510452) (ReplayFast.packedGroup 5 0x6dc0dc83a105b60b1422e80f5000e040c13c803f015e07fc004807908c61e041e6809c801302dc34d840d00b5001e2a5832b0002007497e8205037248d400385310aba157c25784b126fe197432c8017088e10f41f28093086e4c4c30483a320a6021c0668f72800f4bf4162854b040a0cac9aa8001000e058c0048127021d002697e82c50a96081470d866b00f5001e162854b000e000c70d866b2662039c2b186070175001e162832b0a964d5408783c508ba09e415181410206042c01f824d046a09748a1802d1d5d0006009800b0002152c3f24001802248d400981d5234a002400380170842002c000801f021e0144182845d0206026400c800f04821adc1194019839a0aa400c819e803f4fd40a1401980a20acc21b8f1d0161003e00480110026075400391a5246a00b40418001003a009c108801f021d002e00981d5234a000400892350012008c003800f03f605dc0c2802d0422020a003d12f0f06136425680070016141a007c0010026008c0ea91a50022002400e80190cea003400740238436043a00cd2350032158c26f854d036a01dc0874019802e186400c822b039208b411b82e9069500660168f971f360324043400ba43a0a4c00540138002002400c8013021e073c1e288508033002400892350002154c2ae855f0a56149c00c8061001f07c40e48237073a003a00cd2fb02ea3a5c0b8800727ea01ba009d2ab0141000600080110012043400c801322ee154c90540138042019c17a862b0ce6143c1c982f9246a44bc97f933702e2050c0b980e7000e074428a8013034e018c1c3803b05764b2415c4019821a006401282a7011a00d200cc10d0042007400180330036006438381c9073e08ca000c2f9002248d40048065021a0b640108023044e051c14783210136157c2b08017000236b40eb843700be06cc34d83c1006e100c958402381da0d0c032802525fe4cdc0739235000200a40b8800706ce008c89780168047008c21b402985b245dc08d80b2804748d499b932300464d6421e802925ae1e3c2658247230900a63d886bd00fa474403f402386a206640bb86a706d1004e11b835101a605dc9b183688023004c0868013007200740088363033e007e03a83c501a500460098011005a007c0118f7b04220f1413a4023803e004c01c8023078a0ec2011c0110026007c1e2802d031a0ae40158f62803f00240098011005a08c400f8023055600bc0148f6303b2079c2ab8f6880530c1402381f503ca3e3c01485530aae46940eb811101060b4c94084dd00a21a12017cf7b1ec208440f581cd055202c4159402b84220aa41ce81e704fd008e7758f831efa)) (q (ReplayFast.packedGroup 4 0xc3c125804d0eda0472003c0030002001c0048025001a0134005874f001e0cd4053831c801f1eac347879f228e39fc8e882b2801b013415482bf0af20cea001c003001e0074000810d002e0052001c10d01e2003c001825b004a18ac000801502260034008866b000e0c941cd824b06e60dbc1ce808500261abc3cf9161239e02c476f86bd0d8214cc385868b266215a404783b300920c22009d1470e6e36fc1da83090a664dfa008c1650e3a03fa006c01504b600943258011001a004c3cf83b70d4e024425b824280270c8c12d802502260982008c25b07360092001c00f003a000408680150026000c00b80110c9600341cd81e3069e0d8a00bc189049a1c740c84013804a076c38e825c8023003c00a801d000200f4008801b094203f40be40118e0e1abc8a391cf0fe603fc0288306801f043400a800f000e002415f817f0676004414584b70d4e0d52008c01d076e0d72007c3570002071c007817f00220cec1ab8015038e003c0bf801d06ba092415f8085076e473c02986c100e21b940408096802300542508051057e0a2c3f982fe801f017415f400d82ca0924125824d069e0dba005c24504ba15e412640098012000c087400980120c9c001820708e614cc2ac8557000e000400e83c50016022c5d0400b801a07ec729822c8013) (q (ReplayFast.packedGroup 1 0x78c12a811506c60e1438882d10311001600380030012147c3a7839b0f3e1eac01091470d1e0f140208005070a125406940098002001c001824506de) (ReplayFast.packedGroup 0 0xe000c00e80010012001412482a906ae071c06382be8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31980 : (runProg 6 (evenMask 217) (s31980,get4 s31980 0) p31980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h47 h64 h72 h76 h79 h80 h88 h103 h104 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4187,(R (R Z7112 u71 71) u88 88),(R u1 Z3 1)⟩,⟨(R (R Z1195 u71 71) u88 88),Z5077,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2220,Z5520,Z2220,Z2220⟩,⟨Z3084,(R Z6150 u71 71),Z3084,Z3084⟩⟩,⟨⟨Z317,Z4314,(R Z7516 u28 28),Z317⟩,⟨Z1406,(R Z5185 u112 112),Z1406,Z1406⟩,⟨(R u113 Z2512 113),(R Z5630 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z6428,Z3325,Z3325⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4445,(R Z7740 u64 64),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),(R (R (R Z5268 u79 79) u100 100) u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u120 Z2665 120),Z5742,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3575,Z6578,Z3575,Z3575⟩⟩,⟨⟨Z993,(R Z4586 u100 100),Z993,Z993⟩,⟨(R (R Z1814 u100 100) u103 103),Z5405,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2964,(R Z5974 u68 68),Z2964,Z2964⟩,⟨Z3820,(R (R Z6817 u64 64) u68 68),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z35,(R Z4212 u79 79),(R Z7215 u88 88),Z35⟩,⟨(R u29 Z1261 29),(R Z5105 u100 100),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2242,Z5541,Z2242,Z2242⟩,⟨Z3101,Z6220,Z3101,Z3101⟩⟩,⟨⟨(R u12 Z470 12),Z4348,(R Z7575 u88 88),(R u12 Z470 12)⟩,⟨Z1457,(R Z5209 u79 79),Z1457,Z1457⟩,⟨(R u49 Z2530 49),(R Z5658 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3375,(R Z6468 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4472,Z7825,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5300 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2756 u56 56),(R Z5778 u100 100),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3635,Z6644,Z3635,Z3635⟩⟩,⟨⟨(R Z1039 u68 68),(R (R Z4632 u103 103) u112 112),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5432,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2990,(R Z6010 u68 68),Z2990,Z2990⟩,⟨Z3874,(R (R (R Z6838 u28 28) u64 64) u68 68),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4248 u79 79),Z7328,(R u1 Z89 1)⟩,⟨(R Z1333 u28 28),(R Z5130 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2315 109),Z5576,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3205,Z6280,Z3205,Z3205⟩⟩,⟨⟨(R u12 Z519 12),Z4374,(R (R Z7638 u28 28) u88 88),(R u12 Z519 12)⟩,⟨(R u93 Z1484 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2577 49),(R (R Z5682 u103 103) u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3464,(R Z6498 u28 28),Z3464,Z3464⟩⟩,⟨⟨Z930,(R Z4516 u100 100),Z930,Z930⟩,⟨(R u80 Z1644 80),Z5326,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2810 u56 56),(R (R Z5810 u102 102) u112 112),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3704,Z6678,Z3704,Z3704⟩⟩,⟨⟨Z1108,(R Z4700 u112 112),Z1108,Z1108⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5459 u112 112),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3030,(R Z6048 u70 70),Z3030,Z3030⟩,⟨(R Z4122 u79 79),(R (R Z6877 u64 64) u68 68),(R Z4122 u79 79),(R Z4122 u79 79)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4273 u100 100),(R Z7382 u64 64),(R u12 Z161 12)⟩,⟨Z1376,(R (R Z5157 u102 102) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2420 109),(R Z5600 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3291,Z6384,Z3291,Z3291⟩⟩,⟨⟨(R u12 Z580 12),Z4412,(R Z7685 u88 88),(R u12 Z580 12)⟩,⟨Z1500,(R Z5247 u79 79),Z1500,Z1500⟩,⟨(R u113 Z2615 113),(R (R Z5712 u100 100) u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3531,Z6536,Z3531,Z3531⟩⟩,⟨⟨Z967,Z4548,Z967,Z967⟩,⟨Z1735,(R Z5363 u100 100),Z1735,Z1735⟩,⟨(R u120 (R u104 Z2883 104) 120),Z5860,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩,⟨Z3762,(R (R Z6735 u68 68) u71 71),Z3762,Z3762⟩⟩,⟨⟨Z1151,(R Z5057 u79 79),Z1151,Z1151⟩,⟨(R u106 Z2185 106),Z5497,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3049,(R Z6092 u70 70),Z3049,Z3049⟩,⟨(R Z4151 u100 100),(R Z7004 u70 70),(R Z4151 u100 100),(R Z4151 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4194 u79 79),(R Z7154 u71 71),(R u65 Z21 65)⟩,⟨(R (R Z1199 u71 71) u88 88),Z5087,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2224,(R Z5524 u103 103),Z2224,Z2224⟩,⟨Z3088,Z6170,Z3088,Z3088⟩⟩,⟨⟨(R Z323 u8 8),Z4318,(R (R Z7521 u28 28) u64 64),(R Z323 u8 8)⟩,⟨Z1410,Z5192,Z1410,Z1410⟩,⟨(R u113 Z2516 113),Z5641,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,Z6440,Z3333,Z3333⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4452 u112 112),(R Z7758 u64 64),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1536 93),(R (R Z5276 u79 79) u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2682 49),Z5751,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3593,Z6586,Z3593,Z3593⟩⟩,⟨⟨Z1001,(R (R Z4592 u102 102) u103 103),Z1001,Z1001⟩,⟨Z1821,(R Z5410 u112 112),Z1821,Z1821⟩,⟨(R u106 Z2975 106),(R (R Z5982 u68 68) u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩,⟨Z3842,(R (R Z6822 u68 68) u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4222 u79 79) u103 103),(R Z7235 u88 88),(R u1 Z39 1)⟩,⟨(R u93 Z1286 93),(R Z5110 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2251 12),(R (R Z5546 u100 100) u112 112),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3105,(R Z6246 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u106 Z492 106),(R Z4352 u112 112),(R Z7586 u28 28),(R u106 Z492 106)⟩,⟨(R Z1464 u76 76),(R (R Z5213 u79 79) u102 102),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u113 Z2550 113),(R (R Z5664 u100 100) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3432,(R Z6476 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z901,(R Z4484 u103 103),(R Z7839 u64 64),Z901⟩,⟨(R u93 Z1592 93),(R (R Z5305 u79 79) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2771 120),(R Z5787 u100 100),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3644,Z6654,Z3644,Z3644⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4643 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5438 u112 112),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2999,(R Z6018 u68 68),Z2999,Z2999⟩,⟨Z3878,(R (R Z6847 u64 64) u68 68),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4254,(R Z7333 u88 88),(R u1 Z99 1)⟩,⟨Z1349,Z5137,Z1349,Z1349⟩,⟨(R u109 Z2319 109),Z5585,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z6352,Z3209,Z3209⟩⟩,⟨⟨Z531,Z4380,(R Z7643 u88 88),Z531⟩,⟨(R u93 Z1488 93),(R Z5233 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2587 49),(R Z5693 u112 112),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3489,(R Z6512 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z934,(R Z4524 u103 103),Z934,Z934⟩,⟨Z1659,(R Z5330 u100 100),Z1659,Z1659⟩,⟨(R u120 Z2820 120),(R (R Z5823 u103 103) u112 112),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3719,Z6692,Z3719,Z3719⟩⟩,⟨⟨Z1117,(R Z4706 u112 112),Z1117,Z1117⟩,⟨(R u106 Z2165 106),(R (R Z5473 u102 102) u103 103),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3034,(R (R Z6058 u28 28) u70 70),Z3034,Z3034⟩,⟨Z4128,(R (R Z6948 u28 28) u70 70),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4278 u102 102),(R Z7397 u64 64),(R u65 Z239 65)⟩,⟨(R Z1383 u28 28),(R Z5163 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z5607,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3297,(R Z6398 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4418,(R Z7691 u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1504 29),(R Z5252 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2628,(R (R Z5720 u102 102) u112 112),Z2628,Z2628⟩,⟨Z3545,Z6548,Z3545,Z3545⟩⟩,⟨⟨Z971,(R (R Z4553 u100 100) u102 102),Z971,Z971⟩,⟨Z1765,(R (R Z5374 u100 100) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2901 49),(R Z5867 u112 112),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3767,(R (R Z6744 u68 68) u71 71),Z3767,Z3767⟩⟩,⟨⟨Z1156,(R Z5061 u79 79),Z1156,Z1156⟩,⟨Z2189,(R Z5502 u112 112),Z2189,Z2189⟩,⟨Z3054,(R Z6114 u71 71),Z3054,Z3054⟩,⟨(R Z4160 u103 103),(R Z7055 u71 71),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4200 u79 79),(R (R Z7169 u64 64) u71 71),(R u65 Z25 65)⟩,⟨Z1206,Z5096,Z1206,Z1206⟩,⟨Z2234,Z5530,Z2234,Z2234⟩,⟨Z3092,(R Z6187 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z421 1),Z4328,(R Z7556 u64 64),(R u1 Z421 1)⟩,⟨Z1441,(R Z5196 u79 79),Z1441,Z1441⟩,⟨Z2522,(R Z5646 u112 112),Z2522,Z2522⟩,⟨Z3351,(R (R Z6450 u28 28) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z830,Z4463,(R Z7781 u64 64),Z830⟩,⟨(R u29 Z1556 29),(R (R Z5282 u79 79) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2726 113),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3614,Z6594,Z3614,Z3614⟩⟩,⟨⟨(R Z1010 u28 28),(R (R Z4604 u102 102) u112 112),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1828,Z5420,Z1828,Z1828⟩,⟨(R u106 Z2982 106),(R Z5990 u68 68),(R u106 Z2982 106),(R u106 Z2982 106)⟩,⟨Z3854,(R (R Z6827 u68 68) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4234 u79 79) u112 112),(R Z7256 u64 64),(R u1 Z43 1)⟩,⟨Z1307,(R Z5118 u102 102),Z1307,Z1307⟩,⟨(R u12 Z2261 12),(R Z5556 u102 102),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6254,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u106 Z504 106),Z4362,Z7614,(R u106 Z504 106)⟩,⟨(R u29 Z1470 29),(R Z5219 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2554 113),(R Z5671 u100 100),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,(R Z6484 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z908,(R Z4496 u112 112),(R Z7848 u64 64),Z908⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5312 u79 79),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2785 u102 102),(R (R Z5794 u102 102) u103 103),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3656,Z6662,Z3656,Z3656⟩⟩,⟨⟨(R u93 Z1070 93),Z4683,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5445 u102 102),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z3006,(R (R Z6026 u64 64) u68 68),Z3006,Z3006⟩,⟨Z3882,(R (R Z6855 u64 64) u68 68),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4259,(R (R Z7342 u64 64) u88 88),(R u1 Z103 1)⟩,⟨Z1355,Z5142,Z1355,Z1355⟩,⟨(R u109 Z2323 109),(R Z5590 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6360 u28 28),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4388 u102 102),(R Z7655 u88 88),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1492 93),(R (R Z5237 u79 79) u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2591 49),(R Z5699 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3498,(R Z6520 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z946,(R Z4534 u112 112),Z946,Z946⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5338,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2868 120),(R (R Z5830 u103 103) u112 112),(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3735,(R Z6709 u64 64),Z3735,Z3735⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z4723,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u106 Z2175 106),(R Z5479 u102 102),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3041,(R Z6068 u70 70),Z3041,Z3041⟩,⟨Z4134,(R (R Z6959 u70 70) u88 88),Z4134,Z4134⟩⟩⟩,⟨⟨⟨Z264,Z4290,(R (R Z7501 u28 28) u88 88),Z264⟩,⟨Z1388,(R Z5169 u103 103),Z1388,Z1388⟩,⟨(R u49 Z2497 49),(R (R Z5617 u102 102) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u120 Z3305 120),(R Z6406 u28 28),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4426,(R Z7718 u28 28),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R Z5257 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2649 u56 56),(R Z5726 u103 103),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3561,Z6556,Z3561,Z3561⟩⟩,⟨⟨Z983,(R (R Z4569 u100 100) u112 112),Z983,Z983⟩,⟨Z1786,(R Z5380 u100 100),Z1786,Z1786⟩,⟨Z2942,(R (R Z5954 u68 68) u70 70),Z2942,Z2942⟩,⟨Z3793,(R (R Z6767 u68 68) u88 88),Z3793,Z3793⟩⟩,⟨⟨Z1164,(R (R Z5065 u79 79) u103 103),Z1164,Z1164⟩,⟨Z2204,Z5510,Z2204,Z2204⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z6124 u71 71) u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩,⟨(R Z4171 u112 112),(R Z7064 u71 71),(R Z4171 u112 112),(R Z4171 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4206 u79 79),(R Z7177 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5101,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2238,Z5536,Z2238,Z2238⟩,⟨Z3097,Z6198,Z3097,Z3097⟩⟩,⟨⟨Z459,(R Z4338 u103 103),(R Z7565 u64 64),Z459⟩,⟨Z1448,(R Z5205 u79 79),Z1448,Z1448⟩,⟨(R u49 Z2526 49),(R Z5653 u100 100),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,(R Z6456 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4468,Z7789,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z5289 u79 79) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2743,(R (R Z5767 u100 100) u103 103),Z2743,Z2743⟩,⟨Z3619,Z6632,Z3619,Z3619⟩⟩,⟨⟨Z1030,(R Z4620 u102 102),Z1030,Z1030⟩,⟨Z1838,Z5425,Z1838,Z1838⟩,⟨(R u106 Z2986 106),(R Z6002 u68 68),(R u106 Z2986 106),(R u106 Z2986 106)⟩,⟨Z3864,(R (R Z6832 u28 28) u68 68),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4243 u79 79),(R Z7309 u28 28),(R u65 Z70 65)⟩,⟨Z1327,Z5125,Z1327,Z1327⟩,⟨(R u45 Z2306 45),(R (R Z5561 u103 103) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6270,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u12 Z513 12),Z4369,(R Z7629 u64 64),(R u12 Z513 12)⟩,⟨(R u29 Z1475 29),(R Z5223 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2558 113),(R Z5677 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,(R (R Z6490 u64 64) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z923,Z4508,Z923,Z923⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5318 u102 102),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2804,(R Z5805 u102 102),Z2804,Z2804⟩,⟨Z3684,(R Z6670 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u93 Z1083 93),Z4691,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2083,Z5452,Z2083,Z2083⟩,⟨Z3023,(R Z6034 u70 70),Z3023,Z3023⟩,⟨Z3886,(R Z6869 u68 68),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4266,(R Z7351 u28 28),(R u65 Z130 65)⟩,⟨Z1359,(R (R Z5148 u100 100) u102 102),Z1359,Z1359⟩,⟨(R u109 Z2328 109),Z5596,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3259,Z6374,Z3259,Z3259⟩⟩,⟨⟨(R Z564 u79 79),(R Z4402 u112 112),(R (R Z7672 u64 64) u88 88),(R Z564 u79 79)⟩,⟨(R u93 Z1496 93),(R (R Z5242 u79 79) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2605 113),Z5706,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3506,(R Z6528 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z958,Z4543,Z958,Z958⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5353 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z5837 u103 103),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,⟨Z3758,(R (R Z6721 u68 68) u70 70),Z3758,Z3758⟩⟩,⟨⟨(R Z1146 u70 70),Z4728,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u106 Z2180 106),(R Z5485 u103 103),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3045,(R Z6082 u70 70),Z3045,Z3045⟩,⟨Z4142,(R (R Z6979 u70 70) u88 88),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4306,(R Z7506 u88 88),(R Z270 u8 8)⟩,⟨Z1396,Z5180,Z1396,Z1396⟩,⟨(R u113 Z2508 113),(R Z5623 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,Z6414,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4434 u102 102),(R Z7730 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5263 u79 79) u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2653 u56 56),(R Z5731 u103 103),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3568,(R Z6567 u64 64),Z3568,Z3568⟩⟩,⟨⟨Z988,(R Z4579 u100 100),Z988,Z988⟩,⟨Z1791,(R (R Z5392 u103 103) u112 112),Z1791,Z1791⟩,⟨Z2953,(R Z5962 u68 68),Z2953,Z2953⟩,⟨Z3800,(R (R Z6805 u64 64) u68 68),Z3800,Z3800⟩⟩,⟨⟨Z1170,(R Z5071 u79 79),Z1170,Z1170⟩,⟨(R Z2212 u47 47),Z5515,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3079,(R Z6134 u71 71),Z3079,Z3079⟩,⟨Z4181,(R Z7101 u71 71),Z4181,Z4181⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4188,(R (R (R Z7117 u64 64) u71 71) u88 88),(R u1 Z6 1)⟩,⟨(R Z1196 u88 88),Z5082,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2221,Z5521,Z2221,Z2221⟩,⟨Z3085,(R Z6154 u71 71),Z3085,Z3085⟩⟩,⟨⟨Z318,Z4315,(R Z7517 u28 28),Z318⟩,⟨Z1407,(R Z5186 u112 112),Z1407,Z1407⟩,⟨(R u113 Z2513 113),(R Z5631 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3327,Z6430,Z3327,Z3327⟩⟩,⟨⟨(R Z722 u70 70),Z4447,Z7748,(R Z722 u70 70)⟩,⟨(R u93 Z1533 93),(R (R (R Z5269 u79 79) u100 100) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u120 Z2667 120),(R Z5744 u112 112),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3578,Z6580,Z3578,Z3578⟩⟩,⟨⟨Z995,(R Z4587 u100 100),Z995,Z995⟩,⟨(R Z1815 u100 100),Z5406,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2967 u42 42),(R Z5976 u68 68),(R Z2967 u42 42),(R Z2967 u42 42)⟩,⟨Z3821,(R (R (R Z6818 u28 28) u68 68) u88 88),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4213 u79 79) u100 100),(R Z7216 u28 28),(R u1 Z36 1)⟩,⟨(R u29 Z1266 29),(R Z5106 u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2248,(R (R Z5542 u100 100) u102 102),Z2248,Z2248⟩,⟨Z3102,Z6226,Z3102,Z3102⟩⟩,⟨⟨(R u12 Z471 12),(R Z4349 u112 112),(R Z7576 u88 88),(R u12 Z471 12)⟩,⟨(R Z1460 u76 76),(R Z5210 u79 79),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u49 Z2531 49),Z5660,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3382,(R Z6470 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z883,(R Z4476 u100 100),(R Z7826 u64 64),Z883⟩,⟨(R u93 Z1581 93),(R Z5301 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2757 u56 56),(R (R Z5780 u100 100) u112 112),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3639,Z6648,Z3639,Z3639⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z4638 u103 103),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1934,(R Z5434 u102 102),Z1934,Z1934⟩,⟨(R u106 Z2991 106),(R Z6012 u68 68),(R u106 Z2991 106),(R u106 Z2991 106)⟩,⟨Z3875,(R Z6839 u68 68),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4250 u79 79),Z7330,(R u1 Z90 1)⟩,⟨Z1341,Z5132,Z1341,Z1341⟩,⟨(R u109 Z2316 109),(R Z5578 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,(R Z6290 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u12 Z522 12),Z4376,(R (R Z7640 u28 28) u88 88),(R u12 Z522 12)⟩,⟨(R u93 Z1485 93),(R Z5229 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2578 49),(R Z5684 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3465,(R Z6500 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z931,(R Z4520 u102 102),Z931,Z931⟩,⟨(R u80 Z1648 80),Z5327,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u120 Z2815 120),(R Z5814 u102 102),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3706,Z6680,Z3706,Z3706⟩⟩,⟨⟨Z1111,(R Z4702 u112 112),Z1111,Z1111⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5463,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3031,(R Z6050 u70 70),Z3031,Z3031⟩,⟨(R Z4123 u79 79),(R Z6903 u70 70),(R Z4123 u79 79),(R Z4123 u79 79)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4274 u100 100),(R Z7387 u64 64),(R Z164 u8 8)⟩,⟨Z1380,(R Z5159 u102 102),Z1380,Z1380⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z5602,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R u120 Z3292 120),Z6386,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4414,(R (R Z7686 u64 64) u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1501 29),(R (R Z5248 u79 79) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2616 113),(R Z5716 u100 100),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3536,Z6541,Z3536,Z3536⟩⟩,⟨⟨Z968,Z4550,Z968,Z968⟩,⟨(R Z1736 u42 42),(R Z5368 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z5861,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,⟨Z3763,(R (R (R Z6736 u68 68) u71 71) u88 88),Z3763,Z3763⟩⟩,⟨⟨Z1152,(R Z5058 u79 79),Z1152,Z1152⟩,⟨(R u106 Z2186 106),Z5498,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3050,(R (R Z6100 u64 64) u70 70),Z3050,Z3050⟩,⟨(R Z4152 u100 100),(R (R Z7021 u64 64) u70 70),(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4196 u79 79),(R (R Z7157 u64 64) u71 71),(R u65 Z22 65)⟩,⟨(R Z1200 u71 71),Z5089,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2225,Z5526,Z2225,Z2225⟩,⟨Z3089,Z6178,Z3089,Z3089⟩⟩,⟨⟨(R u1 Z408 1),Z4320,Z7534,(R u1 Z408 1)⟩,⟨Z1411,(R Z5193 u79 79),Z1411,Z1411⟩,⟨(R u113 Z2518 113),Z5642,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3335,Z6444,Z3335,Z3335⟩⟩,⟨⟨(R Z750 u47 47),Z4458,Z7761,(R Z750 u47 47)⟩,⟨Z1553,(R (R (R Z5277 u79 79) u102 102) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2708 113),Z5752,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3595,Z6588,Z3595,Z3595⟩⟩,⟨⟨Z1002,(R Z4600 u102 102),Z1002,Z1002⟩,⟨Z1822,(R Z5411 u112 112),Z1822,Z1822⟩,⟨Z2976,(R (R Z5984 u68 68) u88 88),Z2976,Z2976⟩,⟨Z3843,(R (R Z6823 u68 68) u88 88),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4224 u79 79) u103 103),(R (R Z7237 u64 64) u88 88),(R u1 Z40 1)⟩,⟨(R u93 Z1287 93),Z5112,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2252 12),(R Z5548 u100 100),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6250 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u106 Z495 106),Z4358,(R (R Z7587 u28 28) u64 64),(R u106 Z495 106)⟩,⟨(R Z1465 u76 76),(R (R Z5214 u79 79) u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u113 Z2551 113),(R Z5666 u100 100),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3434,(R Z6478 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z904,(R Z4493 u112 112),(R Z7842 u64 64),Z904⟩,⟨(R u93 Z1594 93),(R (R Z5306 u79 79) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 Z2773 120),(R Z5788 u100 100),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3645,Z6656,Z3645,Z3645⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4644 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5441,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z3000,(R Z6020 u68 68),Z3000,Z3000⟩,⟨Z3879,(R Z6849 u68 68),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4255,(R Z7339 u88 88),(R u1 Z100 1)⟩,⟨Z1350,(R Z5138 u100 100),Z1350,Z1350⟩,⟨(R u109 Z2320 109),Z5586,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z6354 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z554,(R Z4381 u100 100),(R Z7646 u88 88),Z554⟩,⟨(R u93 Z1489 93),(R Z5234 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2588 49),Z5695,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3491,(R Z6514 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z936,Z4529,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5331 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2822 120),(R Z5826 u103 103),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3722,Z6696,Z3722,Z3722⟩⟩,⟨⟨Z1120,(R Z4707 u112 112),Z1120,Z1120⟩,⟨(R u106 Z2166 106),(R Z5475 u102 102),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3035,(R (R Z6060 u28 28) u70 70),Z3035,Z3035⟩,⟨Z4130,(R Z6950 u70 70),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z4280 u102 102),(R Z7489 u88 88),(R (R Z244 u70 70) u71 71)⟩,⟨(R Z1384 u28 28),(R Z5164 u102 102),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),(R (R Z5612 u100 100) u112 112),(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64)⟩,⟨(R u120 Z3299 120),(R Z6400 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4420,(R (R Z7696 u28 28) u64 64),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1505 29),(R (R Z5253 u79 79) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2642,(R Z5722 u102 102),Z2642,Z2642⟩,⟨Z3546,Z6550,Z3546,Z3546⟩⟩,⟨⟨Z972,(R (R Z4556 u100 100) u102 102),Z972,Z972⟩,⟨Z1770,(R Z5376 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2907 49),(R Z5868 u112 112),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3771,(R Z6751 u68 68),Z3771,Z3771⟩⟩,⟨⟨Z1158,(R Z5062 u79 79),Z1158,Z1158⟩,⟨Z2197,Z5507,Z2197,Z2197⟩,⟨Z3055,(R Z6118 u71 71),Z3055,Z3055⟩,⟨Z4166,(R (R Z7056 u71 71) u88 88),Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4202 u79 79),Z7174,(R u65 Z26 65)⟩,⟨Z1212,(R Z5097 u112 112),Z1212,Z1212⟩,⟨Z2235,Z5531,Z2235,Z2235⟩,⟨Z3093,(R Z6190 u28 28),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),(R Z4332 u100 100),Z7559,(R u65 Z434 65)⟩,⟨Z1443,(R (R Z5198 u79 79) u100 100),Z1443,Z1443⟩,⟨(R u49 Z2523 49),Z5650,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,(R (R Z6451 u28 28) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4464,Z7782,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5283 u79 79) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2731,(R (R Z5760 u100 100) u102 102),Z2731,Z2731⟩,⟨Z3615,Z6596,Z3615,Z3615⟩⟩,⟨⟨Z1017,(R Z4610 u102 102),Z1017,Z1017⟩,⟨Z1832,(R Z5421 u100 100),Z1832,Z1832⟩,⟨Z2983,(R Z5992 u68 68),Z2983,Z2983⟩,⟨Z3855,(R (R (R Z6828 u64 64) u68 68) u88 88),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4235 u79 79) u112 112),(R Z7264 u64 64),(R u1 Z44 1)⟩,⟨Z1316,(R Z5119 u103 103),Z1316,Z1316⟩,⟨(R u12 Z2262 12),(R Z5557 u102 102),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6256,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u106 Z505 106),Z4364,(R Z7617 u64 64),(R u106 Z505 106)⟩,⟨(R u29 Z1471 29),(R Z5220 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2555 113),(R (R Z5672 u102 102) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3454,(R Z6486 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z920,Z4502,Z7849,Z920⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5313,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2787,(R (R Z5795 u102 102) u103 103),Z2787,Z2787⟩,⟨Z3672,Z6664,Z3672,Z3672⟩⟩,⟨⟨(R u93 Z1076 93),Z4684,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5446 u103 103),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z3009,(R (R Z6028 u64 64) u68 68),Z3009,Z3009⟩,⟨Z3883,(R Z6863 u68 68),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4262,(R Z7344 u28 28),(R u1 Z104 1)⟩,⟨Z1356,(R Z5143 u112 112),Z1356,Z1356⟩,⟨(R u109 Z2324 109),Z5592,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3237 u47 47),Z6362,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4392 u103 103),(R (R Z7659 u64 64) u88 88),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1493 93),(R (R Z5238 u79 79) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2602 113),(R Z5700 u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3500,(R Z6522 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z953,(R Z4535 u112 112),Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5339,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z5831 u103 103) u112 112),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,⟨Z3737,(R Z6712 u64 64),Z3737,Z3737⟩⟩,⟨⟨(R Z1143 u88 88),Z4724,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2176 106),(R Z5480 u102 102),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3042,(R Z6074 u70 70),Z3042,Z3042⟩,⟨Z4135,(R (R Z6960 u28 28) u70 70),Z4135,Z4135⟩⟩⟩,⟨⟨⟨Z265,Z4292,(R Z7502 u88 88),Z265⟩,⟨Z1391,(R Z5170 u103 103),Z1391,Z1391⟩,⟨(R u49 Z2498 49),(R Z5619 u102 102),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u120 Z3308 120),(R Z6408 u28 28),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4428,(R (R Z7722 u28 28) u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z5259 u79 79) u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2650 u56 56),(R (R Z5727 u103 103) u112 112),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3563,Z6560,Z3563,Z3563⟩⟩,⟨⟨Z984,(R (R Z4571 u100 100) u112 112),Z984,Z984⟩,⟨Z1787,(R Z5381 u100 100),Z1787,Z1787⟩,⟨Z2946,(R (R Z5956 u68 68) u70 70),Z2946,Z2946⟩,⟨Z3794,(R (R Z6768 u28 28) u68 68),Z3794,Z3794⟩⟩,⟨⟨Z1165,(R Z5067 u79 79),Z1165,Z1165⟩,⟨Z2209,(R Z5511 u100 100),Z2209,Z2209⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6128 u28 28) u71 71),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩,⟨(R Z4172 u112 112),(R (R Z7094 u64 64) u71 71),(R Z4172 u112 112),(R Z4172 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4208 u79 79),Z7179,(R u65 Z31 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5102,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2239,(R Z5537 u112 112),Z2239,Z2239⟩,⟨Z3098,Z6210,Z3098,Z3098⟩⟩,⟨⟨(R u12 Z460 12),(R Z4340 u103 103),(R (R Z7567 u28 28) u88 88),(R u12 Z460 12)⟩,⟨Z1450,(R Z5206 u79 79),Z1450,Z1450⟩,⟨(R u49 Z2527 49),(R Z5654 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3366,(R Z6458 u88 88),Z3366,Z3366⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4469,Z7818,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5290 u79 79) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2751,(R (R Z5774 u100 100) u112 112),Z2751,Z2751⟩,⟨Z3620,Z6634,Z3620,Z3620⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z4628 u103 103),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R Z1844 u40 40),(R Z5426 u112 112),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2987,(R Z6004 u68 68),Z2987,Z2987⟩,⟨Z3866,(R (R Z6833 u28 28) u68 68),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4244 u79 79),Z7318,(R u65 Z71 65)⟩,⟨(R Z1328 u28 28),Z5126,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z5572 u112 112),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨(R Z3180 u64 64),Z6272,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z515 12),Z4370,Z7630,(R u12 Z515 12)⟩,⟨(R u29 Z1476 29),(R Z5224 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2574,(R Z5678 u102 102),Z2574,Z2574⟩,⟨Z3460,(R (R Z6492 u64 64) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z926,Z4510,Z926,Z926⟩,⟨(R u80 Z1638 80),(R Z5319 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2805,(R Z5806 u102 102),Z2805,Z2805⟩,⟨Z3697,(R Z6672 u64 64),Z3697,Z3697⟩⟩,⟨⟨Z1095,Z4692,Z1095,Z1095⟩,⟨(R u45 Z2095 45),Z5453,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3026,(R Z6036 u70 70),Z3026,Z3026⟩,⟨Z3927,(R Z6870 u68 68),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4268,(R (R Z7352 u28 28) u64 64),(R (R Z139 u68 68) u71 71)⟩,⟨Z1360,(R (R Z5152 u100 100) u112 112),Z1360,Z1360⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5597,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3260,Z6378,Z3260,Z3260⟩⟩,⟨⟨(R u12 Z567 12),(R Z4403 u112 112),(R (R Z7677 u64 64) u88 88),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),(R Z5244 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2612 113),Z5707,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3512,(R (R Z6530 u28 28) u64 64),Z3512,Z3512⟩⟩,⟨⟨Z959,Z4544,Z959,Z959⟩,⟨Z1712,(R Z5355 u103 103),Z1712,Z1712⟩,⟨(R u120 Z2877 120),(R Z5854 u112 112),(R u120 Z2877 120),(R u120 Z2877 120)⟩,⟨Z3759,(R (R Z6722 u68 68) u70 70),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z4730,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u106 Z2182 106),(R Z5487 u103 103),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3046,(R Z6084 u70 70),Z3046,Z3046⟩,⟨Z4144,(R (R (R Z6981 u64 64) u70 70) u88 88),Z4144,Z4144⟩⟩⟩,⟨⟨⟨Z314,Z4308,(R Z7509 u88 88),Z314⟩,⟨Z1400,Z5181,Z1400,Z1400⟩,⟨(R u113 Z2509 113),(R Z5624 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,Z6416,Z3319,Z3319⟩⟩,⟨⟨Z671,(R Z4435 u102 102),(R (R Z7732 u28 28) u64 64),Z671⟩,⟨(R u93 Z1529 93),(R Z5265 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2654 u56 56),(R Z5738 u112 112),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3569,(R Z6568 u64 64),Z3569,Z3569⟩⟩,⟨⟨Z989,(R Z4580 u100 100),Z989,Z989⟩,⟨Z1811,(R Z5395 u103 103),Z1811,Z1811⟩,⟨Z2957,(R Z5964 u68 68),Z2957,Z2957⟩,⟨Z3811,(R (R Z6806 u68 68) u88 88),Z3811,Z3811⟩⟩,⟨⟨Z1172,(R Z5072 u79 79),Z1172,Z1172⟩,⟨(R Z2214 u47 47),(R Z5516 u112 112),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3080,(R Z6142 u71 71),Z3080,Z3080⟩,⟨Z4183,(R (R Z7106 u64 64) u71 71),Z4183,Z4183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4190 u79 79),(R (R Z7126 u28 28) u71 71),(R u1 Z18 1)⟩,⟨(R (R Z1197 u71 71) u88 88),(R Z5083 u112 112),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2222,(R Z5522 u100 100),Z2222,Z2222⟩,⟨Z3086,(R Z6156 u71 71),Z3086,Z3086⟩⟩,⟨⟨Z320,Z4316,(R Z7519 u28 28),Z320⟩,⟨Z1408,Z5190,Z1408,Z1408⟩,⟨(R u113 Z2514 113),(R Z5638 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,Z6434,Z3328,Z3328⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4450 u112 112),Z7749,(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1534 93),(R (R (R Z5272 u79 79) u100 100) u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u120 Z2672 120),(R Z5745 u112 112),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3589,Z6582,Z3589,Z3589⟩⟩,⟨⟨Z996,(R Z4588 u100 100),Z996,Z996⟩,⟨(R Z1817 u103 103),Z5407,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2970 u42 42),(R Z5978 u68 68),(R Z2970 u42 42),(R Z2970 u42 42)⟩,⟨Z3823,(R (R Z6819 u68 68) u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4216 u79 79) u100 100),Z7224,(R u1 Z37 1)⟩,⟨Z1278,(R Z5107 u103 103),Z1278,Z1278⟩,⟨(R u12 Z2249 12),(R (R Z5543 u100 100) u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3103,(R Z6232 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u12 Z473 12),(R Z4350 u112 112),(R (R Z7577 u64 64) u88 88),(R u12 Z473 12)⟩,⟨(R Z1462 u76 76),(R Z5211 u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u49 Z2532 49),Z5661,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3385,(R Z6472 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z894,(R Z4477 u102 102),(R Z7829 u64 64),Z894⟩,⟨(R u93 Z1583 93),(R Z5302 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u120 Z2762 120),(R (R Z5781 u100 100) u112 112),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3641,(R Z6651 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z4640 u103 103),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1943,(R Z5435 u103 103),Z1943,Z1943⟩,⟨(R u106 Z2992 106),(R Z6014 u68 68),(R u106 Z2992 106),(R u106 Z2992 106)⟩,⟨Z3876,(R Z6841 u68 68),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4251 u79 79),(R Z7331 u64 64),(R u1 Z91 1)⟩,⟨Z1347,(R Z5133 u112 112),Z1347,Z1347⟩,⟨(R u109 Z2317 109),(R Z5579 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3207,(R Z6292 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z524,Z4377,(R (R Z7641 u28 28) u88 88),Z524⟩,⟨(R u93 Z1486 93),(R (R Z5230 u79 79) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2579 49),(R Z5685 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3467,(R Z6508 u28 28),Z3467,Z3467⟩⟩,⟨⟨Z932,(R Z4521 u103 103),Z932,Z932⟩,⟨(R u80 Z1651 80),Z5328,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u120 Z2817 120),(R Z5815 u102 102),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3716,(R Z6688 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z1114,(R Z4703 u112 112),Z1114,Z1114⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5464 u100 100) u102 102),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3032,(R (R Z6054 u70 70) u88 88),Z3032,Z3032⟩,⟨(R Z4124 u79 79),(R (R Z6906 u28 28) u70 70),(R Z4124 u79 79),(R Z4124 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4275 u100 100),Z7390,(R u1 Z195 1)⟩,⟨(R Z1381 u28 28),(R (R Z5160 u102 102) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),(R Z5603 u112 112),(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3294,Z6392,Z3294,Z3294⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4415,(R (R Z7687 u64 64) u88 88),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5249 u79 79) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2617 113),(R (R Z5717 u102 102) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3540,Z6544,Z3540,Z3540⟩⟩,⟨⟨Z969,Z4551,Z969,Z969⟩,⟨(R Z1737 u42 42),Z5370,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2893,Z5862,Z2893,Z2893⟩,⟨Z3764,(R (R Z6738 u68 68) u71 71),Z3764,Z3764⟩⟩,⟨⟨Z1154,(R Z5059 u79 79),Z1154,Z1154⟩,⟨(R u106 Z2187 106),(R Z5500 u112 112),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3051,(R Z6102 u71 71),Z3051,Z3051⟩,⟨(R Z4156 u102 102),(R Z7029 u70 70),(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4198 u79 79),(R (R Z7162 u64 64) u71 71),(R u65 Z23 65)⟩,⟨Z1202,Z5090,Z1202,Z1202⟩,⟨Z2229,(R Z5527 u112 112),Z2229,Z2229⟩,⟨Z3090,Z6179,Z3090,Z3090⟩⟩,⟨⟨(R u1 Z414 1),Z4322,(R Z7538 u64 64),(R u1 Z414 1)⟩,⟨Z1412,(R Z5194 u79 79),Z1412,Z1412⟩,⟨(R u113 Z2519 113),(R Z5644 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,(R Z6445 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4460,Z7776,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5279 u79 79) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2713 113),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3596,Z6590,Z3596,Z3596⟩⟩,⟨⟨Z1005,(R (R Z4602 u102 102) u112 112),Z1005,Z1005⟩,⟨Z1826,Z5418,Z1826,Z1826⟩,⟨(R u106 Z2978 106),(R (R Z5986 u28 28) u68 68),(R u106 Z2978 106),(R u106 Z2978 106)⟩,⟨Z3850,(R (R Z6824 u68 68) u88 88),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4231 u79 79),(R Z7241 u28 28),(R u1 Z41 1)⟩,⟨(R u93 Z1293 93),Z5113,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2259,(R Z5549 u100 100),Z2259,Z2259⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6251 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z502,Z4359,(R Z7596 u64 64),Z502⟩,⟨(R u29 Z1468 29),(R Z5216 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2552 113),(R (R Z5667 u100 100) u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3439,(R Z6480 u88 88),Z3439,Z3439⟩⟩,⟨⟨Z906,(R Z4494 u112 112),Z7844,Z906⟩,⟨Z1606,(R Z5310 u79 79),Z1606,Z1606⟩,⟨(R u120 Z2775 120),(R (R (R Z5791 u102 102) u103 103) u112 112),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3649,Z6658,Z3649,Z3649⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4675 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1993,Z5442,Z1993,Z1993⟩,⟨Z3004,(R Z6022 u68 68),Z3004,Z3004⟩,⟨Z3880,(R Z6850 u68 68),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4257,(R Z7340 u88 88),(R u1 Z101 1)⟩,⟨Z1353,(R Z5139 u102 102),Z1353,Z1353⟩,⟨(R u109 Z2321 109),Z5587,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6356 u88 88),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z558,(R Z4382 u100 100),(R (R Z7651 u64 64) u88 88),Z558⟩,⟨(R u93 Z1490 93),(R Z5235 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2589 49),Z5696,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3495,(R Z6516 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z941,Z4531,Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5335 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2839 u103 103),(R Z5827 u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3724,(R Z6700 u64 64),Z3724,Z3724⟩⟩,⟨⟨Z1128,(R Z4708 u112 112),Z1128,Z1128⟩,⟨(R u106 Z2171 106),(R (R Z5476 u102 102) u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3037,(R Z6062 u70 70),Z3037,Z3037⟩,⟨Z4132,(R Z6956 u70 70),Z4132,Z4132⟩⟩⟩,⟨⟨⟨Z255,(R Z4282 u103 103),(R Z7490 u28 28),Z255⟩,⟨(R Z1385 u28 28),(R Z5166 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R Z5614 u100 100),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨(R u120 Z3301 120),(R Z6402 u88 88),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z618,Z4422,(R Z7699 u28 28),Z618⟩,⟨(R u29 Z1506 29),(R Z5255 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2643,(R Z5723 u102 102),Z2643,Z2643⟩,⟨Z3547,Z6552,Z3547,Z3547⟩⟩,⟨⟨Z979,(R (R Z4560 u100 100) u103 103),Z979,Z979⟩,⟨Z1782,(R (R Z5377 u100 100) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2921 113),Z5872,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3773,(R (R Z6753 u28 28) u68 68),Z3773,Z3773⟩⟩,⟨⟨Z1160,(R (R Z5063 u79 79) u100 100),Z1160,Z1160⟩,⟨Z2198,Z5508,Z2198,Z2198⟩,⟨Z3060,(R Z6120 u71 71),Z3060,Z3060⟩,⟨Z4167,(R (R Z7057 u28 28) u71 71),Z4167,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4203 u79 79),Z7175,(R u65 Z27 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5099,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2236,(R Z5533 u102 102),Z2236,Z2236⟩,⟨Z3094,(R Z6192 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),(R Z4334 u102 102),(R Z7563 u64 64),(R u65 Z446 65)⟩,⟨Z1444,(R (R Z5200 u79 79) u103 103),Z1444,Z1444⟩,⟨(R u49 Z2524 49),Z5651,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R (R Z6452 u28 28) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4466,Z7783,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5284 u79 79) u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2734,(R (R (R Z5763 u100 100) u103 103) u112 112),Z2734,Z2734⟩,⟨Z3616,(R Z6600 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z1019,(R Z4612 u102 102),Z1019,Z1019⟩,⟨Z1833,(R Z5422 u102 102),Z1833,Z1833⟩,⟨(R u106 Z2984 106),(R Z5994 u68 68),(R u106 Z2984 106),(R u106 Z2984 106)⟩,⟨Z3860,(R (R Z6829 u28 28) u68 68),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4236 u79 79) u112 112),Z7285,(R u1 Z45 1)⟩,⟨Z1317,Z5121,Z1317,Z1317⟩,⟨(R u106 Z2271 106),(R Z5558 u102 102),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6258,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z506 u76 76),Z4366,(R Z7622 u64 64),(R Z506 u76 76)⟩,⟨(R u29 Z1472 29),(R Z5221 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2556 113),(R Z5674 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,(R Z6488 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z921,Z4506,(R Z7852 u64 64),Z921⟩,⟨(R (R Z1630 u16 16) u64 64),Z5314,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2801,(R (R Z5802 u102 102) u112 112),Z2801,Z2801⟩,⟨Z3675,Z6666,Z3675,Z3675⟩⟩,⟨⟨(R u93 Z1077 93),Z4687,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5448,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z3018,(R (R Z6030 u70 70) u71 71),Z3018,Z3018⟩,⟨Z3884,(R Z6864 u68 68),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4264,(R Z7346 u28 28),(R u65 Z128 65)⟩,⟨Z1357,Z5145,Z1357,Z1357⟩,⟨(R u109 Z2325 109),(R Z5593 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3242,Z6366,Z3242,Z3242⟩⟩,⟨⟨(R Z562 u76 76),Z4400,(R Z7667 u88 88),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2603 113),(R Z5701 u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3501,(R Z6524 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z954,(R Z4536 u112 112),Z954,Z954⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5347 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2871 120),(R Z5835 u103 103),(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z3741,(R (R Z6717 u68 68) u70 70),Z3741,Z3741⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z4726,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u106 Z2177 106),(R Z5482 u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3043,(R Z6078 u70 70),Z3043,Z3043⟩,⟨Z4136,(R (R (R Z6971 u28 28) u70 70) u88 88),Z4136,Z4136⟩⟩⟩,⟨⟨⟨Z267,(R Z4296 u112 112),(R Z7503 u88 88),Z267⟩,⟨Z1394,(R Z5171 u103 103),Z1394,Z1394⟩,⟨(R u49 Z2505 49),(R (R Z5620 u102 102) u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3313 u112 112),Z6410,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4430 u100 100),(R Z7724 u28 28),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5260 u79 79) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2651 u56 56),(R Z5729 u103 103),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3564,Z6564,Z3564,Z3564⟩⟩,⟨⟨Z985,(R (R Z4572 u100 100) u112 112),Z985,Z985⟩,⟨Z1788,(R (R Z5385 u102 102) u112 112),Z1788,Z1788⟩,⟨Z2947,(R (R Z5958 u68 68) u71 71),Z2947,Z2947⟩,⟨Z3797,(R (R Z6794 u68 68) u88 88),Z3797,Z3797⟩⟩,⟨⟨Z1167,(R (R Z5068 u79 79) u112 112),Z1167,Z1167⟩,⟨(R Z2210 u47 47),(R Z5512 u102 102),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6130 u71 71),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩,⟨Z4178,(R (R Z7095 u71 71) u88 88),Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4210 u79 79),(R Z7203 u88 88),(R u65 Z32 65)⟩,⟨Z1254,Z5103,Z1254,Z1254⟩,⟨Z2240,Z5539,Z2240,Z2240⟩,⟨Z3099,Z6214,Z3099,Z3099⟩⟩,⟨⟨(R u12 Z462 12),Z4345,(R Z7571 u88 88),(R u12 Z462 12)⟩,⟨Z1452,(R Z5207 u79 79),Z1452,Z1452⟩,⟨(R u49 Z2528 49),(R Z5655 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3372,(R Z6460 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4470,Z7819,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z5291 u79 79) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2752,(R Z5776 u100 100),Z2752,Z2752⟩,⟨Z3632,Z6638,Z3632,Z3632⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z4630 u103 103) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1873 45),Z5430,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u106 Z2988 106),(R Z6006 u68 68),(R u106 Z2988 106),(R u106 Z2988 106)⟩,⟨Z3868,(R (R Z6834 u28 28) u68 68),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z4246 u79 79),(R Z7320 u88 88),(R (R Z87 u68 68) u70 70)⟩,⟨(R Z1329 u28 28),Z5127,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2313 109),Z5574,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6274,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u12 Z517 12),Z4372,(R Z7631 u64 64),(R u12 Z517 12)⟩,⟨(R u29 Z1477 29),(R (R Z5225 u79 79) u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2575,(R Z5679 u102 102),Z2575,Z2575⟩,⟨Z3462,(R Z6494 u28 28),Z3462,Z3462⟩⟩,⟨⟨Z927,Z4511,Z927,Z927⟩,⟨Z1639,(R Z5322 u112 112),Z1639,Z1639⟩,⟨Z2807,(R (R Z5808 u102 102) u112 112),Z2807,Z2807⟩,⟨Z3701,Z6674,Z3701,Z3701⟩⟩,⟨⟨Z1096,(R Z4698 u112 112),Z1096,Z1096⟩,⟨(R u45 Z2096 45),(R Z5456 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3028,(R Z6038 u70 70),Z3028,Z3028⟩,⟨(R Z3934 u100 100),(R (R Z6873 u64 64) u68 68),(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4270,Z7356,(R u12 Z149 12)⟩,⟨Z1374,(R Z5155 u100 100),Z1374,Z1374⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z5598 u100 100),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3261,Z6380,Z3261,Z3261⟩⟩,⟨⟨(R u12 Z569 12),(R Z4404 u112 112),(R Z7680 u88 88),(R u12 Z569 12)⟩,⟨(R u93 Z1498 93),(R Z5245 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2613 113),(R (R Z5709 u100 100) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3521,(R (R Z6532 u28 28) u64 64),Z3521,Z3521⟩⟩,⟨⟨Z960,Z4546,Z960,Z960⟩,⟨Z1731,Z5357,Z1731,Z1731⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z5855 u112 112),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,⟨Z3760,(R (R Z6725 u68 68) u70 70),Z3760,Z3760⟩⟩,⟨⟨Z1148,Z4731,Z1148,Z1148⟩,⟨(R u106 Z2183 106),(R Z5494 u112 112),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3047,(R Z6086 u70 70),Z3047,Z3047⟩,⟨Z4146,(R (R Z6987 u28 28) u70 70),Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z315,Z4310,(R (R Z7511 u64 64) u88 88),Z315⟩,⟨Z1401,Z5182,Z1401,Z1401⟩,⟨(R u113 Z2510 113),(R Z5626 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,Z6424,Z3320,Z3320⟩⟩,⟨⟨(R Z692 u16 16),(R Z4436 u102 102),Z7734,(R Z692 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5266 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u120 Z2659 120),Z5740,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3572,Z6574,Z3572,Z3572⟩⟩,⟨⟨Z990,(R Z4583 u100 100),Z990,Z990⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5396 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2959,(R Z5966 u68 68),Z2959,Z2959⟩,⟨Z3816,(R (R Z6807 u28 28) u68 68),Z3816,Z3816⟩⟩,⟨⟨Z1174,Z5073,Z1174,Z1174⟩,⟨(R Z2215 u47 47),Z5518,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3081,(R Z6146 u71 71),Z3081,Z3081⟩,⟨Z4184,(R (R (R Z7107 u28 28) u71 71) u88 88),Z4184,Z4184⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4192 u79 79),(R Z7139 u71 71),(R u65 Z19 65)⟩,⟨(R (R Z1198 u71 71) u88 88),Z5086,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2223,(R Z5523 u102 102),Z2223,Z2223⟩,⟨Z3087,(R Z6164 u71 71),Z3087,Z3087⟩⟩,⟨⟨(R Z321 u8 8),Z4317,(R Z7520 u28 28),(R Z321 u8 8)⟩,⟨Z1409,Z5191,Z1409,Z1409⟩,⟨(R u113 Z2515 113),Z5640,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,Z6436,Z3331,Z3331⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4451 u112 112),(R Z7753 u64 64),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1535 93),(R (R Z5274 u79 79) u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2678 u100 100),(R Z5746 u112 112),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3591,Z6584,Z3591,Z3591⟩⟩,⟨⟨Z999,(R (R Z4589 u102 102) u103 103),Z999,Z999⟩,⟨Z1820,(R Z5409 u112 112),Z1820,Z1820⟩,⟨Z2973,(R Z5980 u68 68),Z2973,Z2973⟩,⟨Z3830,(R (R Z6820 u68 68) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4220 u79 79) u102 102),(R (R Z7227 u28 28) u88 88),(R u1 Z38 1)⟩,⟨(R u93 Z1281 93),Z5109,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2250,(R Z5545 u100 100),Z2250,Z2250⟩,⟨Z3104,Z6238,Z3104,Z3104⟩⟩,⟨⟨Z491,(R Z4351 u112 112),(R Z7582 u28 28),Z491⟩,⟨(R Z1463 u76 76),(R (R Z5212 u79 79) u100 100),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2549 113),Z5662,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3388,(R Z6474 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z900,(R Z4481 u103 103),Z7835,Z900⟩,⟨(R u93 Z1590 93),(R (R Z5304 u79 79) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 Z2764 120),(R (R Z5782 u100 100) u112 112),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3642,(R Z6652 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z1042,(R Z4642 u103 103),Z1042,Z1042⟩,⟨(R (R Z1945 u40 40) u46 46),Z5437,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2994,(R Z6016 u68 68),Z2994,Z2994⟩,⟨Z3877,(R Z6842 u68 68),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4252 u79 79),(R (R Z7332 u28 28) u88 88),(R u1 Z92 1)⟩,⟨Z1348,Z5136,Z1348,Z1348⟩,⟨(R u109 Z2318 109),(R Z5580 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3208,Z6350,Z3208,Z3208⟩⟩,⟨⟨Z525,Z4378,(R (R (R Z7642 u28 28) u64 64) u88 88),Z525⟩,⟨(R u93 Z1487 93),(R Z5232 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2586 49),(R Z5686 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3488,(R Z6510 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z933,(R Z4522 u103 103),Z933,Z933⟩,⟨(R Z1654 u88 88),Z5329,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 Z2818 120),(R Z5816 u102 102),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3718,Z6690,Z3718,Z3718⟩⟩,⟨⟨Z1116,(R Z4704 u112 112),Z1116,Z1116⟩,⟨(R u109 Z2121 109),(R (R Z5468 u100 100) u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3033,(R (R Z6056 u70 70) u88 88),Z3033,Z3033⟩,⟨Z4126,(R (R Z6947 u70 70) u88 88),Z4126,Z4126⟩⟩⟩,⟨⟨⟨Z218,(R Z4276 u100 100),(R Z7394 u64 64),Z218⟩,⟨(R Z1382 u28 28),(R Z5162 u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),Z5606,(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47)⟩,⟨(R u120 Z3295 120),(R Z6397 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4416,(R Z7688 u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1503 29),(R (R Z5250 u79 79) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2626,(R Z5719 u102 102),Z2626,Z2626⟩,⟨Z3542,Z6546,Z3542,Z3542⟩⟩,⟨⟨Z970,Z4552,Z970,Z970⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5373 u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2895 49),(R Z5866 u112 112),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3765,(R (R Z6742 u68 68) u71 71),Z3765,Z3765⟩⟩,⟨⟨Z1155,(R Z5060 u79 79),Z1155,Z1155⟩,⟨(R u106 Z2188 106),(R Z5501 u112 112),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3052,(R Z6106 u71 71),Z3052,Z3052⟩,⟨(R Z4159 u103 103),(R (R Z7030 u64 64) u70 70),(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4199 u79 79),(R Z7165 u71 71),(R u65 Z24 65)⟩,⟨Z1203,(R Z5093 u102 102),Z1203,Z1203⟩,⟨Z2232,Z5529,Z2232,Z2232⟩,⟨Z3091,(R Z6186 u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z415 1),Z4326,(R Z7551 u64 64),(R u1 Z415 1)⟩,⟨Z1440,(R Z5195 u79 79),Z1440,Z1440⟩,⟨(R u113 Z2521 113),(R Z5645 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,(R Z6448 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u79 79) 80) u112 112),Z4462,Z7777,(R (R u80 (R (R Z826 u76 76) u79 79) 80) u112 112)⟩,⟨(R u29 Z1555 29),(R (R (R Z5280 u79 79) u102 102) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2719 113),(R (R Z5755 u100 100) u102 102),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3613,Z6592,Z3613,Z3613⟩⟩,⟨⟨Z1008,(R (R Z4603 u102 102) u112 112),Z1008,Z1008⟩,⟨Z1827,Z5419,Z1827,Z1827⟩,⟨Z2979,(R (R Z5988 u28 28) u68 68),Z2979,Z2979⟩,⟨Z3852,(R (R Z6825 u68 68) u88 88),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4232 u79 79),(R (R Z7247 u28 28) u64 64),(R u1 Z42 1)⟩,⟨Z1304,Z5114,Z1304,Z1304⟩,⟨(R u12 Z2260 12),(R (R Z5554 u102 102) u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6252 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u106 Z503 106),Z4360,Z7612,(R u106 Z503 106)⟩,⟨(R u29 Z1469 29),(R (R Z5217 u79 79) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2553 113),(R Z5669 u100 100),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,(R Z6482 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z907,(R Z4495 u112 112),Z7846,Z907⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5311 u79 79),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2778,(R (R Z5793 u102 102) u103 103),Z2778,Z2778⟩,⟨Z3651,Z6660,Z3651,Z3651⟩⟩,⟨⟨Z1065,(R Z4676 u112 112),Z1065,Z1065⟩,⟨Z1996,Z5443,Z1996,Z1996⟩,⟨Z3005,(R Z6024 u68 68),Z3005,Z3005⟩,⟨Z3881,(R Z6851 u68 68),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4258,(R Z7341 u88 88),(R u1 Z102 1)⟩,⟨Z1354,(R Z5140 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2322 109),(R Z5589 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6358 u28 28),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4384 u100 100),(R Z7654 u88 88),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1491 93),(R Z5236 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2590 49),Z5697,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3496,(R Z6518 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z944,Z4532,Z944,Z944⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5337,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2867 120),(R (R Z5829 u103 103) u112 112),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3733,(R Z6708 u64 64),Z3733,Z3733⟩⟩,⟨⟨Z1139,Z4722,Z1139,Z1139⟩,⟨(R u106 Z2174 106),(R Z5478 u102 102),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3038,(R Z6066 u70 70),Z3038,Z3038⟩,⟨Z4133,(R (R Z6958 u64 64) u70 70),Z4133,Z4133⟩⟩⟩,⟨⟨⟨Z256,(R Z4284 u103 103),(R Z7500 u64 64),Z256⟩,⟨Z1386,(R (R Z5167 u103 103) u112 112),Z1386,Z1386⟩,⟨(R u49 Z2490 49),(R Z5616 u100 100),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3303,(R Z6404 u88 88),Z3303,Z3303⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4424,(R (R Z7704 u28 28) u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),(R Z5256 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2648,(R Z5724 u102 102),Z2648,Z2648⟩,⟨Z3550,Z6554,Z3550,Z3550⟩⟩,⟨⟨Z980,(R Z4568 u100 100),Z980,Z980⟩,⟨Z1783,(R Z5379 u100 100),Z1783,Z1783⟩,⟨(R u113 Z2933 113),Z5926,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3774,(R (R Z6763 u64 64) u68 68),Z3774,Z3774⟩⟩,⟨⟨Z1161,(R (R Z5064 u79 79) u102 102),Z1161,Z1161⟩,⟨Z2199,Z5509,Z2199,Z2199⟩,⟨Z3066,(R (R Z6122 u71 71) u88 88),Z3066,Z3066⟩,⟨(R Z4169 u112 112),(R Z7059 u71 71),(R Z4169 u112 112),(R Z4169 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4204 u79 79),(R Z7176 u88 88),(R u65 Z29 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5100,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2237,(R Z5534 u103 103),Z2237,Z2237⟩,⟨Z3096,Z6194,Z3096,Z3096⟩⟩,⟨⟨Z455,(R Z4336 u102 102),Z7564,Z455⟩,⟨Z1446,(R (R Z5203 u79 79) u112 112),Z1446,Z1446⟩,⟨(R u49 Z2525 49),Z5652,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R Z6454 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4467,(R Z7786 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2742,(R (R Z5765 u100 100) u103 103),Z2742,Z2742⟩,⟨Z3618,Z6630,Z3618,Z3618⟩⟩,⟨⟨Z1024,(R Z4616 u102 102),Z1024,Z1024⟩,⟨Z1834,(R Z5423 u103 103),Z1834,Z1834⟩,⟨Z2985,(R Z5996 u68 68),Z2985,Z2985⟩,⟨Z3861,(R (R Z6830 u28 28) u68 68),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4242 u79 79),(R Z7308 u88 88),(R u65 Z69 65)⟩,⟨Z1324,(R Z5122 u112 112),Z1324,Z1324⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5560 u103 103),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3158,Z6268,Z3158,Z3158⟩⟩,⟨⟨Z512,Z4368,Z7625,Z512⟩,⟨(R u29 Z1473 29),(R Z5222 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2557 113),(R (R Z5675 u102 102) u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,(R (R Z6489 u64 64) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z922,Z4507,Z922,Z922⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5317 u100 100),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2802,(R Z5804 u102 102),Z2802,Z2802⟩,⟨Z3680,Z6668,Z3680,Z3680⟩⟩,⟨⟨(R u93 Z1082 93),Z4688,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2003 u47 47),(R Z5449 u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3020,(R (R Z6032 u70 70) u71 71),Z3020,Z3020⟩,⟨Z3885,(R (R Z6868 u64 64) u68 68),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4265,(R Z7347 u28 28),(R u65 Z129 65)⟩,⟨Z1358,Z5147,Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z5595,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3258,Z6368,Z3258,Z3258⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4401 u112 112),(R Z7669 u88 88),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),(R Z5241 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2604 113),Z5705,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3505,(R Z6526 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z957,Z4542,Z957,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5351,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z5836 u103 103),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,⟨Z3756,(R (R (R Z6719 u68 68) u70 70) u88 88),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z4727,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u106 Z2178 106),(R (R Z5483 u103 103) u112 112),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3044,(R Z6080 u70 70),Z3044,Z3044⟩,⟨Z4140,(R (R Z6973 u70 70) u88 88),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4302,(R Z7505 u88 88),(R Z268 u8 8)⟩,⟨Z1395,(R Z5178 u112 112),Z1395,Z1395⟩,⟨(R u113 Z2506 113),(R Z5622 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,Z6412,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4432 u100 100),(R Z7725 u28 28),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5262 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2652,(R Z5730 u103 103),Z2652,Z2652⟩,⟨Z3566,(R Z6566 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z986,(R Z4578 u100 100),Z986,Z986⟩,⟨Z1789,(R Z5387 u102 102),Z1789,Z1789⟩,⟨Z2950,(R (R Z5960 u68 68) u71 71),Z2950,Z2950⟩,⟨Z3799,(R (R Z6795 u28 28) u68 68),Z3799,Z3799⟩⟩,⟨⟨Z1169,(R Z5070 u79 79),Z1169,Z1169⟩,⟨(R Z2211 u47 47),(R Z5513 u103 103),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6132 u71 71),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩,⟨Z4180,(R Z7100 u71 71),Z4180,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4211 u79 79),Z7212,(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),Z5104,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2241,Z5540,Z2241,Z2241⟩,⟨Z3100,Z6218,Z3100,Z3100⟩⟩,⟨⟨Z465,Z4346,(R Z7572 u88 88),Z465⟩,⟨Z1454,(R Z5208 u79 79),Z1454,Z1454⟩,⟨(R u49 Z2529 49),Z5657,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3373,(R Z6466 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4471,(R Z7822 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5298 u79 79) u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2754,(R Z5777 u100 100),Z2754,Z2754⟩,⟨Z3633,Z6640,Z3633,Z3633⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z4631 u103 103) u112 112),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u45 Z1885 45),Z5431,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u106 Z2989 106),(R Z6008 u68 68),(R u106 Z2989 106),(R u106 Z2989 106)⟩,⟨Z3873,(R (R Z6835 u28 28) u68 68),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z88,(R Z4247 u79 79),(R Z7321 u28 28),Z88⟩,⟨(R Z1330 u28 28),(R Z5129 u102 102),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2314 109),Z5575,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6278,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u12 Z518 12),Z4373,(R (R Z7637 u28 28) u88 88),(R u12 Z518 12)⟩,⟨(R u29 Z1483 29),(R (R Z5226 u79 79) u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2576 49),(R Z5681 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3463,(R Z6496 u28 28),Z3463,Z3463⟩⟩,⟨⟨Z929,Z4512,Z929,Z929⟩,⟨(R u80 Z1642 80),Z5324,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2809 u56 56),(R (R Z5809 u102 102) u112 112),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3703,Z6676,Z3703,Z3703⟩⟩,⟨⟨Z1107,(R Z4699 u112 112),Z1107,Z1107⟩,⟨(R Z2107 u42 42),Z5458,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3029,(R Z6046 u70 70),Z3029,Z3029⟩,⟨Z3963,(R Z6876 u68 68),Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4272,Z7364,(R u12 Z156 12)⟩,⟨Z1375,(R Z5156 u100 100),Z1375,Z1375⟩,⟨(R u109 Z2365 109),(R Z5599 u102 102),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3263,Z6382,Z3263,Z3263⟩⟩,⟨⟨(R u12 Z574 12),Z4410,(R (R Z7684 u64 64) u88 88),(R u12 Z574 12)⟩,⟨(R u93 Z1499 93),(R Z5246 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2614 113),(R Z5711 u100 100),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3528,Z6534,Z3528,Z3528⟩⟩,⟨⟨Z962,Z4547,Z962,Z962⟩,⟨(R Z1733 u42 42),(R Z5358 u112 112),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R Z5856 u112 112),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩,⟨Z3761,(R (R (R Z6730 u64 64) u68 68) u70 70),Z3761,Z3761⟩⟩,⟨⟨Z1149,Z4732,Z1149,Z1149⟩,⟨(R u106 Z2184 106),Z5496,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3048,(R Z6088 u70 70),Z3048,Z3048⟩,⟨Z4148,(R Z7003 u70 70),Z4148,Z4148⟩⟩⟩,⟨⟨⟨Z316,Z4313,(R Z7513 u28 28),Z316⟩,⟨Z1404,(R Z5184 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2511 113),(R (R Z5627 u103 103) u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3323,Z6426,Z3323,Z3323⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4440 u103 103),Z7735,(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1531 93),(R Z5267 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u120 Z2661 120),Z5741,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3574,Z6576,Z3574,Z3574⟩⟩,⟨⟨Z992,(R Z4584 u100 100),Z992,Z992⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5403 u112 112),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2961,(R Z5968 u68 68),Z2961,Z2961⟩,⟨Z3818,(R Z6808 u68 68),Z3818,Z3818⟩⟩,⟨⟨Z1187,Z5074,Z1187,Z1187⟩,⟨Z2219,Z5519,Z2219,Z2219⟩,⟨Z3082,(R Z6148 u71 71),Z3082,Z3082⟩,⟨Z4186,(R (R Z7111 u71 71) u88 88),Z4186,Z4186⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31980 ok31980)
