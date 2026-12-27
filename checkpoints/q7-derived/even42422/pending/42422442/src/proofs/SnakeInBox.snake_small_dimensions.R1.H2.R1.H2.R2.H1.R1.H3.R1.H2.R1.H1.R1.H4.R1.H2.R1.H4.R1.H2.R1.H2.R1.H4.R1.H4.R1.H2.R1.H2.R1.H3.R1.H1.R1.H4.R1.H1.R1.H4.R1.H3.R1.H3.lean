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
private def s21787 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 6641611578635998052380) (lf 286725) (lf 286725)) (node (lf 12282405043) (lf 90170355646472) (lf 12282405043) (lf 12282405043)) (node (lf 1876131) (lf 1044943972181000200) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 10134659219) (lf 1116979577060163614) (lf 10134659219) (lf 10134659219)) (node (lf 1548467) (lf 129752774836238) (lf 1548467) (lf 1548467)) (node (lf 1117020816129425576) (lf 1153012775078117412) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342691)) (node (node (lf 303139) (lf 1144008871808434220) (lf 303139) (lf 303139)) (node (lf 12953559225) (lf 138001863180336) (lf 12953559225) (lf 12953559225)) (node (lf 16980549861) (lf 1153040265016705092) (lf 16980549861) (lf 16980549861)) (lf 783718697226534947)) (node (node (lf 101716168335525) (lf 9150548930943806783542) (lf 101716168335525) (lf 101716168335525)) (node (lf 1098999269854691524) (lf 1062977065811017832) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 9445854497302006923448) (lf 100060793167926))) (node (node (node (lf 7158066364012550996100) (lf 85767142080540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702859493557) (lf 129752774836232) (lf 134702859493557) (lf 134702859493557)) (node (lf 7315693605) (lf 108856349163532) (lf 7315693605) (lf 7315693605)) (lf 3244337)) (node (node (lf 2080563219) (lf 774711499716657192) (lf 2080563219) (lf 2080563219)) (node (lf 4362575917) (lf 882790749182656534) (lf 4362575917) (lf 4362575917)) (node (lf 15906676909) (lf 9076861023945032040484) (lf 15906676909) (lf 15906676909)) (lf 3449251)) (node (node (lf 125905692598437) (lf 819750794927980590) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 17181925424) (lf 1630279) (lf 1630279)) (node (lf 136905775538359) (lf 1153052362060709992) (lf 136905775538359) (lf 136905775538359)) (lf 783720896249823267)) (node (node (lf 15772016811) (lf 1116998268757999680) (lf 15772016811) (lf 15772016811)) (node (lf 135804116164807) (lf 1130537662861443182) (lf 135804116164807) (lf 135804116164807)) (lf 2089087) (lf 13086851144))) (node (node (node (lf 1105927) (lf 9297915704756752678942) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578662) (lf 137999715434508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7449944167) (lf 1044926379994693646) (lf 7449944167) (lf 7449944167)) (lf 3375425)) (node (node (lf 819742003734659206) (lf 864783493874843688) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 138001058660388) (lf 12684992669) (lf 12684992669)) (node (lf 17248936173) (lf 17181376560) (lf 17248936173) (lf 17248936173)) (lf 774708756574732316)) (node (node (lf 30239724199943) (lf 1144009971320078382) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 1130512371275055172) (lf 40136939708425) (lf 40136939708425)) (lf 9372063017957968232630) (lf 1116987276527599660)) (node (node (lf 1062952877763674276) (lf 117653516173388) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16644776150) (lf 747678904554258440) (lf 16644776150) (lf 16644776150)) (lf 17249050817) (lf 138546787237955))) (node (node (node (lf 9740205152082650513412) (lf 810734799580200990) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136902151184567) (lf 138005084798988) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577781927) (lf 140747420860436) (lf 16577781927) (lf 16577781927)) (lf 3342663)) (node (node (lf 1269907) (lf 783720898397323308) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 882796796832153638) (lf 17114341567) (lf 17114341567)) (node (lf 9224480056519836713138) (lf 1044942878038360132) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 783715955963707422)) (node (node (lf 8486322024707362447522) (lf 963869282746941492) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1761491) (lf 1062958374113345606) (lf 1761491) (lf 1761491)) (lf 141303956299993) (lf 107214061436974)) (node (node (lf 104465350082726) (lf 1135043453861691470) (lf 104465350082726) (lf 104465350082726)) (node (lf 1040481) (lf 127550328537096) (lf 1040481) (lf 1040481)) (lf 3293449) (lf 1135043456478969976)))) (node (node (node (node (lf 1204357) (lf 783712103512260636) (lf 1204357) (lf 1204357)) (node (lf 16308920467) (lf 10402267144) (lf 16308920467) (lf 16308920467)) (node (lf 1892515) (lf 1071984262045827080) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 29139004465171) (lf 1116979577060179998) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564851) (lf 738675560972320788) (lf 1564851) (lf 1564851)) (node (lf 15772246187) (lf 972867685371478052) (lf 15772246187) (lf 15772246187)) (lf 3309929)) (node (node (lf 1351843) (lf 1144008871808450604) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 138003205521456) (lf 565315) (lf 565315)) (node (lf 9298276040563618513076) (lf 8707836089169320017990) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 819747494782369827)) (node (node (lf 101166412513444) (lf 9372062982216054931510) (lf 101166412513444) (lf 101166412513444)) (node (lf 1098999269451923604) (lf 1099005862830047336) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2056435) (lf 1144014371850010678))) (node (node (node (lf 2483101701) (lf 85768350056476) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 134150821412872) (lf 134702322458773) (lf 134702322458773)) (node (lf 15906709733) (lf 17181376524) (lf 15906709733) (lf 15906709733)) (lf 3326259)) (node (node (lf 5838659591) (lf 9150359772062875484200) (lf 5838659591) (lf 5838659591)) (node (lf 4094074909) (lf 1044920335768289302) (lf 4094074909) (lf 4094074909)) (node (lf 69826438324303) (lf 140748628820006) (lf 69826438324303) (lf 69826438324303)) (lf 3391869)) (node (node (lf 99517413499013) (lf 9371765740242601426990) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 138001998348358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905775440087) (lf 1153056760375722092) (lf 136905775440087) (lf 136905775440087)) (lf 810742501865848876)) (node (node (lf 26941055131685) (lf 6443073608) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108004270019068054) (lf 140754334695542) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9445881521099734106302) (lf 139648916504648))) (node (node (node (lf 4764803079) (lf 774706002561171486) (lf 4764803079) (lf 4764803079)) (node (lf 101717107859607) (lf 12349300748) (lf 101717107859607) (lf 101717107859607)) (node (lf 7449927751) (lf 129749620228110) (lf 7449927751) (lf 7449927751)) (lf 3506497)) (node (node (lf 963870386419851398) (lf 1116985074618269736) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 972867689868099620) (lf 1564735) (lf 1564735)) (node (lf 2105583) (lf 972886377069330480) (lf 2105583) (lf 2105583)) (lf 89620667285532)) (node (node (lf 88859811084653856798556166) (lf 1144009971320225838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 1062957274601717828) (lf 57730333745221) (lf 57730333745221)) (lf 2039929) (lf 810743601377476654)) (node (node (lf 129754989961380) (lf 117654187327564) (lf 129754989961380) (lf 129754989961380)) (node (lf 1810587) (lf 90163174998024) (lf 1810587) (lf 1810587)) (lf 3187075) (lf 139651063988302))) (node (node (node (lf 24740957888523) (lf 819741998432305182) (lf 24740957888523) (lf 24740957888523)) (node (lf 136901614280873) (lf 90170355646478) (lf 136901614280873) (lf 136901614280873)) (node (lf 66527500509225) (lf 9076861015148939018260) (lf 66527500509225) (lf 66527500509225)) (lf 3359063)) (node (node (lf 156134677913620) (lf 7896026213243641315372) (lf 156134677913620) (lf 156134677913620)) (node (lf 12819226783) (lf 1130522264866586662) (lf 12819226783) (lf 12819226783)) (node (lf 68727597867061) (lf 140750777417798) (lf 68727597867061) (lf 68727597867061)) (lf 86866250719262)) (node (node (lf 1384489) (lf 1144013269855109172) (lf 1384489) (lf 1384489)) (node (lf 16309182611) (lf 1098987171132375110) (lf 16309182611) (lf 16309182611)) (lf 136905775325369) (lf 864790095440904244)) (node (node (lf 130854635823270) (lf 1144031961552781398) (lf 130854635823270) (lf 130854635823270)) (node (lf 712735) (lf 107764488110088) (lf 712735) (lf 712735)) (lf 3293453) (lf 711654508266242076)))) (node (node (node (node (lf 1204359) (lf 7896026204447548293148) (lf 1204359) (lf 1204359)) (node (lf 11363464594523139899412) (lf 107762541953032) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1990819) (lf 140753461166088) (lf 1990819) (lf 1990819)) (lf 3309863)) (node (node (lf 10537312403) (lf 1116979577060327454) (lf 10537312403) (lf 10537312403)) (node (lf 1466539) (lf 891797948303196180) (lf 1466539) (lf 1466539)) (node (lf 68726792478765) (lf 1107975676205858852) (lf 68726792478765) (lf 68726792478765)) (lf 3244399)) (node (node (lf 1351717) (lf 1144008871808598060) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 138004547862576) (lf 1663171) (lf 1663171)) (node (lf 69827109511223) (lf 1153049061244076102) (lf 69827109511223) (lf 69827109511223)) (lf 92369916100648)) (node (node (lf 127555698237606) (lf 105559559340096) (lf 127555698237606) (lf 127555698237606)) (node (lf 48934106488855) (lf 140753058881640) (lf 48934106488855) (lf 48934106488855)) (lf 208915598835772) (lf 107215269249088))) (node (node (node (lf 4630618117) (lf 963856088607408156) (lf 4630618117) (lf 4630618117)) (node (lf 9002839869819446395028) (lf 17181138952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443613413) (lf 140753058463756) (lf 16443613413) (lf 16443613413)) (lf 3506485)) (node (node (lf 47832447049751) (lf 783718699239850024) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 1130534358420930582) (lf 8389107741) (lf 8389107741)) (node (lf 13503516619794991923246) (lf 1153030367398641702) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506557)) (node (node (lf 6641602578041397330052) (lf 95662746697774) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 129754721378412) (lf 127008023044231) (lf 127008023044231)) (lf 140204310421687) (lf 107213927055404)) (node (node (lf 59926672416805) (lf 117654187327560) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510288983) (lf 127550328242184) (lf 6510288983) (lf 6510288983)) (lf 141304359002361) (lf 10939531340))) (node (node (node (lf 4764917767) (lf 9297933719155262193694) (lf 4764917767) (lf 4764917767)) (node (lf 7010591510958326464662) (lf 138001997414412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6912794663) (lf 1071975465952673806) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 5972877321) (lf 92365419823144) (lf 5972877321) (lf 5972877321)) (node (lf 8523358271) (lf 1130533259848810532) (lf 8523358271) (lf 8523358271)) (node (lf 2105577) (lf 1044953867785797680) (lf 2105577) (lf 2105577)) (lf 89620667432988)) (node (node (lf 96218610196615) (lf 864790090944610356) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101532535098123517960) (lf 1130537660042870852) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 66528306077785) (lf 95668450951214)) (node (node (lf 61026184060967) (lf 1144050653250650188) (lf 61026184060967) (lf 61026184060967)) (node (lf 2056395) (lf 101166210138120) (lf 2056395) (lf 2056395)) (lf 3293443) (lf 136347495694403))) (node (node (node (lf 9887652997285959254020) (lf 9371765731446508404766) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1116994424628740264) (lf 16844718094) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 108807751456828358694338600) (lf 882787994900496406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473761)) (node (node (lf 1288063580368977934) (lf 864785692898099244) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702576) (lf 1071947981182058534) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136905641320629) (lf 1108015263054217324) (lf 136905641320629) (lf 136905641320629)) (lf 89620801650718)) (node (node (lf 26940786663433) (lf 963870381587365942) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832836805) (lf 140754334302278) (lf 14832836805) (lf 14832836805)) (lf 136905641238713) (lf 107214463942708)) (node (node (lf 35737416622121) (lf 9372081032898448162936) (lf 35737416622121) (lf 35737416622121)) (node (lf 23623114840) (lf 129754720993288) (lf 23623114840) (lf 23623114840)) (lf 3424537) (lf 6346436651858344083484)))) (node (node (node (node (lf 1335435) (lf 864776896805077020) (lf 1335435) (lf 1335435)) (node (lf 101716973740197) (lf 118757658394632) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852597349) (lf 972867685371379724) (lf 7852597349) (lf 7852597349)) (lf 3457325)) (node (node (lf 12147990677) (lf 9372062969021915398174) (lf 12147990677) (lf 12147990677)) (node (lf 2056363) (lf 1130534358286712852) (lf 2056363) (lf 2056363)) (node (lf 13429720636300764741676) (lf 140749837729828) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3162487)) (node (node (lf 88255274414891845003001860) (lf 810743595673223214) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 138005084799024) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 113039213253971786519593046) (lf 1153049062452035672) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 92365419733032)) (node (node (lf 11745468587) (lf 1116998268757852224) (lf 11745468587) (lf 11745468587)) (node (lf 119311441748119) (lf 1099008061853302892) (lf 119311441748119) (lf 119311441748119)) (lf 9445872513900345131196) (lf 1116998271643877440))) (node (node (node (lf 11074183301) (lf 9372062967922403770396) (lf 11074183301) (lf 11074183301)) (node (lf 30239992635415) (lf 85222083428364) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443547813) (lf 1071939182068416526) (lf 16443547813) (lf 16443547813)) (lf 3359035)) (node (node (lf 100615985488007) (lf 819747495990444072) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980123837) (lf 1130494776941264932) (lf 16980123837) (lf 16980123837)) (node (lf 16040911023) (lf 9076861025044543668262) (lf 16040911023) (lf 16040911023)) (lf 95668450910254)) (node (node (lf 8412526040113556504708) (lf 95663954690094) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 138005085356148) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140204310192311) (lf 963864889196724268)) (node (node (lf 90673421238059478307651620) (lf 138546787385416) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510288969) (lf 107756703039496) (lf 6510288969) (lf 6510288969)) (lf 141304358969537) (lf 6443089987))) (node (node (node (lf 13356032135) (lf 783713203023888414) (lf 13356032135) (lf 13356032135)) (node (lf 106115288719541) (lf 129752774836236) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577847527) (lf 828744804740546580) (lf 16577847527) (lf 16577847527)) (lf 3162439)) (node (node (lf 153937533648904) (lf 1144006672785342504) (lf 153937533648904) (lf 153937533648904)) (node (lf 8523341871) (lf 140754334023716) (lf 8523341871) (lf 8523341871)) (node (lf 7852679219) (lf 1108015258624950320) (lf 7852679219) (lf 7852679219)) (lf 1134996726765027356)) (node (node (lf 127004935774343) (lf 98962489573428) (lf 127004935774343) (lf 127004935774343)) (node (lf 182526178598980) (lf 972886381565771846) (lf 182526178598980) (lf 182526178598980)) (lf 141303956300021) (lf 107214061289518)) (node (node (lf 91276186993368266130636814) (lf 1144031961552699470) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1810589) (lf 12348424200) (lf 1810589) (lf 1810589)) (lf 3547567) (lf 138551552344160))) (node (node (node (lf 9961448981879698046982) (lf 1116979577060130846) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516147) (lf 108862053597198) (lf 516147) (lf 516147)) (node (lf 15638257833) (lf 1153049058022850582) (lf 15638257833) (lf 15638257833)) (lf 3162467)) (node (node (lf 1581215) (lf 94564443029548) (lf 1581215) (lf 1581215)) (node (lf 175926223028272) (lf 140754334040102) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980582645) (lf 7969885260326791331908) (lf 16980582645) (lf 16980582645)) (lf 1134996726899245086)) (node (node (lf 57727649128485) (lf 1144014369366573110) (lf 57727649128485) (lf 57727649128485)) (node (lf 14564237461) (lf 1071975468972752984) (lf 14564237461) (lf 14564237461)) (lf 136904835801273) (lf 107214464090164)) (node (node (lf 1369129474381430824) (lf 16844439560) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 106994141370981130044981282) (lf 972885277557686280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473693) (lf 774704902915325980))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783712101901647900) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148170899) (lf 137999715434504) (lf 12148170899) (lf 12148170899)) (node (lf 1925351) (lf 140750776483848) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 1144001175227039774) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 130852286480398) (lf 1548459) (lf 1548459)) (node (lf 7449976939) (lf 101166076002340) (lf 7449976939) (lf 7449976939)) (lf 3178857)) (node (node (lf 319523) (lf 963864884029276204) (lf 319523) (lf 319523)) (node (lf 17248559293) (lf 108862053597232) (lf 17248559293) (lf 17248559293)) (node (lf 139104664461493) (lf 1153049061109858372) (lf 139104664461493) (lf 139104664461493)) (lf 783718705078321192)) (node (node (lf 128104447402149) (lf 1116992771199860790) (lf 128104447402149) (lf 128104447402149)) (node (lf 990910679371776148) (lf 1130533264412213352) (lf 990910679371776148) (lf 990910679371776148)) (lf 9445854496202495295672) (lf 100066497658934))) (node (node (node (lf 1089541) (lf 85768350040092) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 138004547862536) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852564549) (lf 118753161773068) (lf 7852564549) (lf 7852564549)) (lf 3309873)) (node (node (lf 3691175955) (lf 774711499985092648) (lf 3691175955) (lf 3691175955)) (node (lf 4362575901) (lf 1130511268676403222) (lf 4362575901) (lf 4362575901)) (node (lf 16980484269) (lf 101166210220070) (lf 16980484269) (lf 16980484269)) (lf 3187075)) (node (node (lf 99517145063557) (lf 7896026214343152943150) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834058006599) (lf 107764488822852) (lf 47834058006599) (lf 47834058006599)) (node (lf 140204444672231) (lf 1153056760107286632) (lf 140204444672231) (lf 140204444672231)) (lf 783720904101576748)) (node (node (lf 15771984011) (lf 1135012667535917120) (lf 15771984011) (lf 15771984011)) (node (lf 135804116066455) (lf 1130538762373087342) (lf 135804116066455) (lf 135804116066455)) (lf 1720444884563640382) (lf 13086867528))) (node (node (node (lf 1006706695) (lf 6420241643651337650206) (lf 1006706695) (lf 1006706695)) (node (lf 11437512784544503578646) (lf 91269867290636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7986815079) (lf 140748628738062) (lf 7986815079) (lf 7986815079)) (lf 3408193)) (node (node (lf 963857191810515078) (lf 92364077596712) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091053) (lf 882795697320525860) (lf 16980091053) (lf 16980091053)) (node (lf 1958125) (lf 891820483057057840) (lf 1958125) (lf 1958125)) (lf 783715955829489692)) (node (node (lf 56628540203047) (lf 963865984212058158) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745223) (lf 1130522266879852612) (lf 57730333745223) (lf 57730333745223)) (lf 9150697582724241866934) (lf 1116987273641484332)) (node (node (lf 129753983303844) (lf 6443089996) (lf 129753983303844) (lf 129753983303844)) (node (lf 1810643) (lf 101165002031112) (lf 1810643) (lf 1810643)) (lf 17249018049) (lf 138551552344142))) (node (node (node (lf 1006739467) (lf 810734800788160542) (lf 1006739467) (lf 1006739467)) (node (lf 136901614297257) (lf 17181925388) (lf 136901614297257) (lf 136901614297257)) (node (lf 15503777959) (lf 972878684514615316) (lf 15503777959) (lf 15503777959)) (lf 3457353)) (node (node (lf 1269899) (lf 783720899605282860) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 1130511269750145062) (lf 12819292335) (lf 12819292335)) (node (lf 2007157) (lf 140750643200068) (lf 2007157) (lf 2007157)) (lf 810737553727979550)) (node (node (lf 8486285992611741450374) (lf 9298122882434240004148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1990867) (lf 1130533262130511942) (lf 1990867) (lf 1990867)) (lf 141303956299961) (lf 1116988376039227438)) (node (node (lf 1071961176664260774) (lf 1144052852273938510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794655) (lf 129749620228104) (lf 794655) (lf 794655)) (lf 3326217) (lf 1144052854756982908)))) (node (node (node (node (lf 1335429) (lf 9150368772665060474908) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 16844718088) (lf 1482805) (lf 1482805)) (node (lf 1990891) (lf 140753058463752) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 1946329093) (lf 1134993975838097438) (lf 1946329093) (lf 1946329093)) (node (lf 1564843) (lf 85222083657748) (lf 1564843) (lf 1564843)) (node (lf 9224444023324234301610) (lf 1044925280483147812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342697)) (node (node (lf 1368227) (lf 963864884700430380) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 127553751547952) (lf 581699) (lf 581699)) (node (lf 2023543) (lf 1153040265150922822) (lf 2023543) (lf 2023543)) (lf 864783498371137576)) (node (node (lf 1044936279962468516) (lf 105559559307328) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1098999269854576788) (lf 1130537662458789992) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2056427) (lf 107215269232704))) (node (node (node (lf 4630585349) (lf 1116978477548552220) (lf 4630585349) (lf 4630585349)) (node (lf 6936804533563976614036) (lf 138005084798984) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443580645) (lf 1044943972181000204) (lf 16443580645) (lf 16443580645)) (lf 3391797)) (node (node (lf 5838921751) (lf 9371720700947792756776) (lf 5838921751) (lf 5838921751)) (node (lf 8389107765) (lf 1130531059885998102) (lf 8389107765) (lf 8389107765)) (node (lf 69826438324271) (lf 1044936279760633894) (lf 69826438324271) (lf 69826438324271)) (lf 3416479)) (node (node (lf 125906229502117) (lf 864786792409727022) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 138003206307928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905775440055) (lf 864785697394393132)) (node (node (lf 26941055131661) (lf 117653516173384) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108003719927611542) (lf 3221323784) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153061709118619838) (lf 5235114051))) (node (node (node (lf 2617368583) (lf 7895981169550786134046) (lf 2617368583) (lf 2617368583)) (node (lf 135802102669479) (lf 16845832204) (lf 135802102669479) (lf 135802102669479)) (node (lf 7449927719) (lf 17180262414) (lf 7449927719) (lf 7449927719)) (lf 3522881)) (node (node (lf 7896026205551422750854) (lf 1134999473396187176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 1044925283906158628) (lf 4362592311) (lf 4362592311)) (node (lf 17248919785) (lf 1044943972181000240) (lf 17248919785) (lf 17248919785)) (lf 85767142006812)) (node (node (lf 88859811120682653817520134) (lf 7896026217641687826484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 1130533261996294212) (lf 48933166948361) (lf 48933166948361)) (lf 66528440393833) (lf 819750800632234030)) (node (node (lf 1433647) (lf 136347495694412) (lf 1433647) (lf 1433647)) (node (lf 1728715) (lf 101166075904008) (lf 1728715) (lf 1728715)) (lf 3195139) (lf 117654187327555))) (node (node (node (lf 42333143932939) (lf 819741998700740638) (lf 42333143932939) (lf 42333143932939)) (node (lf 136902151184553) (lf 91269867290638) (lf 136902151184553) (lf 136902151184553)) (node (lf 13282196222757368004680) (lf 738672805482364950) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3318163)) (node (node (lf 156134677913612) (lf 819749696624312364) (lf 156134677913612) (lf 156134677913612)) (node (lf 17114325167) (lf 1044926383417786406) (lf 17114325167) (lf 17114325167)) (node (lf 13724936103172250681444) (lf 140751985377368) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107212987531294)) (node (node (lf 26940786663461) (lf 9372062981116543303732) (lf 26940786663461) (lf 26940786663461)) (node (lf 16443449555) (lf 1130537660177088582) (lf 16443449555) (lf 16443449555)) (lf 141303956283609) (lf 107214463926324)) (node (node (lf 1071961176664260774) (lf 1135043453861691488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1040463) (lf 108863999754248) (lf 1040463) (lf 1040463)) (lf 3162383) (lf 711654509474201628)))) (node (node (node (node (lf 1335431) (lf 819740900531290140) (lf 1335431) (lf 1335431)) (node (lf 11363716799950764785700) (lf 138001863180296) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8929278100447367282850) (lf 90163174998028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247)) (node (node (lf 12147925139) (lf 1134993975838244894) (lf 12147925139) (lf 12147925139)) (node (lf 1466523) (lf 1044920335634071572) (lf 1466523) (lf 1466523)) (node (lf 68726792429645) (lf 140748494602276) (lf 68726792429645) (lf 68726792429645)) (lf 3285391)) (node (node (lf 29140078370853) (lf 9372062976718496792620) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 130852286480432) (lf 1728707) (lf 1728707)) (node (lf 66528440279127) (lf 9076861042636729712710) (lf 66528440279127) (lf 66528440279127)) (lf 107213658619944)) (node (node (lf 127555698237604) (lf 1144019866924712000) (lf 127555698237604) (lf 127555698237604)) (node (lf 65426915254295) (lf 140754334580840) (lf 65426915254295) (lf 65426915254295)) (lf 208915598770236) (lf 105564055797824))) (node (node (node (lf 2483200005) (lf 1116978477548699676) (lf 2483200005) (lf 2483200005)) (node (lf 9002857884217955877012) (lf 17181925384) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15906676933) (lf 1108015258624950284) (lf 15906676933) (lf 15906676933)) (lf 3359031)) (node (node (lf 100615985488019) (lf 783718700582027304) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 140747891458070) (lf 12953559221) (lf 12953559221)) (node (lf 17114718443) (lf 8560262118987189125158) (lf 17114718443) (lf 17114718443)) (lf 3539325)) (node (node (lf 8412526040113757855906) (lf 963865983540854830) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126458200121538) (lf 138004548485228) (lf 126458200121538) (lf 126458200121538)) (lf 135805995245751) (lf 94568939372588)) (node (node (lf 59926672416781) (lf 1117010363385823304) (lf 59926672416781) (lf 59926672416781)) (node (lf 66526426882121) (lf 17179967496) (lf 66526426882121) (lf 66526426882121)) (lf 17249067261) (lf 6443073603))) (node (node (node (lf 4765048839) (lf 9371720695450234617886) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925158) (lf 118757658394636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040927463) (lf 140753058463758) (lf 16040927463) (lf 16040927463)) (lf 3227973)) (node (node (lf 5972860937) (lf 963862685677174824) (lf 5972860937) (lf 5972860937)) (node (lf 4228309039) (lf 1071946881670430756) (lf 4228309039) (lf 4228309039)) (node (lf 140753462198504) (lf 1071975465952673840) (lf 140753462198504) (lf 140753462198504)) (lf 85768349966364)) (node (node (lf 127005338443943) (lf 98962489540660) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772246155) (lf 1130538759554515012) (lf 15772246155) (lf 15772246155)) (lf 1693419988264583256) (lf 107214061240366)) (node (node (lf 61026184060943) (lf 117654187327566) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663131) (lf 882796790993436680) (lf 1663131) (lf 1663131)) (lf 3350935) (lf 136352529055840))) (node (node (node (lf 9887797121270128132100) (lf 864777995108745246) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1116998273120780456) (lf 16845832206) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 13282196222757367775272) (lf 1071939182068629526) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490145)) (node (node (lf 104464276209814) (lf 9298023798844391161900) (lf 104464276209814) (lf 104464276209814)) (node (lf 1441187619047702576) (lf 1130534359494672422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980549875) (lf 140753327554668) (lf 16980549875) (lf 16980549875)) (lf 86867861594142)) (node (node (lf 57727649128487) (lf 100062001168438) (lf 57727649128487) (lf 57727649128487)) (node (lf 16443482329) (lf 1044953871208480856) (lf 16443482329) (lf 16443482329)) (lf 136905641107641) (lf 963869287243235380)) (node (node (lf 35737416605737) (lf 10401972232) (lf 35737416605737) (lf 35737416605737)) (node (lf 843877) (lf 130854232637448) (lf 843877) (lf 843877)) (lf 3375389) (lf 6420223628153316507676)))) (node (node (node (node (lf 1597579) (lf 9371810766343270563868) (lf 1597579) (lf 1597579)) (node (lf 99517816152213) (lf 138003205521416) (lf 99517816152213) (lf 99517816152213)) (node (lf 7047258181) (lf 1098968476816801804) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 12147925125) (lf 9372080983420424912926) (lf 12147925125) (lf 12147925125)) (node (lf 2056347) (lf 140754333892628) (lf 2056347) (lf 2056347)) (node (lf 16980484331) (lf 8707755005684329529380) (lf 16980484331) (lf 16980484331)) (lf 3252619)) (node (node (lf 88255274414894044026257412) (lf 810743596881182766) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940559313576148996) (lf 135250333057072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 113038991888536552793096246) (lf 9076861052532334362712) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 107213658783784)) (node (node (lf 11611234443) (lf 1135012667535769664) (lf 11611234443) (lf 11611234443)) (node (lf 135804250415303) (lf 1130537662727225452) (lf 135804250415303) (lf 135804250415303)) (lf 9445872513900345000124) (lf 1135012670153392192))) (node (node (node (lf 13221666949) (lf 6346436652957855711262) (lf 13221666949) (lf 13221666949)) (node (lf 65424633258023) (lf 137998641561612) (lf 65424633258023) (lf 65424633258023)) (node (lf 15369543845) (lf 90163174998030) (lf 15369543845) (lf 15369543845)) (lf 3391803)) (node (node (lf 118208171532423) (lf 7896026211044618059816) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058221) (lf 90170355744804) (lf 12685058221) (lf 12685058221)) (node (lf 17114718383) (lf 1153052357631524902) (lf 17114718383) (lf 17114718383)) (lf 136350381572163)) (node (node (lf 1368103) (lf 963865983540903982) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 138005219573878) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 135805189939383) (lf 94568939520044)) (node (node (lf 90673421238059478307651596) (lf 139646433230920) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8120967257) (lf 127550328258568) (lf 8120967257) (lf 8120967257)) (lf 17249067201) (lf 13087014990))) (node (node (node (lf 108862792450183) (lf 9150368773764572102686) (lf 108862792450183) (lf 108862792450183)) (node (lf 101717107974313) (lf 138004547862540) (lf 101717107974313) (lf 101717107974313)) (node (lf 16040911047) (lf 738671705970737172) (lf 16040911047) (lf 16040911047)) (lf 3211591)) (node (node (lf 153937533632520) (lf 6641611587432091074604) (lf 153937533632520) (lf 153937533632520)) (node (lf 12953575607) (lf 91269867372582) (lf 12953575607) (lf 12953575607)) (node (lf 16577896691) (lf 140753461166128) (lf 16577896691) (lf 16577896691)) (lf 756694358199435294)) (node (node (lf 100617059360903) (lf 98962489589812) (lf 100617059360903) (lf 100617059360903)) (node (lf 182526178598924) (lf 1130522267014070342) (lf 182526178598924) (lf 182526178598924)) (lf 136905775554793) (lf 963865988708352046)) (node (node (lf 91277957943850287122169894) (lf 136347495694414) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16980353181) (lf 107756703318024) (lf 16980353181) (lf 16980353181)) (lf 3178761) (lf 139648916504672))) (node (node (node (lf 9961593105863866925062) (lf 1144001175227007006) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 417835) (lf 118757658394638) (lf 417835) (lf 417835)) (node (lf 16712016101) (lf 9076861016248450646038) (lf 16712016101) (lf 16712016101)) (lf 3195235)) (node (node (lf 1581213) (lf 94563235102764) (lf 1581213) (lf 1581213)) (node (lf 175926223011888) (lf 12349300784) (lf 175926223011888) (lf 175926223011888)) (node (lf 16712114405) (lf 8560181070686570725444) (lf 16712114405) (lf 16712114405)) (lf 1144003926154002462)) (node (node (lf 57727112224777) (lf 100062001217590) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443449493) (lf 1130534362850115672) (lf 16443449493) (lf 16443449493)) (lf 9445854497302812360920) (lf 1116991674574110772)) (node (node (lf 1369129474381414440) (lf 85222083428360) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1892581) (lf 1044942872669356040) (lf 1892581) (lf 1892581)) (lf 3490077) (lf 774704904257503260))))) (node (node (node (node (node (lf 1106053) (lf 783712102304301084) (lf 1106053) (lf 1106053)) (node (lf 16308936883) (lf 91269867290632) (lf 16308936883) (lf 16308936883)) (node (lf 1990887) (lf 1044953867785797640) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 1220629) (lf 963857187447881758) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 138004682096654) (lf 1548443) (lf 1548443)) (node (lf 16040960235) (lf 882795691481890852) (lf 16040960235) (lf 16040960235)) (lf 3211625)) (node (node (lf 352291) (lf 94564443078700) (lf 352291) (lf 352291)) (node (lf 17248559289) (lf 138001997414448) (lf 17248559289) (lf 17248559289)) (node (lf 16980549813) (lf 9076861041537218084932) (lf 16980549813) (lf 16980549813)) (lf 783718698635870248)) (node (node (lf 128105521160359) (lf 1135007169977778230) (lf 128105521160359) (lf 128105521160359)) (node (lf 1098999269854691476) (lf 1071984265065775208) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2072827) (lf 100062001127478))) (node (node (node (lf 872488965) (lf 1144000075715411996) (lf 872488965) (lf 872488965)) (node (lf 134702591025317) (lf 130852286480392) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852564517) (lf 134148203610124) (lf 7852564517) (lf 7852564517)) (lf 3277107)) (node (node (lf 3691241495) (lf 774711500119310376) (lf 3691241495) (lf 3691241495)) (node (lf 8389140541) (lf 891797948437413910) (lf 8389140541) (lf 8389140541)) (node (lf 1135037413930598572) (lf 972868784883105830) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3219847)) (node (node (lf 125906229469349) (lf 819750796135940142) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687883271) (lf 138001864130628) (lf 56630687883271) (lf 56630687883271)) (node (lf 140204444672215) (lf 9076870070726705397868) (lf 140204444672215) (lf 140204444672215)) (lf 783720897659125804)) (node (node (lf 8633859947400709554314) (lf 1144019866924875840) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108004270019068102) (lf 140754334629998) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 141304358953199) (lf 13087014984))) (node (node (node (lf 1543577607) (lf 6641602572536254922782) (lf 1543577607) (lf 1543577607)) (node (lf 11437512780695877238806) (lf 10402267148) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7047274567) (lf 118753161773070) (lf 7047274567) (lf 7047274567)) (lf 3440961)) (node (node (lf 963870386419851410) (lf 963862685005971496) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 891802896575283236) (lf 16980091037) (lf 16980091037)) (node (lf 17248936169) (lf 1044942872669356080) (lf 17248936169) (lf 17248936169)) (lf 878297595318222876)) (node (node (lf 88858040197222780681601030) (lf 1116988373153349678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 1044942876092203076) (lf 48933166964745) (lf 48933166964745)) (lf 9372063017957162926262) (lf 1135001675037114412)) (node (node (lf 129754989961386) (lf 136347495546956) (lf 129754989961386) (lf 129754989961386)) (node (lf 1810635) (lf 140747420631048) (lf 1810635) (lf 1810635)) (lf 1157564759124410560) (lf 139648916504654))) (node (node (node (lf 13624500363) (lf 9297969747952281223198) (lf 13624500363) (lf 13624500363)) (node (lf 106115288703145) (lf 85222083428366) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076870068535266164902) (lf 1153029266679037972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357)) (node (node (lf 1286173) (lf 810742496027377708) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 891803996086911014) (lf 12819292319) (lf 12819292319)) (node (lf 68727597867123) (lf 972886383511928902) (lf 68727597867123) (lf 68727597867123)) (lf 819744752982736926)) (node (node (lf 8486322021408760414342) (lf 1116991671688233012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728659) (lf 1071965573368102982) (lf 1728659) (lf 1728659)) (lf 136905775456473) (lf 1135002774548742190)) (node (node (lf 130853629149350) (lf 1117010363385905238) (lf 130853629149350) (lf 130853629149350)) (node (lf 712783) (lf 130849266073608) (lf 712783) (lf 712783)) (lf 3195149) (lf 6346391615862070296604)))) (node (node (node (node (lf 1597573) (lf 9297942725255005323292) (lf 1597573) (lf 1597573)) (node (lf 64324987412517) (lf 12349300744) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925315) (lf 1108015258624950280) (lf 1925315) (lf 1925315)) (lf 3211559)) (node (node (lf 3557007381) (lf 1144001175227056158) (lf 3557007381) (lf 3557007381)) (node (lf 1564827) (lf 138001058529300) (lf 1564827) (lf 1564827)) (node (lf 1941613) (lf 1071946878650023972) (lf 1941613) (lf 1941613)) (lf 3309933)) (node (node (lf 1400995) (lf 1116987273641721900) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 138004279394352) (lf 1614019) (lf 1614019)) (node (lf 69827109511283) (lf 8707908146763358076998) (lf 69827109511283) (lf 69827109511283)) (lf 92369916067880)) (node (node (lf 127554691580068) (lf 1144019866924679232) (lf 127554691580068) (lf 127554691580068)) (node (lf 1761367) (lf 1108013062084804712) (lf 1761367) (lf 1761367)) (lf 2072701) (lf 105564055650368))) (node (node (node (lf 1409392645) (lf 1134992876326469660) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759972) (lf 135250333057032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15638241477) (lf 1062958370958917644) (lf 15638241477) (lf 15638241477)) (lf 3424565)) (node (node (lf 30238650327059) (lf 6715398561528040243240) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094009373) (lf 1062934734277804054) (lf 4094009373) (lf 4094009373)) (node (lf 69826438094895) (lf 140749837746214) (lf 69826438094895) (lf 69826438094895)) (lf 3441021)) (node (node (lf 125905692565637) (lf 9371810776238875213870) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 127555698122856) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 136905775308983) (lf 107213927022636)) (node (node (lf 59926403964941) (lf 6443089992) (lf 59926403964941) (lf 59926403964941)) (node (lf 1777753) (lf 107756703023112) (lf 1777753) (lf 1777753)) (lf 1153061709118554302) (lf 13086867532))) (node (node (node (lf 4764852231) (lf 774706003769131038) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669463) (lf 107762541953036) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986798663) (lf 17181376526) (lf 7986798663) (lf 7986798663)) (lf 3547567)) (node (node (lf 1543675913) (lf 1144006672785145896) (lf 1543675913) (lf 1543675913)) (node (lf 4362592303) (lf 1130531060825522212) (lf 4362592303) (lf 4362592303)) (node (lf 1941737) (lf 1062958370958917680) (lf 1941737) (lf 1941737)) (lf 107212853329948)) (node (node (lf 88859811120685952352403462) (lf 819754094670823476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 1071964473856475204) (lf 57729259970569) (lf 57729259970569)) (lf 66528440393817) (lf 864786796906020910)) (node (node (lf 26941189349391) (lf 138546787385420) (lf 26941189349391) (lf 26941189349391)) (node (lf 2056403) (lf 140748494503944) (lf 2056403) (lf 2056403)) (lf 3219847) (lf 117660831187030))) (node (node (node (lf 24740957888517) (lf 819741998834958366) (lf 24740957888517) (lf 24740957888517)) (node (lf 864792845495992488) (lf 137999849668622) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 13282196222757368004648) (lf 747680004737122326) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408225)) (node (node (lf 990895282651873428) (lf 9371765739143089799212) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325151) (lf 1130531060959739942) (lf 17114325151) (lf 17114325151)) (node (lf 139104933028083) (lf 1062977067757174888) (lf 139104933028083) (lf 139104933028083)) (lf 86866653634590)) (node (node (lf 22542605918217) (lf 864791190456238134) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564352149) (lf 1107994370387132486) (lf 14564352149) (lf 14564352149)) (lf 141303956283577) (lf 98966985883700)) (node (node (lf 26941189365801) (lf 1144050653250650208) (lf 26941189365801) (lf 26941189365801)) (node (lf 647199) (lf 118759604551688) (lf 647199) (lf 647199)) (lf 3244303) (lf 9297870667660967264284)))) (node (node (node (node (lf 1597575) (lf 9371765730346996776988) (lf 1597575) (lf 1597575)) (node (lf 11363716799950764785684) (lf 108862053597192) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1876069) (lf 101166075904012) (lf 1876069) (lf 1876069)) (lf 3457321)) (node (node (lf 99516339626117) (lf 1144001175227203614) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 1062934734143586324) (lf 2056371) (lf 2056371)) (node (lf 68726792429613) (lf 1044936279626416164) (lf 68726792429613) (lf 68726792429613)) (lf 3482023)) (node (node (lf 88253503491431971867082756) (lf 810743595270570030) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 138004682096688) (lf 1613893) (lf 1613893)) (node (lf 66528440148023) (lf 1153052359779008582) (lf 66528440148023) (lf 66528440148023)) (lf 107213658636328)) (node (node (lf 1400875) (lf 963875879145553984) (lf 1400875) (lf 1400875)) (node (lf 65426780905495) (lf 1071986464089030764) (lf 65426780905495) (lf 65426780905495)) (lf 141304224719037) (lf 105559559266368))) (node (node (node (lf 4630683653) (lf 1134992876326617116) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424645268) (lf 10401988620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15906676901) (lf 747680004065902606) (lf 15906676901) (lf 15906676901)) (lf 3408183)) (node (node (lf 118208171532435) (lf 9371729708147047514152) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559213) (lf 140754333909014) (lf 12953559213) (lf 12953559213)) (node (lf 16040943791) (lf 8781623047872106397734) (lf 16040943791) (lf 16040943791)) (lf 3359103)) (node (node (lf 8412490009117514285188) (lf 95663954657326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117661100425350) (lf 130854233006190) (lf 117661100425350) (lf 117661100425350)) (lf 140204310323415) (lf 94563235029036)) (node (node (lf 59926403915789) (lf 1144031961552699464) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973401673) (lf 91262015356936) (lf 5973401673) (lf 5973401673)) (lf 141304359002305) (lf 13087014988))) (node (node (node (lf 11208417415) (lf 6641611579735509680158) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 127553751547916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638257863) (lf 1108015258624950286) (lf 15638257863) (lf 15638257863)) (lf 3293509)) (node (node (lf 1261056275651919880) (lf 9298122875837170237480) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523341879) (lf 1130537657895387172) (lf 8523341879) (lf 8523341879)) (node (lf 1990771) (lf 140751984590896) (lf 1990771) (lf 1990771)) (lf 107212853477404)) (node (node (lf 100616656707719) (lf 1144013269854912564) (lf 100616656707719) (lf 100616656707719)) (node (lf 128656485138570) (lf 140750642962500) (lf 128656485138570) (lf 128656485138570)) (lf 1693419988264484952) (lf 107214061273134)) (node (node (lf 61026049810471) (lf 1117010363385823310) (lf 61026049810471) (lf 61026049810471)) (node (lf 1126020867216195738) (lf 1071947978161569800) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3449251) (lf 138549404860512))) (node (node (node (lf 25840603750407) (lf 864777996316704798) (lf 25840603750407) (lf 25840603750407)) (node (lf 1116998273120764072) (lf 107762541953038) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 13282196222757233557544) (lf 972878684648833046) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3514795)) (node (node (lf 1302685) (lf 9371810775139363586092) (lf 1302685) (lf 1302685)) (node (lf 175926223028284) (lf 1130537658029604902) (lf 175926223028284) (lf 175926223028284)) (node (lf 139104664576181) (lf 140753864425588) (lf 139104664576181) (lf 139104664576181)) (lf 107212987695134)) (node (node (lf 57727112241161) (lf 1144014369366540342) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832836757) (lf 1130531064315183192) (lf 14832836757) (lf 14832836757)) (lf 141303956185273) (lf 98966986031156)) (node (node (lf 1369121227842879528) (lf 16844423176) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 843843) (lf 17181376520) (lf 843843) (lf 843843)) (lf 3391773) (lf 756690505747988508)))) (node (node (node (node (lf 1335443) (lf 85767007830044) (lf 1335443) (lf 1335443)) (node (lf 103916265447589) (lf 127553751547912) (lf 103916265447589) (lf 103916265447589)) (node (lf 7047258149) (lf 91262686642188) (lf 7047258149) (lf 7047258149)) (lf 3178801)) (node (node (lf 810733704834072708) (lf 6420241649148895789096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150015983770) (lf 738675561106538518) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906726061) (lf 1153030367264423972) (lf 15906726061) (lf 15906726061)) (lf 3277175)) (node (node (lf 99517413531813) (lf 7084369475098456277038) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940561512599404548) (lf 138005219033136) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140204444672243) (lf 1153056759033544792) (lf 140204444672243) (lf 140204444672243)) (lf 1134999476013858856)) (node (node (lf 15772000427) (lf 1144019866924728384) (lf 15772000427) (lf 15772000427)) (node (lf 119311441649815) (lf 140754334613612) (lf 119311441649815) (lf 119311441649815)) (lf 9445872513899808129212) (lf 1144019869408149568))) (node (node (node (lf 13221798021) (lf 6420223629252828135454) (lf 13221798021) (lf 13221798021)) (node (lf 65424633159703) (lf 85222217662476) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003074085041038983332) (lf 91262686642190) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506491)) (node (node (lf 118209782210711) (lf 819747497601056808) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 137999715532836) (lf 12685058205) (lf 12685058205)) (node (lf 1144045712696983726) (lf 127555697705008) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 734173611149213724)) (node (node (lf 30239724216359) (lf 95663954706478) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 17181925560) (lf 48933166964805) (lf 48933166964805)) (lf 9372063017957968363734) (lf 94564442988588)) (node (node (lf 90673421238057828838834188) (lf 1144050653250650184) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8120901705) (lf 130849265795080) (lf 8120901705) (lf 8120901705)) (lf 17249050873) (lf 136347495546947))) (node (node (node (lf 2751537159) (lf 9297942726354516951070) (lf 2751537159) (lf 2751537159)) (node (lf 136901614297269) (lf 130852286480396) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040911015) (lf 101165002260500) (lf 16040911015) (lf 16040911015)) (lf 3227975)) (node (node (lf 1286299) (lf 783720897994670124) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 137999849750566) (lf 12953575599) (lf 12953575599)) (node (lf 16577880275) (lf 140753863868464) (lf 16577880275) (lf 16577880275)) (lf 774708756708950046)) (node (node (lf 127005875364007) (lf 1116991671688085556) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302181903) (lf 1044943975603830854) (lf 5302181903) (lf 5302181903)) (lf 136905775554745) (lf 95668451147822)) (node (node (lf 91277957943850287122169870) (lf 138546787385422) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 794711) (lf 108856349163528) (lf 794711) (lf 794711)) (lf 3211529) (lf 139646433230915))) (node (node (node (lf 1543675923) (lf 86866653708318) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371881738282) (lf 127553751547918) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15638241449) (lf 747687701318516772) (lf 15638241449) (lf 15638241449)) (lf 3260771)) (node (node (lf 12886196380) (lf 94564443062316) (lf 12886196380) (lf 12886196380)) (node (lf 12953575609) (lf 16845832240) (lf 12953575609) (lf 12953575609)) (node (lf 136905641205941) (lf 1153030369411907652) (lf 136905641205941) (lf 136905641205941)) (lf 774711505823563816)) (node (node (lf 57727649128457) (lf 1144014369366589494) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832672917) (lf 1130538760896692312) (lf 14832672917) (lf 14832672917)) (lf 9445854497302812360888) (lf 864791194952532022)) (node (node (lf 3691421747) (lf 85222217662472) (lf 3691421747) (lf 3691421747)) (node (lf 1990885) (lf 140750642249736) (lf 1990885) (lf 1990885)) (lf 3522845) (lf 9297933718055750565916))))) (node (node (node (node (node (lf 1138821) (lf 7895990175650529263644) (lf 1138821) (lf 1138821)) (node (lf 16308953267) (lf 137999849668616) (lf 16308953267) (lf 16308953267)) (node (lf 1892547) (lf 140751984590856) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 1946329107) (lf 86867861684254) (lf 1946329107) (lf 1946329107)) (node (lf 2056381) (lf 138005219033102) (lf 2056381) (lf 2056381)) (node (lf 16040943819) (lf 891802890870849572) (lf 16040943819) (lf 16040943819)) (lf 3260777)) (node (node (lf 417827) (lf 1116987273641574444) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 118757658394672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547829) (lf 8560262136579375169606) (lf 16443547829) (lf 16443547829)) (lf 810740302842593320)) (node (node (lf 128105521160357) (lf 1144014369366736950) (lf 128105521160357) (lf 128105521160357)) (node (lf 1098997070428668052) (lf 1130534363923857512) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2089211) (lf 1116992774085738550))) (node (node (node (lf 1409359877) (lf 963856087936253980) (lf 1409359877) (lf 1409359877)) (node (lf 103915996881045) (lf 138004682096648) (lf 103915996881045) (lf 103915996881045)) (node (lf 6778560549) (lf 129754720993292) (lf 6778560549) (lf 6778560549)) (lf 3309875)) (node (node (lf 5838725143) (lf 774711501327269928) (lf 5838725143) (lf 5838725143)) (node (lf 4094074925) (lf 1130522263792844822) (lf 4094074925) (lf 4094074925)) (node (lf 1957999) (lf 1044926379994775590) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 125905424130181) (lf 9150404811357684154414) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768226848834) (lf 108864000450630) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140204444672183) (lf 9076897092324469669996) (lf 140204444672183) (lf 140204444672183)) (lf 878297596391964716)) (node (node (lf 1417261) (lf 9372062987713613070400) (lf 1417261) (lf 1417261)) (node (lf 972895731106496662) (lf 140754334679156) (lf 972895731106496662) (lf 972895731106496662)) (lf 1153061709118619886) (lf 136350381572168))) (node (node (node (lf 2617319431) (lf 774706002158518302) (lf 2617319431) (lf 2617319431)) (node (lf 11437512784544503480342) (lf 16844718092) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7047274535) (lf 127550328537102) (lf 7047274535) (lf 7047274535)) (lf 3473729)) (node (node (lf 963870385950048390) (lf 92365419773992) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9298023808193998979228) (lf 1130512369127571492) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1958121) (lf 140750642249776) (lf 1958121) (lf 1958121)) (lf 864780749122306076)) (node (node (lf 88859811120685952419553314) (lf 1135002771931267118) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259986953) (lf 1130531062973005892) (lf 57729259986953) (lf 57729259986953)) (lf 9372058511608756486326) (lf 1144008874291871788)) (node (node (lf 1062952877763674276) (lf 139646433083468) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 2056413) (lf 101165136265224) (lf 2056413) (lf 2056413)) (lf 3162371) (lf 139646433083459))) (node (node (node (lf 111062084173963) (lf 9371756724247253647390) (lf 111062084173963) (lf 111062084173963)) (node (lf 136902151184565) (lf 85222217662478) (lf 136902151184565) (lf 136902151184565)) (node (lf 1908841) (lf 1153030366190682132) (lf 1908841) (lf 1908841)) (lf 3490125)) (node (node (lf 1279055281468375052) (lf 810742497369554988) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 17114325175) (lf 1130512369261789222) (lf 17114325175) (lf 17114325175)) (node (lf 68727597867109) (lf 1044943977549987910) (lf 68727597867109) (lf 68727597867109)) (lf 864780749256523806)) (node (node (lf 8486322024707295297670) (lf 1135006070466150452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309215443) (lf 1130534361642156102) (lf 16309215443) (lf 16309215443)) (lf 136905775456441) (lf 1135014320159031342)) (node (node (lf 130854635823274) (lf 1135024762163822678) (lf 130854635823274) (lf 130854635823274)) (node (lf 1040471) (lf 17180262408) (lf 1040471) (lf 1040471)) (lf 3244301) (lf 6420178592157042720796)))) (node (node (node (node (lf 1138823) (lf 810733701276532764) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 16845832200) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990851) (lf 140753326931976) (lf 1990851) (lf 1990851)) (lf 3227943)) (node (node (lf 99516339626131) (lf 963857188119035934) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056383) (lf 882790749048438804) (lf 2056383) (lf 2056383)) (node (lf 68726792478797) (lf 1098968476816900132) (lf 68726792478797) (lf 68726792478797)) (lf 3162479)) (node (node (lf 1466531) (lf 1135001672419639340) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 129752774836272) (lf 1630403) (lf 1630403)) (node (lf 69827109511255) (lf 8781695123058330501190) (lf 69827109511255) (lf 69827109511255)) (lf 92363809120296)) (node (node (lf 1044936279962468516) (lf 105558351380544) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 65426915254343) (lf 1130538761970434152) (lf 65426915254343) (lf 65426915254343)) (lf 1711436585663037500) (lf 105558351306816))) (node (node (node (lf 2483134469) (lf 1144000075715428380) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759956) (lf 138005219033096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15638241445) (lf 140750776483852) (lf 15638241445) (lf 15638241445)) (lf 3473717)) (node (node (lf 47830836371475) (lf 783718698971414568) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107757) (lf 1071941933532561430) (lf 8389107757) (lf 8389107757)) (node (lf 13503584176538450182190) (lf 1153029267886997542) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3473789)) (node (node (lf 125906229436549) (lf 95662612480046) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 138004280049768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140204310421719) (lf 94568939356204)) (node (node (lf 26941055082509) (lf 139646433083464) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769431) (lf 108856348868616) (lf 66526963769431) (lf 66526963769431)) (lf 1148555360443678910) (lf 6443073571))) (node (node (node (lf 2617434119) (lf 9150359766565317345310) (lf 2617434119) (lf 2617434119)) (node (lf 135801968320663) (lf 108862053597196) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986798631) (lf 1044943972181000206) (lf 7986798631) (lf 7986798631)) (lf 3178821)) (node (node (lf 5972877333) (lf 92365419806760) (lf 5972877333) (lf 5972877333)) (node (lf 4362592287) (lf 1062939682415673380) (lf 4362592287) (lf 4362592287)) (node (lf 2105581) (lf 140750776483888) (lf 2105581) (lf 2105581)) (lf 963859940924637212)) (node (node (lf 100617059377319) (lf 864790089736650804) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 1130534361507938372) (lf 57730333745161) (lf 57730333745161)) (lf 66528440295513) (lf 95662343831587)) (node (node (lf 26941189316623) (lf 139646433230924) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728667) (lf 91262686642184) (lf 1728667) (lf 1728667)) (lf 3260675) (lf 136350381572192))) (node (node (node (lf 42334217805837) (lf 819742000042917918) (lf 42334217805837) (lf 42334217805837)) (node (lf 1116998273120780468) (lf 10402267150) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 13282128667113555558440) (lf 8781397859094644441110) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440993)) (node (node (lf 1302559) (lf 864785691690139692) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1062940781927301158) (lf 1581121) (lf 1581121)) (node (lf 16712114419) (lf 140753059119208) (lf 16712114419) (lf 16712114419)) (lf 107212987547678)) (node (node (lf 57727112241189) (lf 9371810780636921724982) (lf 57727112241189) (lf 57727112241189)) (node (lf 14161584277) (lf 1130538759688732742) (lf 14161584277) (lf 14161584277)) (lf 136905641238745) (lf 98961281540148)) (node (node (lf 35737416622125) (lf 1144052852273938528) (lf 35737416622125) (lf 35737416622125)) (node (lf 1040415) (lf 127555697704968) (lf 1040415) (lf 1040415)) (lf 3293455) (lf 9371657643955939688476)))) (node (node (node (node (lf 1204363) (lf 864776895597117468) (lf 1204363) (lf 1204363)) (node (lf 11363716799950764670996) (lf 138001997414408) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7315726437) (lf 891802890870751244) (lf 7315726437) (lf 7315726437)) (lf 3391789)) (node (node (lf 10537312389) (lf 9298275992726942973982) (lf 10537312389) (lf 10537312389)) (node (lf 1400987) (lf 1071941933398343700) (lf 1400987) (lf 1400987)) (node (lf 68726792233005) (lf 1062950678135930916) (lf 68726792233005) (lf 68726792233005)) (lf 3195253)) (node (node (lf 88255274378863047984037892) (lf 810743595539005486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512800755778) (lf 134150821412912) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 69826975031351) (lf 8781695132953935151192) (lf 69826975031351) (lf 69826975031351)) (lf 92369916264488)) (node (node (lf 3154485291) (lf 105559559356480) (lf 3154485291) (lf 3154485291)) (node (lf 12618104419557713690646) (lf 1130534364192292972) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 9445872513900345131228) (lf 107215269396544))) (node (node (node (lf 4630814725) (lf 1144000075715575836) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 16844439564) (lf 1499191) (lf 1499191)) (node (lf 16443547845) (lf 82466593488910) (lf 16443547845) (lf 16443547845)) (lf 3424567)) (node (node (lf 118209782145171) (lf 810740298346299432) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559197) (lf 747687708499165220) (lf 12953559197) (lf 12953559197)) (node (lf 17114718439) (lf 1153049059096592422) (lf 17114718439) (lf 17114718439)) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 95662746730542) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126457193447558) (lf 138004682702958) (lf 126457193447558) (lf 126457193447558)) (lf 140204310323383) (lf 107213927071788)) (node (node (lf 90671650296583557193433100) (lf 136347495694408) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8120901719) (lf 3221340168) (lf 8120901719) (lf 8120901719)) (lf 17249067257) (lf 117653516173379))) (node (node (node (lf 13355901063) (lf 783713201815928862) (lf 13355901063) (lf 13355901063)) (node (lf 9076653868811560468630) (lf 138004279394316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257831) (lf 140753461166094) (lf 15638257831) (lf 15638257831)) (lf 3342661)) (node (node (lf 153937533648916) (lf 1134999473396383784) (lf 153937533648916) (lf 153937533648916)) (node (lf 4228243487) (lf 140748495478820) (lf 4228243487) (lf 4228243487)) (node (lf 7986913395) (lf 140753058463792) (lf 7986913395) (lf 7986913395)) (lf 1116982328255512604)) (node (node (lf 127005875314855) (lf 98961281613876) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551661581) (lf 140754334285892) (lf 59928551661581) (lf 59928551661581)) (lf 1693419988130267224) (lf 95662746656814)) (node (node (lf 61026049777679) (lf 1135024762163740750) (lf 61026049777679) (lf 61026049777679)) (node (lf 2072797) (lf 140748628738056) (lf 2072797) (lf 2072797)) (lf 3514795) (lf 138546787385411))) (node (node (node (lf 43433863667727) (lf 86867861635102) (lf 43433863667727) (lf 43433863667727)) (node (lf 516157) (lf 138001863180302) (lf 516157) (lf 516157)) (node (lf 16712016103) (lf 140749837615126) (lf 16712016103) (lf 16712016103)) (lf 3539297)) (node (node (lf 12953313437) (lf 94563100852268) (lf 12953313437) (lf 12953313437)) (node (lf 1441187619047702576) (lf 1130538757541249062) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443662517) (lf 140753998643318) (lf 16443662517) (lf 16443662517)) (lf 1116982328389730334)) (node (node (lf 26940786647049) (lf 100062001201206) (lf 26940786647049) (lf 26940786647049)) (node (lf 16443449541) (lf 1062968269717995608) (lf 16443449541) (lf 16443449541)) (lf 141303956054201) (lf 98962489499700)) (node (node (lf 1369129474381430828) (lf 10401988616) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 843811) (lf 891820483057057800) (lf 843811) (lf 843811)) (lf 3440925) (lf 6641602571436743295004)))) (node (node (node (node (lf 1597587) (lf 85768350007324) (lf 1597587) (lf 1597587)) (node (lf 103916265447573) (lf 138004279394312) (lf 103916265447573) (lf 103916265447573)) (node (lf 7315693637) (lf 12348424204) (lf 7315693637) (lf 7315693637)) (lf 3211569)) (node (node (lf 1237015) (lf 6641602578033813061672) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 85222217875478) (lf 4362575925) (lf 4362575925)) (node (lf 16980484325) (lf 1153049058962374692) (lf 16980484325) (lf 16980484325)) (lf 3424633)) (node (node (lf 95119098552453) (lf 819750794525327406) (lf 95119098552453) (lf 95119098552453)) (node (lf 125357547602052) (lf 17181138992) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905775538391) (lf 9076861061328427384936) (lf 136905775538391) (lf 136905775538391)) (lf 1144006675268616232)) (node (node (lf 11745452171) (lf 963875879816708160) (lf 11745452171) (lf 11745452171)) (node (lf 135804250415255) (lf 1099009161364930670) (lf 135804250415255) (lf 135804250415255)) (lf 9335178535360133824700) (lf 5100863523))) (node (node (node (lf 107763146588293) (lf 756691605259616286) (lf 107763146588293) (lf 107763146588293)) (node (lf 11437260579116744491030) (lf 90170355646476) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1892455) (lf 972868784883023886) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 118209782145159) (lf 864783492264230952) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091061) (lf 101166076878884) (lf 16980091061) (lf 16980091061)) (node (lf 16040960233) (lf 129754720993328) (lf 16040960233) (lf 16040960233)) (lf 756694358065217564)) (node (node (lf 56628003282983) (lf 1135002771931119662) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259987013) (lf 891820488761327684) (lf 57729259987013) (lf 57729259987013)) (lf 9372063017957968363702) (lf 107213927219244)) (node (node (lf 103365704237220) (lf 1144052852273938504) (lf 103365704237220) (lf 103365704237220)) (node (lf 16711885015) (lf 17179983880) (lf 16711885015) (lf 16711885015)) (lf 141304224751809) (lf 138549404860494))) (node (node (node (lf 4899282953) (lf 9371729702649489375262) (lf 4899282953) (lf 4899282953)) (node (lf 106115288719529) (lf 138004682096652) (lf 106115288719529) (lf 106115288719529)) (node (lf 16577781959) (lf 1098959680723877908) (lf 16577781959) (lf 16577781959)) (lf 3293511)) (node (node (lf 1302683) (lf 783720898263105580) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 138001058676774) (lf 12953575583) (lf 12953575583)) (node (lf 16577880243) (lf 891820490707484740) (lf 16577880243) (lf 16577880243)) (lf 878296495940796446)) (node (node (lf 6715398561535624495238) (lf 1144013269854961716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197523471) (lf 1130531063107223622) (lf 61028197523471) (lf 61028197523471)) (lf 141303956300009) (lf 95663954616366)) (node (node (lf 131403384971431) (lf 139646433230926) (lf 131403384971431) (lf 131403384971431)) (node (lf 794703) (lf 118753161773064) (lf 794703) (lf 794703)) (lf 3227913) (lf 139651063988320))) (node (node (node (lf 3422724115) (lf 86867861667870) (lf 3422724115) (lf 3422724115)) (node (lf 1564861) (lf 138004279394318) (lf 1564861) (lf 1564861)) (node (lf 16712016041) (lf 828753601907441700) (lf 16712016041) (lf 16712016041)) (lf 3309923)) (node (node (lf 1335331) (lf 1135001672419475500) (lf 1335331) (lf 1335331)) (node (lf 141300197744825) (lf 107762541953072) (lf 141300197744825) (lf 141300197744825)) (node (lf 16712114357) (lf 8560262135479863541828) (lf 16712114357) (lf 16712114357)) (lf 774711499381112872)) (node (node (lf 10920940892388331929636) (lf 963870382258569270) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16443285653) (lf 140754334449752) (lf 16443285653) (lf 16443285653)) (lf 9187586568371679461560) (lf 100066497511478)) (node (node (lf 92487031301390908245950482) (lf 137998775795720) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1876163) (lf 972886377069330440) (lf 1876163) (lf 1876163)) (lf 3359007) (lf 9371720694350722990108))))))
set_option maxRecDepth 524288 in
private def p21787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189c0ff46258c5207fa2e7c62503fd000e2e780028b8f171c00145d18ba2000a71ec45b04690cae026832a9bfb014c6fe4e07868a381a6ecc1091bb1371e2c48dc6822f108408b4d938622364a2cec5870b390cd602b83348673015c19c408381c2020a270c58909c1069608681a48b4f161c2d345ab8b0e16aa2d6c5870b59058e085816282c3042c0b0435586220d52076c0dd01d904e60848138826f042409b4133821204ca09ac1090269057e085815e8917162c245459b8b0a166a2ccc5850b31165e2c285968263042409840f381be03ca2cfc5850b3d38d61588590863f0c3418f4d7380aa35ca6c6c0551b19366e1738d9a9b3b161c6ce4d81861a36026fac2910516094a193c021080e058a0e4c445061637d4193414b888e040c71a814a8387070c14181c89c77106c2374e39806a0c6a6dbc1731b6d38de22d83369a6b0b8c69a45fb8bf609f433a863c8c2718fc3094e2b88b238aa6dbc10303a236da6dacdb508dd38d66da84709ae7042c1278d729c67092c2b482729c0b042c7024e318aee0f02064c45f01910c6e184841b06350df66a082f086df0df41b74e2f86120c6a716c103029538ae2d2853c82cf0154085824f02cd38a620c85511bb537ce0818df29c4f111c6fd4e25883611042374e0588c23812711c6890bc319ac2f080608a8b178c2a2846e9c4315142f14e1f8c260fe431f86809c1f015c707469b86da0f522f5c6a30bd51a4634d8690893306cc20f83570931387630581f483f3040c0fc46398d6e18e413e4dfb820605c46fd432b88920d7c1954e1b80ee36ca6b0c10b1ac10e2e6f1807a870f0e1c1e1838a9c330ad40df4e178656385603d85ed0cb9384e1e583a49c230a440f0461d8826068425a81e683f305240fc860b8c3a182a24cc4830931383e22a83389c1b101c20480209c170c2c11e8de91bfa37de6fb865e87430e841ea4e098a3a104a703c0491bf119ee352867b07f1059608581648d331a8c34c4e0584960592701c30900560c6a700c1a1053937fe0158df0889f040c227823d029537f608184510295363622b8d8c895f120c2574dfb839e05226fcc30b089a0e3c196468b8d16184a6fbc66b0c21102e20584bc9beb11c46d386829be707440a44df18612108c18d4def80b235d26f6c361075137ae26d843708250cce11e83328d1718fc345846c9bd311341ca832c9bcf19ac2f0442b885615bc2404de5885615c4240433382060cca6f1c60f0bdb1a6c2f64de1801200140604ddf800a030a199c447009e052a11ac30f066508c611a82810461358602c8d6081930e6c19940c5878e0b9c2d54011819200440624ddd8a4e3622040c0810139186634a86189bb711142384dd9887604e21b7c36f07a9375e26d8dd5886e14226e9c2e304a1374604080c28a8b18fc3454117820200bc0da81168a83161c2c285c4880b150420285449b9f042c0b3c46102cd373616e8d6a8c6f1a8431b4dcb88b2169429f4dc98a7e14f412783a69b8f0d8c27046978d4a1a5a6e2c10d033600826d9c0491b65370e009841286570c2c1954dc18616014c1964dbf84020a726dec285052e06fa6ddc10b08ba104a6dcc64b0bb5180e03086030d4a1772310c69b0c4136de23781491b6b192c341461d8d4618726d9c30b0656196603086590d46176a6d8c19903c136be209858909ba0f526d6c27d0c821adc31c4dab859a0bca34fc2cd05e9154e35685530bab175434f431986120c626d4c30b064d369e35186589b4b040408b4da38556163a6d0c41b069211c26cfc5050b35367617685ac9b37161c29c85aa9b3316a412581e89b0b0b346c24d978a0213cc2094d95855e125c2c945cd8ce619d4324459d85c216b2218c5850b36167426d84310825172e00185cd0b95364e24383548677015c19d4d918b0e14742d545f18d4217c219dc30f0746117c19d4d8f85d616ba6c6c10b049206140b24d8b883a045a19cc30f0671362617385a89b0f08041294d85854a0bda2d7c5870b5d0cd618783349b070c34084803d00411a3e351868e950b2a1454183d49b0310ec01e831e8cab19ac32a4d7f8d4a180a19ac39d0669182622a833686730e7419c45d38ba61822033c0e300cd35f61878334866f0c3c19b4d75861e35d26bdc3e31af30fb44824d778b0e059c22e84610b5d35d623183369ae711840b24d718216059a6b7c081018135b604b8091004135ae0cc81e69ad30c3c19d4d678332128c0e24d658ca6179e34d85e69ac716142ce46518d4a19426b0c46302c919a635b86689abf17d433646178d56185a6aec6550cd6181a6adc2b51a91356631686a10bed16a62c385a89aaf194435286849aab13a415585909aa718b435086ac9aa306640f14d4f85f21ac26a6c4590a7d351e1548d4683d7095c14881ea9a970434087829c9a9306640e24d4789d216426a2c2cb0cf1350e69882f49a83190c2fac6ab0be934fe69882f29a7b047415d81be9a77190c315c6ab0c5534e6188831307a934de187845b00ae0cda69ac20103320aec14e4d3389d20bcc2c78d318d52190a33cc1fd0485192e351860a8bb3176432545c98b9219e41fc461b8d6e186a697c36107091aa635586a88bff1adc2ff46b58d6e1ad22ebc3f90d061a8c33c42fb87be0f8c44442f98bae17ea13bc2fb04ee0be2696c2a301d134ae245829707a9) (ReplayFast.packedGroup 6 0x3ad623081609d670ae46b14eb1886a04d272bc0851cad3abe0d482109d5b092402a8d6e9d5701540af4ea9886a04ca753c5270b55084e0fe82129d4b10e421a859e9d47125c2c74ea1858a358a74fc279042918ee2e8863a9d3b128424e84129d2706647494e9b823a062269fcd3f0b213a661798d310b2518fe31f83589a530aac69485909d2f11740b04e9589763a4e17581e6994f05b46534e9182b60782747c1bf086a04da746c167032139be158848d0b25397e08e822c9caf138c1174e518946358a1d7c3af07e135f622f82349aa702340744d299aa60852693c2910381349616e81e686d70dac1ea4d1f8156090a0dec20d0379346e22b816086b70d6c33285f88c7f18fc3584d13807635da682c039026133c60a781e099b310bc0994cb980ae35f2650c4271c9931ee228814898ab180c7264c338052180c73b4c0d883a11ba2f0c5e10c210d766068cf119720d74619816d1ca200e46504c3398f6303462a80431866341401580610bb6192c6788cb919b231ec6068c55008630cc682802b00c2177432883f31c5d33666f48cd898f730cc6828c0d1a4a0d346944c3398660d746788cb918aa303463d8d1f02ea111c1bf8d270832344c68d834f0aa23a0c71084709a270de41ae4c7b9cde0d72634c027069638ba1aecc69181a397c60680cd18aa3a3468f8c0d19e232e40ba8e57088e0d746898d2508b60ce463d435d804e0d746d94e57981a34941a38d1308b60ce472b4e8d898e3492735c0391cd53a2e2138e2a9d13001409b4e75830604da727c05504920592114c039087208a409b4cf1981a31540218cf102d2393c7448d131cb239d2744cd2508ba016419b4e77883a39326cfcd9f0bb939d673a8ca09c9f34a46924cf198aa33646928cf11a53347c2628d2899e330340be8d2508ba33c46b081651a2600147274cf199e230340be8d2508ba010c1248c7b1cee056c74580231d12328401e803918663414634806306120d3420d807d00c217746f385cb0d120fdc2374e89981a05f472c8e889d1730340be8e4f1d130cdc6894e878c860bd273fc62103e9396622283471cb139de692845d02c6001402c8e4f1a253966014841d1cf1393e6198445181a0d1c7418de70d1238ec2378d05082a0c7a692cd251c9e396468f8c331cee39fc6508cd91d0b10742208e451c993a0e012804300c139fe73f85db0c9634947278c0d1d0632e40238df319b13a0e73f8de70d1239dc6928e591a3e11047278e3b08de341420a8419007a349c6788225030204da73fcc0d1cfe010c62a4e81873a1ada73fce77181a30cc0128e4f00c139f611281369cf700942208e798a8a018273bce791cee31ea73cce591a3e30341a38d13069e0cd468d4e779cb2347c606834f1a360d3468280cd06f231a273ac18119e139ce111809c9ce310947264e6d885a0c7a6f9c44b1be5396666c8d25181a315402181d31cb2192c2f58e67197239b403d8063186539b61af8d1300b2182272cccf11cda303466c80431c9e34942ed860100c230cc0318e7118d239640668d1318f611241af8d8d1a5632e2738cc33181a39bc68283410696344c68d837b1a4e108c7268609194200147354e6f885a00ec18f4e6d981a008c0148027194231a4735c187085e39a611181369ccf112c3404e6580ae1822730c44b004a3982731c20104a939860eb80611cab36e40a44e4f9ca2395468f8c0d19b205c40bb8cb919e232846c680391c9e31ea72fc0d31a35397622a8e5b8af2120272ccc0d019a034c63d8e0f1a35395e0668c7a9cab30340be8cd89ca7118c0b14e51981a3944650817719b139466068cf11ca232e40b88cd89ca305a46068cd902fa347c2178d8d026e31ec1118e4f819a31a2726c02f035e3692197c38d065d392e1fd83369c930aec6a44e47885e04d2722cd7f0d0a11ba721c04b039e111c0fc4d5d884e36946ae8e2e9c8305940b181371a6a04d271fc28b038938e621d81349c5700dc7174e29888e05d40a4469b86ea1a6a713c0ef01f9385616d83068d0f013419581d31c2918f628d863d0d0d382e1038dc69bf706842094df79aae11ca6b2c41f00c600c40d980731aca0c626b4c45b1ad119fe26d85591c55024e242867e8107024c0414deb88361a8a6f4c1cf02910e2e22881cf071534ae0e78d2a88eb029c197447388ea0fcc2394de3958a2b1c1ea41eb85c607aa6e4c5d10c2136de71d841b006a1a146cfc6511c5d366602581cf088e05226c5cdf71bf935de219831e9a5701ec6f1814887170e2c0a646b788c635a2355c4611b911a961738d988d47111c6db46a1821635da34ec58b1a551a561a18e288d27010c7134681808e37ea33fc30d1bd519f60298e0a8ceb0c2c6f446738202362a335c5851b3d046e080811a822b040408a41198202046218bc309062d0c76184831c829b040c0a6414582060512196c30b065905260818148828f040c0a3432986160ca2197c30b065d19361a48e388bfb19342fe46678cea19ca31fc6750ccd189631f86248bc718fc2f145d18cd6174232fc66b0cbd17be33585ee8bd319ac2f446658d2a1992331c6950cc5185634a86148c5b1a8431646278d56189a319c6b70c65173e34985ce8c7b1a4c34e45e58d4a17922e3c6a30b8d0fe634083f88c7719fc1fc46298cfa0fe213ec63d04f9189e31d827c83ff)) (q (ReplayFast.packedGroup 6 0x8c71b81b316ba05f4634860d0c3e07d40e58d6500762a4453c8d9915ca033422e8d710d222a926b2cb3f06ae0d3447b4c69882e0f4c07083c9079e038c3288d7f022e378c6c18b3f06ae0d3418c4b359b723a0a591c0870b8d1fe606e808d0ff12afe1e483cf07112abe263807492030d5c6b248df85260f3c70288de8d1b1a3432a831889ab13542e448df9da21382451cd7f0c3d1fc6508803d14011cbe73f860480eb0a5c14681e700e91bfe1248de08d230924593407588120a1414b81c50d223b4c03a86ff14021cbc3f8860b156d1fc634886ff0e5e28041428297038a102403a8ed300461fc44518d7111be061455f48df804628040c98acb04922a7402288df00c20d340668ac300762a2246fc5df0c42174453448a3887e118c22b8ac51596012420b83471cf11fc644e81d314d11cbe50081691dc205f40b1845715951bfe34886ff02d23b840bb817902c6115c50e46ff8dfe1a4476981170c0a18840fd82ef01ba037c07e46ff850a0a5c0e284090d2201d47698023147e27cc21081771b4a180432586ff0e5e290c0238df28e5f28fc210802302ee36946bf86850e5e29540c28a488e5f1104237834d068e0d3c5268a4f14a600ec7408a39019a28f237fc285052e071476b889c8ba3074c0fa40759da62b4c512872f0202297401180dd01be05dc08b86ff113a1fc441d860700ea2a5c01d8b4d06ae228a03aca5d1506018c03a80870ba11cbe2108a5d02d2045c30386550e5e00ec5128a970ecf038406e80df019a2cd455780c104be03f2397ca5d00462d341ab831c8d2310241428297038a038406e80e31b0600e43488b4d14ba289454b835703661fe43978123011a2392397c8a302e205f45788b850d8b115c0b1469181c603846c1840900720a1414b81c509061b143978a4d13e628e420f86911486058c21f845714aa05f46db469182e21a42397c1b30e5e0d5c46f87a111be0a340b184610b5e240425688fa8e5f06cc50886df15c2058c2318457167e2d140248347082e05f473d46df83a205c444e46c581c603846c1802302d21b140d986df14221cbc570860b83a2112c02381f50c160522397c0e301c2360c0c08b228dbf0d5c20f84990d1a195418e46c582d2120c01c80e301c2360c52689f31472107c3488a43030629542208db68d23074422580470292183430786510d2231a42588a53146a0d7c52780cd066a28f2204c285052e0714070828d01c6102439781090222360c396876700420c3c36f86c503663b5452e8a4d149e290c0f181d113e60d043a946c5861e0a5c06e828d14b22e545a48b611db2078c57781d10eaa01bc3624ed9889200c40b4818314422e041a080490e4f01847108e3a8dbf0a1414b81c50e5e1d9c204828d0dbe2e5476c81e70e4d3b660e98a808dbf0a1414b81c501c60384397810900421d9c0888409051a3b540f186de8e5f10241428297038a0a3439781e71da6038407187271dba1b7c5ca8acf03a22bbc0858021080e058c0b48ed88dbf1c9c07080e30f42042c010830d0dbd3b763938a5d1daf074c51a4ed39dae3b4c52c4ed7835e06cc56747a18f42074c0e78af08f430f4c1e483cf14d60744542472f850a0a5c0e28b0f0e5e2912204c285052e07142048b0f148a1d9c397cabb036a0384071872f06ae3b5c57f4767948a2c3c07080e30212360c0108aff061e0d5c58187a106822822396c0e101c63b8a204c409050a0a5c0e2872d01c2038c76e81b1036628fc08480210366290c14b828d03c228d43b381cf092e1d523b3ca43052e0a1414683c903c228d40e784c91ac61d9a771c13502120ffc0104edd850a0a5c0e2872d08123b747714ee5859e0bd2397c0e101c61cbc39880209dc70a5c070828d01c6037c0f087270dbe008439986dd1dc61cba36fc0df0e6e1cc436f8ee380ee29d41ab8a349dc33b840b5817714093b8655b817114013b7607180e11daf0c340108401063d10261428297038a1cb407080e31dba00842008409063e2d22204caef02122b3c0b58a5908123284300864b1dae0cdc5b04ed788a2014c76b4edd850a0a5c0e2872d15de2964186830f16922d84018845100a63b8456781af084e05ac6d28edd0c013b86577830f16c2014c228830d169200c41ff813502d228841a08edf80c2176c76ec64b1daf37a4540472d81c2038c085802107fe3b5c52c872d159e04d40c08b308e5b06bc3968edb898e2e0276cc30d1692109c018830f16c228841a08ed88e5b0c3c5b0830d16920cfc3964ed7861a0c3c76a81b108421cc476b8a4d149e00dc2638a55088a0cfc722c1791c8a19ca76bc3571dad3b660248c549daf0c342648b549dab0ffc187830d1daa06cc398835715862cfc09a818314222d141a3872c9dab28fc09a818114911c9e07080e30e4e1c8c0104ed3836228fa6dbc0e301c2360c526803913e628e41a68db68cd70f5c15f866a9da308940994ecf80de03aa1adc06f06b603aa766cd430b2513b62de82c507b63aec6b184ed1d7d3b2e165823f05ea18de31b86449d93043408581e09d8f02d405d80209d8b0d841d54ec382ae0632760c19f03cd3afe24f849b082513d627a850308253af60a781e49d770b142cd4ea187b63a820ddc2a103de06ea0f4c5250b5507960f4828b03c906ee0cb81ba9d7312ec17585ac9d6f129c09d82dd03c5) (q (ReplayFast.packedGroup 6 0x18c02181d300e21c8439288db0112172a2f3c61f019a17440fa8a671d021e820b3c17d07a60f241e78de3167e2d945ac81af083a39dc6bb803b088218146bf8a9106ee18843428b6903ea0334236854b039607445528b6d02ce2b920a5c12300ba052c07180e11b0601741a684cf16a9174e712832b14e910ae6ba818c819728e406680cb14790d6e0158726824707ec091805d099e130c011817d07a60f241e7835b084210ac6f18e8516c910ae0be840915ad108651f8a4f0813012472c435b80ba130c011817d01c2038c6c1835b149a2974527802b1c4a0124711435b81c603846c1817d08122d345b2844506b5102607180e11b0605f4220835b167e030453a435b804a38ec3448de71d0601840248a788247008c0fd817d08ce01742618023091a0a5c06e828d066e0c6423181e30f42200c457892f031a048c08f891511ba0aa41ad41fb80ba052e2678a308183018c1af8686809b013470b407582f239da01fc4851b75008e57d802300ea2c2c02e80e101be00fc06180c1046e09241268adb163610ac21081fb0812153c0a5442b879e0eb41d2830f1636153c07080e3085600840848abb083a05bc0a5c14b008e2822215c3491aee2bfa01fc03f004510861a78a0883f705d4504403f807e2a7a097c4430a9e11c201fc0d11411008e03a8b0b0856008c504817b02ea2aec57d8adb00722a2c06f86ff025d008e03a8b0b085600fc583805d052e0a141e4802314120d341a38aff160600f401d81bf15160ddc2108403094a133c2cd40cb81c2037c1ce80c2804701d4585842b0812008c5838a09019607ec03044098836107457f803d157507ee2ee8d7f0ca2008c7178aff007a102455d40cb81c2037c0248047008a2c0c56d8a9f073a032c1248afa807f10ac01180751616017406f8415086610d457f85d3141200fc1a68e2f0cae178c57d8061008e01140fd45d3957605ec504442b81c2038c215802107fe038c070842b00420c3c5818075161601746bb8aff067e2824024841b148a00c41e483cf1c5e195c2f1806102d205ec26a8afb157639f41c444d582d205ec57d8e69157510ae02e8d7715fe01d4585842b069a2822215cb0b02122aec0858adb02de0634386440982320de41bb8a8b041e2c5a18cc0e101c638320fdca9f1d5a2b6a08dc4cd00b901d602e84cb163d0176204807500ba2bfc01e8abb1412046c0fd816902f605b45858afb15b610b42bc8457090107ee1428297038a102403a8b0f148a017457f811b007a00ec545802303f62c2c55d81170c0e379c504831908422c0c024834700c1108619c812e86332c2c55d81171afe1a14300864b036a1084504828d087e0c641a38b031c6e118c22f8adb031a2c6c2d780471c5a22ac288846c86332aec0da8a0901c2037c45080cd1d86030454f41fb807a2aec5878a45022e1804325803b15162824005800d01be07ec18c8b0308ae2b6c6fe80cd046e378454f4319885a2aec58781170c0210840808a8b03f62c0c263830b161e0f4c1e483cf0d3a2c4c2098483089213520fdce0f025f033454f411b941200ec0978a8a80bb01d45228b0f08120a1414b81c5083e0d5c08d81b5157600e45048a8b00ba04be0698b0680bb00e4504831500460f241e7805d025e0c64327864b03f604cc21c838883f700e45458a0901c2037c0b480cd153e2bec6f080c3030208dc1ce8adb1bfa2c0a097c34d068207ec585405d941200e41428293024604bc02e834d06822c2c58184551cba10ac117405d824600e45458a090612008c06e83190c9e1e7c461881d00ba01a4591411b80ea2914587835708120a1414b81c5023600e42e98afa88570d2c2158b068ba7174c54582250ff223922e9c315157d046e03a8a45161e10240118285052e071455d811b141107ee3048b0282370d5c20f831d0cae174c08b805f11ed01d603a8a2100ea0a1414b81c50812046c5a4800d0016008c52c81fb159e00e42f38b81069a05f420d8a811b3e3a0a2f3cb4903f62b3c30e85e7068218245b0461d885e0a340b4817115de2cc422b816311be18722f3cb4903f62b3c2178a950bce17742ed86510c9637c45cc869116c21fc457781831da22cc23f8c4510d022a02348c42f08aa2abc2b78481030e2cc22f3c0d3019a01845bb8aad0092383c5b041fb82ee32843038de703f62e043048b6100920d0403041fb82ee32843038de7069a3a0c540411b804600f401d8ed3159e288454a817701a62ddc0668aad02362e0433986010c96038406f8de101862cc411b839d04922d846fe8aee8237033455680dd01be383c5b08de1166208dc6c68aef01fa37f4177860f0c4207ea03ac691081227cc0d9802300ea107c1ab89f700c601cc2f38653063901d620480750d2227cc0d980230fe22844080803b13f6046c71b8a15061637944fb806318d1379602689f69b7305e46b2c4c71439046e21081110366045c08d81691dc205e41078a0d08ba28746f28a2898d335944fd4aaf87920f3c1c1469180ea1a445578e37149d2abe34880750812008c6db84c714a91a4603a840900460a1414b81c5155e1a446348a7d1b6f012420b817d068e111473c4c6980920c2c0d9802300c615146348b45007a00ec5658a93020205dc08b8d658c0218142e385e7010e01c2634c3411201151620b817d068e11142a28e828d23) (ReplayFast.packedGroup 6 0x38402080610bb6369c1958b9508ea111476d4475804610ac02c8b6115020384510802b008201842ed8da706562e546f38689098e38ec5c0442b961e0384011804115de2884015817108562d842288ede88572c3c5778a2102e200ac07080230082015c5408aad039e01842ed814500c62962071c5e10d010386510834d068200ac1a58b8116c22ddc0718acf084e008c00a800501c22bbc567816d00ae2ab45408041161e073c52c80631c9a051430040e3885e2cc40c38e5c81c30384071810b00b20082210c427006e180c6d2439186f20e421facb311cd60e460668a94828b040c2f5864b0292051403c83f5015a171a1bdc0390e590cbe20b817508dd0c66158859283f32c2c1a38b0283ef016472940a181422b6c0be8aea814305c40ba8b0a80f70a1414b81c5051a008c02c81e100ae010406e80df0986133c03d87a1004a07d441e87f30e021c14458861f00d6172c0508ab28197108452a407d804a36da03dc0230082290c0388a5c805f00bc4fb407183a238746f9402f93e628240118005005e285402c8a05039e01f40658a1d02e63664307862100e2288403d81f481972824011802f142a016402b828d052e078450281cf00fa28344fe89f3000a0a140fb807b0852032c0df8e5d1cd6286406789fa8197391c06541f780fa2824011802f142a016450281cf051a0a5c0f089f3000a0a140e28a211c8e06cc065cee1113901f603e84d1146101f60b48023005e28545048059140a073c02080dd01be287422381f900eb0bbc07e4071836607d2017c1f7065e282403881d3144a0c6450c8321061627cc0318023000a0a5c1428293005e06041bd843b1aee0ddc0e28379045e04e2017c02300aa27f44f98a09008228040d7802f00ea27ec5068169030a28741bc80cb1aba284203ac02f020201f42e3860100ea179c50e438b907601dc45241f7941201c40e98a250632286419089f3072207da038c297051a01c40f38023065e054418c8a1907160e464f98a090046001414b8285052635dc1bc8377038a28844fd8a29036638e450082331b7217421c5ca0913e601c414b828d03ce0dee19081f79422130c2638a21143a032c480407b834e1a42038c023065e01544fe89f300c6010406e80df01fa0bbc038807b0bda19740fb8a25089211d442b41f7804601044f9806300f617bc31181f7141101c618c8a1901be037407e82ef00460c8418589f300c628240208297050a0d7c512837b13f6130c0fb81c51442187c0d9872100e10dee1bc837b142228a401884230716194c31081f7898607dc0d98a208717284471780cb1ac90cbe19089f300c62824011804101ba037c502805b08a2073c07e82ef065e0d7c1c58a2480e3179401685cb010e01c40d984c314410e2e26381f902e62872197c1cf08a20e2c03d82370bda004432e832e8633008c18c8a0500aa27f41c883ad079e0c841d389f314120a5c14280df0856074c51284c3038a28840d9884b00ee240a215c0230632281402a89fd075a0f3c19083a70856056c32c839113e6282414b828501be071451081b311d202944254691835e3ac45004659852e0a3426181e68857008c02a89fd07220eb41e78321074e10ac512835f127510ae011805513fa0e441d683cf06420e9c2638a1d068624ca18cc3ad1412008c00283c9079e04ec18c81691dc205cc50e8a0d085e39ac09b822507090c660118a0908a227cc03180411bd234ac308864b06be197c3418a2506320cb46fc838d145a131c50e8695145219fc518431986863592013c0e101ba009c0fd8e731471052e3978074823729540d78aca80bb0174526408987a60f241e78a4f035e378a02ec1af1585010e0668aa880470224011805d023629545c28a1d0cb2010c6ba8aeb02e2011c6f9860d1afe0cdc18c803b00722d140a58aca80871964044811b143a008c52a805d170a0a5c0708285051a038c0f38a7d03a61a440218d83037e2b2c0d7842b1139010e01180890236287432c829700ba0a340f3869114aa29f45c28a93168a010c6ba8aea80870c240318043004a040c7308df3069618345b985cb066a01f4554469182d205c47298aea8cb3022408d805d052e0a345ae81e70cb11a1e07080dd007239ca32cc0890236287402e8b8514aa008c32c810b0d0e2d141a086908d0f008c52a829701c20a14071830d1b0600840df803b0d0e0ddc5b983450d23030453e468795262b2c0d78177020201241858025050a03741498b89046610941078e4d11ca1fdc043860100d6171a32cc05d0112046c5c28449143a01240118a55004a0a5c070828501c62bac0b881d1029218446f3806106822d146c181bf159606340d786de8c3b290c5788ae5018229aa302c025005629322f3c18514190176261805c83f700a40128a3e829705dc650412380921964703408980ba130c04440cb942a0cfc50840898246008c02e8297050a052c0df81fb069e0d341a3808914a629345278d13019502260be82850526059c0448ad316f22d340d78d13152e0ddc5cf82330ece1746107889e811305f42f380891592174453d45e79586174453a408982fa0a141498d7700760ddc1198089151229942e8c1af1cee228c2e84089852e0a340f3817d08ce037404481af14d2074c2f3806f011a245a2f3c42b0fe50226012817d0bce17946bf807514d2)))) (q (q (ReplayFast.packedGroup 6 0x27c09d81488e0b350413b470184e61bfe08e818c8dd30b2c49246df840a0a7235bc3fd07f6150a351c29d1a960674209469d8256070a00bc017018d137626e84128487027c121421984320a7234ac2ed0b5d1a4e04c80ec8d2314c4209436386c60e02343c2cb1a8519d62ec82f48cbb0b9414e4659833a122a123c2bb023a091c1194653882618940ae82528c4b148429584128c4704740c94621857604ac0cc81c08c3f12d425c8412865f111c197461d854a3b32091c3450245183e0b98e42815f106405740a3884a028a302c42d1cb5180e1548d528097012c6f441ff820e07fa2f7c1070c49173e08385ce8bdb0ab476745eb856203aa2f3c05318f5179621c8ed08bc30d2c6ff4035806a37c22efc2af1d45174e2178e748ba305cc6cc40c9861e03222e5c0510ce9171e1528d3289ab00f471c447587b63aea215c0590d6d102601e8dd887ef0bd46a08ece87eb025c07643f3856217d435480e91cae38d21e9c14f1ba50f3e2dd859c87630aec06e8d35078e03b21c8c47f038d0e2e25d832b8b6e3672194c3b107e10c6e1718cf085270bb42d5424785220a0408e81c0848b0aec134811d1a4e397a0fdc2eb097616a20fcc5231c1107d61768d9d0b5612dc70441c7823a09a40c9416785da03ca0a4c24704f209120a2c0471c51046e3288e8a81c3038408d817d02ea30f208dcc4702e23102070cbb5176e05cc5dd40cb877a0eec1db89b081630e6c20240af8886152c23840a3841e0462050cdb50291024e27c859a805f106c1a486a2804f009c0174089806e109c6d2407b802a370a013c0a3099a009a03cc1851cb9017620d8043888e11ba013c05d00f2009c5ae8b030146008c02080050986293c53c804316ca0224730807b0c3902261a68d81167d01ee0e980a3086a010c74185df0c4207d40d3813503022c9a013c0a300460104002804300f60d1c2228027004a01846d985db1bce369c344809301122a0c6bb85d28113129c044409380460d7c044c089000a028c6bb84c31699022622280431c75009e1a38043014628d401385dd0ca235dc302831b1499009e0138a4880f7028c5858a7d14aa008c002811b01822e142608b9080f3017401180410086028c14b828d01be36f40fd80cb00c217742ed8d7f1b4e0224185807b039607840ad805502a201e45858acb14aa29f4554810118aa06bc03185cb07e620ec057832c80f30c2c0118041008607ec03085db0bd6369c222832d012629a451f8a9d00c601e405780b10e12171a049c043081102265ae8b03011219cc562407b804601ec020804303f6028c02e80cb00c2176c6d38093014210240704093804606340ac80550082010c0fd80a300ba032c03085db1b4e17746bf801316162b2c52a8a7d1552328462a80c10cea2d142128b85171a024c5c440cb804600140fc811b16ba293c1a6834f0986059a03dc1fb1b7a017401180050086028c06f80a100f6032c08d808914f20e2c44e411b868e0d046bb8b448197010c02e81fb01420f4c011804107920f3c03085db1b4e22bc06580e11bc5032e0fd807b1b7a008c02080df019630cc0d7838b14f90386534832b15a501ee0fc8b0314de2c2c589844106be36ca02ec02300b201ec0c6828d052e078402080050086028c2618d7700ba2bac55b8adb14860384570405d8046010402e8b13170a2b4c52e8b4d01c30d34619405d83f636f4011804101c218446f38061028a075c44e81c700ba0d3408d41c796160d3457f40e1889637cc0a481d714dd01ee011805900ae01040028043014601ec0c884c31b0203845898aff15b629bc5858a45069a3982070c04301c2071c5418a7d14d637ac53a41c7804e176c6f3864b0d12071c3498e671709071e5758af11c4a2b82070cd8101c20d345508687019a2a3a0a2ca7d069a29d2070caa90d0e0334549402780c23a0c013407b80f62c2c522802314de016456d80410086038473080a1162503861a68d8115fd01ee0118005014610d409a81a7008601ea050c4c30145010e0518169099a00bc0e384350046001407081370446028402a814502fa010c5494145899a00bc050802300aa05120e3c1c7161605ec55d41c782fa05dc5654145899a2a7c585817b157610d4011800509aa033454540e1965a05f457d40ad8a72095a026c35f0099028e54080ad15de028c0708b490046001414b8285051a0a4c0a28aad00ae28845b08347068a2e045bb837906ee2a545cc8329159e071c119820f161e07840e78ed311b50ca61bc8297050a0ca40e28e3886530a5c1428293030e07141178dd8828b28840708b49019a034454a837916ed02b605180e11692008c02c805516c22884556834507222dda051c0e11692008c0208005052e0a1406f83f51442051402c805515022d84556830b161e071452c80251d06018c2ee85db1b4e0ca40aa80ad0dd221a405185ca8653228471c8ed2815b0c2c020815502a202b42e583f71c361d3a056c0ad015e247c03b8328828b2a045778a2107ea008c0a28aad00ae2d842288b0f14b22cd4340414595de28841fa802300822c3c52c81cf004a3a0c03181450bb50fd6510842b07ea2e02215c17d161d0fd6011800502d20a5c1428b0f038a05dc7238ace81c3008c587842b00aa288455680e102fa05dc5c083f5159d0386011842b144200ac540805916c2) (q (ReplayFast.packedGroup 6 0x35cc63b468d88a2370224cc35700621a3424c4c478ace157c671856519d60d2c5fa4c458226320a5c6c2b3171a0c1a2a9c55311d1310617a8b3f967e19225ccc45504692a862de8aa0959f0a7c17a492f97320d341a38cc2826705840af83fb1d1104c60988133000a0fec0b247f984ba24ba349c2690ff10da61518692852f0f8456740a38066028a104c20906d10a1614b8027091a0a140e2491d85aa2472611c2a3184530fe16882cd059624a25aec22d06fe08aa5accb59187e31440e88c4496b32d745ac8ca4987b0abc2c84c3b86ca03f2619c2ad01d51a4e1568692864f042c1934c23944a03aa60fcd4f1b2930161f9829103892ffe231841297f30eec1dc89bc8347068c2454b9f97d20cfc5f54b99998a0d046654b9599c20d046734b7796e62fe45bb8c0497232f845ed833f17b90e161e583c507092e36144827f045917361f885cd04ed2de60848b7897130f6c2cf4b6582ea2b72479cb6515f91a4e15888f286cb0af4349408386ca020a31dc0df0c750fde15683f6970b128c4474b65941e05f45974a15942a2d925c0c2a301d52dce5b98cff0682341a5bcc10d03812dde19f8bfe96e70d1c1a68cf896db10d42524b69891a009a50aca1516d205cc5e84b69942a2fba101c10916d1020e101808296c3088c5b043738a0e08ca1b5c37306d51a8e15d86a296d3042c0c447fd854a0bd210ec2a305420a943fe4219843a08625b2cca317b205d465e474585420a943a24b619b0208941c3474f857a03746a5874f05392d760e981cf19692d660eb8cd296ab0a9469f4b4d8d5236525a4cc23036a32225a2c2cb04812cfe33383f0966b0eec2aa4017801e005a527c5ed1a82293a550c3d715412cc616882cf11292bae1eb8d970b35228e15886a915d6164a053c0dd1145029605280a691470f6c4514b2d88721422452c26911492c9e1ec83829647093413744dd9a7213741ea40c3821e007400980c304ad2c7e1eb8d62963734c46d54b1782ea32a21fac3d905820fd255fc2db157d16fe15c82db0b7d2c4e0eb8ca89617138c1d68b0a828f040c70f8146961f0a942c94b0b8a1615ea583c51f0a523a72581c45f1b5d2bfe0cb82a70c4d2bee1f789688e0b1c143014637922a18dc0a44137826e070a578c121038527ee23e89fa9577149455d4aef82222bae24681c295cb119c0c64ae19ab2180a2fdc60305a607f42fd4a978552023454b860295b70b445624ad7829e0b8c6d8436986d21382569c1fd1d952b3e1f383eb13a52b2e14f8ab6959307f40ea4ac5944a180a561c1090216062a2dfc5bf157f0984183409387ae024a556c5c315592aee1df8dec83ab14440ea4ab785a20bd2559c2cb05a2261a557c3e913d12ab6135830691cb0b9c4724aa985b6097c1834aa588aa104a550c4f90b2d28d61728a348bcf014c6e485e687a70c6c14883d2949b29342fb4a9d8b6e245a13eca9d0c0506a60d4827c8afb138c2be4a9f885e04da277c4ef1b8d2a762fe86b31a8d2a5e2fb862d04212a5605589429527044c64c4a91832a18e2547c2dd060d2a2e6ac821495131ac417c86028b1f0ac42c785ea950705e40bb8bee95030c4c186838094fb16cc41e498394fa260c4c34a7d94fa27b428a89e894fb144428b89e494f70a840dc4a79857e003427a8a75845e00e41164a6f880a33da447c2bf0a0a0f5c2cf40a581560294447405580aa0792535c15b03c929a665f8c83036a307a533c17b17b129961f7891094bb054c0f240b98b163802059c0b90166008252cca5500aa078236fc5890dbd29560f381e108ba0592529c5151a3d293e15082f6949b17c406b4a498f621ed40104a4585ce3a9a521c22b087208ba32ec057018d18ee100865c828731240da8c3a8283050c0a0863a83ab0b4c35a863303aa18e251fc3bf1a5d28f62938254947334c471a4a35817a03ca0dbc2e10b760c1a0b1c163036d163e2fe858e946312dc2d44a2d879a0f1c1c14a2987d6265a512cd4105e9286650c8c8b194e2f8250cca1902ea05ec63e4a218b0a0a4c6ce8459114528765f38ca902da324a50ccbc902de2f3a50ac17d02e232aa508c2b101d1160623b8580941b302c0bc8bcc9307260c287897e940b2f5c5f381731815280610082508b1f1acc2c749fd814a2f1a4fdc479082527de14881be8437086c14e49f38c6617ca499c13d17a124be100852704a5247e74b8eb50b51245e29382928c431284310469387b21a4a329c201025634d42c48652922b0b2c17a472d810a1cb2350c2ed0d4123de148823291d30a942c848e58a7216ba46fc5bd08e9237609d81e491870fac44348b187d624120eac1d50b45194e1008d3505c6162c32948ab823a070a452c4fd024a08c20facd9d096607d2451cd39086121a6087874e9097066474a483d897636722ffc58b033a0a72095c2bb025613f411640f18bfe186c0788638903b119c0c848038b6e37723fcc47f023a062a0eac27b03aa09023fbc2b101d2353c71a41bb8376058e30c85f8812b01540b1408f811e025401047f3859a0b3c42c46a18d42015407947f185220a0c14b8724814f25fc053886e8f430814270479f8e761cfc20947678a4a363a3a7c2030041076627e857c81e3076411c80f08e5b138c11946918a6e1a42393c15103c91c966a58dfb05391c8616782cb10dd1ba616686e88e13) (ReplayFast.packedGroup 6 0x424020835b0692281c2c4858b061e104c22d83c707a20a6c5818a2f143600941478295066a27fc12b823d144e281c14c828f03c6282c0b984728083117c1a4834d087210d420d8309051e0a54725804100ae01644ff8a071436288c51589f9088e0ce4513848303ae0534517835d04a200f20a6c10309ae08f41fc86130299117e2ed845f143d176e084842f1039117e1a5802505320a3c5ba8b2f06ba2e3c19a8aab08be3584576823d06722e1c58681e302e211ce0e888ac88bf0d7414782951bde095a01ec5890b0e117c6534025804a37bc01e444b89922dc201ec03d004a0604594435b8b1616241878bfe830f1324519403d804a060401e8a0e8003123c000867a807b00940c1803d03022cba03ec4c9172500f60128187007a060457e8d77149601f45994187868e11140248025030205a41ad8b24809716242c384610a7900960b48753009600945038d8115c60d340218ae71c761a1432880250096281c6c0867d15c5010e1a6818715d212a457a835d15ee010c057435d8b12161c2b48224830f0c3c1a6858b07a20a6c1e38109030e2bdc581843915ea17842a88df6830f0d3420d812f00871a14328867c804b012c0128a0b00861a0c32585d113f1038e2c4858501c5010e0128043016336045094043804a012c22381690836010c515846d02d202c450d85890b0e15242a58a2f030e0cfc50b822588be0e6c29e418782d238ea058c5511b41010e012804b088e1d4c0b485890b0a089459684a91951009602587530086183432880250d02012c021864b0d0602c41a38169004a111c60c846e804b012c05883470086192c34184470ea605a432e80250bb62c62012c04b008618446f3864b0d0602c41a3865f0d1a0e340238025065e11cc673854918a20c840258753030e161c12d844b080a152c23284c306b911ce025816908e519762c48585044a2cb4254837f0ada249c5bf40b18086192c341860d0ca2012c3a9816901621972493c0d3153519766c086811832249c32e8b510aa22d0a493c44708d91a062c48585044a2cb42b68b570cfb106c32e40b19b021d4c25480430c961a0c30686510096111c60c80b10cbb0d3470140b1983205a42c2858716822d4423685490a962d5c5a980b104be1712021c047009605a4021834d068e36045808b411be60ce45a744a98b12161411285731659010e025875302d216242c28d8100860894596856d16ae00ac2ee404382d21d4c0258d810bc6010c3448de7095205a43a9804b1b02178c2e88a76808730640b480428bc7111c0238b010056177458c85db0056388a2eec41b0b1216141128b2d0a9238bc6ab85648bb71064237445188de3884634444b844a2982071c2251659012e3a98187161a287c576804b01c6314421f844b0c221a0453f444b808e112a071c45100961d4c0c38a1f15da011c58681690b160a641478587168e00ac0f08a7f097a10fc071450d8cc2178c634445180961d4c0c38a1f02d21142254c02b18d111465768047161a2e1c6f986110897379c0128a56828f0c142a0404b80961d4c0c38a1f15da2c340b48299051e36045a38c4706962dd419c81e3170e0744576844b06120a3c2c38295066a03245558257171e08f44938929124214342548b93028e107c2678b828673162c14c828f0b0e116c0f084bc80971d4c0c38aed05320a1c134804b15560ce42288b47007a330c204445188a2287a19cc269030e287c0238b0d02d2162c2c4810906722d1c01580610bba176c328864b1be62e1c33e8b5f061e197233ec67d01a22e3c2b48b748673102465a8b5f0cfa334c5c7404b8ea6098c134818715da287c586816919ce2d1c015804b19e20ce4634830f143e011c0b4858b0b1204242ee85db0ca2192c6f98b870cbb116c20984151c050ce61a58b75073a0ce432e83fb001204e2678c1690ea6061c50f826919ce012c1878b4700562bb40238b0d0b16162408481210826116c5c38df30c22379c634845186962e4c2bb8b748097287c5a3802b15da2c345af8c4708a229fc02586111bce31a2673ccc50811334e2b18b92998b00f414c8287198735dc0e24cb598a2116c5c381a7008e01c45864cab8b12161c29e853f071a08dc655450f8a1e2ea2655cd8b0d192a962688a32903b162c2c4830f15491d4e3a98b2518a2207423c8b2e8ea706445078cab16520d04084842f08f22bf456f858b053216241478413196a078c59b81d10ea532d62628b3c9957162c2c48109061e2074597842f154932a62a48da11435329e1cd8546994b0d1c1a68b409943105c2364c7b96ae0d045194c778a9e2cea62ac54f165531462c5858902120c3421d841280bb2b7c02e8b2498932e5c7128b4a95cf11142238ae6988f2d7c5a38341143d306620d841916a1195e0d88c188acb111c23840a1888e02822afc02b083e38ba2adc47b0ace15942af855b0cae0c7c675800517ea0d143048ce88caf159c2af8bf50aca157c2b38ceb18a2159c2af8657067633a232bc55f0ace311c32b8cac988f11fc6b946578ace157c62385db0c9611442b3855f0cad311e0248c29198200960128c548caf31343408cc08ab7157c2b38cc119c61594675855b19ea2fd42f086570bc600ac6238c69195a3124024804519d20cec63b4c4980c205a46244c69808e31560b8806098a3034463b4c4981a2))) (q (ReplayFast.packedGroup 6 0x54006840f00362924046877904d208c408e879f064f307c2f6432199d2338c19f8cee849707dc19083b907e219b42fa86a9064e17ac18c81b304950c9e187830d01821344667834117cd092e0fb83b907e219b42fa86a90496180c18c876b0f5a1cc424688ab1c921c4c3aa81f107da1e2c07c86ea864307dc1dc83f10cda19c42fa86a90cc617ac3018319091a0c840d983df003e0054006830d00361cdc3b888ab1c920c9c38a875900be07c41a88bb90c1e2f4a190c30f061a331c26880c0853718fc18c424b8bea1aa42f58357063108966a783188447138c04287f683ef1e941ef87a2830f15c42844175899a070a0a6c10b082601ec0068e40818324bc5c840a1836601c203ec425035e1cbc72640438a520e92000c39b000100f662a8c7716f900c61588d43063100ae023817100e100960ba844708a10006000802b004a287c2ed8a16804b00ac0008025029a2d7a012c02b0086176c5868031170e00f40128299051e37bc0208aec8087176c58681711bde2bb2018c02b0bb601f2015c03100562d3c2648b56805700c40158187144d00ae01880010056112c5b3402b806200ac20b803d004a03040fb80431742105c0508af3065e1a14328855e8143358411b824b1746110c2a584d708d61a0c34c851b071a10aa021c58b0b0e116c25e81cb1bde010c0be8b64808700f4021804701410306018805d166d00d65958551167100c60188afd018200d20fbc02504520892060c03d141637bc56e81750bc500d60008b04806300c4220802b082e00f401a8a1302fa11bc341864b0bc202be0e88144806b00ac20b803d093202bc4fa803d082e1264246817d1c4a1a14328803d004a0a6414381c50bca298401a8a3b04463412057c03d08ce23cc71286830d1e1a143288031088200ac241802505320a3c2af80c1096202bc25740c1839607440fb8a06815f129c2568def03c622ba018c02b082e000401e8b4109322942015c00100562d8c2678b70805700f42c5858902120c3c2ed802b168e2e0c21a8a5706b6104c586803115da10fc22d8b8703a2287c0b880471caa31a2015c30f0b161624084802b08b6104c21a84c9173901766f78338805700ac6f7804d15ba05d4505404d82e605f4503402b815e0174015804d172d00ae01e8e250d0a194402680c10056288a060c41b007a38ba057c03d004a0a64147810916962d3c580843506b62b8c020c1e300810176187803d0b160f4414d83c7021203046248e25086a297c1ad8b0300622bcc02e8ba30bba02bc5d040c181822c442678b2081831a0c32586850ca20c3c01e80250b160f4414d83c702120c845cb843514be0d6c581803115e62e8c1998ab1066a2dec3268df101810c866f78299050e0a3c0f18321099e0712190c03d004a010457c4225895228b2026c58b0b0a2db2000c001075a00941128001075a117a000c587004a00f40718001009a23ca071c8cd07c2231a02ccadf02ea283a000c0590002038c5d483178aee051a071c0e300b109262c4858708c2092c29f40e38ad2051c25483c7079a0e242b4804d007a0094308822307f609c412580e3143e2bb465581711619038e5198af902ea32aa02cc001078e0f345be83810aba038a000c63d089a013401e8025078e0f3412484a900022d1c02c8c1908d61a0c6d385cb1546284c1c4861107f6393c571817516ae15dc4644001872a013419080250952113418583c7079a000430883888003106c01e802507f610d4727800114562e6c57a8e031aae0cba000c41b09ae152c23586850ca21a5c33e8e2f062e13ac0008a22872b013419080250952113418583c7079a2e2c50f842309ae0e5432783890c220fec21a8e4f17062bb408185c9090601f45c34395884600f470143218a160c841e683ab072a38c45c94395807a142c1e683210756113420d839508d61a1434186511b4e172c33e89fe872b38c426a42498a160134190803d004a0f345ba83a51436092455383950cba2312124cb43009a2dd431e8a1b007a009432e83210a160f341d2844d0b0e38ec46688c50d06145c3258dfd11720924574465d82fa2c2231ec63d009a2cba31ecb25009a23cc226803d1c761a14328867d141d135626a84728c2300e473444d589522cf2239cb930a962e9a22fc3cd078e0e02112c229145903065d0822915310136263828f0532079c01e804d148e297c51b81d306be24c2026c025085e131c147829903ce2a9401e858b07a2162414383c7079a042426681c51c8e003400284130d8a10fc0268b15150a2d3c4808b96809b030456e8a7100c6075c02640c1818229b40b8804183a222ba01ec0411b0200f42688c7a807b00f4020814d89a22dc2020c041007a0e6c62340b1994a285c19f8a12808301041a3833f0161010601e8a17069a0e6c5a0403d829a01042ed803d168e176c084843b06b62bb401284d5161a05c465a403d80820d3c22f8225007a05f40ba84730bc337bc5714473821210ec1ad8adc844b08941cdc025198a1352112c5490b12161c5a18059044a2d4a02cc5490a962c940718b50807b36040128b4308e62d4401e8ae31ac2016421582371c6e0e341cd8b4f16a6110423684d70c7900f6223804708da1a0c3258e2d046e0cd401e8aa3047a2d4a239c4a91649117e02084171b022d2c2678b56829b02c4020c45f069a) (q (ReplayFast.packedGroup 6 0x1140198b931c1e0de455a8a9b019a28ca019cb3d00f62dfc022800115b210740388a9b006635fc342835d1752110c0008ad9083a119c1bb847308d900ce0008ad9006616242c281190146082c5d385731ba901c6022807b06f22dfa030c6511c550116519808900022b645ab807b16fe2c840308b931c1e2ad4022842103622e7403d8b7f167a162c2c2842900f212fc2528af9174a069c038406194662c84044800115b22d5c213803700f62dfc1ae8ba90886009471d8af90d1210ac6f3839d00c2011455a408996ae02245c9834d146502260008ad916ae109c01b84cd173a2c8404486070caa0c741ab8a6280f70d745d4828f052a0f341d6807b16ae046c55a83a9072610ac57c8257047a25c41a58a32823701ec1ae8ba9023639945c9411b80022b645ab84430a9e0d246d080c182361a1203dc07b08aa2e4c2f0835d00f6118c22a80c100ae2be42f28a3281832ea45c9854f15f20eb41478295079a2ad41d48257072608f44c080cf0bbe15ea03dc3ad06ba2ea40008ad9079a01ec5c9841d0bc604bc341864b01822ad41d4833308562be2060c35d175201ec5c9800115b210742f1812f0d0a35fc02b8a33005219cc2f28af902160d6c21980c08bcb000456c8ba91726107409786851afe00a408c820b0d06192c22183ad167a011c0698e2d153608dc1bf803b010235bc2bd80f704dd178e03d8b930bc30d3c519407b8b161624216807b066d0d76519833b156a2cf41ae80d116fd177e1bf8a9a8bbb2c840008ad902ee28ca2edc291050608aa0a5c179035e052a21ac00d086a00fa2e5c0091bbd172615189148adf0ba46b5456b9a9209fc6b5455f85d2079a2aec2a3156d154617385ac88df0b6c237451b84b2361a275c3bb070113566258b1319b512c616e8d50895f38fc18344a988fe064224cc5b50b3911be12c8e6288d70c1465e4451860a064a226c2e10b5103065ce81b116410036060800c884b31fc64181711795030606083e107be1f2220bc2b3082d0e061c08602881b2ff4601833f18150ffe0588c46872b0ab40d980ea861b0acc186431185823522060c0c101ba161c1ec8d3881cb0b0c2518b1e81830c4417780fd01be03941eb83df0d9a03043e14311872a03e4188439587be1e421c4c2ed03d10cbe2d9866a86270a0c0db431187be0f8c377430d84ce0c1a09bc1fd152d035e04680d681cb161c69c401b8586128c2cc401585863942006c01b0daa03941888797054603a42fa864305ea003416682d1059e1d8400a87de803f044c0f98c8280371034006401594fa1bd2006c7d9084a1f64006801f0036005452483d906221e5c197844d0fa611bc15283ff061a0c4c17a86430d5223a42c984e3091a0e541c48099026d113618887970fb2039406086d5089a0d943bc432f8fb20cbc3bc80c10daa02641888797065e1f64060800d003e006c00a86d514921de415280f50dea3b9432186a911d2164c271848d048e0e5220dc41b172a2fba197c7d9084a11443e9832f091a11ac27183d915020efc3e680f507d21bd2237c2cd05a20b3c3b087df07161bd2235c7d906221e5c15280e51b461ab4359862d0bb23a7c3ec83110ffa1e5a197c32f03860f6400080dd1a71114618887970fb20394226c4e9054a355469486b304f219d2197c7d9084a1cfc07a86f50fb20c443cb82a51dca190c354832e881f170425183d71d650c463dd80f907da1bd2118c5c10cd50396042823107b20392187cd311dc90396042830f08ce0c34189844d07120c442b9856b01ca1e92188c08508a20c4c186838907fe103c188445f9dca34c42ef4451810a112a187c0850462037404283ff081e0c34189845107b20e243d2830f0ade112c188c3650a110c3e1878311061a311c1b54451810a11361868313164d08c636a808d04621de2225c3db058a03b221fc2eb1aa1105e12c8e148463105c11844078566101a212c0c10da9108e10082e71479106e5cf8347069a337a20bc30d062614141eb8388881b161406e83db1a71101e1008259045d0f46152891487370a8c34f42518402096416d8250872b1f6424b873e8703357c1f8435182f628ca19cc2e70ff10c866668c87036a3082125c2dd1b6108c606087d8811306c404441f796e60d141a7834b19f505ce19e834317f505361a48c0081cb0c3c1868320818307dc12580e50e36017c006801f00360054524840d080e0ffc207830d046201bc3cf87bb018213442668bfd06ae303a060c01500461c6c206840707fe0c3c207830d01820ce4058846902f205cc3e98b9f06a22f340a68bd686a30ffc18684cf0ada15dc0e18611070d0ce66058c01177613241af8c0884630c3c1868baf17662eb419f84d11761039612580e50fa609f43bc823109c638d435882f9142202143da840d080e0ffc00a840f0bda1e7c15d811d1a7a22ac1488199099a08ac37f825b1ae108c6206840707fe007c00a800d081e006c52482310d620be450885ed010a1e7c15d811d11ee34f2118c40d080e0ffc20783191b2a1234455879e844b089450840e58496103420383ff081e08c450885fd0d6638d418c84e3091a03943bc82450f3e0cbe6ca87b481cb07dc15880e5061e007c006830d041602741978bc518ce0d04632432f8b6e170c3ef8adb0f2d08c6125823109fe02343bc4231810a103420383ff003e) (ReplayFast.packedGroup 6 0x2c1a080c00d0e49038e00687f0818300340fa40b1801a194a057c00d0d21028e00681f8807f003401f4089801a3a7203dc00d0c3d0186006862480bb00347634059801a13b2029c00d1d7d014600684f4809700346b64047801a3712020c00d1b7500f60068d96806f00342184033801a104a010c00d004100be30480051cd900a629285a6804b00a4020802500b2119c0008299051e161c0c581e115be29cc57e81cf116a0f8445940258082119c0148001032623cc03d8029008237bc233800111e6064c1ff8053006600940148001050e0a541bb84cf045a0de402e804b113d00960128041005200040308ac0804b00946f7802900a20034020841d0052009401e802f0b12162c0858037011210dc20983cd08c20e94023858716762ca41c789b507d60722044c00d008200a4012803d006e00bc08584670b1616242c383cd011210cc2098461074a15fc4d983e7137902260148b330052010420e8025007a00bc5948ddb0d0a35fc08b8a4a808f00a45954037805e00940208029006e0144592803d1652011c030c17915f9011e20e80c11bb500f62c48587079a1524355803c806f37bc012402f805200bc0204025808200a4012802f96560d3c5074025808200a4017808915fa00045608a0f004a2b7a017c029008201642338001031e00bc4648585119600cc147829509c6156412988b90b8622fc01ac2a50d0e23a2017c041005200042c28033050e0a542a4803d006a00bc1bf822b1bad00be0008b2b15822bf45078adf164a111c023802f006e2cdc2608b3280a3000456040418082014202ec00115822ce41078a8c809700040258abd148e06d45884051965e00a6019804100ba287c586806102362e3c6f78b5f00a2000456681770052048a030c1470ada2e2c2648001159a2bb40238177170e37cc3068d7f1ce2295a02ec033028e04040518001008201840c6804d006615242b685630aee0224058834f025e2df4574805d08862dec34580ae81630404051800100820634026807b8b0e038a030c10101460104019807b00ba0a6414781e3009a00041438a07031a289c0e884cf0382018444e407b81460404026803300f604642b180b1145d04660a3803280f7028c08080410066051c02685490ada158c2bb808900f61a0c325811915ee17445434119879a0e94000818d0232285c50d838f1189040605180330002046c08c8def028a280c5178a17083a110c05881470a9215b42bb8ddb1456286c34184d7071e369c34c851907d636a2058ca170616110c0008a03083a0404058834314360ddc26484cf1456289c511854b09ae328424185d6828b00cc0518def0232046c000814501620d3c1a3805316b62b1c5b7857706ee040420e84430992133c5b58b6716c6152c26b81b11942120c3a185d6828b051409d823d006616142c38305028e098c13483e7137e25d44c68955054a02ac569423d8066046c2c383cd062e0e944da83e1136105162c380a30066046408d8def028a04bc07141458232000414c8287142e0c5c2678a1b038201841a188a0825f0464000834f068e02c45638b5b16de014c2bb8377099e2dac5b1854b036222a208cc00102f205f450140a3808200cc08c8add1416046c08a80a302f60c5c58e8b09069e04bc3418da71c0e37bc582411b8ac6092208cc1150202028c00085870276111c0b78a0b031a051c2a4856d0ac615dc58c8b1d1612135c1a7870f119a11c434286830cf6192c264814509562c5208ac0011579028e000841d1579028657f86428113000420e841915a901ee2b2847108862bda03ccb4d0c8501c60bc816b15d901860008a030362288a025c00100c2012c5684061836206bc52d405380020a6414381be804b00a40124051862e2dd201bc41f006e06c4722404b83662902024c16b02ee281a022c00115ba2af40b68a0a80831344019c5dd008200cc5b88049167a01145c98051030a012a028c04517262cf40198b71008231ec302845700a22be2025c04b15f10146029860508a62e942668b21173a0284531404b80662dc40298041008a2e4c59e800115b228cc63d8b21005210b41bc8a9b14c606bc02586010c9637cc2638ba48097000456c85890b0a028c08a8ba70416061a024cb7f068a28ca020c045172600cc5b88b3d0b0e01241c6807100822be40c2804b119a143c4644041801a2cf40198b71008a2e4c02480710b1616242c38041174a114c028847d082601843d440718ace15e45d4838f16fd01861c685890b0e14f428787a680a300340228b9300822e942298049071a00cc5b8800115b2162c2c485870e1a23342098415085a2d5c030860d1bfa08dc28b85471751010602884a702760a6414780411641014600684a7027601145c9858b053216241478b2103c607443a889fa809301145c9803316e22cf40388049174a112402886610c2601e457c80531be62c8203cc3cd1b1a0eac1d3856904910146346832d15f201446c68ab4809300340388045172600cc5b88b3d00022b642c58589079a114c024870d082610542168b5700c2196c3468af91b1a0eac23d8248809300040248ad880e301145c9803316e22cf40008ad9118a01260c28af914662c8434680290a1901160198b7114660d1c0008ad9008a1114606834700022b6402480291c450116000835115b100ce2ee807b16fe))))) (q (q (q (ReplayFast.packedGroup 6 0x8aa038c0ff0da10066152830f1aa9004e0858109040601c400985710319004e03f80f500e2080c01384010822004c284826f07260b9c0b78013004e01fc07a807108021044284820304de0e4c16482e7084210d427183e30dee0bd432285d5021604241dd8ae50aad004e03f80f5004e1124101807100fe096c07a84e30016004c00e801901d61d1408786f10e761f5422f8a48821f046c17a86430d5223a41f186f881d71414038407f80e2009c03f80eb021e1d0428287990dae1dec07e82a108861d8c30182cd03de0df2087c0eb09f201c2075c071040603ac200841104b6098c28440eb804e080c03884e300fe03ac10e810f04d21b5c3f0816d0f0d061e51c82f4821f080c0388401021610440848187031903ae3cc872b0d8e09a413182ad0ed21df4301808d03fa2a2a03fc07109c6080c01384010822152403f850904b60884075810f07da1e32087c4e3043a0b3c17a86430d5206b408786c0835b138c71a83aa82db28e448a40eb81d61b9c04c842081d708740b6809901d61cec1f0874682db1be435e86e514720f42075c413122a190c35480eb021f30f436c40eb9c6a1f541f087e28133037c213407f88c6009c22280df0a9201c4101802700fe109c17682210b2a16ac137824d01e501fe013820300e201fc22180df0b0a002c086801d021e104c12d82e5013a0a742ca80990e761b443ae877503de0234630409987c20f7c3e2407f8a9208dc282826e80e3114c04c807101ea01fc21a800b003a0424221873b0eea1b4404e875d011a0b340f7819718b6317c178820d1b5901fe04c807101ea114c101825b08861cec368875d0dd207bc52787b080e301c403f8109021619ac235888e80ff10ac101802704de114c21a807101d602641728393088605b451a83af00fd05b633686770bea176417a82cd028710c43a440ad85ca042c08780bd015901fe36787730e721d6c0f7870480e3026407a809901be10ac10180270016007403f826f013a0b1c17284271a96171454d8071071d01fe04c844301d6114c215820302d2096c1d48443043a01fc07fc3df0d9101fe03f83df0e6501fe17a86490cce308c32185f51a5a190403f803107be1efa03fc069005a0ebc08580ff021212341ca81ad036a31f4649863900fe05b411c823b028631ac64886b90eb6179c19d839f077633220b6c3df0efd050e085810918fa104411d8c911b96050c0eb8c8c81d70264229842b0406042c07f810f02121d0435d82a101ea110c36b876303de065c16682f10c82190c2fa86a91a5a03ac30180850116021c034877b04b608cc3c382bf0fc218744748639092a12440da84d9088d046e16782cb0dc9030e6308cdd041e324a04cc45302da1b7421586f70406009c085800b021a004c00c80fd0de2030c2a082b70b8a026408d841d03de078c370409984fe0b9c04c826e856f1bc41c982c5013209bc17382b681871bdc1dd84750df20f8437d82bd0dee042c13786e305ce366c0a3850b018505b6085810908c6119c1ec816d08ea0b142cf846b899606320b6c453086a10ac77286430d5205b41d5c3ed0f7d05b608483e30eea1cec1d5816c88cf118c15ec2bd0131118e01380fc88a7009c22244498f260f8c3734099821e042404c8232888b11143c94447828231f2222c3df0f19110e085810d05d2078221bc10b021a0bac0f1c4bb03c510d614f82a10e5110c630186c28857042c084847f031910a61ef876c884f161c1768d4a88431e741f5878c883b0e4c08486dd0dc61be427482770c861aa40b6c16d1b45104e3c483e10f0506263a383ef0db9009e0c483e3004d0c0625384d503a6074462140278312009c17082df056f0f8437d4189804e0b8416f816f8fb60fbc378407182122b6459081af14c5009e0128026809b042c084804d161a2af40b78adc809b042c084804d00e22b320b6c16d036a06cc647416d983606c46124027804e06241808203056605b437e82b70e5105b6101841302da042c08481b5084905b6085810902da06c4212416d8216042460e8bab02da304a20ccbcd02e232020c4c10d0026043c011829c804f009c0c48d4a8607325c65f81af184d062615981890606106415bc301056e0acc0858109083a109420fcbd902da328a20ec10b0212109400e800b013a042c089816b02ee0e3c5e044198212042c3948a1d021604340f681e10e91105654483188313042c0848189082703e41ffc6db07c61c5a0c4c30103110f36086810f056a2de45b4829c87571f3c3ba84e90fa90e0e18f838287530b2c166874a874f11fc561439d8d661764567439381ba16141628d4a871f1ca404686c0871b0f8c1f7837f87da277a1aec5230a3a014c550435b893616b413f828b1ac60f142454351815e36221a4c5350b4d0cce25d85ae865b053c6c341c9850a072201fc1e7007e07820e4c2b303320b7436f81c91b990c760b98bf6862f0c5c2358a6719050c5e5418c9502fa2f2a147ca4d14210a1e166824983de293a11ec1ef1b5500de01b85aa83f314d4297803283eb0a9474c41c9833207846a48435037d062e1688179853e2b120a3c4e90aa500de22c8d63090a00da0a2c48508b600ca097c093154209fc6c885a9096e014a021c3610085003600686a282470034434411b801a1d3a08cc00d15d5023e006808e816700340594117801a) (ReplayFast.packedGroup 6 0x2bc31441f9856a07e217fc2e901e50a361658922848f170c18642219022180c4a5421f827a07c46514203892e06ea03fc2bb023a080403f41f98b862afa057c1f9015e0eec18080af07be1ef20fcc203051a07e405783df043e1f043c782b104421e0459f891484070bfc18480af07be080c12381f90f5616cc53e801b0eae0a1c39a42ff851a0bfc0574309851a02bc1ef878f015e0f7c1858309043d0c2e0fc82cb0a0a05e43b743098f0208861018247017b02f40b342038442080c0574301844202bc10182470b6e0e2410fc21f015d0af62db8388843f0f7410f4247848e0d44057428d815e0f7c12380f90dd9091e1f180ae84430f8405741e98572028a0f1c3d7004e165a0a4c33b02cd030e061849f093614a428f8020815f02bc15e87dc815f0e9c0a487d70b6607a42d5828d04fe169c0a487d70b0e0c24185836107ae166c6b183d50a0213cc05781e31c2507a6297853502921f5c1eb85b30096165c013816d89660c020a4c16d0f9607e41ce8795044207a41b0827d0eee0ac41e681870062138c24681490d2a1e8425b84b300421ecc193869d0e7905261ff875f03f20e743ca822102da1f2c0f482b1079a0bd432185f514220214018848d030e138c13e8777075618cc29c878502ce142c0fc809f029204f43d98719064e091c39e43ff873a1e540f4816d0f9607e4110827d0eee0eac31982b70976142c29c816703ca1c243c243cd82da1f2c1ce8795059a0b2c3af8785075f14e415b43ab83f20ac42f986410d4e2e0417a82770b260b340d9848d07561d7a0f4c7b904420bb43e885b703d20f943e543ab9c921cf21d3c16d0f950e7607c822087270b04076438f873a2c3a15ec3eb0f7107e615e81f886fb16cc75084750936009c1bbc4b706910d76176835b809e03ca15ec2bd07c60af407a835187be1bb217fc3df0f1d0af607a82218de60fb43dc421f87be1eda107cd9503de2c6a101c3df0f8d00a625b802883f31b2c1ef86d283c70ddc67e416d87ca1ee20b5c02507a90516151812f86fa180a08dc2b31b7d04661dd85cc822f045c68183411a21045e1a6834719f9043625185b31d41042e15a8aac8213180c4f9867881ff0a7c0468a2501cd00de1eb80368017002c1ae40c380160d6a060c00b025d00de00580368167002c11040b180160d42057c00b028902b600581f8814f002c26e40a380160462047c00b011d027600580a68133002c05940898016045a03dc00b018101c600580b080c3002c057405d8016028a02cc00b0111014e005807a80a3002c030404f80160172026c00b00b1012e0058052807b002c02840338016012a013c00b007900860058032803b002c0104013809e113a005c09909a2004c04e800a802701c4026802700260072038c00b02d201340138273013215b413680ad003a110c03840ad809a009c005816904e602642ba809d8216042450c4071857a03f2026c16d00150076038801c804f02640058027056a02745bc84cb0099027604c82ff02350266005810b02122874005810b013205ac0bb8bd68133002c0858109083101c600581f300e10076005874d03da01c2009c2e31d91002e1c783930026078c1d580990186002c630801d0212324c20084110a12083c07f401d8726004c0868d3c8017002c1c983af0026043400e8d3d013902661d780fd0186002c00e83a70b8a02b41018099043e02721d3c39303c6004a056c3af01fa030c1c980130802002c20885c501320c7c15d8509040609bc0568e31070d080e101839281870e4c1d38393021a004c69e83af021203fc005801d013a042c0c683ab021215d42b880c2841f083c66e43af8726004c086810903110eae1c98013034e01c21c9c38f0e160ffc1d5871d088603d438186bf059a0e4a1d5c38f0e160ffc22180f50e061c5c35f82cd02f21c1c15f809907c21c7a1d4c08d18b90e4e1c986fd064e1c421c9c2a50212069c03881f505ee12343218b7911460b0435f438f821a042470c8026837701bc0dd85ec82db042c084842502da107a1aec3d9009628fa091c1290245081e290820704a90d6e1eb84f90b7a2a8424f849b0b3615ec14084771b8e00ca199c4f911bd031e1628b888013002400280c6825f16c41ae812e865b318c0668bec861f0b8c1488207007d08ee04c823a82e70d140b943018b660d6a163c2b5151d0ade1758332855b0b6c28d424d84ba108a071c28b01c5092e0008ab882830004501410382060502078c2d301e1029e2c280a68477037c5104239853e2b4a111c00b14f102c612e80b08433000410c40e38532038a060c5b7018108860fc85aa806f0ae4170803682df081c27040378b6a00dc24c414385c216e40f4407182de050c038420d8602315c0e78cba82870ad40868109037d01c60b78109038608340b78221091a043408484a3031201c4111876506321ac40df82f90576050a111c4a3021204340c4807105460b340f882230e3a0bd43218d3d0bea180c07f4223859a01c42468030844312340b7810d021206fc16182c105761e6c36384150ed108360b7810b049604240868189088603f20f1c10d02120b0c0df41ad91463a1a0c4c2c1037d05be013872b00261bf40f88723088610dc0c4416d82160424212816b02ee2f4208dc3cd004d043e26181e481ff10a43ba40eb84b60cb203fc22d0446)) (q (ReplayFast.packedGroup 6 0x11b2212c3e300520ebc0a1404d809a12e40ae81e4876312e40f2438180b20c421b3c4c901450bee17181e51d82056c019421b8762086c0c442e1806603b2113c09d01f906f62d98eb8813b00a41a8847080d70abc24b85ed00de17cc2fc858f0c7218640de4029805203e403583e30139050e1ef83e1111901ae014806b044e050c1f183e101f20ee443d422787e219b4014806b028612fc2e1822705c20acc186826701f20a2407d82fb11360fcc3f742fb87e2138433642e181f6050c1c080f909b9089e1f680ef005201ac0a183ef05f501ae014806b07c61352035c435005212fc1f8866d0bea13b403582e101f203ec1f187e707c217b426588430b3a0c6411342e186ce0b84212436787e219b4354859d01f6089c1b3850f09e90b8607783ef099501ae27683f10cde175433686a90bea10d401484bf07c60f8422382b301f201ac170859d01f606dc2d5822704ca142c18c84371b2a17b43f644379076211c21b884e8633128434e406b87e219b4354889b10e222646ca885300d603ec3f7406b8d5217d418c8a110bd638d44518087091a123c249802d06ae01ac2728d81023a02bc0b08cae888f0f8c1f083f10cda1aa4223859d01f6089c28780f909f63654275450f856a12840db8af104e1111e1f8866d0d5203e422344ed886a00a425f80f9082e366c1f8866d0d520f8c22383eb0a1d10d601485bb09da10d226ac0f90a3110961f8866d0d5203e42124435805203ec21a44479132146c44d4435805212fc1f083e3086a03e415983f10cda17d42dd87ef113613541828446886b0fc433686a90b7610d407c84fb0a373554433451987760ee443c450f90c2222c6aa888889c30fac2fa84e0870303e41f5886107021fa2275c7e5108a13ac42744e189c2222c22387e889eb0fc433685f509e914360c985059b02045a244c48906a9140e22e809489f721941c087ec89eb0e042f688da89db0f845fc44bf805212fc07c847089c321242f687e888e30f8423844dd8fde0e0443344d9902a17b447644d78136007226ac8530bda1fba244c4890539132e1f1885e897f00dc014444385420a9447f4317860a0c5a113c5bb0885085615482148437089c10d411b85b6046a252c5b3148903ae17180ea830f0a8c0c343c38586128c2cf403d8b6605b415f8473007a0f0c2cc849f009602b43d04499905e05e44af4473857e00f42cd4353891a22aa014c3e100520d4c238c3df05f70f8c446402987c60d4c014809d87be21f2014c35300520f7c42b402988e60d4c01483a5059a027408c82a1041e12ac44b411990a212fc427409d859a02740f8811905f5027604e82a509560bea04ec897108212ac14f82a310ca1fb408e81c30312128424e828b015a16bc26085aa805311cc1a984710b660274014804d01f902760b685b3013a12dc17d82cd023212ac0f7829f054621143f2803d08e902760b685b30b4e02742d64485833606741aa444f9b36132447243498576228c2278446813b0d2413f809d01f911ce1a9846c88e30d4c08680fc88db0f7c1f18872889f047413944219072244c19389d086bb0fc433685f508e217b41f088f486a7108424a8421094a1084227835d07be23ec0f782bd06a50d76210844f01ea0b341ef882102f20d744ab4421889e11cc07a8421090a0f7c24c82cd08da0fc41f083b9135d129e15d84468843108425383df11c224fc1938804894f087416683df09560af448389e1064e20aa210c3df094e201405e842102f20d7448c44a7857a0b34253882d105612fe15284ab87763102253c2cd054605e434f86490cce0fc41dd835d12b911ce07a846308e61252252c3df126d12561ef83e1138d11ce231844f08e61254242c3df090912561ef849509330f844174495850e0f84484448587c22502239c4a305861614218c0df038a066c0ce8355086111b633b82a30ce9113e07a846d07be0af4227447187c2264a236c46d07be263c4cc881713360c9c13e88ef129e113c1aec2bb0822114c0e2812903360d72236c46308cd11ae1f0881a88cf0f7c227446385da16cc0b68293016614d424f81e288bf0afc281859881870efc0618aa0847b0a8411e44538822070a107c2a5041d113e1f0899c86a704644e241a386a6068a09cc1390072112a223c6a9088d11266608cad02e22fd20bdc17b1925111e7378c04888b05f40b88cb682ef05f40bb8c9e888712cc215416182c23a5c22b84d2841b083426a443788d22cd221ac96b070220e2218c36107ae0f52215c2e10165102e6a68459081510a62c383d4884f0f8c441436786ce202a212c85d10aa355442d4367901a355440042558522067412a8533004105be1b3853302dd0486090818c870713ec1c1421583fa023410a44238776269a210c2cb059a24821d2c3bf06c2149455d85b70b4e34dc1d2441f89462a8220ecd0b180e10661a38d18882b134450a4413817e02dc00e441185da127425080ad0166130434a440d83e209da200c2c101ba0a742ff8199097904ae095800c8437000410d43ff85a20b6448e43f999c62fd41a08ce8822f045c20643318662056423243cd86ce13821d5c4a3018d0e9e25d8766873b0b0c6b3438980b2134a146c2cd05190d462dd8eb886870f8c1ef88848617300c1a18c0a8207228c32140af815e040a001c0af00050c2605783f88603) (q (ReplayFast.packedGroup 6 0xa0c02884ef007d05160a28027037a058c4b480fd07ce28d44b0416380c209d40a28027037a03f451a816303e6007c2128d050751058e46c83e711a5051601381bd00c2013407a813904ea0d9c0a2801f15f505161f788d8804f009c4a88145103223c403088c1022624ac0f68197054e058c4c84145804e03d443a83ed132d009e0308027094a0dfc0d588e312220b640a241ab86fe009c03083bb094a0d440d582f086a325a440782d1149e2562178c2f1047a0fea0d5c6430c56185c2fa83bb0356044c550848d06a229ec04681971011051647388e3114e1fec0f88144877707cc0f788b286ff0ccc013409d9236007c4594027813a10dc1bf85b302da013c013409d80c209d409c809d01ea0f7c1dd84499af221321ddc3ef06cf20fc00f886280c301840a781e503d20c6c25a828306cd039e40c83bb01cd10d61f3890a80c310d421b8060888728d41f3899e886f03f41f383eb146a274a21ac0f500c2230c1f7806186fe129403085b3013a03f41498b2302cd0dfe4a48911134a07bc166837f112a03d441b8a4f139d01862d9816d013a03f4149806108fa3a340b3437f81de03f404e837e884f25244c3813d11b106ae46785ed0fe903fe16882a10aba03fc32081ab0c71035e15089150c82190c32286330c5617c406b412f85960a8409740d7842a35142a680d6884b20dc1f3883088470ed41db89b687c302341f04421904604bc4ac440d822620fa1e9c3d312c10fee168894887e30fbc55743e18bea03a20d4c2a1011a06a21efc38d11290f764c38969014225221edc26f0272064a1e9c94312fe028448542579c22095a09cc2c507b63a9409c401b8b66006c062886287a325a41dcc3eb12b50dde42c8ac90c820ee2102c2890522081401f432992d229f44314313906e29f43f5410787d625ea025c3ed1051009e0b685b303c6009c24f8107009508461f6895a807b16cc1bb803c818b05b42d98329018a14dc18941a980de30cc2fb862d05f207f410881a9149d0eee478806f10310ee677282f5059a2162083c0611c15041608281070c710ec61ae823482c701bc0b185ec81430b340fe80a104790ebe69d82168737064437f826e863b2ddc0fb831c86bb116c6f781e4868713a40c340178526005c2a141a5834a180a194c5b302da11cc027c3fb009d0c4e29880610096117a027c4b7016100a6014804f07ba0f7c4e042218b7612ec11042f1853e0bc2126cddd0672140c12641a5811a293200dcd9d096e12cc25181e2802f3674259883d05260bb406f858709b6137c00d829d002e0692143c2b5036d088674a86a5062506e60cb81ed0371027616283db02da16cc6b1849f016212dc051404f87ba013c01480f50685013e027802907ba0f7c413404f813a08841ae8029009e0a1c194866d0bea19dc2ec839b0c0617b403a85b314fa19ac46d428786860a1c1ef8a7d12750a1e14383df12050d76110802907ba0d72146c4bb056e0a340b3435d87be0ec2146c1e51d7a35ca110c04f044203962d980e4844300a4027809d07ba0882122c2cd159d08861d785b710960d0c03d891709421a8411083df07e20ee44d54221851a19b433b85f50d5217641ae8acf081a08844b1869311a9088647483d109c6088412288ba875f0d0c1d783df13aa275c49d82a5059a12aa00bc01702cd0ec648189d7064e209a1d3c4150891027601483a701390ebe25d856e813b0f7404e43a780520f7407c834286e70e042c382bb0c76066c173820101be17fc1b9823309ee141c0068061096e1a521b9c09b06e50e062c382bb0c76066c09483738132059a11dc2c302da16cc1eb823a811f096c08e8d3d0bb6066c04781551d35013e01483e1009d088e12d81e907a6088c04c404f87ba013a1aec9230b92201a1a8c29f03e6044c53d827b0421089e131814f0951050e36f8052813b0f7c4ca404f87be2762014c04f013a00a208cc28307b20bec076404f809e03d40a1811900520f840de8426828704640a18425009e00a41f0842706a20adc29785350702110c255822686a30b2c167886a844f0f8c4404143809e03d421a404f8052013c04ec3a702321252027c029023202741f08227009e28d44c989d1104a10844bc41279d66126c0a1409d81f2027208cc35d023200a4027c2b70a6a14bc25d83af06a20af417481e50abe059c7608d7305220a0c071804f08fa049c0c9826f01360dca1aec35d018600a408c8a3501f203d417480f301760ec41f083df086e24221d8c2e90332295469e846707c20ec416583df09310ec61ef897c86bb046401480f5146a0ec41ce835d08460a841f083bb1072262403784478596308a211c3e10ffe244c47684218546111a1aec02902320ec41ce80f501f211ac1ae83e108450ec608c802905d203cc05d8a3508420ec221bc82f064e278a210c0f90b8a03d421b821d07c210841ddc3bb09560fc4165866d0bea1362210c42113e1111e16584aa886f03e417481991ad6295425c8d3d04de33046268c29098e130c19b8bf519de33cc2a28ce88763046407c846683d312e452e415385c636fa0a1c5c103d20ec42e0823103d205740a98270823300a41f1811902860e9c28c83f0823310d421283e3044e00a408c83a70285046633b85d902860adc75c852f0a6a16cc1c08437059624541508118886f0f7c4364435813a) (ReplayFast.packedGroup 6 0xa4487433980522132199c02912090cbe01488fc865300a4478431d80522432189c02911a50c3e01488b6860700a445342fb805220fa178c02911810b7e01488d685a700a43fd42c980522062162c029106d0b0e014881e857f00a441142a78052203a13bc0291065095601488d8849b00a43fa42498052233a123c029118d090e01489dc847700a44144239805225ea118c029132d088e01488d0843700a449c4211805220220fbc029128507b6014893c83c700a449541db805225120ecc029110d0756014895a838300a44ed41bd8052224a0ddc029137106e601489a4835700a444a41a98052273a0d1c02913dd05fe01489ec82f700a44a44177805224420b9c029137505b601489ac82c700a44d441538052254a0a6c0291269052601488f8828b02041c3414389422bc209fc029134504e602980e303cd04be2c4858b0041049e13f8e3e82270c0c0d881b3182904362d281a3015900de0148036808f0b0402381be820f196401040ff8052260a078c02913bd01062db852705ce200c12683391b2212cc23f81d9008103be0a4829281d3148c51840e78a0a070a072c3cb078a0e0c1c240d787fe24b4169896e8197133431140c787c60fc2027c403009d0316014891a81870a2c12a40c1969206cc32b40b985c6066406e821a816708040a980010459028e5bb831d03ee05cc0a640a1814205dc50640a199ae05ec5f3409d940a111458b8cd681270a441418a7480c30ba406f81990c420aec0a1856e80a306840f3404d80ae05246b48694807f0b7c123403d827e076c220817e806f21342068862802f108c06589e4802b005c5c28014803f0a2c0ce80b2802b005c2078017073a005200dc09f027608e200ac01b002a24ac4a8896d00a2206400b84a303fa0b4c161808d05522a5c07481110be62a440e04015802a005c25182c30b0a024c4b483ef07ce218c2188960802b005c20f801707ae0f0c27180150b66006c374801f006e0a7c56786410c8618ac01e821510662b2441b403d820e261a00fc4a30896031c0e18085007d006e00b803d003621d411d804c803700f4030801b07720b441f581791051006e01e8017013a0b3400f801b12d1027600b89490476216200fc03d00c2007c049c0e5002d018600b84a301ea112c08683ab10c6070c0428b31007d00f6077803d01fa014600b810d009900f6077805101fa168416780170946112c1d581c3010a138c088803d07a101461678e27002e128c225810d0756070c0428969007f138c088803d853e0ebc17a4037901205e448d401f82f220da00bc017003e0cbc4588910802f005c2de801f057e024a00bc01f046200f400f8037009a16cc0628016807b007c01f866a802f0afc6ce803d096e005a01fc037007e0b4407a83eb10520fdc4e1403f81ea16cc06f801f057e161401f80a105922acc16685f5040218ec4a486430172067c13b81f304462362026ca29134900fe2d989cf07ee20da01bcc3b003d009e1ae8336803f007c07c8027109a00dc5324027804e007c15c85c101f203ec1eb859b09c600dc030804d007e085431882f907de17b443f404d906e02846ac8214807f0fbc3f54027803e009c07c886f07da25ea00fc027003e00fc47887fb11d60b2c0bc88e6807f007c013803f12a203f41dc80ef101e253416582a112d20ca4089891b091a07bc0dd8420807f007c01f8819004e25b402680c30182267c4d2851701560b54084404d807e007c40c802712da03c415389a1009a29f417489a505aa1444079809f0cf20f8431a404d903202344b681fd054e24ac0cb82d30c7217cc0738990807f03c400f8027009a16f406180c101262a8427c828104fe0a0c24f809d03fa109402881e1007e04ec6e3850b168a18d42fa860280a32acc028409d92fe0f9c4c3404d854e013416581fd013a035c046812f01463a1a06bc2e914fa07f416580ef10660c4c09385110c8218cc12180f2813b07f4153809d025e07bc4a280ff1292035c2318a94813b0b2c4198809047a19043198a531062118c0ea8836809b204c0268a7d15660272026c6e90099049e5658836822716cc0b682931b3a11640f140f1803e03f2051c2a70c563abc31340a1906e17b44e7409d90260fdc4bb4051809a06a40508938809b24941248976803f0ccc00f804d01ea21341f781bd1221013600f802701ea23c442683ef07d224441be83d2803f03d4028801e809711840f2401f8096009c1378139009a007c49588c103da311200fc01f013a028445e406192d20fbc431404b809601460de80f507be0fbc461404b804e03d40258951129a246c43182a1032e08f40f7864101e201dc4ad404b804e012c23a8ea10a0213cc24d802108f20f6a025c0270b66014402583ef112101461ee89a480970a9c01383ef10de0ddc43a4027804e012c2e082b905b60c1c2df83d7024d012e01380f9089203e4025804d8422218a025c5c1057203ec153804d02260f5c759859b091a138c025808d042e18bc318861905f217b40dc8938809703e402587ea809b170415c8aa901f220fc1f688d0804f01440268027037a269422180fc809b0144478895100c223040898027009a04e413a8c45058a112c17d8c15096a12e40d980a309820c0a028c027037a0144488843507de28d44264051804e05142de82e31542024c24d849f061e)))) (q (q (ReplayFast.packedGroup 6 0x54c246807502c601bc0a484a7063222ac03d827280eb01d40bec0f502db0f741f6816c82e30fac0b6415d88ee14ac25c815d08c901e6168807880a30d54243805080c3005400085c501fa28d41e0801719d6335413a8061002a014c05681f3180e017c0a4414183d204e207bc0f70281053e07c845e81ef03dc07a814e81ef03dc07d814f88be00640f1414184fa084209ace8f024d044e28882d503fa1ad43198ac90c72168c120845f032a3ada087c1f9006d04361f6823a815b02b409f41038562040c1794101854a0abc19440c7818e0dfc15182a6818f0a7c15482c881070664087812703c100de00a803680cb019414e406b949e111201bc037037a0fcc0d1803907c20f94121404b95c2085201bc01508e10006000822101f2020c089804b03f203ec07c8221021a040400080b3018e0ce401b8a9704f609e403583d2818f14b4063411381f2088400081130105046e1e983ef0351044e08080f90442044c6aa817f07de0eea089c0f901f6088435882f9022604560d583eb03b1044e1f7860305890436086825f05ba0c1c141831a821b097c0a78ebd098a0642080c01501f206f411081008137092c08a81710281012e0258015013603e418281bd03f604061f781a281d70c7c051409b81d6000407c80830096098404d80eb01f21634086827d07de05fa075c04b060a07ea04dc09b01f607ec16280fb01f20fbc1ed409b860a012e07c80fb009616ec04d80b387b60fbc162409b8096170c2dd809b002a02cc0d1827d02fd02ce07c80150096170c2dd809b07de043204dc0f90002020a025c04b05c60c1c1418d2481070f2c1f783668097000417180fb09920b1c07c830705720a04025809b04a6053c05980eb01062a4c01140eb9af60ce2071c11314d1020e2048ea919b238dc041841b0376052424b816281670bec1f7822104a9026e1718e90810732fc676817d17e1014e16f8303049a0c9c124404b83be37d2011c37707520a9c193839c80030724159825901f6105c00a8001010a008c15680eb0096008c156815d013611ba011c023049e020c011814f0002021400a841701f6096415981c90097077c02584e30452131418b82508097053c0ad8201045a0dec0594023800203e420b825904020acc0e482e31402008c02580530cfe172c11685a50b86131429e819107fa04d2029c2e31402080429983a3073e014c262824708762d72025c0f90002026c011c4590a7629ac6e840018002008c22c804a80470acc100800104b208bc26d8a4305c6038c748840c80030acc12c8001055a11bc0ad815d0046046c0ef809b8402096453582b305c6040453580f905c63b046e8809b0825094616f87f70499020e12c8a6b05660b8c760825102ba103404184d6881b08041718101800208bc521802309ee040212bc2e304ad0fce1f5824280370ba4079801b03c90c2e1f9830b180d0fce1f98d0b069e34421f9c34508310b661f981e305b206e21f9c2d1059a05ea1c2c47708f604ba0b5c0df02d50a8624b82be80f30a8403c82f4831f05dc0c782d286770d9c1f581d485db07b416bc3ed08bd0af623381e305ae0f0a14ac5f50d520fcc6968e3516c21cb2149c463042205e4062405782ce0cec02b8e370d290a3e0bb83e707fd08ae0bb818f8752062c194414597ce333c1a38cd6825b08ec19183f68247129c32140d3978e31d40698c5880030a54000822a821b06f413e83ba815f0f4403b8430815b0ee41948327059100e601c806d8d2a1324149403985da03cc05a80bb01ea0e7c0c78d9d00da114c20880af00720c640968439028900e6036841108a6063c6ce82ed01e60e7c29780bb057a161c00a80df015a04340ce835b0246122c01c8509070902be6c1843b021901b607c82bd05da03cc0c7809f01ea103415f850b002a0da4197844508420ee40b18437006a18dc16583bd09ca139c09d8c2300620a3c0f2806900da124404380af0435103615e82ed01e6027c1cf818f0a16005407c80f5085a0054206442d86d201bc194835d063a052431b83bd02762d640f28460881b110c21282c9085a0a9446e863680df0c9c037813f088e1032216c44305a6084410782c8831f03e415e84bb09661a84056818f04de09cc23e81250319063e25980ad09761a842d282ed01e60e7c19d80f901ea0054239842d087610cc50a818f08a60bc412682df0606118c0898c2303ea06d464c447389761a8426382478146064450a824682470aec14e812308e511d60f1813d081d11ce14089f688e30fb4121446d87da08c2014c0290fe5005e0148016884f00a4213401580520052052c029014911ae0148ab288cf00a4390446380521ba2230c02911c5117e0148858889700a44a34449805227aa222c0291399110e0148834888300a44e144378052272a21ac0290f5d10c60148924884b00a4409442380522532210c02912ed107e0148972881f00a44b6440d80522612201c029130d0ffe014890a87f700a44e943f7805220c21f8c02913910f8e014899e87c300a44f343df805227a21eec02910ed0f6e01487ea87a700a443f43d1805221ba1e5c02910c50f0e0148874877700a444843b9805226421d7c02913150eae01489a0875300a4473439d805225621c1c02912c10dfe014895086fb00a44b243778052259a1b3c02912d10d7601488ea86a3) (q (ReplayFast.packedGroup 6 0x5422140b58136028c16480070422083c15f40ad81d202d2051c0f9013704341ed404d809a059a024c06d0a1603940a340458136012402240198772006421b408f80b2041a045c2b5155102161ec82e080ef16ec22640738b5202b428e838880c700dc2e1806080af0d54051402f97fa02fc601402781ee076a00dc01b173203a400d84cd004e3994017806f01a231c2013c4551bde39945f18ded0ace00bc0318a3500ae03cc17f853f08160bf401380af03b5018e5db8a0b1412115419b800f1bde018c1d083d703820eec21b844900ee125c0ed80830639018e5e78bb71b262f940f281d703b5006e266801b01ae03a40318be3038601cc2ba8be680e7035c5d581b50639006e07484cd0386006c66785750639018e0398c89179202ec0318c8a80e7018c6458bc901b2321c042806319162f240758072810b0cd46354073819a32141bc8c5a80c71344649403d8032001c10d81ef047a07d45aa864309c617d46968085070e00f41f883b71b02030201ec44107d606a401ac0bd0071006619780d50032108401a82cb054a152417782f50c860d941a482be806b0e74274803480330354197811700320afc01e8343073900f619780d500320afc047832f01aa006415f8109043602e415d820b022e08dc15284351b562d540fa86410c86191c27384e5091a186c2fa86150206308c50881110116021c0e281950c7200f40ff85cf0bd20c04039848300c60772084c84b000e046a05cc1f1011f01d41244019822e042400c80b9011e086c0f88248803303d41e980190739045e16782cd07a6001c10d4109854a0bdc321862b07b20d941c9839d010a171c2748aef042d035600a84448167008c1cb403f814a00fa057c5c5041900fe01f80af03a6073c63740af986a074461c403f98da31cc0eb8c3680770ad4257401184ce170c18682b5051600ec0fc8127051200fc1c88011037e08a42668582811302bc11c403b875a170c15a830d021e03ec1448267050e00fc0fc84ff077e02cc11780a5010a00ec50885f70be2042406a83ef02820bea01dc3db07d20fda008c22f007613c400880890b02016205ac0b50aa9044e1e98339041e117a084c3df07d206aa07fc28b04fe04d2037c34b00dd03ae1a6806e81d30ef403740e7876a01ba072c3b300dd03661a3806e81af0d1403740d3868201ba067c33f00dd02fe19e806e81770d3c03740b588d201ba059c2650291009e1eb8026815b16dc07440a7987e035a006c12f0019028e09780a680cf03940334093879605e41ed407d817e056c12b407188da0f0a030c0b3056201841dd83d103560f2c6aa81130d4d01861f7817f04fa0d9a02fc199056a0b7414e405189120f52025c70104dd010e16081c48077034c19680cf01a22f0a013c4f306c5008e191806e80370c8400d8c17036230b200dc1af0366326a003c00700dd00260d2804b16160422003c00905d203cc05d8027000e006c1df80428037002417480f30176009c51a80f5002a006c52c81650332079402984c9098e028200dc00905d203cc05d8027000e03d451a8037016a00e407c801508fe014408080ad08d60bd432186a90b22138c02f84c902e23b040f38d81003a0a44141803b0466008c0bc801b0849017e23f83bf061501466b584c90986039a003c00905d203cc05d806f004e00540048a35007203e42e282e901e602ec07a8007098e13346b581e503ce115c0b28d8d05220a0c0c180e307f22d740c74007802a002451a803901f2171407a803705d203cc04f81cb028a028408b8d8106160eb41cc837102d601440038d7703860404056846b05ea190c32286a90be2164406c805f068e30bc0a58c9c80bf30c403e8c9e801301bc1d8805f051a20f41c58167056e13441e080090d6e03aa02fc3b100de03d407c801505d2017c0f48061006e03fc23f80710992133c6b58ec103ce1c9c056812d02a609a40c98093024a360400e80a30ac20822096c46b051e008c0bc82a1071d01c603781450a1a045c1348d81018e058c23582f50c8617d43548593091a070c1478d95072a0afa030c05f076201bc07c8015044e3af42e283c1002e131c20e405f876201bc07a80f9002a0ba406f8061029a057409c807100be02842648d6b03ce02b4148828302e23604096816d04ba2d720b6c0ad02da008a096c12d05a607cc5ee416d845607cc382407185e20954029824d031601c41874139898e11ec2ad81e702720a44277414d876201bc00a8037029a017c0b684c709a235ac6088bbf17ce300c056835f03e60cca0b6c14d076201bc00a80a10992133c6b581e7015a0404148828308d60bd432181711b0205b4071828e82db0054056857704da0a540b64171883615dc05140a180de045c6c080a0829b0a5c12a406181ea01840a6415389fa13c409c414180be01ba092c47f03d2151c0a0857f114a04941bc843c829b03e400a814d04e6054a07fc5c501fe10141e080171a3905b610e8443057e0b14169824d05a2125c0f98e9882c70f8c1f381b882a7171407f8a6e829b12ec15b81671ae60792091c0a300dd01fe0918d8480df01bc03f83ae829304745c6407f81f205b203ac25b00fd01be0b6806f02e205cc146814d059a00540dd80f5058605e40a983730292083c0b1406f82e205cc00a81bb05de107c165817d058617240bc80310c86) (ReplayFast.packedGroup 6 0x2426181c3022222ac01a80fd0046001c00582d9067604dc0bc840e8017001c011800f02860024263807b0015003e00484c30386360409388ab0286132415a808b01f203ec08581c5033a00742158e3d0782024a005c6a107350026007847f002e002c0e38013074a200c195884b0b6e01cc15e84d305120a2c250849d00ba13bc02c80a508ca0064004823900570fb41e8401983aa0fb41e540098276005404381fd047e18d431580190312002401a4019822206042be82128027003c23f81c7002e002c00c8123062a36040098263006e00ac01a80c7038612342c982250d5e02343328359073900ae1fa8143063d006600b800f08fe006401582630aee00dc23584d3054a1234766402b801e11fc005801300fe00ac5f580cf17dd00661df8162802736040ba8192801f004c00b802d006a005400785c5034e006407e8023000e00dc05382b1005e0bd40188643091a228c26988ab023e174c01f402f875609f41bf83530535004e00b802d006a005400785c5034e0064005831500d6004c1e080fd0082001c01b80a700d206e411884ad03c5004e0178d010246004c603402d8286005c00a800f0b8a002c1b283f507b20c7c1c98091007e00b4137818102aa011a016cce9005a338a01fc0150106012a007c017001600fc06e82c106ca0fd41ec8143063e0e4c00784cf09a20714091848506da10a2007c55104de003c0c884cd024e16b2007ce9302860f6406e804f001e05642d685a7024e127402b404f9b9e169a01fc03f009e005c0018015000e3674350802709a21bfa027c0170006072c01f8d9d0d4213441cd403f81fa005e07d83cf002d00ee0c284d2802f002c00b826b04ca097c07c801d80c200da00bc287003a005c07c847f01f607e401a819302220e341e881370795007600e80cb0075007626788aa802f005c26884cf050e0ad407d80f908a2050c0e2819100c6360408f819b02ae0554091801d078202dc0614017850e022c07c8017006d002e00a8def001600fc74d819108fe0794025c20d004d00fe0058def007e012c34982631bde020c6f7804f01ea0834176405383720fbc1e1404f841a0a4c0f1404b9bde012c37f811d02e9012e01f800b1bde00540258ad7004e014c02780ae80a737bc11a844f015d012e137803f8016097c07c826504d600dc2ce801781f60182005cdef09a21bfc0c8806f099e0794093800b1972005c13180f3007e0bb200bc01700a5002e0c8801500161714472804a8017049c0c8818d023e048437f85770ac615b403382c1038a0a440cd8485079a023c198800a80cf03f41ad80f303360204033406f9bde005413584b1004e0c1410640539bde00542e2843f004e37bc2678b590192049c2d74013834e05a406980eb00de004c00a84cd09a211fc0298def03ca0834455802680a713440d3816901a603ac037801300d6333c3058cb1030a33a2015c1a702d2034c075806f00260bbc00a8099099e17140158def1a1e3434665856b1856014c1ab81d3043500ae0c8857719a232cc0158d168133348466b8d110c1637bc65b40138992131c68c8cd71a220cd40648def18f2348c65b8c530026073c70e402381f2008c07a8002804f112c01380c4804728d407c801501ea02640dc83df07ca008a04cc0f5002a0f9c1f183eb0045024e263812280a336045ae404d809a014200dca1917b215e400d8bde810f0a7c155813e80ff2fa466f80d919c101d65ed8bdd019e2f82035cd1501a63042017c02f01ae01bc67e406980620d5c61140659afa38f465c81ea80a72eec0698c4e809b01941ea4041946a03f201ec3c9078e0f141b58375080d00b60698bf48047008c01a824306660c9c2204023800600d4011824301e200b416882e501be001c0f68075044607c403f8103043204a40cd809901e5008e001802303b100b60c581d480470fbc07840038006003600380fc800700d4001800d002a04fc2258377059a05e2006c00d006a000c038802902f2024c1f681d4801b2a7401a8003001a0dfc13e83aa801b2a7401a800d0c0609f42fa81db0c860912006ca9d0006031c17380c506fa0b3417a8641017a19a41c180f3076e027c03681d50a1602ca001c015006a01040068369013603f451a800308c20c741ff82cd076e0bd432285d500da0134199850b078202b4011805304b63392001c03500d6010400183270435000e01a8a35041608dc1668203032e07bc11e86410c8619a408286390bea28442f5802d010e01a421b803d07e22d5401883ad09ce139424885ef0b9e0c240018513064a02a41cb406b802a0d4422581ef059a01aa04dc0fd001a0ca402083ab002a04fc51a83e3076e026c2678231009a0ee401183c1092e342204dc041002a04fc1948a3501de08c41dc8d9d07560f8c1db84970986008c1e08d08801b0034713837307850036100801505ce00d404d844b06e6117c01483e9030e07dc27188e502de0a1418c84b70019026e00a809b06e611c40de409b859a00d407e82a3070206b201ac0350135012626484c7013a35840504035847600d41f582c4806b001c05a82d3006a2a742db807b0d4211ec090809d049900d601a827701460b2400a8443016a0b4c1fb80ab084a0dcc02482a68157028c164801508860a9448a86410cd202ac28a823b0173008c07383968083097402040b5816a))) (q (ReplayFast.packedGroup 5 0x4e011802c800b002400b8011038600146c08def028201d4091800b000600640f88e3300da0bb2005c0110386360400180171bde002400e8005002609540bd81b9028207c403a40059a361b1422b842f000a002c24040138006004400e81c31b02005c004801500361714007c00f0025006e6f78123077e006a00ec007062203f200dcdef0036134c0b0845d097a008c0ce804301f9006e091857700320f9c189401982822fac5f780cf00fd002e54f825d0015004600480171bde000c26184cd099e128424e80110142004e009822280233a4c6ce80b1123e057c0028c3b01fd000e0088017001203e407d80030032356c2618dcc803300d408782b103f20ad474b8eb5026601dc0df8019032a0e341e885fb0795000e07d80f9000600dc138828700c1000e07d80f900020084001801d0445004615a80171bde002400882850036080420b825905b601442688123004a0f0401e83610099006e18c80111bde009400f815f000a0c7c00d8d1b0245006e00d83c0803f0a146ad820500bd006e6f78eb51d563b1200cc17b01f20fbc22f4017803e03ec00f80f501060bb400f801706ca03d400c40178012007c07a80170282082c013802b04ea00bc00d8bb701c207442638bbc80370b0402281d7039e2f9400d84c3098e36040e2812700ea0a4471e845b089e1002017cbcf03e201c2016c3ed078500ae50a8bd917a2131c0e88bf2804f082c017401f802e05040418009003e009c016820b005600be136893317b207c4207402b8106005c00f8027005600d401680170106007c0138037056205045e780f9176a07342fd8088805b020c00b801f004e0504016802b005e2f42015c13d047203e4015402f802e0504016830517ad00b60048083002e007c013802d084609b410f837e805b020c00b8141003e002401380fd063200b40f88bcf17b204f4139823900f60fac213402d828211d45da8bcf03a601245ea40278046000c01080fd082e096420a402180460062001c023006a050400181f9011a180c2fb85f101b603a40e083ed0775000e011803500060b640bc8052803f00d40418015003e009c062802103f2000c0f182d902f1008604181ed05ae020c06280f903c6118c0bc401f810607b400f83ed029d007e00b8009003e020c0f682ed063201ec1f5817a803f0e9c139802301f9005e0048223002600241118017003b0fb417d40178446008c01c83e50625004e1f58254801f02846f7809c8017080414284cd08ae0e140938095040e04aa004c0090986070c6c081270286132400582c1038a067400784b7003e008471e80931b220f02007c00b01ea0e3408a400b801e) (q (ReplayFast.packedGroup 4 0xfb41f5864107a606a433480230072059c036800707e10026121803700460fb40de40058002002c00284971b2a0c9c35980350bb20d9407a8071005208f41c780c4800b000c199800506ba008c1f68338800b000c000800b0652001411b8333020224541f68641022619a401c816700da0ffc003c09f0a1602e2002c33307d605da000c00b0006001c0028001006e046c08080091b2a003420780790805003635985d9122a014a005c00d0016005400180fb014603e4008400d81f6002c0068237006e000c05183271af500360058015000603ec051800f004600441f7800c802306f41938338801f00dc193835c801b0fb41f480f1089e0fea005c0f908820fb41e94009871a0ce2000c00900020032004c00905c6079c18d84c9098e00140074009833e06841aa829905060f6406e80ed023200cc04b81df0012019434d836f0125002603e84130742016a002c4bb05d6001426785ac800b3a5414184bb03ca0bac7608007000600140a88009010a03f2004ce95050612ec0f281b70b7600ea002c4bb079e0a0c17584bb1d82001c07e836507b20464136813101da038c019833906060d7402a814113f9000e008800b000612ec2b54003802e00440e180090016000c00c8023089e004c002831307d20bea009c013046100663508c3b0265) (ReplayFast.packedGroup 0 0x800b002a000c0048005065e0ee4220821b047a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21787 : (runProg 6 (evenMask 217) (s21787,get4 s21787 0) p21787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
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
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h47 h64 h72 h76 h80 h88 h103 h104 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s21787 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5102,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1281 93),(R Z5974 u68 68),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2510 113),(R Z6850 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩,⟨⟨(R u65 Z434 65),(R Z5282 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1485 93),(R Z6150 u71 71),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2678 u100 100),(R Z7500 u64 64),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5480 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1644 80),(R Z6456 u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u106 Z2989 106),(R Z7753 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩,Z4257⟩,⟨⟨Z1017,Z5695,Z1017,Z1017⟩,⟨(R u106 Z2183 106),Z6654,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3103,(R Z4483 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5157 u102 102) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1346,(R Z6010 u68 68),Z1346,Z1346⟩,⟨(R u49 Z2529 49),(R (R Z6973 u70 70) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3547⟩,⟨⟨(R u12 Z513 12),(R Z5317 u100 100),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1502 29),Z6254,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u120 Z2773 120),Z7559,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3861⟩,⟨⟨Z922,(R Z5524 u103 103),Z922,Z922⟩,⟨Z1765,(R (R Z6492 u64 64) u88 88),Z1765,Z1765⟩,⟨Z3029,(R Z7839 u64 64),Z3029,Z3029⟩,Z4313⟩,⟨⟨(R u93 Z1083 93),(R Z5744 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2229,Z6692,Z2229,Z2229⟩,Z3211,(R (R Z4556 u100 100) u102 102)⟩⟩,⟨⟨⟨Z88,Z5206,Z88,Z88⟩,⟨(R Z1382 u28 28),(R Z6048 u70 70),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u49 Z2576 49),(R Z7101 u71 71),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614⟩,⟨⟨(R Z559 u76 76),(R Z5368 u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1534 93),(R Z6360 u28 28),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u120 Z2868 120),(R (R (R Z7642 u28 28) u64 64) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4130⟩,⟨⟨Z953,(R Z5565 u103 103),Z953,Z953⟩,⟨Z1822,Z6536,Z1822,Z1822⟩,Z3048,Z4358⟩,⟨⟨(R Z1143 u88 88),(R (R Z5790 u102 102) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6751 u68 68),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,(R u120 Z3305 120),(R Z4643 u103 103)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5239 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1446,(R Z6092 u70 70),Z1446,Z1446⟩,⟨(R u113 Z2616 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3651⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5423 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),Z6410,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2942,(R Z7691 u28 28),Z2942,Z2942⟩,Z4198⟩,⟨⟨Z984,(R Z5638 u112 112),Z984,Z984⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6582,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3084,(R Z4404 u112 112)⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R Z5835 u103 103),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R u47 (R u45 Z2385 45) 47),(R (R Z6823 u68 68) u88 88),(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,Z3357,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5110 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1299 93),(R (R Z5982 u68 68) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u113 Z2514 113),(R Z6870 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩,⟨⟨Z465,(R Z5289 u103 103),Z465,Z465⟩,⟨(R u93 Z1489 93),Z6178,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2726 113),(R Z7505 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5487 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6468 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2994,Z7777,Z2994,Z2994⟩,Z4265⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5706,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u106 Z2187 106),Z6662,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u109 (R u93 Z3150 93) 109),Z4510⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5167 u103 103) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1353,(R Z6018 u68 68),Z1353,Z1353⟩,⟨(R u113 Z2549 113),(R (R (R Z6991 u28 28) u64 64) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3561⟩,⟨⟨(R u12 Z521 12),Z5324,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1506 29),Z6270,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2801,(R (R Z7577 u64 64) u88 88),Z2801,Z2801⟩,Z3874⟩,⟨⟨Z926,Z5531,Z926,Z926⟩,⟨Z1787,(R Z6500 u28 28),Z1787,Z1787⟩,⟨Z3033,(R Z7848 u64 64),Z3033,Z3033⟩,Z4318⟩,⟨⟨Z1096,(R (R (R Z5756 u100 100) u102 102) u112 112),Z1096,Z1096⟩,⟨(R Z2238 u111 111),(R Z6712 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3259,(R Z4586 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5214 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1394,(R (R Z6058 u28 28) u70 70),Z1394,Z1394⟩,⟨(R u49 Z2587 49),(R (R Z7113 u71 71) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3618⟩,⟨⟨(R Z563 u76 76),(R Z5379 u100 100),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1553,Z6374,Z1553,Z1553⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z7653 u88 88),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,(R Z4158 u103 103)⟩,⟨⟨Z959,(R Z5580 u112 112),Z959,Z959⟩,⟨Z1832,Z6550,Z1832,Z1832⟩,Z3052,Z4370⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R (R Z5802 u102 102) u112 112),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u109 Z2317 109),(R (R Z6794 u68 68) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3318,(R Z4648 u103 103)⟩⟩,⟨⟨⟨Z255,(R Z5248 u100 100),Z255,Z255⟩,⟨Z1454,(R Z6114 u71 71),Z1454,Z1454⟩,⟨Z2648,Z7285,Z2648,Z2648⟩,Z3716⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5448,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1593 93),Z6424,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2959,(R (R Z7704 u28 28) u64 64),Z2959,Z2959⟩,(R Z4213 u100 100)⟩,⟨⟨Z989,(R Z5646 u112 112),Z989,Z989⟩,⟨(R u109 Z2128 109),Z6590,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3088,Z4426⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z5856 u112 112),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u47 (R u45 Z2395 45) 47),(R (R Z6829 u28 28) u68 68),(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,Z3378,(R Z5065 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5132,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1328 u28 28),(R Z5990 u68 68),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u113 Z2519 113),(R (R Z6880 u64 64) u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3505⟩,⟨⟨(R u106 Z492 106),(R Z5304 u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1493 93),Z6198,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2743,(R Z7510 u88 88),Z2743,Z2743⟩,Z3821⟩,⟨⟨Z883,(R Z5502 u112 112),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6476 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3006,(R Z7786 u64 64),Z3006,Z3006⟩,(R Z4278 u102 102)⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R (R Z5720 u102 102) u112 112),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z2198,(R Z6670 u64 64),Z2198,Z2198⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5178 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1357,(R (R Z6026 u64 64) u68 68),Z1357,Z1357⟩,⟨(R u113 Z2553 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3569⟩,⟨⟨Z531,(R Z5331 u102 102),Z531,Z531⟩,⟨(R u29 Z1510 29),Z6280,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2810 u56 56),(R Z7604 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3878⟩,⟨⟨Z930,(R (R Z5543 u100 100) u103 103),Z930,Z930⟩,⟨Z1811,(R Z6514 u28 28),Z1811,Z1811⟩,Z3038,(R Z4336 u102 102)⟩,⟨⟨Z1108,(R (R Z5774 u100 100) u112 112),Z1108,Z1108⟩,⟨(R u12 Z2249 12),(R (R Z6725 u68 68) u70 70),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3291,(R (R Z4602 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5220,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1407,(R Z6068 u70 70),Z1407,Z1407⟩,⟨(R u49 Z2591 49),(R Z7154 u71 71),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3633⟩,⟨⟨(R u12 Z574 12),(R (R Z5392 u103 103) u112 112),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1557 29),Z6384,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z7667 u88 88),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩,(R Z4170 u112 112)⟩,⟨⟨Z968,(R Z5603 u112 112),Z968,Z968⟩,⟨(R Z1844 u40 40),Z6560,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z3066,(R Z4382 u100 100)⟩,⟨⟨Z1155,(R Z5815 u102 102),Z1155,Z1155⟩,⟨(R u109 Z2325 109),(R (R Z6807 u28 28) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325,(R Z4699 u112 112)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5257,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1463 u76 76),(R (R Z6124 u71 71) u88 88),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2652,(R Z7333 u88 88),Z2652,Z2652⟩,Z3761⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5459 u112 112),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6434,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2976,(R Z7725 u28 28),Z2976,Z2976⟩,(R Z4234 u112 112)⟩,⟨⟨Z995,(R Z5666 u100 100),Z995,Z995⟩,⟨(R u106 Z2173 106),(R Z6600 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3093,(R Z4440 u103 103)⟩,⟨⟨Z1206,Z5872,Z1206,Z1206⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R Z6834 u28 28) u68 68),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,Z3434,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5143 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1335,(R Z6002 u68 68),Z1335,Z1335⟩,⟨(R u49 Z2524 49),(R Z6952 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3531⟩,⟨⟨(R u106 Z504 106),Z5311,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1497 93),Z6220,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2757 u56 56),(R (R Z7521 u28 28) u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3850⟩,⟨⟨Z907,(R Z5513 u103 103),Z907,Z907⟩,⟨Z1735,(R Z6484 u88 88),Z1735,Z1735⟩,⟨Z3020,(R Z7822 u64 64),Z3020,Z3020⟩,(R Z4295 u112 112)⟩,⟨⟨(R u93 Z1070 93),(R Z5729 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2219,Z6678,Z2219,Z2219⟩,Z3206,Z4542⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5191,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1374,(R Z6034 u70 70),Z1374,Z1374⟩,⟨(R u113 Z2557 113),(R Z7064 u71 71),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩,⟨⟨Z555,(R Z5353 u100 100),Z555,Z555⟩,⟨(R u93 Z1530 93),Z6352,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u120 Z2820 120),Z7625,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3919⟩,⟨⟨Z934,(R (R Z5554 u102 102) u112 112),Z934,Z934⟩,⟨(R Z1815 u100 100),(R Z6524 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3044,Z4346⟩,⟨⟨Z1117,(R (R Z5781 u100 100) u112 112),Z1117,Z1117⟩,⟨(R u12 Z2260 12),(R (R Z6738 u68 68) u71 71),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3297,(R (R Z4631 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5230 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1440,(R Z6082 u70 70),Z1440,Z1440⟩,⟨(R u113 Z2612 113),(R Z7177 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3642⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5411 u112 112),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1568 29),(R Z6400 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2902 49),(R Z7680 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4182⟩,⟨⟨Z972,(R (R Z5620 u102 102) u112 112),Z972,Z972⟩,⟨(R (R (R Z1945 u37 37) u40 40) u46 46),Z6574,(R (R (R Z1945 u37 37) u40 40) u46 46),(R (R (R Z1945 u37 37) u40 40) u46 46)⟩,Z3079,(R Z4392 u103 103)⟩,⟨⟨Z1169,(R Z5827 u103 103),Z1169,Z1169⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R (R Z6818 u28 28) u68 68) u88 88),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3339,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5274 u100 100),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1473 29),(R Z6134 u71 71),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u120 Z2661 120),(R Z7387 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3765⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5468 u100 100) u112 112),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z6448 u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u106 Z2984 106),Z7734,(R u106 Z2984 106),(R u106 Z2984 106)⟩,Z4246⟩,⟨⟨Z1002,(R Z5679 u102 102),Z1002,Z1002⟩,⟨(R u106 Z2177 106),Z6638,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3098,(R Z4452 u112 112)⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R (R Z5960 u68 68) u71 71),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u49 Z2505 49),(R Z6841 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3455,(R Z5093 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5105 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1286 93),(R Z5976 u68 68),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2511 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩,⟨⟨Z455,(R Z5284 u102 102),Z455,Z455⟩,⟨(R u93 Z1486 93),(R Z6154 u71 71),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2682 49),(R (R Z7501 u28 28) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5482 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1648 80),(R Z6458 u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2990,(R Z7758 u64 64),Z2990,Z2990⟩,Z4258⟩,⟨⟨Z1019,(R Z5699 u112 112),Z1019,Z1019⟩,⟨(R u106 Z2184 106),Z6656,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3104,(R Z4494 u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z5160 u102 102) u112 112),Z35,Z35⟩,⟨Z1347,(R Z6012 u68 68),Z1347,Z1347⟩,⟨(R u49 Z2530 49),(R (R Z6975 u70 70) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3550⟩,⟨⟨(R u12 Z515 12),(R Z5318 u102 102),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1503 29),Z6256,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u120 Z2775 120),(R (R Z7567 u28 28) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3866⟩,⟨⟨Z923,Z5526,Z923,Z923⟩,⟨Z1770,(R Z6494 u28 28),Z1770,Z1770⟩,⟨Z3030,(R Z7842 u64 64),Z3030,Z3030⟩,Z4314⟩,⟨⟨(R u93 Z1088 93),(R Z5745 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2235,Z6696,Z2235,Z2235⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4560 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5208,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1383 u28 28),(R Z6050 u70 70),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2577 49),(R (R Z7106 u64 64) u71 71),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3615⟩,⟨⟨(R Z560 u76 76),(R (R Z5373 u100 100) u102 102),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1535 93),Z6362,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7643 u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,Z4134⟩,⟨⟨Z954,(R Z5572 u112 112),Z954,Z954⟩,⟨Z1826,Z6544,Z1826,Z1826⟩,Z3049,Z4359⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R (R (R Z5791 u102 102) u103 103) u112 112),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z2314 109),(R (R Z6753 u28 28) u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u120 Z3308 120),(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5242 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1448,(R (R Z6100 u64 64) u70 70),Z1448,Z1448⟩,⟨(R u113 Z2617 113),(R Z7241 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3656⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5426 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z6412,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2946,(R (R Z7696 u28 28) u64 64),Z2946,Z2946⟩,Z4202⟩,⟨⟨Z985,Z5641,Z985,Z985⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6584,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3085,Z4410⟩,⟨⟨(R Z1196 u88 88),(R Z5837 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u47 (R u45 Z2386 45) 47),(R (R Z6824 u68 68) u88 88),(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,Z3359,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5112,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1307,(R (R Z5984 u68 68) u88 88),Z1307,Z1307⟩,⟨(R u113 Z2515 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩,⟨⟨(R u12 Z470 12),(R Z5290 u103 103),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1490 93),(R Z6186 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2731,(R Z7506 u88 88),Z2731,Z2731⟩,Z3800⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5494 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6470 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2999,(R Z7781 u64 64),Z2999,Z2999⟩,Z4270⟩,⟨⟨(R Z1037 u88 88),(R (R Z5712 u100 100) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u106 Z2188 106),Z6664,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4520 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5169 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1354,(R Z6020 u68 68),Z1354,Z1354⟩,⟨(R u113 Z2550 113),(R Z7003 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3564⟩,⟨⟨(R u12 Z522 12),Z5326,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1507 29),Z6272,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2802,(R Z7582 u28 28),Z2802,Z2802⟩,Z3875⟩,⟨⟨Z927,(R Z5537 u112 112),Z927,Z927⟩,⟨Z1788,(R Z6508 u28 28),Z1788,Z1788⟩,Z3034,Z4326⟩,⟨⟨Z1098,(R (R Z5762 u100 100) u103 103),Z1098,Z1098⟩,⟨(R Z2241 u111 111),(R (R (R Z6719 u68 68) u70 70) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3260 u111 111),(R (R Z4591 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5216,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1395,(R (R Z6060 u28 28) u70 70),Z1395,Z1395⟩,⟨(R u49 Z2588 49),(R (R (R Z7117 u64 64) u71 71) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3619⟩,⟨⟨Z564,(R Z5380 u100 100),Z564,Z564⟩,⟨(R u29 Z1554 29),Z6378,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u120 Z2877 120),(R Z7654 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R Z4159 u103 103)⟩,⟨⟨Z960,Z5592,Z960,Z960⟩,⟨Z1833,Z6552,Z1833,Z1833⟩,Z3054,Z4374⟩,⟨⟨Z1148,(R (R Z5808 u102 102) u112 112),Z1148,Z1148⟩,⟨(R u109 Z2322 109),(R (R Z6795 u28 28) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3319,(R Z4675 u112 112)⟩⟩,⟨⟨⟨Z256,(R Z5249 u102 102),Z256,Z256⟩,⟨Z1457,(R Z6118 u71 71),Z1457,Z1457⟩,⟨(R Z2649 u56 56),(R Z7308 u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3756⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R Z5449 u112 112),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1594 93),Z6426,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2967 u42 42),(R (R Z7717 u28 28) u64 64),(R Z2967 u42 42),(R Z2967 u42 42)⟩,(R Z4220 u102 102)⟩,⟨⟨Z990,Z5651,Z990,Z990⟩,⟨(R u106 Z2165 106),Z6592,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3090,(R Z4436 u102 102)⟩,⟨⟨(R Z1200 u71 71),(R Z5866 u112 112),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u47 (R u45 Z2396 45) 47),(R (R Z6830 u28 28) u68 68),(R u47 (R u45 Z2396 45) 47),(R u47 (R u45 Z2396 45) 47)⟩,Z3382,(R Z5068 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5133 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1329 u28 28),(R Z5992 u68 68),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u113 Z2521 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩,⟨⟨(R u106 Z495 106),(R Z5305 u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1494 93),Z6210,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2751,(R (R Z7511 u64 64) u88 88),Z2751,Z2751⟩,Z3823⟩,⟨⟨Z894,Z5507,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6478 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3007,Z7789,Z3007,Z3007⟩,(R Z4280 u102 102)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5724 u102 102),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z2199,(R Z6672 u64 64),Z2199,Z2199⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z4534 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5184 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1358,(R (R Z6028 u64 64) u68 68),Z1358,Z1358⟩,⟨(R u113 Z2554 113),(R Z7029 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3572⟩,⟨⟨Z550,(R Z5335 u112 112),Z550,Z550⟩,⟨(R u93 Z1527 93),(R Z6290 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u120 Z2815 120),Z7612,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3879⟩,⟨⟨Z931,(R Z5545 u100 100),Z931,Z931⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6516 u28 28),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z3041,(R Z4338 u103 103)⟩,⟨⟨Z1111,(R Z5776 u100 100),Z1111,Z1111⟩,⟨Z2250,(R (R (R Z6730 u64 64) u68 68) u70 70),Z2250,Z2250⟩,(R u120 Z3292 120),(R (R Z4603 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5221,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1408,(R Z6074 u70 70),Z1408,Z1408⟩,⟨(R u113 Z2602 113),(R (R Z7162 u64 64) u71 71),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3635⟩,⟨⟨(R u12 Z580 12),(R Z5403 u112 112),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1564 29),Z6386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7669 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,(R Z4171 u112 112)⟩,⟨⟨Z969,(R (R Z5612 u100 100) u112 112),Z969,Z969⟩,⟨(R u109 Z1917 109),Z6564,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z3075 u28 28) u64 64),(R Z4384 u100 100)⟩,⟨⟨Z1158,(R (R Z5823 u103 103) u112 112),Z1158,Z1158⟩,⟨(R u109 Z2326 109),(R Z6808 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3328,(R Z4700 u112 112)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5260 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1464 u76 76),(R (R Z6128 u28 28) u71 71),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R Z2653 u56 56),(R Z7339 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3762⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z5462,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6436,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u106 Z2978 106),(R (R Z7726 u28 28) u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩,(R Z4235 u112 112)⟩,⟨⟨Z996,(R (R Z5667 u100 100) u112 112),Z996,Z996⟩,⟨(R u106 Z2174 106),Z6630,(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3094,Z4446⟩,⟨⟨Z1212,(R (R Z5954 u68 68) u70 70),Z1212,Z1212⟩,⟨(R u49 Z2490 49),(R (R Z6835 u28 28) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3451,Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5147,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1341,(R Z6004 u68 68),Z1341,Z1341⟩,⟨(R u49 Z2525 49),(R Z6956 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3536⟩,⟨⟨(R u106 Z505 106),Z5312,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1498 93),(R Z6232 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u120 Z2762 120),Z7534,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3854⟩,⟨⟨Z908,(R Z5516 u112 112),Z908,Z908⟩,⟨(R Z1736 u42 42),(R Z6486 u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z3023,Z7825,Z3023,Z3023⟩,(R Z4296 u112 112)⟩,⟨⟨(R u93 Z1076 93),(R Z5730 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2223,Z6680,Z2223,Z2223⟩,Z3207,Z4546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5193,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1375,(R Z6036 u70 70),Z1375,Z1375⟩,⟨(R u113 Z2558 113),(R (R Z7083 u71 71) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩,⟨⟨Z556,Z5357,Z556,Z556⟩,⟨(R u93 Z1531 93),(R Z6354 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u120 Z2822 120),(R Z7629 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3963⟩,⟨⟨Z936,(R Z5560 u103 103),Z936,Z936⟩,⟨(R Z1817 u103 103),(R Z6528 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3045,(R Z4350 u112 112)⟩,⟨⟨Z1119,(R (R Z5782 u100 100) u112 112),Z1119,Z1119⟩,⟨(R u12 Z2261 12),(R (R Z6742 u68 68) u71 71),(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u120 Z3299 120),(R (R Z4632 u103 103) u112 112)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z5232,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1441,(R Z6084 u70 70),Z1441,Z1441⟩,⟨(R u113 Z2613 113),(R Z7203 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3644⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5418,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1580 93),(R Z6402 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2921 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4190⟩,⟨⟨Z979,(R (R Z5627 u103 103) u112 112),Z979,Z979⟩,⟨(R (R (R Z1948 u37 37) u40 40) u46 46),Z6576,(R (R (R Z1948 u37 37) u40 40) u46 46),(R (R (R Z1948 u37 37) u40 40) u46 46)⟩,Z3080,Z4398⟩,⟨⟨Z1170,(R (R Z5829 u103 103) u112 112),Z1170,Z1170⟩,⟨(R u109 Z2365 109),(R (R Z6819 u68 68) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3351,(R Z4706 u112 112)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5276 u100 100),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1477 29),(R Z6142 u71 71),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u120 Z2665 120),Z7390,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3767⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5473 u102 102) u103 103),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z6450 u28 28) u88 88),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u106 Z2986 106),Z7735,(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z4250⟩,⟨⟨Z1005,(R (R Z5682 u103 103) u112 112),Z1005,Z1005⟩,⟨(R u106 Z2178 106),Z6640,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3099,Z4458⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R Z5962 u68 68),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u113 Z2506 113),(R Z6842 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3456,(R Z5097 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5107 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1287 93),(R Z5978 u68 68),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2512 113),(R Z6863 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩,⟨⟨Z459,(R Z5286 u103 103),Z459,Z459⟩,⟨(R u93 Z1487 93),(R Z6156 u71 71),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2708 113),(R Z7502 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5483 u103 103) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1651 80),(R Z6460 u88 88),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u106 Z2991 106),Z7761,(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z4259⟩,⟨⟨Z1024,(R Z5700 u112 112),Z1024,Z1024⟩,⟨(R u106 Z2185 106),Z6658,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4495 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5164 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1348,(R Z6014 u68 68),Z1348,Z1348⟩,⟨(R u49 Z2531 49),(R (R Z6979 u70 70) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3559⟩,⟨⟨(R u12 Z518 12),(R Z5319 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1504 29),Z6258,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2785 u102 102),(R Z7571 u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3868⟩,⟨⟨Z924,(R Z5527 u112 112),Z924,Z924⟩,⟨Z1785,(R Z6496 u28 28),Z1785,Z1785⟩,⟨Z3031,Z7844,Z3031,Z3031⟩,Z4315⟩,⟨⟨Z1091,(R Z5746 u112 112),Z1091,Z1091⟩,⟨(R Z2236 u111 111),(R Z6700 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3242,(R (R Z4572 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5209,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1384 u28 28),(R (R Z6054 u70 70) u88 88),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2578 49),(R (R Z7111 u71 71) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3616⟩,⟨⟨(R Z561 u76 76),(R Z5376 u100 100),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1536 93),Z6366,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u120 Z2871 120),(R Z7646 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4136⟩,⟨⟨Z957,(R Z5578 u112 112),Z957,Z957⟩,⟨Z1827,Z6546,Z1827,Z1827⟩,Z3050,Z4362⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R (R Z5793 u102 102) u103 103),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z2315 109),(R (R Z6763 u64 64) u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3313 u112 112),(R Z4646 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5245,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1450,(R Z6102 u71 71),Z1450,Z1450⟩,⟨Z2626,(R Z7256 u64 64),Z2626,Z2626⟩,Z3675⟩,⟨⟨Z671,(R Z5434 u102 102),Z671,Z671⟩,⟨(R u93 Z1591 93),Z6414,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2947,(R Z7698 u28 28),Z2947,Z2947⟩,Z4206⟩,⟨⟨Z986,(R Z5644 u112 112),Z986,Z986⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6586,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3086,Z4414⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R Z5854 u112 112),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u47 (R u45 Z2393 45) 47),(R (R Z6825 u68 68) u88 88),(R u47 (R u45 Z2393 45) 47),(R u47 (R u45 Z2393 45) 47)⟩,Z3373,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5113,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1316,(R (R Z5986 u28 28) u68 68),Z1316,Z1316⟩,⟨(R u113 Z2516 113),(R Z6876 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩,⟨⟨(R u12 Z471 12),(R Z5291 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1491 93),(R Z6192 u28 28),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2734,(R Z7508 u88 88),Z2734,Z2734⟩,Z3816⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5500 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6472 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z3000,Z7782,Z3000,Z3000⟩,(R Z4274 u100 100)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5716 u100 100),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2189,Z6666,Z2189,Z2189⟩,Z3158,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5170 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1355,(R Z6022 u68 68),Z1355,Z1355⟩,⟨(R u113 Z2551 113),(R Z7004 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3566⟩,⟨⟨Z524,Z5328,Z524,Z524⟩,⟨(R u29 Z1508 29),Z6274,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2807,(R (R Z7587 u28 28) u64 64),Z2807,Z2807⟩,Z3876⟩,⟨⟨Z928,Z5541,Z928,Z928⟩,⟨Z1789,(R Z6510 u28 28),Z1789,Z1789⟩,Z3035,(R Z4332 u100 100)⟩,⟨⟨Z1105,(R (R (R Z5763 u100 100) u103 103) u112 112),Z1105,Z1105⟩,⟨Z2242,(R (R Z6721 u68 68) u70 70),Z2242,Z2242⟩,(R Z3261 u111 111),(R (R Z4592 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5217 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1396,(R Z6062 u70 70),Z1396,Z1396⟩,⟨(R u49 Z2589 49),(R (R (R Z7127 u28 28) u64 64) u71 71),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3620⟩,⟨⟨(R u12 Z567 12),(R Z5381 u100 100),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1555 29),Z6380,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z7655 u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,(R Z4160 u103 103)⟩,⟨⟨Z962,(R Z5593 u112 112),Z962,Z962⟩,⟨Z1834,Z6554,Z1834,Z1834⟩,Z3055,Z4378⟩,⟨⟨Z1151,(R (R Z5809 u102 102) u112 112),Z1151,Z1151⟩,⟨(R u109 Z2323 109),(R (R Z6805 u64 64) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3320,(R Z4676 u112 112)⟩⟩,⟨⟨⟨Z264,(R Z5250 u103 103),Z264,Z264⟩,⟨(R Z1460 u76 76),(R Z6120 u71 71),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2650 u56 56),(R Z7320 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3759⟩,⟨⟨(R Z722 u70 70),Z5453,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u93 Z1595 93),Z6428,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2973,(R Z7718 u28 28),Z2973,Z2973⟩,(R Z4223 u103 103)⟩,⟨⟨Z992,(R Z5658 u112 112),Z992,Z992⟩,⟨(R u106 Z2166 106),Z6594,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3091,(R Z4438 u103 103)⟩,⟨⟨Z1202,(R Z5867 u112 112),Z1202,Z1202⟩,⟨(R u47 (R u45 Z2397 45) 47),(R (R Z6832 u28 28) u68 68),(R u47 (R u45 Z2397 45) 47),(R u47 (R u45 Z2397 45) 47)⟩,Z3385,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5137,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1330 u28 28),(R Z5994 u68 68),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2522,(R (R Z6948 u28 28) u70 70),Z2522,Z2522⟩,Z3512⟩,⟨⟨Z502,(R Z5306 u112 112),Z502,Z502⟩,⟨(R u93 Z1495 93),Z6214,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2752,(R Z7516 u28 28),Z2752,Z2752⟩,Z3830⟩,⟨⟨Z904,(R Z5511 u100 100),Z904,Z904⟩,⟨Z1712,(R Z6480 u88 88),Z1712,Z1712⟩,⟨Z3009,(R Z7793 u64 64),Z3009,Z3009⟩,(R Z4284 u103 103)⟩,⟨⟨Z1042,(R Z5726 u103 103),Z1042,Z1042⟩,⟨Z2209,Z6674,Z2209,Z2209⟩,Z3197,(R Z4535 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5185 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1359,(R (R Z6030 u70 70) u71 71),Z1359,Z1359⟩,⟨(R u113 Z2555 113),(R Z7055 u71 71),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3574⟩,⟨⟨Z551,Z5339,Z551,Z551⟩,⟨(R u93 Z1528 93),(R Z6292 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u120 Z2817 120),Z7614,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3880⟩,⟨⟨Z932,(R (R Z5546 u100 100) u112 112),Z932,Z932⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6518 u28 28),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3042,(R Z4339 u103 103)⟩,⟨⟨Z1114,(R Z5778 u100 100),Z1114,Z1114⟩,⟨(R u12 Z2251 12),(R (R Z6735 u68 68) u71 71),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3294,(R (R Z4604 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5222,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1409,(R Z6078 u70 70),Z1409,Z1409⟩,⟨(R u113 Z2604 113),(R Z7165 u71 71),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3639⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5406,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1566 29),Z6392,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2893,(R (R Z7672 u64 64) u88 88),Z2893,Z2893⟩,(R Z4172 u112 112)⟩,⟨⟨Z970,(R Z5616 u100 100),Z970,Z970⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6566 u64 64),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R (R Z3077 u28 28) u64 64),(R Z4388 u102 102)⟩,⟨⟨Z1161,(R Z5825 u103 103),Z1161,Z1161⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6814 u68 68),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3333,(R Z4702 u112 112)⟩⟩,⟨⟨⟨Z317,(R Z5263 u112 112),Z317,Z317⟩,⟨(R Z1465 u76 76),(R Z6130 u71 71),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R Z2654 u56 56),(R Z7346 u28 28),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3763⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5463,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6440,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2979,(R (R Z7731 u28 28) u64 64),Z2979,Z2979⟩,(R Z4236 u112 112)⟩,⟨⟨Z999,(R Z5671 u100 100),Z999,Z999⟩,⟨(R u106 Z2175 106),Z6632,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3096,(R Z4450 u112 112)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z5956 u68 68) u70 70),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u49 Z2497 49),(R (R (R Z6838 u28 28) u64 64) u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3452,(R Z5083 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5148 u100 100) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1344,(R Z6006 u68 68),Z1344,Z1344⟩,⟨(R u49 Z2526 49),(R (R Z6959 u70 70) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3545⟩,⟨⟨(R Z506 u76 76),Z5313,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1499 93),Z6238,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u120 Z2764 120),(R Z7538 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3855⟩,⟨⟨Z920,Z5521,Z920,Z920⟩,⟨(R Z1737 u42 42),(R Z6488 u88 88),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z3026,(R Z7832 u64 64),Z3026,Z3026⟩,Z4306⟩,⟨⟨(R u93 Z1077 93),(R Z5731 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2224,(R Z6688 u64 64),Z2224,Z2224⟩,Z3208,Z4550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5194,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1380,(R Z6038 u70 70),Z1380,Z1380⟩,⟨Z2574,(R (R Z7095 u71 71) u88 88),Z2574,Z2574⟩,Z3595⟩,⟨⟨Z557,(R Z5358 u112 112),Z557,Z557⟩,⟨(R u93 Z1532 93),(R Z6356 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2839 u103 103),(R (R Z7637 u28 28) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4122⟩,⟨⟨Z941,(R (R Z5561 u103 103) u112 112),Z941,Z941⟩,⟨Z1820,(R (R Z6532 u28 28) u64 64),Z1820,Z1820⟩,Z3046,(R Z4351 u112 112)⟩,⟨⟨Z1120,(R Z5787 u100 100),Z1120,Z1120⟩,⟨(R u12 Z2262 12),(R (R Z6744 u68 68) u71 71),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u120 Z3301 120),(R Z4639 u103 103)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z5233,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1443,(R Z6086 u70 70),Z1443,Z1443⟩,⟨(R u113 Z2614 113),(R (R Z7227 u28 28) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3645⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5421 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),(R Z6404 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2933 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4194⟩,⟨⟨Z980,(R Z5629 u103 103),Z980,Z980⟩,⟨(R u47 Z1995 47),Z6578,(R u47 Z1995 47),(R u47 Z1995 47)⟩,Z3082,(R Z4402 u112 112)⟩,⟨⟨Z1172,(R (R Z5830 u103 103) u112 112),Z1172,Z1172⟩,⟨(R u47 (R u45 Z2383 45) 47),(R (R Z6820 u68 68) u88 88),(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,Z3352,(R Z4707 u112 112)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5277 u102 102) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z6146 u71 71),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u120 Z2667 120),(R Z7489 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3771⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R Z5476 u102 102) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u80 Z1638 80),(R (R Z6452 u28 28) u88 88),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2987,(R Z7740 u64 64),Z2987,Z2987⟩,Z4254⟩,⟨⟨Z1008,(R Z5686 u103 103),Z1008,Z1008⟩,⟨(R u106 Z2180 106),Z6648,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3100,Z4470⟩,⟨⟨(R u29 Z1255 29),(R Z5966 u68 68),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u113 Z2508 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3458,Z5100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5109,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1293 93),(R Z5980 u68 68),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2513 113),(R (R Z6868 u64 64) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩,⟨⟨(R u12 Z460 12),(R (R Z5287 u103 103) u112 112),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1488 93),(R Z6164 u71 71),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2719 113),(R Z7503 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3797⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5485 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),(R Z6466 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u106 Z2992 106),Z7776,(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4262⟩,⟨⟨Z1030,(R Z5701 u112 112),Z1030,Z1030⟩,⟨(R u106 Z2186 106),Z6660,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u109 (R u93 Z3147 93) 109),Z4502⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5166 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1350,(R Z6016 u68 68),Z1350,Z1350⟩,⟨(R u49 Z2532 49),(R (R Z6987 u28 28) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3560⟩,⟨⟨(R u12 Z519 12),(R Z5322 u112 112),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1505 29),Z6268,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2787,(R Z7572 u88 88),Z2787,Z2787⟩,Z3873⟩,⟨⟨Z925,Z5529,Z925,Z925⟩,⟨Z1786,(R Z6498 u28 28),Z1786,Z1786⟩,⟨Z3032,Z7846,Z3032,Z3032⟩,Z4316⟩,⟨⟨Z1095,Z5751,Z1095,Z1095⟩,⟨(R Z2237 u111 111),(R Z6708 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3258 u111 111),(R Z4578 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5212 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1385 u28 28),(R (R Z6056 u70 70) u88 88),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u49 Z2579 49),(R (R Z7112 u71 71) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3617⟩,⟨⟨(R Z562 u76 76),(R (R Z5377 u100 100) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1552,Z6368,Z1552,Z1552⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R Z7651 u64 64) u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,Z4146⟩,⟨⟨Z958,(R Z5579 u112 112),Z958,Z958⟩,⟨Z1828,Z6548,Z1828,Z1828⟩,Z3051,Z4366⟩,⟨⟨(R Z1146 u70 70),(R (R Z5795 u102 102) u103 103),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z2316 109),(R (R Z6768 u28 28) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3317,(R Z4647 u103 103)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5246,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1452,(R Z6106 u71 71),Z1452,Z1452⟩,⟨Z2628,(R Z7264 u64 64),Z2628,Z2628⟩,Z3677⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5438 u112 112),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),Z6416,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2957,(R Z7699 u28 28),Z2957,Z2957⟩,Z4210⟩,⟨⟨Z988,(R Z5645 u112 112),Z988,Z988⟩,⟨(R u109 Z2121 109),Z6588,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3087,Z4416⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R Z5855 u112 112),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u47 (R u45 Z2394 45) 47),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩,Z3375,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5122 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1327,(R (R Z5988 u28 28) u68 68),Z1327,Z1327⟩,⟨(R u113 Z2518 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3501⟩,⟨⟨Z491,(R Z5298 u112 112),Z491,Z491⟩,⟨(R u93 Z1492 93),Z6194,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2742,(R Z7509 u88 88),Z2742,Z2742⟩,Z3818⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5501 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6474 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3005,Z7783,Z3005,Z3005⟩,(R Z4275 u100 100)⟩,⟨⟨(R Z1039 u68 68),(R (R Z5717 u102 102) u103 103),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2197,Z6668,Z2197,Z2197⟩,(R (R Z3180 u61 61) u64 64),(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5171 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1356,(R Z6024 u68 68),Z1356,Z1356⟩,⟨(R u113 Z2552 113),(R (R Z7008 u64 64) u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3568⟩,⟨⟨Z525,(R Z5330 u100 100),Z525,Z525⟩,⟨(R u29 Z1509 29),Z6278,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2809 u56 56),(R Z7596 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3877⟩,⟨⟨Z929,(R (R Z5542 u100 100) u102 102),Z929,Z929⟩,⟨Z1791,(R Z6512 u28 28),Z1791,Z1791⟩,Z3037,(R Z4334 u102 102)⟩,⟨⟨Z1107,(R (R Z5767 u100 100) u103 103),Z1107,Z1107⟩,⟨Z2248,(R (R Z6722 u68 68) u70 70),Z2248,Z2248⟩,(R Z3263 u111 111),(R (R Z4601 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5219,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1406,(R Z6066 u70 70),Z1406,Z1406⟩,⟨(R u49 Z2590 49),(R Z7139 u71 71),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3632⟩,⟨⟨(R u12 Z569 12),(R (R Z5385 u102 102) u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1556 29),Z6382,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z7659 u64 64) u88 88),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩,Z4166⟩,⟨⟨Z967,(R Z5600 u103 103),Z967,Z967⟩,⟨Z1838,Z6556,Z1838,Z1838⟩,Z3060,(R Z4381 u100 100)⟩,⟨⟨Z1154,(R (R Z5810 u102 102) u112 112),Z1154,Z1154⟩,⟨(R u109 Z2324 109),(R (R Z6806 u68 68) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3323,(R Z4698 u112 112)⟩⟩,⟨⟨⟨Z267,(R Z5253 u112 112),Z267,Z267⟩,⟨(R Z1462 u76 76),(R (R Z6122 u71 71) u88 88),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2651 u56 56),Z7328,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3760⟩,⟨⟨Z724,(R Z5456 u103 103),Z724,Z724⟩,⟨Z1606,Z6430,Z1606,Z1606⟩,⟨(R u106 Z2975 106),(R (R Z7722 u28 28) u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩,(R Z4224 u103 103)⟩,⟨⟨Z993,Z5662,Z993,Z993⟩,⟨(R u106 Z2171 106),Z6596,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3092,(R Z4439 u103 103)⟩,⟨⟨Z1203,(R Z5868 u112 112),Z1203,Z1203⟩,⟨(R u47 (R u45 Z2398 45) 47),(R (R Z6833 u28 28) u68 68),(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,Z3388,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5140 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1333 u28 28),(R Z5996 u68 68),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u49 Z2523 49),(R Z6950 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3528⟩,⟨⟨(R u106 Z503 106),Z5310,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1496 93),Z6218,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2754,(R Z7517 u28 28),Z2754,Z2754⟩,Z3843⟩,⟨⟨Z906,(R Z5512 u102 102),Z906,Z906⟩,⟨(R Z1733 u42 42),(R Z6482 u88 88),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z3018,Z7819,Z3018,Z3018⟩,(R Z4294 u112 112)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5727 u103 103) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2213 u41 41),Z6676,(R Z2213 u41 41),(R Z2213 u41 41)⟩,Z3205,(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5186 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1360,(R (R Z6032 u70 70) u71 71),Z1360,Z1360⟩,⟨(R u113 Z2556 113),(R (R Z7056 u71 71) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3575⟩,⟨⟨Z554,(R Z5347 u112 112),Z554,Z554⟩,⟨(R u93 Z1529 93),Z6350,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u120 Z2818 120),(R Z7622 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3881⟩,⟨⟨Z933,(R (R Z5551 u102 102) u103 103),Z933,Z933⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6520 u28 28),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3043,(R Z4340 u103 103)⟩,⟨⟨Z1116,(R (R Z5780 u100 100) u112 112),Z1116,Z1116⟩,⟨(R u12 Z2252 12),(R (R (R Z6736 u68 68) u71 71) u88 88),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u120 Z3295 120),(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5227 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,(R Z6080 u70 70),Z1412,Z1412⟩,⟨(R u113 Z2605 113),(R (R Z7169 u64 64) u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3641⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5410 u112 112),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1567 29),(R Z6398 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2895 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4178⟩,⟨⟨Z971,(R (R Z5617 u102 102) u103 103),Z971,Z971⟩,⟨Z1943,(R Z6568 u64 64),Z1943,Z1943⟩,(R (R Z3078 u28 28) u64 64),(R Z4391 u103 103)⟩,⟨⟨Z1167,(R Z5826 u103 103),Z1167,Z1167⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6817 u64 64) u68 68),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3337,(R Z4703 u112 112)⟩⟩,⟨⟨⟨Z320,(R (R Z5272 u100 100) u112 112),Z320,Z320⟩,⟨(R u29 Z1468 29),(R Z6132 u71 71),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u120 Z2659 120),(R (R Z7352 u28 28) u64 64),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3764⟩,⟨⟨(R u80 Z806 80),(R (R Z5464 u100 100) u102 102),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6444,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u106 Z2982 106),(R (R Z7732 u28 28) u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩,Z4242⟩,⟨⟨Z1001,(R (R Z5675 u102 102) u112 112),Z1001,Z1001⟩,⟨(R u106 Z2176 106),Z6634,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3097,(R Z4451 u112 112)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R Z5958 u68 68) u71 71),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u49 Z2498 49),(R Z6839 u68 68),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3454,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5152 u100 100) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1345,(R Z6008 u68 68),Z1345,Z1345⟩,⟨(R u49 Z2528 49),(R (R (R Z6971 u28 28) u70 70) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3546⟩,⟨⟨Z512,Z5314,Z512,Z512⟩,⟨(R u29 Z1501 29),(R Z6246 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u120 Z2771 120),(R Z7556 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3860⟩,⟨⟨Z921,(R Z5522 u100 100),Z921,Z921⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6490 u64 64) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z3028,Z7835,Z3028,Z3028⟩,Z4310⟩,⟨⟨(R u93 Z1082 93),(R Z5738 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2225,Z6690,Z2225,Z2225⟩,Z3209,(R (R Z4553 u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z5203 u112 112),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R Z1381 u28 28),(R Z6046 u70 70),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2575,(R Z7100 u71 71),Z2575,Z2575⟩,Z3613⟩,⟨⟨Z558,(R Z5363 u100 100),Z558,Z558⟩,⟨(R u93 Z1533 93),(R Z6358 u28 28),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u120 Z2867 120),(R (R Z7638 u28 28) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4126⟩,⟨⟨Z943,(R Z5564 u103 103),Z943,Z943⟩,⟨Z1821,Z6534,Z1821,Z1821⟩,Z3047,(R Z4352 u112 112)⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R Z5788 u100 100),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u106 Z2271 106),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3303,(R Z4642 u103 103)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5234,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1444,(R Z6088 u70 70),Z1444,Z1444⟩,⟨(R u113 Z2615 113),(R Z7235 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3649⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5422 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),(R Z6408 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2934 113),(R Z7688 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4196⟩,⟨⟨Z983,(R Z5631 u103 103),Z983,Z983⟩,⟨Z1996,Z6580,Z1996,Z1996⟩,Z3083,(R Z4403 u112 112)⟩,⟨⟨Z1187,(R (R Z5831 u103 103) u112 112),Z1187,Z1187⟩,⟨(R u47 (R u45 Z2384 45) 47),(R (R Z6822 u68 68) u88 88),(R u47 (R u45 Z2384 45) 47),(R u47 (R u45 Z2384 45) 47)⟩,Z3353,(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z5280 u102 102) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1484 93),(R Z6148 u71 71),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u120 Z2672 120),(R Z7490 u28 28),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3773⟩,⟨⟨Z830,(R Z5479 u102 102),Z830,Z830⟩,⟨Z1639,(R Z6454 u88 88),Z1639,Z1639⟩,⟨(R u106 Z2988 106),Z7748,(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4255⟩,⟨⟨(R Z1011 u28 28),(R Z5693 u112 112),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u106 Z2182 106),(R Z6652 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3102,(R Z4482 u103 103)⟩,⟨⟨Z1278,(R Z5968 u68 68),Z1278,Z1278⟩,⟨(R u113 Z2509 113),(R Z6849 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3460,Z5101⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21787 ok21787)
