import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s35046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443547829) (lf 101166076067876) (lf 57349)) (node (lf 10330573028832560988168) (lf 1008913529116033048) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642742935) (lf 8265096191712208519192) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 123159530176596) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 13356032135) (lf 3195139) (lf 9445525690541763067942) (lf 13356032135)) (node (lf 15369412773) (lf 1008901984982138926) (lf 15369412773) (lf 15369412773)) (node (lf 12953559197) (lf 7822194193255813709854) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 738675560972320788) (lf 15101304989) (lf 15101304989))) (node (node (lf 25840603750407) (lf 3359023) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926672416781) (lf 15033172003) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 100067101294636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1098969578946330662) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339626131) (lf 3440993) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 7379562399781945344016) (lf 12953460911) (lf 12953460911)) (node (lf 130856783528078) (lf 109963242962996) (lf 130856783528078) (lf 130856783528078)) (node (lf 1648379043718709294) (lf 118756651761676) (lf 1648379043718709294) (lf 1648379043718709294)))) (node (node (node (lf 1597575) (lf 17249001717) (lf 140748629475366) (lf 1597575)) (node (lf 1269787) (lf 107212853313564) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 6420241642551826022428) (lf 106115288719541) (lf 106115288719541)) (node (lf 48933972287513) (lf 882790748243132424) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 84122371432581) (lf 3293449) (lf 9445624786226239815748) (lf 84122371432581)) (node (lf 12282290311) (lf 13087703092) (lf 12282290311) (lf 12282290311)) (node (lf 12953575599) (lf 8855247890182446678046) (lf 12953575599) (lf 12953575599)) (node (lf 8657838169) (lf 1044920335768289302) (lf 8657838169) (lf 8657838169))) (node (node (lf 10671480967) (lf 3211577) (lf 10671480967) (lf 10671480967)) (node (lf 130304812884133) (lf 7895891089861657165840) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028807) (lf 8265096202707324796972) (lf 7047028807) (lf 7047028807)) (node (lf 16577798375) (lf 1044942876092203076) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957683957892) (lf 3457393) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497320592) (lf 8265096187314162008080) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839167571) (lf 8855301946572114755638) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202545) (lf 82472901722126) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 4630814725) (lf 17248886969) (lf 108864805060676) (lf 4630814725)) (node (lf 990878240020267148) (lf 86866519416862) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581241) (lf 810733699934355484) (lf 1581241) (lf 1581241)) (node (lf 15101272265) (lf 738675560435449868) (lf 15101272265) (lf 15101272265))) (node (node (lf 11476787339) (lf 3424537) (lf 11476787339) (lf 11476787339)) (node (lf 15637733513) (lf 12886237248) (lf 15637733513) (lf 15637733513)) (node (lf 869299194305118384) (lf 8855337962174994251806) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 14496784472) (lf 1892581) (lf 1892581))) (node (node (lf 79724190736521) (lf 3195205) (lf 79724190736521) (lf 79724190736521)) (node (lf 91276186993368266130636814) (lf 6715326490739862650896) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 8855301942174068244526) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621357445551784008) (lf 1062977065811017832) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 87421443301511) (lf 98966985793588) (lf 87421443301511) (lf 87421443301511)) (node (lf 64325255864341) (lf 6641602569237720039448) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974708232082422267924) (lf 7896107289032050409536) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419347121) (lf 90169885884436) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4764803079) (lf 140753327849660) (lf 135255500439656) (lf 4764803079)) (node (lf 1335331) (lf 900814494413422636) (lf 1335331) (lf 1335331)) (node (lf 1548443) (lf 954848888547278876) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 9530466318) (lf 1827027) (lf 1827027))) (node (node (lf 86321394720907) (lf 3195173) (lf 86321394720907) (lf 86321394720907)) (node (lf 1044936280432214152) (lf 131952334995532) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 46734412128261) (lf 7822203208151649861676) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 882795697320525860) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013723795) (lf 3391829) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365777) (lf 7084333429808762830864) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772246155) (lf 117659421818926) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 7231952413996934955016) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026202252887867526) (lf 1080971122617221136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 8264961083723387158552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 963880277192048712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675403390463279156) (lf 101165136543766) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 90119) (lf 1684411689229664310) (lf 129753378816036) (lf 90119)) (node (lf 101715094462601) (lf 13087473688) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 117657945423896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 131956428636256) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9002839867066505691184) (lf 9739988966106397196292)) (node (lf 125905692565637) (lf 11677491246) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548469) (lf 94568603549726) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 891797948303196180) (lf 1826911) (lf 1826911))) (node (node (lf 96216999387275) (lf 3211569) (lf 96216999387275) (lf 96216999387275)) (node (lf 90671650296583557193433100) (lf 16107462768) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023060679) (lf 8265006130714777223212) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 972874286937866288) (lf 1892455) (lf 1892455))) (node (node (lf 117108525703317) (lf 3178857) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607919) (lf 8855301925681393827856) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583932489) (lf 1080962874132234292) (lf 7583932489) (lf 7583932489)) (node (lf 16175194343) (lf 134149814779916) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1335443) (lf 17249001705) (lf 130853695766576) (lf 1335443)) (node (lf 1302683) (lf 10940022812) (lf 1302683) (lf 1302683)) (node (lf 12953526455) (lf 774704902915325980) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 1062934733338279944) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 13490004101) (lf 3162383) (lf 9445804941206451241048) (lf 13490004101)) (node (lf 127005875364007) (lf 900819991971561526) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 8264961087021922041886) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 11006861348) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1187857) (lf 3440955) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 6346382602065745772560) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 117659287601196) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1107993270875504708) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650343447) (lf 3162487) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 117657408552976) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 963870381587398710) (lf 16309215443) (lf 16309215443)) (node (lf 7584194609) (lf 108861181181966) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 13221568645) (lf 1153056760913526968) (lf 135253084520516) (lf 13221568645)) (node (lf 1302559) (lf 1080953531370700830) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 98966515908636) (lf 499763) (lf 499763)) (node (lf 8265118743802991411352) (lf 828747552983023628) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 24740957888523) (lf 3391773) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416491657) (lf 109964249628744) (lf 12416491657) (lf 12416491657)) (node (lf 1153027620231119024) (lf 1008893184392658974) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876131) (lf 15972810779) (lf 1876131) (lf 1876131))) (node (node (lf 792713258540826760) (lf 3162439) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015240155279) (lf 8855148803294062952464) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595147913) (lf 8265042160611307880494) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908967) (lf 1108016360619688046) (lf 1908967) (lf 1908967))) (node (node (lf 118207768879239) (lf 774708755769425936) (lf 118207768879239) (lf 118207768879239)) (node (lf 93091568025198314593337364) (lf 8264916047727113371672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 963875879145537600) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153054011731837104) (lf 107762072190996) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 2617434119) (lf 211114890494048) (lf 140753327095916) (lf 2617434119)) (node (lf 1368227) (lf 1008900885470511148) (lf 1368227) (lf 1368227)) (node (lf 1466539) (lf 10469605404) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 828747553117241358) (lf 1728667) (lf 1728667))) (node (node (lf 95117487743109) (lf 3326245) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745468587) (lf 622659) (lf 11745468587) (lf 11745468587)) (node (lf 125908377215173) (lf 7084360466799689891884) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 1062939682415673380) (lf 7852630117) (lf 7852630117))) (node (node (lf 29139004465171) (lf 3359063) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695688721) (lf 8264925050528321617936) (lf 62125695688721) (lf 62125695688721)) (node (lf 7315496973) (lf 8264961099116549947444) (lf 7315496973) (lf 7315496973)) (node (lf 1941613) (lf 9445624753240890982408) (lf 1941613) (lf 1941613))) (node (node (lf 13745439023113) (lf 13087408144) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 864774696439644184) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 116561655005256) (lf 65426915254343) (lf 65426915254343)) (node (lf 1675403389523623988) (lf 127553416003606) (lf 1675403389523623988) (lf 1675403389523623988))))) (node (node (node (node (lf 1106053) (lf 13798700558169410289718) (lf 96768163708966) (lf 1106053)) (node (lf 119309428007061) (lf 783715955829489692) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515577) (lf 6346391615862070296604) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 698136016694919176) (lf 1777753) (lf 1777753))) (node (node (lf 9740205143287027277830) (lf 3449251) (lf 9445705840024416354352) (lf 9740205143287027277830)) (node (lf 30239724199943) (lf 864790095440904244) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564735) (lf 8264925058224903012382) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 10403102742) (lf 1843423) (lf 1843423))) (node (node (lf 9731956871) (lf 3424565) (lf 9731956871) (lf 9731956871)) (node (lf 90673421238059478307602444) (lf 5829855753602429288464) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503777927) (lf 8265042159511796252716) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 1098975076504469552) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339626117) (lf 3309929) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686381) (lf 7896107262643771342864) (lf 16174686381) (lf 16174686381)) (node (lf 7583932433) (lf 8855401024664405458996) (lf 7583932433) (lf 7583932433)) (node (lf 16040911023) (lf 6789194529629104635916) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 872488965) (lf 16577798329) (lf 107764488110136) (lf 872488965)) (node (lf 10478020865789331144716) (lf 783715955963707422) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416639129) (lf 94568469331996) (lf 12416639129) (lf 12416639129)) (node (lf 15101272279) (lf 1153006725885853704) (lf 15101272279) (lf 15101272279))) (node (node (lf 13490135177) (lf 3457297) (lf 13490135177) (lf 13490135177)) (node (lf 12416508069) (lf 1008913531129298998) (lf 12416508069) (lf 12416508069)) (node (lf 11806208975238779568176) (lf 7822284265248361283614) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 11812167728) (lf 843877) (lf 843877))) (node (node (lf 26939175854089) (lf 3375425) (lf 26939175854089) (lf 26939175854089)) (node (lf 1433647) (lf 7379400270195359711248) (lf 1433647) (lf 1433647)) (node (lf 57730333745221) (lf 98967723868206) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 1062958374113345606) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836371475) (lf 3342711) (lf 47830836371475) (lf 47830836371475)) (node (lf 16308920467) (lf 6346382606463792283672) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 8265096208204882935862) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184944) (lf 135249460641806) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 11074183301) (lf 1153055660596461752) (lf 135253218738246) (lf 11074183301)) (node (lf 10551960982613777399822) (lf 13087522846) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516139) (lf 7379562406379015110684) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 1044920335097200652) (lf 1007711) (lf 1007711))) (node (node (lf 42333143965709) (lf 3522845) (lf 42333143965709) (lf 42333143965709)) (node (lf 15637881009) (lf 1080973874818842696) (lf 15637881009) (lf 15637881009)) (node (lf 614467) (lf 116558836432926) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 16509747227) (lf 1892515) (lf 1892515))) (node (node (lf 96766755192968) (lf 3293511) (lf 96766755192968) (lf 96766755192968)) (node (lf 7010555477762724118670) (lf 6715389541134645952528) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044953874296258756) (lf 963865983540887598) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908965) (lf 9445408580458776805384) (lf 1908965) (lf 1908965))) (node (node (lf 118209782145171) (lf 819744752043212816) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447589) (lf 95667712540696) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 7896161332227578953792) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852679219) (lf 134150351650836) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10134560903) (lf 2105537) (lf 135256305746036) (lf 10134560903)) (node (lf 10773132750418740527108) (lf 11543273516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575925) (lf 123155772080156) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 1044920335231418382) (lf 6510321749) (lf 6510321749))) (node (node (lf 702640716170477700) (lf 3260711) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15772016811) (lf 1080980471888609364) (lf 15772016811) (lf 15772016811)) (node (lf 954873085387358340) (lf 8264952087519248678956) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564517) (lf 1153011674963247140) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801155093) (lf 3277145) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446929) (lf 8264952072126085890064) (lf 62126769446929) (lf 62126769446929)) (node (lf 13624729743) (lf 7822284277342989189172) (lf 13624729743) (lf 13624729743)) (node (lf 132507057873069) (lf 81373255860236) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 48929945346057) (lf 783715955561054232) (lf 48929945346057) (lf 48929945346057)) (node (lf 65424767508503) (lf 7822320290746845429784) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 963886874261880908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662549) (lf 6789194535126662774806) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1597573) (lf 16577781943) (lf 118758396592166) (lf 1597573)) (node (lf 972878684850667668) (lf 819744752848519196) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542169) (lf 7822131141761518780444) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 738675560167014408) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110510650499207) (lf 3178761) (lf 8560172056890246201400) (lf 110510650499207)) (node (lf 10847144912192639614982) (lf 1008905283517022260) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228309039) (lf 7379508364282998194206) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 792718756635082774) (lf 1826975) (lf 1826975))) (node (node (lf 96217938911371) (lf 3359031) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390243469) (lf 6715299469142098378768) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964805) (lf 963864884029259820) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 972878684984377400) (lf 7986798663) (lf 7986798663))) (node (node (lf 6641530511650192507012) (lf 3244399) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460881) (lf 954842291477512208) (lf 12953460881) (lf 12953460881)) (node (lf 7584096273) (lf 7379562420672666271798) (lf 7584096273) (lf 7584096273)) (node (lf 7584211053) (lf 7231952416195958210572) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 2483134469) (lf 16443580633) (lf 130854232637496) (lf 2483134469)) (node (lf 85837127663780156267462668) (lf 864777994370547742) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416622745) (lf 8264925057125391384604) (lf 12416622745) (lf 12416622745)) (node (lf 15101272277) (lf 698140415009931276) (lf 15101272277) (lf 15101272277))) (node (node (lf 2885787659) (lf 3162391) (lf 2885787659) (lf 2885787659)) (node (lf 11879637129) (lf 954868685058244672) (lf 11879637129) (lf 11879637129)) (node (lf 11806492703664705568816) (lf 105563719991326) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 876647) (lf 13154607172) (lf 876647) (lf 876647))) (node (node (lf 1140957193) (lf 3506497) (lf 1140957193) (lf 1140957193)) (node (lf 61026184060943) (lf 85771570872336) (lf 61026184060943) (lf 61026184060943)) (node (lf 5973286921) (lf 8264961095818015064110) (lf 5973286921) (lf 5973286921)) (node (lf 1621357445551800420) (lf 1153030366660919366) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638579221) (lf 8264843990133075312664) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 123157516910646) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 6789194530728616263694) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1105927) (lf 17248788669) (lf 134154915053656) (lf 1105927)) (node (lf 999886538786652302) (lf 810742501865848876) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 94905178124558540946620442) (lf 105563585773596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 1107970729880502284) (lf 1827037) (lf 1827037))) (node (node (lf 42334217674757) (lf 3473695) (lf 42334217674757) (lf 42334217674757)) (node (lf 1044936280432230564) (lf 116561319460940) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663171) (lf 123155906297886) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 17180917883) (lf 1990851) (lf 1990851))) (node (node (lf 3422724115) (lf 3178833) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715618958) (lf 7822194185559232315408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044953874296258696) (lf 7896161322331974303790) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175145161) (lf 135249057988616) (lf 16175145161) (lf 16175145161))) (node (node (lf 118209782145159) (lf 954870333050617872) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702859460757) (lf 8264952076524132401176) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 8855446067257749012544) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 9445705824631253565460) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11208351879) (lf 17248952513) (lf 9445615761434799013924) (lf 11208351879)) (node (lf 12148121765) (lf 900815593925050414) (lf 12148121765) (lf 12148121765)) (node (lf 4094074909) (lf 6715389548831227346974) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1107970730014720014) (lf 6241820701) (lf 6241820701))) (node (node (lf 774704907479523460) (lf 3391789) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131685) (lf 1080981571400237142) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 7379517379178834346028) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 972868789379727398) (lf 15638241477) (lf 15638241477))) (node (node (lf 83418980840614172431630340) (lf 3539291) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879702701) (lf 7379517363785671557136) (lf 11879702701) (lf 11879702701)) (node (lf 16040845455) (lf 105565196386356) (lf 16040845455) (lf 16040845455)) (node (lf 16175177901) (lf 96766418878476) (lf 16175177901) (lf 16175177901))) (node (node (lf 48932092846101) (lf 900809545872900120) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407855638) (lf 1008889885857775640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 14362001484) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007221) (lf 9445615753738217619478) (lf 2007221) (lf 2007221)))))) (node (node (node (node (node (lf 90117) (lf 16443416757) (lf 107763145932836) (lf 90117)) (node (lf 10330573028832560971784) (lf 1080953530968047640) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135801968320663) (lf 8855392002071987912728) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 131955623329876) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7305658333200028598407) (lf 3219847) (lf 9445615762534310641702) (lf 7305658333200028598407)) (node (lf 15369281669) (lf 1080959579020197934) (lf 15369281669) (lf 15369281669)) (node (lf 1581245) (lf 7895981169550786134046) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 747682760227078164) (lf 1810645) (lf 1810645))) (node (node (lf 81604190059559036492267526) (lf 3457327) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538124849165) (lf 15033720928) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430052551) (lf 864785691555921964) (lf 14430052551) (lf 14430052551)) (node (lf 16443547813) (lf 1107976778201088038) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702673) (lf 864770298393133072) (lf 11879702673) (lf 11879702673)) (node (lf 130856783495310) (lf 954862082686812212) (lf 130856783495310) (lf 130856783495310)) (node (lf 1648379043718676526) (lf 127552744914956) (lf 1648379043718676526) (lf 1648379043718676526)))) (node (node (node (lf 1204363) (lf 16577896681) (lf 101166881374256) (lf 1204363)) (node (lf 237595) (lf 954852741669879836) (lf 237595) (lf 237595)) (node (lf 12416639157) (lf 6641602571436743295004) (lf 12416639157) (lf 12416639157)) (node (lf 53332287234073) (lf 891797947497889800) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 9731907717) (lf 3326217) (lf 9445705851019532632132) (lf 9731907717)) (node (lf 15503646887) (lf 864791194952532022) (lf 15503646887) (lf 15503646887)) (node (lf 12953575583) (lf 98966650126366) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695256) (lf 1071941933532561430) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 11745222791) (lf 3277113) (lf 11745222791) (lf 11745222791)) (node (lf 130303739076749) (lf 8855121781696298680336) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899528713) (lf 8855392013067104190508) (lf 4899528713) (lf 4899528713)) (node (lf 15638257863) (lf 1062957274601717828) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230220957885309060) (lf 3482023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466419) (lf 8855391997673941401616) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 105565330604086) (lf 14430150867) (lf 14430150867)) (node (lf 7584210993) (lf 6493929531958414721038) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 9463472261) (lf 17248755897) (lf 118760409858116) (lf 9463472261)) (node (lf 990895282651873428) (lf 954849988058832926) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953526425) (lf 7822230220953321111580) (lf 12953526425) (lf 12953526425)) (node (lf 123709622395033) (lf 747682759690207244) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13624270987) (lf 3490073) (lf 13624270987) (lf 13624270987)) (node (lf 12416589989) (lf 12885450816) (lf 12416589989) (lf 12416589989)) (node (lf 9445602264933595545776) (lf 109961766567966) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925349) (lf 14496522328) (lf 1925349) (lf 1925349))) (node (node (lf 97316511015053) (lf 3227973) (lf 97316511015053) (lf 97316511015053)) (node (lf 91277957943850287122169870) (lf 7084261372214724771856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 105564793733166) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 1071984265065775208) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615985504407) (lf 734170311808974864) (lf 100615985504407) (lf 100615985504407)) (node (lf 64325524299813) (lf 6715389545532692463640) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726246480931749908) (lf 8855337980866691924032) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153054011731837160) (lf 91269397528596) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1543626759) (lf 134156258083004) (lf 140753058660456) (lf 1543626759)) (node (lf 303139) (lf 900827139401121836) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 963856087936237596) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 738675560569667598) (lf 1827019) (lf 1827019))) (node (node (lf 95117487743115) (lf 3227941) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400875) (lf 131954482479180) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 891802896575283236) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161207443) (lf 3424597) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 7379481334988652527632) (lf 62125695688749) (lf 62125695688749)) (node (lf 5167996997) (lf 8855446057362144362542) (lf 5167996997) (lf 5167996997)) (node (lf 15906726059) (lf 7305739390291907379208) (lf 15906726059) (lf 15906726059))) (node (node (lf 7896026205551489900678) (lf 9663963152) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002839869819446395028) (lf 8855256894083166552088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1080973869248512072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675403390463148084) (lf 107762206408726) (lf 1675403390463148084) (lf 1675403390463148084))))) (node (node (node (node (lf 548871) (lf 1684411689229533238) (lf 130852890460196) (lf 548871)) (node (lf 119307280507017) (lf 711654507528044572) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 8855446045267516456984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 85221547401228) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 79791760533807327459983364) (lf 3293443) (lf 9076626843361478115376) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 13087653934) (lf 125906229436549) (lf 125906229436549)) (node (lf 12684992669) (lf 6715398556030482104350) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 972862741596012564) (lf 6510338135) (lf 6510338135))) (node (node (lf 9731956875) (lf 3244337) (lf 9731956875) (lf 9731956875)) (node (lf 90673421238059478307651620) (lf 16107044931) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118210990497927) (lf 8855301941074556616748) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 1044931880975925296) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516071190661) (lf 3211625) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849681) (lf 105562780467216) (lf 132503030849681) (lf 132503030849681)) (node (lf 5167980561) (lf 12080218164) (lf 5167980561) (lf 5167980561)) (node (lf 132507192058031) (lf 135249326424076) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1597587) (lf 17249001689) (lf 134152230699056) (lf 1597587)) (node (lf 1269907) (lf 10469531676) (lf 1269907) (lf 1269907)) (node (lf 12953526455) (lf 7822194192156302082076) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 1071941932593037320) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 10268844169) (lf 3244303) (lf 9445831962804215513176) (lf 10268844169)) (node (lf 127005875298439) (lf 100060658950198) (lf 127005875298439) (lf 127005875298439)) (node (lf 864796144030826654) (lf 8855256897381701435422) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589668572) (lf 11141341222) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9346855575561) (lf 3473723) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709976289488486540) (lf 6641530507245635469328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973286981) (lf 123156845821996) (lf 5973286981) (lf 5973286981)) (node (lf 16040911015) (lf 1153029267149291588) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836387863) (lf 3211639) (lf 47830836387863) (lf 47830836387863)) (node (lf 16308936883) (lf 123154966773776) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 1008906378532192310) (lf 14430134419) (lf 14430134419)) (node (lf 8657969257) (lf 118756785979406) (lf 8657969257) (lf 8657969257)))) (node (node (node (lf 10000375941) (lf 1153056760913395896) (lf 140750642741316) (lf 10000375941)) (node (lf 10551816850382935736334) (lf 1080950779504255006) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499755) (lf 7084369465202851627036) (lf 499755) (lf 499755)) (node (lf 761939) (lf 882790748511567884) (lf 761939) (lf 761939))) (node (node (lf 42333143932939) (lf 3440925) (lf 42333143932939) (lf 42333143932939)) (node (lf 15637880997) (lf 954873085252239432) (lf 15637880997) (lf 15637880997)) (node (lf 1153027620096901296) (lf 1080950779504328734) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925351) (lf 15973179502) (lf 1925351) (lf 1925351))) (node (node (lf 79724123619464) (lf 3211591) (lf 79724123619464) (lf 79724123619464)) (node (lf 131404458762415) (lf 86871082516496) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668906181) (lf 8855337970971087274030) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145189) (lf 76974940848136) (lf 16175145189) (lf 16175145189))) (node (node (lf 118209782161559) (lf 878296495001272336) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740197) (lf 94568200896536) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 1008911876090331200) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731804336) (lf 118757188632596) (lf 1153054011731804336) (lf 1153054011731804336)))) (node (node (node (lf 4764917767) (lf 211114890494016) (lf 134156391448686) (lf 4764917767)) (node (lf 1400995) (lf 1008913530458210348) (lf 1400995) (lf 1400995)) (node (lf 1466523) (lf 8265096193911231774748) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 882790748645785614) (lf 1663131) (lf 1663131))) (node (node (lf 95118293082253) (lf 3162407) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611234443) (lf 1597516) (lf 11611234443) (lf 11611234443)) (node (lf 117111478853765) (lf 7379508371979579588652) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1071946881670430756) (lf 7315693637) (lf 7315693637))) (node (node (lf 46731190509587) (lf 3408215) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416605713) (lf 8855220860888101011472) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928551661581) (lf 8855256909476329340980) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 9445705818034183798792) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301653) (lf 734172511369134104) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772796967) (lf 7822284261949826400280) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 117661166649416) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007283) (lf 135249997512726) (lf 2007283) (lf 2007283))))) (node (node (node (node (lf 1138821) (lf 16577880279) (lf 101166210285606) (lf 1138821)) (node (lf 119309428007049) (lf 878297595318222876) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558581) (lf 6641539521041959993372) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 698139315229851656) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 9740205143287027277828) (lf 3482023) (lf 9445831940813982957616) (lf 9740205143287027277828)) (node (lf 10846928735012479320070) (lf 900818892459933748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592311) (lf 8855220868584682405918) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 10067337238) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938927759) (lf 3473717) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390292621) (lf 6346364587667236257808) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 8855337969871575646252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 1107982275759226928) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108525670533) (lf 3342697) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751766673) (lf 8265042144118633463824) (lf 106114751766673) (lf 106114751766673)) (node (lf 7584096329) (lf 117659824472116) (lf 7584096329) (lf 7584096329)) (node (lf 1080995317913796782) (lf 7305703363693911605260) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 1409359877) (lf 17248985321) (lf 118759604551736) (lf 1409359877)) (node (lf 10478164980977407000588) (lf 810737553727979550) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526453) (lf 6641611578635998052380) (lf 12953526453) (lf 12953526453)) (node (lf 14564384969) (lf 698136016963354636) (lf 14564384969) (lf 14564384969))) (node (node (lf 7379382255801213173892) (lf 3178773) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11208532105) (lf 12215148598) (lf 11208532105) (lf 11208532105)) (node (lf 96718788228421268288241712) (lf 7896071241543333707806) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942181) (lf 12349300792) (lf 942181) (lf 942181))) (node (node (lf 1140973577) (lf 3408193) (lf 1140973577) (lf 1140973577)) (node (lf 26941189349415) (lf 7822122127965194256400) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933166948361) (lf 7379517380278345973806) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 1071965573368102982) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (node (lf 8929043885775664726162) (lf 6715317487938654404632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 116560447045686) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 140747018862606) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221666949) (lf 1007731) (lf 140750776959046) (lf 13221666949)) (node (lf 105014031999119) (lf 783720904101576748) (lf 105014031999119) (lf 105014031999119)) (node (lf 516123) (lf 864776895462899740) (lf 516123) (lf 516123)) (node (lf 778267) (lf 1062934733606715404) (lf 778267) (lf 778267))) (node (node (lf 42334217707533) (lf 3359007) (lf 42334217707533) (lf 42334217707533)) (node (lf 15637815433) (lf 13422362691) (lf 15637815433) (lf 15637815433)) (node (lf 680003) (lf 8265105202209998159902) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 16510050422) (lf 1990891) (lf 1990891))) (node (node (lf 96766755176584) (lf 3342663) (lf 96766755176584) (lf 96766755176584)) (node (lf 8781505959783715651750) (lf 7084324422609508073488) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 972888033719779464) (lf 1008901980485681198) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638241481) (lf 96766150443016) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615985488007) (lf 864780748316999696) (lf 100615985488007) (lf 100615985488007)) (node (lf 101716973625493) (lf 7379508360984463310872) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 8265096213702441074752) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896691) (lf 135249863294996) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208302727) (lf 17248952545) (lf 140753863966836) (lf 11208302727)) (node (lf 10773348927599370608674) (lf 810743601377476654) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362575917) (lf 131951865233436) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1062934733740933134) (lf 6510321741) (lf 6510321741))) (node (node (lf 774698310208405636) (lf 3309863) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15771984011) (lf 14228414548) (lf 15771984011) (lf 15771984011)) (node (lf 1026930679425286276) (lf 8855247897879028072492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 792724804284579878) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004465157) (lf 3359067) (lf 29139004465157) (lf 29139004465157)) (node (lf 11216124826914795126800) (lf 8855247882485865283600) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845511) (lf 7896071253637961613364) (lf 16040845511) (lf 16040845511)) (node (lf 15906726061) (lf 82472767504396) (lf 15906726061) (lf 15906726061))) (node (node (lf 48932092846103) (lf 810737553325326360) (lf 48932092846103) (lf 48932092846103)) (node (lf 65424633159703) (lf 8855337958876459368472) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 1008922871206674508) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662517) (lf 9076590800270807924758) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1138823) (lf 16577650871) (lf 127554489745446) (lf 1138823)) (node (lf 7969822186296669536392) (lf 819740898585133084) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1405154423445291032) (lf 8264852999531353325596) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 48934106505241) (lf 747682759421771784) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 10268778631) (lf 3211529) (lf 9445615772429915291704) (lf 10268778631)) (node (lf 12282355879) (lf 1080962877555081268) (lf 12282355879) (lf 12282355879)) (node (lf 4228309023) (lf 810734799445983262) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 882790749182656534) (lf 1843297) (lf 1843297))) (node (node (lf 10671480971) (lf 3408183) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577765) (lf 7379382255796850196496) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 1008900880974053420) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1107986671658254392) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174817457) (lf 1008885487811264528) (lf 16174817457) (lf 16174817457)) (node (lf 1513271052548505616) (lf 7822284278442500816950) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 62129856946225) (lf 9445705820233207054348) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4630618117) (lf 16443580601) (lf 134152767569976) (lf 4630618117)) (node (lf 103914386137229) (lf 900809546275553310) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515701) (lf 8855220867485170778140) (lf 1515701) (lf 1515701)) (node (lf 14564368585) (lf 9395462156) (lf 14564368585) (lf 14564368585))) (node (node (lf 9597722763) (lf 3277079) (lf 9597722763) (lf 9597722763)) (node (lf 15637815463) (lf 1008911880586788928) (lf 15637815463) (lf 15637815463)) (node (lf 11806492703664571351088) (lf 900806791993557022) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 942183) (lf 13154345028) (lf 942183) (lf 942183))) (node (node (lf 3288473613) (lf 3522881) (lf 3288473613) (lf 3288473613)) (node (lf 25841409253391) (lf 6346391609265000529936) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047028745) (lf 100067235512366) (lf 7047028745) (lf 7047028745)) (node (lf 13282160193960349040712) (lf 1044953871208480856) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (node (lf 64324987412517) (lf 85772107743256) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 131953610063926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363505) (lf 7231916388498450808846) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1006706695) (lf 140753864851676) (lf 135254426697816) (lf 1006706695)) (node (lf 999903581552459926) (lf 878300894926897196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 900805692481929244) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 1153006726154289164) (lf 1810643) (lf 1810643))) (node (node (lf 42334217805837) (lf 3490079) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881714614408) (lf 123156241842252) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1728707) (lf 131951999451166) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 747687708499165220) (lf 1990819) (lf 1990819))) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 8264916043329066860560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044953874296242312) (lf 8265096203806836424750) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1908937) (lf 140746616209416) (lf 1908937) (lf 1908937))) (node (node (lf 6715326495144419672198) (lf 963877532305375248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322458773) (lf 8855247886883911794712) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 123158187999296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1108019665060905138) (lf 9445831925420820168724) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13355835527) (lf 17248821441) (lf 9445705833427346587684) (lf 13355835527)) (node (lf 11611185285) (lf 900827139535339566) (lf 11611185285) (lf 11611185285)) (node (lf 4094009373) (lf 7084324430306089467934) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 698140415546802196) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3440941) (lf 1171471) (lf 1171471)) (node (lf 24741897609229) (lf 14362001475) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504451858498) (lf 819749695282135084) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443613413) (lf 1044926383417786406) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 819734302119346192) (lf 106114751783085) (lf 106114751783085)) (node (lf 130856783528134) (lf 900818886621462580) (lf 130856783528134) (lf 130856783528134)) (node (lf 15906676909) (lf 101164465455116) (lf 15906676909) (lf 15906676909))) (node (node (lf 48932092846089) (lf 954852741401444376) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107859607) (lf 1080947480969445400) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 15033172044) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 9445705825730765193238) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 155653) (lf 2023543) (lf 118758262374436) (lf 155653)) (node (lf 84122774184073) (lf 10939990040) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 116558433779736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 123159664394326) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 1122313) (lf 3227907) (lf 9445624769733565399078) (lf 1122313)) (node (lf 99517413499013) (lf 1080971124630487086) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 8264916051025648255006) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 828747553519894548) (lf 14832803997) (lf 14832803997))) (node (node (lf 9961448974183116652550) (lf 3506479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 59927477723173) (lf 15033172035) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503794375) (lf 7822284272944942678060) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 882802294390292528) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321931657349) (lf 3514795) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686383) (lf 7822284257551779889168) (lf 16174686383) (lf 16174686383)) (node (lf 1071978770662473870) (lf 963869282075770932) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194347) (lf 129751768203276) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1335435) (lf 16577896665) (lf 118759067680816) (lf 1335435)) (node (lf 253979) (lf 1008895937198424092) (lf 253979) (lf 253979)) (node (lf 101717107974297) (lf 6715389547731715719196) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691760790363645214744) (lf 972862740790706184) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 10268778629) (lf 3195149) (lf 9445831951809099235396) (lf 10268778629)) (node (lf 15503515783) (lf 864791188510081078) (lf 15503515783) (lf 15503515783)) (node (lf 12819292335) (lf 7084369466302363254814) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 1098963531296833558) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11745353871) (lf 3359035) (lf 11745353871) (lf 11745353871)) (node (lf 6936768500368374268044) (lf 83572547584016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745223) (lf 116559775957036) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 1071964473856475204) (lf 15638257831) (lf 15638257831))) (node (node (lf 1237015) (lf 3195253) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 116557896908816) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 109963377180726) (lf 16309199059) (lf 16309199059)) (node (lf 7584194665) (lf 91268994875406) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 10000343173) (lf 15638143161) (lf 127556503011396) (lf 10000343173)) (node (lf 990895282651873420) (lf 963859941058854942) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1515673) (lf 8264952078723155656732) (lf 1515673) (lf 1515673)) (node (lf 15101272217) (lf 792718755963994124) (lf 15101272217) (lf 15101272217))) (node (node (lf 7453250302387237781643) (lf 3522841) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879620745) (lf 13087801408) (lf 11879620745) (lf 11879620745)) (node (lf 1153027620231151800) (lf 954849988058906654) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 15570526312) (lf 1990885) (lf 1990885))) (node (node (lf 97316511015049) (lf 3293509) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221931) (lf 7379409277394614468624) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668906183) (lf 900815588086579246) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 1099005862830047336) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118208171548823) (lf 734172510832263184) (lf 118208171548823) (lf 118208171548823)) (node (lf 64324987297813) (lf 7379472332187444281368) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 109964048269376) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445818464107210014896) (lf 96766955749396) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2617368583) (lf 2105473) (lf 130857722298476) (lf 2617368583)) (node (lf 319523) (lf 94568939356204) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 1008892084881031196) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 747682759824424974) (lf 1826971) (lf 1826971))) (node (node (lf 95118293049483) (lf 3260709) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154485291) (lf 622627) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 8855220876281263800364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 972867689868099620) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622097) (lf 783705505100316688) (lf 35737416622097) (lf 35737416622097)) (node (lf 7315497029) (lf 123156980039726) (lf 7315497029) (lf 7315497029)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819))) (node (node (lf 7896026205551422750854) (lf 10939924496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857884217955877012) (lf 100065759117336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 13422395464) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 108861718052886) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 548883) (lf 13798700558169410289718) (lf 135250937036836) (lf 548883)) (node (lf 101715094446217) (lf 774708756574732316) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 123155503644696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 96767426125872) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 9740205138888510980100) (lf 3326211) (lf 9445561724836340236336) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548461) (lf 7084333437505344225310) (lf 1548461) (lf 1548461)) (node (lf 6510338079) (lf 1044920335634071572) (lf 6510338079) (lf 6510338079))) (node (node (lf 87420906365063) (lf 3375413) (lf 87420906365063) (lf 87420906365063)) (node (lf 90673421184014633310388236) (lf 16107724912) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15503909063) (lf 105564659515436) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 1062946279485440048) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108257235077) (lf 3228009) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460909) (lf 900799095412162576) (lf 12953460909) (lf 12953460909)) (node (lf 7584096333) (lf 8265096207105371308084) (lf 7584096333) (lf 7584096333)) (node (lf 16175194287) (lf 140746884644876) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 7158066364012550996100) (lf 17249001657) (lf 135251742343216) (lf 7158066364012550996100)) (node (lf 1269899) (lf 13087506460) (lf 1269899) (lf 1269899)) (node (lf 12416639129) (lf 8264916049926136627228) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 1098963530357309448) (lf 14564384981) (lf 14564384981))) (node (node (lf 110511187435657) (lf 3293455) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322024707295297670) (lf 954863182198366262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 100066161770526) (lf 1581121) (lf 1581121)) (node (lf 140752589668568) (lf 11811553307) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 26939175854093) (lf 3506491) (lf 26939175854093) (lf 26939175854093)) (node (lf 8707709974640019669132) (lf 6715317483540607893520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028805) (lf 131952938975276) (lf 7047028805) (lf 7047028805)) (node (lf 16577781959) (lf 972886381565771846) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 131951059927056) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 1080963973643862070) (lf 16309182611) (lf 16309182611)) (node (lf 7584161841) (lf 127552879132686) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 11074117765) (lf 1108019664322756792) (lf 118760544075846) (lf 11074117765)) (node (lf 10551960965571011592206) (lf 10940039198) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499739) (lf 8264961085922410414108) (lf 499739) (lf 499739)) (node (lf 761931) (lf 891797947766325260) (lf 761931) (lf 761931))) (node (node (lf 42334217674763) (lf 3473693) (lf 42334217674763) (lf 42334217674763)) (node (lf 15637717129) (lf 963880284506996808) (lf 15637717129) (lf 15637717129)) (node (lf 565315) (lf 10603823134) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 15972917358) (lf 1990887) (lf 1990887))) (node (node (lf 792713258540826760) (lf 3227975) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403519221903) (lf 6420241635954756255760) (lf 131403519221903) (lf 131403519221903)) (node (lf 119310502109321) (lf 109962840309806) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145189) (lf 9445399573259522048008) (lf 16175145189) (lf 16175145189))) (node (node (lf 100615985488019) (lf 783715955024183312) (lf 100615985488019) (lf 100615985488019)) (node (lf 99517816152213) (lf 7379481339386699038744) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 1080969471202000960) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153054011597586608) (lf 127553281785876) (lf 1153054011597586608) (lf 1153054011597586608)))) (node (node (node (lf 4765048839) (lf 2105585) (lf 135255903092846) (lf 4765048839)) (node (lf 1466531) (lf 1080958479508570156) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 116558702215196) (lf 1400987) (lf 1400987)) (node (lf 999920077649821850) (lf 891797947900542990) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 95118293049477) (lf 3211559) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772000427) (lf 963886881576763476) (lf 15772000427) (lf 15772000427)) (node (lf 125907571875973) (lf 810742496027377708) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 1098968479434702884) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004497941) (lf 3424599) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 95667175669776) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939107644646129676) (lf 100067638165556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016382146554406048989228) (lf 9445831918823750402056) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 48929945346069) (lf 734173610880778264) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772698647) (lf 7896071238244798824472) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 123158724870216) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662549) (lf 140747555733526) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1204357) (lf 16577880247) (lf 107763280150566) (lf 1204357)) (node (lf 828746454143238280) (lf 810737553593761820) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813337) (lf 7084261378811794538524) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 10402988040) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 84122371432583) (lf 3514795) (lf 9445840948013237714992) (lf 84122371432583)) (node (lf 10847144912193109418018) (lf 107214463926324) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592303) (lf 95668115193886) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 738675561106538518) (lf 1827031) (lf 1827031))) (node (node (lf 10671497359) (lf 3506485) (lf 10671497359) (lf 10671497359)) (node (lf 130303739125925) (lf 6420151563962208682000) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 109962706092076) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 882806692436803640) (lf 7449927751) (lf 7449927751))) (node (node (lf 117110136348821) (lf 3244397) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607917) (lf 8855337954478412857360) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510157841) (lf 123157382692916) (lf 6510157841) (lf 6510157841)) (node (lf 1974385) (lf 8560081960708442816524) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2483101701) (lf 17248985305) (lf 127555697705016) (lf 2483101701)) (node (lf 10478164998020038606868) (lf 810734798842003486) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288703129) (lf 6715398554930970476572) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 698139315498287116) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 1138699) (lf 3195157) (lf 1138699) (lf 1138699)) (node (lf 15637733541) (lf 900825489529700416) (lf 15637733541) (lf 15637733541)) (node (lf 11806492703664705601592) (lf 8265006123018195828766) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 827459) (lf 12349038648) (lf 827459) (lf 827459))) (node (node (lf 3288473615) (lf 3440961) (lf 3288473615) (lf 3288473615)) (node (lf 26941189316623) (lf 8264843985735028801552) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 819750794793762862) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1098987171132375110) (lf 1908841) (lf 1908841))) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 7379400274593406222360) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 8265105215404137693238) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363565) (lf 6493992582353198022670) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 13221798021) (lf 17248985325) (lf 127557845188696) (lf 13221798021)) (node (lf 122606218043535) (lf 878297596391964716) (lf 122606218043535) (lf 122606218043535)) (node (lf 1007679) (lf 7822284264148849655836) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 1071941932861472780) (lf 680011) (lf 680011))) (node (node (lf 24740957888517) (lf 3408159) (lf 24740957888517) (lf 24740957888517)) (node (lf 15637880969) (lf 13423370312) (lf 15637880969) (lf 15637880969)) (node (lf 1614019) (lf 117658348077086) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 16509788278) (lf 1925315) (lf 1925315))) (node (node (lf 1204243) (lf 3375437) (lf 1204243) (lf 1204243)) (node (lf 8781442908838841073806) (lf 7379472327789397770256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044945627757707400) (lf 1080959575597350958) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145161) (lf 118756383326216) (lf 16175145161) (lf 16175145161))) (node (node (lf 118208171532423) (lf 79169937760272) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702591025301) (lf 810731500911099928) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 116561118134336) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662547) (lf 140747421515796) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13355786375) (lf 17248952513) (lf 140753998184566) (lf 13355786375)) (node (lf 10773348923200854310916) (lf 819750800632234030) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575901) (lf 6420241643651337650206) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 1071941932995690510) (lf 6510321693) (lf 6510321693))) (node (node (lf 774704907479523466) (lf 3326247) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8633859947400709554314) (lf 14227767363) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 98967589650476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 882796796832153638) (lf 15906709733) (lf 15906709733))) (node (node (lf 46731190509573) (lf 3391835) (lf 46731190509573) (lf 46731190509573)) (node (lf 11216124835161333678096) (lf 98965710602256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966907023) (lf 8265006135112823734324) (lf 14966907023) (lf 14966907023)) (node (lf 16175177957) (lf 90169349013516) (lf 16175177957) (lf 16175177957))) (node (node (lf 31337759285257) (lf 819744752580083736) (lf 31337759285257) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 109961363914776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 1080980466318344268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007269) (lf 9445525681745670045718) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1204359) (lf 135805189939383) (lf 130853024677926) (lf 1204359)) (node (lf 972878684850667656) (lf 864780749122306076) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1405158271937331224) (lf 8855148809891132719132) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 53332287332425) (lf 792718755695558664) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 110511187370119) (lf 3227913) (lf 8560181064089500958776) (lf 110511187370119)) (node (lf 11745419399) (lf 12080930868) (lf 11745419399) (lf 11745419399)) (node (lf 4228243487) (lf 7822230222052832739358) (lf 4228243487) (lf 4228243487)) (node (lf 8657838175) (lf 891797948437413910) (lf 8657838175) (lf 8657838175))) (node (node (lf 11745222795) (lf 3424567) (lf 11745222795) (lf 11745222795)) (node (lf 103915728511117) (lf 684626313297985552) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 1080958476085723180) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 891820488761327684) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230220957885309074) (lf 3342703) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16174686353) (lf 1080943082922934288) (lf 16174686353) (lf 16174686353)) (node (lf 1513271053890682896) (lf 7896071254737473241142) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 7584211049) (lf 81373390077966) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 2483200005) (lf 16443449529) (lf 135252279214136) (lf 2483200005)) (node (lf 121506572181645) (lf 900806791725080606) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622745) (lf 95667980976156) (lf 12416622745) (lf 12416622745)) (node (lf 119311307448473) (lf 10403020812) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 11476770955) (lf 3326231) (lf 11476770955) (lf 11476770955)) (node (lf 12416508041) (lf 1008913531800387648) (lf 12416508041) (lf 12416508041)) (node (lf 106115691389105) (lf 7822320294045380313118) (lf 106115691389105) (lf 106115691389105)) (node (lf 843843) (lf 13288824902) (lf 843843) (lf 843843))) (node (node (lf 3288473609) (lf 3547567) (lf 3288473609) (lf 3288473609)) (node (lf 34637770711055) (lf 6420178585559972954128) (lf 34637770711055) (lf 34637770711055)) (node (lf 57730333745161) (lf 864786791067549742) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621353597059760200) (lf 1071975468972752984) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615582834835) (lf 3178881) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638464533) (lf 8264852997332330070040) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 900825483691229248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347177) (lf 9445705821332718682126) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1543577607) (lf 140753864851644) (lf 140751984918616) (lf 1543577607)) (node (lf 999903581552459918) (lf 819749701120606252) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548467) (lf 7822320292945868685340) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 698140415144149006) (lf 1810635) (lf 1810635))) (node (node (lf 81000833945388945089052676) (lf 3522847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044936279761125512) (lf 123151745384515) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1613893) (lf 7084333445201925619756) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 792723704772952100) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12013707411) (lf 3244369) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 8855211853688846254096) (lf 1450033) (lf 1450033)) (node (lf 1925323) (lf 116559910174766) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 9445471630853560107016) (lf 7449976939) (lf 7449976939))) (node (node (lf 7895918115861830975622) (lf 1080943082922598416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 98966247473176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 131954281152576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 91269531746326) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208417415) (lf 3162371) (lf 6789194543922755797030) (lf 11208417415)) (node (lf 15369347237) (lf 95668450983982) (lf 15369347237) (lf 15369347237)) (node (lf 12953559221) (lf 7379472335485979164702) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 10403086356) (lf 15101305045) (lf 15101305045))) (node (node (lf 25840603766799) (lf 3457325) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941055082509) (lf 14362894422) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027664485213765386246) (lf 7896026213243641315372) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 1062940781927301158) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516071190675) (lf 3375457) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524526737) (lf 8264961079325340647440) (lf 97318524526737) (lf 97318524526737)) (node (lf 122059348295822) (lf 7822320306140008218676) (lf 122059348295822) (lf 122059348295822)) (node (lf 1080994218402152620) (lf 107761535320076) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330573011789929414664) (lf 954870333587488792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802102669479) (lf 10201169944) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 16107044940) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443416757) (lf 91270471270436) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 548869) (lf 1684411689229664342) (lf 127554355527716) (lf 548869)) (node (lf 101715094462613) (lf 10201096216) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 8265105198911463276568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 131955757547606) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 40133852274697) (lf 3260675) (lf 9445705834526858215462) (lf 40133852274697)) (node (lf 125906229502117) (lf 11678277678) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 8855211861385427648542) (lf 12685058205) (lf 12685058205)) (node (lf 1810589) (lf 882790749048438804) (lf 1810589) (lf 1810589))) (node (node (lf 87420906365067) (lf 3178801) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403915789) (lf 15033983072) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512007) (lf 7896071249239915102252) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 891809493645049904) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516339658901) (lf 3539297) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783057) (lf 8265006115321614434320) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510190665) (lf 1008905279020564532) (lf 6510190665) (lf 6510190665)) (node (lf 132507192090799) (lf 130851279847436) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1597579) (lf 16577896633) (lf 129754184122416) (lf 1597579)) (node (lf 1286299) (lf 1080953531236483100) (lf 1286299) (lf 1286299)) (node (lf 12416639157) (lf 7379472334386467536924) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210304249880) (lf 1044920334828765192) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 110511187370117) (lf 3244301) (lf 9445705852119044259910) (lf 110511187370117)) (node (lf 100617059360903) (lf 878307492667850806) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 819741998700740638) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095064) (lf 11007123492) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 6420178585566483398790) (lf 3391803) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486564) (lf 5829873768000938803216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166964745) (lf 8855401020266358947884) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 1098986071620747332) (lf 16577847527) (lf 16577847527))) (node (node (lf 17044108140563) (lf 3277173) (lf 17044108140563) (lf 17044108140563)) (node (lf 12282405043) (lf 8855401004873196158992) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 954863182198439990) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695729) (lf 96766553096206) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 11074084997) (lf 1153056760913527000) (lf 130855037943876) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 1008895937332641822) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516157) (lf 8855247889082935050268) (lf 516157) (lf 516157)) (node (lf 14564270233) (lf 792710508485935116) (lf 14564270233) (lf 14564270233))) (node (node (lf 1155085) (lf 3375389) (lf 1155085) (lf 1155085)) (node (lf 15637815461) (lf 109956263641123) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620231151792) (lf 963857187447865374) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876163) (lf 15838961772) (lf 1876163) (lf 1876163))) (node (node (lf 97316510998665) (lf 3342661) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403519221927) (lf 711647911062257680) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502125705) (lf 7896107279136445759534) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257865) (lf 1071986464089030764) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615582834823) (lf 711647910458277904) (lf 100615582834823) (lf 100615582834823)) (node (lf 93089501971846011145191444) (lf 774702703892070424) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 954868679756578880) (lf 119311307530437) (lf 119311307530437)) (node (lf 1085498367919587504) (lf 101165002326036) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 4764852231) (lf 70926084087873) (lf 135255768875116) (lf 4764852231)) (node (lf 1351843) (lf 107213927055404) (lf 1351843) (lf 1351843)) (node (lf 1564827) (lf 1080949679992700956) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 792718756098211854) (lf 1728715) (lf 1728715))) (node (node (lf 86321394720901) (lf 3309861) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020251147) (lf 1335372) (lf 3020251147) (lf 3020251147)) (node (lf 97926681115941660810297348) (lf 95669054717996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3539285) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 7895990169053459496976) (lf 62126769446959) (lf 62126769446959)) (node (lf 5167947789) (lf 131953073193006) (lf 5167947789) (lf 5167947789)) (node (lf 1071986469458493610) (lf 9445615746041636225032) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1253401) (lf 9664225296) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 7379562404179991855128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8855392028460266979400) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 118757322850326) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1684411688424226870) (lf 140748495257636) (lf 77978150488493595035746308)) (node (lf 119307280490633) (lf 878296495806578716) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 131951596797976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 698134917183275016) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9740205143286557491204) (lf 3350935) (lf 9445615768031868780592) (lf 9740205143286557491204)) (node (lf 1368103) (lf 819754092724666420) (lf 1368103) (lf 1368103)) (node (lf 1548445) (lf 783713201681711134) (lf 1548445) (lf 1548445)) (node (lf 6376054815) (lf 1071941933398343700) (lf 6376054815) (lf 6376054815))) (node (node (lf 96216999387271) (lf 3391797) (lf 96216999387271) (lf 96216999387271)) (node (lf 90673421238059478307651596) (lf 5756068777307456864272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430036103) (lf 900814488574951468) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 1071953478740197424) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136316053) (lf 3260777) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686289) (lf 7822320286348798918672) (lf 11879686289) (lf 11879686289)) (node (lf 6510190609) (lf 116560312827956) (lf 6510190609) (lf 6510190609)) (node (lf 16040943791) (lf 6494001588452941152268) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1089541) (lf 16577798361) (lf 140749300564016) (lf 1089541)) (node (lf 1286173) (lf 774708756708950046) (lf 1286173) (lf 1286173)) (node (lf 1515703) (lf 8855211860285916020764) (lf 1515703) (lf 1515703)) (node (lf 119311441764505) (lf 1107970729612066824) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13490069641) (lf 3408145) (lf 13490069641) (lf 13490069641)) (node (lf 11879637157) (lf 1008906383028650038) (lf 11879637157) (lf 11879637157)) (node (lf 70922862534705) (lf 864777994974527518) (lf 70922862534705) (lf 70922862534705)) (node (lf 140752589652184) (lf 11812429872) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1140973581) (lf 3350935) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488437388) (lf 7084252365015470014480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4899512329) (lf 8264952088618760306734) (lf 4899512329) (lf 4899512329)) (node (lf 16577781927) (lf 1044943975603830854) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650327059) (lf 3277175) (lf 30238650327059) (lf 30238650327059)) (node (lf 16308953267) (lf 5829873772398985314328) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 12214435894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8657969201) (lf 130851414065166) (lf 8657969201) (lf 8657969201)))) (node (node (node (lf 13221601413) (lf 1153056760108089528) (lf 127556637229126) (lf 13221601413)) (node (lf 10551960982613777399830) (lf 10603749406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007677) (lf 100066027552796) (lf 1007677) (lf 1007677)) (node (lf 1007709) (lf 972862741059141644) (lf 1007709) (lf 1007709))) (node (node (lf 24740957921293) (lf 3490077) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416589961) (lf 1008916280780783688) (lf 12416589961) (lf 12416589961)) (node (lf 581699) (lf 8855392005370522796062) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 16375570548) (lf 1892547) (lf 1892547))) (node (node (lf 96766755192972) (lf 3260743) (lf 96766755192972) (lf 96766755192972)) (node (lf 131403384938639) (lf 6641602564839673528336) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 954858784151928878) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 82472499068936) (lf 15638241481) (lf 15638241481))) (node (node (lf 118208171532435) (lf 810737552788455440) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322573461) (lf 783709903146827800) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 12885524544) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913395) (lf 130851816718356) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9597689991) (lf 2105569) (lf 140753461313646) (lf 9597689991)) (node (lf 1351717) (lf 11544059948) (lf 1351717) (lf 1351717)) (node (lf 855787295240175770) (lf 117658213859356) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 972862741193359374) (lf 1810525) (lf 1810525))) (node (node (lf 6346382602072256233604) (lf 3227943) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452171) (lf 1008922871206674499) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276696404162) (lf 7822230229749414133804) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 1107975678689460260) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 7822230214356251344912) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040681671) (lf 864790089602433076) (lf 16040681671) (lf 16040681671)) (node (lf 16175177963) (lf 78074720927756) (lf 16175177963) (lf 16175177963))) (node (node (lf 31337759301641) (lf 774708756306296856) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508519) (lf 105563317338136) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 131954818023496) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 6494001593950499291158) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1335429) (lf 16577781975) (lf 108862791794726) (lf 1335429)) (node (lf 972861642219094152) (lf 878300893853155356) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558553) (lf 711654508132024348) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348809) (lf 9127813128) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 9731907719) (lf 3547567) (lf 7305793459875714990136) (lf 9731907719)) (node (lf 10847144907794593103878) (lf 954862087988478004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592287) (lf 7084360459103108497438) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 747682760361295894) (lf 14967038111) (lf 14967038111))) (node (node (lf 11745239183) (lf 3522869) (lf 11745239183) (lf 11745239183)) (node (lf 130303739125901) (lf 6641512492847125954576) (lf 130303739125901) (lf 130303739125901)) (node (lf 4899528773) (lf 954857684640301100) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 891813891691561016) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283269) (lf 3162479) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030833297) (lf 109960827043856) (lf 132503030833297) (lf 132503030833297)) (node (lf 7583899665) (lf 131953475846196) (lf 7583899665) (lf 7583899665)) (node (lf 62129856946281) (lf 9076590794773249785868) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4630585349) (lf 17248985273) (lf 129754720993336) (lf 4630585349)) (node (lf 10478164998020038606860) (lf 819744752982736926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526453) (lf 783712102170083356) (lf 12953526453) (lf 12953526453)) (node (lf 14564384921) (lf 666609718919331852) (lf 14564384921) (lf 14564384921))) (node (node (lf 1006739467) (lf 3277077) (lf 1006739467) (lf 1006739467)) (node (lf 12416589991) (lf 105564055633984) (lf 12416589991) (lf 12416589991)) (node (lf 11806492703664705601584) (lf 8855301933377975222302) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 827427) (lf 13153894427) (lf 827427) (lf 827427))) (node (node (lf 26939175837705) (lf 3473729) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026184060967) (lf 8855139796094808195088) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047159881) (lf 7896026214343152943150) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960349040712) (lf 1107994370387132486) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579237) (lf 702645109854011416) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 117659958689846) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107185) (lf 6494001589552452780046) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 7231862348606289805445) (lf 17248985277) (lf 129756868477016) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 810742494416699427) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417835) (lf 8265006121918684200988) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 1098963530625744908) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42333143932933) (lf 3440927) (lf 42333143932933) (lf 42333143932933)) (node (lf 828759099600830600) (lf 116553870311491) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630403) (lf 8855446048566051340318) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 17181139072) (lf 1925283) (lf 1925283))) (node (node (lf 1543675923) (lf 3457357) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 774698305845559312) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262138234951729288) (lf 11677564974) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1974505) (lf 130851011411976) (lf 1974505) (lf 1974505))) (node (node (lf 118209782210711) (lf 107212048007184) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996881045) (lf 7822230218754297856024) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 117660629778496) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 9445525680646158417940) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10134610055) (lf 17248952545) (lf 9445525689442251440164) (lf 10134610055)) (node (lf 10773348927598900822020) (lf 864786796906020910) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094074925) (lf 6641602572536254922782) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1098963530759962638) (lf 6241820749) (lf 6241820749))) (node (node (lf 774704907278172292) (lf 3375405) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1417261) (lf 14228676692) (lf 1417261) (lf 1417261)) (node (lf 1026937276495052932) (lf 7084369473998944649260) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 891803996086911014) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801187861) (lf 3440987) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333661712) (lf 7084369458605781860368) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040648847) (lf 8855301945472603127860) (lf 16040648847) (lf 16040648847)) (node (lf 132507057823917) (lf 91268860657676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48929945329673) (lf 864780748853870616) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407855654) (lf 963853888912982040) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 14227767372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007253) (lf 7231952421693516349462) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 1335431) (lf 1112522164304265398) (lf 135251071254566) (lf 1335431)) (node (lf 972878684850651272) (lf 89620667269148) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1405158271937314840) (lf 86871887822876) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 53332287332377) (lf 828747552714588168) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 13490004103) (lf 3260681) (lf 9076897063737167347768) (lf 13490004103)) (node (lf 15503581351) (lf 12080144436) (lf 15503581351) (lf 15503581351)) (node (lf 12953575607) (lf 8264952079822667284510) (lf 12953575607) (lf 12953575607)) (node (lf 8657838173) (lf 972862741730230294) (lf 8657838173) (lf 8657838173))) (node (node (lf 96217938911367) (lf 3178809) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577741) (lf 7822104113566684741648) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286983) (lf 11543347244) (lf 5973286983) (lf 5973286983)) (node (lf 16040927463) (lf 972885282054144068) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230218758660702340) (lf 3375473) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607889) (lf 9664299024) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 8265006136212335362102) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 6493920524759159963662) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 4630683653) (lf 17248887001) (lf 140749837434936) (lf 4630683653)) (node (lf 846763051944411276) (lf 89620801486878) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526425) (lf 7379508363183486566428) (lf 12953526425) (lf 12953526425)) (node (lf 14564368537) (lf 9396248588) (lf 14564368537) (lf 14564368537))) (node (node (lf 13624254603) (lf 3408153) (lf 13624254603) (lf 13624254603)) (node (lf 15637880999) (lf 1080969474624847936) (lf 15637880999) (lf 15637880999)) (node (lf 141300197744817) (lf 8265042151815214858270) (lf 141300197744817) (lf 141300197744817)) (node (lf 942147) (lf 13288562758) (lf 942147) (lf 942147))) (node (node (lf 10035244958226898321416) (lf 3178821) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 61026049777679) (lf 6641539514444890226704) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125765) (lf 8265006131814288850990) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551800392) (lf 1153040260453589080) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 118207768879251) (lf 3211649) (lf 118207768879251) (lf 118207768879251)) (node (lf 64325255864357) (lf 86871619387416) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 7822320312737077985344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 82473304375316) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2617319431) (lf 140753864720572) (lf 130857453863016) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 864785697394393132) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548459) (lf 109961632350236) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 10403037198) (lf 1810587) (lf 1810587))) (node (node (lf 81000834017446539126980612) (lf 3178789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936280432230536) (lf 123158389325900) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 46734412161093) (lf 783720898263105580) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 828752501791981604) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 94567664025616) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663115) (lf 8855401021365870575662) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 9445480638052814864392) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551489900690) (lf 1080953530431176720) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857885867424759972) (lf 819738700165857304) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 954873077803089992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1675403390463279188) (lf 96767089967126) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 9076590809066900946982) (lf 13355901063)) (node (lf 12148056197) (lf 107214061273134) (lf 12148056197) (lf 12148056197)) (node (lf 12953559213) (lf 774706002426953758) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 9933119508) (lf 1843421) (lf 1843421))) (node (node (lf 25840603750411) (lf 3506477) (lf 25840603750411) (lf 25840603750411)) (node (lf 59926672416805) (lf 1080987068958376032) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736542807803314182) (lf 8264961094718503436332) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 1071947981182058534) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108257235091) (lf 3408225) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 100065222246416) (lf 132503030849709) (lf 132503030849709)) (node (lf 130855441318030) (lf 8855337974269622157364) (lf 130855441318030) (lf 130855441318030)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560988180) (lf 963877532842246168) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 100617327796375) (lf 7896161310237346398232) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 117661971955796) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547861) (lf 96768029491236) (lf 16443547861) (lf 16443547861)))))))
set_option maxRecDepth 524288 in
private def p35046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x483e358915ea41b24bc4d849a9936a26a2905c9410db9001600281b8a3071c6c8c140938ebe1df2048c0910002024a901c4d52405482638e915ea40f232446a516785e211ba4a0c55d0ecd203e8b389409017203c35d880aa407014c901520584ca1c7414c52038a9613d28b6c26503de0fb48b68090a4030cd414b51ff914647f6497895322f947ee02580f8a3f3133c38c85e90a0147de4c8873c91e30fb41e0914311e147d600880210e02173c27a431d8e220fb4478916123d90c4e18e831308dd47ce4bd88f2a3d325448f48736a3e31b4c3c951ef863e03ca8f6c6e10e7947ae8f3873ca3d325ec4c851e7a29e26228f2c337052d455e26686ef0b66139a306c4d70a86455a305c60b0cc218328f1c5a30c1147863e987010db9477e2da84e6a2b31c042e79158a193135486451dd87e623c22f7c7190bde14028edd1b900c226448ecc08f114325ec450440d8e5a01d4289440b8816118c20651d7808605048cd514784c6451a478c26511e147560f081df002a045405951d384ca0fbc14c91610e7d474647788ab935a22aa8e7c5ff0a25473600a801103b5472e132829722d6023a478c71100d20a6245dc26502ae07ac1f68299037223c41f3c99b1175065e13f819707c70f9c22e83e2a3931a542818604a38f062434285de83c71a4435541df83c600740ef51c5892e1a3489c51c3a3863f2c81981eb1fcd470e8e18fc703e63efa8e1c1f903da3f828e0c15b033146fe32091bd90ee1ab247ec9a311f946ee2c1857b0186049a8dcc70f0e7946de1728342a36b1c1414645cb8b9619b28d9c75f0f2546c643786aca35f046c01642ad894e12a415651ad894a10128d5c6c10d861e4a8d4c0d318c9264e4978992a34f1c44036873d10ff21fc4c4427584c600e41838274a34b056c0cf51a3832a0f828d0c6990cd9467e05d8126a33b1a54336519b817603ca8ccc269232f1cbc15651958cb219742bd5193871a1abe22084c884b71a6412d46ad8d5e1964356491d936624728c8c4d50e0213dc34285d90975463e193832f05d603c212ec4a904b92f5e2db8bd6848b089c122518d888213028c5c0bb01e14626116822701e1461e2d287da934b26dc4d2518584d60bac016515f80c2457a8c1c3ef0531460625084c0a2ff226443fc87f129213fa8bec71d09ff133c27f517b86961e4a8bcc6650af945de267806d0a0145d63f3917391ca269e4cd89a6a2e30e9c237516f84d21cac36e516d853245ae8628898a2d30234470c8e122cf26dc44d498d931a242e4d6890aa2cb1cec8b1c29722c343144c44907936a241a8afc4cf09fe4576046915b929226d444c49639366258a8acc4d50a9a455e02484f48fb31b743ec866c89671254259515588ea12d2272c4cd09c9454e26784faa2a3237c8a7c9b512912c861318274963301c40594b1196422c640d98b10a29b1334372852d09c9452e45388e2a2931a4435347d58faa19b28a3c3bd0dce00f413b51458dca14c439e5143883623ac4da891e81830ba40608126a283200c42f40f982b6066a07ac0f5002603e289fc4a7219544e689c86a2a27b089424d81a9049d44ee3ff87f10db944e625b91379306261449c51358452096a899c6830fee218a2fac5f50997224446b41a390be21843e986fb0db906760ce801503451326265845b0991220e02984f09103003c4418880a1db0dec87648c193662302898c79f0e161cfa897c6e704e917562fe85128b9317242ea866ca25b0ebc237512ba23e24824b8c9b51311222644489710c49248e4cd8922a253135413380550059449e37e84eea24b448c39e48b5936e22d24cbc9b5132d39d673a866ca247447c4c551218e0a0154279494592f6251288fc9b711c144760ae846e91d301441ed819e911f223c47440c5845a031288dc99b12e1443613d802c91a7443446951198dfe1df288bc269055944560b081daa227056c0ed511185d20de41ab510f8916090a886c9bb12f9442e0c98183005944260bf818d0059090e342824284bb1a64114812504b9441e13487310559441624084c6914f26b445351038906131a87ec6472161265611390fc916f266c45b4917935a265244bc897122d44064db894092d326ec4b450ff919225fa47cc9b911f125be4c2896e912322444b650ef844e43ba87ec481048943ee1c084c2a1f325144bd88e6a1ef1d6c2ad50f5922226cc46550ef8d0e43ba879c4410eb6213a878c941136e262a877c48f048926861c090ea9127224c4d050ed88fe1302875c43f098143a621a90b8a1cf11a41ad50e584d609b423750e385d20caa86bd0d7172a0dac68950d189264342870c933119326e446450df84f21214192490f9372243a86ec4d909b619b286dc3a721b30ba4242846ea1af0db41b88b54a1ab121c0c384baa1a709141208487033d43461d283f8a19f10b410e50cd831e087a865c2290386096a864c70109e9431e46f90c5936a23aa49dc8971275240e4d18902920326ec48050c382b600b2860c22904b942fe2d185dea17b24c485dc9bb11a5236e4c288daa17311f426050b7890a0c9a467c49508ea088c1af84b7019e24e411b8895912a233a457c8c9137222ba121c2270312090a25dc227048512e625d8447097142d6111867508ea08d2859c2250d1a125c12750b18162087a857c417092612e2856c55d0af5) (ReplayFast.packedGroup 6 0x251c4478276a57716d427352b9a4fa237a95bc5310de62c8487c84e6968b2e4458d81ab16894ad61af8b129113175c2f58889129d4ace38892b1a28e1b9c89252afa23e09da956c699226922de45b88e4a5570104373873b1316447c59092a985ee475a953c95113224a96388927a9293010427382770b6225228b0c71122c14a6e1fd929b220d4a8e443891b07f14a8602f924491eb1c74036833711e94a7e1a7929d8e56445a94dc29b024a077a930d261246906d60ab81eb0369175e03585d6862f0c5c05ec7630179256601d856712b14a6647e8926a4531a8c495897e92b3166c4ad89592202453c914494d80ce484419c894ca52f0e9c1ee5295875e461a949c2f10db94a4633086670b014a3e332866b0af94a362ec84f6a517253c4b9880a817b02f417a4943a46a159c4a15289a1e21cda943d27f24ad45362b2914c9287250c2cd5285919242d2941c45f0489486e034921aa2c349043d691608e8349043d690c50e814a0627f879d23d149fe4c4927da29e45f28f5c70f09fe1b948f5527b8dca1cf293cc6e30e7948d601d9234a4ef1bbc27352758ba213d2442c885020949ce02486f909e549c624084baa4df128c12b526d894e095a935c3ed23f922ae35884e4910b22ac442494392ba250a3a0c9890e7f1d04358873ea1931764864526980ea44ba933cee30cd9499634c8258a4c7159c2725229a4521392930d0f124ad45868b09256a4bf495c372803f13164404273524180ca490292ec711052d495e372873aa4731ca428952358ace4532912c8510fa6213a8f9c067239523d647a917ca3c31bf427951df8ea220bc41c87db0db9476e33086670af947562528406a3a7038401651cba2fa1c7419a88f592a623d414b51658e62144a897c7230a25434e07f888082c743740b1458389aa160a868c54324ad26ee03b91d493731c448e949b780be472a4dac52923b526ce11390d2935f1c448b249ad8dc248d24d1c06d23e5266e2929238930b016c920498380be480235bc0690d6d25ee26a91e08bdf01b42f7497980da48923ddc7bb22f5098e131912e846b088c11a424b844a092a128c22504a109ce131827284e3098c138427784c609da11bc223046d08e611182388463088c1184233844608ca271c4cd09c525d620990d0849f0894127424d844a0932149c265052514062678500852f099414b429584ca0a5249ec53123bd237649e88dc91a324f446848c5927a2312497c9851305230e4c288c2911b24bc44648a3925e228a445c97b111525464bd8950915b25ec45649579346255a458c9a3116124464d98910925726e449548879372221a496c9bb125924664dd891892e7266c4d7495d935a2572452c9b7114921f64da887c8caf25e432b492d92e6195a495c9750cad11664968458925324a422c492792561162443c92708b1003e443800e910b2214007487d90fa003a445c88b001d2236446800ea43f089c90f521180ce4842902c06d24090ab613482aca36b099c8da42758dda09d28bec06d22f9220e26a8882a1db1284876512789aa449a0b2c22b02c90bd613582f4847f089c11f4241844e0902123c227048d0a36133828c89e3135427844f789aa13da289c4d70a250ece13683b28b5f136c2d742598452096212fc22904bd095e114825689e7135427944ef89aa13ba917c72d245d441e0409106a2431354890525b88d2119420344fb8e1e133c8f584faa41b06ec016432f8a62483214cc71104ca493414c43298652117c19752598cba160292bc04909ae1c0427951df807e477a206c54709ae17f42065255809215424b8c6590cba15f2475c70f11d625c48dc52198dfa486286dc4a521b525261da819e91eb24bc47a48eb84ca133c4758949053214041f485e703c1458e1329131066e458a8b2c265066e1e7c8b25253a2c21cea928c75f2159493e256841ea41b00fc8a290f123bd22f690688bca49b458439e4961937225828efc4cd0dca477a8f2c05f0e7a48dc92247d5a1c212c22ebc4cf23c9058e3ea866d02c616ba2e5c5d70b95139e26684e6a497099414c521b84ca1c4490d517f8e1e45fa924c12b0119465e03e82690806465a923c70f09fd491601981f7011d490e08e802ca3cb17ac280497784ca47924b6c5f10cae25b44d98976a4831c44900523f817e19b291ec6e50e161e7c39d523b826e023291cc6e32371264e45189930e7548de4c988a2a46b1e9c39d5233a2d602228e7c07f239d48c62ba866ca45f135c03f86030a2522ee03488ba8b07014c279457f8afe198c2c1522d87de450c8c148a9936a22a24ccc9ad1331241e4838372a4071be42e89202924b26ec4928458a403099490051f38bd647ca915c6f50ebe1ecc3be52298d6213fa27ec4cf09f947ce26791f2a44f12241ee51f38e3a47cc912c3ed2409488e1078045016548863ad80b2a3fb01b48fe9204a3a3474408245e59036102a2f0c5e10cb617928fed1fd11e913d626a84f4a3e747cc280494d820a22ac4a6521f8d0a090290ec6670cc61812483c90711d522e64da88b88d6f1adc358921b87da0a6290cc4d5009e13ca8ffd1ff011d460e1329182a42f0f540ce425b84b6467a8e7c72309ae15148e752158d9e1b4401645ef899e0fcc2f7920523e747cc4a8521389ae1bd4027854109e5175626b87210a8a1752908c71509fd)) (q (ReplayFast.packedGroup 6 0x1c3c39d898b1322440445084e7011e16c40f381f5033638d2a24ce551ca61b84230846d065639141158467045a390c1a9833714aa0bfc7208267225200b472584d71c9a01b428d89ae94ab08ac1168a5514a600b2a23c2ff1c8109360d5824ca2831a0c2449140a88b036c11b5443853610b416f5441831e10e410d42838eb20b6c133802d05061b72a1fc6fd0df6176aa1ec86d091e1a1ca0788610fd650b2a1dc91d12691d963b2866ca87309ac1348350a86f19d49ac5435a1de012c9f65433839e0754016543187b64ffaa17c2ef06ad50b63ba876f0db91fce3f988010db950ae253869703ae44d2a14c4a70386095aa13c697038a0962a12c697038a44d2a11c4a703a6095aa10c6752831507e33a941921fe1a8aa0ec7450a121542a0dc6670cc61822469c2510623234c351430d8622112c1865415870a5052a0cc47b019e08daa0bc68d1971505614d8354a827031c07d814ea8230e0c0a8540f891e217aa06c5a10c2a16fa9dfc687277d4ece055839d27654fb634393eca81711141c193faa813061c1f154078cb219749da540588b6117c9fa53f388e60d7c9f9538788be116c14e9386a8071a1c247886d10bd5006343848f10da21829ffc70305194ff634390d4a7f70a7416b4655885a0a8416b43598caa158c2de435586b211941aa53f98d2a06fc31b8608a7ef062490f53db890e4f6a9fac1170f1a0e2c1ab53f385ca0c3a9f8c29b08154fbe0e4821ca7db123c25d53a78cfe4e9a9f5c43f27994fa62d58164a7cf110c9f2c8710989268625089a0a79f110c9e753e3890621829f0c65b0c114f7e1b182e50ed6036c18753dd8abe03129edc187047d4f0e25093c2a3e31b348f853d985f20f1a9ebc3fb00fa444a9eac7f907bd4f4e21b84c4a7a311241fa534788824d1a46dc8db12094f3e24084c4a79b21d41cd84c8a7971c0c37f8862a7930e0426353c789420e2426353c58fee217a9a9c48310e24d4a9e1c38721d14f061728363061d4efe2478860a77b21bc35453bb8d024e9a47dc30f0792244447d53ad91f2243c9d653b9891e090a9dbc0c721dd4ed63c681170b014ece222875705c14ec60b385bca75f04443c485110afd4eb6187845707914eae3fc885e81271bec04953998abe4e629d4c2a723591dc63bb87710db94e9e43b81e2a74b1a043229148a7470e4c9d0c44327014e7e08b8350898310a4260539d90e211fc9c19370a73703a4071802ca733042c0625397871e09e416b53958ac616ea9c9c6fd09e94e461508404a71f063c2ef538d923a235a9c5c78d06a54e262d38164a70f043c1a8538591a2259a9b5c68126d54e0e8778687063e21829c0c87109914dfe0c383e0a6fb09e49bc937b90aa0c9a9bcc27907bd4d4623f837b26a14dde2d18606a6eb03ac877537390f24dc622184c8a6df063c1f0536d80f200b243dc87b26d719149b4c6910d514d9e43d93658d224d8e33f86aaa6c31de4430535d893e4d729afc49f09064d7621584c4a6b7120c9a9535982da08d29abc469064d4d560ca84baa6a70e1c9a8c4a1098d4d3e1d28924a69b11dc33b80db02ee08e29a5c6390cfa1aa29a4c43f268f0e64264534582260d5a9a1c0eb04894d0646488bea67f177c99ec5db00a6478285cc49f084242e28adc29b06a1140602f85270e3a023c8ad8500a6771bcc96952698a9249a299cc781077e44aa99bc05b0262022299ac1f525a22384048533380821e0487c9156a663012c0d08227047a19b22c1c6f90b05430e03b90c2a65f04f4048532d8e3a0a5a995d2d3026e45a2994c8a101214c9e0ae83b2a64b01e494f53238dce00d444d8899223e4314131827724ba11dc1728902a64300d409b916926154c7e09c809092071c4402f925d24960e9424c83431206249a98ec7110dce1eb439d52778b7249da98dc12922bd4c664508991262f1c4439e53158e224512989c1af11010cf637380350e22016c44d8899223e43141318277130a497492583a508ee0cec19e892511ee0c3a869c0330a664aea0dac8991172431444d8265259a0fb40ab86bd0526434c0da4271877a09c297cc70525f14c4637883c501124c3e470827692931bcc4a447d78fae0eca20fc4af083d25b634585a112d949d629f9274a61b00cc0fa89b4a6171b9c96953098e0a015427b5307811a4afe45092bea60b1c3c294803526071b9c2fd530185ea11ba97fc037011d4bf6373870b0f3e4b0496952498062016c92452fb8bfe14fc8b252f980aa13d24c9c0310e1604e43ce85fb932602322fcc5fb0bf219b245bc8b704ed47de45091f6a5ef174444152818e164a0297ac6f325754bce3798b2125e30bdc8cd50c980a64322977c6f125a54bae37c92daa46315c491849778e2e25da3c1c59b12ba22723c0c3bf25d51ae63c086b90f054bb637984e4a5d71bc413b52638de6498a974c715006204e48af52e7874e1022972c277225744ac20d48b7916e05e2971c15b22694b8638b8296a5bf1c5c02f8133067e4b76046916b052d4b6e2a084f2a5b31eb4290873a9633082c58c52d79172237a96ad28909c94b4e01c82fd16414b4601f92cf877a09da966c06907da492a965d2af13154b261d384a5081126361b9898d0e7d4b1e32c8608a58b063c85f52c3837e0592960d11f13161cea95fc9910e7d46762d1919ca57b010437992bb077a) (ReplayFast.packedGroup 6 0x15e757822b045a015c1978e0f1c4244a44c68e18865f3ae4757822b044e08b4894832f1c821b9c01a946b1316264488f88a104ee4cbc1da81e703e207dc71c8e351d4b014c8e0432f931a04dc116822b22520cbc533c031045608a498f808d03ce07ec0f8805f1dbe3a545338eda9c5f448ca25498da616447ca3643d59cb23bbc99092fd00c2016c7a48f370aee39e202bceaf00ae0cbe450899128d5015e197946500ae4404a364057806e1b9426e893d09ce455c2d88eb307aa04dc98f808d03ce015c02f82271e02485c741405787aa04dc0468061263e07c40f3822b045a09a4158898d1d12015ca33498d844e08a44c643d5844e38d472b83d5033a079c103808f00ba38e24c6d3d7033a0f5475243fd8456089c028819a865f51947078e1f065e1c24385870d0e2238ac7178e1b07fa445c99282b10662384470c812d05fa1eb44c6432f80761b9411582270e7a0cbc4c58e132202447c2739157267616c47168e1907aa01440d054658dca08ac11394690e7a0cbc4c589912202447c45094651c1e384c01d933b09ce455c70c85b11c5a01441ed81a0a8d351a4a36c98b28d71eb439f54698e221c3c115822d2202447c49e87ad0e7e264445094651c1e388c70d8e13267609a470c805128cf135c016546583f64cbaa30c75f22dd516679b8f3910423cd2a2ac22b045217fc0ee54518dca1b9c78280551db9512e386873ca8930184a23c1fb011d48561df83ef1519472e115822d24293d1e00b801908d619a43af91de9e83118432f8839107e217a798c7970e710a0e1418eae9dfb04ec2b38b5685070a0c7634e7580ba07a4044479b88c2089c2358c291a2e05dc3cd8ced1ca710e41ee479b8f3630a2141c46108da0cac1418efd1c2a394c0248eb9060215ac051813b16ad394e0178e0f0092011c0228e4b1cea39047988e511ca6513c41c8e351c96197c3348e4f0bba16d468b4e539c6a390472584610cbe11ac3348e5707ca178c7294f3184c6239c4a2914c9dfb3bf471e4f239072395a786c53b0aee3cba77ec13706020214230846d065615a40a98b569dd3148c29c8f2c9ce71394407808c9ca716e41e28cee9213447c4844e299c5201540248e189c5338840238ee0950b0fec8e64a7f8a5e392a53dc22b0452079c0fa81e91dbe3a54533c3fb03b5298e34688d2942748dc0464a0f80be25da4e5c339025a0dca3cdc16f178d1b6e880914c85071184236832b0456119c11682831396099c137912914c600b426b86db141e0c04a258e551c963934721944906a61e6c19b8e51150a0b343ac8e0f0a3a29ea507c4d708da089c2338e531e8e3c8c7988a0f06a63bf419b8a7f01b6284a507c71500760acc15a8e291e8204dc28e8061011a1e7c91b92568db73b1c230846d065608b411589cb28ae099c0168a6304de0a0c233944b06a61b6c78649cb85061184236832b0456119c1168a671cea515c739835304d200b426a944f1cea089c5078e531dd2034406b89ca9ce739d4a2b822b045a08a452a8f0d0db63d1c7748337067200e477e8e7304d2049c016812913953c3652a822b045a394c72a83371c8609a401684d5289d39d673a94471ca539d617e83011dd1387670e8339066a3bfa70ec66b0cca197c3348e65066e39d2533c46108da0cac7868a671c890a0e230846d06560a0c7868e4514c6299e76e83070db5298e7228f0d08c211b4195822b044e08b41339129005a3c1426b856b0dd600ec7838a671442033c4eb8a631592139405789471c3a228ca2a4a638a36147478582cd1c390a0e230846d065608ac233822d14c65144141835128b2099c894802d09ae51847218e331c96393403291cb0a36147472882cd1c1d5186180946514a95166233846108da0cac531828306a25144115822d28c20c04a2c8a55005a1354a32d4570ad6518e77a83351cd551867218e331c820cd417f8a54a8b35144180846108da0caca28828314c61b2433586650afa515ca2c944e85075144230846d0656298c14183010db715a4a2b4283845608b411487a928c2390417f9457289e135401686db0d921b4436b8a6d09e61e3414180af024d51862bb8e4d045608b41148267225200b4725944f0a2e2b8c564878d0eb2049ca2fc0af0aa9517605787590aa9516e24b84b4a8af08ac1168a6514ce00b2a28c46108da0cac531822b045a3bf4a28802d04ce1b24a2b8f2328b23cc438e8e5304ce3ba417e8227141a00e43648a6509e6034428a89c922be02bc714545989e6150c2a082daa8af1184236832b04ce3ba472982fd0ace2992a28c46108da0cac5318e5309aa3c8ca288ee905fa159c53354519dfa135c798871d09aa3c8c01d94511e820b3471481370a3a457aa28cefd09ae3cc4036871d09aa3c8c28d86e528a2254427f54518e3a264496c4a63845608b4134802d09aa135ca288e531e463cc401d8a631dd20acc15a8e291e8204dc29a944d8e1e457a531c4d51e4600ec11382fd14ce283c06889cb93963d0426a8f230de600ec26b8f31058238a428e944c9397272c26b8f3109aa3c8c28d826314c6239c05788a11c525156030808ca8a35144a255453a582098aa28c4d505fe299ca27c5690aca392aa26c0612655512e26b84d528960c042b48a66a89708ac1138e4b1c9a390437582b105660ad47248e0f1ca200dc29a80610f4e))) (q (q (ReplayFast.packedGroup 6 0x3abc2308467098622347108e1f1c62159c2578dce911b199433585810e6204f43de899d222e045c2978f151e5612bc5c547bd8a7214bc78f478394fe383a20ec75b06ee3abc141846108ce10747078e2b1c42387c3d185671bc61ef471884c3095e36f220ec59d056a3abc2ce916506ee11b42308325083a473c71e87831e6e3b7c0fd8ee48f074cbc44d911f1d724cec753441d827a199433585810f0638f417e841c8f07119c2358b55022e441c40d8408883b04f47758edf1d2a3b843d181ef0ace1e0c9974377850608b411584d70b3a09a40168eaf0cd611b423082270cca11ac894854100a60c942c08377027a22345e082bf07ba1074917821b1c262f1417e8ee514ce3bac740889d0f4629ec4ae8bb501b6166a20ec46108d60f748b286650cd218244f1910707d2072c7098bc505fa3b945338e811dbe227c53d8923179a0d7c20e4bc5844e309c6758bc502da38a674581fb1d09384e230846b07ba390471a8e4903ea0ef45e94bc18a822114398899d222e278e08b8b96911b3abc141859d08c211b4116822b22520c941bb813d09ae09a40168053005e22347208e350a72393c8e78e3900ba07a49888f22911b199433585810a824594116822b09ae09a40168053225211842358539111a441c15f83dd133a3b947458f1905fa07d41de8bc10396086a4cec46708d617548e78408911b15048b2822d045644a408b888d1dd63a8c79e82fd0c6e2c4a446c331045a08ac26b8269005a014c894802f044e1e8c70982fd1dca3a048e78e9500ba055c4f386b91672278c4ce80c91119384e3ab8b5c86ef08b411584d704d200b4029912909ba00bc7078e2b1c5204ec3d182fd1c26118423582bf1c3e0f7413883bd11c633cc48587bd06ee12bc7185233864a1df28a5c6f508d619a43af86dd107620c43ed49d9811a45ac4bb459d89ae16744ec4ea39e7a480c8e78e8f03d23a8a2cec66b08da1994233822d0452452c1a9859d0b01477e02f923312ed452e14186f508da08ac230822d0ebe1ecc3be832504f6099c01651318fd61f6c414885e9e734cec87c92629e6f0bf468a49d980ae3abc115822d1ca2389c77d89d91e4244a416d49d99e6e3d0c02f81370062159c297808d1136226488090c509ca1ac44c189d89e6f017c09b8031045608b43d1833712ee23bc479890b11420dcc04682fd0a5e3b9c8948f20842308ac113805107a608440cc432f9c863bfc77b832f1cc92e2601880371c952d865b08e1116a60d8c5c44e1186be0d9c5ae4b61969a2dac1b68b609c171c548af4ba7a296037a553c42707c1284e420883b10bd276e01a80311c8127662bb8e7093970144a18494393b6184c4ec453384ce1184233846b0cd2272c28e85331e5e3cb438f82b5059620fc41791df1dee3c5c20384c31e72250c79b49cb84ce1184233846b0cd23c7479085270e3e0ad478f82cb107e20bc8ef8ef51e2a101c2618f2b1e52250e1f784af154d015e14189430ebe015c28a8eaf08da08ac230846b0cd208b44b684d50dfa44a419289cb1c1e386417e85210a6e04ec7118e250e5215dc91c814d0bfa272436e84ef0fe21f6a4e5c53b00ad250e02b822b045a250c894896d8a7614b4710494380ae3abc11682290a76383c7158e190f3e0bf4985813b11c6242c4e583731c220cc42cec153024d0f562e784ee80af44c47578e1500ae0a0c110813d1286382c72787ad14264c1427c8e410dce00d4a32889b113a2284880895d13221cec385870d1caa0f542fe92390a7e15dc725859d0b36053427386710ac625b45d349439d5e385494f89430f5a51ca4a1c22d04564a7c14186ff04ce44c426b802d12861d7c13d877c928708b4115929f22523abc89880570e6a1eb44a18f1f0ab6159c6f149439d5e385409e929f0f5a250a97ed4551d354a7e7578e15027a015ca25929f1d4e51aca3751319d5e385402b82830f2a04f4a338031226251cca26929f8e6a19ac332865f0cd2499c99092fd00be016c02e8f331dee39b474e929f28ef0fec17054759e3a485c7705473806204f439a822b045a44a42aa9473289a3c72a39c2670456089c11692350ace49844a38ac918b61c3c451802d04fe4c7c0288d7b02da3a22898ce1505063abc02b94670e6a08ac113865f0cd208b426b913128de3b941339129005a3c7c2ad8051246a159c2ee8e8b128e316c6ef816f11464c7aa37d32125fa016c79e85771cdd44c61418eaf00ae3854a33946b22623a9aa34c0c910f944c61418eaf1c2a015ca3394690f2a04f44a1d46b09ae08ac1168267225200b402889431e4a3a1c89880311316264488088a1263e39d40f3945528dd51c64c59101246951a63ca813d257e51a2a37c22b045a3a5489492351d3551a6018931f249202340f3805d28aa51a2a35d30b26424bf4473805b00ba228498f81e728aa3a8ca34c5771cb9519e09e87951c9e284c9828e41006a519445089910f2a1cfaa32d32f011a079c02e9464a60b284c26b822b045a099c37f9129005a392c01780511c6a4c149978e7503ce5196a2a8e38a60b226c4509101132249dc91e92571cae395438687110ebe396472187d322dd284e115822d1c9a4c1438780612252392c01b8a1324ad512e018944ca60b3904726921780c24c127a4c08d00c23af2759c66b0cca15ea4c6c06d135d0cbe05b812d1299) (ReplayFast.packedGroup 6 0x46225a6c227045a03da598c22b045a09a4040802c958f1bcc0208a7fa2d22c824adc7170f3a21f6296926081bf08ac11680de835f01d4024895b0a861b24279410384ca22a486282970526040c35e81af10f9299e29d87112605295619a8b649427148c78649e38dc21cea4d6d0bd0969264e78585291e0d257629d86e71325251647e89368c37186c0d58e9e927f19ac332858092134c2c483c90906e522b691b89ac9157148c974488f866e241c4bb459b8a4e268a141c1f10bd614020b5c0091d5e38f409681371cbe01bc70a40a380821bcc447933a801300240b5826912b63abc236822b08c2089c235822d1c7a04ec16082bd05660c942cd84d7005a011405180a9014a0f7449f88ab0a5a0a0c7438b29162605b45a748ab9e423b9c17e8efc8b37166c7908ee71e5e159c01d82fd0de62c8428b888fa1f213922cdc66b0cca197c33487ad0b3622ac91a9261128e1c3c447930b24cd22ae78e8ee10e1e229698586e72581166e290852d1e39138e01684d70af90dde26b857a8507166c725416b80123abc236846108ce08b411484e3064a05ac455828306a6049c0948377114a38f21bbc95d14a90a0e0b58377050522ae0b58eaf06ee0a0c2ceceab066e3b2a141c5771d7905ae230846d09c60c940048eaf0506119c1a8859d02d6387445588ad05fa256498588e7128a278c91a946293c704ec37e804912b6272405784f292b339c419a8efa915b3b6c19a8e6291571d7c3d9871f0f2505ae757859d0276119c236835108c2138c19282830cd6089c332816b0da21b5c5298a1105fa032476d8e6300ca160408288ad11e61bbc76d92411dcd05ae757859d0276119c236835106ee1184271832500120a0c115822d12b625640b5802d1156257417e8ee10a5a3b9a4aec0a3169922ae33586651155256e115822d09aa012401649599d5e167409d846d06ee11842718325001208ac113822d02d6256401648aba45616022cec46d06ee1184271832500123abc141866b045619941168e4d1c8638cc26b8581115600b40248e4b0b3a48ac8b08e509157119c23683511d5e390c7198135066a053c4e646ef8f661e4a2cece4b245614b4728437786ee13e4230846d09c60c940048eaf050638f4759859d0dde22ac29085171e4122ae09d82271156256605480a3127f2e3459880db16a922ae09d822b045a22ac01646ef827608ac1168049005a1bbc455c8ab1d4e0bf405789c891572984452c2fd1d4d1bbe230846b0a2a148428f93931dce3cec2e785d105fa3d1474683e5078a29622cec28308c211b42718325245514ce93f931c86ef118423684e3064a3abc14184d50d8e1b543be879506ee392c72185170e3a23d472a922b250e39421bbc5330daa118423684e3064a0a0c363877d0012119c9c583768b370bf4770437789aa08b411481271d72159c28b83768a6719ac27c917889c708b411582670012011c016816b1d5e38f4116822b04ce011c01691291d7204ec2b3851713ae0dde0578ac882d7135c75e40df84ce011c016405788da119c1168229024e15dc1a9400985063abc02b837702d619ac236822b08c21994116800901be04f4271857b0ebe48ac19291290a660ad42cd85671e3a482477a459b9c9a482472144e3845608b44ed91291711037e0048eaf00ae0ddc0b582830cd611b411584610cca08b470785671c4244a419284e280130a0c757805706ee05ac115822d0b3a383c711813b115638648948e210076145c759922b05ee00243d78e3110aa38b437784e5127e453c8be82b51c35002628b803b0b3625644ad8009114a037a455c3770cd619942bd846108da09bc1928eaf0506015c1bb922b02d52236230865f14260b5a2ceceaf00ae0ddc0b5859d0f373d04774459d9d5e04f402b837702d616747268061045608b43cd8e4122522e24725808d1136440490784e48f37018414186f51d5e00d4046889b11322274880914f12ba4bb47258ac71caa1d7c533917d1c851676757805706ee05ac141846d08c200c4455826f0b3a0c943cd8f1d24564ba4792479b93c63abc455846108da09bc192813d06ee515c687805309d61e6c744803100c22232455ceaf00ae0ddc0b582830cd611b423086650cbe19a4455832524ce4ba453f48ab80623abc09e805706ee05ac115822d225222ac78e82b505963bdc78b805f011a226c44c889d220243144ae84e523061bbca2c87af0b3522ae0188eaf027a01848ae8061045a08ac89480311d5e04f402b837702d6023444d9101056a45f427f88ab1de92b1e3d1859a93c73abc141805706ee278c0b54a7fa4563baa533c4d508c2197c2358669226245ba4f1c2f70cd61994271d22b0af505ae1158227045a39447138f2f006204f429184cf00c2278c53382fd1dce099c89485551e42316c5638ac9019200b40288e8d02d6226c046416ba20222040b584e294cf39447138f2f027a278c0308523006208ac113822d14ce3b9c13391290aaa3c8462d8d0f159200b402882851d1a35ec0b681770116203c2714a6780c2148c018888c93c701842918031045608b42b38f2122523b9c446d20f26550dde02b83771d891e0e3f5885e8b3b14bc79c43778b3a0a0c23684610dea0ddc3af87b3056a48ca20ec7eb0fb50dde2ce82bf06ee10743c1883f0f7a38942958e208f0716741bb841d0f06)) (q (ReplayFast.packedGroup 6 0xcf479247418f5a013c110804d0096135c0428ec7044e240c0a880f505ee251c44d88a1223e2644131923d24ae3a0438692770e81251e046805b1cbd240e11489472202228c4c5808d0122495c02d805d03ce1c3472e8e790806473243fc17104ed1d067758eef1dda0cf63af87d30df645ba110c227025204f40998f051cce15dc787870b0f3a495c4c5911f10fe03d202bc2110022000c1108129027a04cc02b8e668443040c108804b002217bc0018221011a024402f805d03ce3a0c74b945503ee3be2110c10304220134025804f002e17bc00180c7114226443a0833d00be088219ec8a11322226c88084d71d8e3bcc77a897b1d061eb43af872924ee495c780870d0df63c0c3e986dc84431b9c44d911f04ee098c23b88a1132222648628221263a299c92e8e0d0f3a0b9419e89028e833b8476e8edb0dca1eb4388873a8423000c26b8b310bde040c113822d01ee462417b81290422098c47388a1011a017c7554211a31204a4763822d044e03dc19182f709ae2cc476e8edb0f5a017c447808d1dd622648628985042117be00184d702063b1c113822d000200bc01a85ef166204f43d680f705ee0c8c76d888f13ba1d04108c5771325000e08180851d8e000c108898d005e00dc01a8033044e08b407b83231dc23a0437e921909ee17442ac498d931a04f4509889b1e91284e09e8ec70cd6089c332865f0cd208b488f80f705ee0c8c131944d24cd2636763875f142626325e0c13d1c4d284e026801105ee03a4509911f04c63a9a509ca131296491c75e4a13845a08a4030805f00b63bdc736834f024d2636026804b009e089c11480f50252263444d808d0122018402f805d03ce3c747448ee31dee3a743729335150a3c5a4c6cec7223e263474394751dc21e5437382770efa0f1437d8f26931b4404372944d1d123b8c99a9277127a3c5c79a883d1e5908467638227045a3c1c03082110bde023444d88a1223e264443f80f728a246e243fcec705ee0c8c1318edc8bdf089c11685ee84230184113822d0252084401780f0842304a4113822d01e204a443f40038206000c09482111e0e01848c4802f10ff1c3c113804d1dba03d417b898c842304a4113821100c21c3c43f918901ea00bc02682f71dd62636131915109fd21fe38782270f3e21fc8c480f5005e013c02682f71dc21b9ca29487f8e1e018443f923c8423089c7999189178203d4017804d1e3a0bdc771923d2246098a001c1030456089c114821104d22634001944d1e661c2c3cf8a13247a1b944c5899122022284273808d012216c402c805d03ce3a740ed83fb1e2e07d48fd8e8894273b1c115822d1e3a1354027802d14260164981494d85ee03da001c2691d8e08ac113822d005e000c01b803513ba1e7c509894d132601e401684d513b251d2509c66b044e199432f8669045a276493349dd844e08b44ec8eea9327089c11689d91cc526360818ec7044e08b44c985ef805e2772108c1031d8e089c11682110e2217bc783898d22be277601a8edd13b30c8c07b45ef8bde08424c6c02f22bd17be765871100be458a108c1031d8e089c1168ef31dee3bfc3cf92171db60c8c02680f6820700240818bcd00f2084471285ef1c863bdc9748efe8bdf00245e680790422040c71289d900ee01640b5871113ba00c47228e4d1c7217bc72a898d22da1b8c72488271cad2776388800900b205ac0468899218a49744ee833722be3c1a4eec71102d6457c79949d9801201640b58f0b1ca23bec7a1803113b108460048bcd00f2040c0b58a1304223cbc7288efb00624822108c103179a392c50982111d8e1d7c004807700f2007c010816b08c2197c4ee870f22be00c42f787271c592776081800900b205ac78387ad1ce10846004807700f20164198810f04223cbc77b8e7724b90846004805902d6133c1088e511df600c438e92dc8423002402c816b010a089c73b925d1de6390c74b93210f5a00c476d89dd166e2e5404682df0ab2226444e821112163a0c1b9815728d139de004805902d623cc4508e77011917be7288e391c86396429485ee9c97392c73bc0311c79392e0b5800900b2040c5e680790f2a39c4725852324123bea738cf2f1c9a00c429d93069c971c3c294816b22bd390637284e49c631c744c14e2d834638ae3af87b50f25389e3d692169c4b148c29d8f2e9c47398c9088eea9327264c7838f0b1e1e1c2c8af4bcda51e040e00480850102040c16d497b9df63bfc91e8ef482070214004808105be01ec03f805902d625ec5e681030a7639c2081c53b1ca23a8477d8959006202dc29c81031e7622641088e751d192f3603d807f010201647118e511d4239c477d89591799388e03d866b0cca160400f8ec70ebe1bfc01087290dba01ec03f808100b21eb47118e651cba38cc3888031011a226445090c51322477439d8e790dc61f4c73b4e238102388c44c90c524823aaa711d2491c7925ee233800900f611b4040835100fe007c7638ef31cce3c2c7228e990e2200c429d92df24923c3c44d889911421d7c3949101218a264491a91dd1e0a3c4c4bd8f110dc61cec3ca8792865f0cbc7794e218a0e154a70fc1cb0431386e0a08145001138663fc83e49c2701bc9474e0f901e491245bc6f1078a22da5e6c031249202dc0818898978b0cd40f783ed266e45ac1494bc1809e) (q (ReplayFast.packedGroup 6 0x119e029928c883f1524939440f80821bcc2734211845608b4108440d878a09da110d253052d05ae3d5873e80b30fb414c40038006016470a40df887e0b5a02cc05901be01bc70d40df9d8e037c0b5822100ea4a3a110c515083e19ac11586650cbe08b400492190d4e088426b8b31005a160475c846708da0d44296852b1e763c247378ef90f660cd454085931505088675c8ec10a323af20b5c059083e19ac1158665045a025c05784e31d5e397c2338269287229e419a8eaa80b3107c02c809fa312002202cc09f01be19943348221001205ac03a80710c0e01642068f0b1e0e3a64784840f0bd62e42206c0df044200240b5846700e611b40378351081a016403a86650cd201c4303822912b2103c2ea809b1689175674b83351cb9103e29085371e59103603a86650cd201c4303822916c62d9c59e809b0c362c5202cc221001201d476385d500ea0162197c6f3065d088620f918881bf08842f780750a8e135c20f8b31045a08ac01680df00123b1c90c91cb0a2617fc206846b08ce103c2ee841f0e6a084c75c8229015614b451d8aa913f206a474842138166084c16c45ef8006385420f8e130bde002433586650afa045c8c445ef845219ac332822d0afa386c09345dd9e823b1220fc01100860022197c0410d4908860018e14820701043798b2080b319ac332806f0b09000e00180590f36040c0018ec70cd611b4332846709ae2cc4110800900f60d4437785808443016428a8ec72432135c0818b3100060214115822d044201ec3de802d04ce17ba110cec709ae040c59880030e4611b42338351083e24fa02cc059065e3af202cc4d7020608b41158059005a040c26b8b310006099c11040598bba000c763921309ae040c5988eaf08da089c233822d00b201ec1a886ef13b2189a377c723083d189e09e8627044e08b47758f25129a2b1a313c227045a1e8c4a6888f1db62b1c77a45dd8bba3abc197800902d6016476380031c9a00c40468899218a4a3c03c8ef712ee175479945dd82063abc004816b00b2008476380030dea021423684670e462cc403f807b25b60d440a68b89011a226c38685dd1c8638e47198bc51c9117762358467080a08a42ee8ef51d2e39942668567016e27545a3931316f5177637785dd1d36189c72e470d8012007c0108ec7229624fa377cf151cd2189e2b38a548bbb119c235841107da2f142028e6b0ace2dea197c6ef0e1a2e244ed930900061c343778031006638d45c492031c9e01840b589db059639240fd80911132453c8fc8e590e42227c88d90c51d8e002427c8eaf0b62189431385eb0d4238e472d807700fa1774197470d8dde00d47538ec70206089c11689d88ddf040c377918900c204a4046889b223e3b1c8af86b1169a0bdc1918b211d4d1bbe76380030dde002400f86f50e3e00843af86dd08d619a420e801f0e3e00843af84610cbe20a40d146ef80c205ac0468899229e431475780030dde0cbc8af86b10e2a395499582b51c451bbe0b5800900f21bba197c4f9065e387499646efa412457c38a8efe8bab1d7c3d9871f0cd619942ea87928d4b139487c8b208bbb19ac3328e2b0bab048c2be410382063aba2cec90303ea4764473410382063acc001859d0e4a040c763866b0cca107c1a7857c8b3b16740818011001201340278ec7000611b411384671dea3b6c77b80610a3a3acc38f841f06a2045c09e8ac705ee03d22cec01100120a3c02680030443021444641038022002402780031d8e11b4233872302060a3c11085d5239e15147a383530b3a14bc75c459d88d6119c147840f0b3a3b4c74883f31a65088602f8723009a012c027802f002e004400c8ec70dea1ef411085dd1d0204f40468ac711320bdc862897724563a3a2eec04f0f7a017c026802f1d8e177444d8899220243144bb813d0d4a434c7728f3d158e0bdc91546a5809a3b1c35886f3052e3bac198841e8bbb04f4046441f8ebe1bba110c7bd00be3b1c7438ee11e3e088409e924523be4c4444c8f251e4e43143af86dd0fa63ca438d89830aee39aa081c13d1d8e000c0088009009a040c755870d009e00bc3a082bf12da07dc048889b113e440488f8923083e3c5497a8ede883f0044004804f00960134334865f0bba00bc20f8ee10b6a49dc776883308c21994233865f09861a9477884af0d42374a20fc3bd12061e047938833083e3caa4b6cf1f1dca3c644a3c6f32669240e37992d090ff21fc58b816f165521fe0bb8171161d1d060088009009639f2386c723002219ac33285451e8e21142c0899d220e045c09e8b96820714bc08145ef908a0b5a19ec8df117206e2081c0110012012c0278e87044204f4081422183ee088478f410380220024026804f1dc2012c7438003005e1ef48e78e9b00ba4c4441c8f268007021476381030006145490c896d1d8908860f381e925f90846133804d0059000e0018ec480af04c404640038006040c2f78211009e012c026805704423abc3d6833d0aee1c34372873f002208a44c589912202447c45084e7011a024402e81e70e8239ec54294551c511d0643f8a7a8e1b08a47708e870dce3c94385873b1316264488f88a1228e024473a8f1503ce2a1474d433d8f5a013c110804d0096135c76387411dc23a1c73586e700b6023444d88a1223e264413b873b078a1c343858f271e52) (ReplayFast.packedGroup 6 0x1cc8cc512980e64a7272ac1d327211dde3bb8e54a24703b419241d79036075c204510383520fe287cc1a5226939f63428e7ca1b3476c3034f498926105c25a4f478ff2500a7a2c48910ca4eaa79dc3a709121fe479d83e09e873c0c8604f418ef221b43864f3d8faa08c2775cc4d08ea3baa79dc29b133a0e143ab820505bd3c9e34a8a849cb31ff40c783e29a431c9c40f46a78d4e3cec9fe8d2b06d611cc24487f9087a31c40678e5912663c9c6dc83a707c20f7c690826f119a23f418683090ed2114479e885c9e4f10f43fc8d2b18e2396449980cf06d611cc5838b03091204a42498f3d0e1a217c3b4865d1e4e03d446688fd061a0c3c13782e307c60f7c0be818b08c63bec062802d053a026c1ad922b05b93966067836b08e6122446488f91e4e348472c4f3b89121fe421e8f3b030e1a1ca0482470646218a79dc6a70ff237ec21e8ef5025231c40688f3b1b72436c8c48e3c9e7737ec23a8627119224cc2498f3d0e1a1de479d4f218c8e3c8279ec86510da12dc1b88e089c4f1d542ac46a7887a1a9c1d387f90912275471383e107be059c6388d651c0211d41b284950cf208d446688c911fa24cc25b88650e1a1da46fd80d127e634ac191831b1ef11a9e9fe8e8d0ff212246388d650d4e34ac0678f3d10ca1c3442f87691dde3c9a79ec2e5019e0d9423a84b7119e24cc33788f910c61da418746a7887a04a46fd86a71e7716447044f3985e2250274dce9b0c0d3cde4a293f29e6b3b843134f33819e3de2797c27f07b93cb613f83e29e5709bc1ef4d2182ce063c11a82310cf2033c6904e6b88ea37ec73587d50c4d3c9e3418f269cb3218c1f187691cb11a9e244839104f21de48c786a71e53062c1ee4f2788ea3a1c313898d1a353c9623a86269e4701bc03b82169e431d6c4284f1f85de11ba78ec5030afd142e0e4850b0c151a9623184690d493c66323821a9e2f23541254f1591920dac7884f1384de0f8a788c933096d3a861368ea09e1f071430d4f0d85da11ba785c485050e1fec1ef4f0983824832783c2870ff60f8a782c1bb27113c0e09091ae9e031d5c1c8827905b13bfe31785a3238d3bf624e82509df7048c9214ef984560ea486c4ef78e9e1fec4264ebd823e3af277ac28503160f8a779c2d900e60b82778c0fd093a39d2777d3f31ddb23f44664eeb989a189c6d54ee9850a462a773d19f0022466a772c181032200b2771d0bd04953b8687084b69dbf070c30d4edda17a12da73cc759070a39e276dc48723453b2e85e82509c9f18cc7274e9986ca0dc46b143fd87c20f7c1fe846e980f11a422f846d1d312ef660381b317793b16234845f07bd3af608c802c9d730a0405882e09d6705f40164be197c236d40d58ca89d570eac3ed4ea383fe230e4618938979333fc20b8bc89d430ea40164e9f890a436487283ab0db93a7646390bb04a13a6e333857a9d334394949846e9d2f125c2498ca89d2b0d941b58ce29d1b12547464e91848a12ec025919a9d1f438425c4e8d892634e2745c3ab08dd3a2626a84d70aa13a1e63586271be5396e72d83e4922f245c471437789b20dda742c9ad22793a0e85e84b09d03013c27b43cb879611ba73ec195048d39ee4cb86b893bb1a144ee4e79853602c416f4e778b4a176a73ac68f04a139c649884b09cdf129c2374e6d834a0862735c4950926359486d8db8968b121c5a24e6983661a3c1274e67831e1782732c3910cd5398e1c287870f89397e36e88190552101a72ec3a71c39396e234832c9cb309bc1864819902a206436e47858f0a1e2436e4e578d2a160272ac48506fe0a1c728c2e9064d393e281860a8f0f1e1c3c586dc836b01a40da4bc5807a4c424f1c05f1789193638889e286b319341ac4e4d80be511a725c5272891392602092b69c8b14849404e438e1e4b6271cc52d22c138d628d91ea9c67017c8b649d98ffa2762481c4a312051036378840c9c230d947084e2d8b564fe2715c48327cd195604d8654849b1a3c1264e29806639d2713c48726fd389624693829c4711e49ac4e1d890a4de270dc53d254109c601e82709c2b00e4931403f807e4aea709c04f23dd3836032920091e307ac4784d3388f6299a386c4890e192f3602092ec97231c9c7154b8980da4cb25b3c383270d2d8e10393d6969b122c9a14b458d0a4d52598c05324e92cae03f92fa930b1204121461b8d32261228cc6ff0c350f3e1e7851888cf1c042334aa98d0e503a553c54f24e52a16040916494f701548da4a7989465092533c67b2889295633d87d5288928ee33d84b521c25112509d12124320c924fcc245286a03ca4eec4bb048a02ec88549db8326091a4ecc3a7032a2a9a4eac489031e26d640183e0933b0a6c8d6499388e60dac258498d8cf25062313c67b0c4d2616254812504bd1a961d486a492f706a4859496d8d1619d4351495983ae49b22fac5f5049d253634781ab049d24fe08a814a92070e4c263488d81f609423e9c87522051ef634c879b822a43023a0c4a522b51c863fe938e8e1b1fe442e46ef8906128c9f346a788d2117413c83268d4b0d4c1ab80bb26d919ae242843b04f24d5c9bc462781a208da1f5c7570f890d06249835f05ca12c422c83eb0681186e0268323051917be37d94608bbb0ab489a45d5806a1b9c4da451982ba1f5a273c05f24b9138e880911f1291))))) (q (q (q (ReplayFast.packedGroup 6 0x12243538687017a11ac25283a7044e11bc17789f88d4f11ac21380bd08d612941d38489032e04a461686a7133a0a6c2038abd0ff20f841ef8267050209fc07c868313422bfc71e49a1894a459c4d04abd817a11ac094819709120e9c2528c2d19ae2bfc71e87f9241e21724d0c8191056136c26a85da8fd312249d546a78252065c05e848908d60e9c2528c2d1342267479486a7038e06f455e8abb0fd200b471e8f1e985b30b47234cd790da335c05e846b22820e9c24487f9084e0f841ef899d04fe03e266bc0bd08d6109479d446b817a097423547e99a12033c62b446b832e11ac66b90ef0fd22bfc21d8f7b1d32499c6ec446b99ae43bc05e819715fe11ac5e4c3851ef111ae66b819721de2bfc93387e906ba10ec7bd846b1791335e6dc87e924ce49cc3fc8aa910da065c09493ed030248440ed8ddb087649d47f0927719ae164466452778352303293ac417181949ce094819701e9499e05e84a123dd498e25083890fa547be244843727c91fa693191ee8fc71fa435987e2a4c702f4930c4a11c554976239830aa4a7122400c87f324930f8402883dea423006c00880f2a41f459c8fcc3df05021df2723ce4701de08b42374f2984fe3ca28eec48910061a0c43147458e8a14142aa446b88d636e28d7c6470ab511ae6ed8c0d06d611aa8d4c0f3048d45be28190d98d2a4362669c125235d0a2e0d681a919a506460c8828b07c50d4e135826906a53ab677d8eac9e6f0a7c1aa4f2f8c8e389a795c3a70ff61fbc72f4f178f1e1e4436e4eb1910e3c5a0e9c1d3039a00b2756c355285e0a9c0164e4788d20bbc0778c2d80963cba05ec43b01792bfe57f8c2d01a2346a6b1cf371f4d2bfe06791a88d4b1d643e543fd8b5619b21d1c48703223cba05ec1971e562ac435283a30d0e358c432848702521fe44368863074235949fe8b4521de3ac48118ead018e02f41fe8aff17920b946ed84731f4e391c4994bc9979234221fec3a7094e0ff27a1c69921ba3d0a352c12907463cac87780c7032e2ac46b18865090e359435291dd05ca45bc1d08ddb0ff211cc7d389331d623ab4723516f90da358a7d3c473096d3cae4388d629e27235c779c8c103fd2b7e3ee81672819075e25381d695b72b6c56f802c832b1ff43428194897f12fc7d34e9f87ba1c0c1f04e95894e101a72ac4a71ca939be1d38e6e9c8f23e4795888695633a545588d3e9ac70e8c3fc8aa89aa707fc535c16727d91856347861522dd06560ca9110924f0b641708073222d0e8e63884890ff2065c09482231aa635945358865156221b41d091dd08f6033c1728ef31e260e8c6b188630ed20c3c47f88fd112a50643278e9f092a249a6b1c2e5019e11ec5588223025219bc46780f51c8e3a7a558c36506c23422535cd651aa612243fc81970252450442e876901ea2ac46848a6b14d2346c3538e9501a23de47bd83a10f7e2f243b78775103221226a9c871032e354c24487f9228221743b48ab11a55354e8fc8d630b22354a8fcc4890ff221d48a0885d0ed235948ee8ab188f6033c1b082e5156247ae776830ea3bb065c6954f2d83163cb28ecc07703b53bce23d88c711ee08c477983089e2711ec1ef83e104de059c78951c785ca0c22795c3a31e560c22888c62d217d3c4e38f82309de7059c7894eeb8d2e097a74fc3a3074e249424c8d9e9d0f191c3aa88509cd715945e64bf98a1a15ea57fc4991b712ac623d898d1d0d28063ab87cc8e3f3bb418446a5893a3362186c8cd11fa0c320cbc43b090a39ac13c8197044e436c34387f910c61dcc3bc877b238e502470e86a5157a2ac457f8a0106e22fe2352c3a908c609b4174837923ba121413c8325044e3bac352871f1d3d39ae21d8485032e1fe413c91c7281238741d38e6b1bb53bae072831f1de600b274ccc0d082e36e2735c68710c61de474c8db9181a2fe6907846b882e408a0cbcc7124a61dec3fc812908d62fe421d848505d209e41bc83251c3a065c23183ab231603c48f5911097f311ac1bc848505d209e419287f923f210ec13c8e1d07c60ea4924446b887647648a0886524ba494c3bc8e9908ea1fe48fc8e1d08d60e9c74684b712662324775862717f2105c73551d9a4ba494c3bc8e9908ea1dcc3bd87f923f248444648933087609e470e83e304da0eac1d383a923b2066c36e8e8d008a1d2425b82dd10ca1cbc424525da4a61de48e38dd99b9616446ec52538ff247e424288630d0610ec13c84851c3a0f8c76283a9065a4926025819aa48b438425a52438b4217d634785f4a4674d0410152018cf24802908c475242219e4743521383824992908c4751d0e08d4313816f17f1483e34390ef063e218a906c0712229482e33c8475240305bc11a51fb838e4ea28fcd1c723df1a9c6ed51eb86a2009ca3051c7886e471a8efc4f72612013c19251dd890a0a1489151d9803200ac0cd44c5894613128e5c72b0f25200624288010ef621728e3c871270212142628463090a1fe4386831b07bd46d633180e5018946be3c68354a35b3c0c93251a38e86213a8c4c5a910261fbc75551798ee2482a8b7c5a10be945b631b860aa2d303c41925165a0223e9c19f9028a2c73c0c12b51618a061a542bd4e9b8d2a3a6a1e6c3cd08dd457648c88c6a2b71214142819107b9454631b821ca29720cc16e48bf92c222fa898c2e105b2) (ReplayFast.packedGroup 6 0x18745f554d988ea536284ec5ff2139538624a84931a75537e23d8236a9b7207c4264acba9b62b343098acaa9bb191c31b85129cb310f472c54db8c2e18745764cf79a6633daa6cd245046d4b0e0be92c2a9af1a343458cd4a9ab1c0427b54d381fa51caa68c4971299455624b9154a99f2a142bf4efd81fa3bf2a66c4ab08dd532e3dc857ea94f1a54303546b8cc251aa84ec07f0a253d8e34688c7217604d41284b8f9cae144a3b3d4a7171d0bce17987669ec33d8428d8f62a133426428e909c8e0f1fec3834b43968613c2383c2870e0d45e636e82ed22f15326333865d0bbd531e23d8234a98b122443154c386c23432a60c36506d6339aa5fc55f0af952f6231845b07bd52ee011801501e552a613394a89dd312141938ee9065552e63438862a96f191c2ac518188fa46025e7d10705bd2f1e5e78bc7119e2edaa5ac58f0b2a316a73ec4871cf939be1148e6e947711ec51d54b38ef24772a58c19b07c52e3e5c78b1aa95f0c8ca0454ad9dca12ea5fcc69517f152ae23a8236a95309ac19354a78c46187458f4b97973e161c5cb54a580c238d2a51c76900054b0e2d592c2a94319cc3388b98a93f448427788830e020f8aa4ec6871d2151eea3d8b8284ff09fc02983e2a937526c5f586191ba1526e30f861317d952665af8b6d06be2e2aa4bc6750ce619c46304b4380aa2d0aa4ac49d1a752b66339867115b13a862438ea107c20f7c1338ee4a9270e740a85491a32e1812a47c49d06215236133826905b9522ea458b3a8bbb1cbc8cb85dca907099ca41548b964e34cc5a349cda91627341af89c8a9170dac1b28a52a5870ea49615489892e12daa43c0130022049a6dec58f1b7952164b085ba9d67012c759548384d20b5aa40c8c91a65513ea278ec6a83f4154387904c9d031bf47404f4b825e04cc7a543118d1a0c4412743d181a6033c60b43cb87a20f2a5bbccf716ee507c625547f8d161a8a02cc06900b1396e0c5817d1e052d0e242804f00a6396a59ecb3d168551f60e286350c0d51ee5b2835f16ad51e685d913c968731ec646836116852cf659e8c7506ca2cea59ec35f06d62cf21fbc49307ed51d64d68250a8e71274531546f8e2e22ea329c9310ca2194c4924d458b2a163c6a248d38d1a125c469546b8cce16125c7c61f171d51a634585f0969b1a145a654679cd251969038cd6a8c70454a135459803a00440d05429822a50a2a2bc5810cda169478b50e19a6643847d3541181565042940c68325010c3606d876b061a34caa2ac4a70f79514e24b8cd894cf036c3b58a6681272aa404993bea8a318fc884821ea8971434307544985521e441aa49a182ee26847344be188822f823cdc69909461e6a5f0cbe10991511e14d939e97c34a341cc8baa85170a2c5f051038936440a2cec0370b39511604788e1164110a621484330765496e217829b24b61d028ecc6ff05192ef6a0a91d885170a2c5de543b90720b72891c27b224550c60768185047d25d62498974a82b008c00e8126a81f15dc2a853f9876611ba9f3c77b0fea2172353c3a509361a9a155c2ab08154e369f6817b271a50a2907c6830bb543e60de920e87731a6487c43b784460edc1dc8238a7cb09746b249db8d0a122c07689daa7af128c95653c988fe4d72635c16d18d54f1624184c1893e1302235c3a508d54eae24192d0a75311c41e45393888a212a9c8c47108e633c29c7c3ad26d94e36a1a8ebca71743bca1a89f9233650ba9c3c8130b521812909c813102e1dc23eccf03242600b2396c72d0fb14e0e0b8940ca207235c48e9102a703126c6dc537f85ca11dc44346af87361aba881c3a5082a440a9bcc6c10dfe249a9b6c42f13394d662ae877ca6af10541e453558026008c0cf534f8c6643ca9a1d3ed286a067a9a0c8f9110e0eec185533588323a3c7114783891a1e0a996c4131d054cae246846ea63b10bc2034975882625d2616c0c718594c4e13e82d8a62311143ab82dea60f05b40cc8fc488d711e42358e68a60b009400f8126a60710541fc491589324d3a486c4790446243448a8925112a49663278e22925305b423c822324b20f1c3278928a1eb43d4711525988f205b44d08e228fb7196492c45ad8b5a1f6a97ec2d92443488416b52fb804603c230dc1a50c354bd620a83c69e6b11d479a4c6b82e231aa976c39125d31de44368a00a5bb10649228e22a5b7099c13482d8a5b318dc40d884ea5a31a0c9e2446b82ee11aa960c19d02de3f1a95dc04301e143ae25190eaa56f1fdc88852a1892636e2794c2d91e520b7a57fc7f715fd4a7e1c084a10906130294ed0f504614a6625093c8a527127c21484c2a51b38242c88dfa881311742044fe18fee3f82943c5a10b794a063fb885a87730ef41dc929906110ede23b83b69ddb0e6c3e94a67a7823bb45334929922224a293bc75b05bd49d631f85daa4e71d04234899ca4cf1e34a0a4ef39de6232a907c3ad13393f8631f88509e77124c4c943b7918e233449288fd076d3ca602393fe876f115c1db83089e3f18ec428445985f2116274cc3ad08dd1fb61d787ed230d25d64ba943b096139a623c867902ee08d2723c4930969335e24d8e68985b0b8c1954aff8c7e212a55ec8c9046926864658911078d1a9e0d9868f07f24e34127438987121284261446ba1ea0f220cbc025002e03c205ec129032e)) (q (ReplayFast.packedGroup 6 0x2b8e438935c93c3166458649d793ae27842c78ae293af16344eb50bda9a242f4a2d53f1885e4fc2605c1b324852e36605858d171953e60688f80a26f00ac00c84d509b61a0c3fb94f8952b1f74a7b4a5ba26e12d250bca9514b634cc50b5509a176335aa83c1710835541624e94e6aa0706b435b550182da07fa510c6750ce62882a7fc8250c66077420554fd8ff221c45544e678ffa18fc73353d3a6ea4f4a3e0caa90f82218aa7dc7792801524e343848f29264efaa7cd1410332178aa7bc48d0ef221729b0c48d26c153d6a0094938ef227e29c2ce6921334e142df4f6589be3f227b0cf6121323d9293ac02b0032135426d81a103321fdc3419274a8ff1a0ca3ec87528bb1de49f14e518ef23942a22c4a323dd4f4e3be93bea6e71fe484bc48907c13d867b085290a6a425a9b7c6830bc520be41782dca5ff1a5ca3e5237874e108424f840495a3128c9e94acf8eaa1f32566c43b04f20f8a564c517159e2b242c68ad093af16644eb4acba0ba412c2da8fd49287147c56684d709aa1a8c2a98acb09ae135491b894295fb1a345284acd959a2b2ca3f4aa1834a42ca04fcaeb15fa29445168ac515ee2a845048677092e539a010c0210032027a8c0c43523014afe1cf9372a4d70e7c264451fa4d614ac26b84d524d6147c820526b89aa410c28b926aa513196425d49bb8e1626ea935c4d7209949a658688671589483e3fb920ea49f0e0c08b925aa41f135426d920ea46f1d542a8519b83563efa8a2d26b2079450e25490c086ef1a441bb50f189ae135487890410a424112878c5170a5a413a863c4d709aa412c28b9052871311f41c450ab8eb602c42ab50a989ae1354a2e4af189ae136434c8af095f3232c4b185bc95e304542be44c788fa131a576c6a313ff1a2c57e494395e22bb457c861f0b32250c4ff4af18c26186457889fd0b32250e056894284ff1bb413f50a5a46a14b494450a38d821b2c3be50a180b604cc29d808ca10f01748434a7f80c200d453f509b8dce1cea843c03503de023a354c6930d513f96401936e9c1b12044ee40a38ace028a2f6c6eb1c1917ae7d586a11f6517a62f48fe50bda41422f4c5eb0bd23faa418c6ed1061421631f85e0a1071fdc767507b8dce390a719c71d0a4604f47194f5f8e2204f43d68f5ea0f30cdc2734ffba2ae43c48a24ff980ce491a706c03b1c193a263aa8e88911307cc4444fbd80c200cc0fa808e9edb01740f78bda9ed74afc0484f69806e45321edc3db0a313d9e4c5873e9ebf1cec91b94ee9ebb013418c8f518286466a396c4d70e593d3692783a09e6300c409c808c9c1b15ac2724bdb8a6a4bfa5ebd1e70f3126ee3708f309243205c302491f8a8e17fc10589ba91731c7470690c7020520c617f8b208fcb019419a8220871321e421b83888f331b9428d91b88edb17a438c880c8ebb1e643ae83070ed9088638882208d6f05bc77992008c5311fc1ca84c68b0702aca49441b835244f420a8f1284ff0bfca224005905220bc41194ed04fe20c428a8f6721420b3416982c124d248bc2f3841b000a428c855907b21223fec02083ed00d21e0446f90c512ee0a4c85483350aee3ef2002c52b214a41e484d8ff9123e0fb403481f31172001499c441ba10614ac843427f8eae1454a768831104620bc414841b04fe42ac84382c1056a0aec7b48f6b20f642449178f5125d607bc09e805d00a62f147ec427f8a2a147c29c85831eda18a49178f5103e609fa314c2cd056a3d7a2c1cf690582421213fc41f0a7214547af8f5d150a4bac1df827f00a62f6c7a6821b0c522f5a20dc829105e4174414841b0a3e414a20dc829105e208c7b689210a2a48bc7a894ed083e1adc7b5907b03de4be42d8841b0782160c7ec46b78a72107c414882f10463db4490851522423d7220dc3ed0836247c3f290c50d6d3db68558539083e3db2490c829105e145491791431ea11f96490891f134a43143f24f519ff614e420f8f50a28753b41f6914297b753d410d8bdb0b262f628a1d4ed0a2a1d444178829083e13cc017805329ea4ce2853d14324093da67b485390a46429a7b4cf6b0a3e3da2a7ad4f51ed607e47a654f583f607d47ec50a1a9ea42827edc3bd077e3f6a7b3d4f71ece14ac7b554f78a7214bc85154f58a3e145c85150a1a14214ac85354f38a2a13ca91dc031247553c601a808ca9df017c04651778e3a45daa76c829106240fa84dd09b214a41e47fc908303e60fb41df841a8fcb1f9435d92cc9dc33b8485a51738c2625b26f1c45b08ba48bc54284049817302c5ca85871739302e2ca858f1bc5300e23e94bd09852fce6018c0b0c3a2fca5c6c5930b322e323f1d1730fc542fe0d4849b062118a633e8629217d53ae22188791d0d53a6903824ea9cf388c903894ca9cb0db47d3536f874e10949b754e390e24f8aa1bc7f929894f9e33a8b38a75721c49d553ad90da4a025c7cb8f0afd3c862228f209e0310ec7804e79885a39e2725c0351c9543e624693e69e7310b487c4f2d88723cb2262c48109893c160bf8f0493b3121c4ec440d807a1032481c47f120516b623c943687630ec42d649058f1e3ce2236c46d00061da4230832a868324141a048eb80da23aa979c04125e54df623b93ac98c312149be4a5588f62952522ca450c3227b25f5cc630c2631825f3cbeb1b7e187c5f34beb8c46) (q (ReplayFast.packedGroup 6 0x80c46184b4a49b42ec8595213892e3c4e789824ea133426411a49a98cf205dc9c2461583561852190c96311ad0c5618a832108dd20363c087cf11be26a4406507f87e20fb483f4fef9fe60fbc7f7409d814e0274016520fa3b647228fbc81b039645b2801c6df0dca294480151d38dca017c98c8bda9ce700dc297805f1ce546c605d804b003146b6860845b0489461603781412445397e3658427074e1b343608e5e9d1f0dac74794188f0712343c190f910c21dcc36e41a38e4e21843af81a2a2f301944bb47f18fe217ba8b1c03d0e76497c4c58171255d015e02d805693d307a44f4513b8ebe1ca436e510d9f6204cc7ac48af827e22bc11b510b8ce21a8a884c7570f951e5e2d0868b0be515ae372870b0f2e15ac96a50dd809e3a0427b870110c5430e291932e803300648614e0d80323832863c01929593a8600c8ea0a17b00648bc4e5b8032396a854c01928a13ace00c8eb29dcb00647724f6b8032515a0e9c01903a51f6600c87d89e1300647844f658032484a7b1c01923593d4600c938c9d5b00647564f2b80323caa78bc0191e2d1e1600c87849e2300648b14efb80323bea781c0191e053af600c8ebc980f006460349dd80322772744c01928c117be00c85ee8ee300643b84e5f8032397a3c3c0190f0d398e00c8e629033006440c4e6b803250ca70ac0192211383e00c943c961b0064a1647f380321fca583c01922152bf600c939a95ef00648c24af1803244ea0d1c01903451b7600c86dc805b00640164aed8a5e39aa575c05d03de022256ac71100be1b9c01a8ad524962bac047841525964c5a575c6e723ed2b5638886e724992b2618f8f5094ff017c991833e94a301242a184f2945b04cc8af4a178f5a04f47b54a099c1e434a4f4c03500ba023a4f0c15b040a01142714943826a0412484c4131c8d203e70a880f1e610cfe02f94f084430cfc03282208db34dfc49946d58a4629fa363c12d0699147e1df8a9289b3125c23a8675046e23247b18f1089af106485e44d580320cac19380bb22191096234845f07b90d3617e89088423006407391d283c7006437f9460801300641088008813f109496440278ff25022010c36b1f4d00660108b0d03c62c1c00c926915aa009c744402183c62c1c2c38aea8033078c04f80190042078c4a18b068033008452881e3160e1b5400c8ad50a3e184431f8af70ce2234c07d9350813f1b6458340218042136426b86990af500ae17486c6804f191c00cc09f09aa27845838b0d24d22b24013801901e200ac50b819b069a28248548f7093c31a4433f84d510ca1aaa26ac4d503c62c1a26ac4d5013e27a451689e11593027c56444db81a23dc226ac22f0056006426a819b013e27a45048fd510da278226ac6d50cea135426d8683241e1fdc308862d0bc62bb40b38ad9a50a25fa562c2e906fa0d5a4ffc471083212d2363c4a92689027e4ff809f00564d0c34393750d8d2a2e34b8664869b2c340159269144228b204fc09f0a3e27fc1a6809f0a3e27fc342886d21b927fe51681e3160e027c28f861109aa136c1178675151618b44ff8a17218e1a8c41a897f11921b5485a816726dd2a2e117802b0032066c04f84d515ee2bac7b28a09941205bc57b409f813e2c1c8d8864115a91b565868ac4813f2bc456a86d5161a008426b802b09b245848ca894310ca1fa49a1809e9287135c010857f022e03ec26c91610daa2b6457e894312fa42ec5458a5092871a8c30889428dab18ec90746c78daa1b1ca1b8f470ef946a60a2857e9517094424e8a8a961b46a458681e32a1a2c1a9f1d01f20da0cfc7d853518042135c2bf4629894618a293ac0eb064949ae1cd9292a35321d4357514388f6480289bc8710e1943ee7c3900b060e4192878c48323191b3e08b835486ef128487d41e386ee00863678b070cfe1b3c58381e30d9e2c1c43b8020a1532bac51680d113d10d662d0816f06b224b2564c02b0032009c24786871e8e53ec43692d1033e46a2510cf472685285e432913693fb10d493549d79d06534236ccaeb0b1e27a2367c02115d6163c2c389e921522b52197c2ff065d199608991428ba7031c0a7457982de3dc2214c49729c90d3655485d327d9049624a84b680431b3c36a8793024a543c01086590d2a1a44583842924d2275c1a690dd107e27f21a6d0f1069910a636a86cf0042199432c879310e210a2261c167018e08ca214c6d50d8e00ac36c84a109064f8c3be82e906f611bc21484c2869b1b5436780210d222c1c34a86590f260494a87834d13ae43742bc935b13fb1fa426b84d52096414c56486470c76027a2bcc6d50d9e00843488b072a1e196434a89d721ba28843c9834d0af2049430889fd06fa053c0638aed142e25fc0b388c9046628b250bc37d029e123486e84d509b621c441a884310c6178c19183e32822027a4fec6d50d9e00843488b072a1e196434a89d721ba28843c9834d0af21844363801909aa136c013877d01ee052c5768835286e25fc93a88c90bc6285c5168ad51cd216b405689fca1bb1b54363848f26ea1df4431883510c1275e010869113ad0d3636a86c710ca49a49a8877d27c5008636786d50f26135c26c857d069a045c01090dd0cfe275e4eb8b0694cf11ec5334fd982de3f62092c4d709b21a64092857caa1f46c45838b0d2a1b1634575550b8902) (ReplayFast.packedGroup 6 0x12d41b68933144e280c54d88c90b59203606f84e30052005c0cc801f04ce2104419883f204610fc50a81db1f8e470c800903b078a27ca389c0df0052005c0cc86d70da209a413383e9085e4b6c41988292026102c21f879303ba3f1481485e720463ffc815902d007a1c4c406440794b210ec244840694c329845344a59802e007c0128a5908761fe47504a59951a1a1452c8a929447124c24a8a23142a29d2530ca610b2629b2549c6d70d922aa4247886d0efa218a546c0292685296601487f72685292617e8e48946f1a3489e4a3386be12c2517c475248a482a511c497092628da50ac26904d612a48b449fb88e211cc52c49f58c3e442a4f5c9f513d627ea4faca1514462a5a4efc6870481274e846826904ce3fd484090771fae01a41f683bd007a48b499c90951046424a4e4c9d3202e27241b689de93a7274c55f836f14bd27b606f826729da00145498ab51fb6435c83b44e389c62a34551841913e910fe1f98a5314ee0db454143f387e6297c1b38a6c87e70d7c1b18abe81bf470406f845b04da099c21b93d4834306841f98fef1fe10fce1f9907f20f90686845907f1fe5037e22091c10946037c2508a31145e0684519849f0052007c9d081db13da10fc1b193cd149110fe251849f146e1054134844120fa4b6c7f8908907e6208c84540dfa382128424f84a304d2007c1338025153a29bc5598a871d62037c21f91d5024e279407e83611f6a3edc7dc83ed1f460ef41028f9e9d6347042508a8714de0b9454e8477093e2acc1d282250946124400f802903b628140d48fdf242603ec7498eb0a4271284543849f156628140d48029003e128c0ed82691fba0cd47d04fdf893e2acc50281a90052007c25181db1fbd475605580de9c6f1a3477e4af383523fb20d0c7dd10e22aa400b8025238203dc01493ab0342128424f84a3092229bc54e8ab3149a2a1c5738a2915e611dc1d2822505ca4d3406d8177118e38dc49251c184d609b4241846f0cbe000c3b494e29d5f1a8c87f94de9d4f3a9c17f8eaea307005c014820d033145a60898350a14f14b496a40df84d2099c06f504f84d609b423f94a9294611ba822c5a11351406e11484a3281127ae4f9817713d53a5623f801704d6099c012839522d1288e0b68a2283bb09a400f802904da077474a81e0a02309a41338293205e408c8088fff106620a481592152059405e1b5837114d9404e134826d23a9402622290078156520a801c269002e007c133922125b53ff624b8a4c9f5b06b49814a1582de05c450a4fa98d1e06ac9094f8990de4d927baca0d01a6287a2cfc62109be167c2de4e518eae4b6a523c2fd13dd291623c92dc904b19d44378b0289c7138c20a841313ed138e4f984171521101e00b802904da099c1ef83dd0ffa066a1ecc37f1ca10a4e1368267085e0a4c3ee83d909120f7a1ecca9d052610bc8048129002e099c01280f31eea0efc7bd4293885e04a4134826707b2127c252829305ae0b743ab83a085270a4c804842f1f1204a43688269002e007c01280b309c6101c20582190bca208c864851301e63ddc7bd8f811efe3dcc7c18f7d0a62268a203c2930252005c00f80b303ce0fa4804842f07b2129c252845b0da209b4133820503960f742898407104a3dec7b88f7f1eea0ef48534825802e0094079440782524c14134826720263ff47d284071f85138e1348017104a2c642054293885e3e241ec849f094e12940948269003e00a48e080b129fe04a41ec849f094a10bc1f484a70eb64b6c1d08795238202c428a930504d2099c14990131ffa406480d8fa522561cfc7e189892006453c2a18ff9202d0a4e09483d9093e129421783e9094e1d6c96d83a10f2a470428a93050526150c27191fd209d138e388873f13124314902924b00ca3ea2149c3e9201210bc1ec849f094e1294094875b25b60e848df8795238202c428a9305002e009414987110e7e2624862924b00ca03cc7b74293802e00a413383e9206a41548038fad208a50b403284e311da460c149906101fa206c5228a46a00714543ca941100ca400c2a8541184d2005c01482671ffa406c80a84e31ecd400e1338711249643144c4873b2136400a8e0c26904ce0b5c16e87590741101e1de941087b33e242179009025209a400b826b04da00941f48407080a50cc0778e3d08de3dec1338f75002e20944118f81291a3e0c8958f7107b208148e0512b877a451c0fc912aa86709b41358227091e11baa16d03520aa401c82292bd1f993e260948017004a40240798f88a82328cc07e8a72939b273419a8a7693df29644f7816d14193d6e0958f5aa813120c8725009a81229ba180c30120120bf48134301860e0c047ff4ec79d4e0c1c7635409a76e033c5145303874a4c0a9cdcb0d27591a9e20986a688d7104c23552c590064b129cac0d301a230c29c6c07700fe25c21abc3571d120d429c2c01b002203c292dc81b24b526b64d6824ea6ff399c8908e58a6df19ec06894d8a6a312541af90e09dbb125c1b28edd1df94d160d586190621499608a9264a65f12a4089825689670d7c2595319a72a24b2965c6190d454abe345910aa50b18644b65269819e47aca104f1588ea033c78a94de86435034190894c958b140ca5341e385d22b141be835121c6078c192525f85d2039408e93dc9d4b177c75285da9187)))) (q (q (ReplayFast.packedGroup 6 0x159473944e381f602141a080c70295101e37686f1080e419219dc2fb06760e0c529444b84ea09dc83283bb080f21548354305803e0c041a0819720de0e3c7668ec904ce402c25f849108b6297c182885520d6101c81c838314ee0b9449283bb08762a42182c341003e0e3c25f8a5f157e138c83243018682065c1c782db097e0d74248845b11ee24c44cf8301060a12dc55f8a5f0896138e3b58ab688973b347648267201641bc077835d20ca1ec41878855018e00e4835840720720b3c7ab814b00be14ec07d93230119101e136826708220efc1ef8a90860b099c80584bf0dae1b242038a5f060a10fe3be9064880f065c1ae86d70d9209b413382d7097211cc4fd93ed08220f7c233877d14ca411c2b29064860324c41ae844b096e297c172838314ed0b6e36b86d104d240843dd901c85af11cc23a8a0c803f22c41a0801f05ae0b6c18043f3943a2a4400b8029260e27da16dc26904ce210441b8843105a10ec3e782db0bd6460a180c4bf0682520c80380af1f1220fc4fb8ab51576188c81242d7916212fc0cb834105ae0c041f98f89080d0fce252841104d609b4002900718c2138a180c01f032e12e449988c9204622c41a08267106e210c41687cf0bd6059c5148475104a08d216bc331003e065c36b86d104d21e4c8b280050922116c0cb834104d209ac1339375064a2b9c51480c70282236420882d6803f22c4248845b097e065c1a0826b04da099c00f83f326ea0c940638ac113860d9c2088a2715c2401c630867b1406291454d401f897e2b040cb8341003e4dd4002401f9162124425f8197068209ac136801f08220c0421f8a1114fa401c630867b13e229145394301882222c422d84bf068209b413384a5060252a442a83df200e138a180c117002e009407b814e803f116c36b86c904d6099c514801f018e0c943be830114dd007e2488197002e007c014802529b2236433a8f8915b5270e1b38a2715c2236633d94d89163116c1a0900925a20e040cb8017005209b4133819b1faa38644f545eb8d0e4dd454944bf90e2120c0cb826b04da12fc76b846e897f0d049ad86d70da21e4c24f901b032e09a4810906f097e0cdc1cc902e897f007c0148a3114ea4d240ed8af313e1065e0cb886506824d1c4f643ef892e4cb466b438186821b5c36493d2868303bc4f2413f88260e949d440ef81de065a078c779295103be4e180ef091e1a1c094802529e903be1a0825d027e3e2407789f301e2065c2c78a1e81e30e040cb80f109b22932078c381032e04a407780f101a228fc1ecc475092e1a3425b812f1d950e0609f819701de166455f4341832e04a409f80ef01e20d044f68a1915810d064e28ac0832f3e2458140ef827e04a400b8267004a065c14980ef07de2f24537836b15810a4e24683d8832f04a40cb813f1f120e041a08293025209a41f78ae71eee27342c78abb144a02f45348aaf25422a6425ec41314a90d061c08293027e3e241f784bd15ce2a1c71f8e3b145211ec69988c9112a163c4998abb06822aba25eca690b1e29921c0c26b04ce12343bc832c827f04a4012813f07023a541cd80de870321d4241868728ba27e209fc381286612845438f8920360e04a198b030252128498286d70da21e4c87780c70d0e120c1348267149a38dc07e88d91f4a3ebc4588337027e459425f8085097a217ca1d85ea8703288c523838101bd291e250837b209d288e80d8a4d20362a1c094930501fa28a40cb8f6f01a22b9a50ccae71e6a28a250ac4751dc127ce4f6928c93df11cc76e49ed9612219c56047c1891e1a1c3e049d388f2189a4e8c26d04ce489a4e7c503241d0fbe1f78f74938b125454340f1802e009407889c493933e047be85311f052716135826706ba27144e4848d06492716135826709060c9406f49c38b1e16645704823a0ca1e9482f47e384d23f0c7e78fcd1ee2256c7e4471388ea19ec11a451f8c260c42203ca811506163453e44058c2e25b21f7c0cf01a229921e2d4a329510686134826b06ba10fc9cf89c8800b037c3648269002e007c1368267004a0f140f38445200e4b6ca4187570eb6272420383b51cb213d41f78ea1297a0f8c1029223080a147c0d0882929da001483b9093211e4ccc848451f802e00940778a1913a23ccc52e43ef84d2099c4198823210241dc8469095211e0fbc379804125c9101e06f83c5088a401c96d875713921d6ca4182670a3e101c0b38713107e20a43e7471381be27240f389d313da082c425451f906640ba203c0df078a111480392db0eae27243ad8267080e20a4a76800520ee147c849440781be0f14222900725b61d5c4e4948304d23f14102840b034240444e843c584d2005c00f802904ce009452c8407200603bc21d81990e261f8c4168841078a0b6c059851513863f447e68fc11fa63dc43788e2f25dd270e4f7836b1386273c0b689c48e2700a400b819904ce403c8178fd5148e3e32203ca59002e00a41338025080e0664389900f205e3f544f7880d85fa03dc7c6471394b2101c13482670fc60f1438992db05b610bc057886d13e51c4e3ab8713101920fe421883f25b50f161e2902a8fc720cc41b92da878b2964014801703323f144f585b104ce3ffc1e287e308191f3e7ff902b205a40947e286f10f9e16dc1e29175081927ce51180df09c63e244fd8b0314c2) (ReplayFast.packedGroup 6 0x145c7ac803920a201a4824841f20c21eb42a1833524821b1c09a88ef1f16242c90c837305fe419a034c3b11f6200e482884e307623ec428b8f590072414438b87a300d2028c7c5804302824aac830854907d901a63d1829507623ec401c90510a2e3d6428a852d0a56418482d8723213a3fac034888f05ee0bf48eb8f8a852b0ec47d885171eb204a409d8f8b00864bcc1d88fb10072414446f90c5052a138e2bb906c852b0ec47d885171eb200e48288717066e287c4bb82950a5601a41f4905b123e3faa1d8c1350a2e3d642718f8b0086019419a803920a201d471c90610a66266408188df11c622a4485894306e602d43d487af20ce41d40ac86f5106644ec1d8802c93330bdc17f8a188a67019419a906d12ee1e8c47789990d71138e37982fd025a02dc2b384e28a2f145c824852f0a66418428b90490de6017c09e8a0d1ce62b1c836856505ee286691590668a67145c82486f3006a14d47af451780be00e4828851720c21c442998977248241b4476c5771f6114ce01a88ed218a447c299930b10621454508cf8b138748648334517806a017c01c90510a82145c4e18fb1066a015c44d8899223e4314418829720ce1ac490c92d31f15270e01c90510aee28348364517807241442a086f90e46017c28b8fb10aee41b409e853912ee416c4798b31213a22847e98e291fd5145e28b853920b5145e01c90510a821c8c01a909d1fd6278c16ac845207900e601c82d50a463d6216ac03905aa145c82448398f0220e483842d5954e0b5201cc9c300723d624e1c03511eb04f490442d5a0c20b5429090608a6700d4373889911be26240468b2106de1cea16ac6e7234d00e601c853320c109ce93f8e42807347cc7d880391f16010c93e814111be4bcc824854f2432419c16a86ed10620bfc81e803d04e63f4c1df90c920e100e647a906d014641242a78a11257200e41ae883125de419c83887b310660b544e14a118e3a229483087af20ea20cc93e907111be4bba452c7ad11490fb61f68a1900e22c64059905b05aa0814508903c9433414416a91451fd50fb6147807501660b5481e8a191fd6102c1f68b79143e41b42bb81351f61287e47a9051141a3d6403a87a30e2e04a409a813b1f623e2c021820920924aac830854901660b5481e8a191fd64b34476911f25e528668e7820520b6284695e8fd2841301d41ae826f051e107c2a1906101661b9c4d782d9041201a47f54a0d827a28320afc035047a3ec405d8ed304d201e40168b0702be3a04824852f1c1648c48284a0d867e45ac50745fb8f3e1c2c134813d0a76382c2fd873b20a201744c88feb114246c40488fd303ce07dc94d8a038bfe416a4fdc2c505660c8c816901f23ae45e47d849f38e161e7429692571316440437290a7179a000401b900d1eb20b14159902d135e407a4f8c6e5059e0b1415c903d201a407c02c92bd262a3fac4f6cfd313c2262a4f2d1b11fa527360fb81f11fa646c47f549c3a07a40b483a84c9095e370a4e0c6830fee21b49d687750ede217c423845d0e86461c36e49a78fee500a4cfc37f21c525d624794b8926f17447404917802a00440f0475d82ae0fc40f581b884eb15a43768275122e1d7247bc22b15fa11b2458c4a506fa50e445848e58b5a43fc94248d9892e27fa458c4a505d20d44153848d11622bf41158e989163123425282e908da078e89681e2914f11d489c4893887a4dca0f6c475126224cc85d88c9216607b411a4353894a0d4a3e7c4270f9d1ec61af87b080073a9c00147978c261e5a445c62f2589135e23884d6908311f4568475380be48ea22bc4a508ad0f963a983e4907f1a0c95b482589123f92411c5211ff11f9e2328c068fa711dc9a043b788f60eda3e8c2291e850d4e1a98eac8f9f129479547b1892a358a390d127168518ae24390c68bd71e1485e44578706511a225c47112e910fe37a9378880f005c92943e588723ae21e2c63f0e410cee21892d8860b123c9684303893e1f4a180c5a30c562b1216dc7f71dfd008624b802084c3296c351415986ba29bc078c0f1091a0f140ac40f1891a03c20acc26b04da007c99540ef88b61ef206ec48b24e902e636b86d1003e45ec1a0801f032e41bc1c780b91eae051c7c3843f028a3ebc05b8267201600e416d8065080e0c047668ec906ba03bc248845b04c209b419d845710aa41ac2718303060a12dc492893308961f441dd88c911c6239447388a7134e03743f38679046a059c0ac83e51382222a271c03909c5115e13390fb14da0b4c411443f8dae1b2421f40b9832e41bc133900b080e0d0400f838f05b603bc22d86d70d92005c01285eb0682007c1c784bf018e43bc05c8a5f060a11ec50e40b9818e43bc1a0801f032e0b6c133900b071e02e419d83011d9a3b2424884568173099c8058035003e065c837840706820e3c07786d70d923ebc0a18f870f6202e421fc569087d1ec61a0801f1f5e050c8778349060224041c78ecd1d920d7425f8491068629dc22bc45705ae249205cc2fb0172138e5d38b2088af099c8058035003e065c16d906f080e0c044808341071e0d74248845b08ae112425b89371126138c7d783430692050c5418a531f0e0c1c22587b111be431427344e384ce402c0cb906f080e03bc36b86c9002e009427185eb9f0e1df407b90650d0e4fb44318467208e)) (q (ReplayFast.packedGroup 6 0x40f40fa853b142d04b62e792f8807b01547d8808920c23f4c01e80390dce407c0968f590412419c09a898b223e4c2c20691471f1641c481e8e810fe217ec8364135a0c204d483d9050826b3d64830853b0aee04d2104cf590072407c830803d04de0d743d3883111ce447c450898b0a76426c4f4870b1fd641b4a3b9324825b4184096911f1316082483387a704260bfc8284213a0ce41842bb821284131b9c37e8e4314a24142096d30b04c64aa47c540558112418402a900d0dce04b41048f590a86414441191e71c850826096851500aa403401c901f011241847e9803d00b604c402b93210412226c4508f8b20ce447c4c88e81081a41c43f88135a0da1c2c3cf909a825b01548068039203e02248308fd3007a04d4198833920da04b483387a71062447c4c582711eb204c410442719fa600f40449061057a44a481e83e905fe414413890d11fd641c40f5933885ff1b9c387873884e340f404490611fa62cac895905a841302248308055201a3f4c01e883111ce22843d38039203e015c71492170a7a3fac8288b2b20b504b602a900d0072407c04490611fa600f409a833920da1cac198835d0dfa48647c5812d2616239c45084f30022012488b8f5905c238a41fd8fea826b04d47ac81310412419c90c8f8b0f5a1b1a104c7a710620bfc4834135809208247c5921920ce1e9c41882ff11c6242c09a8372842726ec83642098d8e1e9c1044055811241847e9805500663d64159821280ab01547ac82b300aa3d6404490610427407c92088f312a204cc411905082671c1452840558e0a015404490611fa604c405981f5207a0ac480f924111e62284a7994ee8167448428a8a1681133f4c1098fb1011240b409990510166407c01c81b5869e4032059c41f1eb200cc975834f009e40347c582fd057e40f4059827111c24cda0a5d121201904ce5538fd3011240b41098fb100ce04d40a58f590066148c904901f036a211481e8fbd05aa226c358911f026506d6109808902a23d648168fd30762416a0a5c5150a9e152c7ac905b006648240fb901f0116226c44c911f229e13fc3588133857e0ad481e92cf2019022604482d31eb102260a58fd304263ec4099803300b60b4416382bb207a403480f80b3077a022444d81b5223e3fac13b91cf0d62414416ac5231459052e0a58aa71eb1052e82d82131f623f4c042805b006607dc16882c7207a087c80683bd221a14e404582d51136414488f854104ee2c6c37689c302950b5602d808b1132453c8be82bb203d084e7e9821300ee01bc03d80791fd63d64828901f066e403416a834d858e40b216ac0330506416c71982d48427084c806834d20b6152c890434d842640341a7834d20a10d3e02a92ea869b084c80682cd1eb20ad480f8fd303ee00cc02f852723fd084e7e98213203e0aec81686f9069a0d3c82d854b05823d6409e82bf207a02cc1ea8fd3207a0ef47ac826f20e20f8c5e28b1700c208548e79050869f3f4c109901f069a0aec816834f07da0ec63088085027a14e40fb8b1b057e087a1a7c6111fa60d3415d902d007a14542a785411eb2414409e81f700c2430c705827f113641b4833911f069e1ecc15f90b1207a2c54591836304e10d3615d902d0e4a09a401e8129069a416c1d885150a9e15047ac815320a207dc0308e0b04fe2f14836906720e21d7c5788e8087630aec1a6905b205a0ec41f6c2c11eb10ec6094803d010a14e40fb81530122486444d9067223e20c21a6c129205a152c1608f5902a6013c90c92eb20ce414437682ff0da9084e01c902d05a63d641a690510a8244bc2bb85e720da1c5c168903d042622ec29c8a031fd50d3601e82958e3a00e481682d31eb20a54291931a866f00e481682d31eb200d437c801100ee01ec7f590510506416c2a5920323ea13d47e990710b6207a40ab88b6852b00e4816806920c20b4c7ac82d1207a0a5428a85230a72414482d912f0aee480c2ff85e720da3f4ca378fea852b01a48308039205a0b4c7ac82d1207a02cc01a805f011e226c44c911f0f0241c419b8fd32192150414a433780d2418401c902d05a240f41698f59006a017c059808f113e248c44d911f077a09c413b82f70d621bb44db906706621efc7a64295a4fa4142109c039205a0b4c7ac803500be02cc047889b223e1e048388899229e1be476985e722ee41442a085750ae2172427740b383f607d482d92031fa501a601c902d04263e2c02780bb0286384c83387a5052a3d6403485150a6e416c16791591632461419b903c80d301bc01c902d0286013c38886e70e76262c4c4911f218a49f4828854301660b3c81e9147259a01a214ac2131f1600e481681430176384c83387a5009e00d429d864d1316447c9788262842703ec01c8ed11daa084c7ac805f0a7604e44ae8a7e84271c443738039205a01bc0a2821320a2148414a854d20b602c4167903d13464ac47f58fd302b623aa14ac049007240b405982cf207a0a5482d91591632488c19bd0711fd623c47e942958e22268c9588068842701242bb854320da09d4104d1e120cd01a67e982051fd500e601c90510a2e3d640349049083e41843d682951f6215dc8368337041204a40a0834d1f15082603490490a2e3d6401c9051052a3ec42bb906d083e4184024854300ea0d74137828f0426082429b905a852b) (q (ReplayFast.packedGroup 6 0x4ca4479406180660164830920320b600d480682cb207a0184828859b056a407a030c05920c206d401ac03500660164830920320b6014c975905100c2407c141871d1fd60b547d8807705290186019805920c2480c82d805325d64144233907100c20afc81e40618de200d472583bf261d016602c901f010200f439a80850066156403085d126124032030c059203e0204828870f006a0b547d88079025a2f048164059816600f428a808500b2403419f80692219016602c803d0a2a0b0c81687531f16099c019805907a6146483386e1007a1454161902d0f4e1f947d893090ba2416c4e68a1680b31c4401e8515006640f40308ad5205a403413380b301123e2c18c89cb20e21b8c93c805913123fac8a791b10a2a0214886917d012241440fd853f20b502ce388803d0a2a04cc019408980be14547984061a07a1cd4042835d01123e2c16f803d0a2a020482880612642403409b807d1fd607bc0594089827204d4040c081011104e61ae8735010a0b7a09ad051207a04e409b807900fa3ec47f5813103de04d40a5905a82730d7439a808505c104de096902d011241443878269007a1454158903d02723e2c018813722bd04e6828870f007a145409c8feb03de052c82d88890b624c220a5c70f007a1454019893720ce22b48614139806646c47d88131026a416c2e89308826b4144387803d0a2a00cc0fd809102672284233899124f241c2096c08920a21c3c134803d0a2a00cc769812d20da1cac1a382af201a00d416a8fb1026604a409c8f8b2362096c156919e826700d4a26412d81124144099905b025a0bfa099c0610066174472288ab0dc23e2c7409066825b07ec2ea82af20190226134803d0a2a00cc29f905b011241b4385879d025a40b4157900d006a426c4c888a121423ec415b903d03f6421c98f8feb23623e2a096c03d011214fc82d87310a2a0d7450b82690066014c0fd81f1207a3fac0ad8b6307f600b415691171d7a50ba044c03d0a7e416c39885150066022481e82b7205a285c0f88feb16c60fec2b982ad264a4302044c03d0a7e416c28a803303f6285c81682af068e4034883803507d24ce402ac46720e100f601992f7007a104439a80332192213201ec033219241c4371903d007a403413392f90b62174416182c90562416c8168f59203e14f402f9317135e26244c7899120da431488d88a124821d4c7d88f8b0aee46c44e685e90c4900f681e803300aa407c97b82bd1eb200d415b902d007a00cc769905b01123fac02e81f1264209fc508408984d2014c0ad8b63040e01f41fd81e1005a1a5c441855f0b95015681e803d0066432483886e31da23b543888039205a0b3c7ac803500be015482d93170532262c4c48991223e4314450826304ee0a5c04783bb0786126417281f1254500f60198089203e00e481682cf0079022601982bd007b3d6429e803c80ab4bdc019403da5ee416a019c0330266414402a903d007a02248308fd30a2a15347ac8061026900ce019803d0112418437386e3201a04b483840338266414402a903d007a02248308fd3006640348a388e71142052c83891591eb214a47de414b80aa40f404490611fa600cc8069147223e262c099905103d2148493c40338266414402a903d006640b404490611fa64c341628f58826700f429f814b007a14fc0f48055207a00cc816808920c23f4c3739147223e262c0998f5922b241c439c83371fd623c419ec2b9203d0cde84e87290f3a41b2099c055207a02248308337203e04cc56a433780aa40f47e9808920c2451c47388a1007a2cac7f5853b210d07a602a903d007a00cc816808920c23f4c38787110e16414480f906d0a7e0abc5958a8505720d1c8068feb0bce3d64883914700ba07a40ab83e906790156019902d011241841388033205a084c7e98055201a0cdc1b98f5900be0ec40278f8b077a41c420688e711423cc21dec83d00790ec602a900d0112418419b86e71fa60ec4838912508190ec601e87010b9e13da1b9c033059e40b219bc033205a04cc1678f588267022429d906080ab00cc161902c807b00cc8168055207a04cc0449061006640b402a903d04e2416c01e8f590a7a3f4c373833723ca407a19bc033205a015417fc2b7207909c63888213856e407a02ac05520a20224830905b007a3d6429e8033205a3f4c109900d15aa4ac4895901f0e160fa48368347220d084e044906120b600f47ac853d006640b47e982af203e1c4470d88a1132249e48f6873f20e2419c0fbc7ab10aa41d202acfd320b600f47ac808920c214f40308055207a04d68bf8fbc80ab02248308fd320b600f47ac8033205a0154099c2c3201901560fb85d4807b416c01e900d00aa00cc816808920c23f4c15c82cf203e4acc81e4055811214dc830403d80660b14816403380aa414404490610f5a14840449061006604d48ac90710dc60154828870f0e762624019803d201a01540999050826b0224019805520a200f409a900c841345f480f4135a0c21eb482d85250e7e2624099c2b324fa407a02ac033007a04cc8064033807a403402a8fb1011241847e98ed31eb200cc09a820920a2084c28a853d25f2416c2e685c72461084e7ac901f00be418409e808d1132431483c84e284133d6409a901f011241847e980330a5223d209ac03d201a02248308fd30562) (ReplayFast.packedGroup 6 0x3ec4110833c80c300cc3ce906080630064824803320c21b9403080310e7a1cfc13887ad205900c603a905100c2006482480311eb200dc01990610dca262c4c89101114202247c5914d2142419c7d8857720da1c2c3ce80a3205a3d7c2fd901e81470064824803320c21b940348f5d15922f6c806804b22c63f4a044c03320c20064a38904880eb006482480311eb200cca52906080c300c47ac803320c20064824806100ea52948284061803241240188f59006e00cc83086e5113622644509101218a26448a693170e7a1cfc833901f0e161e543d6906d205a1d7c03091ca80eb40f400c904900623d6401b803320c21b948508f6d1f623fac2bb906d0e161e7439e90a513163e2c880807520b6434c7268fd3203e09a48d8407580623d640199061003241242ff909d150a1b4480f91b123a601ce0fa8fd280d3017c109406180664184198834709ce407a01ac03304e24182018c03320c200c4828870f006a407c00c904905660af4806903d00c21e6495889ec80c33fac035803320c2006471a9048806300c4030902d006a407c542803320c23b4c15982bd201a40f40348f8b0f5a01cc836856f0bf23d9c00c9049008200cc83086e52202447c207914704ee16c47e983b5041e08f40ce4073806641843d6801920921c2c91e92ab13123ec44cb83390d7101a600c80a3209100c6030902d006a407c00c904905664034018905b0032412401a901f0566403415e903d257a3f4c019906100c240b47938a8500d22784a3640698032412482d82b3201a0af481e933320e20104034807304d2506c30485ab0b5200b405d80751316447c41890670bde395a03ac03320c20064824923d0e7e41b43d385ef20cd01a60199061003241240218045008e3e2c7e9900d0b6a2922030c33d006b00d480682c5205a0184828803320c2006482486e504e5018601a900d058a40b403480611f6101a600c9049006638e48304061806a40340309067058a40b401990610e220064824857720da1e7c91e8989218a27ec43e8f8a80c300d4806804704ce00cc83087110032412437280610e76262c4c49101218a17b47c582c5059240b481e924124363ec47f5814123622c647e9893d20b5018601987a520c100d60199061006a262c0304035806a414403a8039205a00648248041006641847699101223e098c17b80690112419c8518513246a3e2c021814701e603d405f93ed047a27c42fc905a811300cc83080192092010436d406980324124020910100d21e5401c902d00664184388801920921b943db906d12b608847c592ab1f6101a60199061003241248a6906680c30064952904880ab00648248033254e418201ec6d30ef900d600c9049006641845eb803320c201b49234033807a3d6401a8033203d00f601e903d00aa0b2c8064055806a407c01c902d007a0b4481e403d806a407c02f8019209200dc01e805511e622844a88e4d011e416c0f78feb239e020202cc0192092139401f85650ace3f4c83383db1f15015602c900d006a407c00c9049006e01847d880551fd6278c1a64055806a407c02f8019209200dc030808500aa4144034910d011a22644548fb100b240348e7807f20b602247e98a090d621bac4c19067205a0c6c915408984ce00d480f805102b600b416380b5205a0cd44a1406180aa414402c900d006a407c2bb906d141e0d3202ac059201a099c01a901f00be0064824803712f22e249028feb06620fa4030895311460154047808d1fa6079c094805102b602247818bbc811302148864061806a082202cc035203e017c00c9049007a16747e980591136440488f810305ee0182040d17d20a101a680f906d27c64b82030c019209200d480f8039205a017c01b880f15da3e2c833804b24562b2483692df1f61016601a901f0032412401e80371c9a421c82d8feb239e414401a901f257220e201ec0190a5e412201ac01920920b047ac852f003241241608f59006e0afc81e82bb205a0ad4806806111362274880911f121620c4081878120ce0bdc8388833245641d483687a1095e0aec81682b5201a0064824933b1f1601647e982c11eb200f401a833906e9018602c8fd3003241241608f59006e0afc81e82bb205a0ad4806826900ae421c7d88feb236200c202cc01920920b047ac82bf207a0ad4806803d0a5e251a02ac51d1f7900f67ac813d057640b201ac019209200dc3798b2105ee2bb4833922b20da012c7d892f3017604a40af80f68063028c7c5401980323d640188aa720c100ce16982cd205a00e48064031806a403400c8f59007a153482d851500624144387803300aa26248a785d710463fac7d88069203e09a415c91b1205a22947c54055806a4034373803d0a2a00c48dc9050806b00cc02a803d0a2a00c4828870f00323d642a6905b006a3fac2eb89511322266a01ac0191eb200d4159901e806b00647ac803d0066056c102803520e21b8c0388515006223ac82840358bb223a2018c0191eb2107c2a1803d20c1006602c9061006a403400c834f20a10066019805920c200d480682cb207a3b4c02980611fd60ad480f815b2406416c0fd82670a4e02047d88077236200647c580c300624c7c28088990bce431490283e903ca09542e59308810300d4806805920c200cc15a901f2406416c29382cb207a07ec1a68e310262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96e247949c84ab1da443293be847f1de43e4423d88c6439a110c6450d51084e1098221176a05dc5f8422182da05c462e4213987e2f4c0b78d7c84231bec02fc7610049000e001805e80af000c02b4039800600e2107c0031381082600188f6840f000c8d8409d800602720fdc0032275068e00181a283ef000c3c141f58006397a0f8c00309a907be001821083d3000c70641dd800618aa0e9c0030bd506d60018e5a835f000c85441a180063aca0cbc0031dc905ae0018f6a82bf000c396415b8006074a0acc0030fb1052e0018f08828f000c7b2414580063d8a09ec0031ea104e600187ce826f000c78b413580061e12099c0031e2104c600187d0825b000c77d411980063c0a081c0031d7903ce00189dc81e3000c3b840df80061e1a061c0031cc502e60018818816f000c73540b580063852059c0031c1d028e0018b0c8113000c3f9408180062c1a016c00315f900a60018af0804b000c36e401f800600b200bc23f0482116c002c6592269000e00180050102007ca194005810200a44d38e51088a2882001c081014628a40018081002e03c40024017816a219400b802904da099c01284892282066c70c4025802e00a40cc8025153a05b45024025810203c41338fc51f8200947b882fd14dd009604080f1002e009407b4003816a020400b802904ce009450e89f701e2297c001886501120fcc0cc8a9102da3f0417e80f71ee1022604080f113ee287400b8029004a45040cd8ab901ee02242bc4003800621b4059400384ce02040788a5f0006007c872848903420fca05ac08120120d02059c08101e2005c1338025205e403c4068158814703c406f408f88e20fba040c081032e023a048c0db1dde34ca047c08f010202441a0838f1dae439405c838104ce403c36b86c9002e00943be80f720d209d47c64091811e02041c08267201e1b5c3648017004a12343be80f720d23e34183856914c9023e04084bf0102024404780a312ea09a413388372295028e04080a3016609741ae80b5016e2afc50e8a77156e299c52f40b785ae271425b40b594de2b9c49988c91a6628a2059c0a306ba2b0416b8ac114523ff425b8933119229bc6998ae681470e3c1a0409186821b5c3648090811f02041a086d70d92023c048c38f0ef9023e1a08147028a09ac133808f08c24a3c0d7832d289e38f47638a64811f0d040a381450dae1b443648017005243bc04790e50f7615fc52882cf015602444e891dd033502461a0814721de005c01482d3015606643f1913313d5023e1a0814721de051404086d70da21b2400b848910b2215c1c180af05a602ac2798793002e00a40cc92910bc627ac3f1408d90da3e32044ca5f143a036c55b4081873a0d0203ad0af03523b8a039c613227101a6321914880c312a4995405f95e2015a02dcfb31eb63e3202cc5a30c5a1a54286892080831e343ab83850082016441687ca80b3010440b8813070a1d5c96d939a80af1a145839110808309742d1862d0d2a478c302850f13820e143c68029002e39441a9844503b500fe3e5875f0f9900e608f8119005a074c9c740378eae0e1401ac2df008e0b62019c40107fe11ba018c8531021006603180b7110900060199061003241242968019209200cc83086e500023d6401b8035207a00c444d88a12202447c4d289911ed248d40b590671f1641d442a90710f0249e480686bb0fc20ed428c4031806a40f40198019000200c42aa8039205a41247ac803720c21b948508f6d1f623fac020805f203e09a401f82af20da403438589f30f3a159c39d8f8b131646c488f91471fa501060198031003200042aa855b1eb200d481e904920c23db47f585ff006e42847d8808f1e62079c0fa8f8b03ba279201ac0330032000401c902d20923d6401b9061006a01a4020898b132244044508e411ed248d404690671f161644051910c808300cc00c8039205a00d4824927b20c100e60008f590032412401b80411322228402b8fb11316440401c901f04d200c401990610dca155409e92350aee02340488f8b20da01742fd8feb207a46c40394055a51244d2020c03320c21eb4019873f20c100fe02d88ec8073006482480011eb200dc01990610dca3d7a000c00120ce0154816803f203e00e4806803320c21c4400c90490f5a21f471c8f8b1f620c8c8eb40018066418401f901f0e220154816801920921b943d3873b0fca262c4c48fb1220249f4828914d000226bc271403f80aa40b400c9049007e419c2b2832f00c100fe019906100aa40b4018803f0e1e41443d6854720b61c2c836801920921cfc4c5910105664034020915720e21fac2f7403f80aa40b401990610f5a01d40188019209200cc83086e50e764b544c4914f0aca21f48338f8b007e151c82888231f624aac8eb8323201900fe00c90490066418403a86e50e7621f47c5898b2202447c018905b1ff600fc8388fd300b24034058810305ee010c4a480af297501d600c904900820186159900c80ab0064824803320c21b9402a90670f4a159403090a700820b14806406180664184388833c80ab0b14806806120da0ae480f805500664184388801920920104018807520e23fec82d8547010101d63db875f0066418437d81f700324124019906110fa3e2c18f877c80c3006482482c5201a00cc83086e50e16018443e8f8b2556) (ReplayFast.packedGroup 6 0x103c4df89a5040e2a7c3f0845307a616ea103caf5000a0ce433a841f040e18741e987dd15a6110c7434305895e4eac57a84af000a0ce47348a9f226e2ba46998a710ef20c12257c2cb15850f0635f86b507821f8220ec7ed004910261d7841c85970ce4433800510ca19d420482cb08022c2c5038453153e107c734861d11962b4c4b182070fba3c82229c63723121c343fc843d0146113640b884a85970ce44338b0b05962194207441f8672001473481771196258c1d8440f86722bd457d8613083e29c42078ae8883f001426994f71e821f744d48a9e881f001419c8675099a134406d8d33119a232c4ab89630ada0ec43b481770e1a2a7a165c33910ce21940028675099a13445858683275a4d843b48ae914e2036c1658d3288131024206c005067219d426684d116161a0c9d6914126c21da454f8ae914e216b406d82cb85962332204c2d115e9100657a8b0b250218b41ffc20f0eea1dbc1fdc81710260092168c339000a187c16843f385de056a1edc167107d0ee64388be0857f49240ad42bb88ea06cc34789ac85731dec431423b892a0afa103c005099a134c0bb85c2837322f40dc40a5814a3ce404d801e80f708ec0c983b9040e03cc03d82b884bf1a5c05b825e800b0aec5828a2b07b6001426684cf15ea18743098ad315f6140c029904087df1d54029855087db1bdc37a897487d7143ca5343db800a18449dc8a070c322bec02fc48f22661a1411385a3000601648ce943f1026017a1eac5db287e13ca1e9ca070c3e2bd2027c04f23210f0e57d861315e90efe0778242877b02ec10b8f230086007a1ddc18725864f6c0f781c9012a085a1dcc6970b461a141138259235a48fc05b43b1899a134c33885bc87030e7432a41c78d2e071a1bac86d016618dc40b91a2838f1a1c08a8259235a50d407080b6800b28ac00281c68683134c26882250d1a48a20e3c1c715d10cbe4388ac2838f071c15d8b05060b163458541c78576269c0598053160a161c57d8ad30c665072002ca2b067200140e393ed0d16133426984cf02ce06140c4817b0682014c56b85bd12be25a42f981a5099a134c26881451482089418241c7838e163c4f341c7800a4ee419741bd837a071c0f7432f800a0cbc029834106722bd49f690ef04da02540b380c7099a134c26885bd12ca255c1b98a410ada16342c38769149628f408893bf0a0e532c2aa4373a7da43bc0708353a86a0c7a1a0c2bb06a62bbc33b8adc865f0cbc1a083538ce219cc56b4341865e1a3c1a0895512be25f426684d309a243bc9f680c702ce16f456b856d04aa1a8a1a0c68f044a134c268892d00a6133475d432f8d1e089415d84cd09a613445778add27da014c33b81670b7a257c182cebb12590b560868107003d09de26984cf065d09c6254810304ad07a61b5808e800b001450340798096129c34282572182073433181ef04e20d3a025c10d2845001613b81ab000a282c0d68a1b094e0ee200ec4d309a21a8c00e897d089e11344964005867209dc16a81ab035a00141a081a50096290c0f48aac8097012c4328304809706ac0d683530d16012c3398a41034a0dcc03c825686e71a2c0d581ad06a6012c33984a715550d4e5a281a5146a2a3c03c926c8683069451c8aa503d3129c9564079891e4fb4079807b06e5012e2388419003b134c268826108a611549144005890206ac0d2800509761a141a08a42800b06ac1a981a50356001403c8481035a128c9379135003a19640f48995155a050c26040058902064c0258a43048a128c0024079834a06ac0d6807924de271c2c78a4080f3069400e81e927ae290a00ec1a5003a01ec03c8373033e48dc5564373899a133c82085d120990d4e9d58a4284ef0d4c19c8a2b0d1650d44328aa9091e13348c88ebb1d6e1a7c13b435386721a2c26784d30be622444c086a30ce62ba21a7c081243d014e247868721ba277c029846709ee1bf44ba434d907a210c42f4299884e0a621a0c4a3000a49c219fc39f21e10b5616a8a2a867b0e7c88242d5899a134c343848f06721a2c33882d512ca25844ab897f0d4621949df876915d2133426893b70ad90ce658282bba6ce0aea19bc1a508110aee15d8ac284ef134c2678276865f06cc66b84cb0be50c663f580de857721bc15d86ac859319fc9de42bb8c2218c457d82c9149e0aec19742c986320b2451543198c720c62164c86f05910cd687794bb14410aee34782bb09965342197c645140d0c7e0bd815886332bd4308864505a2281a17fc47508321f5471142fd92de24e216bc417145d0b569d884ba85a7186c2f942d1899a134c33c816f15f2482a0ebc3a703ad0b3628194a71d3643642d485ab0f72503c09a84ed023109de13b896b0be50b2e4ab856c85931a4c34086aa8587089426984d10cae237412742c1849e125c56142bf86ca3cd2097c22509a6134432b88dd11a209440978236857b02b410d42bb89a6133c0d585f285731a5c9bb42b788fa45c215ac5c10c961712158c2e908ba0eb4193899f009a007a14cc3a7212d0a561bf80df07d50a0e8c487fd01e2399213fce2322ba4c0a001c0590d2a1a14113862d0b461814287919d0aba157c001427789a2134c495427588e205b4922823084e7123c343938a84e307bc94180c484db05ec0f7426b80964bec0cd426986f21d02133c68d19a1)) (q (ReplayFast.packedGroup 6 0x10ec1d845c5904220b41f040c5818a506c2b083fa8b87075405b8af7018917062bc8be508262f722ddc1190b5648c4a5345b58b2a163c6f2459d8e8e1d3c012459b8a1a205c30545978c46187c6f445918b5218222bcc417083235b22bbc813081915d63b983fa8ae316546de437985d20de42b84573a43a15f22b8c48b2245027e0e5809e8adf10e41bc827901364fea2b6c6370a0642aa2aac81b03964fc22a7c4711211148e0e485228a9b16646c440ed81ca03b22a5c779133d14a633885288a930eb4995454381e2074c3a587068a831664607453f8b1e37da29ec633171914ee701861d1bdd14e62c78dce80bf18b402f45378b3253ec299c58f1bf914be3388673198914b64138aa88a1718d428545298ce637da293c43523de1fe489b93a1063652f2292c01f0c6e142c41685168a4706fc00f45178c6a007c04e93ee8a0346ec0e48e9a863f50942319427038a046c0ac831f27d113fea7b9361104e4f8227ac42526f60f8a273c27921be0ca442a8ec4807b0f3c99389750d8a00f2272cc0909c7187c6ff415d8046057498044d9a7fe14644ba43418d324b8c09842c386824e9c16144d5883205b479e44d3a17611c420c8e7085870b0c70344d1891a4b42161c341175219fc43782c30b2e37aa267c67b05fd0a56436877929ee43e43f5829486830d0470242738f822aa44ba87b504e50d061a08ba8899b187c89c4335934e0cd2265c7eb026903b6076801e87b70f6c6eb44c784ba33521f3c687030e1fe421e9437295e277a0b0d3ed030a0584877400f87ce003a25fc1710b7d113e0b881fe881f109c964440d8ef61dcc0124181884609e41d381811cdd100621787f91cb90f6e4338e068303109472a915b05d6060400f42338eae111491288510466213a138c29d01364c4202ac4a905d2122c1ed805504e2040c0a591b5218101560dd817b00a90fc623c823687b7122ca1843d9888643b21e9c37b23010f0e1c893128783481ca1043b184f20b7441983e28683163c6fc4075892e01d219fc76b0f610ce63ab8848865f124c6db4019892e3352002c0050031003e002800e85a3001444042cb8fde1fec09a42c38c824da2160c4951ac1088643c822084673ca4397829b103d08861ca84c6840f105c742413b89b204ec1ec41e18cfe21bc11041b981e20ac20b0c0e5063d04be343947c81171da4048407da20644f2018c43d1e0d00360b0800c803b128c34c825b2181003603e81e0800f1fe44388c02800b0b2c5858007000a21b4207400585962c2c0028a0710da1032002c00715f60cfc1658b0b040e001419c86750446134c268863f089e2b4c30b9229001721b479f4007800a002c5618475000e081c19c800d15ea09745448495003a0f6c770401d80162b0c1658b0b000e003457a825d1512125402c8207000a0ce433a836506be279c53894630506281c5228a9e801b001c002800b1586081c1688a071e1e518c54489e704762ba2003c007149d002e00580070dde293a005c00b000e001419c8675149e281c9d58af502de0ec44b388d10f3608cc4f380d115d1002e9d583d2800f12fc002800722822a7c23c85b1025e081c19c93ab107e10049688ac302ce123424b8ee106da29c2003c0050786002c0038475065d002e1e18497065d001e1e1801d065e04bc2f383390d1a081c00286750d7e133400580070d7a1ad4267800d216626b41618e9311aa42ec75d8ebf0c0623244988001046e08d416081f90276201c4d589b1223e269445192d307823aa4767870325f2183428a808b1c2d00361e1801d065e184419c868d000a19d411184cd09a6133c26881a5001a00c420881f3140e086410e8167046a231c4968ebb1d7e150c441403186721a3410380050cea088c26984d1096a24c4496882d1d6900361e1801d065e04bc2f383390d1a081c00286750446134c2688001001a12d44988933125a23240188234801b1afc006800b0d7a07cc1f881b9100d00c600083c3003a04bc2f380311d6a20dc57a85b71d9d00761e1812f0bce0ce43468207000a19d426684cf06820c447618ebb1d7e17f429f8ed525f23aa400e832e8063002c35e83f10eba22f4018401d800a0ce433a82070d4625fc4648235046e002c35a801d22721d7496b92d2898302ac10d43c38672081c002867507863b641a043c3840e133c829812f0a060f0a1e9c3d306710f0e19c8ad30c3a2bd2160c207291109de24684ef224e1c0442e412f84ee04bc1e18338825f09dc19c868d040e001433a822309a613449d584c10cae237449d88d115862bec1608475092e534425a90b50c2e06940978a070822059c56982bd13cd130613b8207000a0ce433a845515f6185c2609345140d1306569844f889e12fe43682cb161512be2469132889f1fdc790427795f6113c2d88005067219d410383410d1a1a8c4be89690d7e134c35e86b5099e09dca348809135626943ef9082889f001419c8675040e0d04227868d0d4625fc464823508aa25844be89690d7e134c35e84cf15f64d1413b9469101226ac45a89a5095e39a457a44af800a0ce433a86bf099a003400384d30d6a05e43f085ba857b18f415e441f8e86028a19fc3390d162bea182c4a3067d081e10382cb95d2163419c4207895e4eac1828af51196258c1658865000a0ce433a86bf099a134c35a8b0b10d6) (q (ReplayFast.packedGroup 6 0x429c40318ff20162017c55100921562000c031005e000403391890eee037c1bf81d300d71d0c3e540678002462401887e90a0214f45c6865b102e4722018c5c7005e14dc00084850ff2176401883a710361294213809f25ce01661f0924901f100c6017825d0d2a000429e87f9231200c43b9877b081a0fec09b850d0b36181490e858500ee16ac09681db087a3bd2018c537005e0974000853d0ff24624a1b865d00b24b0c21e8ef5025a395c09b8067005e0004a1b865d0a6e14f412e805925861fe421e8ef5025a395c1749189026e0a1c85b83470bb220a401885e30e0d019e77b8b8c80b350dc32e85d905d2016472b81231dd20d2477c81db0a610166a1b865f0d2a1fe48c482e9090a04dc3c88287065a42dc9c2826b06960c4c88a84fb07c500be000805900ce1e548c4862d0c66178c2a187090e861434436904b20c6414c372851b0e6e479c01740678a7a016602c8001231210f4033806b00e21d54743884f0ff6205c0e94071887a46249bf949f00e2205c2a14071887a4624425884f0ff61d0c0e9406b90da019e00080592312019c5c681d700d5019e0008059087a4b0c2008067104220a42ec8ef5171a145c00d91990063000421e850302561744102803109ee1542033cb8d0002016421e91892392196c3fc85a880b3000403880a90b461ff40338059102e0a0a02cc7fd23120162033c5e7171a1454281809d20a6019c4a889910bd902a60388001015246240ebc8170a0102a60eb807120ba1d9c2fc800080e300042ec8537000202a42f48071105a20a440d84850a0604ac8cb91cd01f2174490685c480e300048c480a90bd21a542818e4f2392196c3fc8071109a109c5de8572815300048c485eb102e02a428045ed8eb641cc82e899b20c51406206870c8153000429b85010bd217ac41688291042140c09581cf232e174413c80a9296117ae00085eb0bda17e68e4865b0fd1029e92a80a68bdb17ac00091892392196c3fc8071087621322f5c0012312075c2f4905d171a1d9c3fe8059908e1d2c02c45e990da2e322f1c4ef0e021c822eec5031d35016602c81d283af075c00085d98d2a119a280c69708cf18b48c485a323ba119c20685091241075e0eb85010276175e2c78ccc8b9f124c65641d783ae171e7a0800083af097400081d729c2140423a85cf0b8e12da2e7c37106ca359a2e3c501000224cc4648f25216a059c2e385c99bee05bc5fe45c78ff24b0c21e81c51dea4dcc23181328b5301c4426456b8b32163c63345018a6e13f62c78c68824b0d9409244ed9b1e48045ee44af86ba44e2233c62d0b461a0c24687f7107e100e99e913287ab19d43388c54876737546bc8e6918b10d163ab833a80c30ba403042cd86ca44e20fbc6350a0103063bc93ac8003030400081bf8ef2063687c94f70fd6074c09a874307221f12060c86d0001029e2818695059a02dc08d94be813b140c829851507d24724562840323fa4082014c02910c5019e27e917d22a6019c81087151f664c948374001800201643168695013a140c9c380a6813b1a540008059018218b42d18537013a1fdc41f8683091a218c0c683d4818318b48f18813014f1034257409d8c5a168c3fb86831d4900060008637014e2e341a2809d0b3607dc562409da1f2123476b850323ee18dc34a9387037e07241d980c1013a0fec8b0878f08cd0d160008b8d0a0618dc05381c525fe166c0fbc65b03ed029e00086370a6e1a542b58b8d0a064e1c8fb848d025606fc0e483b3018220a440b809d296e154420691610afa029c8c5834481831a542819387239248744e7865b0cd245840608253026e13b22b5c0010c6e0714298c12b171913ee246882d106e171c30488630b52103201dc03b0a6215aa1fec22b07f913b6255932a88cf12ac786409d837e140c34a93870aba157c1fd859d013a148c27685568573163c131c5991bf9094e24687f5057101ae058856d0eb6111410f84671099000600085370baa06745c686330b923f2a000cb8d0c660002017c5e722a613f438c806b0b9d00060178b8d0a061a542f3881b270e472432d800107d21454129905d20a61c648a9894f12e61db435981f70e8e13ec831425380020fa428a80710bae4134a0f825280e312343a3883300e1094e9459152805f12345c685030d2a14dc9c3819d005e41747ea8253102e103442e88270bb240fa129c50320a6417428a85e70002472438c865b22a607dc4a587472202418c49e904b09f64c24373900e805f2e34017812b891a140c34a9387158a182c32d8821102e01c62068862805f2e3428186950a6e4e1c28a85e70bae4134017807103b616ac4908605081a2084414905720b2415437484fa80e34e1403b80711f023eac0958f54805f2e34281904d0d2a4e1c28a825d039e07541d9802f104220a42ee905920aa178c80c402f839e140c8268ec1091a1a549c3851505ee179c000871922a6252c88f89cf04a60464786859d20aa1544017930904c640121a2d30909ee463c19683452355178e37188ea8bb317040fc8bee8baf163c2cc8df50c3e2fea2eac87f16662c7c0b68b6e81db122c00f80ed030a091a280c5030a01174616e93090aad173e00086011fd917362cc858f1b99172e2098b7e8a6f14dc5cf94fb0b1a2eb20ebc42703ad1726592861f1749171e32d92c68763) (ReplayFast.packedGroup 6 0x4e5459c80db16bd177659c8b5f14ce2eb22e7cd3b217e32522e2c58d0b1e2c8a2d4cccb0b2632ea0f5c1eb15b106fe633859318b5012620b86b6805f012443682110bda00bc02486010bf60ffc436949717fa355c6c58c6905fe0d7c0df8d1e87af16d45cb41818916060215dc49b057509d620c827483db19d40f643698c5a177205bc369025202da189d1f1062503e623c80f8879b0f5c1e644d9809a13622a5c44521f909c61c28270800f10dc003445390da114a2a2c613255d00763cd801c856f127c15b4027887a009a27dc4970b9d01a6340806888ff12342a5446d80020b0a204c815081109a6174826883eb12940fa43cba1da0ba4250837b08da11fc1e543c3892e26b20e3c47b24d1029e4d38a20809300bc2f6804910ce37f2024c02f009201de6f285931bf9012628186330092017c029875b0aa1012631983490a0617b40178bfd0092029c2d187f706021a0c8e48ea500ee206c24485a909f5029ea4b860f0c02355c63483670b922852024c02f0bda045400083a1014e012481740a7816e51ea017c6730b1a163c2c385ed0786219434e86a1005e37bc5fa8b971a9a0ffc2fc8de91b0205c40538cc3083636941088de917ea36040b88419033a10bc7e340a797ea360420c83ff092a071c9768c5f1a2a0d7c2e2402f87861a842c685870bce140c31980a70eaa1774017855109ee1b7c2a240a78bda029c30686330a060f0c34e88650b1a303c66d84fb069208446cb80fb18e63a742d643c38bda18941e1861b0c1a19cc2c383ff10da17e42fe8bf48c5706942cd45fd9986165c6c0868d0bf918961e185ed0c4a4bb42c78587172e353468a81c726a2317a312c3c30c3716342c38dee878717b4053861b059f18cc28187550aa2177401784f70dfa389c43683c3059e1f3230dc6730b1a303c307c633069203ec306869519b61a3453182510c3e42ec49889ff1b2e359c701857308ce34b2053c633014e163c1a481150a61183624a84971929182e24a84971925182623982608c0f12545b64603892636ea300c4951aad17fe33a847504c117f620c847104c11516826941f20aa47a48a940a78c66140c3aa8e270bba029c1e18551059e151437e87cc8bdb17b46e745fb90da17e22f6c58f1716161c2f68dc48bf3462438687e90eea028c32e813517f10dbe07d836e8bdb17ac2818633015e389a0d1c0fb034a0e340d140898912022442f45eb9b9e17a62c68ddc89f71c343f484fb236646522f2c09118e5178e33986711be917762d186950a061d548e493870aa213a41fd81352159068e34a85031e3a476c0d1860e8bb334cc68645d188ea42d40f5945a880330c42008c4e840b140c9478204847f21b411f45c7927615ca2e2c4750faa13b2024d42b0091170e6998e2319d115de67b8c4a8aeb11cc7a444ed9c4613b22b9c49506be3e9a2b0cc350a9e30ca1ffc62d07fe4eb2259c4730965084634a805f0d0e4fb4a1a93bf15521fa40cf91a50df61fac2d583fd0aba08441fd944a8ab300b486f436f8e1a46243f48775026a1f6a1b4c3691a820dbc66e436986d20d8468542f3a986350a141c56105e502de1b88e1106d63392028c28d00a201344ef40498ab201242f486330a0602dc3aa8551050615dc180859b2612249a141c503014e1d548c48bbd0aea3c741408134816f17a428180b7050615ca1a4c503069116a688991150b8902de2f485030c66012434a82290ae602dc0eb85771c9e44d432d882108c6116c92485ba816f01242f485730236000405b87f90a0618cc8c48695005e20a42ce91c9215a196c91594c48ae717a4037c50300dd0c4e8d581fa8093156400085730bd2012418985a905072ef4a438e4f10520c0431985dd050615448d585448b5315cc2f486330d2a16a489a81d71c9e177422d865b10422e4443145a98ae617a4189811b0c6602dc3ad802e862700042ac85730bd20124037c6330691012631987551c4e029c2a88a7b009215d45de806f0aee0c4c97e45758c661a542be89cf0aea44c2053c6330eaa029c7134577905a210c3054575905a210c90e45738a0617a229ac53523a51566000886d0741002617480088a871a548838543294d151e5928b4b217e2dfa2a2c04909ed14f628487470a79150e88394908a7b205c3994537a242284c1934531975a16345cf43af8e4a1032038c52300e106e68b78b8c80130a9c0dc800908dd06e61d782a903710f2e1e5832484bf095c0e7825f0abe170a28dcbfd199a42fc6d742dfa64a0b7a28bc42521bd13d613c84f48a2b15142a38bce840b1a541c6857f23b6183c40e8204871b140c4b843498d2a15fc2be921d0aba1c9c3c9400180020d241c684c9088200021e1c3c310a1140642e8577109513ee32d865912410f0e2a883c30ab10e361c68000850f213c143885087870124a6a434b8c3e379a1a4c87100010d1e115911c865b09e476290de8627441c8cc860a850f1c0c1fd42838ab2154c3a884f6840b1d943c941db86561bfc19241d9854e07642f241d78c1e20ac303412d8b32163c6aa412b8e9a0f0a038c63515890006038800110ca06fa07cc3a502da4d5a04ec497013902a63aa833a813b0d9404e4071800201c404fcb8b10ce2eb2038c0710b9902767418e3680e30004433853280cf10f43fc870d100215d442540598d06222a000c0011716)))) (q (q (ReplayFast.packedGroup 6 0xc4216bc0030d7e373a102c01d00061afc102811312b2373c63483ff1b5e0b5c6fb420587fe007414a820500061afc2158c6900061b5c28d861f03da3312215cc53282e340c2158dc68da311cc23a8c288bb712d42ed84b88d8f21c43f446bf803a120c43892988d7b2e74a0c8d1c8d6b1b146d74681a2863312301cc0f10ce2fba2fdc805269d113e20a844e8bf31dac1b684508bb70db4301432586da438212fc41503fd000e00e825d0005075634b82290b4618b434187f70cda3a942ed94370dfa4d620e7ceeb039e0754016848d064a09ec12f45d1882e28ea16bc49305ad0d2e1c5834a88a311cc87084510ca910ce04c8150859f163c5924003859e000c33f43fd87fa4d0a167c0030866161c2c782cf163510ce001801d0b0e1ad45fa437788660dda001c58f0005027e68688671a5901061c2878b1e6d000e02080030ba2027c000833507fe03d42f685fb0bab17540ce8f708ba3010400e886509064a622bbcb4b07f3166466d40418082000c2fe40418082000c19540f7894a45c2020c003000203d443685f88007000c4328041045e03dc340434b8f1a442206ec2e901b9000e2c68003008200740edc06b19b504260c981830212043c00f400380821afc339801d0d1a03dc0ed834b0d4616346dd913d0352126c46b891d1bba105c103844907f22014001434b83b603dc346897d217644f42c68dba8007184408b8003139e0d2a0f1c4a5044e122c17480eb03c5076e00e881b249d02be2178383053602bc93b40f780820074035c38b016621b43c5806a81bf076c1ab40418d7e010406f80f703f332e44338cda81ef010435f80df0b0e0b3c66140df803a1a3406f80f70bd2219c6968c731a66231c85d913d216636ec0d1c1a510364fc207bc86521f2186c34a86330d8e140c9c3813681bf007443286df01be03dc2c382cf18bd03de24b868d07fe1b5446390bb227a1b44a0281a281bf037c2c382cf18a1037e00e86df07161a3443280df118e42ec89e86d10b0e0b3c6cc40df8ce6170c8c4870d0eea028c06f806a80831afc00e81f9008203dc0f9c58d19b503de00e81f903e60e2c344811701ed07ce00e86bf03f2010436e897f1192183a020c6730d1a01042f485770b1a07cc3514577892e1a344be897f130e42ec464893b227a42cc4ff81a50ba21b6c2bb86bd0dc310a46124577903615dc964420992fe23242ec40418d1a19cc1c582090d4627d4311804103da0ffc4368c5d0d931e343524041822e1e340208f1d17cd0826346867312fa25fc4c390bb119224ec10490b3034a174435d849713fe206c2bb92c90d9115de208842728b611cc61142098d1a25f485d913d12fe2324368857683f31afc00e86df03f2082435c8c1f09f61a543398a45194632b42338417145e3342104c58d196d07e636f86bf003a1a3433982090b1a1a8c0fc8ddd18e6125c3468475040e36ea0fcc6230c22206c37081f398e607b623a81f903da516c46381f324991b866e18117139d0826346897d12fe261c85d88c9127644f41048497216609442e880fb1162313a104c68d12fa42ec89e8673041216346d0420992fe23241be8c591162388c0878d790412436a36fc29500391b7633986a313ea188c08b878d00823c7465e41f9a16a11d40f681f928b51b6e24b89ff029f308c2148c4681ef4ed40a781510abe03da36bc6d1003917662ec8c588dab34cc686920b1a491b4608b92668d931acc62c88d918911a76252869c8d8f045c78e46c58d1a181235fd35300391af64be90bb227a36ea35dc97d12fe42ec464913d0c791ae608b88b08d6b045c3c68f1c8d67388c6998cf48d6325f44bf90bb119244f4355ce231ad90f2e06383ca8d53053c0a880f7808603da34ec2e927e900be2c68d66803b1a740178b9f003a098a017c69d0bfa0076017801d0d3f2194357469d803a21949a3802e8d0316341088c728cff163460741a3845e1a3431e88c72176161c128824f03463692331c1350f91195669980db23d5181630f95068b6b21949af432b80020cd2176c5870b1e2d5211fd4f721f2132c11f401d8656355c176801c86d3269c294420587fe525a00ec32b17fa0074102832b060337f42cc8b9e803b0814000832b005e0c045cf836929a600746664301805e08141958879060110ae4fa90ff22850c0600080f5173e347c6348369019e3e6c31985b4840b0cac6ab820505db0cdc0174205805e1e6c1958ccd06562ff4346802f0f361a54176832b040a1844311861f1bca37dc28185a306020d243028111100a206c88a91131b5e01f46c5847d08550816017879b05da0caca39948f0a3603ec0d2820500ed10ae21b89b4866f4eac29442ed8656355c017879b073e0cac5fe8ccd093a21e41b482ed066d0da6311861f1bca0da46fb4337999a146c188849f08564a4c40d833685db0bb4326d3ab292d192e0d2916e8c4b14643e34597989e42fc5dd432b8c4a00bc9d58597005e0cac31286730b0e0f5c43a8483060a0e7c9498bf5198642fc6d246438c1e3d0465145978b2e2fd430e8c0486971a6c5f9862306950cae312861a85db21c41084289805a1034195832905da2bdc14480248c7b313c6998d008c4b0b3c312802f2756163431e46418f3617f231ecc0f0c3e380a312c633005e21c482e460f991234cc60f45fd8b1e14c22fccf8d0bdb) (ReplayFast.packedGroup 6 0x24bc23884190ce609844fa858d0c4637fc70380991bd500ae2c780490ce60074015808901be31bc6278c310d16186420b84930c11037e23a80df250a25fc4c388c912763d2431e40df865e36dc2e88d2881130074024802b0ce6022434586190d4625f44bf89872176232449d94d10c1e037c59c8c310ae630f40898221074e122473782ef05ee12e420887f9057e4db217bc4891cde0bbc1d38229094e459c1ae836d18e6108c0209273080e056a110c6730056022434586190d46261c49d8c310ae630f44be90bb29a225fc464860f1892106425c835d06da0a6c6698c7281bf012400e802b011219cc34586190d4625fc46482210d6502265d48c6f1a5207ac9a88cd51ac208a4253811301be0e9c24491670b1a381c1c5878d10da51243ed808881bf31bc9a88d610ce6364c99a836d24ce381a015c67300560bdc1e5868b0c321a8c4be89872176246449d94d1079a037c59c8c1f187a313c17484a902260df420b8493035a0d44723828f27a1037e351897f1192121423a82372402031c1f084910926538427d8b7f1b660ba4089837d0452477474580de87c311d43518987127625fc46484b5227210441ae87f906050f3634586190d46261c49d897d123212541e6844908ea313c20b81ad215e0fd41b3828f1e0231ca1e6c6a3130e24ec24a84b52272105c1b38f411b750f2e33982f718de0cbc6db8417145e37fca5982a885ef15e417b868b0c321a8c4bf88c90796124c3558c4e87971a8c4c3893b13fe098423a8c4885ef0cbc1e5402b8ce600ac1e6868b0c320fa417b84010d4625fc4648220879b31bc0f58cd505af0e9c253822926560bac2428f0d05ad00ae1e6867307c21a2c30c86a312fe23241f9842b06fa25f485d94d1086600ac2c6840e8867307c7118ca288572dd42d68b38881f1e346cb85ad18e50fce69885ad18790f863398ba90796358400c811311610f36339849507961a2c30c86a312fe261c464893b13fe312423a84ed096e0d9c0608d968797364c5228c6e823f3d1c3fc811f286d0e8e234845f07c10dfe4369140844342d40b3838681331a14075848b072e0262024c04904420ac62c78b8a823f39bc213876322323b1201cc3a708460e8c0ad899c806f10bc1c2829b006e00e43a083f324e503965a98d33165d00261bf82e9094e122c113899f064e0394004846f06a2047c15843878ff20a62110c04904410d6e0d681ab19590d06343943506824fb2110c58f0ce6007411082c30d161864351897f12c20d6ca7e8b7486b71864339887127562aa45d287dd0b4212fa110c58f04410cae43c8f8c844319cc00e8b3917524a144bf88c91a662d7c2988b39250a25fc4648e2316ea18641ca832b09460882195d0b90a8d07b62418ae2809301240f685e90f360074339950b0b1a36ec7038cdb0c3242fa181c279065a130c1f142d7884e1fe478592490172056c973424d9b76335c66d41ed809207b43cd85e883db0124339801d29ae0aa430c86a305ae25f44bf8cb903da42ec464824d217e176407d88b11b450b5ea6b82d703be0c0c65681ad10e23fb2181c6730c321a8c4bf88c9268a00cc2cb86bb0d62111c2e783cb046d0b5ea6b81f30ce61864351897f119200cc2c68d6718e60e1c71190b91b2d0aa62c68e06840f129c86082570cb2081a120c86d01661d0c0fac7890f950126024806b03e908262478208840f012c03c81cd03de26cc0a4804504810816a1a820683eb012400e81f5040a51543de9265122e116c104c86d1e8e4b44103d1a527d9081633981ec8133276c12381830132020457b93988133044404c814c83eb21e49a34057822210ca024c01d0092015c9a98c5880af4d4c14a8dd704124a12024c01d0092015c3cd8c5880af19cc62c8c6f0c32042402b40498ce6007434d8049060a375c942861912fe232471185d910da0e5c7a0877909a22b3c6b8819d0c923f62024c67303da4eac0848049250a18644bf85cf119200cc71186428093138c02441ed9972350c0198dd683b3083c0eac7750ede02e2084c39f0605015e2cb8c1e809336dc85f8cd4806712749a2401d80062ff4001801d009200cc43282d710ce37f4343848f052a2aa496887e91a3e1f746fb8d8b083205c402b80c51b5e04fc362890f199a24cc5458993173d015e059878b00d60aa429e83d6806700cc0018057060103162498dae80af0124195803383aa00740248a8b05ae000c0ec80331a3e11cc0f64033951607440c881a30066333468f8dfd0a5237dc346836d099900ce2478687094a089c2d1862d0fee20fc89984090306428ca1f877d0fce1d7c084835b054e00cc02b81ef018907b60e88ccd1b5e1a3410341d9803a01ac02441d1892e33320c8c81b094a089c243842703ea0e9c8c4840f03b2459c01281d102723a7c0c8801f07be0bbc1e641d5a6ea01220d1c47308e233b2024c00318d2000c024800105ae03d400e81a310ce2e7c68f8dfd019e0dac5e441a380060b5c00e81eb04ba3332024c003003a075416b886718d237f423a83ff1bee187c90588c72176068c66684a9022625647758daf034a01220d1c68d227a42cc0d18dae83ab000c634801d03da12a40898eeb12b21a5c16b8205000619d46d78417092628bc5228df71b16119c0ea41ed85ae000c6348ccd03d711d433a868d092e07b4351826103d6)) (q (ReplayFast.packedGroup 6 0x3d1c1618d291b2637fc20c861f02e201ac6b0835f03de24cc4b0937d0ace0ad2100c01d29ae006400388650ce6161c2c781db0402081ca688c1f1912330c5a5824d057e3252126c49501220d7c3b482ff0e1a328a103c4ad0ce623544648207049a2d7c6998b38849b09348a086d5069630f2126c6730d660fcc15f8c5e840f42ec49888d5119212b4126914104421b5462782071861093685d893111aa23243598c31189210640f74201858631bc66a8d291a66231c85d913d1b6e088401f41db80321a8443294f703b603047a087dd040208261cb823e840f105c0f7c473092a28ca0eec4192a01065e20b9502800f16340cb80071bb9065e003864101e7001c07985e9003a00640ee886515521f7434386730b1a163c2988cdb24e24d6c0b38d67093a0c840cb41dd891e21941ed94fd27564d74134415b92c24e0a079c01d0032001c07994d70ce6056c154858d19b637746398d2d1a66231c46590bb12c6253422a832f032f4eac701415b800e163466d80070b1a377400e86730032163470381ab0b1e123407994d710ca14c4639839325a24f247018dbb049a05bca33849b11aa3c4c1908d97119210443ee8302820f05b477940f38c32187c1ed93ab1bfd001e0cb8007066a001c0ee8081a86a0824932407982260e2c103404b809601e408380f3069e020422e80e703de056c9c442b189460cf419a41dd800e3d1c0cb8007066a065c00381dd003a006433982b10c320ce4a0189a70fba0d646bc8da30d8a37521accca51962325c0d6844f117e4e0a19cc019032e219401f42b1a9ae21946598d73134e526c6e89507007e36720eec01910ca4d1c19a404990ca4d1a003c1970032219400382f7067201243f4914104420ac42ec8da31baa231c0d689690f2e04540ee4049867218640cb800705ee012407a85870b1e2e042f685d50c763e02024c3390032065c00382f710ca316430c86730b86232c460803f1af2368c0b68048807f1d5c1ce842f0f961f3401f8775017221243f585ef1e510ce600e800705ee375a197c22306b10bde2518eec800f065c00c8865003a001c65c8dd70bb2231c85d894d093a161c2c78d431b8a2e2c15fc38b0d9108863fc870d084e1dd43b780b906710766940863b03b1050e3aa87cb159e1dd409a40078906007400385ed01ea2b8c0ef8f7306b60882003c01d29ae4eac00c88650d36042400382690c32050c3078cd1195a328c46581ad1182113a0a1c6730286235446486b30c7a31243628c6c84d3535c66a8dff1b6e18146c942218b1e2ea2003c109073e4eac1c487f9086e001c984875710a2192428a945e82870d2c0a141dd89f225c20cbc1dd003221943bc936129ee43e43f58221032d097e4bf88c90765065e2c3858f032e2e0409a81d30a0a4652110c01910ca53dc3ee8f4109a253ec481846d0c3208062c78b75174a411459c41dd803221940ed861929ee0a547a087dd26c21a0c3bc93bf0ce607741008c591af254146a14201992e30548228cb083bb0e5411f41db8ef253dc3f590f908da065e1cb8662828744f4a4a894c82731ff478f411f8d164b2a081c14321dd02de05b8b6081ef324c1b68c7481330d9c6174089900a3eb2024c1ad04bd00662c7801880730bbc07b402b8d0e121c08f401980560124339801d003200e4044868b0c321a8c4be8987217624eca68809904ba32242ba8cac81331a2c30c86a3130e24eca7080dd082e026206ecd010ae634ea04cc68b0c321a8c4c088c104c211cc68081ad1aa5022604c8ba9065e36dc694841708e6040c25a8089126a535c46093ed168a49940b38dff034a187c0ff4099813203742bc867302061a2c30c826104ba13ea081c32f1b6e12d449890bb12f6131a04cc0dd0af219cca7080990d16186413040dd88e611c467a4099a9c215e46db8d291b2635841d284730112153c1728652807319cc01c809926ea0b0c5bf868b0c32105c0d686a304c225f44c08449123223041fa820103fe0a3c343808502ce0ec43f44039813215e401c40998922124ca7084fb16fe0ba41be811301d60d4406e82b3029100e633980390d161864130847126ea2dd201cd3751751006601580490ce6007400c8099090e040c0cb868b0c321a8c4be90bb29a204e45a58e6f05de00e209cc3a7044e129424391670d0e109c09c806b23f250da0cbcba9015e161c6f54103803219cc081868b0c321a8c4be8987217624eca6880df032e2d7c2b98b6c832f012c34390ef01c20772081c58d1e8e381a04cc01d009200ac00c867301321a2c30c86a312fa261c85d893b29a2040c0cb8b6d16962dd45af841909720db401b8bac832f065c0ed81e382264cbc03c81cd2685076e0cb8c891946106425c836d03b5065ea2a80de820712542b989ff19e9037e64485731929026600c8ba91a52364c04c8419011216340358e06811311cc33982c104c2187c2c68dff134e381a00cc6730916006434586190d4625fc4b0808901be2d145d283a7084609e41ee8adf1c39022600c86730d161864351897d217653441138089094a0ba49ba8b4b26560eb41bc810304d100263bc800881130064339868b0c321a8c4c3893b26ea2dd430389fe80332ea404c80190112364c06fc0eb071e108c13c90df084a0bac0cb809705424e5a00cc2c10032044c0f14099a8aa535a044c9ff1272) (q (ReplayFast.packedGroup 6 0xebc9cb42fd8a9e24cc46487131cd2059c41f8e0085eb09e421c851685d70bac9cc42d786da2952169c46508c60e3c21c8c60859718d48b742c199ae519c46a8d9511921fe438982bf82ce2b3215ac2d111362baa158ce05053333646dc82091a5509a63898e6902ce0e1c6ca424d9bb6219470485f91a5611d412684b706ce1ae46b2424d8862376c4328e090bf234ac4988933217623241278713034a059c1c38d951cd2380434187f70c7e0af4129821b0bc202842794209a8ca34ca103cbaf03662eca101d265022a4e343ed923912e107ae9e089450965077600982f483b7036c38f8d32836f501c3f4419790ca08820c0c49508260e9436c81ee801f003c0db415b9f12303209cc3830e81047e20982ba820f215473b840c80f30ba42528548806700cc06980d1176100ce58780db162500661cc90f0801310540838e22800f001c00e80091bf237f434586190032373c43380331b5e03140d684170b322e7c2ff8c69091e1a1c9ba8d1f097611cc2ed81671d4500ce0038009003a37e400c8dfd1b9e219c019807918d2047c0c0802a823f001c03c8c69003a37e400c8dcf001237f443380330c321a2c6c58471083216645cf804b03c614a4300826080f3001c004801d1bf200646fe8dcf10ce19d4942847512fe232411a8e2302ce17240ed8d8a806733340e884d703d64d146c58c6913b214a200cc01d000e37e430c8009003236bc0d6803310ca120c9d58079199a047c34384c529fa49c41a69435234a3f9a08fc007001200746fc80191b5e00cc4328079199a4eac6fb81ad0c3231a403e88411b1501f623c84150d6d01e69d58df70b4206b430c868b227a126c36288d70c2a362c4488077100a1fa438684370ff217cc32d8659109213e475592510b3900ce00e80071bf2006430c803318d200dc19b851a806700740038df90032186433a92850a3625fc25188c91c4647bc6c540198b6a127c00e80070066333400c834118d10066003801d001200cc66682290906127c6fc8675250a25fc4648e231b1610841d38e6f003237dc8a182d71a3d00ce19b8df900664a7c6ab403789460d0200cd1dd10061d8c1ef83152231002600c8369000e002443280190d0e4d8468f848f10be1f7400e8df900f2065c3f489a71b9e362c6fb841902e24e0c4b3893b112e07bc09f8d57006e36ba03cc0190d0e123c004886510be1f7400e80071bf2333403c8dcf29a21fa44d388d51b16056c6fb4079800e333400c8687003a37e400488650fd2269c03c8d8b1bee042435a4079973e120430c868b199a06ac03c8d8b071210dc6ab849d1c6e0f5c46b8755112204e46fb92430f2e201427c88490fba0b2c19091950f9615fc0b38247072a3b9a03cc07924d636ba03cc6c500fa37dc40283d70c7643ca004c01d000e37e400c811f12fa261c85d893b03ba373ca688ccd00123d1c6c54009883227fc25c8601018a002403c8d1f06d62e7a0eec0191e8e00643438875091e217c3ee8007003a37e408f897f12c2362c9c193ab1bed065e09782b08033001c00c867518d1006600c8007003a080c4328df918d2186423a81dd1b1645041108df7032e36ba0eec619083216b40b688cb11923ea44608963126633340ee81ad1b5e081c68f81ef006e355a103d4f701821f749c18df68407001c634801d000e006423a8df9023e25fc4c388c9127642d47118f4902ce362c2e48daf03b7200c14c4089986e15cc61440198032001c17b8dce8033006443280070d5e373a00cc019000e022433a864d18a50226436811f18d225fc4648e231b163d048a080890d0231fa044c0331b9e0e246ab4019803a535c0038c631b92331c9d58df10c3e05bc0f68da9146e106c46a8d8511923d048a18d18800f007400c80070112219c25688650ce60f6c30c81db0d0e123c55487e925a21f746cb8e03083205c49c18fa912ce17f40fc889728aa04fc6dd41db8c321a2c256886710ca19cc63981db03f2080c6cb91410fd21c3470185fd0b42482c08a88c70fb625c44b484f905a60c4a101c4ad0ce6219443381db03f218642d688cb0bfa230408a81dd034a06b412b84a71b75076e24b94d129ce23546cb88c92282482c7014143883211c425840898032001c4328673003a050c044868715524d843ee80b31e8e269c0298081058618642c783d7049a2e945ba81db0e8a05c44b38085118a080a0edcba527062dd2044c1430032001c4328673003a081c34586190b0e163c0ed825d011245043f487f90e1a08843b4877529c209a46188c3d1672313c239835f022a105c10482fd096109a625686d5118e25a4104811516be02445b642098cb61f6c4b8813509f23aac40285f70be206b42d08db28113093404486b30412232408a893316be07bc5b64089986230f462f8c49092a07bc4988933123223e44b0808918da16840b885bd0aca159c9f940898c7607641078089189d082635988cb11922304499820903ba06940d682570922129c17f8d0106be34ea104ccf503de34c2103c865058631bc09482011ac20b041048d2901220d7c3b48a550e1a0932100c38b02261e3466986a5299d050e00c800710ca00741008687277e2aa49b087690fba02cc7a389a70fd6014c10386190b0e163c126826919862d2c28281430e8a1e248d4426994d63ea2126c4190b8200fc5ba4207934e) (ReplayFast.packedGroup 6 0x5760ba8db881030094035802501020094a00876f134e500c247822702ea12ac9f683cf02ba11bc0ee819e83234fb4a1a91a524c905d601f802482e321c49a341438156433a09fc47b27bd040e310807c81b319e41d3929707be059c3ee90988033127c00c40cda28634cc6f94025877200946ed4065892611cc2588933044605b41d2806480eb111475a406f82ae05d40024065921e232411a8231078e0f24327830705f61f4a02fc8db236d00960128dfa80bb088c239816d04d100960128e0880570b942b9894524b9009669584ad01fe009401592a118e209546dc402b804a12b407f802b21de031c9f681670ed636e420b93e50d0e11cc0f581bd10ca2aa43f487dd027e3652015c687004a4a841b684ad01fe00ac3f4886529ca24c485d86870fd22194a1b92a119b236e44a680751c0a03ec0ca80530b1237b431985031e3a48ac2a8402b825200ac19892a106da11cc66c8db91b2a15e411281a902860e9422589312176246489e824b07ea194438d8065124a0a5c17391d080570db49508cd91b7236546b2822502860604498865128f10096a2a802506da00ac24483a70ff2109c1ef826f061a31c2015d45306da12b407f8c71099e3652012c36d0ed612b407f81e7091e0094253804b0056078c9a193ed21de07341a38257062e040c8134025846612b407f81e7042208cca29848f0d0e089c1b6876b095a03fc43294e5126623e44b0805d074e27643fc9437070e109c8c4819107be428c0b3826f050246cc92e802505ca1d841438d5a80bb3364119881b249e514c43294e512622404119836d1b2a01743bf8d650b120b941a18ded01f601ba02ecd65095a03fca29886529ca24cc3b5823300be24d446089611036179c343822707d20db4172833f019a03645808e0102e210bc14386670aba102402e87f5106a0094286921c80bb1064112847312ea09c440589ab0efa0fb44268611118607fc02e81a705a10a1e33b869522c219b42cf8dec84e33c6c3e9909e8467514c343836d095a03fc13888650fd233646ca82331c0909c6a2994e5126242ec25680ff19b225347024255882e0b5a0f5c47303d508ce269894c80a3123c34393cb00a106de0dd80a10569065ea7b87eb0cc5030e6dc846b1c01013607f815b032e0954061886d04664ecc0db8c9f0226199419b8659009a14649ff885a846708cc1248d950532114c7024233862a21b40db8c448187065c07f825502b60cf406184130641030e43693b30eae11141198637050e4894361876f018508ce1c580ab26220a7c1da93b314f611143ab82710466191ca6e8f6104ba32fa19ec15b01fe065c12a824908e234ac6dc83a508260c5463882991a6638149d988cb07fe09bc4888e0102ee0f1a190c25d19510c561c58687091e12ec877826d012a043c0a8425581fe065c0ad81db871602ac3ab9442832f35940ad80ff032e34ac6ca93fd18e221b4045870c832f065c69540ef81de4b420cbc19702b603fc1af82e503b60952187c687091e12ec87780b3275e09b212ac47118e236e4343848f097643bc2098167018e06f409f87dd280506f6172835f1226243c47e8933061e0954259419781fe06f418a8197044233c20cbcd95032e4d420eac86d03a90c561da803f90da00fa155c35f05ca076a0dec15b01fe0c540ad81bd188a08864368220837b1a1c24784bb21de06f4136886d277e1dbc3ba80b308620aaa18ac31518e1075621893ad03aa2bfa18ac3b50d0e123c25d90ef09b20e0413642ab81720aaa181c39d01564c420edc47303b60bfe13793b281ff03fc6fd42fd87060c52160c111003d0aee323884a83831fe477a81bb8f7a499423281bb0382052c0169398856b499408a81bb038200b40a442b1838a4542150c445015606f4150821d105e102a144d189091a166c144840d07d6196ca1b427d8ff215bc1908acd00460cba134c67b01b6537c4658911112a104c1d283c708b22952126c75104fa0b8207fc0ff1bb50856997811303760704016833681ff3824158937502b631c407f821504ba336210ac37d091a1ae46dc824d25a2380416082151c09093643282ff0576381417e8d9481ff03fc66c81b1a4ca04540dd81c1005a0bac0ac80a1071e052207fcd6506ce4dd4638848d01fe36e40d88e0505fe085631b83031b2a1fe421e844d0a0106c69ba8c7106ce0b040478e011b2a04069bf863f087a02b486640ff9aca10c407f8e05039618dc055821c81ff10c49ba8c71092a11d433d8b01091a1a3c12692d11c0209a42d088c71196232485d8963126639d412784b1020203fc0d881a502520e3c0558f53042a087415a81670c2213842de432186fa0ba4190433982ce224a158c2b11c110cde055838302910ac619b825d066e056c19c847528a634ac16b811706da1dac2fc8411061a1954432826f05c60cf46ca84890ff21fa41ef83a70b120ac41c68dec867b104c22b8db8867331c434390ef27da435413684d9012a502a19bc3371aca299c695433782b631c487793ed2772014c13680950b1237b419ac6471c410cbe0be818b003d0bf621e848d058238040c784f48577104c15d82fd1c090c862b78558862b10b493940678c6e019a17ac38f05e90c0e24690f909a218dc700846b0fba21743b983fb27250bfe43282fd1b2a46243fc843d071e02ac13c866b05c2))))) (q (q (q (ReplayFast.packedGroup 6 0x37546e284df0c3a410a085c503069202b42a9811102164c2419783e284ab16645c5424b8b461a5428180ad0aa613ac038855f021615f211cc23906ce0d7c6434239996e0d8c63d42339a62065e119819704721fe4a758254847305c4096c12d16d616345b24197832e3d040174197846608e421e87f90496219412c819684971fe421e824b10da096674382559aae161c6a6424b9a8630f46b38ce70bf2355a11cd3fd0465070631b83ba832f065c6a141958ffa10f476d83ab1cfa06544ec8e670c7e477490c90a30eb6536a0a5c47306da19c48e240e798420db461d404781ce011c0a586ef1a85052e0738232821b02fca1385af2341039e08686ef01cd04fe2c7854c81cf039c0238d78821b039c086403585b200d48ec412592fe1512073c047049604943cd80e7087a078c62c8ddd0cea1ef40e0814b08c6373c23d813f01b623fc44a83390471049612586ef008e04940e3c5cd17150496023824b1e8209545c58d0d05e611ec1729421019e0494466876911fa0c2413781c71cb237545c59421119225fc8b9845305850956377825484af52144b54255a7fa3162125c047288a08ee0038bee82971e6c68641018c32184c60240478202011c0a541cf90ce365a0a5cd970b1a362a023c14b008e04542c1404d8f7a1194932893f273201320a5c101021b001c5ee41018296011c086823301ce30f4080802f805e355a080c43d020221943f487f9039d0406080843d09123d043fc886d10ba3a1c8399127209608ec12588c912fe45cc6ae424ba16a16e46a78d3319c108ee6a88d5909be351a119c00717a10436086801c83eb02b479741c790ca1c320cbc8671acd02661af80988297011c0cb81c7029607320e3cf41032f12b40e393fd03ea065c4328867013e1c34639823188e60d7c17287690caa37f20cbd3fd032e087e63982178b1a31a20cbc10d0202065c108cd2d0407163468f4197a6a215cc6fb8df9032e24e20ffc47306be471a0fac1c703c721b422987f90fd210f40e7ce870405071e25681c710ca073c0eec0070c05073e00380fe838f071c0e6c0070cfe2ff20e3c1c7000e3d1c5dd41c7800e06ee5fe93511795052e24287bd0376118c0c582851ca5043631b814a81cf43549ed80e701c204320a5c14b0316052c0e280a1042d069e5d68b9f16be0c9459c40e9a7ce03ac89c84731651011e02380e916ea3d0429840e9808e16640d08f410a65011e07484ad008e1e5405b81a716da2dd49fe8b3927ce12544338475096e24cc46494ab037b17b45cf41a78b32011e0238b6d008e03a45ba93fd16722eb4436870d0ed22d7c0488b9e808f03a40238d311ace1fe421e886d1d0e3512023c0e9008e06862c78d8a832f24bc2a24047a7fa13f402388650e1a1da41b281250267163c68f412585ca071a023c04727fa31cc3fc843d10da3a1ca5a404786ca125433a823b08ea2854467812502ce24e449780470586101468e87f9087a21b47438d0e808f10f49b983a908c61fe41f181c50c6e086c0238132822744e42c786131bed03a607480070b322c92074c007181e03a44328bdd01ff3d1c7a0870d17a22f2c5dd808b17f903a643680ff162a2c5c7a38f410e1a2c3c58980e9163a1da422840ff81fe163c5ea40ff90da3d1c7a087e90cde163c5e340eb8cea229a074c3652569030e24b89d680fb087c030c9cb10a101763178e1e804b18fc218821a801b003407f81e7004a0e3c3fc843b159a387419683a901d603a40cd914123ba200c1c784e71c3a00b41d58097081a0a949cb400d804a00341c9887121f2065c1dc400d9bb6365407f805d004a069c0de837d05d2079c03e8229022612a40308351039e0034997407d9b72079c24681a110ca134487c819d18d6477c7e48cd918e2380406181a90b6601f20d0d2a1034106f635c8024835b1dec3ff8974834f069c0b28024832f1de40cb41a1834237ea0d3cddb01fe00946fd8d951aca382424a836726ea133c63841a198e219ec522419f90ca2a5207fc02501fe05961cb92e881ff00940ad93a301fd054e05681528297509c96182d4821b052c32d8659226a0964231810d05aa06840b2405da6ea0092026c0a102950096695802510da01743f4866f0e1a1da424492d11e8e08843fc8dfb1c0236e463880db08f601340b78239118e233485d88fd034e0c146ed93f3082e359408984a908761d5c0cf88510c221ada0d3cf4718e208846dc886d19b24e040d482991c0a0dbc125404d80ba00946fd886d02b627f40268dda833f06940d68eeb1c0905d61c5878d0d9d05761ce8a0080bb017401292bf03ce376c0268dfa82071d64066c55b14f60b8202ecd95004a0174182815d019a056c43a93ab18e233647008dfb0352126ca3386770206381413f85fb1bd9033602e802510ea0e7c2648aa9016620ec0fa405d9a5601746ca40819d02053202ecddb00ba02040ba802502b6106443680cd25a24eb43fb92a108ba116c22f87751b720e94638822302da01941ae835f1aca044c1a88357051e461c40283f71236232492c819e819b05d4040815b083211dc0ce8c6b1b72124c1d281a70446019406688c7119624441e382f91cfe24920d3c08118e101766ed808102ea009474b815b02ba069c1ff828b03be3a4c02e41a7833a31ac73f805c833f11dc48793d9110d0176638805d1bf5) (ReplayFast.packedGroup 6 0x2dc1d080f51ef231b415a80db17310a6614c8b59027630aa074c2af076a026c00f868b032e534c35182c712fe0e1c46480e902ce2d4ca638b2e855f0ed4018843d0136007c2f382b70c2205c415742b78d8e197c43891370ff2212c42887510eae428c3be86d30ec60adc40f42af85a219343fc8489076a026c0cb849d006210f400f8311034a0afc1d393c5246e0abc1ef42bf8d161a8c4bf88c9093a0c440d994d316f634cc15f42d18c9a4eac1da809b032e127400f82d50c26534c18882d1036608845a842d59a2e0b4e2c78b5885a3193404d819729a62d5c1348b5c858f127434594d30d460c444c381b312762ddc2b98b5083ff15cc4a281fe858b19c41ea89ef16650afe24e831129a606cc59642b587823bc20c7c0ab288102864bf88c91a66373a04dc0310142097402cc059104a1a0c0c7843d0c7e0f142d390cd0432026c0f242b39b460a2624d81b30a3e3752050c03127fa02820abc473092e0c448e281b306da36ea050c15704ba028464441578062055c050828908a60a9669286131a510a6668286131a0d0a26050821082af0284618868d0142097401886750d4625f44bf89872176232449d843d0ff200e40ab847511a642cc85a828901f606940b3835d26e60f8c1d1846306a234041598cd7043618dc6944157806200e434686750d4625f405081571a0242ec66b8d2882af00c40508d0d0c6e4f0c43880f51f3617b468f40a181420a640ab825d0142042c01882a50c2210f43fc886d01e50a9612e803108a6535c351897f053f520466641578142055c14cc25d183d055e050829902ad0a762fc8ccc85330974666828f8bf2336a0abc0a104ba055c65b858d195d055e9308030820b2d1c2fc8b48814300c40508105087a1fe4229822110da525c0ab81798d1a1a8c4be8c6f2a12313a082c0a1006210f43fc8453044221b408281578c2203ca082c6750d1a1a8c4be897f217623246998daf19ae37e206ac48910da1fe442f865b10ba2124755841e81430a3c0508c6d006231cc338849708e61a341b694e5238a24c4309861d217642cc12881a501f6032663782cb18bd02861478331076a00c40f380a100c6380a050c031087a125c05080c90c26035201cc43d091200e41c340d58ff200c429d8e071bfa43841ae83e51e5a13dc2b640c98cea1a34351897f119234cc6fe40a1892e1a341b694e501d62854498861102ce0282031c13b0cea125c346836d29ca2854498893321762324859825129be018c0ab80d5019205e408288a911650a3e018828f0a662eb49e18ddc852f1674426428f806216342cc8b9f2786373a145c755015a140ca5b428989f612da116c1b3078500e61d391fb065e08b401c42878bb2373a072c0e5170500c601883b500320a540e6420980623d04003819a80630734003801d00623d1c1108bbf18122ff45e58be504122eea142cbdf176634cc5e142818202139213fcc1f169650646444271980a147c24d8be4812f001c5fe4083812e0a74041426b957a25fa103c47b0cea08d20cdc5c50a822c7207fc68702c625d202dc47d06ed00c61da825d0033007c119804701fe001c00c869f10ca2efc9d5913729fa1fe421b847d23de1324231849f297a00c418d82c726120b141038fe9055e3d3c7ee85351fc500660238233003e03fc003805b29fa4eac3268019180a184c1388bbe80b7179c21b847d0ff247bca7e88712756118c24f94bd099200c49b99249058a3fb4135819b1622505402d4271893a0c440d98be481ff08ec00381cd10da03fa11bc75b05c1081e0d9820717be2f0c5338be2803f007c00182370b1e05c45d442379bf2000e11b827108a6000a138c233003e08dc001843504e200041c990e905a61322138c00327fa05c42c785dc84d32d7c5338b3884b331a43468efd11aa2324a108d1e846f08dc00f8171003a096411993fd04d20164a4b426980022e7c3468efd0b3223542b588c90d7909660238ccc81e71d5c428401f8466011c00f825901e609a47a384890ff23d04436885d0ed234a40488c6e84d309646fc40f39b9203cc21e87f910da3a1c2c38dc081e703cc5f64259803e08de229801c81d31274346949901d107068e2835f1a3d069e16f87ca8223320430e8c7c821719d43388c18803f08cc00f810b07b6007443287f90e1a019c5548769013e37742f28dfc82170f6c00e886710ca1fe40338aa91a1a373c5338c58803f007c703801f0466011c08582c30222375c0e0843d18de0d9c24e868d08ea285407584b70b1a164c0b386111262069c6f041c1800e16345fb4111a7fa001c604410b8b1a331a050d0bb1cda42ca00fc233008e042c6ee801d0c6e10f496184950ff2070400f846d1dea31cc050835d05120724291802d05d502863fc82bf1429007e00f835f1a59007e00e843d0c6e336c3fc81c100b2178c34692c3092a04446398475142a12dc0b389311266224c85d88c908d20944859823701f6069406393dd21b2086c28780a1003d0446346849507420444812902b027628542db8ba2834f02b485d8aa10435044659b89ef185d042e11980470222070400e8637087a1fe402c8599034e042c123c58d00ed069e24a8001034d070600e87f9091207041f380270d0e061c4ba86ff048e428c3be8ee72366157472b4111803a095431b843d0ff20164085949f1b9e)) (q (ReplayFast.packedGroup 6 0x539209ecca118ee326c2fc8c1281d7002c02180eb030a03dc099c60d142a05dc66840f7847203da075c00b183e334402cce69119224cc4bf854f12da3354656838324b500f600580270c22525c02c80eb007a1a34351897f119201ba01ec611192e00f4464897f0c6e25b465940eb80b2525c308800b004e3054346814a80df01bc6828e6919d101be69982071b8e05dc6b7405980b203ac09994970d1a1844351897f119204f4734806f1a4904f609994970c22063a075c00b0086525c308800b030a03ac098c267198a1a8c4c388d11a663202075c6111cd223244bf896d0c6e335202cc611027a525c346849711a60c4402c80130d4625fc4648e691a4a2324037cd331bed016630894970d46261c49d897f119204a400580270262016407590b5295633bc52b8cf306ce01ba0d7c573191e17e46494151815a05420c7c4970d1a11c401382610826063a0cad3b30eae18920c7c03f189d06160058c1e8267184400580430d1a125c03a8675026603aa0bcd4170297097c3514013892e1a3423891c50d460c441308987034a104c49d8012827b002c66d85930c8e330a099c6a306ba25fc46485d3295504c60138c471886308c0a58c1281ff02ac1ce814c80eb009c6244043804e328a01ecc151cd232c2009c09905fa1b846dd400b80ea002c01e93f72422090c22e8f0508b61a140988013008611140d74075807a01d4077c13316bd031643681d880eb03bc33a803d01ea01d407f80cf0b1e03141958dce818b233c78a8d571dbe031207fc03d01de01d40138b9f16ea4fac5c58d3326a223245b689331dbe153c5bf40ef807a039a074cd33173d01d603a803d0b3202862fe8dfc80eb00f4298404d81621d6c16e91070aad00f6026800b0c7e0efc01e80a11b5e313c9d58da326a23402026c00b077e00f41988047093201d468f8c310ce64eac686841329b2031c0264075801600f407780e90662011c03a879b0bd501d6111841300ea0602077c331008e18fc1df8c6927563164209858d18e621b410794ed088a3f82074c86d01dd0166a728d331b1100f6005863f00b200f412e80a11a7500f600583e904ba355c673867327564ee46a18c3d29c2104c06d94d8802f12a411493ed0d0e04f4247817b13f20bbc23787d704e600f200ac015030a0ef400b400b801603a412d942721de123c34389f9017e4fb40bd943504ba08a40138699028a058c07f93312806428c8d9929081d30dcc005c17900161bbc6ea400b81d219d40bc818f001634944678d5c831f03a40bc800b0cea349478a84931dbe36ca005c17900162e920bcc00b01d205e40138143119225fc2a282c314f2061e29c8b8a82f303a4005825d008e05dc0bc94c1142a163c3004179895a181ca4c8a14828739a45ba898d19e903a600580e789fa2ce2005d45501ce0974005879b008e026c6ea40e7801631b204dcd251b6637dc24984131475002e338825d008e026c73488c9126625fc0058545008e19c407480e7227e070c34486a30c22050a074d42b008e153c06e40e78a9e34dc2b98cfc81371e6c12e946328aa039c637400b8f36002ca318dd680171684309868b0bce088c0138dcf1a1a35e49a68177118e232c4b1809b0b0e158c2c68dc5125a3774323800a81cf016493281a518d230c46278c59187a104c259893112d21e5c2c384f90b1a317c0fa8c728143070c0a1409b9baa4a1c6eb40998132039a02cc25d008d009e05086710cea19bc02c83b50136011c0cb80310d8e1fa443680e9183e061c4ef8027032a031c13781ff196103a660881951901028602c83b5006210f404d801f008e1fe40bc86170c260284436837f1d0e32f2050c3b50136007c0bc8613006203a40508059008e065c11c8cd11cb247741378769005632e20bcc3b501d2028402c809b003e1a2c02381970d46261c49d8573197103a60b88059076a00c421e809b003e1a2c2f3804727fa0adc30886a312fe232413f40a180b20ed404d8047191101fe2a58b5480b300c49fe82af00b201fc33a8671186200c4636863f031d01fe15787f9076a026c0cb8031087a007c2f3807f01d20dfc43682211d0e0284636861302f102860509173080a0a640f240a1930e171c05040e985120ed404d801f032e0abc03f80e90c26184402c818f876a026c0cb849d003e1a2c0188c6d031e069412790bb126215cc62c4289876a026c00f8197055e01fc074861300620a24412838702ce531c46489330ae6375214cd3511bbd0a2603f847b076a026c00f8197055e03a4309861105ca016424e80310d160a2472c91dd031e09bc3b481a5049e235485d88f912620c2c2b983631bb90a260f293511bed07961448d9a81d3127434583110d4606cc4bf8987119224ec2b98c59298e059c1c38da2811730bc2c68c2880ff0ed404d801f0116179c018807f104a0a9203fc08b0c2201641da8031087a026c00f85e7008e03a44ea818f26fe02ac1d481e50eb601fca5b40e98bce0a92045cc31076a026c00f868b0d4625fc4648197093a0c440d982af1a020e1c0b390b51a19016615783b50136007c3458047032e00c402c808b0cea19c41628c2a81170ed4018809b008e016415787f9087a007c2f3819701d2185c3098299056a21b4743870d1b7e31740458dde856b0ed404d801f0bce0abc018804700b203a43098299032e) (q (ReplayFast.packedGroup 6 0x3ec013802b0d1a125c46982510c22235485d893122aa12dc2088117007a0224066835d19da161c67580ad02050226346849704a2235485d8931042200f64648d33085215cc1198d551cd2153c6a781d51a6900ae085801b000a022408b800b011600f4013803f0055022e0138c7719364d4411940898016022463f858d190d022600580050036045c0d7803d853e24ca015c54f0ae6322a00dc00501f6002c00d802b0d1a125c12890bb12620234594858f185100ae01e8b268037001407d8027030a1a3424b801b04a242ec49881170112161c0458c27015a00aa046c0211671022e01385730115006e346800501f6125c12890bb1262009c0a78471096e045c04c4005800a03ac00d8b530b1e340a00dc00501d6006c0e380f5011a033c7b7857101623d2a046c0f5011a2e0a07fc67529562324499813b0296336a075c01b01d604ec00580ff191219d478a860d24ce13ea07fc00b02760fe2075c00516be03fc00280eb0036009c5ba849702222e7c1eb9499147639e42e54111892e43845cf40ff800a14c2075c00501bd023606d808c81bf002c5a5401b89fa006a01ec58f182d006e59c8005807a001400d801318b2037633a800b282e0a1c6e788c7119242ec4bf86a30b0e18446e2824b1bae335c0ea8da28037001400d80ad004e00ae3aa91af14f64eca00dc005003600f406f80eb005603749a880f78b0e345206ecce70466002c30680271a6628ec464841312660372015cc3d18620bfc01540eb8da231a433a8d570382379430b83ff1bf1037e00d800b015e307c64a9351191102be0058ccc803700141c58151071605d43c686a90afe006c2af8731171d00160028ddd000a0162054d2910626476a031cd0b1a663732014c1c907d5004e0058cb8800b004c6968005002631cc6b393511bf9004e101803d002600a40028217092e18441b685f90852285449881672176018c12383491bf1018e85981a519ae01dc6d78431057900160148013007a00140318d2d0152184405780df1b76381c0e582fc81bf125c2098a3b1bf902be0138d891b22161c1258d7e8153009c30b80df1bde02b408f84970c2202bc6d690e114760d7420880a881bf36246bf8d33118e42ec0578cd71ad5018e6398005805200f410b85b1040619d419884970d1a04a40f3806306da17e42148a15126224cc0b9816921762324859825129562b940024029801600a407b80eb190e037c60e4029807a002c01380ff1942321c60e8ccb1a66232434189330a9e32ac0558383053604e4a21944906aa117c178922b005103fe009803d030a03fc085c00b191103fe00585f903a217e41b6800b142a059c07f883f198d03fe34186110c2e32ec3fb85df29924214330866909d205aa06fc60b21c2332a009c03d0026010e33a867318d1004e07f80430026037a07fc00b030a03ac643828f199503ae00580eb0b1a31fa075c18500160a7203ac62f0495010e31f8074807b00f40218dd48103065407f4043808600f4040861d0c26375c1458dc48137305463d8cb7195e299c6464081807a17aa02cc58d1b9d010e01e83d5004e002c0bc403d807a010c0408059013603246928e69119224cc066c54f004e00fc68040c9804e33d204dc0590192033404d8df726a2357204dc1db013503360138e69119224cc2a780cd01bb00fc06e40cd90da0d2a064c059004e363c03a861d004e032411993511b15032624b80270716362c6c08a3b015a1d5420882e114f646ba03ac4750cea125c34685ff06221a8c20881a512fe232411a816709810166618805918d90186209822c80b311cca4b80610ae60d7c49891c521761874309805880570d7c0ff85690055018603a802700c242ec498854f0116076c627408b807e1582030d0b3034a022c61b80610a8a161c064406188e6261c49d945b082202ac9d9875710da018410d408ba16606943468075292e022c35185450c3a0322045d0b3034a261c49d854f05fa313a040c043007a525c0458081019a03ac68e8d231cd2231c46490bb12fe42cc2a28587034a349c8b78d1281d703ac2c68d1681d7125c7348177118e232450a90bb12660d9c859854f0b1a337c0d282fd19f5033601e8043292e022c0758e03292e022c04084970d1a39a40bb88c71192285485d897f06be42cc3518545034a18740668d4b0596357a066c08b292e020473488c91266153c346897f019a1a8a075c081092e10a42fc836d1262285485d859302ce05dc8598ddf034a02b410d82cb1be2335c2168da68103009c0408ced0b1a33ca040c68d004e02043518d97085217e42c989311b0635ec85d86132166192c6c2408b8116525c06f801318e610a42c6893117d606fc85d8aa122dd037e0138c470b1a3102066c53b015e36ea054c75b0199020623a867512fa25fc4c390bb119224ec859823528b606940b384110981016685981a50191010e00580eb030a010c0058cd100b2002c7348613119224cc2a780810222320c63c886d0151020673488c91266153c30e8613004e15cc040878d19aa3c746614081807e322a02cc00b004e327463b8c9b0c3a4d4464c8233015a1d54436838b235e020456740438216010c0988e69119224cc02c80de81d7002c01380eb027a06140c78ccf0b1a33120c7ce690c3a23244998c89035e153c0a58cab015e33020a5c5f903a2) (ReplayFast.packedGroup 6 0x2d42838082816300141be80b0805b004c24b805708ea00140b2802d00ee03341ae8a15096e059c49889332176232485981a5019210f406e858d1b1639a46fb40dd9c0605dc6cb40cd80ee191c0568005015302bc06e402d800a0594246849700ae11d4346863f22661fdc341802d06ba285425b81671262177c85d888d015100b6002863f02ca037c066817f0059037e002816500ed0376126823721ee09ec27b40c9815a3c62057c49700ae11d43468675082251d4a0994d88027032465c80af06ba015c23a800506fa032430684b7127224bc50a8167072e03a432380cd0266004c00f854519a1033624691330fee1a0c2f085df09d6169c05280a8819306c400240af815e0322058c117011218fc174848d019a1fdc2688683226614dc05a80b1020e14443c8946a815f02bc06f80570cea02b408b814d018e52ac4648933000a02040db80050d72038c2a7827d01b9038e655858d194d037e0578005010206dc0744081822e1e3404040dd9936163465040af815e032600281b7197102be06e80af00ae00140db80c90d16007c64a8cdb00260d9c09940c9800a06dc06e80af01be015c33a86a30192038c009801f0c263342071c0e3026503a62d485870b1a330206fc60d00ae11d44c3893b096e037c6658367191d037e02b897f119200142c690b502ce19d4a5580c7199e39a417a801281bb037402b8475000a06dc3fb86830c1a01dc06f88c9126612dc06480e386ce336a06fc0ad0c7e19d4a5590b5018e059c0a690850bbe13ac2d380a481bb030400240cd891a1fdc29b90848193323c2c68c928027004c65140b18d06100c2ef4081a76609e4040405780ae02be0b28004814b022416040718b5601c202bc00526ea087a016c15300ae00b204dc479134101de30d8076813353041794083821e020a046c19b02b500f624b803c8007179c0014079845601e2045c2331a5d00661da8018803f0ed400f408981c60baa003c1e7000d01fe11485ba80fb1a540fb407390da13fa037c9a707dd004e10a8046800b00149d58012804311e4010401380260014013804d10e2191c22184831c562b8c25080b121e61d6c858807d05ba51648cc404d90e2191c221848300a243bc9e793bf15c61284740804c804319c40bb80208027004c1eb40638d1a53a473440218d1a09ac351401b8d1a19cc06d8eae802705c4002c00500c6004c16182db00360014031802100260b0c02985870ada3712009c0210036001403789a71baa0014a0187dd0ce6004a037c0210b1a006c6ee4063804200149f690ef04da4ee4029801b004a010202ec2b31bad01062c38dc48043373c00dc04100ba1a34010800500c611c4037801b058601cc0598375102e10441e181a522da1424176407380de01040108072803701bc0208021000a006c4d380738b1a163c5ae401b80de010401082ed0c8e0b4c02e868d00de19cc00282250c2615142d0897d12fe258400d886d28063cfc3ee93188037261c49d806308e2010402e802100362d7a037c0211a3d018e01080c88083001401093ed21de09b4070809500c618dc0e4821d0082347c2c6806e80c7001487793ed04da4ee4029802500c501be2c3830f1a25018e01080f7000a43bc9f6826d004e014402e868d0042068c6768d1900c20a8467d405d8042042a015c0410439009604a833480430094031805d0042001401386370b1e11cc2c6868d00de00ac31b858f0b1a125c3468073126242ec8598251034a03ec0dc40738ae6153c5b585551b7501be31b868d08e600ac5b9406380ba0084002800b088a0dd42bb405d800a0094010858d27da43bc1368095286a03842918637043a01042c3830f1bdd01069f6817b286a142c292852c804b001401080af004a11cc18086370d1a00ae0598375082218ac1e140258c6e4fb4a1a90ef01c209b42918095088a0872009c5a10c261514009897e804300ac013800b000a535c09482c30082018c0108931217642cc0d2859508e6163c0c4805d1bca02c401240638b32269c66d4041805604a4161800b0bae00842c78939125e018a015c06f00560b0c06f94a1000a2e7c2c68473174a2eb430980b311a6471407d8041293100ae015806fa772001202ecdaf00c2362a015c005061e00ac002802700a24fb4877826d00ba0aa46fc405d80ba19cc2c68e030c260a840ab405d80ba018e2a28df680bb261c49d84291bf900ae002830f0016335400594d703e614bc23981d1199633141b680728037125c25b83711a59004e4b08a6b0b7d001600d8187000a03ec00d802b00ba045c00980dd0d1a009c03788c7217600f412840138036004a02ec02b0036001407d800b038e045c04d868d00ba127412888d51192018c00d805880bb34f42c68d40807b12746a1402b98b2006e00280fb003600ac01e868d092e04ec12888d5119203a400d803d0d1a001407d849704a242ec49891550822235446490b502ce25f409d802b004e2d3c734854f16b22d4402e808b00fd00f6005802b007a31fc2c78b3a807b002c00d802b0cea0014013809901122324499803d167a023201ec11d00790226a0c948a807b0294044803c814b2cfc2c78c9a8133002c08280cf01fd02363068fa6811710141614089969613ec2ca8e79198500f62a784750cea3c5425b8b4106ba0a6c05293108057006c23a8675000a)))) (q (q (ReplayFast.packedGroup 6 0x43200ad427063e071400a4025802203bc00880e7002203d417280190d3e026433a9419019e23244998539092a07bc71f83b680330ed400888650056001c02080190166269c343848f29f64fb43668e91292609140bd9427017e16bc34c9330803f0b9448a4019805600b40128007008200fc0088865173e2e2c303801f058611b41a28b5f293212f400c401f80222e7c012804f003e39a4465896302ee4f9c43286130b4200d42de87dd0aca53dc01e8b5e809f009400880c1275a2d7c3b4803d973e02445c5402d800e00443778b248047008c053402b876a004443280070056010401682270166123c9df94fb0d9a1b043658743007a012425590ef29760c5c9fc4049886202e4427403d800e01040088647172d00b6003802b008200fc0088b4b10ca009401682c308da0ffc1a28b5f003e0064734803d118d01060088b24807f00445b6403d81ea11e411282e5122a06f471f402d804a0044432802d003e00d4a3387dd003210c401cce8707ad00b600880c103aa18fc00c820f19ae201446a86a711920392015c00700224fac592402580222ce200fc011174900665bf8011809221940088019004a219c00f81cf1e8a1fe4386803100ce10f432e8dfd0c6e2144915858722c237ba00fc02510ce0064008886503ba37f431b801f03f2125c0158c73007200b470140398d1a39a403188c7034a42ec12880fb0596186a015c637286a43bc9f680e104da161c2918095005637ba016c6830fee4a042d18075267d009600885ea803f518c00cc01100320f6a008c01110ca0d2a008c011003a0092008c16510ca00941a286370032007c181844527661d5c4278851233200449ff40258032001c60480251ac237e41878c6f0556059469440259bae0066432802d26b600644338058803300640ee8019005a219401f804f00724504012801918e600f40fc8ddd092e380c0208dba809f073c6bb403f80322194016803f0d0613443fb928125a218fc2f390a3088a3c845b38fe10a264cfc08b922b28d500fe012801918e600b4345803d03f2377424b8e0300c6010473481a51b76231c85d825101f60bf201ec25d005b05c4016801903b900b600c802510ca00b44338d6718e6125423a803d1c06184c2d0803f03f201046dd8431009e073c3868387091203646fe8769031605f4048809f01120c6c19180a5065e02540a4404f90ca00d43ee8f2100ed01062d0861310ca519c0d981cf0bea1fe421e8805057601da01fc5a10c2611d433a82231ace1254023942924ca045473481771b76069446388cb1192104c1d2891912d2258c499809b07ea1e5c2de81ef09620ccc45c8e61124900f6012801910ce31cc43284d1250208c404f40358c264112016c0591bba006601692bf006a0e2400c403582ca00b49318865005a04241cf84410eae05743e580350e56249c01a843f051a004488b402d90ca00b401f870d0ed23d043fc822122820104018843d1d0e03542f3804f0c2e179c02788050062078c01e860d0b0e37dc6d78c0b1999013e68a8de5012200f40cb40418ff2001c6e78bef087a3a1c020403f90ca00b43fc8025000e2eec634843d1d0e161c62f402d80ae0094432802d01824eb496880070ed2116c22f803f17fa2eec5e5809127ea2f4201fc02d0fee21947908083005b0094016808102ca19d41118101033a1a2c0038bfd180a2f745e5934d0b4205dc468804f0ac639fc32b402d90ca009402b802d00d600fc30b86131bd100fe0b285e7012e161c6fb8d1f1b1639a401e88c91aae24cc0f78413007e36ba04bc6750bce37946f48d811a2a1684027803d0aca02446a6402d98da19c4634858718be1114016405780ae08ea041c63f041e21949688461275a1dbc3ba81d50fee1a0c2f3933f0cc2199c2d2815f1a4215ea035c755015a46bc98493b280af21940b280ab073a111401f8757034e160a027c17715f24d3201ec78d02ea045ca67402d8b42184c3aa80ad0c8e3a1ca5b884f235e1f7427c880509ba095ca34402590ca4d1c01681dd005a2194554848f21de4fb4027826d004a01da016c39d0481006e0418013003a001c604801b073e4f1400d839f005a004c00380970ce64eac1388c05036615144bf824102ca2324142401b8026001c01e8bfd17de19fc0098007005a1a3400e8c0900622f74238806117ca015c5e58013003a001c6048bfd005a01ac5dd801b0c2e0a040628bf480af004c003802d0d1a0074604803117ba11c4030869d17c900f602b802d007a004c0038bfd17de19fc0038013003a2ff4339803117ba11c4016868d134e090414084ae80af004c0e68013000e2f445f78bbb02ca06ea016c01300961e6c009802d0097001c5df402d84ba02a402b802d009502a602b89a70096015e02b800700262efa02bc0570107004c0e64057873a015c009801d10da080202bc0570026001c5e88bef0026001c0dd80130103001c5dd40578ef2004c018801d000e1a6c060886d033a2b3c7ea864904ee084c82e8acb0c2e2ffa025c01300320642016d0ef018e123c0098b4d0476012c00c800722661da46078bd1179617040f54013800a4e8c002801302ca17aa009c013005a015c002837d010202b432380a8810300141be808100ed015e0168013000a0df408b808900ae19d405880ad029a02bc06394ab118e42ec85981a5057a) (ReplayFast.packedGroup 6 0x1a3c00d8db900c207a44328d2b26c24a3200dc01b00a200144369403280202cc3fa876f0059006e3438032802300046ed4003a74a000c9fe800780023652001c0030d0e4fb49dc90ef286a001c00185e7002243bc247868713f202fc74893ed02f64ee411386990cda16bc8f88580802305840014007804a500a001c01127760004003801b0022000c1da8c912806500443680b329f61bec3b7805119c607a40168d38800f000400d8011000612b41da8b6910e643bc9f693bf062e001a00ec365092a3a0c778401b80364eec008401b8022000c00c800119b200041b2868708e20ed43478edd011e219455493bf26c21bec3b78051016600b46dc401980022eaa009c0011ac900469d2800480170004946400790e64efc3b78aa90df6123c113864501661fac3a18049264e5332001c00327d600049d38dda8007000c343887b000b00049468baa8007000c9dc8dd48007000c00085b1074202dc029825b171632e46a18ddb1b9e01a407e8dc509be3eea001c003273a00140348dc51b9e16246ee400580023762001d39d17150006005825d000600140138f41000a00c400180130aee000400280310006004c013800b07a6061c00280310006004c01e4001800a000c01380011e82087a002c003003600140158006800b0004002800b00062dd46248d79027609746514007800a04fc5ba4005800a004400393ab003a0a02003c035000b000c00d8007003200fc33a8003004200145f78b250b82010c7478bca800b002c001800504ba00e200cc0070032002c020825d177d01060058003000a3b7c01cc00b052a15da00cc0110032008600580030042001414a8039007b04ec298402180062fbc09d8b248033000404080010006001400c848d0c26185c6368c5f08621fdc899877b0ee602e494a80208023004402080070079010e001846d11ca00f2020c03f0016000c0028675003225b44bf88c907e2031c23f853113a6098a01fc00101cd00d6241800b0942000c002837b231900060038000805f21b4011402ba4c6002a000c03d0002002c001800500aa33342c7802e800300bc00086730006001400c800b0a5226140d68dcf005636bc66b90bb12620f9c2a78d8a8057000c0158004800301340018001003200140058035007e0f9c09f403f8d16000c238859900c236ea01ac68700060014019c25300550006001800529f604a400089850b9900063438003000a000400583d904a600ac02e402f80222c940058003000a0a54298402ba4be1a1c174848b044e129403c912d265603b409b82a7024608f2010c63b052d00660018005002611b2005c007001600bc0158032801700d4015802100060064094846d00162f4201ac03f005600840238d5d006a30f201fc007004200fc0158bd08033000c00d802b0006006458a402f805600ba01ac003006900ae003802a8073000c00d8186805700ac01080470006006c01e800508da00e402080430b32163c0608dfc8087000c00d80c10a61010623884950d16010c001801b00820d94089404180062e9459c8035806a39a201cc03d0006006c01080390a721bbc01040398dde2e2a015c02b007200f6001801b00ad00ae001801b00560b0c34585290042011c0208471007a12540018b2505020b32020c037000600f45f74021802200842eb8b4a8073000c020403380060304003800517a1008601093ab009e000c01c8005009621b400380f51f1a00cc5db8b1d02762fa201cc0210182012a010c059009e012c001800508da016c01c823309fa00846ae403980060014a4b802b1c6e163ca6990bb17d625f409d886d232600e202dc04f0096000c002846d174a2ce40108f4116e9013e0278059800e015e1678bfc809f012c026c00329f60012025c2b90a6100860018613004101068878004807f000c01ec161000900e601582c3000615145c2858f1b8d00d646481248057000c00e80010009006623680048023006c001c0190022000c43380a080330044432801904121fe421e8038803300ac00c81a08057004443280350ff2001c020843d1d0e2e5a001c02b10ca00f401f80031082012a001c03f00061bbc34f83f8807f00f4432805b002200f40018209003208cc29394fd0b1e0962001c03d10ca016c008803d0d3e08245cf8019000608cc293820929fa10dc15b82690c8e161c5ca403d806a166434f80191b2d00d600c801116e900ae0088186804b05ec1148699028a0d4c18f80bf02c5006600c8011004a219c12a4019803214cc015402d8e92111415180b90092102c10582dc804b001c012801900220232015c01100322eb2012c019076a00444328483004a261434393bf21de4dc4712804d012627e474890a3242202fc5c74025a4c2009400c856b004a006400893ab0dde00b41fc8e69118e42ec015402d84ce35746fb89d3118e42ec77e8cd0805738dc09640258022006429840238046524a00cc0190f1a004443283850d4a0f5a00cc011004a11b400c886529ee1de49b087dd277e1a0c07380350a7d009601280190b1e355a012c025002203ba012c019004a001c2c78bfc804b006401282270022219401689a70d0e2aa49df80b30fea1fac3b78743007a00ac0598ccd0b16330c323850500dd00f623b858f013a104c6d785950092191c6f2402d80321a7c29c402ba7da524c877825b02f6)) (q (ReplayFast.packedGroup 6 0x4400680091862106407a801f006a38fc71d8385006100260088419005a01940044023802200b40118053015a105c2498033018201ba011c02d0722079c43684d1033a00da009c00b0026012c1ae8023004e00441b2804d009e016a026c02d052a0132027c4930ef2123402a826f00a20a540274055874a124c3bc848d05260c9c194804f05c6031c4868275033e03e2028c3a5082a11e44948c2d01c1009e013801106d60392011d4fb0046011a01ec06b06d6020201bc0011f8900c60c08065009d0096025800d03ce00ba011c36b0021007e07a8f79003b4e5401e805c8017012c43a800d0062012c009801d025e53dca3e87dd0cde002c0118095003e0232011c0e30071007e87a80f88017012c00e812f28fa19bca3f94f70fba004c01c808f015602b4057809d13a605b44658963281a002c064401d803e004c00e803700ad0076025803924c6007200fc04b002600e4241800d044608bc07a802300c20234047809307a211ec4e993c71c7e231c00f80be80470bdc025401d80c20254046808f012602fc172836101a611dc9df8aa927da0e9420a87690fba059c47d401380960154357800d00aa029c02581e70046004c14a8031003200240088031082e009479d836b1266030c46482c307fe015c0a1809880130024040401383ce008c24d80131e820dfc0168021017a029402884170065004e0f38023093600741ff801300d6014c03b806f082e0134019401383ce06740d4824900023efc5de80131f3900760d481e704920b0c0ef80131f42521ca0a81991f7e00740b68056803b01ac029808b00ee105c23a801c8027006407e801280b70a54058405590da012a01ec0350176036c028403581a6033c02a400b80164fb401e400b8072002c0398071007a00d40028205000a00d40389355007a00e4094805b007a01c43438035000a1a5c0eb866707f901ce01e850d016501c601e862d0d2e064c0c181190d0a01ec8d6405ba926002a026c08b06ca01aa022c16f00dd00f6024803d0087002c01c403d806a001c01e8057008650ac12e8039025203d423c8627118e034411182f70152013402d8e3f003d010e01e8011072a4ba201ec00501b200e412e942b019a015c20c84ad26de0344432802b06ba08fc0134039801a006201ac00d006300b400c401588ea3c9411a807902ee0282007c08300f2104c055400583c218dc00a8057038a18dca138445043a0864022807f0cde021407d942b28c63c3c53c800f018a02a4058847506ca22bc00280cf006a018a007cf0f002611140e28637043a08640229427023605640389463001e01cc021400fa84e11140e28637043a0864022811b02b201c40da8121016a0054a318155284a166c156942b14f2079c12485e7007a099414884f100e6029401880bb0072137c7cc8ff70196035c0074073a84e11140e28637043a0864022946300fe19bc04280fb00e611d41b288af000a033c068803500b901ce53c8010807b13c480c852b202900d631b81c5006a111410c4035838a18dc2cd942702425094156846508b61a5c06f8035041a04ac1c881f103a6204c71640358d2e18dc0e28073056100ae23a84d48013011c01e8d2d237e30c40b6800918fa46f430886310c72320c64085a10cf239a446589630b7a137c63f4009a37e21dc00486390cfa4d2c330802a801330c41da81e7033a34940b691bf10ee19e473488c7119625a446089630012039c0438fcb0c62345406e868f0356168401a85f281bb0ed4357842f1a0e106406e408790ee184435640099cd2231c85d8679035244f40048689010d039e0f38cf90c423f2c31881df233633f201ec047007a18448de8d2c810f1844164403d807a1a4c033c86f26c500f601e8c3102da0034033805d01ea136a01ec03d076a079c0ce86390c7600fc9d58c3102da016c20c800d00ce017404392331e4900f6618816d076a079c7e5819d007a039c006806681cf30c4094805d01ea53e2072c25d00c103860b6929d01c1017e24e80fd00be3bc2071c629001503861d2816d25e9037e0a3859101e103760f3822f258100f6349803c8003000463540d98002056a06ac001254103360008e8c819300046da40c580022df205fc001192102f60008b86817700045cd40b7800221a2058c0011a7102be0008c4c815b00046b440ab800236aa054c0011b3d029e0008db8814b00045d040a1800237ca04fc001180102760008db0813700046e940998002380204bc001197d02560008c1a81270004664408f800232a2046c001193d02260008cb4810700046e54081800233c203cc0011b0d01de0008b7080eb00045ec406f80023632035c0011ae901a60008bb880cf00045ad4063800233fa030c001190901760008d1a80b7000468440598002315a02bc00118e101560008c6480a70004622405180022cd2027c001187101360008d3e809700047044049800237ea023c0011a55010e0008b92808300046a4403f8002344201ec86f269500e605d8141257500d62de851d03f900ce23a87d5241500c60008b8716fa104c5b8402d800202f2006c001001900ae3fb933f25010086010802780022ac2012c001272100860008b8716b60d7c5b44017a7fa000c9b5886f0007001c00b92610005006e22280f2802f0044001801b00aa005a00dc00100062eac343847119b2) (q (ReplayFast.packedGroup 4 0x10743958012800700543ca93a7000a1edc9e287750ede02e43bc8221001a21b419d84310586212400187eb0012006407a800f03f63a240108f931f2e3e547c78f9100da14844dc40158f2a4e9c00287b7278a1de4110800d005e005200ed3a710da1e54002842f10a248943fa813480030004034807502ee027a000c001008a014a00dc7f50995005607a8019001e03640ce8f71003e000401e401388b6117498e40098fea0c62003c00f1ee1001600480d9088a001401c804b279a001a007c1290039001e0038695025221b43ab92ed004a0dd4229863701ea006c912884f0fea04d440b83fb014615744a08283120a117c03e886109de196c0148543024e16149178013001e4e547c18f8513923ddc18e8f7280273dec81a9033207240dc01d9030800f04a41618017005a21b4976802501ea029c003801d1ef5001e0098413000d004e044806b00b2519c04d4005807204a402580050586005c0098057005a009c0158679002a00b497680070046029a015c02d00de028404e8f2525da008a013c86d004b11143ab8fe08047104c06a88c91266264c023401380960044241839b21d5002601c80250011002e006802e8013004c005804b005a008c008800900a6020405684170926295403c4009802200240578063019e035401540098096) (ReplayFast.packedGroup 3 0x180670001000e3488001808600043ca93a7000900069d381ed001a21b400080b30e86002c00b833b0585000600680030ef21da4000886d0f2a03d400c800f1f0e3e3405b80470092015c00889bd012239ea001c00110da1d5c3e140018eae21b400187cd07220e149d38795000a000400e835d28021dfc00d800d06760b0c218864710b62174424865908b6378c8658019001e03d47bf8f830a4200fc020805f012d0006001886d031a4e9c0018795000a08844369281280200040ce800d003203d400340038f2a4e9c002886d0eea1dbc05c800325a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35046 : (runProg 6 (evenMask 217) (s35046,get4 s35046 0) p35046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h40 h63 h80 h84 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z2990 126),(R (R Z7400 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z590 u16 16),Z4104,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1403,Z5037,Z1403,Z1403⟩,⟨Z2225,(R (R Z5846 u63 63) u127 127),Z2225,Z2225⟩⟩,⟨⟨(R u65 Z130 65),Z3319,Z7577,(R u65 Z130 65)⟩,⟨(R u84 Z924 84),Z4402,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1529 93),Z5215,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),Z6178,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z317,Z3536,Z317,Z317⟩,⟨Z1111,(R (R Z4705 u63 63) u127 127),Z1111,Z1111⟩,⟨Z1789,(R (R Z5453 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6438,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z491,Z3760,Z491,Z491⟩,⟨(R u84 Z1232 84),Z4849,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5616 u63 63) u127 127),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2811 u39 39) u63 63),(R (R Z6939 u16 16) u80 80),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u124 Z3079 124),(R (R Z7422 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z618,(R Z4156 u102 102),Z618,Z618⟩,⟨Z1440,Z5088,Z1440,Z1440⟩,⟨Z2257,Z5990,Z2257,Z2257⟩⟩,⟨⟨Z178,Z3357,Z7740,Z178⟩,⟨(R u84 Z970 84),(R (R Z4468 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1581 93),Z5243,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u40 Z2452 40),Z6270,(R u40 Z2452 40),(R u40 Z2452 40)⟩⟩,⟨⟨(R u103 Z344 103),Z3582,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1139,Z4745,Z1139,Z1139⟩,⟨(R u40 Z1824 40),Z5489,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2603 113),Z6546,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z510,Z3829,Z510,Z510⟩,⟨Z1251,Z4884,Z1251,Z1251⟩,⟨(R u45 Z2084 45),Z5659,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2849,(R (R Z7053 u16 16) u80 80),Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3096 124),(R (R Z7444 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z719 u80 80),(R Z4219 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5118 u102 102),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u124 Z2285 124),Z6046,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3434,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1025 84),(R (R Z4550 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1653 u80 80),Z5273,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2506 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z380,Z3633,Z380,Z380⟩,⟨Z1169,Z4772,Z1169,Z1169⟩,⟨Z1847,Z5538,Z1847,Z1847⟩,⟨(R (R Z2654 u20 20) u60 60),Z6654,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z543,Z3923,Z543,Z543⟩,⟨Z1323,Z4953,Z1323,Z1323⟩,⟨Z2160,Z5711,Z2160,Z2160⟩,⟨Z2881,(R (R Z7188 u16 16) u80 80),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 (R Z3208 u125 125) 126),(R (R Z7477 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z830,Z4330,Z830,Z830⟩,⟨(R u93 Z1487 93),(R Z5158 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R (R Z6111 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z275,Z3489,Z275,Z275⟩,⟨(R u84 Z1041 84),(R Z4606 u102 102),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1730,Z5424,Z1730,Z1730⟩,⟨(R u49 Z2523 49),Z6362,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3708,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1204,Z4815,Z1204,Z1204⟩,⟨(R u109 Z1917 109),(R (R Z5576 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),Z6829,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z562,Z4036,Z562,Z562⟩,⟨Z1356,Z4997,Z1356,Z1356⟩,⟨Z2186,(R Z5755 u102 102),Z2186,Z2186⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7296 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3021 u60 60) u63 63),(R (R Z7406 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z599,(R (R Z4120 u63 63) u127 127),Z599,Z599⟩,⟨Z1409,(R (R Z5046 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2238,(R (R Z5865 u63 63) u127 127),Z2238,Z2238⟩⟩,⟨⟨(R Z162 u20 20),Z3324,Z7640,(R Z162 u20 20)⟩,⟨Z928,(R (R Z4419 u63 63) u127 127),Z928,Z928⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5221 u63 63) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2382,Z6198,Z2382,Z2382⟩⟩,⟨⟨Z329,Z3546,Z329,Z329⟩,⟨Z1116,(R (R Z4718 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1799,Z5459,Z1799,Z1799⟩,⟨Z2575,Z6466,Z2575,Z2575⟩⟩,⟨⟨Z498,Z3793,Z498,Z498⟩,⟨Z1236,Z4855,Z1236,Z1236⟩,⟨(R u40 Z2042 40),(R Z5621 u102 102),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u103 Z2819 103),(R (R Z6943 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3083 124),(R (R Z7430 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4186 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1444 84),(R Z5093 u102 102),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2269,Z6010,Z2269,Z2269⟩⟩,⟨⟨(R u84 Z183 84),Z3382,Z7829,(R u84 Z183 84)⟩,⟨Z980,Z4474,Z980,Z980⟩,⟨(R u93 Z1593 93),Z5253,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2484 u80 80),(R (R Z6295 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z353,Z3593,Z353,Z353⟩,⟨Z1144,Z4753,Z1144,Z1144⟩,⟨Z1828,(R (R Z5498 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6562,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z518,Z3850,Z518,Z518⟩,⟨(R u93 Z1286 93),(R (R Z4893 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R Z5674 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u40 Z2856 40),(R (R Z7073 u16 16) u80 80),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3100 124),(R (R Z7451 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z724,Z4238,Z724,Z724⟩,⟨(R u29 Z1469 29),(R (R Z5126 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2290,Z6058,Z2290,Z2290⟩⟩,⟨⟨Z255,Z3452,Z255,Z255⟩,⟨(R u84 Z1029 84),(R Z4556 u102 102),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1657 u80 80),(R Z5280 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2510 113),(R (R Z6333 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3642,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1182,Z4780,Z1182,Z1182⟩,⟨Z1854,Z5546,Z1854,Z1854⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6694,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z547,Z3990,Z547,Z547⟩,⟨Z1330,Z4961,Z1330,Z1330⟩,⟨Z2170,(R Z5719 u102 102),Z2170,Z2170⟩,⟨(R Z2890 u104 104),(R (R Z7192 u16 16) u80 80),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z3285 u60 60) u62 62) u63 63),(R (R Z7482 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4350,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1493 93),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6126,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z285,Z3496,Z285,Z285⟩,⟨(R u93 Z1070 93),(R (R (R Z4619 u63 63) u102 102) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1752,Z5432,Z1752,Z1752⟩,⟨(R u49 Z2527 49),Z6382,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z465,Z3716,Z465,Z465⟩,⟨Z1211,Z4821,Z1211,Z1211⟩,⟨(R u40 Z1940 40),Z5593,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2734,Z6855,Z2734,Z2734⟩⟩,⟨⟨Z567,(R (R Z4048 u63 63) u127 127),Z567,Z567⟩,⟨Z1360,(R Z5003 u102 102),Z1360,Z1360⟩,⟨Z2197,(R (R Z5773 u63 63) u127 127),Z2197,Z2197⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7301 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3025 u63 63),(R (R Z7411 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z607,Z4134,Z607,Z607⟩,⟨Z1413,Z5058,Z1413,Z1413⟩,⟨Z2242,Z5958,Z2242,Z2242⟩⟩,⟨⟨(R Z166 u20 20),Z3333,Z7672,(R Z166 u20 20)⟩,⟨Z953,Z4426,Z953,Z953⟩,⟨Z1553,Z5230,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3566,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1121,Z4734,Z1121,Z1121⟩,⟨(R u103 Z1810 103),Z5468,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2579 49),Z6482,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z502,Z3799,Z502,Z502⟩,⟨(R u84 Z1240 84),Z4862,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 Z2046 40),Z5639,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u103 Z2832 103),Z6971,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3087 124),(R (R Z7434 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z692 u16 16),Z4198,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u124 Z1449 124),(R (R Z5101 u63 63) u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2274 124),Z6026,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R u84 Z187 84),Z3395,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1017 84),Z4496,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1627 u16 16),Z5261,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2490 49),(R (R Z6303 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z359,Z3614,Z359,Z359⟩,⟨Z1148,Z4758,Z1148,Z1148⟩,⟨Z1832,(R (R Z5520 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u113 Z2617 113),Z6582,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z525,Z3857,Z525,Z525⟩,⟨(R u93 Z1299 93),Z4906,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z5688,Z2136,Z2136⟩,⟨Z2862,(R (R Z7080 u16 16) u80 80),Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3104 124),(R (R Z7459 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z748 u16 16),(R (R Z4252 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1474 29),Z5138,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),Z6078,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z262,Z3458,Z262,Z262⟩,⟨(R u84 Z1033 84),Z4576,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5297 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3649,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1195,Z4801,Z1195,Z1195⟩,⟨(R Z1865 u104 104),(R Z5553 u102 102),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6778,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z554,Z4002,Z554,Z554⟩,⟨Z1344,(R (R Z4978 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2177,Z5732,Z2177,Z2177⟩,⟨(R u49 Z2902 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 (R u124 Z3303 124) 126),(R (R Z7486 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z904 u20 20),(R (R Z4367 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1501 29),(R (R Z5186 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z6146,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z295 u102 102),Z3503,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1083 93),Z4660,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1760 u102 102),Z5438,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2531 49),Z6398,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z475,Z3729,Z475,Z475⟩,⟨Z1221,Z4833,Z1221,Z1221⟩,⟨(R u103 Z2016 103),Z5601,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2764,(R (R Z6902 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z574,Z4066,Z574,Z574⟩,⟨Z1370,Z5014,Z1370,Z1370⟩,⟨Z2210,(R Z5796 u102 102),Z2210,Z2210⟩,⟨(R u126 Z2978 126),Z7332,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3034 124),(R (R Z7416 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z614 u80 80),Z4142,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1425,Z5066,Z1425,Z1425⟩,⟨Z2249,Z5974,Z2249,Z2249⟩⟩,⟨⟨Z174,Z3351,Z7691,Z174⟩,⟨(R Z960 u20 20),Z4450,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1564 29),Z5237,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6246,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z340,Z3572,Z340,Z340⟩,⟨Z1133,Z4739,Z1133,Z1133⟩,⟨Z1820,(R Z5475 u102 102),Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z6506,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z506,Z3821,Z506,Z506⟩,⟨(R u84 Z1244 84),(R Z4869 u102 102),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u40 Z2050 40),Z5653,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2843 40),Z6982,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3092 124),(R (R Z7440 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z696,Z4211,Z696,Z696⟩,⟨(R u84 Z1453 84),Z5110,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u124 Z2280 124),Z6038,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3422,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1021 84),Z4526,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1631 u16 16),(R (R Z5267 u63 63) u127 127),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2495 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3618,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1158,(R (R Z4767 u63 63) u127 127),Z1158,Z1158⟩,⟨(R u40 Z1836 40),Z5527,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6598,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z536,Z3875,Z536,Z536⟩,⟨Z1310,Z4916,Z1310,Z1310⟩,⟨Z2156,(R (R Z5701 u63 63) u127 127),Z2156,Z2156⟩,⟨Z2871,Z7107,Z2871,Z2871⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z3200 126),(R (R Z7471 u16 16) u80 80),Z88⟩,⟨(R Z772 u80 80),Z4318,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),Z6094,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z266,Z3464,Z266,Z266⟩,⟨(R u84 Z1037 84),(R Z4596 u102 102),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5306 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6347 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3689,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1199,Z4806,Z1199,Z1199⟩,⟨(R Z1869 u104 104),Z5566,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2673 84),(R (R Z6791 u16 16) u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z558,Z4024,Z558,Z558⟩,⟨Z1352,Z4986,Z1352,Z1352⟩,⟨Z2182,Z5743,Z2182,Z2182⟩,⟨(R u113 Z2933 113),Z7277,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3308 124),Z7530,(R u65 Z126 65)⟩,⟨(R u84 Z920 84),Z4382,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1506 29),Z5210,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6162,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z299 u102 102),Z3528,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1096,Z4680,Z1096,Z1096⟩,⟨Z1765,Z5444,Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6422,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z483,Z3741,Z483,Z483⟩,⟨(R u84 Z1228 84),Z4839,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2023 103),(R (R Z5607 u63 63) u127 127),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u126 Z2775 126),(R (R Z6934 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z581,Z4082,Z581,Z581⟩,⟨Z1383,(R Z5024 u102 102),Z1383,Z1383⟩,⟨Z2217,(R (R (R Z5806 u63 63) u102 102) u127 127),Z2217,Z2217⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7361,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z2991 126),(R (R Z7401 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z591 u16 16),Z4106,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1406,Z5038,Z1406,Z1406⟩,⟨Z2235,(R (R Z5849 u63 63) u127 127),Z2235,Z2235⟩⟩,⟨⟨Z139,Z3320,Z7596,Z139⟩,⟨(R u84 Z925 84),Z4406,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5216,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6182,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z321,Z3540,Z321,Z321⟩,⟨Z1112,(R (R Z4706 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u103 Z1796 103),(R Z5455 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2557 113),Z6442,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z492,Z3762,Z492,Z492⟩,⟨(R u84 Z1233 84),(R Z4850 u102 102),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5618 u102 102),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z6940 u16 16) u80 80),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3080 124),(R (R Z7423 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4162,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1441 84),Z5089,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2260,Z5994,Z2260,Z2260⟩⟩,⟨⟨(R u84 Z179 84),Z3359,Z7753,(R u84 Z179 84)⟩,⟨(R u84 Z971 84),Z4470,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1582 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2458 u16 16),Z6278,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u103 Z345 103),Z3585,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1140,Z4747,Z1140,Z1140⟩,⟨(R u40 Z1825 40),Z5490,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2604 113),Z6550,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z511,Z3830,Z511,Z511⟩,⟨Z1254,Z4885,Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R (R Z5662 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u40 Z2850 40),Z7056,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3097 124),(R (R Z7446 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z720 u80 80),Z4227,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1458 124),Z5120,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2286,Z6050,Z2286,Z2286⟩⟩,⟨⟨(R u65 Z233 65),Z3437,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1026 84),(R (R Z4551 u63 63) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1654,(R (R Z5276 u63 63) u127 127),Z1654,Z1654⟩,⟨(R u113 Z2507 113),(R (R Z6323 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z382,Z3635,Z382,Z382⟩,⟨Z1172,Z4773,Z1172,Z1172⟩,⟨Z1848,(R (R Z5541 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u124 Z2659 124),Z6658,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z544,Z3974,Z544,Z544⟩,⟨Z1325,Z4954,Z1325,Z1325⟩,⟨Z2161,Z5713,Z2161,Z2161⟩,⟨(R Z2887 u104 104),(R (R Z7189 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u126 (R Z3209 u125 125) 126),(R (R Z7478 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4332,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),(R Z5159 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6114,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z276,Z3491,Z276,Z276⟩,⟨Z1042,(R Z4608 u102 102),Z1042,Z1042⟩,⟨Z1734,Z5426,Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6366,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3710,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1205,Z4816,Z1205,Z1205⟩,⟨(R u40 Z1925 40),Z5577,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2714 113),Z6830,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z563,(R (R Z4045 u63 63) u127 127),Z563,Z563⟩,⟨Z1357,Z4998,Z1357,Z1357⟩,⟨Z2187,(R Z5757 u102 102),Z2187,Z2187⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7297 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3022 u60 60) u63 63),(R (R Z7407 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z600,Z4123,Z600,Z600⟩,⟨Z1410,Z5047,Z1410,Z1410⟩,⟨Z2239,Z5879,Z2239,Z2239⟩⟩,⟨⟨Z163,Z3325,Z7641,Z163⟩,⟨Z929,(R (R Z4420 u63 63) u127 127),Z929,Z929⟩,⟨(R u93 Z1534 93),Z5223,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z6206,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3547,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1117,(R (R Z4719 u63 63) u127 127),Z1117,Z1117⟩,⟨Z1800,Z5460,Z1800,Z1800⟩,⟨(R u49 Z2576 49),Z6470,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z499,Z3794,Z499,Z499⟩,⟨Z1237,(R (R Z4858 u63 63) u127 127),Z1237,Z1237⟩,⟨(R u40 Z2043 40),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2820,(R (R Z6944 u16 16) u80 80),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3084 124),(R (R Z7431 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4187 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1446 124),Z5095,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2270,Z6014,Z2270,Z2270⟩⟩,⟨⟨(R u84 Z184 84),Z3385,Z7831,(R u84 Z184 84)⟩,⟨Z982,(R Z4479 u102 102),Z982,Z982⟩,⟨(R Z1604 u127 127),Z5254,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6298 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z354,Z3594,Z354,Z354⟩,⟨Z1145,Z4755,Z1145,Z1145⟩,⟨(R u40 Z1829 40),(R (R Z5502 u63 63) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2614 113),Z6566,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z519,Z3852,Z519,Z519⟩,⟨(R u93 Z1287 93),(R (R Z4897 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R Z5675 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u40 Z2857 40),(R (R Z7075 u16 16) u80 80),(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3101 124),(R (R Z7452 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z745 u16 16),Z4239,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1470 29),Z5127,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z6062,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z256,Z3454,Z256,Z256⟩,⟨(R u84 Z1030 84),Z4564,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1658 u80 80),(R Z5281 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2511 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3644,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1183,(R (R Z4783 u63 63) u127 127),Z1183,Z1183⟩,⟨Z1858,Z5547,Z1858,Z1858⟩,⟨(R u124 Z2665 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z548,Z3992,Z548,Z548⟩,⟨Z1335,(R (R Z4965 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2171,(R Z5720 u102 102),Z2171,Z2171⟩,⟨(R Z2891 u104 104),(R (R Z7195 u16 16) u80 80),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z3286 u60 60) u62 62) u63 63),(R (R Z7483 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4352,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1494 93),Z5173,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6130,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z287,Z3498,Z287,Z287⟩,⟨(R u93 Z1076 93),(R (R (R Z4620 u63 63) u102 102) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1753,Z5433,Z1753,Z1753⟩,⟨(R u49 Z2528 49),Z6386,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z466,Z3718,Z466,Z466⟩,⟨Z1215,Z4822,Z1215,Z1215⟩,⟨Z1943,Z5594,Z1943,Z1943⟩,⟨Z2750,Z6868,Z2750,Z2750⟩⟩,⟨⟨Z568,Z4050,Z568,Z568⟩,⟨Z1362,Z5005,Z1362,Z1362⟩,⟨Z2198,(R (R Z5778 u63 63) u127 127),Z2198,Z2198⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7305 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3028 124),(R (R Z7412 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z611,Z4136,Z611,Z611⟩,⟨Z1414,Z5060,Z1414,Z1414⟩,⟨Z2243,Z5962,Z2243,Z2243⟩⟩,⟨⟨(R Z167 u20 20),Z3335,Z7686,(R Z167 u20 20)⟩,⟨(R Z957 u20 20),Z4430,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1554 29),Z5231,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R (R Z6235 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z334,Z3568,Z334,Z334⟩,⟨Z1124,Z4736,Z1124,Z1124⟩,⟨Z1815,Z5469,Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z6486,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z503,Z3800,Z503,Z503⟩,⟨Z1241,Z4863,Z1241,Z1241⟩,⟨(R u40 Z2047 40),(R (R Z5642 u63 63) u127 127),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2835 u127 127),Z6973,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3089 124),(R (R Z7437 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z693 u16 16),Z4202,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u84 Z1450 84),Z5102,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 Z2276 124),Z6030,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z189,Z3412,Z189,Z189⟩,⟨(R u84 Z1018 84),(R (R Z4510 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1628,Z5262,Z1628,Z1628⟩,⟨(R u49 Z2492 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u40 Z360 40),Z3615,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1149,Z4761,Z1149,Z1149⟩,⟨Z1833,Z5522,Z1833,Z1833⟩,⟨Z2626,Z6586,Z2626,Z2626⟩⟩,⟨⟨Z531,Z3861,Z531,Z531⟩,⟨Z1304,Z4909,Z1304,Z1304⟩,⟨Z2150,(R (R Z5692 u63 63) u127 127),Z2150,Z2150⟩,⟨Z2867,(R (R Z7081 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u45 (R u29 Z3124 29) 45),(R (R Z7460 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z767,Z4314,Z767,Z767⟩,⟨(R u29 Z1475 29),(R Z5139 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),Z6082,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z263,Z3460,Z263,Z263⟩,⟨(R u84 Z1034 84),(R (R Z4587 u63 63) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5298,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3651,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1196,Z4802,Z1196,Z1196⟩,⟨(R Z1866 u104 104),(R Z5554 u102 102),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u84 Z2670 84),(R (R Z6781 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z555,Z4006,Z555,Z555⟩,⟨Z1347,Z4981,Z1347,Z1347⟩,⟨Z2178,Z5733,Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 Z3304 126),(R (R Z7487 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z905 u20 20),Z4370,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1502 29),(R (R Z5189 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z6150,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z296 u102 102),Z3505,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1088 93),(R (R Z4670 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1761 u102 102),Z5439,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2532 49),Z6402,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z476,Z3733,Z476,Z476⟩,⟨(R Z1224 u20 20),Z4834,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2020 103),Z5602,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u126 Z2769 126),(R (R Z6917 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z575,Z4070,Z575,Z575⟩,⟨Z1380,Z5017,Z1380,Z1380⟩,⟨Z2211,(R Z5797 u102 102),Z2211,Z2211⟩,⟨(R u126 Z2979 126),Z7341,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3035 124),(R (R Z7417 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z615,Z4143,Z615,Z615⟩,⟨(R (R Z1437 u20 20) u60 60),Z5068,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2251,Z5978,Z2251,Z2251⟩⟩,⟨⟨(R u84 Z175 84),Z3352,Z7696,(R u84 Z175 84)⟩,⟨(R u84 Z967 84),Z4454,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1565 29),(R Z5238 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6254,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z341 103),Z3574,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1134,Z4741,Z1134,Z1134⟩,⟨Z1821,(R Z5476 u102 102),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6527,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,⟨(R u84 Z1245 84),(R Z4871 u102 102),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u40 (R Z2053 u39 39) 40),Z5656,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨Z2844,Z7021,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3093 124),(R (R Z7441 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z714,Z4214,Z714,Z714⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5111,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 Z2282 124),(R (R Z6041 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3427,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1022 84),Z4534,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1632 u16 16),(R Z5268 u102 102),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2496 49),(R (R Z6311 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u40 Z369 40),Z3619,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1160,Z4769,Z1160,Z1160⟩,⟨(R u40 Z1837 40),(R (R Z5531 u63 63) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2651 u20 20),Z6630,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z539,Z3881,Z539,Z539⟩,⟨Z1316,(R (R Z4920 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2157,(R (R Z5704 u63 63) u127 127),Z2157,Z2157⟩,⟨Z2875,Z7108,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 (R Z3205 u125 125) 126),(R (R Z7472 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z773 u80 80),Z4320,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5148 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6098,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z267,Z3465,Z267,Z267⟩,⟨(R u84 Z1038 84),(R Z4602 u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5309 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6350,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3690,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1200,Z4808,Z1200,Z1200⟩,⟨(R Z1870 u104 104),Z5567,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6792 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z559,Z4028,Z559,Z559⟩,⟨Z1353,Z4987,Z1353,Z1353⟩,⟨Z2183,(R (R Z5746 u63 63) u127 127),Z2183,Z2183⟩,⟨(R Z2942 u125 125),Z7291,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 Z3309 124),Z7551,(R u65 Z127 65)⟩,⟨(R u84 Z921 84),Z4384,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1508 29),Z5211,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6170,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z300,Z3530,Z300,Z300⟩,⟨Z1101,(R (R Z4691 u63 63) u127 127),Z1101,Z1101⟩,⟨(R Z1786 u39 39),(R Z5445 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z486,Z3756,Z486,Z486⟩,⟨Z1229,(R Z4840 u102 102),Z1229,Z1229⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5608 u102 102),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u126 Z2778 126),(R (R Z6935 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z585,Z4094,Z585,Z585⟩,⟨Z1394,(R Z5025 u102 102),Z1394,Z1394⟩,⟨Z2220,(R (R (R Z5810 u63 63) u102 102) u127 127),Z2220,Z2220⟩,⟨(R u124 Z2987 124),Z7382,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2999,(R (R Z7404 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z593,(R (R Z4118 u63 63) u127 127),Z593,Z593⟩,⟨Z1407,(R (R Z5041 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2236,(R (R Z5856 u63 63) u127 127),Z2236,Z2236⟩⟩,⟨⟨Z141,Z3321,Z7604,Z141⟩,⟨Z926,Z4408,Z926,Z926⟩,⟨(R u93 Z1531 93),Z5217,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z6190,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3542,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1113,(R (R Z4707 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u103 Z1797 103),Z5457,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2558 113),Z6454,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z496,Z3763,Z496,Z496⟩,⟨(R u84 Z1234 84),Z4852,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2029 103),(R Z5619 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2816 103),(R (R Z6941 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3081 124),(R (R Z7427 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4170,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5090,Z1442,Z1442⟩,⟨(R Z2266 u60 60),Z6002,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u84 Z181 84),Z3373,Z7767,(R u84 Z181 84)⟩,⟨(R u84 Z972 84),Z4471,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1590 93),Z5247,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u104 104),Z6282,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u103 Z346 103),Z3589,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1142,(R (R Z4750 u63 63) u127 127),Z1142,Z1142⟩,⟨Z1826,(R (R Z5493 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u113 Z2605 113),Z6554,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z512,Z3843,Z512,Z512⟩,⟨(R u29 Z1255 29),(R (R Z4888 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z5671 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u40 Z2852 40),(R (R Z7069 u16 16) u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3098 124),(R (R Z7447 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z721 u80 80),Z4230,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5122,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u124 Z2287 124),Z6054,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z244,Z3439,Z244,Z244⟩,⟨(R u84 Z1027 84),(R (R Z4552 u63 63) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1655 u80 80),(R Z5278 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z385,Z3639,Z385,Z385⟩,⟨Z1178,Z4774,Z1178,Z1178⟩,⟨Z1852,(R Z5542 u102 102),Z1852,Z1852⟩,⟨Z2660,Z6662,Z2660,Z2660⟩⟩,⟨⟨Z545,Z3978,Z545,Z545⟩,⟨Z1327,Z4956,Z1327,Z1327⟩,⟨Z2162,(R (R Z5716 u63 63) u127 127),Z2162,Z2162⟩,⟨Z2888,(R (R Z7190 u16 16) u80 80),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3264,(R (R Z7479 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4334 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),(R Z5160 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6118,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z281,Z3493,Z281,Z281⟩,⟨(R u29 Z1044 29),(R (R (R Z4617 u63 63) u102 102) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,Z5427,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6374,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3712,Z455,Z455⟩,⟨Z1209,(R Z4817 u102 102),Z1209,Z1209⟩,⟨(R u40 Z1936 40),(R (R Z5580 u63 63) u127 127),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2719 113),Z6833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z564,(R (R Z4046 u63 63) u127 127),Z564,Z564⟩,⟨Z1358,(R (R Z5001 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2188,(R (R (R Z5760 u63 63) u102 102) u127 127),Z2188,Z2188⟩,⟨(R Z2970 u60 60),(R (R Z7298 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3023 u60 60),(R (R Z7409 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z605,Z4130,Z605,Z605⟩,⟨Z1411,(R (R Z5050 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2240,Z5907,Z2240,Z2240⟩⟩,⟨⟨(R Z164 u20 20),Z3327,Z7642,(R Z164 u20 20)⟩,⟨Z934,Z4422,Z934,Z934⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5224,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2386 45),Z6210,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z331,Z3563,Z331,Z331⟩,⟨Z1118,(R (R Z4720 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u103 Z1808 103),(R (R Z5463 u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),Z6474,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z500,Z3795,Z500,Z500⟩,⟨(R u84 Z1238 84),(R Z4859 u102 102),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 Z2044 40),Z5633,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u103 Z2823 103),(R (R Z6945 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3085 124),(R (R Z7432 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4188 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1447 84),Z5097,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 Z2271 124),Z6018,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z185,Z3388,Z185,Z185⟩,⟨Z988,Z4487,Z988,Z988⟩,⟨Z1606,(R (R Z5257 u63 63) u127 127),Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6301 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z356,Z3595,Z356,Z356⟩,⟨Z1146,Z4756,Z1146,Z1146⟩,⟨(R u40 Z1830 40),(R (R Z5505 u63 63) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2615 113),Z6574,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,⟨(R u93 Z1292 93),(R (R Z4900 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),(R Z5676 u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u40 Z2859 40),(R (R Z7076 u16 16) u80 80),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3102 124),(R (R Z7454 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z746 u16 16),(R (R Z4250 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1471 29),Z5133,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2299 45),Z6066,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z257,Z3455,Z257,Z257⟩,⟨(R u84 Z1031 84),Z4568,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6335 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3645,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1184,Z4799,Z1184,Z1184⟩,⟨Z1859,(R (R Z5550 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u84 Z2667 84),Z6763,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z550,Z3994,Z550,Z550⟩,⟨Z1341,Z4969,Z1341,Z1341⟩,⟨Z2173,(R Z5721 u102 102),Z2173,Z2173⟩,⟨(R Z2892 u104 104),(R (R Z7196 u16 16) u80 80),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 (R u124 Z3301 124) 126),(R (R Z7484 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4354,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6134,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z290,Z3500,Z290,Z290⟩,⟨(R u93 Z1077 93),Z4652,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1754,(R Z5434 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z6390,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z471,Z3719,Z471,Z471⟩,⟨Z1216,(R (R Z4825 u63 63) u127 127),Z1216,Z1216⟩,⟨Z1949,(R (R Z5597 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2757,Z6882,Z2757,Z2757⟩⟩,⟨⟨Z569,Z4054,Z569,Z569⟩,⟨Z1368,Z5006,Z1368,Z1368⟩,⟨Z2199,(R (R Z5782 u63 63) u127 127),Z2199,Z2199⟩,⟨(R u124 Z2975 124),(R (R Z7306 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3029 124),(R (R Z7413 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z612 u80 80),Z4138,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1416,Z5062,Z1416,Z1416⟩,⟨Z2246,(R (R Z5970 u16 16) u80 80),Z2246,Z2246⟩⟩,⟨⟨Z172,Z3337,Z7687,Z172⟩,⟨(R Z958 u20 20),(R Z4436 u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6238,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3569,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1128,Z4737,Z1128,Z1128⟩,⟨Z1818,(R (R Z5472 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6494,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z504,Z3813,Z504,Z504⟩,⟨Z1242,Z4864,Z1242,Z1242⟩,⟨(R u40 Z2048 40),(R (R Z5646 u63 63) u127 127),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2840,Z6976,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3090 124),(R (R Z7438 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z694 u16 16),Z4203,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1451,Z5103,Z1451,Z1451⟩,⟨Z2277,Z6034,Z2277,Z2277⟩⟩,⟨⟨Z194,Z3413,Z194,Z194⟩,⟨(R u84 Z1019 84),Z4514,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1629 u16 16),Z5263,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2493 49),(R (R Z6307 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u40 Z363 40),Z3616,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1154,Z4763,Z1154,Z1154⟩,⟨Z1834,(R Z5523 u102 102),Z1834,Z1834⟩,⟨Z2628,Z6590,Z2628,Z2628⟩⟩,⟨⟨Z533,Z3866,Z533,Z533⟩,⟨Z1307,Z4911,Z1307,Z1307⟩,⟨Z2151,Z5693,Z2151,Z2151⟩,⟨Z2868,Z7083,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z3195 126),(R (R Z7468 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z768,Z4316,Z768,Z768⟩,⟨(R u29 Z1476 29),Z5141,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),Z6086,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z264,Z3462,Z264,Z264⟩,⟨(R u84 Z1035 84),(R (R Z4588 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5302 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z406,Z3671,Z406,Z406⟩,⟨Z1197,Z4803,Z1197,Z1197⟩,⟨(R Z1867 u104 104),(R Z5555 u102 102),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u124 Z2671 124),(R (R Z6786 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z556,(R Z4013 u102 102),Z556,Z556⟩,⟨Z1349,(R Z4982 u102 102),Z1349,Z1349⟩,⟨Z2179,(R (R Z5737 u63 63) u127 127),Z2179,Z2179⟩,⟨(R u113 Z2927 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 Z3305 126),(R (R Z7488 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z906 u20 20),Z4374,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1503 29),Z5208,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6154,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z297 u102 102),Z3506,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1091,(R (R Z4671 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1762,(R (R Z5442 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u113 Z2549 113),Z6410,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z477,Z3735,Z477,Z477⟩,⟨(R Z1226 u20 20),(R (R Z4837 u63 63) u127 127),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2021 103),Z5603,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u126 Z2771 126),(R (R Z6932 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z579,Z4074,Z579,Z579⟩,⟨Z1381,(R (R Z5020 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2212,(R Z5798 u102 102),Z2212,Z2212⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7342,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3045,(R (R Z7419 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z616 u80 80),Z4146,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5069,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2253,Z5982,Z2253,Z2253⟩⟩,⟨⟨Z176,Z3353,Z7699,Z176⟩,⟨(R u84 Z968 84),(R (R Z4466 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1567 29),Z5240,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u40 Z2443 40),Z6258,(R u40 Z2443 40),(R u40 Z2443 40)⟩⟩,⟨⟨(R u103 Z342 103),Z3575,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1135,(R Z4742 u102 102),Z1135,Z1135⟩,⟨Z1822,(R Z5477 u102 102),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6534,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z508,Z3825,Z508,Z508⟩,⟨(R u84 Z1246 84),(R Z4872 u102 102),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5657,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u40 Z2846 40),(R (R Z7038 u16 16) u80 80),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3094 124),(R (R Z7442 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z715,Z4215,Z715,Z715⟩,⟨(R u124 Z1455 124),(R (R Z5114 u63 63) u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2283,(R (R Z6042 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨(R u65 Z226 65),Z3430,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1023 84),Z4536,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1637,Z5270,Z1637,Z1637⟩,⟨(R u49 Z2497 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u40 Z372 40),Z3620,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1165,Z4770,Z1165,Z1165⟩,⟨Z1838,(R Z5533 u102 102),Z1838,Z1838⟩,⟨(R (R Z2652 u20 20) u60 60),Z6638,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z541,Z3887,Z541,Z541⟩,⟨Z1321,Z4932,Z1321,Z1321⟩,⟨Z2158,(R Z5708 u102 102),Z2158,Z2158⟩,⟨Z2877,Z7157,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 (R Z3206 u125 125) 126),(R (R Z7473 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z774 u80 80),Z4322,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),Z5150,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z6106,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z269,Z3467,Z269,Z269⟩,⟨(R u84 Z1039 84),(R Z4603 u102 102),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1712,Z5420,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6354,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3691,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1201,Z4809,Z1201,Z1201⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5571 u63 63) u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),Z6805,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z560,Z4033,Z560,Z560⟩,⟨Z1354,(R (R Z4990 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2184,(R (R Z5749 u63 63) u127 127),Z2184,Z2184⟩,⟨Z2946,(R (R Z7294 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,Z7567,(R u65 Z128 65)⟩,⟨(R u84 Z922 84),(R Z4386 u102 102),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1527 93),Z5212,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z308,Z3531,Z308,Z308⟩,⟨Z1107,(R (R Z4692 u63 63) u127 127),Z1107,Z1107⟩,⟨(R Z1787 u39 39),Z5448,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),Z6430,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z488,Z3758,Z488,Z488⟩,⟨Z1230,Z4844,Z1230,Z1230⟩,⟨(R (R u103 Z2025 103) u104 104),Z5610,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2783 u102 102),(R (R Z6936 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z587 u16 16),Z4096,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1395,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1395,Z1395⟩,⟨Z2223,(R (R (R Z5813 u63 63) u102 102) u127 127),Z2223,Z2223⟩,⟨(R u124 Z2988 124),(R (R Z7398 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3020 u60 60) u63 63),(R (R Z7405 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z594,(R (R Z4119 u63 63) u127 127),Z594,Z594⟩,⟨Z1408,Z5042,Z1408,Z1408⟩,⟨Z2237,(R (R Z5859 u63 63) u127 127),Z2237,Z2237⟩⟩,⟨⟨Z159,Z3323,Z7617,Z159⟩,⟨Z927,(R (R Z4418 u63 63) u127 127),Z927,Z927⟩,⟨(R u93 Z1532 93),Z5218,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6194,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z328,Z3545,Z328,Z328⟩,⟨Z1114,(R (R Z4708 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u103 Z1798 103),Z5458,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2574,Z6458,Z2574,Z2574⟩⟩,⟨⟨Z497,Z3764,Z497,Z497⟩,⟨Z1235,Z4854,Z1235,Z1235⟩,⟨(R u40 Z2041 40),(R Z5620 u102 102),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2817,(R (R Z6942 u16 16) u80 80),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3082 124),(R (R Z7429 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4174,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1443 124),Z5092,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2268 u60 60),Z6006,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z182,Z3375,Z7781,Z182⟩,⟨Z979,Z4472,Z979,Z979⟩,⟨(R u93 Z1591 93),(R Z5249 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6294 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z347,Z3591,Z347,Z347⟩,⟨Z1143,Z4751,Z1143,Z1143⟩,⟨Z1827,Z5495,Z1827,Z1827⟩,⟨(R u113 Z2612 113),Z6558,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z513,Z3847,Z513,Z513⟩,⟨(R u93 Z1281 93),Z4890,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R Z5673 u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2853,(R (R Z7070 u16 16) u80 80),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3099 124),(R (R Z7449 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z722,Z4234,Z722,Z722⟩,⟨(R u29 Z1468 29),Z5123,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2288 124),Z6055,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z247,Z3451,Z247,Z247⟩,⟨(R u84 Z1028 84),(R Z4553 u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1656 u80 80),(R Z5279 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z391,Z3641,Z391,Z391⟩,⟨Z1181,(R Z4775 u102 102),Z1181,Z1181⟩,⟨Z1853,Z5545,Z1853,Z1853⟩,⟨(R u124 Z2662 124),Z6674,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z546,Z3983,Z546,Z546⟩,⟨Z1328,(R Z4957 u102 102),Z1328,Z1328⟩,⟨Z2164,(R Z5718 u102 102),Z2164,Z2164⟩,⟨(R Z2889 u104 104),(R (R Z7191 u16 16) u80 80),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3284,(R (R Z7481 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4336 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),(R Z5161 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6122,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z284,Z3495,Z284,Z284⟩,⟨(R u29 Z1050 29),(R (R (R Z4618 u63 63) u102 102) u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1736,(R (R Z5430 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3715,Z459,Z459⟩,⟨Z1210,Z4820,Z1210,Z1210⟩,⟨(R u40 Z1937 40),(R (R Z5583 u63 63) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2731 u125 125),Z6847,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z565,(R (R Z4047 u63 63) u127 127),Z565,Z565⟩,⟨Z1359,Z5002,Z1359,Z1359⟩,⟨Z2189,Z5770,Z2189,Z2189⟩,⟨(R Z2971 u62 62),(R (R Z7300 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3024 u60 60) u63 63),(R (R Z7410 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z606,Z4132,Z606,Z606⟩,⟨Z1412,(R (R Z5053 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2241,Z5954,Z2241,Z2241⟩⟩,⟨⟨(R Z165 u20 20),Z3328,Z7651,(R Z165 u20 20)⟩,⟨Z936,Z4423,Z936,Z936⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5226 u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2395 45),Z6218,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z332,Z3564,Z332,Z332⟩,⟨Z1119,Z4733,Z1119,Z1119⟩,⟨(R u103 Z1809 103),(R Z5464 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),Z6478,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z501,Z3797,Z501,Z501⟩,⟨(R u84 Z1239 84),Z4861,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u40 Z2045 40),(R (R Z5637 u63 63) u127 127),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u103 Z2829 103),Z6959,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3086 124),(R (R Z7433 u16 16) u80 80),Z35⟩,⟨Z671,Z4194,Z671,Z671⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5098,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2272,Z6022,Z2272,Z2272⟩⟩,⟨⟨(R u84 Z186 84),Z3393,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1016 84),Z4494,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1624,(R Z5259 u102 102),Z1624,Z1624⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6302 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u40 Z357 40),Z3613,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1147,Z4757,Z1147,Z1147⟩,⟨(R u40 Z1831 40),Z5516,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2616 113),Z6578,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z524,Z3855,Z524,Z524⟩,⟨(R u93 Z1293 93),Z4904,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,(R (R (R Z5679 u63 63) u102 102) u127 127),Z2133,Z2133⟩,⟨(R u40 Z2860 40),(R (R Z7078 u16 16) u80 80),(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3103 124),(R (R Z7455 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z747 u16 16),(R (R Z4251 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z5137 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2300 45),Z6074,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z261,Z3456,Z261,Z261⟩,⟨(R u84 Z1032 84),Z4572,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5294,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6339 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3647,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1193,Z4800,Z1193,Z1193⟩,⟨Z1860,(R Z5552 u102 102),Z1860,Z1860⟩,⟨(R u124 Z2668 124),(R (R Z6764 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z551,Z3998,Z551,Z551⟩,⟨Z1343,(R Z4970 u102 102),Z1343,Z1343⟩,⟨Z2176,(R (R (R Z5724 u63 63) u102 102) u127 127),Z2176,Z2176⟩,⟨(R u49 Z2895 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 (R u124 Z3302 124) 126),(R (R Z7485 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z883,(R (R Z4366 u63 63) u127 127),Z883,Z883⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5182 u63 63) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2329,Z6142,Z2329,Z2329⟩⟩,⟨⟨Z294,Z3501,Z294,Z294⟩,⟨(R u93 Z1082 93),Z4655,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u102 102),Z5436,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2530 49),Z6394,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z472,Z3722,Z472,Z472⟩,⟨Z1217,Z4831,Z1217,Z1217⟩,⟨(R u103 Z2015 103),(R Z5599 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u126 Z2762 126),(R (R Z6886 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z573,Z4062,Z573,Z573⟩,⟨Z1369,(R (R Z5011 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2209,(R (R Z5785 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u124 Z2976 124),Z7320,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3033 124),(R (R Z7414 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z613 u80 80),Z4140,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1419,(R Z5064 u102 102),Z1419,Z1419⟩,⟨Z2247,(R (R Z5971 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨(R u84 Z173 84),Z3339,Z7688,(R u84 Z173 84)⟩,⟨(R Z959 u20 20),Z4442,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1556 29),Z5236,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6242,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3570,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1131,Z4738,Z1131,Z1131⟩,⟨(R u40 Z1819 40),(R Z5474 u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2588 49),Z6498,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z505,Z3818,Z505,Z505⟩,⟨Z1243,(R (R Z4867 u63 63) u127 127),Z1243,Z1243⟩,⟨(R u40 Z2049 40),(R (R Z5649 u63 63) u127 127),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2841,Z6980,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3091 124),(R (R Z7439 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z695 u16 16),Z4206,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1452 124),(R Z5106 u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2278 124),Z6035,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3417,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1020 84),(R Z4518 u102 102),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1630 u16 16),Z5264,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2494 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z365,Z3617,Z365,Z365⟩,⟨Z1155,Z4764,Z1155,Z1155⟩,⟨(R u40 Z1835 40),Z5526,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2649 u60 60),Z6594,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z534,Z3868,Z534,Z534⟩,⟨Z1309,(R Z4912 u102 102),Z1309,Z1309⟩,⟨Z2152,(R (R Z5697 u63 63) u127 127),Z2152,Z2152⟩,⟨Z2870,Z7095,Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z87,(R u126 Z3197 126),(R (R Z7469 u16 16) u80 80),Z87⟩,⟨(R Z771 u80 80),Z4317,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1477 29),Z5143,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),Z6090,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z265,Z3463,Z265,Z265⟩,⟨(R u84 Z1036 84),(R Z4595 u102 102),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5303,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6346 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3675,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1198,(R Z4804 u102 102),Z1198,Z1198⟩,⟨Z1868,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1868,Z1868⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z6789 u16 16) u80 80),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z557,(R Z4016 u102 102),Z557,Z557⟩,⟨Z1350,Z4984,Z1350,Z1350⟩,⟨Z2180,(R (R Z5742 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u113 Z2928 113),Z7237,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3307 124),Z7511,(R u65 Z125 65)⟩,⟨(R Z907 u20 20),Z4378,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1505 29),Z5209,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6158,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z298 u102 102),Z3527,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1095,(R (R Z4672 u63 63) u127 127),Z1095,Z1095⟩,⟨(R Z1763 u102 102),Z5443,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2550 113),Z6414,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z478,Z3737,Z478,Z478⟩,⟨(R Z1227 u20 20),Z4838,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 Z2022 103),Z5604,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2773,(R (R Z6933 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,⟨Z1382,(R Z5023 u102 102),Z1382,Z1382⟩,⟨Z2214,(R (R (R Z5801 u63 63) u102 102) u127 127),Z2214,Z2214⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7343,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3051 u127 127),(R (R Z7421 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z617 u80 80),(R Z4154 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5072 u63 63) u127 127),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2255,Z5986,Z2255,Z2255⟩⟩,⟨⟨(R u84 Z177 84),Z3355,Z7730,(R u84 Z177 84)⟩,⟨(R u84 Z969 84),(R (R Z4467 u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1580 93),Z5242,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u40 Z2449 40),Z6266,(R u40 Z2449 40),(R u40 Z2449 40)⟩⟩,⟨⟨Z343,Z3581,Z343,Z343⟩,⟨Z1137,Z4744,Z1137,Z1137⟩,⟨(R u40 Z1823 40),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2602 113),Z6542,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z509,Z3826,Z509,Z509⟩,⟨Z1247,(R (R (R Z4875 u63 63) u102 102) u127 127),Z1247,Z1247⟩,⟨Z2083,Z5658,Z2083,Z2083⟩,⟨Z2847,Z7041,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3095 124),(R (R Z7443 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z718 u80 80),(R Z4218 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u84 Z1456 84),Z5117,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u124 Z2284 124),(R (R Z6043 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3433,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1024 84),Z4538,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1641,Z5272,Z1641,Z1641⟩,⟨(R u49 Z2502 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3632,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1167,Z4771,Z1167,Z1167⟩,⟨Z1846,Z5537,Z1846,Z1846⟩,⟨(R (R Z2653 u20 20) u60 60),Z6651,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z542,Z3888,Z542,Z542⟩,⟨Z1322,(R (R Z4936 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2159,Z5710,Z2159,Z2159⟩,⟨Z2879,(R (R Z7173 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 (R Z3207 u125 125) 126),(R (R Z7475 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z776,Z4326,Z776,Z776⟩,⟨(R u93 Z1486 93),(R (R Z5156 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z270,Z3488,Z270,Z270⟩,⟨(R u84 Z1040 84),(R Z4604 u102 102),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1723,(R Z5422 u102 102),Z1723,Z1723⟩,⟨Z2522,Z6358,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z441 65),Z3707,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1203,(R (R Z4812 u63 63) u127 127),Z1203,Z1203⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5573,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2708 113),Z6817,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z561,Z4034,Z561,Z561⟩,⟨Z1355,(R Z4993 u102 102),Z1355,Z1355⟩,⟨Z2185,(R Z5754 u102 102),Z2185,Z2185⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7295 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3318,Z7576,(R u65 Z129 65)⟩,⟨(R u84 Z923 84),(R Z4388 u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1528 93),(R Z5213 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6175 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z314,Z3533,Z314,Z314⟩,⟨Z1108,Z4696,Z1108,Z1108⟩,⟨(R Z1788 u39 39),Z5449,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),Z6434,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z489,Z3759,Z489,Z489⟩,⟨Z1231,(R (R Z4848 u63 63) u127 127),Z1231,Z1231⟩,⟨(R (R u103 Z2026 103) u104 104),Z5613,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2787,(R (R Z6937 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z588 u16 16),Z4100,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1400,Z5036,Z1400,Z1400⟩,⟨Z2224,(R (R Z5842 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u126 Z2989 126),(R (R Z7399 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35046 ok35046)
